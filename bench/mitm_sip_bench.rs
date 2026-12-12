// Native Rust Benchmark: MitM-SIP-QFF (Meet-in-the-Middle Primorial-Strand Collision Factoring
// + Bernstein Remainder Tree + 1LP) vs Native Rust SIQS (+ 1LP) on 100-160 bit semiprimes.
// Zero external crates; compiles with `rustc -O -C target-cpu=native`.

use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering as AtomicOrdering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Instant;

// ==================== Fast BigUint (Vec<u64>, Karatsuba + Knuth-D) ====================

#[derive(Clone, Debug, PartialEq, Eq)]
struct BigUint {
    d: Vec<u64>, // little-endian base 2^64, no trailing zeros
}

impl BigUint {
    fn zero() -> Self { Self { d: Vec::new() } }
    fn one() -> Self { Self { d: vec![1] } }
    fn from_u64(v: u64) -> Self { if v == 0 { Self::zero() } else { Self { d: vec![v] } } }
    fn from_u128(v: u128) -> Self {
        if v == 0 {
            Self::zero()
        } else if v <= u64::MAX as u128 {
            Self { d: vec![v as u64] }
        } else {
            Self { d: vec![v as u64, (v >> 64) as u64] }
        }
    }
    fn norm(&mut self) {
        while self.d.last() == Some(&0) {
            self.d.pop();
        }
    }
    fn is_zero(&self) -> bool { self.d.is_empty() }
    fn is_one(&self) -> bool { self.d.len() == 1 && self.d[0] == 1 }
    fn to_u128(&self) -> u128 {
        match self.d.len() {
            0 => 0,
            1 => self.d[0] as u128,
            _ => (self.d[0] as u128) | ((self.d[1] as u128) << 64),
        }
    }
    fn bit_len(&self) -> usize {
        if self.d.is_empty() { return 0; }
        let top = *self.d.last().unwrap();
        (self.d.len() - 1) * 64 + (64 - top.leading_zeros() as usize)
    }
    fn cmp_slice(a: &[u64], b: &[u64]) -> Ordering {
        let mut la = a.len();
        while la > 0 && a[la - 1] == 0 { la -= 1; }
        let mut lb = b.len();
        while lb > 0 && b[lb - 1] == 0 { lb -= 1; }
        if la != lb { return la.cmp(&lb); }
        for i in (0..la).rev() {
            if a[i] != b[i] { return a[i].cmp(&b[i]); }
        }
        Ordering::Equal
    }
    fn add(&self, rhs: &Self) -> Self {
        let n = self.d.len().max(rhs.d.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry = 0u128;
        for i in 0..n {
            let a = *self.d.get(i).unwrap_or(&0) as u128;
            let b = *rhs.d.get(i).unwrap_or(&0) as u128;
            let s = a + b + carry;
            out.push(s as u64);
            carry = s >> 64;
        }
        if carry != 0 { out.push(carry as u64); }
        let mut r = Self { d: out };
        r.norm();
        r
    }
    fn sub(&self, rhs: &Self) -> Self {
        // assumes self >= rhs
        let mut out = Vec::with_capacity(self.d.len());
        let mut borrow = 0i128;
        for i in 0..self.d.len() {
            let a = self.d[i] as i128;
            let b = *rhs.d.get(i).unwrap_or(&0) as i128;
            let mut diff = a - b - borrow;
            if diff < 0 {
                diff += 1i128 << 64;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(diff as u64);
        }
        let mut r = Self { d: out };
        r.norm();
        r
    }
    fn mul_u64(&self, k: u64) -> Self {
        if self.is_zero() || k == 0 { return Self::zero(); }
        let mut out = Vec::with_capacity(self.d.len() + 1);
        let mut carry = 0u128;
        let ku = k as u128;
        for &x in &self.d {
            let p = (x as u128) * ku + carry;
            out.push(p as u64);
            carry = p >> 64;
        }
        if carry != 0 { out.push(carry as u64); }
        Self { d: out }
    }
    fn mul_schoolbook(a: &[u64], b: &[u64]) -> Vec<u64> {
        if a.is_empty() || b.is_empty() { return Vec::new(); }
        let mut out = vec![0u64; a.len() + b.len()];
        for (i, &ai) in a.iter().enumerate() {
            if ai == 0 { continue; }
            let mut carry = 0u128;
            let aiu = ai as u128;
            for (j, &bj) in b.iter().enumerate() {
                let p = aiu * (bj as u128) + (out[i + j] as u128) + carry;
                out[i + j] = p as u64;
                carry = p >> 64;
            }
            out[i + b.len()] = carry as u64;
        }
        while out.last() == Some(&0) { out.pop(); }
        out
    }
    fn add_slice(a: &[u64], b: &[u64]) -> Vec<u64> {
        let n = a.len().max(b.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry = 0u128;
        for i in 0..n {
            let s = (*a.get(i).unwrap_or(&0) as u128) + (*b.get(i).unwrap_or(&0) as u128) + carry;
            out.push(s as u64);
            carry = s >> 64;
        }
        if carry != 0 { out.push(carry as u64); }
        while out.last() == Some(&0) { out.pop(); }
        out
    }
    fn sub_slice_in_place(a: &mut Vec<u64>, b: &[u64]) {
        let mut borrow = 0i128;
        for i in 0..a.len() {
            let bv = *b.get(i).unwrap_or(&0) as i128;
            let mut diff = (a[i] as i128) - bv - borrow;
            if diff < 0 {
                diff += 1i128 << 64;
                borrow = 1;
            } else {
                borrow = 0;
            }
            a[i] = diff as u64;
        }
        while a.last() == Some(&0) { a.pop(); }
    }
    fn add_at(out: &mut Vec<u64>, src: &[u64], shift: usize) {
        if src.is_empty() { return; }
        if out.len() < shift + src.len() + 1 {
            out.resize(shift + src.len() + 1, 0);
        }
        let mut carry = 0u128;
        for i in 0..src.len() {
            let s = (out[shift + i] as u128) + (src[i] as u128) + carry;
            out[shift + i] = s as u64;
            carry = s >> 64;
        }
        let mut k = shift + src.len();
        while carry != 0 {
            if k >= out.len() { out.push(0); }
            let s = (out[k] as u128) + carry;
            out[k] = s as u64;
            carry = s >> 64;
            k += 1;
        }
    }
    fn mul_karatsuba(a: &[u64], b: &[u64]) -> Vec<u64> {
        let mut la = a.len(); while la > 0 && a[la - 1] == 0 { la -= 1; }
        let mut lb = b.len(); while lb > 0 && b[lb - 1] == 0 { lb -= 1; }
        let a = &a[..la];
        let b = &b[..lb];
        if la < 32 || lb < 32 {
            return Self::mul_schoolbook(a, b);
        }
        let m = la.max(lb) / 2;
        let (a0, a1) = if la <= m { (a, &[][..]) } else { (&a[..m], &a[m..]) };
        let (b0, b1) = if lb <= m { (b, &[][..]) } else { (&b[..m], &b[m..]) };
        let z0 = Self::mul_karatsuba(a0, b0);
        let z2 = Self::mul_karatsuba(a1, b1);
        let sa = Self::add_slice(a0, a1);
        let sb = Self::add_slice(b0, b1);
        let mut z1 = Self::mul_karatsuba(&sa, &sb);
        Self::sub_slice_in_place(&mut z1, &z0);
        Self::sub_slice_in_place(&mut z1, &z2);
        let mut out = vec![0u64; la + lb];
        Self::add_at(&mut out, &z0, 0);
        Self::add_at(&mut out, &z1, m);
        Self::add_at(&mut out, &z2, 2 * m);
        while out.last() == Some(&0) { out.pop(); }
        out
    }
    fn mul(&self, rhs: &Self) -> Self {
        Self { d: Self::mul_karatsuba(&self.d, &rhs.d) }
    }
    fn shl_bits(&self, bits: usize) -> Self {
        if self.is_zero() || bits == 0 { return self.clone(); }
        let word = bits / 64;
        let rem = bits % 64;
        let mut out = vec![0u64; word + self.d.len() + if rem > 0 { 1 } else { 0 }];
        if rem == 0 {
            out[word..word + self.d.len()].copy_from_slice(&self.d);
        } else {
            let mut carry = 0u64;
            for (i, &x) in self.d.iter().enumerate() {
                out[word + i] = (x << rem) | carry;
                carry = x >> (64 - rem);
            }
            out[word + self.d.len()] = carry;
        }
        let mut r = Self { d: out };
        r.norm();
        r
    }
    fn shr_bits(&self, bits: usize) -> Self {
        if self.is_zero() || bits == 0 { return self.clone(); }
        let word = bits / 64;
        if word >= self.d.len() { return Self::zero(); }
        let rem = bits % 64;
        let len = self.d.len() - word;
        let mut out = vec![0u64; len];
        if rem == 0 {
            out.copy_from_slice(&self.d[word..]);
        } else {
            let mut carry = 0u64;
            for i in (0..len).rev() {
                let x = self.d[word + i];
                out[i] = (x >> rem) | carry;
                carry = x << (64 - rem);
            }
        }
        let mut r = Self { d: out };
        r.norm();
        r
    }
    fn rem_u64(&self, m: u64) -> u64 {
        let mut rem = 0u128;
        let mu = m as u128;
        for &x in self.d.iter().rev() {
            rem = ((rem << 64) | (x as u128)) % mu;
        }
        rem as u64
    }
    fn rem_u128(&self, m: u128) -> u128 {
        if m <= u64::MAX as u128 {
            return self.rem_u64(m as u64) as u128;
        }
        if self.d.len() <= 2 {
            return self.to_u128() % m;
        }
        // Fast stack-normalized shift-subtract Knuth-D remainder mod 2-limb m (zero heap alloc!)
        let sh = m.leading_zeros();
        let vn = m << sh;
        let vh = (vn >> 64) as u128;
        let vl = vn as u64 as u128;
        let len = self.d.len();
        // Keep a rolling 3-limb window [r0, r1, r2] as we sweep limbs top-down
        let mut r2: u64 = if sh == 0 { 0 } else { self.d[len - 1] >> (64 - sh) };
        let mut r1: u64 = if sh == 0 {
            self.d[len - 1]
        } else {
            (self.d[len - 1] << sh) | (self.d[len - 2] >> (64 - sh))
        };
        let mut r0: u64;
        const BASE: u128 = 1u128 << 64;
        for idx in (0..len - 1).rev() {
            r0 = if sh == 0 {
                self.d[idx]
            } else if idx > 0 {
                (self.d[idx] << sh) | (self.d[idx - 1] >> (64 - sh))
            } else {
                self.d[0] << sh
            };
            // Reduce 3-limb (r2, r1, r0) modulo 2-limb (vh, vl)
            let hi = r2 as u128;
            let lo = r1 as u128;
            let n2 = r0 as u128;
            let num = (hi << 64) | lo;
            let mut qhat = if hi == vh { BASE - 1 } else { num / vh };
            let mut rhat = num - qhat * vh;
            while qhat == BASE || qhat * vl > ((rhat << 64) | n2) {
                qhat -= 1;
                rhat += vh;
                if rhat >= BASE { break; }
            }
            let p0 = qhat * vl;
            let p1 = qhat * vh + (p0 >> 64);
            let t0 = (r0 as i128) - ((p0 as u64) as i128);
            let mut n0 = t0 as u64;
            let b0 = -(t0 >> 64);
            let t1 = (r1 as i128) - ((p1 as u64) as i128) - b0;
            let mut n1 = t1 as u64;
            let b1 = -(t1 >> 64);
            let t2 = (r2 as i128) - ((p1 >> 64) as i128) - b1;
            if t2 < 0 {
                let s0 = (n0 as u128) + vl;
                n0 = s0 as u64;
                let s1 = (n1 as u128) + vh + (s0 >> 64);
                n1 = s1 as u64;
            }
            r2 = n1;
            r1 = n0;
        }
        let res_shifted = ((r2 as u128) << 64) | (r1 as u128);
        res_shifted >> sh
    }
    /// Knuth Algorithm D: returns (quotient, remainder)
    fn div_rem(&self, v: &Self) -> (Self, Self) {
        assert!(!v.is_zero());
        if Self::cmp_slice(&self.d, &v.d) == Ordering::Less {
            return (Self::zero(), self.clone());
        }
        if v.d.len() == 1 {
            let d = v.d[0] as u128;
            let mut q = vec![0u64; self.d.len()];
            let mut rem = 0u128;
            for i in (0..self.d.len()).rev() {
                let cur = (rem << 64) | (self.d[i] as u128);
                q[i] = (cur / d) as u64;
                rem = cur % d;
            }
            let mut qq = Self { d: q };
            qq.norm();
            return (qq, Self::from_u64(rem as u64));
        }
        let n = v.d.len();
        let m = self.d.len() - n;
        let shift = v.d[n - 1].leading_zeros() as usize;
        let vn = v.shl_bits(shift);
        let mut un = self.shl_bits(shift);
        un.d.resize(m + n + 1, 0);
        let mut q = vec![0u64; m + 1];
        let v_top = vn.d[n - 1] as u128;
        let v_next = vn.d[n - 2] as u128;
        const BASE: u128 = 1u128 << 64;

        for j in (0..=m).rev() {
            let u_hi = un.d[j + n] as u128;
            let u_lo = un.d[j + n - 1] as u128;
            let u_n2 = un.d[j + n - 2] as u128;
            let num = (u_hi << 64) | u_lo;
            let mut qhat = if u_hi == v_top { BASE - 1 } else { num / v_top };
            let mut rhat = num - qhat * v_top;
            while qhat == BASE || (qhat * v_next > ((rhat << 64) | u_n2)) {
                qhat -= 1;
                rhat += v_top;
                if rhat >= BASE { break; }
            }
            // Multiply and subtract: un[j..=j+n] -= qhat * vn[0..n]
            let mut borrow = 0i128;
            for i in 0..n {
                let p = qhat * (vn.d[i] as u128);
                let sub_lo = (p as u64) as i128;
                let sub_hi = (p >> 64) as i128;
                let t = (un.d[j + i] as i128) - sub_lo - borrow;
                un.d[j + i] = t as u64;
                borrow = sub_hi - (t >> 64);
            }
            let t = (un.d[j + n] as i128) - borrow;
            un.d[j + n] = t as u64;
            if t < 0 {
                // Add back
                qhat -= 1;
                let mut carry = 0u128;
                for i in 0..n {
                    let s = (un.d[j + i] as u128) + (vn.d[i] as u128) + carry;
                    un.d[j + i] = s as u64;
                    carry = s >> 64;
                }
                un.d[j + n] = un.d[j + n].wrapping_add(carry as u64);
            }
            q[j] = qhat as u64;
        }
        let mut qq = Self { d: q };
        qq.norm();
        un.d.truncate(n);
        un.norm();
        let rem = un.shr_bits(shift);
        (qq, rem)
    }
    fn rem(&self, v: &Self) -> Self { self.div_rem(v).1 }
    fn isqrt(&self) -> Self {
        if self.is_zero() { return Self::zero(); }
        let shift = (self.bit_len() + 1) / 2;
        let mut x = Self::one().shl_bits(shift);
        loop {
            let q = self.div_rem(&x).0;
            let nxt = x.add(&q).shr_bits(1);
            if Self::cmp_slice(&nxt.d, &x.d) != Ordering::Less {
                return x;
            }
            x = nxt;
        }
    }
    fn gcd(mut a: Self, mut b: Self) -> Self {
        while !b.is_zero() {
            let r = a.rem(&b);
            a = b;
            b = r;
        }
        a
    }
    fn mul_mod(&self, rhs: &Self, m: &Self) -> Self {
        self.mul(rhs).rem(m)
    }
    fn pow_mod_u64(&self, mut exp: u64, m: &Self) -> Self {
        let mut base = self.rem(m);
        let mut res = Self::one();
        while exp > 0 {
            if (exp & 1) != 0 { res = res.mul_mod(&base, m); }
            exp >>= 1;
            if exp > 0 { base = base.mul_mod(&base, m); }
        }
        res
    }
    fn from_bytes_be(bytes: &[u8]) -> Self {
        let mut r = Self::zero();
        for &b in bytes {
            r = r.shl_bits(8).add(&Self::from_u64(b as u64));
        }
        r
    }
}

// ==================== Fast Primitive Helpers ====================

#[inline(always)]
fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    if a == 0 { return b; }
    if b == 0 { return a; }
    let shift = (a | b).trailing_zeros();
    a >>= a.trailing_zeros();
    loop {
        b >>= b.trailing_zeros();
        if a > b { std::mem::swap(&mut a, &mut b); }
        b -= a;
        if b == 0 { break; }
    }
    a << shift
}

#[inline(always)]
fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    if a == 0 { return b; }
    if b == 0 { return a; }
    let shift = (a | b).trailing_zeros();
    a >>= a.trailing_zeros();
    loop {
        b >>= b.trailing_zeros();
        if a > b { std::mem::swap(&mut a, &mut b); }
        b -= a;
        if b == 0 { break; }
    }
    a << shift
}

#[inline(always)]
fn pow_mod_u64(mut base: u64, mut exp: u64, m: u64) -> u64 {
    let mut res = 1u64;
    base %= m;
    while exp > 0 {
        if (exp & 1) != 0 { res = ((res as u128 * base as u128) % m as u128) as u64; }
        exp >>= 1;
        if exp > 0 { base = ((base as u128 * base as u128) % m as u128) as u64; }
    }
    res
}

#[inline(always)]
fn mod_inv_u64(a: u64, m: u64) -> u64 {
    let (mut t, mut newt) = (0i128, 1i128);
    let (mut r, mut newr) = (m as i128, (a % m) as i128);
    while newr != 0 {
        let q = r / newr;
        let tmp = t - q * newt; t = newt; newt = tmp;
        let tmp = r - q * newr; r = newr; newr = tmp;
    }
    if t < 0 { t += m as i128; }
    t as u64
}

fn is_prime_u64(n: u64) -> bool {
    if n < 2 { return false; }
    for p in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        if n == p { return true; }
        if n % p == 0 { return false; }
    }
    let mut d = n - 1;
    let s = d.trailing_zeros();
    d >>= s;
    for &a in &[2u64, 325, 9375, 28178, 450775, 9780504, 1795265022] {
        if a % n == 0 { continue; }
        let mut x = pow_mod_u64(a, d, n);
        if x == 1 || x == n - 1 { continue; }
        let mut comp = true;
        for _ in 0..(s - 1) {
            x = ((x as u128 * x as u128) % n as u128) as u64;
            if x == n - 1 { comp = false; break; }
        }
        if comp { return false; }
    }
    true
}

fn is_prime_big(n: &BigUint) -> bool {
    if n.d.len() <= 1 { return is_prime_u64(*n.d.first().unwrap_or(&0)); }
    for p in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] {
        if n.rem_u64(p) == 0 { return false; }
    }
    let one = BigUint::one();
    let nm1 = n.sub(&one);
    let mut d = nm1.clone();
    let mut s = 0usize;
    while !d.is_zero() && (d.d[0] & 1) == 0 {
        d = d.shr_bits(1);
        s += 1;
    }
    for &a in &[2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29] {
        let ab = BigUint::from_u64(a);
        // pow_mod BigUint
        let mut base = ab.rem(n);
        let mut x = BigUint::one();
        let bits = d.bit_len();
        for b in 0..bits {
            if ((d.d[b / 64] >> (b % 64)) & 1) != 0 {
                x = x.mul_mod(&base, n);
            }
            if b + 1 < bits {
                base = base.mul_mod(&base, n);
            }
        }
        if x.is_one() || x == nm1 { continue; }
        let mut comp = true;
        for _ in 0..(s - 1) {
            x = x.mul_mod(&x, n);
            if x == nm1 { comp = false; break; }
        }
        if comp { return false; }
    }
    true
}

fn small_primes(limit: usize) -> Vec<u64> {
    let mut sieve = vec![true; limit + 1];
    let mut out = Vec::new();
    for i in 2..=limit {
        if sieve[i] {
            out.push(i as u64);
            let mut j = i * i;
            while j <= limit { sieve[j] = false; j += i; }
        }
    }
    out
}

fn tonelli_shanks(a: u64, p: u64) -> u64 {
    let a = a % p;
    if a == 0 { return 0; }
    if p == 2 { return a; }
    if (p & 3) == 3 { return pow_mod_u64(a, (p + 1) >> 2, p); }
    let mut q = p - 1;
    let s = q.trailing_zeros();
    q >>= s;
    let mut z = 2u64;
    while pow_mod_u64(z, (p - 1) >> 1, p) != p - 1 { z += 1; }
    let (mut m, mut c, mut t, mut r) = (s, pow_mod_u64(z, q, p), pow_mod_u64(a, q, p), pow_mod_u64(a, (q + 1) >> 1, p));
    while t != 1 {
        let mut i = 1u32;
        let mut tmp = ((t as u128 * t as u128) % p as u128) as u64;
        while tmp != 1 {
            tmp = ((tmp as u128 * tmp as u128) % p as u128) as u64;
            i += 1;
        }
        let b = pow_mod_u64(c, 1u64 << (m - i - 1), p);
        m = i;
        c = ((b as u128 * b as u128) % p as u128) as u64;
        t = ((t as u128 * c as u128) % p as u128) as u64;
        r = ((r as u128 * b as u128) % p as u128) as u64;
    }
    r
}

/// Fast (a * a) % m for 128-bit m (uses exact 256-bit product mod m via BigUint only if > u64)
#[inline(always)]
fn sq_mod_u128(a: u128, m: u128) -> u128 {
    if m <= u64::MAX as u128 {
        let a64 = (a % m) as u64;
        return ((a64 as u128 * a64 as u128) % m) as u128;
    }
    let a = a % m;
    // Split a = hi*2^64 + lo; exact 256-bit square then reduce mod m
    let lo = a as u64 as u128;
    let hi = (a >> 64) as u128;
    if hi == 0 {
        return (lo * lo) % m;
    }
    // Fallback to BigUint for >64-bit x (rare: only at >=144b N!)
    let ab = BigUint::from_u128(a);
    let mb = BigUint::from_u128(m);
    ab.mul(&ab).rem(&mb).to_u128()
}

/// Fast exact |P^2 - D| / A for P: u128 (< 2^90), D: BigUint (< 2^180), A: u128
/// Returns (neg: bool, abs_Q: u128). Zero heap allocation using stack [u64; 3]!
#[inline(always)]
fn exact_signed_quot_u192(p: u128, d_limbs: [u64; 3], a: u128) -> (bool, u128) {
    // Compute p^2 into [u64; 3] (valid for p < 2^95, i.e., N up to 190 bits!)
    let p0 = p as u64 as u128;
    let p1 = (p >> 64) as u128;
    let m00 = p0 * p0;
    let m01 = p0 * p1;
    let m11 = p1 * p1;
    let w0 = m00 as u64;
    let s1 = (m00 >> 64) + ((m01 as u64) as u128) * 2;
    let w1 = s1 as u64;
    let s2 = (s1 >> 64) + (m01 >> 64) * 2 + m11;
    let w2 = s2 as u64;

    // Compare [w0, w1, w2] vs d_limbs
    let cmp = if w2 != d_limbs[2] { w2.cmp(&d_limbs[2]) }
        else if w1 != d_limbs[1] { w1.cmp(&d_limbs[1]) }
        else { w0.cmp(&d_limbs[0]) };

    let (neg, diff) = match cmp {
        Ordering::Equal => return (false, 0),
        Ordering::Greater => {
            let (d0, b0) = w0.overflowing_sub(d_limbs[0]);
            let (d1a, b1a) = w1.overflowing_sub(d_limbs[1]);
            let (d1, b1b) = d1a.overflowing_sub(b0 as u64);
            let d2 = w2.wrapping_sub(d_limbs[2]).wrapping_sub((b1a || b1b) as u64);
            (false, [d0, d1, d2])
        }
        Ordering::Less => {
            let (d0, b0) = d_limbs[0].overflowing_sub(w0);
            let (d1a, b1a) = d_limbs[1].overflowing_sub(w1);
            let (d1, b1b) = d1a.overflowing_sub(b0 as u64);
            let d2 = d_limbs[2].wrapping_sub(w2).wrapping_sub((b1a || b1b) as u64);
            (true, [d0, d1, d2])
        }
    };

    // Exact division of diff[0..3] by a: u128 (known exact and quotient < 2^128)
    if diff[2] == 0 {
        let lo = (diff[0] as u128) | ((diff[1] as u128) << 64);
        return (neg, lo / a);
    }
    if a <= u64::MAX as u128 {
        let a64 = a;
        let q2 = (diff[2] as u128) / a64;
        let r2 = (diff[2] as u128) % a64;
        let cur1 = (r2 << 64) | (diff[1] as u128);
        let q1 = cur1 / a64;
        let r1 = cur1 % a64;
        let cur0 = (r1 << 64) | (diff[0] as u128);
        let q0 = cur0 / a64;
        debug_assert!(q2 == 0);
        return (neg, (q1 << 64) | q0);
    }
    // Fast 3-limb by 2-limb exact division (shift-normalize once)
    let mut v = a;
    let sh = v.leading_zeros();
    v <<= sh;
    let vh = (v >> 64) as u128;
    let vl = v as u64 as u128;
    let (u0, u1, u2, u3) = if sh == 0 {
        (diff[0] as u128, diff[1] as u128, diff[2] as u128, 0u128)
    } else if sh < 64 {
        let rsh = 64 - sh;
        (
            ((diff[0] << sh) as u128),
            (((diff[1] << sh) | (diff[0] >> rsh)) as u128),
            (((diff[2] << sh) | (diff[1] >> rsh)) as u128),
            ((diff[2] >> rsh) as u128),
        )
    } else {
        // Impossible since a > u64::MAX implies sh < 64
        unreachable!()
    };
    // Compute 2-limb quotient (q1, q0) using Knuth-D on (u3, u2, u1, u0) / (vh, vl)
    let mut u = [u0 as u64, u1 as u64, u2 as u64, u3 as u64];
    let mut q = [0u64; 2];
    const BASE: u128 = 1u128 << 64;
    for j in (0..2).rev() {
        let hi = u[j + 2] as u128;
        let lo = u[j + 1] as u128;
        let n2 = u[j] as u128;
        let num = (hi << 64) | lo;
        let mut qhat = if hi == vh { BASE - 1 } else { num / vh };
        let mut rhat = num - qhat * vh;
        while qhat == BASE || qhat * vl > ((rhat << 64) | n2) {
            qhat -= 1;
            rhat += vh;
            if rhat >= BASE { break; }
        }
        // subtract qhat * (vh, vl) from u[j..=j+2]
        let p0 = qhat * vl;
        let p1 = qhat * vh + (p0 >> 64);
        let t0 = (u[j] as i128) - ((p0 as u64) as i128);
        u[j] = t0 as u64;
        let b0 = -(t0 >> 64);
        let t1 = (u[j + 1] as i128) - ((p1 as u64) as i128) - b0;
        u[j + 1] = t1 as u64;
        let b1 = -(t1 >> 64);
        let t2 = (u[j + 2] as i128) - ((p1 >> 64) as i128) - b1;
        u[j + 2] = t2 as u64;
        if t2 < 0 {
            qhat -= 1;
            let s0 = (u[j] as u128) + vl;
            u[j] = s0 as u64;
            let s1 = (u[j + 1] as u128) + vh + (s0 >> 64);
            u[j + 1] = s1 as u64;
            u[j + 2] = u[j + 2].wrapping_add((s1 >> 64) as u64);
        }
        q[j] = qhat as u64;
    }
    (neg, (q[0] as u128) | ((q[1] as u128) << 64))
}

// ==================== Deterministic PRNG & Semiprime Generator ====================

struct Rng64(u64);
impl Rng64 {
    fn new(seed: u64) -> Self { Self(seed ^ 0x9E3779B97F4A7C15) }
    #[inline(always)]
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn gen_prime(&mut self, bits: usize) -> BigUint {
        loop {
            let nwords = (bits + 63) / 64;
            let mut d = vec![0u64; nwords];
            for i in 0..nwords { d[i] = self.next(); }
            let top_bits = bits - (nwords - 1) * 64;
            if top_bits < 64 {
                d[nwords - 1] &= (1u64 << top_bits) - 1;
            }
            d[nwords - 1] |= 1u64 << (top_bits - 1);
            d[0] |= 1;
            let mut c = BigUint { d };
            c.norm();
            if is_prime_big(&c) { return c; }
        }
    }
}

// ==================== Shared Knuth-Schroeppel, F_2 Solver, Relations ====================

fn choose_multiplier(n: &BigUint, primes: &[u64]) -> u64 {
    const CANDS: &[u64] = &[1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 23, 29, 30, 31, 33, 35, 37, 41, 42, 43, 55, 65, 77, 105];
    let mut best_k = 1u64;
    let mut best_sc = -1e9f64;
    for &k in CANDS {
        if gcd_u64(k, n.rem_u64(k)) > 1 { continue; }
        let d = n.mul_u64(k);
        let mut sc = -0.5 * (k as f64).ln();
        let r8 = d.d[0] & 7;
        if r8 == 1 { sc += 2.0 * 2.0f64.ln(); }
        else if r8 == 5 { sc += 0.5 * 2.0f64.ln(); }
        else if (r8 & 3) == 1 { sc += 2.0f64.ln(); }
        for &p in &primes[1..35.min(primes.len())] {
            let r = d.rem_u64(p);
            if r == 0 { sc += (p as f64).ln() / (p as f64); }
            else if pow_mod_u64(r, (p - 1) >> 1, p) == 1 {
                sc += 2.0 * (p as f64).ln() / (p as f64);
            }
        }
        if sc > best_sc { best_sc = sc; best_k = k; }
    }
    best_k
}

#[derive(Clone)]
struct Relation {
    x_mod_n: BigUint,
    // Sparse parity bits (indices into fb: 0 = -1, 1 = 2, 2.. = odd_fb)
    exps: Vec<(usize, u32)>, // (fb_idx, exponent)
    extra_y: BigUint,        // product of squared-out large primes mod N
}

/// Dense bitset Gaussian elimination over F_2 with full dependency recovery!
fn solve_f2_and_factor(n: &BigUint, fb: &[i64], rels: &[Relation]) -> Option<BigUint> {
    let ncols = fb.len();
    let nrows = rels.len();
    let w_col = (ncols + 63) / 64;
    let w_row = (nrows + 63) / 64;
    let mut pivots: Vec<Option<(Vec<u64>, Vec<u64>)>> = vec![None; ncols];

    for (r_idx, rel) in rels.iter().enumerate() {
        let mut mask = vec![0u64; w_col];
        for &(c, e) in &rel.exps {
            if (e & 1) != 0 {
                mask[c / 64] ^= 1u64 << (c % 64);
            }
        }
        let mut comb = vec![0u64; w_row];
        comb[r_idx / 64] = 1u64 << (r_idx % 64);

        let mut pivot_col: Option<usize> = None;
        'outer: for w in (0..w_col).rev() {
            while mask[w] != 0 {
                let b = 63 - mask[w].leading_zeros() as usize;
                let col = w * 64 + b;
                if let Some((ref pm, ref pc)) = pivots[col] {
                    for i in 0..=w { mask[i] ^= pm[i]; }
                    for i in 0..w_row { comb[i] ^= pc[i]; }
                } else {
                    pivot_col = Some(col);
                    break 'outer;
                }
            }
        }
        if let Some(col) = pivot_col {
            pivots[col] = Some((mask, comb));
        } else {
            // Reconstruct X and Y mod N
            let mut x_acc = BigUint::one();
            let mut y_acc = BigUint::one();
            let mut tot_exp = vec![0u64; ncols];
            for w in 0..w_row {
                let mut bits = comb[w];
                while bits != 0 {
                    let tz = bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    let idx = w * 64 + tz;
                    let r = &rels[idx];
                    x_acc = x_acc.mul_mod(&r.x_mod_n, n);
                    y_acc = y_acc.mul_mod(&r.extra_y, n);
                    for &(c, e) in &r.exps {
                        tot_exp[c] += e as u64;
                    }
                }
            }
            for c in 1..ncols {
                let e = tot_exp[c];
                debug_assert!((e & 1) == 0);
                if e > 0 {
                    let p_big = BigUint::from_u64(fb[c] as u64);
                    let pw = p_big.pow_mod_u64(e >> 1, n);
                    y_acc = y_acc.mul_mod(&pw, n);
                }
            }
            let diff = if BigUint::cmp_slice(&x_acc.d, &y_acc.d) != Ordering::Less {
                x_acc.sub(&y_acc)
            } else {
                y_acc.sub(&x_acc)
            };
            let g = BigUint::gcd(diff, n.clone());
            if !g.is_zero() && !g.is_one() && g != *n {
                return Some(g);
            }
            let sum = x_acc.add(&y_acc).rem(n);
            let g2 = BigUint::gcd(sum, n.clone());
            if !g2.is_zero() && !g2.is_one() && g2 != *n {
                return Some(g2);
            }
        }
    }
    None
}

// ==================== Bernstein Product / Remainder Tree ====================

fn build_product_big(nums: &[u64]) -> BigUint {
    if nums.is_empty() { return BigUint::one(); }
    let mut layer: Vec<BigUint> = nums.iter().map(|&x| BigUint::from_u64(x)).collect();
    while layer.len() > 1 {
        let mut nxt = Vec::with_capacity((layer.len() + 1) / 2);
        let mut i = 0;
        while i < layer.len() {
            if i + 1 < layer.len() {
                nxt.push(layer[i].mul(&layer[i + 1]));
            } else {
                nxt.push(layer[i].clone());
            }
            i += 2;
        }
        layer = nxt;
    }
    layer.pop().unwrap()
}

fn batch_smooth_cofactors(cands: &[u128], prod_p: &BigUint) -> Vec<u128> {
    let n = cands.len();
    if n == 0 { return Vec::new(); }
    // Level 1 directly pairs cands into BigUint products (skips allocating n leaf BigUints!)
    let mut tree: Vec<Vec<BigUint>> = Vec::new();
    let mut lvl1 = Vec::with_capacity((n + 1) / 2);
    let mut i = 0;
    while i < n {
        if i + 1 < n {
            let a = cands[i];
            let b = cands[i + 1];
            if a <= u64::MAX as u128 && b <= u64::MAX as u128 {
                lvl1.push(BigUint::from_u128(a * b));
            } else {
                lvl1.push(BigUint::from_u128(a).mul(&BigUint::from_u128(b)));
            }
        } else {
            lvl1.push(BigUint::from_u128(cands[i]));
        }
        i += 2;
    }
    tree.push(lvl1);
    while tree.last().unwrap().len() > 1 {
        let cur = tree.last().unwrap();
        let mut nxt = Vec::with_capacity((cur.len() + 1) / 2);
        let mut j = 0;
        while j < cur.len() {
            if j + 1 < cur.len() {
                nxt.push(cur[j].mul(&cur[j + 1]));
            } else {
                nxt.push(cur[j].clone());
            }
            j += 2;
        }
        tree.push(nxt);
    }
    let mut rems = vec![prod_p.rem(&tree.last().unwrap()[0])];
    for lvl in (0..tree.len() - 1).rev() {
        let nodes = &tree[lvl];
        let mut nxt = Vec::with_capacity(nodes.len());
        for (idx, node) in nodes.iter().enumerate() {
            nxt.push(rems[idx >> 1].rem(node));
        }
        rems = nxt;
    }
    // Descend directly to u128 leaves with zero-alloc rem_u128 + exact Iterated-GCD extraction!
    let mut out = Vec::with_capacity(n);
    for (idx, &x) in cands.iter().enumerate() {
        if x <= 1 {
            out.push(1);
            continue;
        }
        let parent_rem = &rems[idx >> 1];
        if x <= u64::MAX as u128 {
            let x64 = x as u64;
            let r64 = parent_rem.rem_u64(x64);
            let mut rem = x64;
            let mut g = gcd_u64(r64, rem);
            while g > 1 {
                rem /= g;
                g = gcd_u64(g, rem);
            }
            out.push(rem as u128);
        } else {
            let r128 = parent_rem.rem_u128(x);
            let mut rem = x;
            let mut g = gcd_u128(r128, rem);
            while g > 1 {
                rem /= g;
                g = gcd_u128(g, rem);
            }
            out.push(rem);
        }
    }
    out
}

// ==================== ALGORITHM 1: MitM-SIP-QFF (NEW!) ====================

fn gray_sums_u128(b_vec: &[u128], mod_a: u128, fix_first_pos: bool, target: Option<u128>, out: &mut Vec<u128>) {
    out.clear();
    let m = b_vec.len();
    let mut cur = 0u128;
    for &b in b_vec {
        cur += b;
        if cur >= mod_a { cur -= mod_a; }
    }
    let mut two_b = [0u128; 16];
    let mut signs = [1i8; 16];
    for i in 0..m {
        let t = b_vec[i] << 1;
        two_b[i] = if t >= mod_a { t - mod_a } else { t };
    }
    let n = if fix_first_pos { 1usize << (m - 1) } else { 1usize << m };
    out.reserve(n);
    let push_val = |c: u128, dst: &mut Vec<u128>| {
        if let Some(t) = target {
            dst.push(if t >= c { t - c } else { t + mod_a - c });
        } else {
            dst.push(c);
        }
    };
    push_val(cur, out);
    for g in 1..n {
        let bit = if fix_first_pos { g.trailing_zeros() as usize + 1 } else { g.trailing_zeros() as usize };
        if signs[bit] == 1 {
            cur = if cur >= two_b[bit] { cur - two_b[bit] } else { cur + mod_a - two_b[bit] };
            signs[bit] = -1;
        } else {
            cur += two_b[bit];
            if cur >= mod_a { cur -= mod_a; }
            signs[bit] = 1;
        }
        push_val(cur, out);
    }
}

struct MitmStats {
    k_sub: usize,
    pool_sz: usize,
    fb_len: usize,
    subsets: usize,
    cands: usize,
    avg_q_bits: f64,
    sqrt_d_bits: usize,
    rels: usize,
    dups: usize,
    t_collect_ms: f64,
    t_la_ms: f64,
    mem_kb_est: usize,
}

fn factor_mitm_sip_qff(n: &BigUint, b_bound: usize, c_target: usize, threads: usize) -> (Option<BigUint>, MitmStats) {
    let t0 = Instant::now();
    let all_p = small_primes(b_bound);
    let mult = choose_multiplier(n, &all_p);
    let d_big = n.mul_u64(mult);
    let sd_big = d_big.isqrt();
    let sd_u128 = sd_big.to_u128();
    let d_limbs = [
        *d_big.d.get(0).unwrap_or(&0),
        *d_big.d.get(1).unwrap_or(&0),
        *d_big.d.get(2).unwrap_or(&0),
    ];

    let mut fb: Vec<i64> = vec![-1, 2];
    let mut odd_fb: Vec<u64> = Vec::new();
    let mut roots: Vec<u64> = Vec::new();
    for &pr in &all_p[1..] {
        let rem = d_big.rem_u64(pr);
        if rem == 0 {
            let g = gcd_u64(pr, n.rem_u64(pr));
            if g > 1 {
                return (Some(BigUint::from_u64(g)), MitmStats {
                    k_sub: 0, pool_sz: 0, fb_len: fb.len(), subsets: 0, cands: 0,
                    avg_q_bits: 0.0, sqrt_d_bits: sd_big.bit_len(), rels: 0, dups: 0,
                    t_collect_ms: 0.0, t_la_ms: 0.0, mem_kb_est: 0,
                });
            }
            continue;
        }
        if pow_mod_u64(rem, (pr - 1) >> 1, pr) == 1 {
            fb.push(pr as i64);
            odd_fb.push(pr);
            roots.push(tonelli_shanks(rem, pr));
        }
    }
    let fb_len = fb.len();
    let prod_p = Arc::new(build_product_big(&odd_fb));
    let lp_bound = (b_bound as u128) * 100;
    let target_rels = fb_len + 16;

    // Pick optimal k_sub and pool_sz (keep pool_sz >= k_sub + 14 for <1% dups!)
    let mut k_sub = 8usize;
    for k in 8..=18 {
        let max_a_k = (sd_u128 >> 0).saturating_mul(1u128 << (k - 1)) / (c_target.max(1) as u128);
        let psz = odd_fb.len().min((k + 16).max(28));
        let mut prod = 1u128;
        let mut ok = true;
        for i in 0..k {
            let idx = i * (psz - 1) / (k - 1);
            match prod.checked_mul(odd_fb[idx] as u128) {
                Some(v) if v <= max_a_k => prod = v,
                _ => { ok = false; break; }
            }
        }
        if ok { k_sub = k; }
    }
    let max_a: u128 = {
        // Compute (sd * 2^(k_sub - 1)) / c_target using BigUint so no u128 overflow
        let num = sd_big.shl_bits(k_sub - 1);
        let q = num.div_rem(&BigUint::from_u64(c_target.max(1) as u64)).0;
        if q.d.len() > 2 { u128::MAX >> 2 } else { q.to_u128().min(u128::MAX >> 2) }
    };
    let mut pool_sz = odd_fb.len().min(k_sub + 14);
    let mut probe_rng = Rng64::new(12345);
    while pool_sz + 2 <= odd_fb.len().min(56) {
        let mut ok_cnt = 0;
        let mut idxs = Vec::with_capacity(k_sub);
        for _ in 0..40 {
            idxs.clear();
            while idxs.len() < k_sub {
                let x = (probe_rng.next() as usize) % (pool_sz + 2);
                if !idxs.contains(&x) { idxs.push(x); }
            }
            let mut prod = 1u128;
            let mut ok = true;
            for &i in &idxs {
                match prod.checked_mul(odd_fb[i] as u128) {
                    Some(v) if v <= max_a => prod = v,
                    _ => { ok = false; break; }
                }
            }
            if ok { ok_cnt += 1; }
        }
        if ok_cnt >= 12 { pool_sz += 2; } else { break; }
    }

    // Shared relation collector
    struct SharedState {
        rels: Vec<Relation>,
        partials: HashMap<u64, (BigUint, Vec<(usize, u32)>)>,
        seen_p: HashSet<u128>,
        dups: usize,
    }
    let shared = Arc::new(Mutex::new(SharedState {
        rels: Vec::with_capacity(target_rels + 32),
        partials: HashMap::new(),
        seen_p: HashSet::new(),
        dups: 0,
    }));
    let done = Arc::new(AtomicBool::new(false));
    let total_cands = Arc::new(AtomicUsize::new(0));
    let total_subsets = Arc::new(AtomicUsize::new(0));
    let total_q_bits = Arc::new(AtomicUsize::new(0));

    let odd_fb_arc = Arc::new(odd_fb);
    let roots_arc = Arc::new(roots);
    let n_arc = Arc::new(n.clone());

    let sd_bits = sd_big.bit_len();
    let mut handles = Vec::with_capacity(threads);
    for tid in 0..threads {
        let shared = Arc::clone(&shared);
        let done = Arc::clone(&done);
        let total_cands = Arc::clone(&total_cands);
        let total_subsets = Arc::clone(&total_subsets);
        let total_q_bits = Arc::clone(&total_q_bits);
        let odd_fb = Arc::clone(&odd_fb_arc);
        let roots = Arc::clone(&roots_arc);
        let prod_p = Arc::clone(&prod_p);
        let n_big = Arc::clone(&n_arc);

        handles.push(thread::spawn(move || {
            let mut rng = Rng64::new(0xA5A5_1234_5678_0001u64 ^ ((tid as u64 + 1) * 0x9E3779B97F4A7C15));
            let mut l_vec = Vec::with_capacity(1 << ((k_sub + 1) / 2));
            let mut r_vec = Vec::with_capacity(1 << (k_sub / 2));
            let mut r_ext: Vec<i128> = Vec::with_capacity(1 << (k_sub / 2) + 64);
            let mut b_vec = vec![0u128; k_sub];
            let mut s_idxs = vec![0usize; k_sub];

            // Match Bernstein batch size to prod_p bit-length so root mod shrinks immediately!
            let batch_sz: usize = ((prod_p.bit_len() / sd_bits.max(40)).clamp(32, 256)).next_power_of_two();
            struct CandMeta { p: u128, neg: bool, aq_odd: u128, tz: u32, s_idxs: [u16; 18], s_len: u8 }
            let mut batch_meta: Vec<CandMeta> = Vec::with_capacity(batch_sz + 64);
            let mut batch_nums: Vec<u128> = Vec::with_capacity(batch_sz + 64);
            let mut loc_cands = 0usize;
            let mut loc_subsets = 0usize;
            let mut loc_qbits = 0usize;

            let flush = |batch_meta: &mut Vec<CandMeta>, batch_nums: &mut Vec<u128>| {
                if batch_nums.is_empty() { return; }
                let cofs = batch_smooth_cofactors(batch_nums, &prod_p);
                let mut hits = Vec::new();
                for (meta, cof) in batch_meta.drain(..).zip(cofs.into_iter()) {
                    if cof == 1 || (cof <= lp_bound && cof <= u64::MAX as u128 && is_prime_u64(cof as u64)) {
                        hits.push((meta, cof as u64));
                    }
                }
                batch_nums.clear();
                if hits.is_empty() { return; }
                let mut st = shared.lock().unwrap();
                for (meta, cof) in hits {
                    if st.rels.len() >= target_rels {
                        done.store(true, AtomicOrdering::Relaxed);
                        break;
                    }
                    if !st.seen_p.insert(meta.p) {
                        st.dups += 1;
                        continue;
                    }
                    // Factor smooth_part = meta.aq_odd / cof over odd_fb
                    let mut exps_map: HashMap<usize, u32> = HashMap::new();
                    if meta.neg { exps_map.insert(0, 1); }
                    if meta.tz > 0 { exps_map.insert(1, meta.tz); }
                    for &si in &meta.s_idxs[..meta.s_len as usize] {
                        *exps_map.entry(si as usize + 2).or_insert(0) += 1;
                    }
                    let mut rem = meta.aq_odd / (cof as u128);
                    for (idx, &pr) in odd_fb.iter().enumerate() {
                        if rem == 1 || (pr as u128) * (pr as u128) > rem { break; }
                        let pu = pr as u128;
                        if rem % pu == 0 {
                            let mut c = 0u32;
                            while rem % pu == 0 { rem /= pu; c += 1; }
                            *exps_map.entry(idx + 2).or_insert(0) += c;
                        }
                    }
                    if rem > 1 {
                        // rem must be a prime in odd_fb (binary search!)
                        if let Ok(pos) = odd_fb.binary_search(&(rem as u64)) {
                            *exps_map.entry(pos + 2).or_insert(0) += 1;
                        } else {
                            continue; // defensive
                        }
                    }
                    let exps: Vec<(usize, u32)> = exps_map.into_iter().collect();
                    let p_mod_n = BigUint::from_u128(meta.p).rem(&n_big);
                    if cof == 1 {
                        st.rels.push(Relation { x_mod_n: p_mod_n, exps, extra_y: BigUint::one() });
                    } else if let Some((p2, exps2)) = st.partials.get(&cof).cloned() {
                        let mut m: HashMap<usize, u32> = HashMap::new();
                        for (c, e) in exps { *m.entry(c).or_insert(0) += e; }
                        for (c, e) in exps2 { *m.entry(c).or_insert(0) += e; }
                        let x_comb = p_mod_n.mul_mod(&p2, &n_big);
                        let y_extra = BigUint::from_u64(cof).rem(&n_big);
                        st.rels.push(Relation {
                            x_mod_n: x_comb,
                            exps: m.into_iter().collect(),
                            extra_y: y_extra,
                        });
                    } else {
                        st.partials.insert(cof, (p_mod_n, exps));
                    }
                }
                if st.rels.len() >= target_rels {
                    done.store(true, AtomicOrdering::Relaxed);
                }
            };

            let k_l = (k_sub + 1) / 2;
            while !done.load(AtomicOrdering::Relaxed) {
                // Sample random k_sub-subset with product A <= max_a
                let mut a_prod = 1u128;
                let mut found = false;
                for _ in 0..80 {
                    s_idxs.clear();
                    a_prod = 1;
                    let mut ok = true;
                    while s_idxs.len() < k_sub {
                        let x = (rng.next() as usize) % pool_sz;
                        if !s_idxs.contains(&x) {
                            match a_prod.checked_mul(odd_fb[x] as u128) {
                                Some(v) if v <= max_a => { a_prod = v; s_idxs.push(x); }
                                _ => { ok = false; break; }
                            }
                        }
                    }
                    if ok { found = true; break; }
                }
                if !found { break; }
                // CRT basis B_j = (roots[j] * (A/q_j) * inv((A/q_j) mod q_j, q_j)) mod A
                for j in 0..k_sub {
                    let si = s_idxs[j];
                    let pr = odd_fb[si];
                    let mi = a_prod / (pr as u128);
                    let inv = mod_inv_u64((mi % (pr as u128)) as u64, pr);
                    let coeff = ((roots[si] as u128 * inv as u128) % (pr as u128)) as u128;
                    b_vec[j] = coeff * mi; // strictly < A!
                }
                let delta = ((c_target as u128 * a_prod) >> k_sub).max(1).min(sd_u128 - 1);
                let sd_mod_a = sd_u128 % a_prod;
                gray_sums_u128(&b_vec[..k_l], a_prod, true, None, &mut l_vec);
                gray_sums_u128(&b_vec[k_l..], a_prod, false, Some(sd_mod_a), &mut r_vec);
                l_vec.sort_unstable();
                r_vec.sort_unstable();

                // Circular two-pointer merge using i128 (safe since A <= 2^125)
                r_ext.clear();
                let a_i = a_prod as i128;
                let d_i = delta as i128;
                let hi_wrap = a_prod - delta;
                for &v in r_vec.iter() {
                    if v >= hi_wrap { r_ext.push((v as i128) - a_i); }
                }
                for &v in r_vec.iter() { r_ext.push(v as i128); }
                for &v in r_vec.iter() {
                    if v <= delta { r_ext.push((v as i128) + a_i); }
                }
                let m_r = r_ext.len();
                let mut lo = 0usize;
                let mut hi = 0usize;
                loc_subsets += 1;

                for &lv in &l_vec {
                    let lv_i = lv as i128;
                    let lo_b = lv_i - d_i;
                    let hi_b = lv_i + d_i;
                    while lo < m_r && r_ext[lo] < lo_b { lo += 1; }
                    if hi < lo { hi = lo; }
                    while hi < m_r && r_ext[hi] <= hi_b { hi += 1; }
                    for j in lo..hi {
                        let r = lv_i - r_ext[j]; // in [-delta, +delta]
                        let p_i = (sd_u128 as i128) + r;
                        if p_i <= 0 { continue; }
                        let p = p_i as u128;
                        let (neg, aq) = exact_signed_quot_u192(p, d_limbs, a_prod);
                        if aq == 0 { continue; }
                        loc_qbits += (128 - aq.leading_zeros()) as usize;
                        loc_cands += 1;
                        let tz = aq.trailing_zeros();
                        let aq_odd = aq >> tz;
                        let mut s_arr = [0u16; 18];
                        for (idx_k, &si) in s_idxs.iter().enumerate() { s_arr[idx_k] = si as u16; }
                        batch_meta.push(CandMeta { p, neg, aq_odd, tz, s_idxs: s_arr, s_len: k_sub as u8 });
                        batch_nums.push(aq_odd);
                        if batch_nums.len() >= batch_sz {
                            flush(&mut batch_meta, &mut batch_nums);
                            if done.load(AtomicOrdering::Relaxed) { break; }
                        }
                    }
                    if done.load(AtomicOrdering::Relaxed) { break; }
                }
            }
            flush(&mut batch_meta, &mut batch_nums);
            total_cands.fetch_add(loc_cands, AtomicOrdering::Relaxed);
            total_subsets.fetch_add(loc_subsets, AtomicOrdering::Relaxed);
            total_q_bits.fetch_add(loc_qbits, AtomicOrdering::Relaxed);
        }));
    }
    for h in handles { h.join().unwrap(); }

    let t_collect = t0.elapsed().as_secs_f64() * 1000.0;
    let st = shared.lock().unwrap();
    let t_la0 = Instant::now();
    let fac = solve_f2_and_factor(n, &fb, &st.rels);
    let t_la = t_la0.elapsed().as_secs_f64() * 1000.0;

    let cands = total_cands.load(AtomicOrdering::Relaxed);
    let qbits = total_q_bits.load(AtomicOrdering::Relaxed);
    let mitm_bytes = ((1usize << ((k_sub + 1) / 2)) + (1usize << (k_sub / 2)) * 2) * 16 + 256 * 32;
    let stats = MitmStats {
        k_sub, pool_sz, fb_len,
        subsets: total_subsets.load(AtomicOrdering::Relaxed),
        cands,
        avg_q_bits: qbits as f64 / (cands.max(1) as f64),
        sqrt_d_bits: sd_big.bit_len(),
        rels: st.rels.len(),
        dups: st.dups,
        t_collect_ms: t_collect,
        t_la_ms: t_la,
        mem_kb_est: (mitm_bytes + prod_p.d.len() * 8) / 1024 + 1,
    };
    (fac, stats)
}

// ==================== ALGORITHM 2: Native Rust SIQS (+ 1LP) Baseline ====================

struct SiqsStats {
    fb_len: usize,
    polys: usize,
    sieve_pts: usize,
    rels: usize,
    t_collect_ms: f64,
    t_la_ms: f64,
    mem_kb_est: usize,
}

fn factor_siqs(n: &BigUint, b_bound: usize, m_sieve: usize, threads: usize) -> (Option<BigUint>, SiqsStats) {
    let t0 = Instant::now();
    let all_p = small_primes(b_bound);
    let mult = choose_multiplier(n, &all_p);
    let d_big = n.mul_u64(mult);
    let sd_big = d_big.isqrt();
    let sd_u128 = sd_big.to_u128();
    let d_limbs = [
        *d_big.d.get(0).unwrap_or(&0),
        *d_big.d.get(1).unwrap_or(&0),
        *d_big.d.get(2).unwrap_or(&0),
    ];

    let mut fb: Vec<i64> = vec![-1, 2];
    let mut odd_fb: Vec<u64> = Vec::new();
    let mut roots: Vec<u64> = Vec::new();
    let mut logs: Vec<u8> = Vec::new();
    for &pr in &all_p[1..] {
        let rem = d_big.rem_u64(pr);
        if rem == 0 {
            let g = gcd_u64(pr, n.rem_u64(pr));
            if g > 1 {
                return (Some(BigUint::from_u64(g)), SiqsStats {
                    fb_len: fb.len(), polys: 0, sieve_pts: 0, rels: 0,
                    t_collect_ms: 0.0, t_la_ms: 0.0, mem_kb_est: 0,
                });
            }
            continue;
        }
        if pow_mod_u64(rem, (pr - 1) >> 1, pr) == 1 {
            fb.push(pr as i64);
            odd_fb.push(pr);
            roots.push(tonelli_shanks(rem, pr));
            logs.push(((pr as f64).log2() * 2.0).round() as u8);
        }
    }
    let fb_len = fb.len();
    let target_rels = fb_len + 16;
    let lp_bound = (b_bound as u128) * 100;

    // Optimal A ~ sqrt(2*D) / M
    let target_a_f = (sd_u128 as f64) * 1.41421356 / (m_sieve as f64);
    let target_a = (target_a_f as u128).max(1000);
    // Pick s factors of A around optimal prime size target_a^(1/s)
    let mut s_facs = 3usize;
    for s in 3..=7 {
        let p_est = (target_a as f64).powf(1.0 / s as f64);
        if p_est >= 400.0 && p_est <= 2500.0 { s_facs = s; break; }
    }
    let p_target = (target_a as f64).powf(1.0 / s_facs as f64) as u64;
    // Indices in odd_fb near p_target
    let mut mid = odd_fb.partition_point(|&p| p < p_target);
    mid = mid.clamp(s_facs + 2, odd_fb.len().saturating_sub(s_facs + 2));
    let a_lo = mid.saturating_sub(28).max(4);
    let a_hi = (mid + 28).min(odd_fb.len());

    // Sieve threshold: log2(|F(x)|) ~ log2(M * sqrt(D) / sqrt(2)) - slack (for 1LP + small primes)
    let max_val_bits = ((m_sieve as f64).log2() + (sd_big.bit_len() as f64) - 0.5) as f64;
    let lp_bits = (lp_bound as f64).log2();
    let thresh: u8 = (((max_val_bits - lp_bits - 3.5).max(8.0)) * 2.0) as u8;

    struct SharedState {
        rels: Vec<Relation>,
        partials: HashMap<u64, (BigUint, Vec<(usize, u32)>)>,
        seen_x: HashSet<u128>,
    }
    let shared = Arc::new(Mutex::new(SharedState {
        rels: Vec::with_capacity(target_rels + 32),
        partials: HashMap::new(),
        seen_x: HashSet::new(),
    }));
    let done = Arc::new(AtomicBool::new(false));
    let total_polys = Arc::new(AtomicUsize::new(0));
    let total_pts = Arc::new(AtomicUsize::new(0));

    let odd_fb_arc = Arc::new(odd_fb);
    let roots_arc = Arc::new(roots);
    let logs_arc = Arc::new(logs);
    let n_arc = Arc::new(n.clone());

    let sd_bits = sd_big.bit_len();
    let mut handles = Vec::with_capacity(threads);
    for tid in 0..threads {
        let shared = Arc::clone(&shared);
        let done = Arc::clone(&done);
        let total_polys = Arc::clone(&total_polys);
        let total_pts = Arc::clone(&total_pts);
        let odd_fb = Arc::clone(&odd_fb_arc);
        let roots = Arc::clone(&roots_arc);
        let logs = Arc::clone(&logs_arc);
        let n_big = Arc::clone(&n_arc);

        handles.push(thread::spawn(move || {
            let mut rng = Rng64::new(0x51A5_ABCD_1234_9999u64 ^ ((tid as u64 + 1) * 0xBF58476D1CE4E5B9));
            let s_len = 2 * m_sieve;
            let mut sieve = vec![0u8; s_len];
            let nfb = odd_fb.len();
            let mut soln1 = vec![0u64; nfb];
            let mut soln2 = vec![0u64; nfb];
            let mut a_inv = vec![0u64; nfb];
            let mut b_ainv = vec![vec![0u64; nfb]; s_facs];
            let mut b_terms = vec![0i128; s_facs];
            let mut a_idxs = vec![0usize; s_facs];
            let mut loc_polys = 0usize;
            let mut loc_pts = 0usize;

            // Skip tiny primes (< 17) in sieve array (standard SIQS optimization, absorbed in slack)
            let sieve_start = odd_fb.partition_point(|&p| p < 17);

            while !done.load(AtomicOrdering::Relaxed) {
                // Choose random s_facs distinct primes near p_target
                a_idxs.clear();
                let mut a_u128 = 1u128;
                let span = (a_hi - a_lo).max(s_facs);
                while a_idxs.len() < s_facs {
                    let x = a_lo + ((rng.next() as usize) % span);
                    if x < nfb && !a_idxs.contains(&x) {
                        a_idxs.push(x);
                        a_u128 *= odd_fb[x] as u128;
                    }
                }
                let a_i128 = a_u128 as i128;

                // Compute B_j terms (CRT)
                let mut b_curr: i128 = 0;
                for j in 0..s_facs {
                    let idx = a_idxs[j];
                    let q = odd_fb[idx];
                    let mi = a_u128 / (q as u128);
                    let inv = mod_inv_u64((mi % q as u128) as u64, q);
                    let gamma = ((roots[idx] as u128 * inv as u128) % q as u128) as u64;
                    let gamma_s = if gamma > q / 2 { q - gamma } else { gamma };
                    let bj = (mi * gamma_s as u128) as i128;
                    b_terms[j] = bj;
                    b_curr += bj;
                }

                // Precompute a_inv[p], b_ainv[j][p], initial soln1/soln2
                let m_i64 = m_sieve as i64;
                for i in sieve_start..nfb {
                    let p = odd_fb[i];
                    let a_mod_p = (a_u128 % p as u128) as u64;
                    if a_mod_p == 0 {
                        a_inv[i] = 0;
                        continue;
                    }
                    let inv = mod_inv_u64(a_mod_p, p);
                    a_inv[i] = inv;
                    for j in 0..s_facs {
                        let bjm = (b_terms[j].rem_euclid(p as i128)) as u64;
                        b_ainv[j][i] = ((2u128 * bjm as u128 * inv as u128) % p as u128) as u64;
                    }
                    let b_mod_p = (b_curr.rem_euclid(p as i128)) as u64;
                    let r = roots[i];
                    let d1 = if r >= b_mod_p { r - b_mod_p } else { r + p - b_mod_p };
                    let d2 = if p - r >= b_mod_p { p - r - b_mod_p } else { 2 * p - r - b_mod_p };
                    let x1 = ((inv as u128 * d1 as u128) % p as u128) as u64;
                    let x2 = ((inv as u128 * d2 as u128) % p as u128) as u64;
                    soln1[i] = ((x1 as i64 + m_i64).rem_euclid(p as i64)) as u64;
                    soln2[i] = ((x2 as i64 + m_i64).rem_euclid(p as i64)) as u64;
                }

                let num_gray = 1usize << (s_facs - 1);
                let mut signs = [1i8; 8];
                for g_idx in 0..num_gray {
                    if done.load(AtomicOrdering::Relaxed) { break; }
                    sieve.fill(0);
                    for i in sieve_start..nfb {
                        if a_inv[i] == 0 { continue; }
                        let p = odd_fb[i] as usize;
                        let lg = logs[i];
                        let mut j1 = soln1[i] as usize;
                        while j1 < s_len {
                            sieve[j1] = sieve[j1].wrapping_add(lg);
                            j1 += p;
                        }
                        let mut j2 = soln2[i] as usize;
                        while j2 < s_len {
                            sieve[j2] = sieve[j2].wrapping_add(lg);
                            j2 += p;
                        }
                    }
                    loc_polys += 1;
                    loc_pts += s_len;

                    // Scan sieve survivors
                    let mut local_hits = Vec::new();
                    for pos in 0..s_len {
                        if sieve[pos] < thresh { continue; }
                        let x = (pos as i128) - (m_sieve as i128);
                        // Compute P = A*x + B (exact i128), then Q = (P^2 - D)/A via exact_signed_quot_u192!
                        let p_signed = a_i128 * x + b_curr;
                        let p_abs = p_signed.unsigned_abs();
                        let (neg, aq) = exact_signed_quot_u192(p_abs, d_limbs, a_u128);
                        if aq == 0 { continue; }
                        let tz = aq.trailing_zeros();
                        let mut rem = aq >> tz;
                        let mut exps: Vec<(usize, u32)> = Vec::with_capacity(20);
                        if neg { exps.push((0, 1)); }
                        if tz > 0 { exps.push((1, tz)); }
                        for &ai in &a_idxs { exps.push((ai + 2, 1)); }
                        for (idx, &pr) in odd_fb.iter().enumerate() {
                            if rem == 1 || (pr as u128) * (pr as u128) > rem { break; }
                            let pu = pr as u128;
                            if rem % pu == 0 {
                                let mut c = 0u32;
                                while rem % pu == 0 { rem /= pu; c += 1; }
                                exps.push((idx + 2, c));
                            }
                        }
                        let mut cof = 1u64;
                        if rem > 1 {
                            if rem <= b_bound as u128 {
                                if let Ok(pos_p) = odd_fb.binary_search(&(rem as u64)) {
                                    exps.push((pos_p + 2, 1));
                                } else { continue; }
                            } else if rem <= lp_bound && rem <= u64::MAX as u128 && is_prime_u64(rem as u64) {
                                cof = rem as u64;
                            } else {
                                continue;
                            }
                        }
                        local_hits.push((p_abs, exps, cof));
                    }

                    if !local_hits.is_empty() {
                        let mut st = shared.lock().unwrap();
                        for (p_abs, raw_exps, cof) in local_hits {
                            if st.rels.len() >= target_rels {
                                done.store(true, AtomicOrdering::Relaxed);
                                break;
                            }
                            if !st.seen_x.insert(p_abs) { continue; }
                            // Merge duplicate indices (e.g. a_idxs also dividing Q)
                            let mut m: HashMap<usize, u32> = HashMap::new();
                            for (c, e) in raw_exps { *m.entry(c).or_insert(0) += e; }
                            let exps: Vec<(usize, u32)> = m.into_iter().collect();
                            let p_mod_n = BigUint::from_u128(p_abs).rem(&n_big);
                            if cof == 1 {
                                st.rels.push(Relation { x_mod_n: p_mod_n, exps, extra_y: BigUint::one() });
                            } else if let Some((p2, exps2)) = st.partials.get(&cof).cloned() {
                                let mut mc: HashMap<usize, u32> = HashMap::new();
                                for (c, e) in exps { *mc.entry(c).or_insert(0) += e; }
                                for (c, e) in exps2 { *mc.entry(c).or_insert(0) += e; }
                                let x_comb = p_mod_n.mul_mod(&p2, &n_big);
                                let y_extra = BigUint::from_u64(cof).rem(&n_big);
                                st.rels.push(Relation {
                                    x_mod_n: x_comb,
                                    exps: mc.into_iter().collect(),
                                    extra_y: y_extra,
                                });
                            } else {
                                st.partials.insert(cof, (p_mod_n, exps));
                            }
                        }
                        if st.rels.len() >= target_rels {
                            done.store(true, AtomicOrdering::Relaxed);
                        }
                    }

                    // Gray-code update to next B and roots
                    if g_idx + 1 < num_gray {
                        let bit = (g_idx + 1).trailing_zeros() as usize + 1; // 1..s_facs-1
                        let sign_was_pos = signs[bit] == 1;
                        if sign_was_pos {
                            b_curr -= 2 * b_terms[bit];
                            signs[bit] = -1;
                        } else {
                            b_curr += 2 * b_terms[bit];
                            signs[bit] = 1;
                        }
                        let ba = &b_ainv[bit];
                        for i in sieve_start..nfb {
                            if a_inv[i] == 0 { continue; }
                            let p = odd_fb[i];
                            let d = ba[i];
                            if sign_was_pos {
                                // B decreased by 2*B_bit -> roots increase by 2*B_bit*a_inv
                                let mut s1 = soln1[i] + d; if s1 >= p { s1 -= p; }
                                let mut s2 = soln2[i] + d; if s2 >= p { s2 -= p; }
                                soln1[i] = s1; soln2[i] = s2;
                            } else {
                                let s1 = if soln1[i] >= d { soln1[i] - d } else { soln1[i] + p - d };
                                let s2 = if soln2[i] >= d { soln2[i] - d } else { soln2[i] + p - d };
                                soln1[i] = s1; soln2[i] = s2;
                            }
                        }
                    }
                }
            }
            total_polys.fetch_add(loc_polys, AtomicOrdering::Relaxed);
            total_pts.fetch_add(loc_pts, AtomicOrdering::Relaxed);
        }));
    }
    for h in handles { h.join().unwrap(); }

    let t_collect = t0.elapsed().as_secs_f64() * 1000.0;
    let st = shared.lock().unwrap();
    let t_la0 = Instant::now();
    let fac = solve_f2_and_factor(n, &fb, &st.rels);
    let t_la = t_la0.elapsed().as_secs_f64() * 1000.0;

    let mem_bytes = 2 * m_sieve + odd_fb_arc.len() * (3 + s_facs) * 8;
    let stats = SiqsStats {
        fb_len,
        polys: total_polys.load(AtomicOrdering::Relaxed),
        sieve_pts: total_pts.load(AtomicOrdering::Relaxed),
        rels: st.rels.len(),
        t_collect_ms: t_collect,
        t_la_ms: t_la,
        mem_kb_est: mem_bytes / 1024 + 1,
    };
    (fac, stats)
}

fn verify_factor(n: &BigUint, fac: &Option<BigUint>) -> bool {
    if let Some(f) = fac {
        !f.is_zero() && !f.is_one() && f != n && n.rem(f).is_zero()
    } else {
        false
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.iter().any(|a| a == "--180") {
        let bits = 180usize;
        let trials = 2usize;
        let mut rng = Rng64::new(202600 + bits as u64);
        let mut s_ms = 0.0;
        let mut s_ok = 0usize;
        let mut s_pts = 0usize;
        let mut s_mem = 0usize;
        for _ in 0..trials {
            let p = rng.gen_prime(bits / 2);
            let q = rng.gen_prime(bits - bits / 2);
            let n = p.mul(&q);
            let (fs, ss) = factor_siqs(&n, 28000, 98304, 8);
            if verify_factor(&n, &fs) { s_ok += 1; }
            s_ms += ss.t_collect_ms + ss.t_la_ms;
            s_pts += ss.sieve_pts;
            s_mem = ss.mem_kb_est;
        }
        println!("180-bit 8T CPU SIQS: {:.1} ms ({}/{}) | pts={} | mem={} KB/thread",
            s_ms / trials as f64, s_ok, trials, s_pts / trials, s_mem);
        return;
    }
    println!("=== Native Rust Subexponential Benchmark: MitM-SIP-QFF vs SIQS (100-160 bits) ===");
    println!("Note: Both share identical Knuth-Schroeppel multiplier, 1LP matcher, and F_2 solver.\n");

    // (bits, trials, B_mitm, C_mitm, B_siqs, M_siqs)
    let configs = [
        (100usize, 8usize, 1400usize, 64usize, 1400usize, 16384usize),
        (112,      6,      2200,      96,      2200,      24576),
        (128,      5,      3800,      128,     3800,      32768),
        (144,      3,      6800,      192,     6800,      49152),
        (160,      2,      12000,     256,     12000,     65536),
    ];

    println!("--- Regime A: Single-Thread Balanced Semiprimes (100-160 bits) ---");
    println!("{:>4} | {:>6} | {:>10} | {:>10} | {:>8} | {:>10} | {:>11} | {:>7} | {:>8}",
        "Bits", "OK", "MitM mean", "SIQS mean", "avg|Q|", "MitM cands", "SIQS pts", "CandRed", "MitM/SIQ");
    println!("{}", "-".repeat(98));

    let mut saved_cases: Vec<(usize, Vec<BigUint>)> = Vec::new();

    for &(bits, trials, b_m, c_m, b_s, m_s) in &configs {
        let mut rng = Rng64::new(202600 + bits as u64);
        let mut cases = Vec::with_capacity(trials);
        for _ in 0..trials {
            let p = rng.gen_prime(bits / 2);
            let q = rng.gen_prime(bits - bits / 2);
            cases.push(p.mul(&q));
        }

        let mut m_ms = 0.0;
        let mut s_ms = 0.0;
        let mut m_ok = 0usize;
        let mut s_ok = 0usize;
        let mut m_cands = 0usize;
        let mut s_pts = 0usize;
        let mut m_qbits = 0.0;
        let mut m_sdbits = 0usize;
        let mut m_dups = 0usize;
        let mut m_mem = 0usize;
        let mut s_mem = 0usize;

        for n in &cases {
            let (fm, sm) = factor_mitm_sip_qff(n, b_m, c_m, 1);
            if verify_factor(n, &fm) { m_ok += 1; }
            m_ms += sm.t_collect_ms + sm.t_la_ms;
            m_cands += sm.cands;
            m_qbits += sm.avg_q_bits;
            m_sdbits = sm.sqrt_d_bits;
            m_dups += sm.dups;
            m_mem = sm.mem_kb_est;

            let (fs, ss) = factor_siqs(n, b_s, m_s, 1);
            if verify_factor(n, &fs) { s_ok += 1; }
            s_ms += ss.t_collect_ms + ss.t_la_ms;
            s_pts += ss.sieve_pts;
            s_mem = ss.mem_kb_est;
        }
        let m_avg = m_ms / trials as f64;
        let s_avg = s_ms / trials as f64;
        let cand_red = (s_pts as f64) / (m_cands.max(1) as f64);
        println!("{:>4} | {:>2}/{:<2} | {:>7.1} ms | {:>7.1} ms | {:>4.1}/{:<2}b | {:>10} | {:>11} | {:>6.1}x | {:>7.2}x  (dups:{}, mem:{}KB vs {}KB)",
            bits, m_ok, s_ok, m_avg, s_avg, m_qbits / trials as f64, m_sdbits,
            m_cands / trials, s_pts / trials, cand_red, s_avg / m_avg.max(0.01),
            m_dups / trials, m_mem, s_mem);

        if bits == 128 || bits == 144 || bits == 160 {
            saved_cases.push((bits, cases));
        }
    }

    println!("\n--- Regime B: Real Multi-Thread OS Scaling (1 vs 4 vs 8 Threads) ---");
    for (bits, cases) in &saved_cases {
        let (_, _, b_m, c_m, b_s, m_s) = configs.iter().find(|c| c.0 == *bits).unwrap();
        println!("{}-bit ({} trials):", bits, cases.len());
        for &th in &[1usize, 4, 8] {
            let mut m_ms = 0.0;
            let mut s_ms = 0.0;
            let mut m_ok = 0usize;
            let mut s_ok = 0usize;
            for n in cases {
                let (fm, sm) = factor_mitm_sip_qff(n, *b_m, *c_m, th);
                if verify_factor(n, &fm) { m_ok += 1; }
                m_ms += sm.t_collect_ms + sm.t_la_ms;

                let (fs, ss) = factor_siqs(n, *b_s, *m_s, th);
                if verify_factor(n, &fs) { s_ok += 1; }
                s_ms += ss.t_collect_ms + ss.t_la_ms;
            }
            println!("  {:>2} threads: MitM-SIP-QFF = {:>7.1} ms ({}/{}) | SIQS = {:>7.1} ms ({}/{}) | SIQS/MitM = {:.2}x",
                th, m_ms / cases.len() as f64, m_ok, cases.len(),
                s_ms / cases.len() as f64, s_ok, cases.len(),
                (s_ms / m_ms.max(0.01)));
        }
    }
}
