use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Instant;

// ---------- Fast PRNG (SplitMix64) ----------
struct Rng(u64);
impl Rng {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    fn gen_bits(&mut self, bits: u32) -> u128 {
        if bits <= 64 {
            let mask = if bits == 64 { u64::MAX } else { (1u64 << bits) - 1 };
            ((self.next_u64() & mask) | (1u64 << (bits - 1)) | 1) as u128
        } else {
            let hi_bits = bits - 64;
            let hi_mask = (1u64 << hi_bits) - 1;
            let hi = (self.next_u64() & hi_mask) | (1u64 << (hi_bits - 1));
            let lo = self.next_u64() | 1;
            ((hi as u128) << 64) | (lo as u128)
        }
    }
}

// ---------- Exact u128 / u64 number theory helpers ----------
#[inline(always)]
fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

#[inline(always)]
fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

#[inline(always)]
fn isqrt_u64(n: u64) -> u64 {
    if n == 0 {
        return 0;
    }
    let mut x = (n as f64).sqrt() as u64;
    // Exact correction for any u64
    while (x as u128 + 1) * (x as u128 + 1) <= n as u128 {
        x += 1;
    }
    while (x as u128) * (x as u128) > n as u128 {
        x -= 1;
    }
    x
}

fn isqrt_u128(n: u128) -> u128 {
    if n < 2 {
        return n;
    }
    let shift = (128 - n.leading_zeros() + 1) / 2;
    let mut x = 1u128 << shift;
    loop {
        let y = (x + n / x) >> 1;
        if y >= x {
            return x;
        }
        x = y;
    }
}

/// Exact (a * b) % m for 128-bit m < 2^126 (avoids u128 overflow via split/double-and-add).
#[inline(always)]
fn mul_mod_u128(a: u128, b: u128, m: u128) -> u128 {
    let mut x = a % m;
    let mut y = b % m;
    // Fast path when product fits in u128
    if (x | y) <= u64::MAX as u128 {
        return (x * y) % m;
    }
    let mut res: u128 = 0;
    while y > 0 {
        if (y & 1) != 0 {
            res += x;
            if res >= m {
                res -= m;
            }
        }
        x <<= 1;
        if x >= m {
            x -= m;
        }
        y >>= 1;
    }
    res
}

fn pow_mod_u128(mut base: u128, mut exp: u128, m: u128) -> u128 {
    let mut res = 1u128;
    base %= m;
    while exp > 0 {
        if (exp & 1) != 0 {
            res = mul_mod_u128(res, base, m);
        }
        base = mul_mod_u128(base, base, m);
        exp >>= 1;
    }
    res
}

fn pow_mod_u64(base: u64, mut exp: u64, m: u64) -> u64 {
    let mut res = 1u128;
    let mut b = (base % m) as u128;
    let mm = m as u128;
    while exp > 0 {
        if (exp & 1) != 0 {
            res = (res * b) % mm;
        }
        b = (b * b) % mm;
        exp >>= 1;
    }
    res as u64
}

fn mod_inv_u64(a: u64, m: u64) -> u64 {
    let (mut t, mut new_t) = (0i128, 1i128);
    let (mut r, mut new_r) = (m as i128, (a % m) as i128);
    while new_r != 0 {
        let q = r / new_r;
        let tmp_t = t - q * new_t;
        t = new_t;
        new_t = tmp_t;
        let tmp_r = r - q * new_r;
        r = new_r;
        new_r = tmp_r;
    }
    if t < 0 {
        t += m as i128;
    }
    t as u64
}

fn is_prime_u128(n: u128) -> bool {
    if n < 2 {
        return false;
    }
    const SMALL: [u128; 12] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37];
    for &p in &SMALL {
        if n == p {
            return true;
        }
        if n % p == 0 {
            return false;
        }
    }
    let mut d = n - 1;
    let mut s = 0u32;
    while (d & 1) == 0 {
        d >>= 1;
        s += 1;
    }
    for &a in &SMALL {
        let mut x = pow_mod_u128(a, d, n);
        if x == 1 || x == n - 1 {
            continue;
        }
        let mut comp = true;
        for _ in 1..s {
            x = mul_mod_u128(x, x, n);
            if x == n - 1 {
                comp = false;
                break;
            }
        }
        if comp {
            return false;
        }
    }
    true
}

fn rand_prime(bits: u32, rng: &mut Rng) -> u128 {
    loop {
        let x = rng.gen_bits(bits);
        if is_prime_u128(x) {
            return x;
        }
    }
}

// ---------- Precomputed QR masks & small primes ----------
const fn make_qr_mask(m: u64) -> u64 {
    let mut mask = 0u64;
    let mut i = 0u64;
    while i < m {
        mask |= 1u64 << ((i * i) % m);
        i += 1;
    }
    mask
}

const QR64: u64 = make_qr_mask(64);
const QR63: u64 = make_qr_mask(63);
// Use u128 for QR65 so bit 64 (8^2 = 64 mod 65) is included accurately!
const fn make_qr_mask_128(m: u64) -> u128 {
    let mut mask = 0u128;
    let mut i = 0u64;
    while i < m {
        mask |= 1u128 << ((i * i) % m);
        i += 1;
    }
    mask
}
const QR65: u128 = make_qr_mask_128(65);
const QR11: u64 = make_qr_mask(11);

#[inline(always)]
fn is_sq_u64(q: u64) -> Option<u64> {
    if ((QR64 >> (q & 63)) & 1) == 0 {
        return None;
    }
    if ((QR63 >> (q % 63)) & 1) == 0 {
        return None;
    }
    if ((QR65 >> (q % 65)) & 1) == 0 {
        return None;
    }
    if ((QR11 >> (q % 11)) & 1) == 0 {
        return None;
    }
    let w = isqrt_u64(q);
    if w * w == q {
        Some(w)
    } else {
        None
    }
}

#[inline(always)]
fn is_odd_sq_u64(q: u64) -> Option<u64> {
    // Caller already knows q % 8 == 1 (so QR8 holds)
    if ((QR63 >> (q % 63)) & 1) == 0 {
        return None;
    }
    if ((QR65 >> (q % 65)) & 1) == 0 {
        return None;
    }
    if ((QR11 >> (q % 11)) & 1) == 0 {
        return None;
    }
    let w = isqrt_u64(q);
    if w * w == q {
        Some(w)
    } else {
        None
    }
}

fn small_odd_primes(limit: usize) -> Vec<u64> {
    let mut is_p = vec![true; limit];
    let mut out = Vec::new();
    for i in 2..limit {
        if is_p[i] {
            if i > 2 {
                out.push(i as u64);
            }
            let mut j = i * i;
            while j < limit {
                is_p[j] = false;
                j += i;
            }
        }
    }
    out
}

fn tonelli_shanks(a: u64, p: u64) -> u64 {
    let a = a % p;
    if a == 0 {
        return 0;
    }
    if (p & 3) == 3 {
        return pow_mod_u64(a, (p + 1) >> 2, p);
    }
    let mut q = p - 1;
    let mut s = 0u32;
    while (q & 1) == 0 {
        q >>= 1;
        s += 1;
    }
    let mut z = 2u64;
    while pow_mod_u64(z, (p - 1) >> 1, p) != p - 1 {
        z += 1;
    }
    let mut m = s;
    let mut c = pow_mod_u64(z, q, p);
    let mut t = pow_mod_u64(a, q, p);
    let mut r = pow_mod_u64(a, (q + 1) >> 1, p);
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

fn hensel_sqrt_p2(d: u128, p: u64) -> u64 {
    let s = tonelli_shanks((d % p as u128) as u64, p);
    let p2 = p * p;
    let num = ((d % p2 as u128) + p2 as u128 - ((s as u128 * s as u128) % p2 as u128)) % p2 as u128;
    let t = (((num / p as u128) as u64) as u128 * mod_inv_u64((2 * s) % p, p) as u128 % p as u128) as u64;
    (s + t * p) % p2
}

const CAND_MULTS: [u64; 24] = [
    1, 3, 5, 7, 11, 13, 15, 17, 19, 21, 23, 29, 31, 33, 35, 37, 39, 41, 51, 55, 65, 77, 105, 1155,
];

fn rank_multipliers(n: u128, odd_primes: &[u64]) -> Vec<u64> {
    let mut scored = Vec::new();
    for &k in &CAND_MULTS {
        if gcd_u128(k as u128, n) > 1 {
            continue;
        }
        let d = (k as u128) * n;
        let mut score = -0.5 * (k as f64).ln();
        if (d & 7) == 1 {
            score += 1.5;
        } else if (d & 3) == 1 {
            score += 0.5;
        }
        for &p in &odd_primes[..14] {
            let w = (p as f64).ln() / (p as f64);
            let r = (d % p as u128) as u64;
            if r == 0 {
                score += w;
            } else if pow_mod_u64(r, (p - 1) >> 1, p) == 1 {
                score += 2.0 * w;
            }
        }
        scored.push((score, k));
    }
    scored.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    scored.into_iter().map(|(_, k)| k).collect()
}

// =========================================================================
// 1. SIP-QFF (Full-210 Mod-8 Disjunct, with the `elif` bug FIXED!)
// =========================================================================

struct F2Basis5 {
    rows: [Option<(u8, u128, u128)>; 5],
}

impl F2Basis5 {
    fn new() -> Self {
        Self { rows: [None; 5] }
    }
    fn add_relation(&mut self, n: u128, mask: u8, x: u128, y: u128) -> u128 {
        let mut cur_x = x % n;
        let mut cur_y = y % n;
        let g = gcd_u128(cur_x, n);
        if g > 1 && g < n {
            return g;
        }
        let mut cur_m = mask;
        for bit_idx in (0..5).rev() {
            let pb = 1u8 << bit_idx;
            if (cur_m & pb) != 0 {
                if let Some((bm, bx, by)) = self.rows[bit_idx] {
                    let common = cur_m & bm;
                    let mut sq_f = 1u128;
                    if (common & 2) != 0 { sq_f *= 2; }
                    if (common & 4) != 0 { sq_f *= 3; }
                    if (common & 8) != 0 { sq_f *= 5; }
                    if (common & 16) != 0 { sq_f *= 7; }
                    cur_m ^= bm;
                    cur_x = mul_mod_u128(cur_x, bx, n);
                    cur_y = mul_mod_u128(cur_y, mul_mod_u128(by, sq_f, n), n);
                } else {
                    self.rows[bit_idx] = Some((cur_m, cur_x, cur_y));
                    return 0;
                }
            }
        }
        if cur_m == 0 {
            let diff = if cur_x >= cur_y { cur_x - cur_y } else { cur_y - cur_x };
            let g = gcd_u128(diff, n);
            if g > 1 && g < n {
                return g;
            }
        }
        0
    }
}

#[inline]
fn replay_x(n: u128, sd: u64, r2: u64, p_init: u64, q_init: u64, target_st: usize) -> u128 {
    let mut p = p_init;
    let mut q_prev = r2;
    let mut q_curr = q_init;
    let mut xm1 = (r2 as u128) % n;
    let mut x0 = (p_init as u128) % n;
    for _ in 0..target_st {
        let b = (sd + p) / q_curr;
        let p_next = b * q_curr - p;
        let q_next = q_prev.wrapping_add((b as i64).wrapping_mul(p as i64 - p_next as i64) as u64);
        // Fast exact (xm1 + b * x0) mod n: x0 < n and b is usually 1..4 (zero u128 divisions!)
        let mut x1 = if b == 1 {
            let mut t = xm1 + x0;
            if t >= n { t -= n; }
            t
        } else if b == 2 {
            let mut t = x0 << 1;
            if t >= n { t -= n; }
            t += xm1;
            if t >= n { t -= n; }
            t
        } else {
            let mut acc = xm1;
            let mut add = x0;
            let mut k = b;
            while k > 0 {
                if (k & 1) != 0 {
                    acc += add;
                    if acc >= n { acc -= n; }
                }
                k >>= 1;
                if k > 0 {
                    add <<= 1;
                    if add >= n { add -= n; }
                }
            }
            acc
        };
        if x1 >= n {
            x1 -= n;
        }
        xm1 = x0;
        x0 = x1;
        p = p_next;
        q_prev = q_curr;
        q_curr = q_next;
    }
    x0
}

const fn inv_mod_2_64(a: u64) -> u64 {
    // Exact inverse of odd `a` mod 2^64 via 6 Newton iterations
    let mut x = a;
    let mut i = 0;
    while i < 6 {
        x = x.wrapping_mul(2u64.wrapping_sub(a.wrapping_mul(x)));
        i += 1;
    }
    x
}

const INV1: [u64; 4] = [
    1,
    inv_mod_2_64(3),
    inv_mod_2_64(5),
    inv_mod_2_64(7),
];
const LIM1: [u64; 4] = [
    u64::MAX,
    u64::MAX / 3,
    u64::MAX / 5,
    u64::MAX / 7,
];
const MASK1: [u8; 4] = [0, 4, 8, 16];

const INV2: [u64; 4] = [
    inv_mod_2_64(105),
    inv_mod_2_64(35),
    inv_mod_2_64(21),
    inv_mod_2_64(15),
];
const LIM2: [u64; 4] = [
    u64::MAX / 105,
    u64::MAX / 35,
    u64::MAX / 21,
    u64::MAX / 15,
];
const MASK2: [u8; 4] = [28, 24, 20, 12];

#[inline(always)]
fn mod8_filter_fixed(q_next: u64) -> Option<(u8, u64, u32)> {
    // Branchless Granlund-Montgomery mod-8 disjoint filter (no 4-way branch misprediction,
    // zero divisions, and checks second cofactor whenever first fails — `elif` bug fixed).
    let tz = q_next.trailing_zeros();
    let u = q_next >> tz;
    let idx = ((u & 7) >> 1) as usize;
    let q1 = u.wrapping_mul(INV1[idx]);
    if q1 <= LIM1[idx] {
        if let Some(w) = is_odd_sq_u64(q1) {
            return Some((MASK1[idx], w, tz));
        }
    }
    let q2 = u.wrapping_mul(INV2[idx]);
    if q2 <= LIM2[idx] {
        if let Some(w) = is_odd_sq_u64(q2) {
            return Some((MASK2[idx], w, tz));
        }
    }
    None
}

struct StrandJob {
    d: u128,
    sd: u64,
    r: u64,
    r2: u64,
    s_init: u64,
    two_b: Vec<u64>,
    num_gray: usize,
}

fn build_sip_jobs_for_mult(n: u128, mult: u64, odd_primes: &[u64]) -> Result<Vec<StrandJob>, u128> {
    let mut jobs = Vec::new();
    let d = (mult as u128) * n;
    let sd128 = isqrt_u128(d);
    if sd128 * sd128 == d {
        let g = gcd_u128(sd128, n);
        if g > 1 && g < n {
            return Err(g);
        }
        return Ok(jobs);
    }
    if sd128 >= (1u128 << 61) {
        return Ok(jobs);
    }
    let sd = sd128 as u64;
    let mut qr_primes = Vec::with_capacity(24);
    for &pr in odd_primes {
        let rem = (d % pr as u128) as u64;
        if rem == 0 {
            if n % pr as u128 == 0 {
                return Err(pr as u128);
            }
            continue;
        }
        if pow_mod_u64(rem, (pr - 1) >> 1, pr) == 1 {
            qr_primes.push(pr);
            if qr_primes.len() >= 24 {
                break;
            }
        }
    }
    let hensel: Vec<(u64, u64)> = qr_primes
        .iter()
        .map(|&pr| (pr, hensel_sqrt_p2(d, pr)))
        .collect();
    let max_r = isqrt_u64(sd - 1);
    let target_r = ((max_r as f64) * 0.72).max(7.0);
    let mut subsets: Vec<(f64, [u8; 5], u8, u64)> = Vec::with_capacity(256);
    for k_p in [5usize, 4, 3, 2, 1] {
        if qr_primes.len() < k_p {
            continue;
        }
        let min_prod: u128 = qr_primes[..k_p].iter().map(|&x| x as u128).product();
        if min_prod > max_r as u128 {
            continue;
        }
        let lim = if k_p >= 3 { 16.min(qr_primes.len()) } else { 24.min(qr_primes.len()) };
        let mut idx: [usize; 5] = [0, 1, 2, 3, 4];
        loop {
            let mut r_prod: u128 = 1;
            let mut ok = true;
            for &i in &idx[..k_p] {
                r_prod *= qr_primes[i] as u128;
                if r_prod > max_r as u128 {
                    ok = false;
                    break;
                }
            }
            if ok && r_prod >= 3 {
                let r = r_prod as u64;
                let score = ((r as f64) / target_r).ln().abs() - 0.18 * (k_p as f64);
                let mut arr = [0u8; 5];
                for j in 0..k_p { arr[j] = idx[j] as u8; }
                subsets.push((score, arr, k_p as u8, r));
            }
            let mut pos = k_p;
            while pos > 0 {
                pos -= 1;
                if idx[pos] != pos + lim - k_p {
                    break;
                }
                if pos == 0 {
                    pos = usize::MAX;
                    break;
                }
            }
            if pos == usize::MAX {
                break;
            }
            idx[pos] += 1;
            for j in (pos + 1)..k_p {
                idx[j] = idx[j - 1] + 1;
            }
        }
        if subsets.len() >= 180 {
            break;
        }
    }
    subsets.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());
    for (_, idxs, k_p, r) in subsets.into_iter().take(120) {
        let r2 = r * r;
        let mut two_b = Vec::with_capacity(k_p as usize);
        let mut s_init = 0u64;
        for &i_u8 in &idxs[..k_p as usize] {
            let (pr, h_root) = hensel[i_u8 as usize];
            let m = pr * pr;
            let m_i = r2 / m;
            let inv = mod_inv_u64(m_i % m, m);
            let bj = (((h_root as u128 * (m_i as u128)) % r2 as u128) * (inv as u128) % r2 as u128) as u64;
            s_init = (s_init + bj) % r2;
            two_b.push((2 * bj) % r2);
        }
        let num_gray = 1usize << (two_b.len() - 1);
        jobs.push(StrandJob { d, sd, r, r2, s_init, two_b, num_gray });
    }
    Ok(jobs)
}

fn build_sip_jobs(n: u128, odd_primes: &[u64], max_mults: usize) -> Result<Vec<StrandJob>, u128> {
    let mut jobs = Vec::new();
    for mult in rank_multipliers(n, odd_primes).into_iter().take(max_mults) {
        jobs.extend(build_sip_jobs_for_mult(n, mult, odd_primes)?);
    }
    Ok(jobs)
}

fn factor_sip_qff_st(n: u128, odd_primes: &[u64]) -> (u128, u64) {
    if (n & 1) == 0 { return (2, 0); }
    let sn = isqrt_u128(n);
    if sn * sn == n { return (sn, 0); }
    for &p in &odd_primes[..20] {
        if n % p as u128 == 0 { return (p as u128, 0); }
    }
    let bits = 128 - n.leading_zeros();
    let walk_steps = ((1usize << ((bits as f64 * 0.17) as u32)) * 4).clamp(400, 12000);
    let mut basis = F2Basis5::new();
    let mut total_steps = 0u64;

    for mult in rank_multipliers(n, odd_primes).into_iter().take(6) {
        let jobs = match build_sip_jobs_for_mult(n, mult, odd_primes) {
            Ok(j) => j,
            Err(f) => return (f, total_steps),
        };
        for job in &jobs {
        let d = job.d;
        let sd = job.sd;
        let r2 = job.r2;
        let r_mod_n = (job.r as u128) % n;
        let mut signs = vec![1i8; job.two_b.len()];
        let mut s_curr = job.s_init;

        for g_idx in 0..job.num_gray {
            let p_init = sd - ((sd - s_curr) % r2);
            let mut p = p_init;
            let mut q_prev = r2;
            let q_init = ((d - (p_init as u128) * (p_init as u128)) / (r2 as u128)) as u64;
            let mut q_curr = q_init;

            for st in 1..=walk_steps {
                total_steps += 1;
                let b = (sd + p) / q_curr;
                let p_next = b * q_curr - p;
                let q_next = q_prev.wrapping_add((b as i64).wrapping_mul(p as i64 - p_next as i64) as u64);

                if q_next > 1 {
                    if let Some((mut mask, w, tz)) = mod8_filter_fixed(q_next) {
                        if (tz & 1) != 0 { mask |= 2; }
                        if (st & 1) == 0 { mask |= 1; }
                        let y_val = mul_mod_u128(r_mod_n, (w as u128) << (tz >> 1), n);
                        let x_val = replay_x(n, sd, r2, p_init, q_init, st);
                        let g = basis.add_relation(n, mask, x_val, y_val);
                        if g > 0 {
                            return (g, total_steps);
                        }
                    }
                }
                p = p_next;
                q_prev = q_curr;
                q_curr = q_next;
                if q_curr == 1 {
                    break;
                }
            }

            if g_idx + 1 < job.num_gray {
                let bit = (g_idx + 1).trailing_zeros() as usize + 1;
                if signs[bit] == 1 {
                    s_curr = if s_curr >= job.two_b[bit] { s_curr - job.two_b[bit] } else { s_curr + r2 - job.two_b[bit] };
                    signs[bit] = -1;
                } else {
                    let s2 = s_curr + job.two_b[bit];
                    s_curr = if s2 >= r2 { s2 - r2 } else { s2 };
                    signs[bit] = 1;
                }
            }
        }
        }
    }
    (1, total_steps)
}

fn factor_sip_qff_mt(n: u128, odd_primes: &[u64], num_threads: usize) -> (u128, u64) {
    if (n & 1) == 0 { return (2, 0); }
    let sn = isqrt_u128(n);
    if sn * sn == n { return (sn, 0); }
    for &p in &odd_primes[..20] {
        if n % p as u128 == 0 { return (p as u128, 0); }
    }
    let bits = 128 - n.leading_zeros();
    let walk_steps = ((1usize << ((bits as f64 * 0.17) as u32)) * 4).clamp(400, 12000);
    let jobs = match build_sip_jobs(n, odd_primes, 6) {
        Ok(j) => Arc::new(j),
        Err(f) => return (f, 0),
    };
    let found = Arc::new(AtomicBool::new(false));
    let answer = Arc::new(Mutex::new(1u128));
    let basis = Arc::new(Mutex::new(F2Basis5::new()));
    let total_steps = Arc::new(AtomicU64::new(0));

    // Flatten jobs into work items or assign jobs strided across threads
    let mut handles = Vec::with_capacity(num_threads);
    for tid in 0..num_threads {
        let jobs = Arc::clone(&jobs);
        let found = Arc::clone(&found);
        let answer = Arc::clone(&answer);
        let basis = Arc::clone(&basis);
        let total_steps = Arc::clone(&total_steps);
        handles.push(thread::spawn(move || {
            let mut local_steps = 0u64;
            for job in jobs.iter() {
                if found.load(Ordering::Relaxed) {
                    break;
                }
                let d = job.d;
                let sd = job.sd;
                let r2 = job.r2;
                let r_mod_n = (job.r as u128) % n;
                // Jump directly to each thread's slice of Gray indices
                let mut signs = vec![1i8; job.two_b.len()];
                let mut s_curr = job.s_init;
                for g_idx in 0..job.num_gray {
                    if g_idx % num_threads == tid {
                        if found.load(Ordering::Relaxed) {
                            break;
                        }
                        let p_init = sd - ((sd - s_curr) % r2);
                        let mut p = p_init;
                        let mut q_prev = r2;
                        let q_init = ((d - (p_init as u128) * (p_init as u128)) / (r2 as u128)) as u64;
                        let mut q_curr = q_init;

                        for st in 1..=walk_steps {
                            local_steps += 1;
                            if (st & 255) == 0 && found.load(Ordering::Relaxed) {
                                break;
                            }
                            let b = (sd + p) / q_curr;
                            let p_next = b * q_curr - p;
                            let q_next = q_prev.wrapping_add((b as i64).wrapping_mul(p as i64 - p_next as i64) as u64);

                            if q_next > 1 {
                                if let Some((mut mask, w, tz)) = mod8_filter_fixed(q_next) {
                                    if (tz & 1) != 0 { mask |= 2; }
                                    if (st & 1) == 0 { mask |= 1; }
                                    let y_val = mul_mod_u128(r_mod_n, (w as u128) << (tz >> 1), n);
                                    let x_val = replay_x(n, sd, r2, p_init, q_init, st);
                                    let mut guard = basis.lock().unwrap();
                                    if !found.load(Ordering::Relaxed) {
                                        let g = guard.add_relation(n, mask, x_val, y_val);
                                        if g > 0 {
                                            *answer.lock().unwrap() = g;
                                            found.store(true, Ordering::Release);
                                            break;
                                        }
                                    }
                                }
                            }
                            p = p_next;
                            q_prev = q_curr;
                            q_curr = q_next;
                            if q_curr == 1 {
                                break;
                            }
                        }
                    }
                    if g_idx + 1 < job.num_gray {
                        let bit = (g_idx + 1).trailing_zeros() as usize + 1;
                        if signs[bit] == 1 {
                            s_curr = if s_curr >= job.two_b[bit] { s_curr - job.two_b[bit] } else { s_curr + r2 - job.two_b[bit] };
                            signs[bit] = -1;
                        } else {
                            let s2 = s_curr + job.two_b[bit];
                            s_curr = if s2 >= r2 { s2 - r2 } else { s2 };
                            signs[bit] = 1;
                        }
                    }
                }
            }
            total_steps.fetch_add(local_steps, Ordering::Relaxed);
        }));
    }
    for h in handles {
        h.join().unwrap();
    }
    let ans = *answer.lock().unwrap();
    (ans, total_steps.load(Ordering::Relaxed))
}

// =========================================================================
// 2. Racing SQUFOF (Gower-Wagstaff 2008 / FLINT-grade native u64 hot loop)
// =========================================================================

struct SqufofLane {
    k: u64,
    d: u128,
    sd: u64,
    p: u64,
    q_prev: u64,
    q_curr: u64,
    step: u64,
    l_bound: u64,
    queue: Vec<(u64, u64)>,
    alive: bool,
}

impl SqufofLane {
    fn new(n: u128, k: u64) -> Option<Self> {
        let d = (k as u128) * n;
        let sd128 = isqrt_u128(d);
        if sd128 * sd128 == d || sd128 >= (1u128 << 61) {
            return None;
        }
        let sd = sd128 as u64;
        let q0 = (d - (sd as u128) * (sd as u128)) as u64;
        if q0 == 0 {
            return None;
        }
        let l_bound = 2 * isqrt_u64(2 * sd);
        Some(Self {
            k,
            d,
            sd,
            p: sd,
            q_prev: 1,
            q_curr: q0,
            step: 0,
            l_bound,
            queue: Vec::with_capacity(64),
            alive: true,
        })
    }

    /// Run up to `chunk` steps; returns `Some(factor)` if a nontrivial factor of `n` is found.
    fn advance(&mut self, n: u128, chunk: u64, steps_counter: &mut u64) -> Option<u128> {
        if !self.alive {
            return None;
        }
        let sd = self.sd;
        let mut p = self.p;
        let mut q_prev = self.q_prev;
        let mut q_curr = self.q_curr;
        let mut st = self.step;
        let target = st + chunk;

        while st < target {
            *steps_counter += 1;
            let b = (sd + p) / q_curr;
            let p_next = b * q_curr - p;
            let q_next = q_prev.wrapping_add((b as i64).wrapping_mul(p as i64 - p_next as i64) as u64);
            st += 1;

            // Gower-Wagstaff small-Q queue tracking
            if q_curr <= self.l_bound {
                let r = q_curr / gcd_u64(q_curr, 2 * self.k);
                if r <= self.l_bound {
                    if self.queue.len() < 128 {
                        self.queue.push((r, p % r));
                    }
                }
            }

            // Check for square on even steps (q_curr is at step `st`, wait:
            // q0 is Q_1 (odd), after 1 step q_next is Q_2 (even)!)
            if (st & 1) == 1 {
                // q_next is Q_{st+1} which has EVEN index -> positive form!
                if let Some(s) = is_sq_u64(q_next) {
                    if s > 1 {
                        // Check if s is in the trivial queue
                        let mut skip = false;
                        for &(qr, qp) in &self.queue {
                            if qr == s && (p_next % qr == qp || (qr - (p_next % qr)) % qr == qp) {
                                skip = true;
                                break;
                            }
                        }
                        if !skip {
                            // Reverse phase: start from (s, 2*p_rev, -(D - p_rev^2)/s)
                            let b0 = (sd - p_next) / s;
                            let mut pr = b0 * s + p_next;
                            let mut qr_prev = s;
                            let mut qr_curr = ((self.d - (pr as u128) * (pr as u128)) / (s as u128)) as u64;
                            if qr_curr > 0 {
                                loop {
                                    *steps_counter += 1;
                                    let br = (sd + pr) / qr_curr;
                                    let pr_next = br * qr_curr - pr;
                                    if pr_next == pr {
                                        break;
                                    }
                                    let qr_next = qr_prev.wrapping_add(
                                        (br as i64).wrapping_mul(pr as i64 - pr_next as i64) as u64,
                                    );
                                    pr = pr_next;
                                    qr_prev = qr_curr;
                                    qr_curr = qr_next;
                                    if qr_curr == 0 {
                                        break;
                                    }
                                }
                                let cand = if (qr_curr & 1) == 0 { qr_curr >> 1 } else { qr_curr };
                                let g = gcd_u128(cand as u128, n);
                                if g > 1 && g < n {
                                    self.p = p_next;
                                    self.q_prev = q_curr;
                                    self.q_curr = q_next;
                                    self.step = st;
                                    return Some(g);
                                }
                            }
                        }
                    }
                }
            }

            p = p_next;
            q_prev = q_curr;
            q_curr = q_next;
            if q_curr <= 1 {
                self.alive = false;
                break;
            }
        }
        self.p = p;
        self.q_prev = q_prev;
        self.q_curr = q_curr;
        self.step = st;
        None
    }
}

const SQUFOF_MULTS: [u64; 16] = [
    1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155,
];

fn factor_racing_squfof_st(n: u128, odd_primes: &[u64]) -> (u128, u64) {
    if (n & 1) == 0 { return (2, 0); }
    let sn = isqrt_u128(n);
    if sn * sn == n { return (sn, 0); }
    for &p in &odd_primes[..20] {
        if n % p as u128 == 0 { return (p as u128, 0); }
    }
    // Use Knuth-Schroeppel top multipliers for fair comparison!
    let ranked = rank_multipliers(n, odd_primes);
    let mut lanes: Vec<SqufofLane> = ranked
        .into_iter()
        .take(12)
        .filter_map(|k| SqufofLane::new(n, k))
        .collect();
    if lanes.is_empty() {
        for &k in &SQUFOF_MULTS {
            if let Some(l) = SqufofLane::new(n, k) {
                lanes.push(l);
            }
        }
    }
    let mut total_steps = 0u64;
    let chunk = 1024u64;
    for _round in 0..50000 {
        let mut any_alive = false;
        for lane in &mut lanes {
            if lane.alive {
                any_alive = true;
                if let Some(f) = lane.advance(n, chunk, &mut total_steps) {
                    return (f, total_steps);
                }
            }
        }
        if !any_alive {
            break;
        }
    }
    (1, total_steps)
}

fn factor_racing_squfof_mt(n: u128, odd_primes: &[u64], num_threads: usize) -> (u128, u64) {
    if (n & 1) == 0 { return (2, 0); }
    let sn = isqrt_u128(n);
    if sn * sn == n { return (sn, 0); }
    for &p in &odd_primes[..20] {
        if n % p as u128 == 0 { return (p as u128, 0); }
    }
    let ranked = rank_multipliers(n, odd_primes);
    let mults: Vec<u64> = ranked.into_iter().take(num_threads.max(12)).collect();
    let found = Arc::new(AtomicBool::new(false));
    let answer = Arc::new(Mutex::new(1u128));
    let total_steps = Arc::new(AtomicU64::new(0));

    let mut handles = Vec::with_capacity(num_threads);
    for tid in 0..num_threads {
        let my_mults: Vec<u64> = mults
            .iter()
            .enumerate()
            .filter(|(i, _)| i % num_threads == tid)
            .map(|(_, &m)| m)
            .collect();
        let found = Arc::clone(&found);
        let answer = Arc::clone(&answer);
        let total_steps = Arc::clone(&total_steps);
        handles.push(thread::spawn(move || {
            let mut lanes: Vec<SqufofLane> = my_mults
                .into_iter()
                .filter_map(|k| SqufofLane::new(n, k))
                .collect();
            let mut local_steps = 0u64;
            for _round in 0..50000 {
                if found.load(Ordering::Relaxed) {
                    break;
                }
                let mut any_alive = false;
                for lane in &mut lanes {
                    if lane.alive {
                        any_alive = true;
                        if let Some(f) = lane.advance(n, 1024, &mut local_steps) {
                            *answer.lock().unwrap() = f;
                            found.store(true, Ordering::Release);
                            break;
                        }
                        if found.load(Ordering::Relaxed) {
                            break;
                        }
                    }
                }
                if !any_alive {
                    break;
                }
            }
            total_steps.fetch_add(local_steps, Ordering::Relaxed);
        }));
    }
    for h in handles {
        h.join().unwrap();
    }
    let ans = *answer.lock().unwrap();
    (ans, total_steps.load(Ordering::Relaxed))
}

// =========================================================================
// 3. Pollard-Brent Rho (u128 reference baseline)
// =========================================================================

fn factor_pollard_brent(n: u128) -> u128 {
    if (n & 1) == 0 { return 2; }
    for c in 1u128..64 {
        let mut y = 2u128;
        let mut r = 1usize;
        let mut q = 1u128;
        let mut g = 1u128;
        let mut x = 2u128;
        let mut ys = 2u128;
        let m = 128usize;
        while g == 1 {
            x = y;
            for _ in 0..r {
                y = (mul_mod_u128(y, y, n) + c) % n;
            }
            let mut k = 0usize;
            while k < r && g == 1 {
                ys = y;
                let lim = m.min(r - k);
                for _ in 0..lim {
                    y = (mul_mod_u128(y, y, n) + c) % n;
                    let diff = if x >= y { x - y } else { y - x };
                    q = mul_mod_u128(q, diff, n);
                }
                g = gcd_u128(q, n);
                k += lim;
            }
            r <<= 1;
        }
        if g == n {
            loop {
                ys = (mul_mod_u128(ys, ys, n) + c) % n;
                let diff = if x >= ys { x - ys } else { ys - x };
                g = gcd_u128(diff, n);
                if g > 1 {
                    break;
                }
            }
        }
        if g > 1 && g < n {
            return g;
        }
    }
    1
}

// =========================================================================
// Main Benchmark Runner
// =========================================================================

fn median(vals: &mut [f64]) -> f64 {
    vals.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let n = vals.len();
    if n % 2 == 1 { vals[n / 2] } else { 0.5 * (vals[n / 2 - 1] + vals[n / 2]) }
}

fn main() {
    let odd_primes = small_odd_primes(1000);
    let mut rng = Rng(2026);

    println!("=== Native Rust Benchmark: SIP-QFF (Full-210 Fixed) vs Racing SQUFOF vs Pollard-Brent ===");
    println!("Note: Both SIP-QFF and SQUFOF run in native u64 hot loops (zero u128 in inner loop).\n");

    println!("--- Regime A: Balanced Random Semiprimes (Single-Thread) ---");
    println!(
        "{:>4} | {:>6} | {:>10} | {:>10} | {:>10} | {:>8} | {:>10} | {:>10} | {:>7}",
        "Bits", "Trials", "SIP mean", "SQF mean", "Rho mean", "SQF/SIP", "SIP steps", "SQF steps", "StepRed"
    );
    println!("{}", "-".repeat(98));

    let configs: [(u32, usize); 6] = [
        (64, 40),
        (72, 24),
        (80, 16),
        (88, 10),
        (96, 6),
        (100, 4),
    ];

    let mut saved_88: Vec<(u128, u128, u128)> = Vec::new();
    let mut saved_96: Vec<(u128, u128, u128)> = Vec::new();

    for &(bits, trials) in &configs {
        let mut cases = Vec::with_capacity(trials);
        for _ in 0..trials {
            let p = rand_prime(bits / 2, &mut rng);
            let mut q = rand_prime(bits - bits / 2, &mut rng);
            while q == p {
                q = rand_prime(bits - bits / 2, &mut rng);
            }
            cases.push((p * q, p, q));
        }
        if bits == 88 { saved_88 = cases.clone(); }
        if bits == 96 { saved_96 = cases.clone(); }

        let mut sip_times = Vec::with_capacity(trials);
        let mut sqf_times = Vec::with_capacity(trials);
        let mut rho_times = Vec::with_capacity(trials);
        let mut sip_steps_sum = 0u64;
        let mut sqf_steps_sum = 0u64;
        let mut sip_ok = 0usize;
        let mut sqf_ok = 0usize;
        let mut rho_ok = 0usize;

        for &(n, p, q) in &cases {
            let t0 = Instant::now();
            let (f, st) = factor_sip_qff_st(n, &odd_primes);
            let dt = t0.elapsed().as_secs_f64() * 1000.0;
            if f == p || f == q { sip_ok += 1; }
            sip_times.push(dt);
            sip_steps_sum += st;

            let t0 = Instant::now();
            let (f, st) = factor_racing_squfof_st(n, &odd_primes);
            let dt = t0.elapsed().as_secs_f64() * 1000.0;
            if f == p || f == q { sqf_ok += 1; }
            sqf_times.push(dt);
            sqf_steps_sum += st;

            if bits <= 88 {
                let t0 = Instant::now();
                let f = factor_pollard_brent(n);
                let dt = t0.elapsed().as_secs_f64() * 1000.0;
                if f == p || f == q { rho_ok += 1; }
                rho_times.push(dt);
            }
        }

        let sip_mean = sip_times.iter().sum::<f64>() / trials as f64;
        let sqf_mean = sqf_times.iter().sum::<f64>() / trials as f64;
        let sip_med = median(&mut sip_times.clone());
        let sqf_med = median(&mut sqf_times.clone());
        let rho_str = if bits <= 88 {
            let m = rho_times.iter().sum::<f64>() / trials as f64;
            format!("{:7.2} ms", m)
        } else {
            "   (skip) ".to_string()
        };
        let sip_st_avg = sip_steps_sum as f64 / trials as f64;
        let sqf_st_avg = sqf_steps_sum as f64 / trials as f64;
        let speedup = sqf_mean / sip_mean;
        let step_red = sqf_st_avg / sip_st_avg;
        let sip_ns = (sip_mean * 1e6) / sip_st_avg;
        let sqf_ns = (sqf_mean * 1e6) / sqf_st_avg;
        println!(
            "{:>4} | {:>2}/{:<2} | {:7.2} ms | {:7.2} ms | {:>10} | {:6.2}x | {:>10.0} | {:>10.0} | {:6.2}x  (ns/st: {:.1} vs {:.1}, med: {:.2} vs {:.2}, ok: {}/{}/{})",
            bits, trials, trials, sip_mean, sqf_mean, rho_str, speedup, sip_st_avg, sqf_st_avg, step_red,
            sip_ns, sqf_ns, sip_med, sqf_med, sip_ok, sqf_ok, if bits <= 88 { rho_ok } else { 0 }
        );
    }

    // Regime B: Multi-threaded real OS threads (4 & 8 threads) on 88-bit and 96-bit
    println!("\n--- Regime B: Real Multi-Thread OS Benchmarks (4 & 8 threads) ---");
    for (label, cases) in [("88-bit (10 trials)", &saved_88), ("96-bit (6 trials)", &saved_96)] {
        println!("{}", label);
        for threads in [1usize, 4, 8] {
            let mut sip_t = 0.0;
            let mut sqf_t = 0.0;
            let mut sip_ok = 0usize;
            let mut sqf_ok = 0usize;
            for &(n, p, q) in cases {
                let t0 = Instant::now();
                let (f, _) = if threads == 1 {
                    factor_sip_qff_st(n, &odd_primes)
                } else {
                    factor_sip_qff_mt(n, &odd_primes, threads)
                };
                sip_t += t0.elapsed().as_secs_f64() * 1000.0;
                if f == p || f == q { sip_ok += 1; }

                let t0 = Instant::now();
                let (f, _) = if threads == 1 {
                    factor_racing_squfof_st(n, &odd_primes)
                } else {
                    factor_racing_squfof_mt(n, &odd_primes, threads)
                };
                sqf_t += t0.elapsed().as_secs_f64() * 1000.0;
                if f == p || f == q { sqf_ok += 1; }
            }
            let ncases = cases.len() as f64;
            println!(
                "  {:>2} threads: SIP-QFF = {:7.2} ms ({}/{}) | Racing SQUFOF = {:7.2} ms ({}/{}) | SQF/SIP = {:.2}x",
                threads, sip_t / ncases, sip_ok, cases.len(), sqf_t / ncases, sqf_ok, cases.len(),
                (sqf_t / ncases) / (sip_t / ncases)
            );
        }
    }

    // Regime C: Unbalanced 80-bit semiprimes (p = 32-bit, q = 48-bit)
    println!("\n--- Regime C: Unbalanced 80-bit Semiprimes (p=32b, q=48b, 16 trials) ---");
    let mut unbal = Vec::new();
    for _ in 0..16 {
        let p = rand_prime(32, &mut rng);
        let q = rand_prime(48, &mut rng);
        unbal.push((p * q, p, q));
    }
    let (mut sip_t, mut sqf_t, mut rho_t) = (0.0, 0.0, 0.0);
    let (mut sip_ok, mut sqf_ok, mut rho_ok) = (0, 0, 0);
    for &(n, p, q) in &unbal {
        let t0 = Instant::now();
        let (f, _) = factor_sip_qff_st(n, &odd_primes);
        sip_t += t0.elapsed().as_secs_f64() * 1000.0;
        if f == p || f == q { sip_ok += 1; }

        let t0 = Instant::now();
        let (f, _) = factor_racing_squfof_st(n, &odd_primes);
        sqf_t += t0.elapsed().as_secs_f64() * 1000.0;
        if f == p || f == q { sqf_ok += 1; }

        let t0 = Instant::now();
        let f = factor_pollard_brent(n);
        rho_t += t0.elapsed().as_secs_f64() * 1000.0;
        if f == p || f == q { rho_ok += 1; }
    }
    println!(
        "  SIP-QFF = {:6.2} ms ({}/16) | Racing SQUFOF = {:6.2} ms ({}/16) | Pollard-Brent = {:6.2} ms ({}/16) | SQF/SIP = {:.2}x",
        sip_t / 16.0, sip_ok, sqf_t / 16.0, sqf_ok, rho_t / 16.0, rho_ok, sqf_t / sip_t
    );
}
