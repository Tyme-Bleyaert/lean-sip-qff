import math
import time
import random
from itertools import combinations

def is_probable_prime(n):
    if n < 2: return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p: return True
        if n % p == 0: return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n: continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1: continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1: break
        else:
            return False
    return True

def gen_prime(bits, rng):
    while True:
        x = rng.getrandbits(bits) | (1 << (bits - 1)) | 1
        if is_probable_prime(x):
            return x

def small_primes(limit):
    s = [True] * (limit + 1)
    out = []
    for i in range(2, limit + 1):
        if s[i]:
            out.append(i)
            for j in range(i * i, limit + 1, i):
                s[j] = False
    return out

def tonelli_shanks(a, p):
    a %= p
    if a == 0: return 0
    if p == 2: return a
    if (p & 3) == 3: return pow(a, (p + 1) >> 2, p)
    q, s = p - 1, 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) >> 1, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) >> 1, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r

def choose_multiplier(N, primes):
    cands = [1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 23, 29, 30, 31, 33, 35, 37, 41, 42, 43, 55, 65, 77, 105]
    best_k, best_sc = 1, -1e9
    for k in cands:
        if math.gcd(k, N) > 1: continue
        D = k * N
        sc = -0.5 * math.log(k)
        if (D & 7) == 1: sc += 2.0 * math.log(2)
        elif (D & 7) == 5: sc += 0.5 * math.log(2)
        elif (D & 3) == 1: sc += math.log(2)
        for p in primes[1:35]:
            r = D % p
            if r == 0:
                sc += math.log(p) / p
            elif pow(r, (p - 1) >> 1, p) == 1:
                sc += 2.0 * math.log(p) / p
        if sc > best_sc:
            best_sc, best_k = sc, k
    return best_k

def gray_sums(B_list, modA, fix_first_pos=False, target=None):
    """Return list of (value_mod_A, sign_bitmask) for all sign combinations."""
    m = len(B_list)
    if fix_first_pos:
        n = 1 << (m - 1)
        cur = sum(B_list) % modA
        signs = [1] * m
        twoB = [(2 * b) % modA for b in B_list]
        out = [(cur, (1 << m) - 1)]
        mask = (1 << m) - 1
        for g in range(1, n):
            bit = (g & -g).bit_length()
            if signs[bit] == 1:
                cur = (cur - twoB[bit]) % modA
                signs[bit] = -1
                mask ^= (1 << bit)
            else:
                cur = (cur + twoB[bit]) % modA
                signs[bit] = 1
                mask ^= (1 << bit)
            out.append((cur, mask))
        return out
    else:
        n = 1 << m
        cur = sum(B_list) % modA
        signs = [1] * m
        twoB = [(2 * b) % modA for b in B_list]
        out = [((target - cur) % modA if target is not None else cur, (1 << m) - 1)]
        mask = (1 << m) - 1
        for g in range(1, n):
            bit = (g & -g).bit_length() - 1
            if signs[bit] == 1:
                cur = (cur - twoB[bit]) % modA
                signs[bit] = -1
                mask ^= (1 << bit)
            else:
                cur = (cur + twoB[bit]) % modA
                signs[bit] = 1
                mask ^= (1 << bit)
            val = (target - cur) % modA if target is not None else cur
            out.append((val, mask))
        return out

def mitm_collisions(A, B_vec, sD, delta):
    """Find all sign combinations with |(sum sigma_j B_j - sD) mod_signed A| <= delta."""
    k = len(B_vec)
    kL = (k + 1) // 2
    L = gray_sums(B_vec[:kL], A, fix_first_pos=True)
    R = gray_sums(B_vec[kL:], A, fix_first_pos=False, target=sD % A)
    L.sort(key=lambda x: x[0])
    R.sort(key=lambda x: x[0])
    hits = []
    R_ext = [(v - A, m) for v, m in R if v >= A - delta] + R + [(v + A, m) for v, m in R if v <= delta]
    lo = 0
    hi = 0
    mR = len(R_ext)
    for lv, _ in L:
        lo_bound = lv - delta
        hi_bound = lv + delta
        while lo < mR and R_ext[lo][0] < lo_bound:
            lo += 1
        if hi < lo:
            hi = lo
        while hi < mR and R_ext[hi][0] <= hi_bound:
            hi += 1
        for j in range(lo, hi):
            r = lv - R_ext[j][0]
            hits.append(r)
    return hits

def test_mitm_probe(bits, B_bound, k_sub, C_target):
    rng = random.Random(2026 + bits)
    p = gen_prime(bits // 2, rng)
    q = gen_prime(bits - bits // 2, rng)
    N = p * q
    all_p = small_primes(B_bound)
    mult = choose_multiplier(N, all_p)
    D = mult * N
    sD = math.isqrt(D)
    fb = [2]
    roots = {2: D & 1}
    for pr in all_p[1:]:
        rem = D % pr
        if rem == 0 or pow(rem, (pr - 1) >> 1, pr) == 1:
            fb.append(pr)
            roots[pr] = tonelli_shanks(rem, pr)
    odd_fb = fb[1:]
    pool = odd_fb[:28]
    max_A = (sD * (1 << (k_sub - 1))) // max(1, C_target)
    t0 = time.perf_counter()
    checked = 0
    full_rels = 0
    partial_rels = {}
    combined_1lp = 0
    seen_P = set()
    dups = 0
    q_bit_sum = 0
    lp_bound = B_bound * 80
    sub_count = 0
    for S in combinations(pool[:24], k_sub):
        A = math.prod(S)
        if A > max_A:
            continue
        B_vec = []
        for pr in S:
            Mi = A // pr
            inv = pow(Mi % pr, -1, pr)
            bj = (roots[pr] * Mi * inv) % A
            B_vec.append(bj)
        delta = min(sD - 1, max(1, (C_target * A) // (1 << k_sub)))
        rs = mitm_collisions(A, B_vec, sD, delta)
        sub_count += 1
        for r in rs:
            P = sD + r
            if P <= 0: continue
            diff = P * P - D
            assert diff % A == 0, "Theorem 2 divisibility failed!"
            Q = diff // A
            if Q == 0: continue
            aQ = abs(Q)
            q_bit_sum += aQ.bit_length()
            checked += 1
            rem = aQ
            while (rem & 1) == 0: rem >>= 1
            for pr in odd_fb:
                if rem == 1 or pr * pr > rem:
                    break
                while rem % pr == 0:
                    rem //= pr
            if rem == 1 or rem <= B_bound:
                if P in seen_P:
                    dups += 1
                else:
                    seen_P.add(P)
                    full_rels += 1
            elif rem <= lp_bound:
                if P in seen_P:
                    dups += 1
                else:
                    seen_P.add(P)
                    if rem in partial_rels:
                        combined_1lp += 1
                    else:
                        partial_rels[rem] = P
        if full_rels + combined_1lp >= len(fb) + 15 or sub_count >= 400:
            break
    dt = (time.perf_counter() - t0) * 1000
    avg_q_bits = q_bit_sum / max(1, checked)
    tot_rels = full_rels + combined_1lp
    print(f"N={bits}b (sqrtD={sD.bit_length()}b, mult={mult}, |FB|={len(fb)}): "
          f"subsets={sub_count}, cands={checked}, avg |Q|={avg_q_bits:.1f}b (saving {sD.bit_length()-avg_q_bits:.1f}b vs sqrtD), "
          f"full={full_rels}, 1LP_match={combined_1lp}, tot={tot_rels}/{len(fb)+15}, dups={dups} ({100*dups/max(1,tot_rels+len(partial_rels)):.2f}%), "
          f"hit_rate=1/{checked/max(1,tot_rels):.1f}, time={dt:.1f}ms (Python TD)")

for cfg in [
    (80, 700, 10, 48),
    (100, 1400, 12, 96),
    (112, 2200, 13, 128),
    (128, 3600, 14, 160),
]:
    test_mitm_probe(*cfg)
