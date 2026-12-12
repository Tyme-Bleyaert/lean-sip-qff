import math, random, time
from itertools import combinations

def _small_odd_primes(limit=1000):
    sieve = [True] * limit
    out = []
    for i in range(2, limit):
        if sieve[i]:
            if i > 2:
                out.append(i)
            for j in range(i * i, limit, i):
                sieve[j] = False
    return tuple(out)

ODD_PRIMES = _small_odd_primes(1000)
QR63 = 0
for _i in range(63): QR63 |= (1 << ((_i * _i) % 63))
QR65 = 0
for _i in range(65): QR65 |= (1 << ((_i * _i) % 65))
QR11 = 0
for _i in range(11): QR11 |= (1 << ((_i * _i) % 11))

KS_WEIGHTS = tuple((p, math.log(p) / p) for p in ODD_PRIMES[:14])
CAND_MULTS = (1, 3, 5, 7, 11, 13, 15, 17, 19, 21, 23, 29, 31, 33, 35, 37, 39, 41, 51, 55, 65, 77, 105)

def _tonelli_shanks(a, p):
    a %= p
    if a == 0:
        return 0
    if (p & 3) == 3:
        return pow(a, (p + 1) >> 2, p)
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

def _hensel_sqrt_p2(D, p):
    s = _tonelli_shanks(D % p, p)
    t = (((D - s * s) // p) * pow(2 * s, -1, p)) % p
    return (s + t * p) % (p * p)

def _rank_multipliers(N):
    scored = []
    for k in CAND_MULTS:
        if math.gcd(k, N) > 1:
            continue
        D = k * N
        score = -0.5 * math.log(k)
        if (D & 7) == 1:
            score += 1.5
        elif (D & 3) == 1:
            score += 0.5
        for p, w in KS_WEIGHTS:
            r = D % p
            if r == 0:
                score += w
            elif pow(r, (p - 1) >> 1, p) == 1:
                score += 2.0 * w
        scored.append((score, k))
    scored.sort(reverse=True)
    return [k for _, k in scored]

def factor_atkin_sip_qff(N, walk_steps=None):
    if (N & 1) == 0:
        return 2
    isqrt, gcd = math.isqrt, math.gcd
    sN = isqrt(N)
    if sN * sN == N:
        return sN
    for pr in ODD_PRIMES[:20]:
        if N % pr == 0:
            return pr
    if walk_steps is None:
        walk_steps = max(250, min(4000, int(N ** 0.17) * 4))
    basis = {}
    PIVOT_BITS = (16, 8, 4, 2, 1)
    qr63, qr65, qr11 = QR63, QR65, QR11

    def add_relation(mask, X, Y):
        X %= N; Y %= N
        g = gcd(X, N)
        if 1 < g < N: return g
        cur_m, cur_X, cur_Y = mask, X, Y
        for pb in PIVOT_BITS:
            if cur_m & pb:
                if pb in basis:
                    bm, bX, bY = basis[pb]
                    common = cur_m & bm
                    sq_f = 1
                    if common & 2:  sq_f *= 2
                    if common & 4:  sq_f *= 3
                    if common & 8:  sq_f *= 5
                    if common & 16: sq_f *= 7
                    cur_m ^= bm
                    cur_X = (cur_X * bX) % N
                    cur_Y = (cur_Y * bY * sq_f) % N
                else:
                    basis[pb] = (cur_m, cur_X, cur_Y)
                    return 0
        if cur_m == 0:
            g = gcd((cur_X - cur_Y) % N, N)
            if 1 < g < N: return g
        return 0

    def replay_X(sD, R2, P_init, Q_init, target_st):
        P, Q_prev, Q_curr = P_init, R2, Q_init
        Xm1, X0 = R2 % N, P_init % N
        for _ in range(target_st):
            b = (sD + P) // Q_curr
            P_next = b * Q_curr - P
            Q_next = Q_prev + b * (P - P_next)
            Xm1, X0 = X0, (Xm1 + b * X0) % N
            P, Q_prev, Q_curr = P_next, Q_curr, Q_next
        return X0

    for mult in _rank_multipliers(N)[:8]:
        D = mult * N
        sD = isqrt(D)
        if sD * sD == D:
            g = gcd(sD, N)
            if 1 < g < N: return g
            continue
        qr_primes = []
        for pr in ODD_PRIMES:
            r = D % pr
            if r == 0:
                if N % pr == 0: return pr
                continue
            if pow(r, (pr - 1) >> 1, pr) == 1:
                qr_primes.append(pr)
                if len(qr_primes) >= 24: break
        hensel = {pr: _hensel_sqrt_p2(D, pr) for pr in qr_primes}
        max_R = isqrt(sD - 1)
        target_R = max(7, int(max_R * 0.72))
        subsets = []
        for k_p in (5, 4, 3, 2, 1):
            if len(qr_primes) < k_p or math.prod(qr_primes[:k_p]) > max_R:
                continue
            lim = 16 if k_p >= 3 else 24
            for S in combinations(qr_primes[:lim], k_p):
                R = math.prod(S)
                if 3 <= R <= max_R:
                    subsets.append((abs(math.log(R / target_R)) - 0.18 * k_p, S, R))
            if len(subsets) >= 220: break
        subsets.sort()
        for _, S, R in subsets:
            R2 = R * R
            B, s_init = [], 0
            for pr in S:
                m = pr * pr
                M_i = R2 // m
                bj = (hensel[pr] * M_i * pow(M_i, -1, m)) % R2
                B.append(bj)
                s_init = (s_init + bj) % R2
            k = len(S)
            signs = [1] * k
            s_curr = s_init
            twoB = [(2 * bj) % R2 for bj in B]
            num_gray = 1 << (k - 1)
            R_modN = R % N
            for g_idx in range(num_gray):
                P_init = sD - ((sD - s_curr) % R2)
                P, Q_prev = P_init, R2
                Q_init = (D - P * P) // R2
                Q_curr = Q_init
                for st in range(1, walk_steps + 1):
                    b = (sD + P) // Q_curr
                    P_next = b * Q_curr - P
                    Q_next = Q_prev + b * (P - P_next)
                    if Q_next > 1:
                        tz = (Q_next & -Q_next).bit_length() - 1
                        u = Q_next >> tz
                        r8 = u & 7
                        hit_mask = -1
                        if r8 == 1:
                            if ((qr63 >> (u % 63)) & 1) and ((qr65 >> (u % 65)) & 1) and ((qr11 >> (u % 11)) & 1):
                                w = isqrt(u)
                                if w * w == u: hit_mask = 0
                            elif u % 105 == 0:
                                q = u // 105
                                if ((qr63 >> (q % 63)) & 1) and ((qr65 >> (q % 65)) & 1):
                                    w = isqrt(q)
                                    if w * w == q: hit_mask = 28
                        elif r8 == 3:
                            if u % 3 == 0:
                                q = u // 3
                                if ((qr63 >> (q % 63)) & 1) and ((qr65 >> (q % 65)) & 1) and ((qr11 >> (q % 11)) & 1):
                                    w = isqrt(q)
                                    if w * w == q: hit_mask = 4
                            elif u % 35 == 0:
                                q = u // 35
                                if ((qr63 >> (q % 63)) & 1) and ((qr65 >> (q % 65)) & 1):
                                    w = isqrt(q)
                                    if w * w == q: hit_mask = 24
                        elif r8 == 5:
                            if u % 5 == 0:
                                q = u // 5
                                if ((qr63 >> (q % 63)) & 1) and ((qr65 >> (q % 65)) & 1) and ((qr11 >> (q % 11)) & 1):
                                    w = isqrt(q)
                                    if w * w == q: hit_mask = 8
                            elif u % 21 == 0:
                                q = u // 21
                                if ((qr63 >> (q % 63)) & 1) and ((qr65 >> (q % 65)) & 1):
                                    w = isqrt(q)
                                    if w * w == q: hit_mask = 20
                        else:
                            if u % 7 == 0:
                                q = u // 7
                                if ((qr63 >> (q % 63)) & 1) and ((qr65 >> (q % 65)) & 1) and ((qr11 >> (q % 11)) & 1):
                                    w = isqrt(q)
                                    if w * w == q: hit_mask = 16
                            elif u % 15 == 0:
                                q = u // 15
                                if ((qr63 >> (q % 63)) & 1) and ((qr65 >> (q % 65)) & 1):
                                    w = isqrt(q)
                                    if w * w == q: hit_mask = 12
                        if hit_mask >= 0:
                            if tz & 1: hit_mask |= 2
                            if (st & 1) == 0: hit_mask |= 1
                            Y_val = (R_modN * (w << (tz >> 1))) % N
                            X_val = replay_X(sD, R2, P_init, Q_init, st)
                            g = add_relation(hit_mask, X_val, Y_val)
                            if g: return g
                    P, Q_prev, Q_curr = P_next, Q_curr, Q_next
                    if Q_curr == 1: break
                if g_idx + 1 < num_gray:
                    bit = ((g_idx + 1) & -(g_idx + 1)).bit_length()
                    if signs[bit] == 1:
                        s_curr = (s_curr - twoB[bit]) % R2; signs[bit] = -1
                    else:
                        s_curr = (s_curr + twoB[bit]) % R2; signs[bit] = 1
    return 1

def is_prime(n):
    if n < 2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n == p: return True
        if n % p == 0: return False
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0: continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1: continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1: break
        else: return False
    return True

def rand_prime(bits, rng):
    while True:
        x = rng.getrandbits(bits) | (1 << (bits - 1)) | 1
        if is_prime(x): return x

rng = random.Random(2026)
for bits in (48, 56, 64):
    ok = 0
    t0 = time.perf_counter()
    trials = 10 if bits <= 56 else 5
    for _ in range(trials):
        p = rand_prime(bits // 2, rng)
        q = rand_prime(bits - bits // 2, rng)
        while q == p: q = rand_prime(bits - bits // 2, rng)
        N = p * q
        f = factor_atkin_sip_qff(N)
        if f in (p, q): ok += 1
    dt = (time.perf_counter() - t0) * 1000 / trials
    print(f"{bits}-bit: {ok}/{trials} factored, avg {dt:.2f} ms")

# Check the elif missed-hit bug on concrete u values
for label, u in [("35*3^2=315", 315), ("21*5^2=525", 525), ("15*7^2=735", 735)]:
    r8 = u & 7
    hit = -1
    if r8 == 3:
        if u % 3 == 0:
            q = u // 3
            if math.isqrt(q)**2 == q: hit = 4
        elif u % 35 == 0:
            q = u // 35
            if math.isqrt(q)**2 == q: hit = 24
    elif r8 == 5:
        if u % 5 == 0:
            q = u // 5
            if math.isqrt(q)**2 == q: hit = 8
        elif u % 21 == 0:
            q = u // 21
            if math.isqrt(q)**2 == q: hit = 20
    elif r8 == 7:
        if u % 7 == 0:
            q = u // 7
            if math.isqrt(q)**2 == q: hit = 16
        elif u % 15 == 0:
            q = u // 15
            if math.isqrt(q)**2 == q: hit = 12
    print(f"elif bug check {label} (r8={r8}): hit_mask={hit} (should be >0!)")
