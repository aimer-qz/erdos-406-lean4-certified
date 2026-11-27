import time

def search_million():
    N = 1_000_000
    t0 = time.time()
    # Fast sieve: build mod 3^8 (period 4374) lookup first, then check survivors mod 3^35
    M = 8
    period = 2 * (3 ** (M - 1))  # 4374
    mod_small = 3 ** M           # 6561
    mod_big_01 = 3 ** 35
    mod_big_12 = 3 ** 40

    # Precompute small residue elimination for no-digit-2
    surv_01 = set()
    v = 1
    for r in range(period):
        tmp = v
        has2 = False
        for _ in range(M):
            if tmp % 3 == 2:
                has2 = True
                break
            tmp //= 3
        if not has2:
            surv_01.add(r)
        v = (v * 2) % mod_small

    # Precompute small residue elimination for no-digit-0 (only valid when 2^k >= 3^M, i.e., k >= 13)
    surv_12 = set()
    v = 1
    for r in range(period):
        tmp = v
        has0 = False
        for _ in range(M):
            if tmp % 3 == 0:
                has0 = True
                break
            tmp //= 3
        if not has0:
            surv_12.add(r)
        v = (v * 2) % mod_small

    # Search 0..N for no-digit-2
    sols_01 = []
    max_j_01 = -1
    max_j_01_k = -1
    step_01 = pow(2, period, mod_big_01)
    for r in sorted(surv_01):
        rem = pow(2, r, mod_big_01)
        k = r
        while k <= N:
            if k <= 20:
                x = 1 << k
                j = 0
                found = -1
                while x > 0:
                    if x % 3 == 2:
                        found = j
                        break
                    x //= 3
                    j += 1
                if found == -1:
                    sols_01.append(k)
                elif found > max_j_01:
                    max_j_01, max_j_01_k = found, k
            else:
                tmp = rem
                found = -1
                for j in range(35):
                    if tmp % 3 == 2:
                        found = j
                        break
                    tmp //= 3
                if found == -1:
                    # fallback check higher digits
                    big_rem = pow(2, k, 3 ** 120)
                    for j in range(120):
                        if big_rem % 3 == 2:
                            found = j
                            break
                        big_rem //= 3
                    if found == -1:
                        sols_01.append(k)
                if found > max_j_01:
                    max_j_01, max_j_01_k = found, k
            rem = (rem * step_01) % mod_big_01
            k += period

    t1 = time.time()
    sols_01.sort()
    print(f"[0,1] No-digit-2 up to k={N}: sols={sols_01}, max_j={max_j_01} (at k={max_j_01_k}), time={t1-t0:.2f}s")

    # Search 0..N for no-digit-0
    sols_12 = []
    max_j_12 = -1
    max_j_12_k = -1
    for k in range(25):
        x = 1 << k
        j = 0
        found = -1
        while x > 0:
            if x % 3 == 0:
                found = j
                break
            x //= 3
            j += 1
        if found == -1:
            sols_12.append(k)
        elif found > max_j_12:
            max_j_12, max_j_12_k = found, k

    step_12 = pow(2, period, mod_big_12)
    for r in sorted(surv_12):
        rem = pow(2, r, mod_big_12)
        k = r
        while k <= N:
            if k >= 25:
                tmp = rem
                found = -1
                for j in range(40):
                    if tmp % 3 == 0:
                        found = j
                        break
                    tmp //= 3
                if found == -1:
                    big_rem = pow(2, k, 3 ** 120)
                    for j in range(120):
                        if big_rem % 3 == 0:
                            found = j
                            break
                        big_rem //= 3
                    if found == -1:
                        sols_12.append(k)
                if found > max_j_12:
                    max_j_12, max_j_12_k = found, k
            rem = (rem * step_12) % mod_big_12
            k += period

    t2 = time.time()
    sols_12.sort()
    print(f"[1,2] No-digit-0 up to k={N}: sols={sols_12}, max_j={max_j_12} (at k={max_j_12_k}), time={t2-t1:.2f}s")
    print(f"Period {period}: surv_01 count={len(surv_01)}, surv_12 count={len(surv_12)}")

if __name__ == "__main__":
    search_million()
