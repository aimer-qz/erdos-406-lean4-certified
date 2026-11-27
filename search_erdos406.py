import time

def first_digit_pos(k: int, target_digit: int, max_digits: int = 80) -> int:
    """
    Find the smallest ternary digit position j such that the j-th base-3 digit of 2^k
    equals target_digit. Returns -1 if not found within the actual base-3 length of 2^k.
    Uses modular arithmetic mod 3^B in increasing blocks for blazing speed!
    """
    # Exact ternary length of 2^k is floor(k * log_3(2)) + 1.
    # For small k, check exact digits directly.
    if k <= 200:
        x = 1 << k
        j = 0
        while x > 0:
            if x % 3 == target_digit:
                return j
            x //= 3
            j += 1
        return -1

    # For large k, check progressively larger blocks of base-3 digits via pow(2, k, 3^B)
    for B in (15, 35, 80, 200):
        mod = 3 ** B
        rem = pow(2, k, mod)
        for j in range(B):
            if rem % 3 == target_digit:
                return j
            rem //= 3
    # Fallback exact check (rarely reached)
    x = 1 << k
    j = 0
    while x > 0:
        if x % 3 == target_digit:
            return j
        x //= 3
        j += 1
    return -1

def main():
    N = 100000
    t0 = time.time()
    print(f"=== Searching Erdős #406 (digits in {{0,1}}, i.e., no digit 2) for 0 <= k <= {N} ===")
    sols_01 = []
    max_j_01 = -1
    max_j_01_k = -1
    for k in range(N + 1):
        j = first_digit_pos(k, 2)
        if j == -1:
            sols_01.append(k)
        else:
            if j > max_j_01:
                max_j_01 = j
                max_j_01_k = k
    t1 = time.time()
    print(f"Solutions (no '2' in base 3) up to k={N}: {sols_01}")
    print(f"Max first-witness position j for non-solutions: j={max_j_01} at k={max_j_01_k}")
    print(f"Elapsed: {t1 - t0:.2f}s")

    print(f"\n=== Searching Erdős #406 variant (digits in {{1,2}}, i.e., no digit 0) for 0 <= k <= {N} ===")
    sols_12 = []
    max_j_12 = -1
    max_j_12_k = -1
    for k in range(N + 1):
        j = first_digit_pos(k, 0)
        if j == -1:
            sols_12.append(k)
        else:
            if j > max_j_12:
                max_j_12 = j
                max_j_12_k = k
    t2 = time.time()
    print(f"Solutions (no '0' in base 3) up to k={N}: {sols_12}")
    print(f"Max first-witness position j for non-solutions: j={max_j_12} at k={max_j_12_k}")
    print(f"Elapsed: {t2 - t1:.2f}s")

    # Analyze congruence sieve effectiveness for Lean 4 certificate compression
    print("\n=== Congruence Sieve Analysis (mod 2*3^(M-1)) for no-digit-2 ===")
    for M in (5, 6, 7, 8):
        period = 2 * (3 ** (M - 1))
        mod = 3 ** M
        survivors = []
        val = 1
        for r in range(period):
            # check if val has digit 2 in lowest M base-3 digits
            tmp = val
            has2 = False
            for _ in range(M):
                if tmp % 3 == 2:
                    has2 = True
                    break
                tmp //= 3
            if not has2:
                survivors.append(r)
            val = (val * 2) % mod
        elim_pct = 100.0 * (period - len(survivors)) / period
        # count survivors in 0..10000 and 0..20000
        surv_set = set(survivors)
        c10k = sum(1 for k in range(10001) if (k % period) in surv_set and k not in (0, 2, 8))
        c20k = sum(1 for k in range(20001) if (k % period) in surv_set and k not in (0, 2, 8))
        print(f"M={M}: period={period}, eliminated={period - len(survivors)}/{period} ({elim_pct:.2f}%), survivors_in_10k={c10k}, survivors_in_20k={c20k}")

if __name__ == "__main__":
    main()
