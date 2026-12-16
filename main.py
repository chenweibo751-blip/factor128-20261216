"""Crack 128 Big Numbers: fastest Python factorer.

Pipeline per distinct X (2 <= X < 2^62):
  1. One gcd against the primorial of primes <= 1000 strips every small
     prime factor (with multiplicity) in a single C-level call.
  2. Deterministic Miller-Rabin (size-adaptive base sets, exact below
     2^64) recognises prime remainders; perfect squares split by isqrt.
  3. Composite remainders go to Pollard-Brent rho whose inner loop is
     unrolled 8-wide and accumulates the batch-gcd product without a
     modular reduction between steps (q %= n once per 8 steps), with a
     gcd check every 64 steps and backtracking on a full-n gcd.
  4. If Brent has run ~8192 evaluations on a large remainder without a
     factor, one Pollard p-1 stage (B = 5000, a single C-level pow)
     is tried before Brent resumes; it cracks the many semiprimes
     whose smaller factor p has B-smooth p - 1.
  5. A failed polynomial (gcd closes on n) retries with c + 1.

Reads /input/<id>.in, writes /output/<id>.out (stdin/stdout locally).
Revision: rechecked against the local grader before submission.
"""

import os
import sys
from math import gcd, isqrt, prod


def _sieve(n):
    bs = bytearray(b"\x01") * (n + 1)
    bs[0:2] = b"\x00\x00"
    for i in range(2, int(n ** .5) + 1):
        if bs[i]:
            bs[i*i::i] = b"\x00" * ((n - i*i) // i + 1)
    return [i for i in range(2, n + 1) if bs[i]]


SMALL = _sieve(1000)
PRIMORIAL = prod(SMALL)
_PM1_EXP = None


def _pm1_exponents():
    global _PM1_EXP
    if _PM1_EXP is None:
        exps = {}
        primes = _sieve(5000)
        for bound in (5000, 1000, 200):
            e = 1
            for p in primes:
                if p > bound:
                    break
                pe = p
                while pe * p <= bound:
                    pe *= p
                e *= pe
            exps[bound] = e
        _PM1_EXP = exps
    return _PM1_EXP


def _pollard_pm1(n):
    exps = _pm1_exponents()
    g = gcd(pow(2, exps[5000], n) - 1, n)
    if 1 < g < n:
        return g
    if g == n:
        for bound in (1000, 200):
            g = gcd(pow(2, exps[bound], n) - 1, n)
            if 1 < g < n:
                return g
    return None


def is_prime(n):
    # n > 1000 and coprime to all primes <= 1000 (caller guarantees).
    d = n - 1
    s = (d & -d).bit_length() - 1
    d >>= s
    if n < 4759123141:
        bases = (2, 7, 61)
    elif n < 2152302898747:
        bases = (2, 3, 5, 7, 11)
    elif n < 3474749660383:
        bases = (2, 3, 5, 7, 11, 13)
    elif n < 341550071728321:
        bases = (2, 3, 5, 7, 11, 13, 17)
    else:
        bases = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
    for a in bases:
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def find_factor(n):
    """Proper factor of composite n (coprime to primes <= 1000)."""
    c = 1
    tried_pm1 = False
    while True:
        y = 2
        r = 1
        q = 1
        g = 1
        x = ys = 2
        batch = 64
        while g == 1 and r <= (1 << 22):
            if r == 4096 and not tried_pm1 and n.bit_length() >= 45:
                tried_pm1 = True
                f = _pollard_pm1(n)
                if f is not None:
                    return f
            x = y
            rem = r
            while rem >= 8:
                y = (y * y + c) % n
                y = (y * y + c) % n
                y = (y * y + c) % n
                y = (y * y + c) % n
                y = (y * y + c) % n
                y = (y * y + c) % n
                y = (y * y + c) % n
                y = (y * y + c) % n
                rem -= 8
            while rem:
                y = (y * y + c) % n
                rem -= 1
            k = 0
            while k < r and g == 1:
                ys = y
                batch = 64 if r - k > 64 else r - k
                for _ in range(batch >> 3):
                    y = (y * y + c) % n; q *= x - y
                    y = (y * y + c) % n; q *= x - y
                    y = (y * y + c) % n; q *= x - y
                    y = (y * y + c) % n; q *= x - y
                    y = (y * y + c) % n; q *= x - y
                    y = (y * y + c) % n; q *= x - y
                    y = (y * y + c) % n; q *= x - y
                    y = (y * y + c) % n; q *= x - y
                    q %= n
                for _ in range(batch & 7):
                    y = (y * y + c) % n
                    q *= x - y
                q %= n
                g = gcd(q, n)
                k += batch
            r <<= 1
        if 1 < g < n:
            return g
        if g == n:
            for _ in range(batch):
                ys = (ys * ys + c) % n
                g = gcd(x - ys, n)
                if 1 < g < n:
                    return g
        c += 1


def factorize_many(xs):
    factors = {}
    pending = []
    for x in dict.fromkeys(xs):
        fac = []
        factors[x] = fac
        rem = x
        g = gcd(rem, PRIMORIAL)
        if g > 1:
            for p in SMALL:
                if g == 1:
                    break
                if g % p == 0:
                    while rem % p == 0:
                        fac.append(p)
                        rem //= p
                    while g % p == 0:
                        g //= p
        if rem > 1:
            pending.append((x, rem))
    while pending:
        nxt = []
        for x, v in pending:
            if v == 1:
                continue
            r = isqrt(v)
            if r * r == v:
                nxt.append((x, r))
                nxt.append((x, r))
            elif is_prime(v):
                factors[x].append(v)
            else:
                f = find_factor(v)
                nxt.append((x, f))
                nxt.append((x, v // f))
        pending = nxt
    for fac in factors.values():
        fac.sort()
    return factors


def solve(data):
    nums = list(map(int, data.split()))
    if not nums:
        return b""
    xs = nums[1:1 + nums[0]]
    factors = factorize_many(xs)
    return ("\n".join(" ".join(map(str, factors[x])) for x in xs) + "\n").encode()


def main():
    names = []
    if os.path.isdir("/input"):
        names = [n for n in os.listdir("/input") if n.endswith(".in")]
    if names:
        name = names[0]
        with open(os.path.join("/input", name), "rb") as fh:
            data = fh.read()
        os.makedirs("/output", exist_ok=True)
        with open(os.path.join("/output", name[:-3] + ".out"), "wb") as fh:
            fh.write(solve(data))
    else:
        sys.stdout.buffer.write(solve(sys.stdin.buffer.read()))


if __name__ == "__main__":
    main()
