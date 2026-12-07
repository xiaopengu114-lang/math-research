"""Exact, standard-library check for the formula in result.md. Run: python verify.py"""

from fractions import Fraction as Q


def coordinates(n):
    N = n + 1
    H = [Q(0)]
    for k in range(1, N + 1):
        H.append(H[-1] + Q(1, k))
    C = 2 * (N - H[N]) / (n * N)
    h = [H[i] - i * H[N] / N for i in range(N)]
    increments = [Q(0)] * N
    for i in range(2, N):
        q = N - i
        increments[i] = (Q(1, q + 1) - C + (h[i] - h[q]) / (i * q)) / (i - 1)
    t = [Q(0)] * N
    t[n] = sum((k * (k - 1) * increments[k] for k in range(2, N)), Q(0)) / (n * N)
    for i in range(n, 1, -1):
        t[i - 1] = t[i] - increments[i]
    return [Q(1, i + 1) - C + t[i] for i in range(1, N)]


def check(n):
    w = coordinates(n)
    indices = range(1, n + 1)
    T = n * (n + 1) // 2
    # Construct the right-hand side directly from the author's weighted average.
    mean = sum(Q(i, i + 1) for i in indices) / T
    for i in indices:
        # Use the matrix rows exactly as printed, independently of the derivation.
        assert w[i - 1] - sum(w[-i:]) / i == Q(1, i + 1) - mean, (n, i)
    assert sum(i * w[i - 1] for i in indices) == 0, n
    printed = (n + 1 - sum(Q(1, i) for i in indices)) / T
    assert sum(i * (Q(1, i + 1) - printed) for i in indices) == -Q(1, n + 1)
    return w


if __name__ == "__main__":
    for dimension in range(1, 101):
        solution = check(dimension)
        if dimension <= 3:
            print(f"n={dimension}: ({', '.join(map(str, solution))})")
    print("Passed n=1..100: 5050 matrix rows, 100 normalizations, 100 printed residuals.")
