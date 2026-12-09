import random, sys
seed = int(sys.argv[1]); random.seed(seed)
maxn = int(sys.argv[2]) if len(sys.argv) > 2 else 12
T = 5
out = [str(T)]
for _ in range(T):
    n = random.randint(1, maxn)
    lab = [random.randint(0, max(1, n // 2)) for _ in range(n)]
    a = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if lab[i] == lab[j]: a[i][j] = a[j][i] = 1
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    random.shuffle(pairs)
    for i, j in pairs[:random.randint(0, min(12, len(pairs)))]:
        a[i][j] ^= 1; a[j][i] = a[i][j]
    out.append(str(n))
    for r in a: out.append(' '.join(map(str, r)))
print('\n'.join(out))
