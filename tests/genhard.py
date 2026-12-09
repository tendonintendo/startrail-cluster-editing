import random, sys
mode=sys.argv[1]; seed=int(sys.argv[2]); T=int(sys.argv[3])
random.seed(seed)
out=[str(T)]
for _ in range(T):
    if mode=='dense':          # small dense random graph, answer often near 12
        n=random.randint(7,9)
        a=[[0]*n for _ in range(n)]
        for i in range(n):
            for j in range(i+1,n):
                v=random.randint(0,1); a[i][j]=a[j][i]=v
    else:                      # big cluster graph, all 12 edits packed into a few vertices
        n=random.randint(56,64)
        cl=random.randint(2,4)
        lab=[random.randrange(cl) for _ in range(n)]
        a=[[0]*n for _ in range(n)]
        for i in range(n):
            for j in range(i+1,n):
                if lab[i]==lab[j]: a[i][j]=a[j][i]=1
        S=random.sample(range(n),8)
        pairs=[(i,j) for x,i in enumerate(S) for j in S[x+1:]]
        random.shuffle(pairs)
        for i,j in pairs[:12]:
            a[i][j]^=1; a[j][i]=a[i][j]
    out.append(str(n))
    for r in a: out.append(' '.join(map(str,r)))
print('\n'.join(out))
