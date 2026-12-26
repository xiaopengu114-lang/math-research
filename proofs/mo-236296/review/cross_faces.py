"""Alternative proof of the last geometry and quadratic inequalities.

Invoke from the folder containing certificate/, e.g.
    python -B review/cross_faces.py --workers 4

This deliberately reuses the standard verifier up to vertex and edge
coefficients. Coverage is checked by pairwise separation and area.
Quadratic bounds are certified by nonnegative homogeneous coefficients on
recursively bisected triangles, without finding any stationary points.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Keep assertions enabled")
sys.path.insert(0, str(Path.cwd() / "certificate"))
import verify_rational as ref

def orientation(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

def outsides(tri, other):
    # Each oriented edge supports the triangle from the right.
    for k in range(3):
        a,b=tri[k-1],tri[k]
        if all(orientation(a,b,p)<=0 for p in other):
            return True
    return False

def coverage(points, faces, lo, hi):
    assert all(lo<=x<=y<=hi for x,y in points)
    fs=[tuple(points[j] for j in f) for f in faces]
    areas=[orientation(*tri) for tri in fs]
    assert min(areas)>0
    assert sum(areas)==(hi-lo)**2
    pairs=0
    for lhs,rhs in combinations(fs,2):
        assert outsides(lhs,rhs) or outsides(rhs,lhs)
        pairs+=1
    # The finite union is closed, so no isolated gaps are possible.
    return pairs

def bisect(mat,depth=0):
    # If all matrix entries are nonnegative, so is z^T M z for z>=0.
    # Otherwise replace one or the other endpoint of an offending edge by
    # its midpoint. The new coefficient matrix is scaled by 4.
    assert min(mat[j][j] for j in range(3))>=0
    worst,i,j=min((mat[i][j],i,j) for i,j in combinations(range(3),2))
    if worst>=0:
        return 1,depth
    assert depth<48
    count,deepest=0,depth
    for k in (i,j):
        def entry(a,b):
            if a!=k and b!=k:
                return 4*mat[a][b]
            if a==b:
                return mat[i][i]+2*mat[i][j]+mat[j][j]
            other=b if a==k else a
            return 2*(mat[i][other]+mat[j][other])
        sub=[[entry(a,b) for b in range(3)] for a in range(3)]
        leaves,level=bisect(sub,depth+1)
        count+=leaves
        deepest=max(deepest,level)
    return count,deepest

def check_band(i,pool,limit):
    geom,items,obj=ref.load_band(i)
    lo,hi=ref.domain(geom[0])
    verts=obj["vertices"]
    faces=obj["triangles"]
    points=[vertex[0] for vertex in verts]
    pairs=coverage(points,faces,lo,hi)
    basis=[]
    jobs=[(geom,item) for item in items]
    for (cost,price),(_,H,B,level) in zip(pool.map(ref.evaluate,jobs),items,strict=True):
        basis.extend([(cost,price,H,B,level),(cost,price[::-1],H,B[::-1],level[::-1])])
    value=[ref.vertex(geom,basis,*v) for v in verts]
    @lru_cache(None)
    def fee(a,b):
        if a==b:
            return 0
        return ref.edge(geom,value[a],value[b])
    leaves=maxdepth=0
    for face in faces:
        # On sum(z)=1 this quadratic is twice (limit-Q)*G*10^9.
        mat=[[2*limit*ref.G-10**9*(value[a][0]+value[b][0]+fee(a,b))
              for b in face] for a in face]
        assert all(mat[j][k]==mat[k][j] for j in range(3) for k in range(3))
        count,d=bisect(mat)
        leaves+=count
        maxdepth=max(maxdepth,d)
    print("band",i,"vertices",len(points),"faces",len(faces),
          "disjoint pairs",pairs,"leaves",leaves,"depth",maxdepth,
          "bound_x_1e9",limit,flush=True)
    return len(faces),pairs,leaves,maxdepth

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--workers",type=int,default=1)
    args=ap.parse_args()
    # The per-band ceilings quoted in the manuscript are treated as
    # hypotheses to test, not trusted bounds.
    ceilings=[998146211,998144061,998921154,998613132,998257216]
    assert max(ceilings)<=999000000
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        rows=[check_band(i,pool,limit) for i,limit in enumerate(ceilings)]
    counts,pairs,leaves,depth=zip(*rows)
    print("PASS",sum(counts),"faces",sum(pairs),"pairs",
          sum(leaves),"leaves",max(depth),"maximum depth")
