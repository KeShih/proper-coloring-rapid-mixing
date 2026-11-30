"""Accelerate just the effective-height vector with certified fixed-point arithmetic."""
from pathlib import Path
from decimal import Decimal,ROUND_CEILING,ROUND_FLOOR
import subprocess, tempfile, os
from fractions import Fraction

def emit(out,h,caps,s,first,end,alg,occupation_slope):
    I=alg.Interval
    workdir=Path(__file__).resolve().parent
    def fl(z):return int(z.to_integral_value(rounding=ROUND_FLOOR))
    def ce(z):return int(z.to_integral_value(rounding=ROUND_CEILING))
    grid=1<<30; stride=1<<16; unit=1<<40
    delta=I('1e-8')
    n=len(h[0])-1
    if not isinstance(occupation_slope, list) or len(occupation_slope)!=2:
        raise ValueError("occupation_slope must contain its two endpoint values")
    left,right = [Fraction(a) for a in occupation_slope]
    if min(left,right)<Fraction(1,2) or max(left,right)>2:
        raise ValueError("the integer backend supports slopes between 1/2 and 2")
    slopes=[((n-k)*left+k*right)/n for k in range(n+1)]
    mins=[int(min(slopes[k],slopes[k+1])*grid) for k in range(n)]
    maxs=[-int((-max(slopes[max(0,k-1):min(n,k+1)+1])*grid)//1) for k in range(n+1)]
    rho2=I('2.71828')/I(1).exp()
    times=[2*ce((I(grid//2)*min(n,k+1)/(n*(s-delta))).hi) for k in range(n+1)]
    if max(times)>8*grid:raise ValueError("fast backend requires child mass cap at most eight")
    count=(max(times)+stride-1)//stride
    # The exponential is decreasing and convex. Interpolate upper endpoint
    # values on a coarser grid to obtain an upper bound throughout each cell.
    table=[ce((I(unit)*(1-I(k*stride)/grid).exp()).hi) for k in range(count+1)]
    with tempfile.TemporaryDirectory() as path:
        target=Path(path)
        with (target/'input').open('w') as f:
            print(n,len(h),first,end,file=f)
            for row in h:print(*row,file=f)
            print(*times,file=f);print(*mins,file=f);print(*maxs,file=f)
            print(count,file=f);print(*table,file=f)
            for z in range(len(h)):
                for j in range(len(h)):
                    lo=rho2*(caps[z+1]-delta)/(caps[j]-delta)
                    hi=rho2*(caps[z]-delta)/(caps[j+1]-delta)
                    print(fl((I(unit)*lo).lo),ce((I(unit)*hi).hi),file=f)
        binary=target/'fast_heights'
        subprocess.run([os.getenv('CXX','c++'),'-std=c++17','-O3','-ftrapv',str(workdir/'slope_heights.cpp'),'-o',str(binary)],check=True)
        with (target/'input').open() as f:
            out.flush()
            subprocess.run([str(binary)],stdin=f,stdout=out,check=True)
            out.seek(0,2)
