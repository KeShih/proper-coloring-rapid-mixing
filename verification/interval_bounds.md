# A curvature bound for the edge-pressure verifier

Within one slab and a fixed parent and child type, write the tested margin as the linear interpolation in x of the two endpoint rows after subtracting the same height integral from each row. Each row is a sum of the terms in the edge-pressure inequality.

The knot values of the two functions P(d)=ψ(d/b), rounded both ways to 1e−8, come from the Decimal table. For m≥0,
  ψ(m)=1+∫₀¹ log(1+um) du,
so 0≤−P''(d)≤1/(3b²)≤K, where K is the integer ceiling of 1/(3s²). Linear interpolation of the rounded lower knot values yields a lower bound. Interpolation of the rounded upper knot values plus K/(8·8192²) yields an upper bound. All subsequent arithmetic uses signed integer operations and explicit outward division.

Fix x and consider the d,c rectangle of a box. Extend ψ((d−c)/b) to ψ(max(d−c,0)/b). Its negative has a downward jump in first derivative at zero. Thus its second derivative is bounded above by K in the sense needed for the secant lower bound. Taking the minimum with the constant upper type cap preserves the same upper second-derivative bound. For a row with coefficients f₄,f₅ on xψ(d/b) and pₜ≤0 in its clipped terms, put D=max(0,−f₄)+max(0,−f₅) and T=Σ(−pₜ). Two applications of secant interpolation bound the deficit of the row below its four corners by
  xK[(D+T)δd²+Tδc²]/8.
This estimate is exact to second order in the widths and combines the signs of the terms before evaluating any interval.

The averaged child height is A(c,d)=∫₀¹ J(1−(1−u)c−ud)du, also defined for reversed endpoints. Its slope with respect to c lies between −max(J′)/2 and −min(J′)/2. The same holds for d. The error in interpolating a univariate function with slopes ranging over an interval of width V on an interval of length ℓ is at most Vℓ/4. Subtract x times the resulting conservative allowance
  (max J′−min J′)(δc+δd)/8
from every corner margin. A sparse table returns the minimum and maximum slopes on all child-height segments met by the box.

At fixed c,d each endpoint row is concave in x. Its quadratic coefficient of (1−x)² is nonpositive. Every clipped subset term is a minimum of affine functions of x. This remains true after subtracting the term xA and the allowances, which are linear in x. Interpolate each endpoint row from its values at the box's two x endpoints. Then interpolate the resulting affine functions with the slab weights. This is a quadratic polynomial. Its three degree-two Bernstein coefficients are the values at the two endpoints and the mean of the two crossed products. Their minimum bounds the margin from below throughout the box.

An accepted box has an integer lower bound strictly above 20 units at scale 1e8. Each slab checks every parent and child type. The control witness at 1.160, slab 40, required 65,870 boxes and 2.25 CPU seconds, measured after writing the input table. Both verifiers on this benchmark used the same underlying rational witness. The original cover required 331,849,063 boxes and 45.13 CPU seconds.
