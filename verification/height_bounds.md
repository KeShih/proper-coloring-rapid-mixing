# Verification of linear occupation slopes

The additional witness field occupation_slope contains exact rational endpoint strings for k(0) and k(1). The proof uses the line segment between these values. For a parent slab take the smaller endpoint m and for each child knot the largest of the three adjacent knots n. These substitutions increase the envelope. The backend supports values between 1/2 and 2, and an upper time limit at most 8.

For positive m,n, define
$$
 f(w,t)=w e^{1-t}(1+nt-mw)_+ .
$$
The maximum over t in [0,T] and unrestricted w≥0 occurs at $t_0=\operatorname{clip}(2-1/n,0,T)$ and $w_0=(1+nt_0)/(2m)$. Indeed, for fixed t the quadratic in w is maximized at $(1+nt)/(2m)$, giving $e^{1-t}(1+nt)^2/(4m)$. The time derivative changes its sign from positive to negative at $2-1/n$. The positive superlevel sets of f are convex since its logarithm is concave wherever f is positive. Their projection in w is an interval. Thus on a prescribed w interval the maximizing w is the projection of $w_0$ onto that interval. At this w, the maximizing time is the projection of $1+(mw-1)/n$ onto [0,T].

The implementation uses 2^-30 as the ratio grid. Rational endpoint slopes are rounded downward on each parent slab and upward on each child knot, while T is rounded upward. The unconstrained optimal ratio is enclosed by two rational divisions and the restrictions to the w and time intervals are monotone. Enclose the peak with [wl,wh] and its conditional time with [tl,tu]. The accepted upper product uses wh, exp(1−tl), and (1+n*tu−m*wl)_+. It may exceed one. At every fixed time the tail is zero for w≥35 given the stated parameter bounds. Thus the root intervals can be clipped at 35 without producing a positive value outside the retained range. The unrestricted maximum throughout this input range is at most 8 exp(−1/2)<5; an upper limit of 8 in units of the input height accommodates outward rounding.

The exponential uses convex interpolation between upper bounds on a 2^-14 grid, with each value represented on the 2^-40 value grid. All nonnegative products round upwards. The prevailing degree and palette expression on the left side of the inequality is unchanged. Derivative contraction follows by subtracting $\rho a_v k_v X_v$ from the child sum and using f for the remainder.

compare.py tests 20,880 entries for four slope profiles and several disjoint slabs against a direct 46-digit Decimal evaluation of this envelope. Every integer bound dominates its reference. The largest discrepancy is one integer unit of the 10^-8 output grid.
