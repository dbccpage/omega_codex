import Std

/- Exact rational identities used in the point-source curvature argument.
   The flow, differentiation of its jets and the uniform endpoint estimate
   are analytic hypotheses supplied by the written proof. -/
namespace PhaseKernels.PointSourceCurvature

/-- With J>0, the flat-weight curvature multiplied by 4 J^4 is 5 W² - 2 J Z. -/
def curvatureNumerator (j w z : Rat) := 5*w*w - 2*j*z

/-- Cubic equilibrium: inverse mass r, third derivative b, time t.
    Clear the denominator before comparing coefficients. -/
theorem cubic_numerator (r b t : Rat) :
    1008 * curvatureNumerator (r*t) (-b*r^3*t^4/12) (b^2*r^5*t^7/168)
      = 23*b^2*r^6*t^8 := by
  unfold curvatureNumerator
  grind

/-- Quartic equilibrium: fourth derivative d. The units here are curvature,
    before multiplication by hbar²/(2m). -/
theorem quartic_numerator (r d t : Rat) :
    10 * curvatureNumerator (r*t) 0 (-d*r^4*t^5/20)
      = d*r^5*t^6 := by
  unfold curvatureNumerator
  grind

/-- V(u)=u⁴/(1+u²)². This numerator is obtained by differentiating
    4u³/(1+u²)³ and cancelling its common denominator factor. -/
theorem hessian_numerator (u : Rat) :
    12*u^2*(1+u^2)-24*u^4 = 12*u^2*(1-u^2) := by grind

/-- The square certificate for the rational bound s/(1+s)² ≤ 1/4. -/
theorem hessian_bound_square (s : Rat) :
    (1+s)^2 - 4*s = (1-s)^2 := by grind

/-- For the planar square map (u,v) ↦ (u²-v²,2uv), contract a supplied
    physical Hessian with both Jacobian columns. The component Laplacians
    vanish. This is the coefficient identity in the pulled-back Laplacian. -/
theorem square_map_laplacian_coefficients (u v hxx hxy hyy : Rat) :
    (2*u)^2*hxx + 2*(2*u)*(2*v)*hxy + (2*v)^2*hyy
    + (-2*v)^2*hxx + 2*(-2*v)*(2*u)*hxy + (2*u)^2*hyy
    = 4*(u^2+v^2)*(hxx+hyy) := by grind

end PhaseKernels.PointSourceCurvature
