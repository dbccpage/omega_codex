import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.HilbertPolynomial
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.EulerCharacteristic
import Gln.GaussianModel.Ramanujan.Variety.Dimension.IntegralVarieties
import Gln.GaussianModel.Ramanujan.Variety.Points.AssociatedPoints
import Gln.GaussianModel.Ramanujan.Variety.Points.Ample

noncomputable section

namespace RamanujanBound.Start

open Filter Topology Asymptotics Variety

variable {k : Type} [Field k] {X : Variety k} (M : X.Mod) {a b : X.G} {x : X.A}

def mulDeg (hx : x ∈ X.deg (b - a)) : M.deg a →ₗ[k] M.deg b :=
  ((LinearMap.lsmul X.A M x).restrictScalars k).restrict fun _ h => M.smul_mem' hx h

@[simp] theorem coe_mulDeg (hx : x ∈ X.deg (b - a)) (m) : (mulDeg M hx m : M) = x • m.1 := rfl

variable [X.Projective]

theorem mulDeg_injective (hx : x ∈ X.deg (b - a)) (h : ∀ y ∈ X.ass M, x ∉ y.ideal) : Function.Injective (mulDeg (M.H 0) hx) := fun _ _ e =>
  Subtype.ext <| mapH_injective (f := LinearMap.lsmul X.A M x) (null_submodule.2 fun m (z : x • m = 0) =>
    M.mem_torsion_of_regular h (z ▸ zero_mem _)) <| by
    rw [mapH_lsmul, mapH_lsmul]; exact congrArg Subtype.val e

theorem isBigO_sections [Module.Finite X.A M] {r : ℕ} (hr : ∀ x ∈ X.supp M, x.dim ≤ r) (b g : X.G) :
    (fun n : ℕ => (M.h 0 (n • b + g) : ℝ)) =O[atTop] fun n => (n : ℝ) ^ r := by
  obtain ⟨h, hh⟩ := Projective.exists_polarises (X := X)
  obtain ⟨N, ⟨x, hx, -, reg⟩, z⟩ := ((hh.ample.avoid (I := ⊤) (X.finite_associatedPoints_of_finite M) (fun x _ z => x.isPrime.ne_top (top_le_iff.1 z)) (-b)).and
    (eventually_ne_atTop 0)).exists
  obtain ⟨P, d, e⟩ := Coherent.exists_polynomial (M := M) .of_finite hr g (N • h)
  refine IsBigO.trans (g := fun n : ℕ => (P.map (Rat.castHom ℝ)).eval (n : ℝ)) (.of_bound' ?_) ?_
  · filter_upwards [(hh.nsmul z).eventually_good M g] with n good
    rw [Polynomial.eval_natCast_map, ← Int.cast_natCast n, ← e, natCast_zsmul, good.euler, ← good.h_zero]
    have m : x ^ n ∈ X.deg (g + n • N • h - (n • b + g)) := by convert X.pow_mem hx n using 2; module
    have : M.h 0 _ ≤ M.h 0 _ := LinearMap.finrank_le_finrank_of_injective
      (mulDeg_injective M m fun y h z => reg y h (y.isPrime.mem_of_pow_mem _ z))
    simpa using this
  · simpa [Function.comp_def] using (Polynomial.isBigO_atTop_of_degree_le (P.map (Rat.castHom ℝ)) (.X ^ r)
      (by simpa using Polynomial.degree_le_of_natDegree_le d)).comp_tendsto tendsto_natCast_atTop_atTop

theorem tendsto_div_pow {f : ℕ → ℝ} {i r : ℕ} (h : f =O[atTop] fun n => (n : ℝ) ^ i) (l : i < r) : Tendsto (fun n : ℕ => f n / n ^ r) atTop (𝓝 0) :=
  (h.trans_isLittleO ((isLittleO_pow_pow_atTop_of_lt l).comp_tendsto tendsto_natCast_atTop_atTop)).tendsto_div_nhds_zero

theorem tendsto_sections [Module.Finite X.A M] {r : ℕ} (hr : ∀ x ∈ X.supp M, x.dim < r) (b g : X.G) :
    Tendsto (fun n : ℕ => (M.h 0 (n • b + g) : ℝ) / n ^ r) atTop (𝓝 0) := by
  cases r with
  | succ r => exact tendsto_div_pow (isBigO_sections M (fun x h => Nat.le_of_lt_succ (hr x h)) b g) r.lt_succ_self
  | zero =>
    have : Subsingleton (X.H 0 M) := subsingleton_of_forall_eq 0 (M.H_eq_zero_of_dim hr)
    simp [Variety.Mod.h, Module.finrank_zero_of_subsingleton]

variable (X) in
@[irreducible] def whole : X.Mod := X.O.H 0

instance (g) : Module.Finite k ((whole X).deg g) := by rw [whole]; exact Coherent.finite_H (M := X.O) .of_finite 0 g

omit [X.Projective] in
theorem finrank_whole (g) : Module.finrank k ((whole X).deg g) = X.O.h 0 g := by rw [whole]; rfl

variable [X.Integral] {t : X.Form} (ht : t.val ∉ X.torsion X.A)

include ht

theorem notMem_ideal_of_associatedPoint : ∀ y ∈ X.ass X.A, t.val ∉ y.ideal := by simpa [X.associatedPoints_ring, X.generic_ideal] using ht

theorem injective_whole (h : t.val ∈ X.deg (b - a)) : Function.Injective (mulDeg (whole X) h) := by
  rw [whole]; exact mulDeg_injective X.O h (notMem_ideal_of_associatedPoint ht)

theorem exists_gap (b : X.G) : ∃ f : ℕ → ℝ, Tendsto (fun n : ℕ => f n / n ^ X.dim) atTop (𝓝 0) ∧
    ∀ n : ℕ, X.O.h 0 (n • b + t.deg) ≤ X.O.h 0 (n • b + 0) + f n := by
  refine ⟨_, tendsto_sections (Variety.Mod.coker (X.O.mul t)) (fun x h => Point.dim_lt_of_ne fun e => ?_) b 0, fun n => ?_⟩
  · refine notMem_supp.2 (fun m => ⟨t.val, by rwa [e, X.generic_ideal], ?_⟩) h
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨m, rfl⟩
  · have := Variety.ShortExact.h_le₂ (f := X.O.mul t) (g := (X.O.twist t.deg).toQuot (X.O.mul t).hom.range)
      (.coker (null_submodule.2 fun m (z : t.val • m = 0) => X.O.mem_torsion_of_regular (notMem_ideal_of_associatedPoint ht) (z ▸ zero_mem _))) .of_finite 0 (n • b)
    rw [Variety.Mod.h_twist] at this
    rw [add_zero]; exact_mod_cast this

end RamanujanBound.Start
