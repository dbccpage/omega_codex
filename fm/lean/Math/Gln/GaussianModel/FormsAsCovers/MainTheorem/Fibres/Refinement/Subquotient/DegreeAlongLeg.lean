import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.TorsionFree
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.SiuInequality
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.GenericInjectivity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.NarrowSection

namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open Grand.Limit FormsAsCovers.Graph Filter

variable {P P' : Type} {Φ z z' : P → ℝ} {e : ℝ} {d d' : ℕ}

theorem IsLeg.square [Meets d P] {X : Summit.Model P d'} (h : IsLeg X z) : cl z * cl z = 0 := by
  have c := h.isConvex.isDivisor
  obtain ⟨n, φ, rfl⟩ := h
  have := cl_mul_cl c (c.sub (.of_unit (X.unit n φ))) fun p => by simpa [sub_eq_zero] using le_total (X.val n p φ) 0
  rwa [cl_sub, cl_unit (X.unit n φ), sub_zero] at this

theorem exists_slant [Meets 1 P] {X : Summit.Model P 2} (eq : X.vol = Tests.volume) (x : IsLeg X z) (y : IsLeg X z') (big : 0 < X.vol (z + z')) (c : IsConvex Φ) :
    ∃ e, Slant X Φ z z' e := by
  obtain ⟨ℓ, vol⟩ : ∃ ℓ : (P → ℝ) →ₗ[ℝ] ℝ, ∀ A (p : ℝ), X.vol (A + p • z) = X.vol A + p * ℓ A :=
    ⟨deg ∘ₗ LinearMap.mulRight ℝ (cl z) ∘ₗ cl, fun A p => by simp [eq, Tests.volume, sq, add_mul, mul_add, x.square, mul_comm (cl z)]; ring⟩
  have pos : 0 < ℓ z' := big.trans_eq (by rw [add_comm, ← one_smul ℝ z, vol]; simp [eq, Tests.volume, sq, y.square])
  refine ⟨ℓ Φ / ℓ z', c, div_nonneg ?_ pos.le, List.forall_mem_cons.2 ⟨x, List.forall_mem_singleton.2 y⟩, fun w m lt => ?_⟩
  · have := Free.vol_mono X c (Divisors.add_mem c (Divisors.smul_mem zero_le_one x.isConvex)) (by obtain ⟨_, _, rfl⟩ := x; simp)
    rw [vol] at this; linarith
  have k {w m : ℝ} (p : 0 ≤ w) (q : 0 ≤ m) : IsConvex (w • Φ + m • z') := Divisors.add_mem (Divisors.smul_mem p c) (Divisors.smul_mem q y.isConvex)
  obtain ⟨A, B, a, b, same⟩ : ∃ A B, IsConvex A ∧ IsConvex B ∧ A - B = w • Φ + m • z' :=
    ⟨_, _, k (posPart_nonneg w) (posPart_nonneg m), k (negPart_nonneg w) (negPart_nonneg m), by simp only [add_sub_add_comm, ← sub_smul, posPart_sub_negPart]⟩
  replace lt : 0 < ℓ A - ℓ B := (mul_pos lt pos).trans_eq (by rw [← map_sub, same]; simp; field_simp; ring)
  obtain ⟨p, p0, large⟩ := ((eventually_ge_atTop 0).and ((tendsto_id.atTop_mul_const lt).eventually_gt_atTop (X.vol (A + B) - 2 * X.vol A))).exists
  replace a := Divisors.add_mem a (Divisors.smul_mem p0 x.isConvex)
  refine ⟨p, fun t t0 => (Model.Effective.of_double (Divisors.smul_mem t0.le a) (Divisors.smul_mem t0.le b) ?_).mono (by rw [← smul_sub, add_sub_right_comm, same, add_right_comm])⟩
  rw [← smul_add, X.vol_smul (Divisors.add_mem a b) t0.le, X.vol_smul a t0.le, ← mul_add, add_right_comm, vol, vol, map_add]
  exact mul_lt_mul_of_pos_left (by dsimp at large; linarith) (pow_pos t0 _)

variable [Divisors P] [Divisors P'] {X : Summit.Model P d} {X' : Summit.Model P' d'} {π : (P → ℝ) → P' → ℝ}

theorem IsLeg.pull (f : X.Hom X' π) : IsLeg X z → IsLeg X' (π z)
  | ⟨n, φ, e⟩ => ⟨n, f.exp n φ, by rw [← e, f.val]; ext p; obtain ⟨_, k⟩ | k := f.isPull.1 p <;> simp [k]⟩

theorem Slant.pull (h : Slant X Φ z z' e) (f : X.Hom X' π) : Slant X' (π Φ) (π z) (π z') e :=
  ⟨f.isPull.convex h.round, h.nonneg, (List.forall_mem_map (l := [z, z'])).2 fun _ m => IsLeg.pull f (h.legs _ m), fun w m l => (h.scaled w m l).imp fun _ k t z =>
    ((k t z).pull f).mono fun p => by obtain ⟨_, e⟩ | e := f.isPull.1 p <;> simp [e, mul_add]⟩

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
