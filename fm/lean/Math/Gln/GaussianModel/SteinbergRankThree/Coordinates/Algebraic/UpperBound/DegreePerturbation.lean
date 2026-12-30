import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.ThinJets.Main
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.Inequalities

noncomputable section

namespace SteinbergRankThree.Coordinates.Theta.Upper
open Filter Topology GaussianFoundations Maass Half

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [Complete K] [AdicAction σ K] {J : Type} [Fintype J] {w w' ε s : ℝ}

theorem exists_margin {A : Addr → ℝ} (t : IsThickness A) (e : 0 < ε) : ∃ A', IsThickness A' ∧ A ≤ A' ∧ mass A' - mass A ≤ ε ∧
    ∀ᶠ p : G × Addr in 𝓝 (1, 0), ∀ u, 0 < A ((u - p.2) * p.1.1.1) → A ((u - p.2) * p.1.1.1) < A' u := by
  obtain ⟨cont, C, c, out⟩ := t
  obtain ⟨b, one, -, supp, mem⟩ := exists_continuous_one_zero_of_isCompact c isClosed_empty (by simp)
  have fam : IsFamily fun (δ : ℝ) u => A u + δ * b u := ⟨by fun_prop, fun _ => ⟨_, c.union supp, .of_forall fun δ u n => by
    simpa [image_eq_zero_of_notMem_tsupport (n <| .inr ·)] using out u (n <| .inl ·)⟩⟩
  obtain ⟨δ, p, l⟩ := ((fam.continuous_mass.tendsto 0).eventually_le_const (lt_add_of_pos_right _ e)).exists_gt
  refine ⟨_, fam.isThickness δ, fun u => le_add_of_nonneg_right (mul_nonneg p.le (mem u).1), by simpa [add_comm ε] using l, ?_⟩
  have := c.eventually_forall_of_forall_eventually (x₀ := ((1 : G), (0 : Addr)))
    (P := fun p x => A x < A (x * (p.1.1⁻¹ : Addrˣ) + p.2) + δ * b (x * (p.1.1⁻¹ : Addrˣ) + p.2)) fun x m =>
      ContinuousAt.eventually_lt (by fun_prop) (Continuous.continuousAt (by fun_prop)) (by simpa [one m])
  exact this.mono fun p h u k => by simpa using h _ (by_contra fun n => (out _ n).not_gt k)

theorem conditionsAt_le_add {A A' : J → Addr → ℝ} (t : ∀ a, IsThickness (A a)) (t' : ∀ a, IsThickness (A' a)) (le : ∀ a, A a ≤ A' a) (p : 0 < w)
    (l : w ≤ w') (ps : 0 < s) (g z) (Y : J → K.Sub Unit) : conditionsAt g z (s * w') (s • A') Y ≤
      conditionsAt g z (s * w) (s • A) Y + (w' ^ 3 - w ^ 3 + ∑ a, (mass (A' a) - mass (A a))) * s ^ 3 := by
  have indep : LinearIndependent ℚ_[ℓ] (Coordinates.lower (coefOf z.vec 0) z.vec) := .of_comp (coefOf z.vec 0).field.val.toLinearMap (Thin.indep_lower z)
  have th {A} (t : IsThickness A) : IsThickness fun u => s * A (u * g.1.1) := (t.comp_mul _).const_mul ps.le
  have a := count_le_add (adic K _) indep (mul_pos ps p) (μ := fun a => ⟨0, _, Y a⟩) (ν := fun a => ⟨0, _, Y a⟩) (fun a => th (t a))
    (fun a => th (t' a)) fun _ => rfl
  have b := count_mono (adic K _) indep (mul_pos ps p) (M := .range fun a => ⟨0, fun u => s * A' a (u * g.1.1), Y a⟩)
    ⟨Set.finite_range _, Set.forall_mem_range.2 fun a => th (t' a)⟩ (mul_le_mul_of_nonneg_left l ps.le)
  have e (a) : (fun u => s * A a (u * g.1.1)) ⊔ (fun u => s * A' a (u * g.1.1)) = _ := sup_eq_right.2 fun u => mul_le_mul_of_nonneg_left (le a _) ps.le
  simp only [e, excess_self₃, mul_zero, add_zero, mass_const_mul _ ps.le, mass_comp_mul, G.modulus, one_pow, div_one, ← mul_sub, ← Finset.mul_sum] at a
  simp only [conditionsAt, Pi.smul_apply, smul_eq_mul]
  linarith

end SteinbergRankThree.Coordinates.Theta.Upper
