import Gln.GaussianModel.MaassForms.Automorphic.NewformExistence.HarmonicFlow
import Gln.GaussianModel.MaassForms.Automorphic.NewformExistence.PrimeLevel
import Gln.GaussianModel.MaassForms.Automorphic.AdelicLift.Main
import Gln.GaussianModel.MaassForms.Automorphic.Decay.ConstantTerm

noncomputable section
namespace Maass.Automorphic.Exists
open Adelic Lift Statement UpperHalfPlane Module.End
open scoped MatrixGroups RealInnerProductSpace

theorem exists_joint {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type} (A : ι → E →L[ℝ] E) {V : Submodule ℝ E} [FiniteDimensional ℝ V] (z : V ≠ ⊥)
    (m : ∀ i, ∀ v ∈ V, A i v ∈ V) (s : ∀ i, ∀ v ∈ V, ∀ w ∈ V, ⟪A i v, w⟫ = ⟪v, A i w⟫) (c : ∀ i j, ∀ v ∈ V, A i (A j v) = A j (A i v)) :
    ∃ v ∈ V, v ≠ 0 ∧ ∀ i, ∃ c : ℝ, A i v = c • v := by
  have := Submodule.nontrivial_iff_ne_bot.2 z
  have h := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute (T := fun i => (A i).toLinearMap.restrict (m i)) (fun i v w => s i v v.2 w w.2)
    fun i j _ => LinearMap.ext fun v => Subtype.ext (c i j v v.2)
  obtain ⟨χ, n⟩ := not_forall.1 (iSup_eq_bot.not.1 (h.trans_ne top_ne_bot))
  obtain ⟨v, a, b⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  exact ⟨v, v.2, by simpa, fun i => ⟨χ i, congrArg Subtype.val (mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 a i))⟩⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {v : H ℓ} {f : ℍ → ℝ} {p : ℕ} {k : ℝ → ℝ}

theorem classic_hecke (h : Classic 1 v f) (q : p.Prime) (d : ¬p ∣ 1 * ℓ) : Classic 1 (heckeOp ℓ 1 p v) (heckeSum p f) := by
  refine ⟨h.hecke q d, ((h.hecke q d).fixed_iff (one ℓ)).1 fun u m => ?_⟩
  choose j a using fun i => (existsUnique_hecke q d (t := u * Adelic.hecke ℓ 1 p i) (by
    obtain ⟨x, a, y, b, e⟩ := DoubleCoset.mem_doubleCoset.1 (hecke_mem q d i)
    exact DoubleCoset.mem_doubleCoset.2 ⟨_, mul_mem m a, y, b, by simp only [e, mul_assoc]⟩)).exists
  simp only [heckeOp, sum_apply, map_sum]
  refine Fintype.sum_bijective j (Finite.injective_iff_bijective.1 fun x y e => ?_) _ _ fun i => ?_
  · exact (existsUnique_hecke q d (hecke_mem q d y)).unique (by simpa [mul_assoc, e] using mul_mem (inv_mem (a x)) (a y)) (by simp)
  · simpa only [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left] using congrArg (rep (Adelic.hecke ℓ 1 p (j i))) (h.fixed (one ℓ) _ (a i))

theorem padded_hecke {N} (q : p.Prime) (d : ¬p ∣ N) (f) : padded (heckeSum p f) = heckeAll N p (padded f) := funext fun z => by
  by_cases l : 0 < z.im
  · simpa [padded_coe _ ⟨z, l⟩, hecke_eq q d, q.ne_zero, heckeSum] using hecke_padded (N := N) (n := p) f ⟨z, l⟩
  · simp [heckeAll_prime q, fold, padded_apply, l, q.pos]

variable [Adelic.Decay ℓ]

theorem exists_eigenvector : ∃ (v : H ℓ) (f k : _) (c μ : ℝ), Classic 1 v f ∧ f ≠ 0 ∧ Test k ∧ c ≠ 0 ∧ smear k f = c • f ∧ smear (radial k) f = μ • f ∧
    ∀ p, p.Prime → ¬p ∣ ℓ → ∃ b : ℂ, heckeAll ℓ p (padded f) = b • padded f := by
  obtain ⟨v, z, h⟩ := exists_spherical (ℓ := ℓ)
  have n := one ℓ
  obtain ⟨δ, p⟩ := (positive n h z).exists
  have t := test_bump δ
  have k : IsCompactOperator (selberg n (bump δ)) := (Adelic.Decay.isHilbertSchmidt (smooth_kern n t)).isCompactOperator
  obtain ⟨c, e, z⟩ := not_forall₂.1 ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero k (selberg_symm n t)).not.2 fun e => by simp [e] at p)
  have := ContinuousLinearMap.finite_dimensional_eigenspace k c z
  have l {v} (m : selberg n (bump δ) v = c • v) : Classic 1 v (c⁻¹ • shadow n (bump δ) v) := by simpa [m, z] using (classic_shadow n t v).smul c⁻¹
  let P := {p : ℕ // p.Prime ∧ ¬p ∣ 1 * ℓ}
  have s {v f k} (h : Classic 1 v f) (t : Test k) (p : P) := (acts_hecke p.2.1 p.2.2).choose_spec.1.comm n t h ((classic_hecke h p.2.1 p.2.2).fixed n)
  have j := exists_joint (fun i : Option P => i.elim (selberg n (radial (bump δ))) (heckeOp ℓ 1 ·)) e
  simp only [mem_eigenspace_iff, Option.forall, Option.elim, ContinuousLinearMap.coe_coe] at j
  obtain ⟨v, m, o, ⟨μ, a⟩, b⟩ := j ⟨fun v m => by rw [← (l m).radial_comm n t t, m, map_smul], fun p v m => by rw [← s (l m) t, m, map_smul]⟩
    ⟨fun v _ w _ => selberg_symm n t.rad v w, fun p v a w b => (inner_heckeOp p.2.1 p.2.2 ((l a).fixed n) ((l b).fixed n)).1⟩
    ⟨⟨by simp, fun p v m => (s (l m) t.rad p).symm⟩, fun p => ⟨fun v m => s (l m) t.rad p, fun q v m =>
      (((classic_hecke (l m) q.2.1 q.2.2).hecke p.2.1 p.2.2).eq_iff ((classic_hecke (l m) p.2.1 p.2.2).hecke q.2.1 q.2.2)).2 (padded_injective (by
        simp only [padded_hecke p.2.1 p.2.2, padded_hecke q.2.1 q.2.2, heckeAll_comm (periodic_padded (l m).2) p.2.1 q.2.1]))⟩⟩
  have h := l m
  refine ⟨v, _, _, c, μ, h, (h.1.eq_iff .zero).not.1 o, t, z, ((h.classical_selberg_convolution n t).1.eq_iff (h.1.smul _)).1 m, ((h.classical_selberg_convolution n t.rad).1.eq_iff (h.1.smul _)).1 a, fun p q d => ?_⟩
  obtain ⟨b, e⟩ := b ⟨p, q, by simpa⟩
  exact ⟨b, by rw [← padded_hecke q d, ((h.hecke q (by simpa)).eq_iff (h.1.smul _)).1 e, map_smul]; rfl⟩

theorem isCuspForm {c μ : ℝ} (h : Classic 1 v f) (t : Test k) (z : c ≠ 0) (a : smear k f = c • f) (b : smear (radial k) f = μ • f) : IsCuspForm ℓ (f ·) := by
  have n := one ℓ
  have x := h.smul c⁻¹
  have e : smear k (c⁻¹ • f) = f := by rw [smear_const_smul, a, inv_smul_smul₀ z]
  have w := smoothed_bounded_eigenfunction_of_weak n (μ := c⁻¹ * μ) t x (((x.classical_selberg_convolution n t.rad).1.eq_iff ((x.classical_selberg_convolution n t).1.smul _)).2 (by rw [e, smear_const_smul, b, smul_smul]))
  have o := over_shadow n t (c⁻¹ • v)
  rw [shadow_eq n t x.1 x.2] at o
  rw [e] at w o
  obtain ⟨C, l⟩ := w.3
  have i : Invariant ℓ f := by simpa using h.2
  refine ⟨w.2.1, ⟨_, w.2.2⟩, i.map _, fun γ => ⟨0, .of_bound C (.of_forall fun _ => by simpa using l _)⟩, fun γ z => ?_⟩
  have q (x : ℝ) : value (kern n k) (c⁻¹ • v) ((real z.toSL2R)⁻¹ * real (upper x) * (rat (intSLToRationalGL γ))⁻¹ : G ℓ) = f (γ • (-x +ᵥ z)) := by
    rw [o.eq_part n h.2 _ (mul_mem (mul_mem (inv_mem (real_mem _)) (real_mem _)) (inv_mem (int_mem_part n (mem_Gamma0.2 (one_dvd _)))))]
    simp only [mul_inv_rev, inv_inv, mul_smul, Lift.real_smul, toSL2R_smul_I, int_smul]
    congr 2; simp [inv_smul_eq_iff, upper_smul]
  have s := Decay.constant_eq_zero (smooth_kern n t) (c⁻¹ • v) (real z.toSL2R)⁻¹ (inv_mem ⟨intSLToRationalGL γ, rfl⟩) (T := -ℓ)
    fun x => by simpa only [q, neg_add, neg_neg] using periodic_cusp i γ z (-x)
  simp only [q] at s
  rw [intervalIntegral.integral_comp_neg fun x => f (γ • (x +ᵥ z)), intervalIntegral.integral_symm, neg_zero, neg_neg, neg_eq_zero] at s
  rw [intervalIntegral.integral_ofReal, s, Complex.ofReal_zero]

theorem exists_newform : ∃ f a, IsNewform ℓ f a := by
  obtain ⟨v, f, k, c, μ, h, z, t, n, a, b, e⟩ := exists_eigenvector (ℓ := ℓ)
  have l {f : ℍ → ℝ} (h : IsCuspForm ℓ (f ·)) : ∃ C, ∀ z, ‖f z‖ ≤ C := by simpa using h.bounded (NeZero.ne ℓ)
  obtain ⟨⟨w, j⟩, u⟩ := exists_fricke h (l (isCuspForm h t n a b))
  obtain ⟨ε, o, z⟩ : ∃ ε : ℝ, ε * ε = 1 ∧ f + ε • (f <| fricke ℓ • ·) ≠ 0 := by
    contrapose! z
    linear_combination (norm := module) (2⁻¹ : ℝ) • (z 1 (by simp) + z (-1) (by simp))
  have x := h.add (j.smul ε)
  set g := f + ε • (f <| fricke ℓ • ·)
  have s {k} {c : ℝ} (t : Test k) (a : smear k f = c • f) : smear k g = c • g := by
    have : smear k (f <| fricke ℓ • ·) = c • (f <| fricke ℓ • ·) := funext fun z => (smear_smul k f ((fricke ℓ).mapGL ℝ) z).symm.trans (congrFun a _)
    rw [t.smear_add h.1.continuous (j.1.smul ε).continuous, smear_const_smul, a, this]; module
  have m := isCuspForm x t n (s t a) (s t.rad b)
  choose A q using heckeAll_eigen (N := ℓ) (periodic_padded x.2) fun p q => by
    by_cases d : p ∣ ℓ
    · rw [(Nat.prime_dvd_prime_iff_eq q Fact.out).1 d, (exists_fricke x (l m)).2,
        show (g <| fricke ℓ • ·) = ε • g by ext; simp [g, mul_add, ← mul_assoc, o, add_comm], map_smul]
      exact ⟨-ε, by simp⟩
    obtain ⟨b, e⟩ := e p q d
    rw [show padded g = padded f + (-ε : ℂ) • heckeAll ℓ ℓ (padded f) by simp [g, u], heckeAll_add, heckeAll_smul,
      heckeAll_comm (periodic_padded h.2) q Fact.out, e, heckeAll_smul]
    exact ⟨b, by module⟩
  refine ⟨_, fun n => A n / √n, ⟨m, fun e => z (funext fun x => by simpa using congrFun e x), fun n _ => funext fun z => ?_⟩, fun M d φ a b c => ?_⟩
  · simp only [hecke_padded, q, Pi.smul_apply, padded_coe, smul_eq_mul, mul_div_right_comm]
  obtain rfl := ((Nat.dvd_prime Fact.out).1 (dvd_of_mul_right_dvd b)).resolve_right a.ne
  obtain ⟨odd, rfl⟩ : ∃ odd : Bool, d = ℓ ^ odd.toNat := by simpa using (Nat.dvd_prime Fact.out).1 b
  simpa only [one_mul] using petersson_oldform_eq_zero x (l m) c odd

theorem newformsExist (h : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Adelic.Decay ℓ) : NewformsExist := fun _ p => have := Fact.mk p; exists_newform

end Maass.Automorphic.Exists
