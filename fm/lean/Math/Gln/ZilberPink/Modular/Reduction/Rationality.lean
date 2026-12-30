import Mathlib
import Gln.ZilberPink.Modular.Reduction.Statement
import Gln.ZilberPink.ModularCurves.AxSchanuel.Main
import Gln.ZilberPink.ModularCurves.LocalBranches.Main
import Gln.ZilberPink.ModularCurves.JInvariant.Lemmas
import Gln.ZilberPink.ModularCurves.JInvariant.Main
import Gln.ZilberPink.ModularCurves.JInvariant.Surjectivity
import Gln.ZilberPink.ModularCurves.JInvariant.LatticeJInvariant
import Gln.ZilberPink.ModularCurves.GeneralField.FinitenessAlgebraicity
import Gln.ZilberPink.ModularCurves.GeneralField.Descent
import Gln.ZilberPink.ModularCurves.AxSchanuel.GoodArcs
import Gln.ZilberPink.ModularCurves.Counting.Curve
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.Z.T1Rat

open MvPolynomial

noncomputable section

theorem modularJComplex_agree_of_im_pos {z : ℂ} (h : 0 < z.im) : ZilberPinkModular.modularJComplex z = ZilberPinkModularCurves.modularJComplex₂ z := by
  rw [ZilberPinkModular.modularJComplex, dif_pos h, ZilberPinkModularCurves.J.MatrixRelationBasics.jC_eq_jF_mk (show z ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅ from h)]

theorem pre_countable (h3b : ZilberPinkModular.Z.R3b) {z : ZilberPinkModular.Z.OpenUnitInterval → ℂ} (hzA : z ∈ ZilberPinkModular.Z.AnalyticOnUnitIntervalAlgebra)
    (hnc : ∃ s s' : ZilberPinkModular.Z.OpenUnitInterval, z s ≠ z s') {C : Set ℂ} (hC : C.Countable) :
    {s : ZilberPinkModular.Z.OpenUnitInterval | z s ∈ C}.Countable := by
  have e : {s : ZilberPinkModular.Z.OpenUnitInterval | z s ∈ C} =
      ⋃ c ∈ C, {s : ZilberPinkModular.Z.OpenUnitInterval | (z - algebraMap ℂ (ZilberPinkModular.Z.OpenUnitInterval → ℂ) c) s = 0} := by
    ext s; simp [sub_eq_zero]
  rw [e]
  refine hC.biUnion fun c _ => h3b _ ?_ ?_
  · exact ZilberPinkModular.Z.AnalyticOnUnitIntervalAlgebra.sub_mem hzA (ZilberPinkModular.Z.AnalyticOnUnitIntervalAlgebra.algebraMap_mem c)
  · intro h0
    obtain ⟨s, s', hss⟩ := hnc
    apply hss
    have h1 := congrFun h0 s
    have h2 := congrFun h0 s'
    simp [sub_eq_zero] at h1 h2
    rw [h1, h2]

theorem orbit_countable (a : ℂ) : {u : ℂ | u ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅ ∧ ZilberPinkModularCurves.modularJComplex₂ u = a}.Countable := by
  have := ZilberPinkModularCurves.C.TorsionBoundAndJInvariantImage.sl2_countable
  rcases Set.eq_empty_or_nonempty {u : ℂ | u ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅ ∧ ZilberPinkModularCurves.modularJComplex₂ u = a} with h | ⟨u0, hu0, hja⟩
  · rw [h]; exact Set.countable_empty
  · refine (Set.countable_range (fun γ : Matrix.SpecialLinearGroup (Fin 2) ℤ =>
      ((γ • (⟨u0, hu0⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ))).mono ?_
    rintro u ⟨hu, hju⟩
    obtain ⟨γ, hγ⟩ := ZilberPinkModularCurves.J.J3c_holds ⟨u0, hu0⟩ ⟨u, hu⟩
      (by rw [← ZilberPinkModularCurves.J.MatrixRelationBasics.jC_eq_jF_mk hu0, ← ZilberPinkModularCurves.J.MatrixRelationBasics.jC_eq_jF_mk hu, hja, hju])
    exact ⟨γ, (congrArg (fun τ : UpperHalfPlane => (τ : ℂ)) hγ).symm⟩

theorem countable_preimage_modularJComplex_comp (h3b : ZilberPinkModular.Z.R3b) {z : ZilberPinkModular.Z.OpenUnitInterval → ℂ} (hzA : z ∈ ZilberPinkModular.Z.AnalyticOnUnitIntervalAlgebra)
    (hz : ∀ s, 0 < (z s).im) (hnc : ∃ s s' : ZilberPinkModular.Z.OpenUnitInterval, z s ≠ z s') {B : Set ℂ}
    (hB : B.Countable) : {s : ZilberPinkModular.Z.OpenUnitInterval | ZilberPinkModularCurves.modularJComplex₂ (z s) ∈ B}.Countable := by
  refine (pre_countable h3b hzA hnc (hB.biUnion fun a _ => orbit_countable a)).mono ?_
  intro s hs
  simp only [Set.mem_setOf_eq, Set.mem_iUnion]
  exact ⟨_, hs, hz s, rfl⟩

theorem univ_not_countable : ¬ (Set.univ : Set ZilberPinkModular.Z.OpenUnitInterval).Countable := by
  intro h
  have h1 : Countable ZilberPinkModular.Z.OpenUnitInterval := Set.countable_univ_iff.mp h
  have h2 := Cardinal.mk_Ioo_real (show (0 : ℝ) < 1 by norm_num)
  have h3 : Cardinal.mk ZilberPinkModular.Z.OpenUnitInterval ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  rw [h2] at h3
  exact absurd h3 (not_le.mpr Cardinal.aleph0_lt_continuum)

theorem pigeon {α ι : Type} {A : Set α} (hA : ¬ A.Countable) {I : Set ι} (hI : I.Countable)
    (B : ι → Set α) (hsub : A ⊆ ⋃ i ∈ I, B i) : ∃ i ∈ I, ¬ (B i).Countable := by
  by_contra h
  push Not at h
  exact hA ((hI.biUnion h).mono hsub)

theorem eval_diffAt {n : ℕ} (P : MvPolynomial (Fin n) ℂ) {f : ℂ → Fin n → ℂ} {u : ℂ}
    (hf : ∀ k, DifferentiableAt ℂ (fun v => f v k) u) :
    DifferentiableAt ℂ (fun v => MvPolynomial.eval (f v) P) u := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p k hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (hf k)

theorem Hc_infinite : ZilberPinkModularCurves.UpperHalfPlaneSet₅.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n : ℂ) + 1) * Complex.I) ?_ ?_
  · intro a b h
    have h' := congrArg Complex.im h
    simp at h'
    exact_mod_cast h'
  · intro n
    show 0 < (((n : ℂ) + 1) * Complex.I).im
    simp
    positivity

end

end ZilberPinkModular.Z.T1Rat

namespace ZilberPinkModular.Z.T1Rat

open MvPolynomial

noncomputable section

theorem aeval_id {n : ℕ} (x : Fin n → ℂ) (F : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.aeval x F = MvPolynomial.eval x F := by
  rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
  rfl

theorem dim_le_one (f : MvPolynomial (Fin 2) ℂ) (hf : f ≠ 0) :
    ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {f}) ≤ 1 := by
  have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hf)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field] at h1
  simp only [Nat.card_eq_fintype_card, ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat,
    zero_add] at h1
  generalize ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {f}) = d at h1 ⊢
  induction d using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      exfalso
      have h5 : (((⊤ : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) ≤ ((2 : ℕ∞) : WithBot ℕ∞) := h1
      have h6 := WithBot.coe_le_coe.mp h5
      simp at h6
    | coe n =>
      have h5 : (((n : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) ≤ ((2 : ℕ∞) : WithBot ℕ∞) := h1
      have h6 := WithBot.coe_le_coe.mp h5
      have h3 : n + 1 ≤ 2 := by exact_mod_cast h6
      have h4 : n ≤ 1 := by omega
      show (((n : ℕ∞)) : WithBot ℕ∞) ≤ ((1 : ℕ∞) : WithBot ℕ∞)
      exact WithBot.coe_le_coe.mpr (by exact_mod_cast h4)

theorem curve_of (f : MvPolynomial (Fin 2) ℂ) (hf : Prime f) :
    ∃ C : ZilberPinkModularCurves.Curve 2, (∀ x, x ∈ C.V ↔ MvPolynomial.eval x f = 0) ∧
      ∀ k : Fin 2, k ∈ C.S ↔ ∀ a : ℂ, MvPolynomial.X k - MvPolynomial.C a ∉ Ideal.span {f} := by
  have hp : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  obtain ⟨C, hV, hS, -⟩ := ZilberPinkModularCurves.E.E1b_holds ℂ 2 (Ideal.span {f}) hp (dim_le_one f hf.ne_zero)
  refine ⟨C, fun x => ?_, hS⟩
  rw [ZilberPinkModularCurves.Curve.V] at *
  rw [hV]
  constructor
  · intro hx
    have := hx f (Ideal.subset_span rfl)
    rwa [aeval_id] at this
  · intro hx F hF
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hF
    rw [aeval_id, map_mul, hx, mul_zero]

theorem exists_factor (G : MvPolynomial (Fin 2) ℂ) (hG : G ≠ 0) (v : ZilberPinkModular.Z.OpenUnitInterval → Fin 2 → ℂ)
    (hGz : ∀ s, MvPolynomial.eval (v s) G = 0) :
    ∃ f : MvPolynomial (Fin 2) ℂ, Prime f ∧ ¬ {s | MvPolynomial.eval (v s) f = 0}.Countable := by
  classical
  obtain ⟨fs, hfs, u, hu⟩ := UniqueFactorizationMonoid.exists_prime_factors G hG
  have hsub : (Set.univ : Set ZilberPinkModular.Z.OpenUnitInterval) ⊆ ⋃ f ∈ (fs.toFinset :
      Set (MvPolynomial (Fin 2) ℂ)), {s | MvPolynomial.eval (v s) f = 0} := by
    intro s _
    have h0 : MvPolynomial.eval (v s) (fs.prod * ↑u) = 0 := by
      rw [hu]; exact hGz s
    rw [map_mul, map_multiset_prod] at h0
    have hu0 : MvPolynomial.eval (v s) (↑u : MvPolynomial (Fin 2) ℂ) ≠ 0 :=
      (u.isUnit.map (MvPolynomial.eval (v s))).ne_zero
    have h1 := (mul_eq_zero.mp h0).resolve_right hu0
    obtain ⟨a, ha, ha0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h1)
    simp only [Set.mem_iUnion]
    exact ⟨a, by simpa using ha, ha0⟩
  obtain ⟨f, hf, hfc⟩ := pigeon univ_not_countable (Finset.countable_toSet _) _ hsub
  exact ⟨f, hfs f (by simpa using hf), hfc⟩

def moebiusNumeratorPoly (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (k : Fin 2) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C ((γ k 0 0 : ℤ) : ℂ) * MvPolynomial.X k + MvPolynomial.C ((γ k 0 1 : ℤ) : ℂ)

def moebiusDenominatorPoly (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (k : Fin 2) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C ((γ k 1 0 : ℤ) : ℂ) * MvPolynomial.X k + MvPolynomial.C ((γ k 1 1 : ℤ) : ℂ)

def moebiusPullbackPoly (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (H : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  ∑ m ∈ H.support, MvPolynomial.C (H.coeff m) *
    ∏ k, (moebiusNumeratorPoly γ k ^ m k * moebiusDenominatorPoly γ k ^ (H.degreeOf k - m k))

theorem eval_moebiusPullbackPoly (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (H : MvPolynomial (Fin 2) ℂ)
    (v : Fin 2 → ℂ) (hv : ∀ k, v k ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅) :
    MvPolynomial.eval v (moebiusPullbackPoly γ H) =
      (∏ k, (((γ k 1 0 : ℤ) : ℂ) * v k + ((γ k 1 1 : ℤ) : ℂ)) ^ H.degreeOf k) *
        MvPolynomial.eval (ZilberPinkModularCurves.act γ v) H := by
  rw [MvPolynomial.eval_eq' (ZilberPinkModularCurves.act γ v) H, Finset.mul_sum]
  simp only [moebiusPullbackPoly, moebiusNumeratorPoly, moebiusDenominatorPoly, map_sum, map_mul, map_prod, map_pow, map_add, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  have hle : m k ≤ H.degreeOf k := MvPolynomial.monomial_le_degreeOf k hm
  have hd := ZilberPinkModularCurves.I.DenseArcs.den_ne (γ k) (hv k)
  have hd' : v k * ((γ k 1 0 : ℤ) : ℂ) + ((γ k 1 1 : ℤ) : ℂ) ≠ 0 := by rwa [mul_comm] at hd
  simp only [ZilberPinkModularCurves.act, ZilberPinkModularCurves.moebiusActionComplex]
  rw [div_pow]
  conv_rhs => rw [← Nat.sub_add_cancel hle, pow_add]
  field_simp

theorem moebius_apply_inv_cancel (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) {t : ℂ} (ht : t ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅) :
    ZilberPinkModularCurves.moebiusActionComplex γ (ZilberPinkModularCurves.moebiusActionComplex γ⁻¹ t) = t := by
  have h1 := ZilberPinkModularCurves.I.mobius_eq_coe_smul γ⁻¹ ⟨t, ht⟩
  have h2 := ZilberPinkModularCurves.I.mobius_eq_coe_smul γ (γ⁻¹ • (⟨t, ht⟩ : UpperHalfPlane))
  rw [h1, h2, smul_inv_smul]

theorem moebiusPullbackPoly_ne_zero (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (H : MvPolynomial (Fin 2) ℂ)
    (hH : H ≠ 0) : moebiusPullbackPoly γ H ≠ 0 := by
  intro hQ
  apply hH
  refine MvPolynomial.funext_set (fun _ => ZilberPinkModularCurves.UpperHalfPlaneSet₅) (fun _ => Hc_infinite) fun t ht => ?_
  have ht' : ∀ k, t k ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅ := fun k => ht k (Set.mem_univ k)
  let v : Fin 2 → ℂ := fun k => ZilberPinkModularCurves.moebiusActionComplex (γ k)⁻¹ (t k)
  have hv : ∀ k, v k ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅ := fun k => ZilberPinkModularCurves.I.DenseArcs.moebiusActionComplex_mem_upperHalfPlane _ (ht' k)
  have hact : ZilberPinkModularCurves.act γ v = t := funext fun k => moebius_apply_inv_cancel (γ k) (ht' k)
  have e := eval_moebiusPullbackPoly γ H v hv
  rw [hQ, map_zero, hact] at e
  have hprod : (∏ k, (((γ k 1 0 : ℤ) : ℂ) * v k + ((γ k 1 1 : ℤ) : ℂ)) ^ H.degreeOf k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (ZilberPinkModularCurves.I.DenseArcs.den_ne (γ k) (hv k))
  rw [map_zero]
  exact ((mul_eq_zero.mp e.symm).resolve_left hprod)

end

end ZilberPinkModular.Z.T1Rat

namespace ZilberPinkModular.Z.T1Rat

open MvPolynomial

noncomputable section

abbrev M2 : Type := Matrix (Fin 2) (Fin 2) ℤ

theorem isOpen_Hc' : IsOpen ZilberPinkModularCurves.UpperHalfPlaneSet₅ := isOpen_lt continuous_const Complex.continuous_im

theorem exists_moebius_of_modularJComplex_eq {a b : ℂ} (ha : a ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅) (hb : b ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅) (h : ZilberPinkModularCurves.modularJComplex₂ a = ZilberPinkModularCurves.modularJComplex₂ b) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ, a = ZilberPinkModularCurves.moebiusActionComplex g b := by
  obtain ⟨γ, hγ⟩ := ZilberPinkModularCurves.J.J3c_holds ⟨b, hb⟩ ⟨a, ha⟩
    (by rw [← ZilberPinkModularCurves.J.MatrixRelationBasics.jC_eq_jF_mk hb, ← ZilberPinkModularCurves.J.MatrixRelationBasics.jC_eq_jF_mk ha, h])
  refine ⟨γ, ?_⟩
  rw [ZilberPinkModularCurves.I.mobius_eq_coe_smul γ ⟨b, hb⟩, ← hγ]

theorem mRel_specialLinearGroup_moebius (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) {a : ℂ} (ha : a ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅) :
    ZilberPinkModularCurves.MobiusRel (γ : M2) a (ZilberPinkModularCurves.moebiusActionComplex γ a) := by
  have := ZilberPinkModularCurves.J.MatrixRelationBasics.mobiusRel_smul γ ⟨a, ha⟩
  rwa [← ZilberPinkModularCurves.I.mobius_eq_coe_smul] at this

theorem coord_mem_S (h3b : ZilberPinkModular.Z.R3b) {z w : ZilberPinkModular.Z.OpenUnitInterval → ℂ} (hzA : z ∈ ZilberPinkModular.Z.AnalyticOnUnitIntervalAlgebra)
    (hwA : w ∈ ZilberPinkModular.Z.AnalyticOnUnitIntervalAlgebra) (hz : ∀ s, 0 < (z s).im) (hw : ∀ s, 0 < (w s).im)
    (hznc : ∃ s s' : ZilberPinkModular.Z.OpenUnitInterval, z s ≠ z s') (hwnc : ∃ s s' : ZilberPinkModular.Z.OpenUnitInterval, w s ≠ w s')
    (f : MvPolynomial (Fin 2) ℂ)
    (hA : ¬ {s | MvPolynomial.eval ![ZilberPinkModularCurves.modularJComplex₂ (z s), ZilberPinkModularCurves.modularJComplex₂ (w s)] f = 0}.Countable) (k : Fin 2)
    (a : ℂ) : MvPolynomial.X k - MvPolynomial.C a ∉ Ideal.span {f} := by
  intro hmem
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hmem
  apply hA
  have key : ∀ s, MvPolynomial.eval ![ZilberPinkModularCurves.modularJComplex₂ (z s), ZilberPinkModularCurves.modularJComplex₂ (w s)] f = 0 →
      ![ZilberPinkModularCurves.modularJComplex₂ (z s), ZilberPinkModularCurves.modularJComplex₂ (w s)] k = a := by
    intro s hs
    have e : MvPolynomial.eval ![ZilberPinkModularCurves.modularJComplex₂ (z s), ZilberPinkModularCurves.modularJComplex₂ (w s)] (MvPolynomial.X k - MvPolynomial.C a) = 0 := by
      rw [← hg, map_mul, hs, mul_zero]
    simpa [sub_eq_zero] using e
  fin_cases k
  · refine (countable_preimage_modularJComplex_comp h3b hzA hz hznc (Set.countable_singleton a)).mono ?_
    intro s hs
    simpa using key s hs
  · refine (countable_preimage_modularJComplex_comp h3b hwA hw hwnc (Set.countable_singleton a)).mono ?_
    intro s hs
    simpa using key s hs

theorem arc_pigeon (h3b : ZilberPinkModular.Z.R3b) {z w : ZilberPinkModular.Z.OpenUnitInterval → ℂ} (hzA : z ∈ ZilberPinkModular.Z.AnalyticOnUnitIntervalAlgebra)
    (hz : ∀ s, 0 < (z s).im) (hw : ∀ s, 0 < (w s).im)
    (hznc : ∃ s s' : ZilberPinkModular.Z.OpenUnitInterval, z s ≠ z s') (f : MvPolynomial (Fin 2) ℂ) (C : ZilberPinkModularCurves.Curve 2)
    (hS : C.S.Nonempty) (hV : ∀ x, x ∈ C.V ↔ MvPolynomial.eval x f = 0)
    (hA : ¬ {s | MvPolynomial.eval ![ZilberPinkModularCurves.modularJComplex₂ (z s), ZilberPinkModularCurves.modularJComplex₂ (w s)] f = 0}.Countable) :
    ∃ β : ZilberPinkModularCurves.Piece 2, ZilberPinkModularCurves.Over β C ∧ ∃ γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ,
      ¬ {s | ∃ u ∈ ZilberPinkModularCurves.R, ![z s, w s] = ZilberPinkModularCurves.act γ (β.β u)}.Countable := by
  obtain ⟨𝓑, h𝓑f, h𝓑o, V0, hV0, hcov⟩ := ZilberPinkModularCurves.P.P5_holds 2 C hS
  have := ZilberPinkModularCurves.C.TorsionBoundAndJInvariantImage.sl2_countable
  set A := {s | MvPolynomial.eval ![ZilberPinkModularCurves.modularJComplex₂ (z s), ZilberPinkModularCurves.modularJComplex₂ (w s)] f = 0} with hAdef
  set Bad := {s : ZilberPinkModular.Z.OpenUnitInterval | ZilberPinkModularCurves.modularJComplex₂ (z s) ∈ (fun p : Fin 2 → ℂ => p 0) '' V0} with hBad_def
  have hBad : Bad.Countable := countable_preimage_modularJComplex_comp h3b hzA hz hznc ((hV0.image _).countable)
  have hA' : ¬ (A \ Bad).Countable := by
    intro h
    refine hA ((h.union hBad).mono fun s hs => ?_)
    by_cases hb : s ∈ Bad
    · exact Or.inr hb
    · exact Or.inl ⟨hs, hb⟩
  have hI : (𝓑 ×ˢ (Set.univ : Set (Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ))).Countable :=
    h𝓑f.countable.prod Set.countable_univ
  have hsub : A \ Bad ⊆ ⋃ p ∈ 𝓑 ×ˢ (Set.univ : Set (Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ)),
      {s | ∃ u ∈ ZilberPinkModularCurves.R, ![z s, w s] = ZilberPinkModularCurves.act p.2 (p.1.β u)} := by
    rintro s ⟨hsA, hsB⟩
    have hmem : ![ZilberPinkModularCurves.modularJComplex₂ (z s), ZilberPinkModularCurves.modularJComplex₂ (w s)] ∈ C.V := (hV _).mpr hsA
    rcases hcov hmem with h0 | h1
    · exact absurd ⟨_, h0, rfl⟩ hsB
    · simp only [Set.mem_iUnion] at h1
      obtain ⟨β, hβ, y, ⟨u, hu, rfl⟩, huv⟩ := h1
      have hzz : ∀ k : Fin 2, ![z s, w s] k ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅ := by
        intro k; fin_cases k
        · exact hz s
        · exact hw s
      have hk : ∀ k : Fin 2, ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ,
          ![z s, w s] k = ZilberPinkModularCurves.moebiusActionComplex g (β.β u k) := by
        intro k
        have e := congrFun huv k
        apply exists_moebius_of_modularJComplex_eq (hzz k) (ZilberPinkModularCurves.P.LocalBranches.beta_mem_Hc β (ZilberPinkModularCurves.R_subset_Hc hu) k)
        fin_cases k
        · simpa [ZilberPinkModularCurves.modularJTuple₂] using e.symm
        · simpa [ZilberPinkModularCurves.modularJTuple₂] using e.symm
      choose g hg using hk
      simp only [Set.mem_iUnion]
      exact ⟨(β, g), ⟨hβ, Set.mem_univ _⟩, u, hu, funext fun k => hg k⟩
  obtain ⟨⟨β, γ⟩, ⟨hβ, -⟩, hc⟩ := pigeon hA' hI _ hsub
  exact ⟨β, h𝓑o β hβ, γ, hc⟩

theorem u_set (h3b : ZilberPinkModular.Z.R3b) {z w : ZilberPinkModular.Z.OpenUnitInterval → ℂ} (hzA : z ∈ ZilberPinkModular.Z.AnalyticOnUnitIntervalAlgebra)
    (hznc : ∃ s s' : ZilberPinkModular.Z.OpenUnitInterval, z s ≠ z s') (β : ZilberPinkModularCurves.Piece 2)
    (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hA' : ¬ {s | ∃ u ∈ ZilberPinkModularCurves.R, ![z s, w s] = ZilberPinkModularCurves.act γ (β.β u)}.Countable) :
    ¬ {u | u ∈ ZilberPinkModularCurves.R ∧ ∃ s : ZilberPinkModular.Z.OpenUnitInterval, ![z s, w s] = ZilberPinkModularCurves.act γ (β.β u)}.Countable := by
  intro hU
  apply hA'
  refine (hU.biUnion fun u _ => pre_countable h3b hzA hznc
    (Set.countable_singleton (ZilberPinkModularCurves.moebiusActionComplex (γ 0) (β.β u 0)))).mono ?_
  rintro s ⟨u, hu, he⟩
  simp only [Set.mem_iUnion]
  refine ⟨u, ⟨hu, s, he⟩, ?_⟩
  have := congrFun he 0
  simpa [ZilberPinkModularCurves.act] using this

theorem not_indep (β : ZilberPinkModularCurves.Piece 2) (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (H : MvPolynomial (Fin 2) ℂ) (hH : H ≠ 0) (U : Set ℂ) (hU : ¬ U.Countable)
    (hUR : U ⊆ ZilberPinkModularCurves.R) (hUz : ∀ u ∈ U, MvPolynomial.eval (ZilberPinkModularCurves.act γ (β.β u)) H = 0) :
    ¬ ZilberPinkModularCurves.Indep β Finset.univ := by
  intro hI
  let e : Fin 2 → (Finset.univ : Finset (Fin 2)) := fun k => ⟨k, Finset.mem_univ k⟩
  have he : Function.Injective e := fun a b h => congrArg Subtype.val h
  have hz : ∀ u ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅, MvPolynomial.eval (β.β u) (moebiusPullbackPoly γ H) = 0 := by
    refine ZilberPinkModularCurves.I.DenseArcs.vanish_of_uncountable ?_ (hUR.trans ZilberPinkModularCurves.R_subset_Hc) hU ?_
    · intro u hu
      exact (eval_diffAt _ fun k => ZilberPinkModularCurves.I.DenseArcs.beta_diffAt β hu k).differentiableWithinAt
    · intro u hu
      rw [eval_moebiusPullbackPoly γ H _ (fun k => ZilberPinkModularCurves.P.LocalBranches.beta_mem_Hc β (ZilberPinkModularCurves.R_subset_Hc (hUR hu)) k),
        hUz u hu, mul_zero]
  have h0 := hI (MvPolynomial.rename e (moebiusPullbackPoly γ H)) (fun u hu => by
    rw [MvPolynomial.eval_rename]; exact hz u hu)
  exact moebiusPullbackPoly_ne_zero γ H hH ((MvPolynomial.rename_injective e he) (h0.trans (map_zero _).symm))

def flipM (g : M2) : M2 := !![g 1 1, -g 0 1; -g 1 0, g 0 0]

theorem mRel_flipM_symm {g : M2} {a b : ℂ} (h : ZilberPinkModularCurves.MobiusRel g a b) : ZilberPinkModularCurves.MobiusRel (flipM g) b a := by
  have hd : (flipM g).det = g.det := by
    simp [flipM, Matrix.det_fin_two] <;> ring
  refine ⟨hd ▸ h.1, ?_⟩
  have h2 := h.2
  simp only [flipM, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const]
  push_cast
  linear_combination (-1 : ℂ) * h2

theorem as_rel (C : ZilberPinkModularCurves.Curve 2) (hS : ∀ k, k ∈ C.S) (β : ZilberPinkModularCurves.Piece 2) (hβ : ZilberPinkModularCurves.Over β C)
    (hni : ¬ ZilberPinkModularCurves.Indep β Finset.univ) :
    ∃ g : M2, ∀ u ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅, ZilberPinkModularCurves.MobiusRel g (β.β u 0) (β.β u 1) := by
  rcases ZilberPinkModularCurves.I.axSchanuel_holds 2 C β Finset.univ hβ Finset.univ_nonempty (fun k _ => hS k) with
    h | ⟨i, -, k, -, hik, g, hg⟩
  · exact absurd h hni
  · fin_cases i <;> fin_cases k
    · exact absurd rfl hik
    · exact ⟨flipM g, fun u hu => mRel_flipM_symm (hg u hu)⟩
    · exact ⟨g, hg⟩
    · exact absurd rfl hik

theorem mRel_mul_mul_inv_of_act (β : ZilberPinkModularCurves.Piece 2) (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (g : M2)
    (hg : ∀ u ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅, ZilberPinkModularCurves.MobiusRel g (β.β u 0) (β.β u 1)) {a b u : ℂ} (hu : u ∈ ZilberPinkModularCurves.R)
    (he : ![a, b] = ZilberPinkModularCurves.act γ (β.β u)) :
    ZilberPinkModularCurves.MobiusRel ((γ 1 : M2) * (g * (((γ 0)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : M2))) a b := by
  have hu' := ZilberPinkModularCurves.R_subset_Hc hu
  have h0 := ZilberPinkModularCurves.P.LocalBranches.beta_mem_Hc β hu' 0
  have h1m := ZilberPinkModularCurves.P.LocalBranches.beta_mem_Hc β hu' 1
  have ha : a = ZilberPinkModularCurves.moebiusActionComplex (γ 0) (β.β u 0) := by simpa [ZilberPinkModularCurves.act] using congrFun he 0
  have hb : b = ZilberPinkModularCurves.moebiusActionComplex (γ 1) (β.β u 1) := by simpa [ZilberPinkModularCurves.act] using congrFun he 1
  have c1 : ZilberPinkModularCurves.MobiusRel (((γ 0)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : M2) a (β.β u 0) := by
    have := ZilberPinkModularCurves.J.MatrixRelationBasics.mobiusRel_inv (γ 0) ⟨β.β u 0, h0⟩
    rw [← ZilberPinkModularCurves.I.mobius_eq_coe_smul] at this
    rw [ha]; exact this
  have c3 : ZilberPinkModularCurves.MobiusRel (γ 1 : M2) (β.β u 1) b := by rw [hb]; exact mRel_specialLinearGroup_moebius (γ 1) h1m
  exact ZilberPinkModularCurves.J.MatrixRelationBasics.mobiusRel_comp (ZilberPinkModularCurves.J.MatrixRelationBasics.mobiusRel_comp c1 (hg u hu')) c3

theorem matrixRel_of_uncountable (h3b : ZilberPinkModular.Z.R3b) {z w : ZilberPinkModular.Z.OpenUnitInterval → ℂ} (hzA : z ∈ ZilberPinkModular.Z.AnalyticOnUnitIntervalAlgebra)
    (hwA : w ∈ ZilberPinkModular.Z.AnalyticOnUnitIntervalAlgebra) (g : M2) (A : Set ZilberPinkModular.Z.OpenUnitInterval) (hA : ¬ A.Countable)
    (hAr : ∀ s ∈ A, ZilberPinkModularCurves.MobiusRel g (z s) (w s)) : ∀ s, ZilberPinkModularCurves.MobiusRel g (z s) (w s) := by
  obtain ⟨s0, hs0⟩ : A.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h => hA (h ▸ Set.countable_empty)
  let F : ZilberPinkModular.Z.OpenUnitInterval → ℂ := fun s =>
    ((g 0 0 : ℂ) * z s + (g 0 1 : ℂ)) - w s * ((g 1 0 : ℂ) * z s + (g 1 1 : ℂ))
  have hF : F ∈ ZilberPinkModular.Z.AnalyticOnUnitIntervalAlgebra := by
    have e : F = (algebraMap ℂ (ZilberPinkModular.Z.OpenUnitInterval → ℂ) (g 0 0 : ℂ) * z + algebraMap ℂ _ (g 0 1 : ℂ)) -
        w * (algebraMap ℂ (ZilberPinkModular.Z.OpenUnitInterval → ℂ) (g 1 0 : ℂ) * z + algebraMap ℂ _ (g 1 1 : ℂ)) := by
      funext s; simp [F]
    rw [e]
    exact ZilberPinkModular.Z.AnalyticOnUnitIntervalAlgebra.sub_mem
      (ZilberPinkModular.Z.AnalyticOnUnitIntervalAlgebra.add_mem (ZilberPinkModular.Z.AnalyticOnUnitIntervalAlgebra.mul_mem (ZilberPinkModular.Z.AnalyticOnUnitIntervalAlgebra.algebraMap_mem _) hzA) (ZilberPinkModular.Z.AnalyticOnUnitIntervalAlgebra.algebraMap_mem _))
      (ZilberPinkModular.Z.AnalyticOnUnitIntervalAlgebra.mul_mem hwA
        (ZilberPinkModular.Z.AnalyticOnUnitIntervalAlgebra.add_mem (ZilberPinkModular.Z.AnalyticOnUnitIntervalAlgebra.mul_mem (ZilberPinkModular.Z.AnalyticOnUnitIntervalAlgebra.algebraMap_mem _) hzA) (ZilberPinkModular.Z.AnalyticOnUnitIntervalAlgebra.algebraMap_mem _)))
  have hF0 : F = 0 := by
    by_contra hne
    exact hA ((h3b F hF hne).mono fun s hs => by
      show F s = 0
      simp only [F]
      rw [(hAr s hs).2, sub_self])
  intro s
  exact ⟨(hAr s0 hs0).1, sub_eq_zero.mp (congrFun hF0 s)⟩

def mobiusOfMatrix (g : M2) (u : ℂ) : ℂ := ((g 0 0 : ℂ) * u + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * u + (g 1 1 : ℂ))

theorem moebius_eq_of_matrixRel {g : M2} {u x : ℂ} (hu : 0 < u.im) (h : ZilberPinkModularCurves.MobiusRel g u x) : mobiusOfMatrix g u = x := by
  have hd := ZilberPinkModularCurves.J.MatrixRelationBasics.den_ne hu h
  rw [mobiusOfMatrix, h.2, mul_div_assoc, div_self hd, mul_one]

theorem moebius_im_pos_of_det_pos {g : M2} (hdet : 0 < g.det) {u : ℂ} (hu : 0 < u.im) : 0 < (mobiusOfMatrix g u).im := by
  have hd : ((g 1 0 : ℂ) * u + (g 1 1 : ℂ)) ≠ 0 := ZilberPinkModularCurves.J.MatrixRelationBasics.den_ne0 hu hdet.ne'
  have hn : 0 < Complex.normSq ((g 1 0 : ℂ) * u + (g 1 1 : ℂ)) := Complex.normSq_pos.mpr hd
  have hdr : (0 : ℝ) < (g.det : ℝ) := by exact_mod_cast hdet
  have e : (mobiusOfMatrix g u).im = ((g.det : ℝ) * u.im) / Complex.normSq ((g 1 0 : ℂ) * u + (g 1 1 : ℂ)) := by
    rw [mobiusOfMatrix, Complex.div_im, Matrix.det_fin_two]
    simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, zero_mul, add_zero, sub_zero, zero_add, mul_zero]
    push_cast
    field_simp
    ring
  rw [e]
  positivity

theorem differentiableAt_moebius_of_det_pos {g : M2} (hdet : 0 < g.det) {u : ℂ} (hu : 0 < u.im) :
    DifferentiableAt ℂ (mobiusOfMatrix g) u := by
  have hd : ((g 1 0 : ℂ) * u + (g 1 1 : ℂ)) ≠ 0 := ZilberPinkModularCurves.J.MatrixRelationBasics.den_ne0 hu hdet.ne'
  show DifferentiableAt ℂ (fun u : ℂ => ((g 0 0 : ℂ) * u + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * u + (g 1 1 : ℂ))) u
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) hd

end

end ZilberPinkModular.Z.T1Rat

namespace ZilberPinkModular.Z.T1Rat

open MvPolynomial

noncomputable section

theorem global_zero (h3b : ZilberPinkModular.Z.R3b) {z w : ZilberPinkModular.Z.OpenUnitInterval → ℂ} (hzA : z ∈ ZilberPinkModular.Z.AnalyticOnUnitIntervalAlgebra)
    (hz : ∀ s, 0 < (z s).im) (hznc : ∃ s s' : ZilberPinkModular.Z.OpenUnitInterval, z s ≠ z s') (G : MvPolynomial (Fin 2) ℂ)
    (g0 : M2) (hdet : 0 < g0.det) (A0 : Set ZilberPinkModular.Z.OpenUnitInterval) (hA0 : ¬ A0.Countable)
    (hrel : ∀ s ∈ A0, ZilberPinkModularCurves.MobiusRel g0 (z s) (w s))
    (hGz : ∀ s, MvPolynomial.eval ![ZilberPinkModularCurves.modularJComplex₂ (z s), ZilberPinkModularCurves.modularJComplex₂ (w s)] G = 0) :
    ∀ u ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅, MvPolynomial.eval ![ZilberPinkModularCurves.modularJComplex₂ u, ZilberPinkModularCurves.modularJComplex₂ (mobiusOfMatrix g0 u)] G = 0 := by
  have hJ := ZilberPinkModularCurves.J.J1_holds.1.1
  have hJu : ∀ v ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅, DifferentiableAt ℂ ZilberPinkModularCurves.modularJComplex₂ v := fun v hv =>
    hJ.differentiableAt (isOpen_Hc'.mem_nhds hv)
  refine ZilberPinkModularCurves.I.DenseArcs.vanish_of_uncountable (T := z '' A0) ?_ ?_ ?_ ?_
  · intro u hu
    refine (eval_diffAt G (f := fun u => ![ZilberPinkModularCurves.modularJComplex₂ u, ZilberPinkModularCurves.modularJComplex₂ (mobiusOfMatrix g0 u)]) fun k => ?_).differentiableWithinAt
    fin_cases k
    · simpa using hJu u hu
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact (hJu _ (moebius_im_pos_of_det_pos hdet hu)).comp u (differentiableAt_moebius_of_det_pos hdet hu)
  · rintro _ ⟨s, -, rfl⟩; exact hz s
  · intro hT
    apply hA0
    refine (hT.biUnion fun t _ => pre_countable h3b hzA hznc (Set.countable_singleton t)).mono ?_
    intro s hs
    simp only [Set.mem_iUnion]
    exact ⟨z s, ⟨s, hs, rfl⟩, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    rw [moebius_eq_of_matrixRel (hz s) (hrel s hs)]
    exact hGz s

theorem transfer (P : ℂ → ℂ → Prop) (N : ℕ) (hN : 0 < N) (g1 g2 : M2) (hp1 : ZilberPinkModularCurves.J.Prim g1)
    (hp2 : ZilberPinkModularCurves.J.Prim g2) (hd1 : g1.det = N) (hd2 : g2.det = N)
    (h : ∀ u ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅, P (ZilberPinkModularCurves.modularJComplex₂ u) (ZilberPinkModularCurves.modularJComplex₂ (mobiusOfMatrix g1 u))) :
    ∀ τ ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅, P (ZilberPinkModularCurves.modularJComplex₂ τ) (ZilberPinkModularCurves.modularJComplex₂ (mobiusOfMatrix g2 τ)) := by
  intro τ hτ
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  obtain ⟨γ, γ', hg1⟩ := ZilberPinkModularCurves.J.J5a_holds g1 hp1 (by rw [hd1]; exact hNz)
  obtain ⟨δ, δ', hg2⟩ := ZilberPinkModularCurves.J.J5a_holds g2 hp2 (by rw [hd2]; exact hNz)
  rw [hd1] at hg1
  rw [hd2] at hg2
  have hJ1 := ZilberPinkModularCurves.J.J1_holds
  set v := ZilberPinkModularCurves.moebiusActionComplex δ τ with hvdef
  have hv : v ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅ := ZilberPinkModularCurves.I.DenseArcs.moebiusActionComplex_mem_upperHalfPlane δ hτ
  set u := ZilberPinkModularCurves.moebiusActionComplex γ⁻¹ v with hudef
  have hu : u ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅ := ZilberPinkModularCurves.I.DenseArcs.moebiusActionComplex_mem_upperHalfPlane _ hv
  have hNv : (N : ℂ) * v ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅ := by
    show 0 < ((N : ℂ) * v).im
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hN) hv
  have e1 : mobiusOfMatrix g1 u = ZilberPinkModularCurves.moebiusActionComplex γ' ((N : ℂ) * v) := by
    apply moebius_eq_of_matrixRel hu
    have c1 : ZilberPinkModularCurves.MobiusRel (γ : M2) u v := by
      have := mRel_specialLinearGroup_moebius γ hu
      rwa [hudef, moebius_apply_inv_cancel γ hv] at this
    have c2 := ZilberPinkModularCurves.J.MatrixRelationBasics.matrixRel_diagonal_nat_mul N hN v
    have c3 := mRel_specialLinearGroup_moebius γ' hNv
    have := ZilberPinkModularCurves.J.MatrixRelationBasics.mobiusRel_comp (ZilberPinkModularCurves.J.MatrixRelationBasics.mobiusRel_comp c1 c2) c3
    rw [hg1, Matrix.mul_assoc]
    exact this
  have e2 : mobiusOfMatrix g2 τ = ZilberPinkModularCurves.moebiusActionComplex δ' ((N : ℂ) * v) := by
    apply moebius_eq_of_matrixRel hτ
    have c1 : ZilberPinkModularCurves.MobiusRel (δ : M2) τ v := mRel_specialLinearGroup_moebius δ hτ
    have c2 := ZilberPinkModularCurves.J.MatrixRelationBasics.matrixRel_diagonal_nat_mul N hN v
    have c3 := mRel_specialLinearGroup_moebius δ' hNv
    have := ZilberPinkModularCurves.J.MatrixRelationBasics.mobiusRel_comp (ZilberPinkModularCurves.J.MatrixRelationBasics.mobiusRel_comp c1 c2) c3
    rw [hg2, Matrix.mul_assoc]
    exact this
  have h0 := h u hu
  have ju : ZilberPinkModularCurves.modularJComplex₂ u = ZilberPinkModularCurves.modularJComplex₂ τ := by
    rw [hudef, ZilberPinkModularCurves.P.LocalBranches.jInvariant_moebius hJ1 γ⁻¹ hv, hvdef, ZilberPinkModularCurves.P.LocalBranches.jInvariant_moebius hJ1 δ hτ]
  rw [e1, ZilberPinkModularCurves.P.LocalBranches.jInvariant_moebius hJ1 γ' hNv, ju] at h0
  rw [e2, ZilberPinkModularCurves.P.LocalBranches.jInvariant_moebius hJ1 δ' hNv]
  exact h0

theorem lin_zero {τ : ℂ} (hτ : 0 < τ.im) (c1 c0 : ℤ) (h : (c1 : ℂ) * τ + (c0 : ℂ) = 0) :
    c1 = 0 ∧ c0 = 0 := by
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at him
  have hc1 : c1 = 0 := by
    rcases mul_eq_zero.mp him with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hτ.ne'
  refine ⟨hc1, ?_⟩
  rw [hc1] at h
  simpa using h

theorem int_part (p q r s : ℤ) (hdet : p * s - q * r = 1) (N b b' : ℕ) (hN : 0 < N) (hb : b < N)
    (hb' : b' < N) (hr : r = 0) (h1 : r * b + s * N + r * b' - N * p = 0)
    (h0 : r * b * b' + s * N * b' - N * p * b - q * N ^ 2 = 0) : b = b' := by
  subst hr
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  have hsp : s = p := by
    have : (N : ℤ) * (s - p) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · omega
    · linarith
  subst hsp
  have hpp : s * s = 1 := by linarith
  have hq : (N : ℤ) * (s * b' - s * b - q * N) = 0 := by linear_combination h0
  have hq' : s * b' - s * b - q * N = 0 := by
    rcases mul_eq_zero.mp hq with h | h
    · omega
    · exact h
  have hbz : (b : ℤ) < N := by exact_mod_cast hb
  have hbz' : (b' : ℤ) < N := by exact_mod_cast hb'
  have hs : s = 1 ∨ s = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hpp with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hq0 : q = 0 := by
    rcases hs with h | h <;> subst h <;>
    rcases lt_trichotomy q 0 with hq | hq | hq <;> first | exact hq | nlinarith
  subst hq0
  rcases hs with h | h <;> subst h <;> omega

theorem roots_distinct {τ : ℂ} (hτ : 0 < τ.im) (hcm : ¬ ZilberPinkModularCurves.IsCMValue (ZilberPinkModularCurves.modularJComplex₂ τ)) {N : ℕ} (hN : 0 < N)
    {b b' : ℕ} (hb : b < N) (hb' : b' < N)
    (h : ZilberPinkModularCurves.modularJComplex₂ ((τ + b) / N) = ZilberPinkModularCurves.modularJComplex₂ ((τ + b') / N)) : b = b' := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hmem : ∀ c : ℕ, (τ + c) / N ∈ ZilberPinkModularCurves.UpperHalfPlaneSet₅ := by
    intro c
    show 0 < ((τ + c) / N).im
    rw [Complex.div_natCast_im]
    simp only [Complex.add_im, Complex.natCast_im, add_zero]
    exact div_pos hτ hNr
  obtain ⟨δ, hδ⟩ := exists_moebius_of_modularJComplex_eq (hmem b') (hmem b) h.symm
  set t := (τ + b) / N with htdef
  set t' := (τ + b') / N with ht'def
  set p : ℤ := (δ : M2) 0 0
  set q : ℤ := (δ : M2) 0 1
  set r : ℤ := (δ : M2) 1 0
  set s : ℤ := (δ : M2) 1 1
  have hdet : p * s - q * r = 1 := by
    have := δ.prop
    rw [Matrix.det_fin_two] at this
    linarith
  have hd : (r : ℂ) * t + s ≠ 0 := ZilberPinkModularCurves.I.DenseArcs.den_ne δ (hmem b)
  have e0 : t' * ((r : ℂ) * t + s) = p * t + q := by
    rw [hδ]
    show ((p : ℂ) * t + q) / ((r : ℂ) * t + s) * ((r : ℂ) * t + s) = p * t + q
    exact div_mul_cancel₀ _ hd
  have hA : (N : ℂ) * t = τ + b := by rw [htdef]; field_simp
  have hB : (N : ℂ) * t' = τ + b' := by rw [ht'def]; field_simp
  have key : (r : ℂ) * τ ^ 2 + ((r * b + s * N + r * b' - N * p : ℤ) : ℂ) * τ +
      ((r * b * b' + s * N * b' - N * p * b - q * N ^ 2 : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (N : ℂ) ^ 2 * e0 - ((r : ℂ) * (τ + b') - N * p) * hA - ((r : ℂ) * N * t + s * N) * hB
  by_cases hr : r = 0
  · have key' : ((r * b + s * N + r * b' - N * p : ℤ) : ℂ) * τ +
        ((r * b * b' + s * N * b' - N * p * b - q * N ^ 2 : ℤ) : ℂ) = 0 := by
      rw [hr] at key ⊢
      simpa using key
    obtain ⟨h1, h0⟩ := lin_zero hτ _ _ key'
    exact int_part p q r s hdet N b b' hN hb hb' hr h1 h0
  · exfalso
    apply hcm
    refine ⟨⟨τ, hτ⟩, r, (r * b + s * N + r * b' - N * p : ℤ),
      (r * b * b' + s * N * b' - N * p * b - q * N ^ 2 : ℤ), hr, ?_, ?_⟩
    · exact key
    · exact ZilberPinkModularCurves.J.MatrixRelationBasics.jC_eq_jF_mk hτ

def qY (G : MvPolynomial (Fin 2) ℂ) (x : ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval ![Polynomial.C x, Polynomial.X] G

theorem eval_specializeFirst (G : MvPolynomial (Fin 2) ℂ) (x y : ℂ) :
    (qY G x).eval y = MvPolynomial.eval ![x, y] G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [qY]
  | add p q hp hq => simp only [qY, map_add, Polynomial.eval_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [qY, map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at *
    rw [hp]
    fin_cases k <;> simp

theorem natDegree_specializeFirst_le (G : MvPolynomial (Fin 2) ℂ) (x : ℂ) : (qY G x).natDegree ≤ G.degreeOf 1 := by
  rw [qY, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← Polynomial.C_pow, Polynomial.algebraMap_eq, ← mul_assoc, ← Polynomial.C_mul]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (MvPolynomial.monomial_le_degreeOf 1 hm)

theorem finite_setOf_specializeFirst_eq_zero (G : MvPolynomial (Fin 2) ℂ) (hG : G ≠ 0) : {x | qY G x = 0}.Finite := by
  by_contra hinf
  apply hG
  refine MvPolynomial.funext_set (fun i => if i = 0 then {x | qY G x = 0} else Set.univ) ?_ ?_
  · intro i
    fin_cases i
    · simpa using hinf
    · simpa using Set.infinite_univ
  · intro v hv
    have h0 := hv 0 (Set.mem_univ _)
    simp only [if_pos rfl, Set.mem_setOf_eq] at h0
    have hv' : v = ![v 0, v 1] := by ext k; fin_cases k <;> rfl
    rw [hv', ← eval_specializeFirst, h0]
    simp

end

end ZilberPinkModular.Z.T1Rat

namespace ZilberPinkModular.Z

open MvPolynomial ZilberPinkModular.Z.T1Rat

theorem T1_of (h3b : R3b) : T1 := by
  intro z w hzA hwA hz hw hznc hwnc H G hH hG hHz hGz
  have hGz' : ∀ s, MvPolynomial.eval ![ZilberPinkModularCurves.modularJComplex₂ (z s), ZilberPinkModularCurves.modularJComplex₂ (w s)] G = 0 := fun s => by
    rw [← modularJComplex_agree_of_im_pos (hz s), ← modularJComplex_agree_of_im_pos (hw s)]; exact hGz s
  obtain ⟨f, hfp, hfA⟩ := exists_factor G hG _ hGz'
  obtain ⟨C, hV, hS⟩ := curve_of f hfp
  have hSall : ∀ k, k ∈ C.S := fun k =>
    (hS k).mpr (coord_mem_S h3b hzA hwA hz hw hznc hwnc f hfA k)
  obtain ⟨β, hβ, γ, hA'⟩ := arc_pigeon h3b hzA hz hw hznc f C ⟨0, hSall 0⟩ hV hfA
  have hU := u_set h3b hzA hznc β γ hA'
  have hUz : ∀ u ∈ {u | u ∈ ZilberPinkModularCurves.R ∧ ∃ s : OpenUnitInterval, ![z s, w s] = ZilberPinkModularCurves.act γ (β.β u)},
      MvPolynomial.eval (ZilberPinkModularCurves.act γ (β.β u)) H = 0 := by
    rintro u ⟨-, s, he⟩
    rw [← he]
    exact hHz s
  have hni := not_indep β γ H hH _ hU (fun u hu => hu.1) hUz
  obtain ⟨g, hg⟩ := as_rel C hSall β hβ hni
  have hrelA : ∀ s ∈ {s | ∃ u ∈ ZilberPinkModularCurves.R, ![z s, w s] = ZilberPinkModularCurves.act γ (β.β u)},
      ZilberPinkModularCurves.MobiusRel ((γ 1 : M2) * (g * (((γ 0)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : M2)))
        (z s) (w s) := by
    rintro s ⟨u, hu, he⟩
    exact mRel_mul_mul_inv_of_act β γ g hg hu he
  have hall := matrixRel_of_uncountable h3b hzA hwA _ _ hA' hrelA
  set g' : M2 := (γ 1 : M2) * (g * (((γ 0)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : M2))
  set N : ℕ := (g'.det / (ZilberPinkModularCurves.J.cont g' : ℤ) ^ 2).toNat
  have hmod : ∀ s, ZilberPinkModularCurves.ModRel N (ZilberPinkModularCurves.modularJComplex₂ (z s)) (ZilberPinkModularCurves.modularJComplex₂ (w s)) := fun s =>
    ZilberPinkModularCurves.J.J5b_holds.1 g' (z s) (w s) (hz s) (hall s)
  have hex : ∀ s, ∃ g0 : M2, ZilberPinkModularCurves.J.Prim g0 ∧ g0.det = N ∧ ZilberPinkModularCurves.MobiusRel g0 (z s) (w s) := fun s =>
    ZilberPinkModularCurves.J.J5b_holds.2 N (z s) (w s) (hz s) (hw s) (hmod s)
  have hcM : Countable M2 := by
    show Countable (Fin 2 → Fin 2 → ℤ)
    infer_instance
  obtain ⟨g0, -, hg0⟩ := pigeon univ_not_countable Set.countable_univ
    (fun g0 : M2 => {s | ZilberPinkModularCurves.J.Prim g0 ∧ g0.det = N ∧ ZilberPinkModularCurves.MobiusRel g0 (z s) (w s)})
    (fun s _ => by
      obtain ⟨g0, h⟩ := hex s
      simp only [Set.mem_iUnion]
      exact ⟨g0, Set.mem_univ _, h⟩)
  obtain ⟨s1, hs1⟩ : {s | ZilberPinkModularCurves.J.Prim g0 ∧ g0.det = N ∧ ZilberPinkModularCurves.MobiusRel g0 (z s) (w s)}.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h => hg0 (h ▸ Set.countable_empty)
  have hN : 0 < N := ZilberPinkModularCurves.J.MatrixRelationBasics.modRel_pos (hmod s1)
  have hdet0 : 0 < g0.det := by rw [hs1.2.1]; exact_mod_cast hN
  have hglob := global_zero h3b hzA hz hznc G g0 hdet0 _ hg0 (fun s hs => hs.2.2) hGz'
  have hbad : {s : OpenUnitInterval | ZilberPinkModularCurves.modularJComplex₂ (z s) ∈ {x | qY G x = 0} ∪ {x | ZilberPinkModularCurves.IsCMValue x}}.Countable :=
    countable_preimage_modularJComplex_comp h3b hzA hz hznc
      ((finite_setOf_specializeFirst_eq_zero G hG).countable.union ZilberPinkModularCurves.C.CMPointsAlgebraic₂.cm_countable)
  obtain ⟨s0, hs0⟩ : ∃ s0 : OpenUnitInterval, s0 ∉ {s : OpenUnitInterval | ZilberPinkModularCurves.modularJComplex₂ (z s) ∈ {x | qY G x = 0} ∪ {x | ZilberPinkModularCurves.IsCMValue x}} := by
    by_contra hne
    push Not at hne
    exact univ_not_countable (hbad.mono fun s _ => hne s)
  have hq0 : qY G (ZilberPinkModularCurves.modularJComplex₂ (z s0)) ≠ 0 := fun h => hs0 (Or.inl h)
  have hcm : ¬ ZilberPinkModularCurves.IsCMValue (ZilberPinkModularCurves.modularJComplex₂ (z s0)) := fun h => hs0 (Or.inr h)
  have hroot : ∀ b < N, MvPolynomial.eval ![ZilberPinkModularCurves.modularJComplex₂ (z s0), ZilberPinkModularCurves.modularJComplex₂ ((z s0 + b) / N)] G = 0 := by
    intro b _
    let Mb : M2 := !![1, (b : ℤ); 0, (N : ℤ)]
    have hMp : ZilberPinkModularCurves.J.Prim Mb := fun d hd => isUnit_of_dvd_one (by simpa [Mb] using hd 0 0)
    have hMd : Mb.det = N := by simp [Mb, Matrix.det_fin_two]
    have hMm : mobiusOfMatrix Mb (z s0) = (z s0 + b) / N := by simp [mobiusOfMatrix, Mb]
    have := transfer (fun a c => MvPolynomial.eval ![a, c] G = 0) N hN g0 Mb hs1.1 hMp hs1.2.1 hMd
      hglob (z s0) (hz s0)
    rwa [hMm] at this
  have hinj : Set.InjOn (fun b : ℕ => ZilberPinkModularCurves.modularJComplex₂ ((z s0 + b) / N)) (Finset.range N : Set ℕ) :=
    fun b hb b' hb' h => roots_distinct (hz s0) hcm hN (Finset.mem_range.mp hb)
      (Finset.mem_range.mp hb') h
  have hcard : ((Finset.range N).image fun b : ℕ => ZilberPinkModularCurves.modularJComplex₂ ((z s0 + b) / N)).card = N := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsub : ((Finset.range N).image fun b : ℕ => ZilberPinkModularCurves.modularJComplex₂ ((z s0 + b) / N)).val ⊆
      (qY G (ZilberPinkModularCurves.modularJComplex₂ (z s0))).roots := by
    intro y hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hy)
    exact (Polynomial.mem_roots hq0).mpr (by
      rw [Polynomial.IsRoot, eval_specializeFirst]; exact hroot b (Finset.mem_range.mp hb))
  refine ⟨N, ?_, fun s => ?_⟩
  · calc N = _ := hcard.symm
      _ ≤ _ := Polynomial.card_le_degree_of_subset_roots hsub
      _ ≤ _ := natDegree_specializeFirst_le G _
  · rw [modularJComplex_agree_of_im_pos (hz s), modularJComplex_agree_of_im_pos (hw s)]
    exact hmod s

end ZilberPinkModular.Z
