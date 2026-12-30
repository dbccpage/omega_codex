import Mathlib
import Gln.ZilberPink.Modular.Reduction.Statement
import Gln.ZilberPink.Modular.AxSchanuel.Rank
import Gln.ZilberPink.ModularCurves.GeneralField.DescentMain
import Gln.ZilberPink.ModularCurves.JInvariant.Lemmas

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.Z.K4Core

open ZilberPinkModularCurves (ModRel IsCMValue)

noncomputable section


theorem ev_fix (h2f : R2f) {β : Type} [Finite β] [Nonempty β] {Q : ℕ → β → Prop}
    (h : ∀ᶠ m in hyp, ∃ d, Q m d) : ∃ d, ∀ᶠ m in hyp, Q m d := by
  classical
  obtain ⟨b, hb⟩ := h2f β (fun m => if hm : ∃ d, Q m d then hm.choose else Classical.arbitrary β)
  refine ⟨b, (h.and hb).mono fun m hm => ?_⟩
  obtain ⟨hm1, hm2⟩ := hm
  rw [dif_pos hm1] at hm2
  exact hm2 ▸ hm1.choose_spec

theorem ev_pick {β : Type} [Nonempty β] {Q : ℕ → β → Prop}
    (h : ∀ᶠ m in hyp, ∃ d, Q m d) : ∃ d : ℕ → β, ∀ᶠ m in hyp, Q m (d m) := by
  classical
  refine ⟨fun m => if hm : ∃ d, Q m d then hm.choose else Classical.arbitrary β,
    h.mono fun m hm => ?_⟩
  simp only [dif_pos hm]
  exact hm.choose_spec

abbrev M0 : Type := FractionRing AnalyticOnUnitIntervalAlgebra

open Classical in
def toM (f : OpenUnitInterval → ℂ) : M0 := if h : f ∈ AnalyticOnUnitIntervalAlgebra then algebraMap AnalyticOnUnitIntervalAlgebra M0 ⟨f, h⟩ else 0

theorem toM_eq_algebraMap {f : OpenUnitInterval → ℂ} (h : f ∈ AnalyticOnUnitIntervalAlgebra) : toM f = algebraMap AnalyticOnUnitIntervalAlgebra M0 ⟨f, h⟩ := by
  rw [toM, dif_pos h]

theorem toM_inj {f g : OpenUnitInterval → ℂ} (hf : f ∈ AnalyticOnUnitIntervalAlgebra) (hg : g ∈ AnalyticOnUnitIntervalAlgebra) : toM f = toM g ↔ f = g := by
  rw [toM_eq_algebraMap hf, toM_eq_algebraMap hg]
  constructor
  · intro h
    exact congrArg Subtype.val (IsFractionRing.injective AnalyticOnUnitIntervalAlgebra M0 h)
  · intro h
    subst h
    rfl

theorem toM_eq_zero {f : OpenUnitInterval → ℂ} (hf : f ∈ AnalyticOnUnitIntervalAlgebra) : toM f = 0 ↔ f = 0 := by
  rw [toM_eq_algebraMap hf]
  constructor
  · intro h
    exact congrArg Subtype.val (IsFractionRing.injective AnalyticOnUnitIntervalAlgebra M0 (h.trans (map_zero _).symm))
  · intro h
    subst h
    exact map_zero (algebraMap AnalyticOnUnitIntervalAlgebra M0)

theorem const_mem (c : ℂ) : (fun _ : OpenUnitInterval => c) ∈ AnalyticOnUnitIntervalAlgebra := AnalyticOnUnitIntervalAlgebra.algebraMap_mem c

theorem toM_const (c : ℂ) : toM (fun _ => c) = algebraMap ℂ M0 c := by
  rw [toM_eq_algebraMap (const_mem c), IsScalarTower.algebraMap_apply ℂ AnalyticOnUnitIntervalAlgebra M0]
  rfl

theorem toM_mul {f g : OpenUnitInterval → ℂ} (hf : f ∈ AnalyticOnUnitIntervalAlgebra) (hg : g ∈ AnalyticOnUnitIntervalAlgebra) : toM (f * g) = toM f * toM g := by
  rw [toM_eq_algebraMap hf, toM_eq_algebraMap hg, toM_eq_algebraMap (AnalyticOnUnitIntervalAlgebra.mul_mem hf hg), ← map_mul]
  rfl

theorem toM_add {f g : OpenUnitInterval → ℂ} (hf : f ∈ AnalyticOnUnitIntervalAlgebra) (hg : g ∈ AnalyticOnUnitIntervalAlgebra) : toM (f + g) = toM f + toM g := by
  rw [toM_eq_algebraMap hf, toM_eq_algebraMap hg, toM_eq_algebraMap (AnalyticOnUnitIntervalAlgebra.add_mem hf hg), ← map_add]
  rfl

theorem toM_sub {f g : OpenUnitInterval → ℂ} (hf : f ∈ AnalyticOnUnitIntervalAlgebra) (hg : g ∈ AnalyticOnUnitIntervalAlgebra) : toM (f - g) = toM f - toM g := by
  rw [toM_eq_algebraMap hf, toM_eq_algebraMap hg, toM_eq_algebraMap (AnalyticOnUnitIntervalAlgebra.sub_mem hf hg), ← map_sub]
  rfl

theorem toM_pow {f : OpenUnitInterval → ℂ} (hf : f ∈ AnalyticOnUnitIntervalAlgebra) (k : ℕ) : toM (f ^ k) = toM f ^ k := by
  rw [toM_eq_algebraMap hf, toM_eq_algebraMap (AnalyticOnUnitIntervalAlgebra.pow_mem hf k), ← map_pow]
  rfl

theorem eval_mem_and_eval2_toM_eq {σ : Type} (P : MvPolynomial σ ℂ) (f : σ → OpenUnitInterval → ℂ) (hf : ∀ j, f j ∈ AnalyticOnUnitIntervalAlgebra) :
    (fun s => MvPolynomial.eval (fun j => f j s) P) ∈ AnalyticOnUnitIntervalAlgebra ∧
      MvPolynomial.eval₂ (algebraMap ℂ M0) (fun j => toM (f j)) P =
        toM (fun s => MvPolynomial.eval (fun j => f j s) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.eval₂_C]
    exact ⟨const_mem a, (toM_const a).symm⟩
  | add p q hp hq =>
    have e : (fun s => MvPolynomial.eval (fun j => f j s) (p + q)) =
        (fun s => MvPolynomial.eval (fun j => f j s) p) +
          (fun s => MvPolynomial.eval (fun j => f j s) q) := by
      funext s
      simp
    rw [e, MvPolynomial.eval₂_add, hp.2, hq.2, toM_add hp.1 hq.1]
    exact ⟨AnalyticOnUnitIntervalAlgebra.add_mem hp.1 hq.1, rfl⟩
  | mul_X p j hp =>
    have e : (fun s => MvPolynomial.eval (fun j => f j s) (p * MvPolynomial.X j)) =
        (fun s => MvPolynomial.eval (fun j => f j s) p) * f j := by
      funext s
      simp
    rw [e, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp.2, toM_mul hp.1 (hf j)]
    exact ⟨AnalyticOnUnitIntervalAlgebra.mul_mem hp.1 (hf j), rfl⟩

theorem germ_eval₂ {β : Type} [CommRing β] {σ : Type} (P : MvPolynomial σ ℂ) (f : ℂ →+* β)
    (g : ℂ →+* ZilberPinkModular.Z.Star β) (hg : ∀ a, g a = ((fun _ => f a : ℕ → β) : ZilberPinkModular.Z.Star β)) (u : ℕ → σ → β) :
    MvPolynomial.eval₂ g (fun j => ((fun m => u m j : ℕ → β) : ZilberPinkModular.Z.Star β)) P =
      ((fun m => MvPolynomial.eval₂ f (u m) P : ℕ → β) : ZilberPinkModular.Z.Star β) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval₂_C]
    exact hg a
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add, hp, hq]
    rfl
  | mul_X p j hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp]
    rfl

theorem germ_eq_zero {β : Type} [Zero β] (u : ℕ → β) :
    ((u : ℕ → β) : ZilberPinkModular.Z.Star β) = 0 ↔ ∀ᶠ m in hyp, u m = 0 := by
  rw [← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
  rfl

def mk2 {k0 : IntermediateField ℚ ℂ} (hQb : algebraicClosure ℚ ℂ ≤ k0) {n : ℕ} (i k : Fin n)
    (Ψ : Polynomial (Polynomial ZilberPinkModularCurves.Qb)) : MvPolynomial (Fin n) k0 :=
  Polynomial.eval₂ (Polynomial.eval₂RingHom
    (MvPolynomial.C.comp (IntermediateField.inclusion hQb).toRingHom) (MvPolynomial.X i))
    (MvPolynomial.X k) Ψ

theorem aeval_mk2 {k0 : IntermediateField ℚ ℂ} (hQb : algebraicClosure ℚ ℂ ≤ k0) {n : ℕ}
    (i k : Fin n) (Ψ : Polynomial (Polynomial ZilberPinkModularCurves.Qb)) (v : Fin n → ℂ) :
    MvPolynomial.aeval v (mk2 hQb i k Ψ) =
      Polynomial.evalEval (v i) (v k) (ZilberPinkModularCurves.C.mapBivariatePolynomial ZilberPinkModularCurves.Qb Ψ) := by
  have key : ((MvPolynomial.aeval v).toRingHom.comp
      (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom
        (MvPolynomial.C.comp (IntermediateField.inclusion hQb).toRingHom) (MvPolynomial.X i))
        (MvPolynomial.X k))) =
      (Polynomial.evalEvalRingHom (v i) (v k)).comp (ZilberPinkModularCurves.C.mapBivariatePolynomial ZilberPinkModularCurves.Qb) := by
    apply Polynomial.ringHom_ext
    · intro q
      have h2 : (((MvPolynomial.aeval v).toRingHom.comp
          (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom
            (MvPolynomial.C.comp (IntermediateField.inclusion hQb).toRingHom) (MvPolynomial.X i))
            (MvPolynomial.X k))).comp Polynomial.C) =
          (((Polynomial.evalEvalRingHom (v i) (v k)).comp (ZilberPinkModularCurves.C.mapBivariatePolynomial ZilberPinkModularCurves.Qb)).comp
            Polynomial.C) := by
        apply Polynomial.ringHom_ext
        · intro c
          simp [ZilberPinkModularCurves.C.mapBivariatePolynomial]
        · simp [ZilberPinkModularCurves.C.mapBivariatePolynomial]
      exact RingHom.congr_fun h2 q
    · simp [ZilberPinkModularCurves.C.mapBivariatePolynomial]
  have := RingHom.congr_fun key Ψ
  simpa [mk2, Polynomial.coe_evalEvalRingHom] using this

theorem modRel_of_specialization (hC3 : ZilberPinkModularCurves.C.C3) {k0 : IntermediateField ℚ ℂ}
    (hQb : algebraicClosure ℚ ℂ ≤ k0) {n : ℕ} {ι : Type} [Nonempty ι] (p : ι → Fin n → ℂ)
    (q : Fin n → ℂ)
    (h : ∀ F : MvPolynomial (Fin n) k0, (∀ s, MvPolynomial.aeval (p s) F = 0) →
      MvPolynomial.aeval q F = 0)
    (N : ℕ) (i k : Fin n) (hN : ∀ s, ModRel N (p s i) (p s k)) : ModRel N (q i) (q k) := by
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      exact absurd (hN (Classical.arbitrary ι)) (ZilberPinkModularCurves.not_modRel_zero _ _)
    · exact h0
  obtain ⟨r, Ψ, hΨ⟩ := hC3 N hN1
  rw [hΨ]
  intro j
  have := h (mk2 hQb i k (Ψ j)) (fun s => by rw [aeval_mk2]; exact (hΨ _ _).1 (hN s) j)
  rwa [aeval_mk2] at this

theorem modularJComplex_eq_curves_modularJComplex {z : ℂ} (h : 0 < z.im) : ZilberPinkModular.modularJComplex z = ZilberPinkModularCurves.modularJComplex₂ z := by
  rw [ZilberPinkModular.modularJComplex, dif_pos h, ← ZilberPinkModularCurves.jC_coe_eq_jF ⟨z, h⟩]

theorem openUnitInterval_not_countable : ¬ (Set.univ : Set OpenUnitInterval).Countable := by
  rw [Set.countable_univ_iff]
  intro hc
  have h1 := Cardinal.mk_le_aleph0_iff.2 hc
  rw [Cardinal.mk_Ioo_real (by norm_num : (0 : ℝ) < 1)] at h1
  exact absurd h1 (not_le.2 Cardinal.aleph0_lt_continuum)

theorem exists_integral_moebius_relation (h3b : R3b) (hJ : ZilberPinkModularCurves.J.MatrixOfModularRel) {f g : OpenUnitInterval → ℂ} (hf : f ∈ AnalyticOnUnitIntervalAlgebra) (hg : g ∈ AnalyticOnUnitIntervalAlgebra)
    (hfi : ∀ s, 0 < (f s).im) (hgi : ∀ s, 0 < (g s).im) (N : ℕ)
    (hN : ∀ s, ModRel N (ZilberPinkModular.modularJComplex (f s)) (ZilberPinkModular.modularJComplex (g s))) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, 0 < M.det ∧
      ∀ s, (M 0 0 : ℂ) * f s + (M 0 1 : ℂ) = g s * ((M 1 0 : ℂ) * f s + (M 1 1 : ℂ)) := by
  classical
  have hex : ∀ s, ∃ M : Matrix (Fin 2) (Fin 2) ℤ, ZilberPinkModularCurves.MobiusRel M (f s) (g s) := fun s => by
    obtain ⟨M, -, -, hM⟩ := hJ N (f s) (g s) (hfi s) (hgi s)
      (by rw [← modularJComplex_eq_curves_modularJComplex (hfi s), ← modularJComplex_eq_curves_modularJComplex (hgi s)]; exact hN s)
    exact ⟨M, hM⟩
  choose Mf hMf using hex
  have exists_place_above₆ : ∃ M, ¬ {s | Mf s = M}.Countable := by
    by_contra hcon
    push Not at hcon
    apply openUnitInterval_not_countable
    have e : (Set.univ : Set OpenUnitInterval) = ⋃ M, {s | Mf s = M} := by
      ext s
      simp
    rw [e]
    have : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
      inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
    exact Set.countable_iUnion hcon
  obtain ⟨M, hM⟩ := exists_place_above₆
  obtain ⟨s0, hs0⟩ : {s | Mf s = M}.Nonempty :=
    Set.nonempty_iff_ne_empty.2 (fun he => hM (he ▸ Set.countable_empty))
  refine ⟨M, ?_, ?_⟩
  · have h0 := (hMf s0).1
    rwa [show Mf s0 = M from hs0] at h0
  · let h : OpenUnitInterval → ℂ := fun s =>
      (M 0 0 : ℂ) * f s + (M 0 1 : ℂ) - g s * ((M 1 0 : ℂ) * f s + (M 1 1 : ℂ))
    have hmem : h ∈ AnalyticOnUnitIntervalAlgebra :=
      AnalyticOnUnitIntervalAlgebra.sub_mem (AnalyticOnUnitIntervalAlgebra.add_mem (AnalyticOnUnitIntervalAlgebra.mul_mem (const_mem _) hf) (const_mem _))
        (AnalyticOnUnitIntervalAlgebra.mul_mem hg (AnalyticOnUnitIntervalAlgebra.add_mem (AnalyticOnUnitIntervalAlgebra.mul_mem (const_mem _) hf) (const_mem _)))
    have hz : h = 0 := by
      by_contra hne
      refine hM (Set.Countable.mono (fun s hs => ?_) (h3b h hmem hne))
      have hs' : Mf s = M := hs
      have h1 := (hMf s).2
      rw [hs'] at h1
      show h s = 0
      simp only [h]
      rw [h1]
      ring
    intro s
    have h2 := congrFun hz s
    simp only [h, Pi.zero_apply] at h2
    exact sub_eq_zero.1 h2

theorem modularJComplex_comp_mem_analyticAlgebra (h4 : R4) {f : OpenUnitInterval → ℂ} (hf : f ∈ AnalyticOnUnitIntervalAlgebra) (hfi : ∀ s, 0 < (f s).im) :
    (fun s => ZilberPinkModular.modularJComplex (f s)) ∈ AnalyticOnUnitIntervalAlgebra := by
  obtain ⟨-, -, hQ, hR, hpt, -⟩ := h4 f hf hfi
  have hQ' : (fun s => ModularForm.E₄ (⟨f s, hfi s⟩ : UpperHalfPlane)) ∈ AnalyticOnUnitIntervalSet := hQ
  have hR' : (fun s => ModularForm.E₆ (⟨f s, hfi s⟩ : UpperHalfPlane)) ∈ AnalyticOnUnitIntervalSet := hR
  obtain ⟨FQ, hFQ, hQe⟩ := hQ'
  obtain ⟨FR, hFR, hRe⟩ := hR'
  have hne : ∀ s : OpenUnitInterval, FQ s ^ 3 - FR s ^ 2 ≠ 0 := fun s => by
    have hp := hpt s
    simp only at hp
    have e1 : ModularForm.E₄ (⟨f s, hfi s⟩ : UpperHalfPlane) = FQ s := hQe s
    have e2 : ModularForm.E₆ (⟨f s, hfi s⟩ : UpperHalfPlane) = FR s := hRe s
    rw [← e1, ← e2]
    exact sub_ne_zero.2 hp.2.2.2.1
  change _ ∈ AnalyticOnUnitIntervalSet
  refine ⟨fun t => 1728 * FQ t ^ 3 / (FQ t ^ 3 - FR t ^ 2), fun t ht => ?_, fun s => ?_⟩
  · have h1 : AnalyticAt ℝ (fun t => FQ t ^ 3) t := (hFQ t ht).pow 3
    have h2 : AnalyticAt ℝ (fun t => FR t ^ 2) t := (hFR t ht).pow 2
    exact (analyticAt_const.mul h1).div (h1.sub h2) (hne ⟨t, ht⟩)
  · have hp := hpt s
    simp only [ZilberPinkModular.jInvariantOfEisenstein] at hp
    have e1 : ModularForm.E₄ (⟨f s, hfi s⟩ : UpperHalfPlane) = FQ s := hQe s
    have e2 : ModularForm.E₆ (⟨f s, hfi s⟩ : UpperHalfPlane) = FR s := hRe s
    show ZilberPinkModular.modularJComplex (f s) = 1728 * FQ s ^ 3 / (FQ s ^ 3 - FR s ^ 2)
    rw [← hp.2.2.2.2, e1, e2]

theorem rk_le_of_sub_adjoin {C F : Type} [Field C] [Field F] [Algebra C F] (A B : Set F)
    (h : ∀ a ∈ A, a ∈ IntermediateField.adjoin C B) : ZilberPinkModular.rk C A ≤ B.encard := by
  have h1 := ZilberPinkModular.S.R1Rank.R1b_holds C F A B (fun a ha =>
    isAlgebraic_algebraMap (⟨a, h a ha⟩ : IntermediateField.adjoin C B))
  unfold ZilberPinkModular.rk at h1 ⊢
  calc (AlgebraicIndependent.matroid C F).eRk A
      ≤ (AlgebraicIndependent.matroid C F).eRk (A ∪ B) := Matroid.eRk_mono _ Set.subset_union_left
    _ = (AlgebraicIndependent.matroid C F).eRk B := h1
    _ ≤ B.encard := Matroid.eRk_le_encard _ _

theorem rk_le_card {C F : Type} [Field C] [Field F] [Algebra C F] (A : Set F) :
    ZilberPinkModular.rk C A ≤ A.encard := Matroid.eRk_le_encard _ _


def tF (f : OpenUnitInterval → ℂ) : OpenUnitInterval → ℂ := fun s => 2 * Real.pi * Complex.I * f s / 12

def eF (E : UpperHalfPlane → ℂ) (f : OpenUnitInterval → ℂ) : OpenUnitInterval → ℂ :=
  fun s => if h : 0 < (f s).im then E ⟨f s, h⟩ else 0

theorem evalAlongArc_eq (E : UpperHalfPlane → ℂ) {f : OpenUnitInterval → ℂ} (hfi : ∀ s, 0 < (f s).im) :
    eF E f = fun s => E ⟨f s, hfi s⟩ := by
  funext s
  simp only [eF, dif_pos (hfi s)]

theorem derivation_toM_eq_toM_dt (D0 : Derivation ℂ M0 M0)
    (hDa : ∀ f : AnalyticOnUnitIntervalAlgebra, ∃ g : AnalyticOnUnitIntervalAlgebra, (g : OpenUnitInterval → ℂ) = dt f ∧
      D0 (algebraMap AnalyticOnUnitIntervalAlgebra M0 f) = algebraMap AnalyticOnUnitIntervalAlgebra M0 g) {f : OpenUnitInterval → ℂ} (hf : f ∈ AnalyticOnUnitIntervalAlgebra) :
    dt f ∈ AnalyticOnUnitIntervalAlgebra ∧ D0 (toM f) = toM (dt f) := by
  obtain ⟨g, hg1, hg2⟩ := hDa ⟨f, hf⟩
  have hm : dt f ∈ AnalyticOnUnitIntervalAlgebra := hg1 ▸ g.2
  refine ⟨hm, ?_⟩
  rw [toM_eq_algebraMap hf, hg2, toM_eq_algebraMap hm]
  congr 1
  exact Subtype.ext hg1

theorem ramanujan_equations_toM [IsDomain AnalyticOnUnitIntervalAlgebra] (h4 : R4) (D0 : Derivation ℂ M0 M0)
    (hDa : ∀ f : AnalyticOnUnitIntervalAlgebra, ∃ g : AnalyticOnUnitIntervalAlgebra, (g : OpenUnitInterval → ℂ) = dt f ∧
      D0 (algebraMap AnalyticOnUnitIntervalAlgebra M0 f) = algebraMap AnalyticOnUnitIntervalAlgebra M0 g) {f : OpenUnitInterval → ℂ} (hf : f ∈ AnalyticOnUnitIntervalAlgebra)
    (hfi : ∀ s, 0 < (f s).im) :
    tF f ∈ AnalyticOnUnitIntervalAlgebra ∧
    D0 (toM (eF EisensteinSeries.E2 f)) = D0 (toM (tF f)) *
      (toM (eF EisensteinSeries.E2 f) ^ 2 - toM (eF (⇑ModularForm.E₄) f)) ∧
    D0 (toM (eF (⇑ModularForm.E₄) f)) = D0 (toM (tF f)) *
      (4 * (toM (eF EisensteinSeries.E2 f) * toM (eF (⇑ModularForm.E₄) f) -
        toM (eF (⇑ModularForm.E₆) f))) ∧
    D0 (toM (eF (⇑ModularForm.E₆) f)) = D0 (toM (tF f)) *
      (6 * (toM (eF EisensteinSeries.E2 f) * toM (eF (⇑ModularForm.E₆) f) -
        toM (eF (⇑ModularForm.E₄) f) ^ 2)) ∧
    toM (eF (⇑ModularForm.E₄) f) ^ 3 - toM (eF (⇑ModularForm.E₆) f) ^ 2 ≠ 0 ∧
    toM (fun s => ZilberPinkModular.modularJComplex (f s)) = 1728 * toM (eF (⇑ModularForm.E₄) f) ^ 3 /
      (toM (eF (⇑ModularForm.E₄) f) ^ 3 - toM (eF (⇑ModularForm.E₆) f) ^ 2) := by
  obtain ⟨ht, hP, hQ, hR, hpt, -⟩ := h4 f hf hfi
  simp only [evalAlongArc_eq _ hfi]
  have ht' : tF f ∈ AnalyticOnUnitIntervalAlgebra := ht
  set t0 : OpenUnitInterval → ℂ := tF f with ht0
  set P0 : OpenUnitInterval → ℂ := fun s => EisensteinSeries.E2 ⟨f s, hfi s⟩ with hP0
  set Q0 : OpenUnitInterval → ℂ := fun s => ModularForm.E₄ (⟨f s, hfi s⟩ : UpperHalfPlane) with hQ0
  set R0 : OpenUnitInterval → ℂ := fun s => ModularForm.E₆ (⟨f s, hfi s⟩ : UpperHalfPlane) with hR0
  have hpt' : ∀ s, dt P0 s = dt t0 s * (P0 s ^ 2 - Q0 s) ∧
      dt Q0 s = dt t0 s * (4 * (P0 s * Q0 s - R0 s)) ∧
      dt R0 s = dt t0 s * (6 * (P0 s * R0 s - Q0 s ^ 2)) ∧ Q0 s ^ 3 ≠ R0 s ^ 2 ∧
      1728 * Q0 s ^ 3 / (Q0 s ^ 3 - R0 s ^ 2) = ZilberPinkModular.modularJComplex (f s) := fun s => by
    have h := hpt s
    simp only [ZilberPinkModular.jInvariantOfEisenstein] at h
    exact h
  obtain ⟨hdt, hDt⟩ := derivation_toM_eq_toM_dt D0 hDa ht'
  obtain ⟨hdP, hDP⟩ := derivation_toM_eq_toM_dt D0 hDa hP
  obtain ⟨hdQ, hDQ⟩ := derivation_toM_eq_toM_dt D0 hDa hQ
  obtain ⟨hdR, hDR⟩ := derivation_toM_eq_toM_dt D0 hDa hR
  have eP : dt P0 = dt t0 * (P0 ^ 2 - Q0) := funext fun s => (hpt' s).1
  have eQ : dt Q0 = dt t0 * ((fun _ => (4 : ℂ)) * (P0 * Q0 - R0)) :=
    funext fun s => (hpt' s).2.1
  have eR : dt R0 = dt t0 * ((fun _ => (6 : ℂ)) * (P0 * R0 - Q0 ^ 2)) :=
    funext fun s => (hpt' s).2.2.1
  have hne : Q0 ^ 3 - R0 ^ 2 ≠ 0 := by
    intro h
    have h1 := congrFun h ⟨1 / 2, by norm_num, by norm_num⟩
    exact (hpt' _).2.2.2.1 (sub_eq_zero.1 h1)
  have hj := modularJComplex_comp_mem_analyticAlgebra h4 hf hfi
  have hQR : Q0 ^ 3 - R0 ^ 2 ∈ AnalyticOnUnitIntervalAlgebra := AnalyticOnUnitIntervalAlgebra.sub_mem (AnalyticOnUnitIntervalAlgebra.pow_mem hQ 3) (AnalyticOnUnitIntervalAlgebra.pow_mem hR 2)
  refine ⟨ht', ?_, ?_, ?_, ?_, ?_⟩
  · rw [hDP, eP, toM_mul hdt (AnalyticOnUnitIntervalAlgebra.sub_mem (AnalyticOnUnitIntervalAlgebra.pow_mem hP 2) hQ), toM_sub (AnalyticOnUnitIntervalAlgebra.pow_mem hP 2) hQ,
      toM_pow hP, hDt]
  · rw [hDQ, eQ, toM_mul hdt (AnalyticOnUnitIntervalAlgebra.mul_mem (const_mem 4) (AnalyticOnUnitIntervalAlgebra.sub_mem (AnalyticOnUnitIntervalAlgebra.mul_mem hP hQ) hR)),
      toM_mul (const_mem 4) (AnalyticOnUnitIntervalAlgebra.sub_mem (AnalyticOnUnitIntervalAlgebra.mul_mem hP hQ) hR), toM_const,
      toM_sub (AnalyticOnUnitIntervalAlgebra.mul_mem hP hQ) hR, toM_mul hP hQ, hDt, map_ofNat]
  · rw [hDR, eR, toM_mul hdt (AnalyticOnUnitIntervalAlgebra.mul_mem (const_mem 6) (AnalyticOnUnitIntervalAlgebra.sub_mem (AnalyticOnUnitIntervalAlgebra.mul_mem hP hR)
      (AnalyticOnUnitIntervalAlgebra.pow_mem hQ 2))), toM_mul (const_mem 6) (AnalyticOnUnitIntervalAlgebra.sub_mem (AnalyticOnUnitIntervalAlgebra.mul_mem hP hR) (AnalyticOnUnitIntervalAlgebra.pow_mem hQ 2)),
      toM_const, toM_sub (AnalyticOnUnitIntervalAlgebra.mul_mem hP hR) (AnalyticOnUnitIntervalAlgebra.pow_mem hQ 2), toM_mul hP hR, toM_pow hQ, hDt,
      map_ofNat]
  · rw [← toM_pow hQ, ← toM_pow hR, ← toM_sub (AnalyticOnUnitIntervalAlgebra.pow_mem hQ 3) (AnalyticOnUnitIntervalAlgebra.pow_mem hR 2)]
    intro h
    exact hne ((toM_eq_zero hQR).1 h)
  · have hne' : toM (Q0 ^ 3 - R0 ^ 2) ≠ 0 := fun h => hne ((toM_eq_zero hQR).1 h)
    rw [← toM_pow hQ, ← toM_pow hR, ← toM_sub (AnalyticOnUnitIntervalAlgebra.pow_mem hQ 3) (AnalyticOnUnitIntervalAlgebra.pow_mem hR 2), eq_div_iff hne',
      ← toM_mul hj hQR, show (1728 : M0) = algebraMap ℂ M0 1728 from (map_ofNat _ _).symm,
      ← toM_const, ← toM_mul (const_mem _) (AnalyticOnUnitIntervalAlgebra.pow_mem hQ 3),
      toM_inj (AnalyticOnUnitIntervalAlgebra.mul_mem hj hQR) (AnalyticOnUnitIntervalAlgebra.mul_mem (const_mem _) (AnalyticOnUnitIntervalAlgebra.pow_mem hQ 3))]
    funext s
    have h1 := (hpt' s).2.2.2.2
    have h2 : Q0 s ^ 3 - R0 s ^ 2 ≠ 0 := sub_ne_zero.2 (hpt' s).2.2.2.1
    show ZilberPinkModular.modularJComplex (f s) * (Q0 s ^ 3 - R0 s ^ 2) = 1728 * Q0 s ^ 3
    rw [← h1, div_mul_cancel₀ _ h2]

section germs

variable {n : ℕ}

def gZ (ζ : ℕ → Fin n → OpenUnitInterval → ℂ) (i : Fin n) : ZilberPinkModular.Z.Star M0 :=
  ((fun m => toM (ζ m i) : ℕ → M0) : ZilberPinkModular.Z.Star M0)
def gT (ζ : ℕ → Fin n → OpenUnitInterval → ℂ) (i : Fin n) : ZilberPinkModular.Z.Star M0 :=
  ((fun m => toM (tF (ζ m i)) : ℕ → M0) : ZilberPinkModular.Z.Star M0)
def gP (ζ : ℕ → Fin n → OpenUnitInterval → ℂ) (i : Fin n) : ZilberPinkModular.Z.Star M0 :=
  ((fun m => toM (eF EisensteinSeries.E2 (ζ m i)) : ℕ → M0) : ZilberPinkModular.Z.Star M0)
def gQ (ζ : ℕ → Fin n → OpenUnitInterval → ℂ) (i : Fin n) : ZilberPinkModular.Z.Star M0 :=
  ((fun m => toM (eF (⇑ModularForm.E₄) (ζ m i)) : ℕ → M0) : ZilberPinkModular.Z.Star M0)
def gR (ζ : ℕ → Fin n → OpenUnitInterval → ℂ) (i : Fin n) : ZilberPinkModular.Z.Star M0 :=
  ((fun m => toM (eF (⇑ModularForm.E₆) (ζ m i)) : ℕ → M0) : ZilberPinkModular.Z.Star M0)
def arcSequenceClass (ζ : ℕ → Fin n → OpenUnitInterval → ℂ) (i : Fin n) : ZilberPinkModular.Z.Star M0 :=
  ((fun m => toM (fun s => ZilberPinkModular.modularJComplex (ζ m i s)) : ℕ → M0) : ZilberPinkModular.Z.Star M0)

end germs

theorem not_indep_of_rk {C F : Type} [Field C] [Field F] [Algebra C F] (u v : F)
    (h : ZilberPinkModular.rk C {u, v} ≤ 1) : ¬ AlgebraicIndependent C ![u, v] := by
  intro hind
  have huv : u ≠ v := by
    intro e
    have h01 := hind.injective (show ![u, v] 0 = ![u, v] 1 by simp [e])
    exact absurd h01 (by decide)
  have h1 : AlgebraicIndependent C (fun i : (Set.univ : Set (Fin 2)) => ![u, v] i) :=
    hind.comp (fun i : (Set.univ : Set (Fin 2)) => i.1) Subtype.val_injective
  have h2 := (ZilberPinkModular.S.R1Rank.comap_indep_iff' (C := C) ![u, v] Set.univ).2 h1
  rw [Matroid.comap_indep_iff] at h2
  have e : ![u, v] '' Set.univ = {u, v} := by
    ext y
    simp [eq_comm]
    tauto
  rw [e] at h2
  have h3 := h2.1.eRk_eq_encard
  rw [Set.encard_pair huv] at h3
  unfold ZilberPinkModular.rk at h
  rw [h3] at h
  norm_num at h

theorem algInd_scale {C F : Type} [Field C] [Field F] [Algebra C F] (c : C) (hc : c ≠ 0) (u v : F)
    (h : AlgebraicIndependent C ![u, v]) :
    AlgebraicIndependent C ![algebraMap C F c * u, algebraMap C F c * v] := by
  rw [algebraicIndependent_iff] at h ⊢
  intro p hp
  have key : MvPolynomial.aeval ![u, v]
      (MvPolynomial.bind₁ (fun j => MvPolynomial.C c * MvPolynomial.X j) p) = 0 := by
    rw [MvPolynomial.aeval_bind₁]
    have e : (fun i => MvPolynomial.aeval ![u, v] (MvPolynomial.C c * MvPolynomial.X i)) =
        ![algebraMap C F c * u, algebraMap C F c * v] := by
      funext j
      fin_cases j <;> simp
    rw [e]
    exact hp
  have h0 := h _ key
  have e : (fun j : Fin 2 => MvPolynomial.bind₁ (fun j => MvPolynomial.C c⁻¹ * MvPolynomial.X j)
      (MvPolynomial.C c * MvPolynomial.X j)) = MvPolynomial.X := by
    funext j
    rw [map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, ← mul_assoc,
      ← MvPolynomial.C_mul, mul_inv_cancel₀ hc, MvPolynomial.C_1, one_mul]
  have hp' : p = MvPolynomial.bind₁ (fun j => MvPolynomial.C c⁻¹ * MvPolynomial.X j)
      (MvPolynomial.bind₁ (fun j => MvPolynomial.C c * MvPolynomial.X j) p) := by
    rw [MvPolynomial.bind₁_bind₁, e, MvPolynomial.bind₁_X_left, AlgHom.id_apply]
  rw [hp', h0, map_zero]

theorem degreeOf_sum_le (S : Finset (Fin 2 →₀ ℕ)) (c : (Fin 2 →₀ ℕ) → ℂ) (j : Fin 2) :
    (∑ s ∈ S, MvPolynomial.monomial s (c s)).degreeOf j ≤ S.sup (fun s => s j) := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro t ht
  have h1 := MvPolynomial.support_sum ht
  rw [Finset.mem_biUnion] at h1
  obtain ⟨s, hs, hts⟩ := h1
  have h2 := MvPolynomial.support_monomial_subset hts
  rw [Finset.mem_singleton] at h2
  subst h2
  exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s j) hs

theorem los_relation_two_germs [IsDomain AnalyticOnUnitIntervalAlgebra] (h2e : R2e) (w : ℕ → Fin 2 → M0)
    (G : MvPolynomial (Fin 2) (ZilberPinkModular.Z.Star ℂ)) (hG : G ≠ 0)
    (h0 : MvPolynomial.eval₂ (starHom (algebraMap ℂ M0))
      (fun j => ((fun m => w m j : ℕ → M0) : ZilberPinkModular.Z.Star M0)) G = 0) :
    ∃ c : (Fin 2 →₀ ℕ) → ℕ → ℂ, ∀ᶠ m in hyp,
      (∑ s ∈ G.support, MvPolynomial.monomial s (c s m)) ≠ 0 ∧
      MvPolynomial.eval₂ (algebraMap ℂ M0) (w m)
        (∑ s ∈ G.support, MvPolynomial.monomial s (c s m)) = 0 := by
  have hrep : ∀ g : ZilberPinkModular.Z.Star ℂ, ∃ f : ℕ → ℂ, ((f : ℕ → ℂ) : ZilberPinkModular.Z.Star ℂ) = g := fun g =>
    Filter.Germ.inductionOn g (fun f => ⟨f, rfl⟩)
  choose c hc using fun s => hrep (G.coeff s)
  have hGs : (∑ s ∈ G.support, MvPolynomial.monomial s ((c s : ℕ → ℂ) : ZilberPinkModular.Z.Star ℂ)) = G := by
    simp only [hc]
    exact (MvPolynomial.as_sum G).symm
  obtain ⟨e1, e2⟩ := h2e ℂ M0 (Fin 2) G.support c w
  have hG' : (∑ s ∈ G.support, MvPolynomial.monomial s ((c s : ℕ → ℂ) : ZilberPinkModular.Z.Star ℂ)) ≠ 0 := by
    rw [hGs]; exact hG
  have h0' : MvPolynomial.eval₂ (starHom (algebraMap ℂ M0))
      (fun j => ((fun m => w m j : ℕ → M0) : ZilberPinkModular.Z.Star M0))
      (∑ s ∈ G.support, MvPolynomial.monomial s ((c s : ℕ → ℂ) : ZilberPinkModular.Z.Star ℂ)) = 0 := by
    rw [hGs]; exact h0
  exact ⟨c, ((e1.1 hG').and (e2.1 h0')).mono fun m hm => hm⟩

theorem eval_pair_zero {fa fb : OpenUnitInterval → ℂ} (ha : fa ∈ AnalyticOnUnitIntervalAlgebra) (hb : fb ∈ AnalyticOnUnitIntervalAlgebra)
    (P : MvPolynomial (Fin 2) ℂ)
    (h : MvPolynomial.eval₂ (algebraMap ℂ M0) ![toM fa, toM fb] P = 0) :
    ∀ s, MvPolynomial.eval ![fa s, fb s] P = 0 := by
  have hf : ∀ j, (![fa, fb] : Fin 2 → OpenUnitInterval → ℂ) j ∈ AnalyticOnUnitIntervalAlgebra := by
    intro j
    fin_cases j
    exacts [ha, hb]
  obtain ⟨hm, he⟩ := eval_mem_and_eval2_toM_eq P ![fa, fb] hf
  have e1 : (fun j => toM ((![fa, fb] : Fin 2 → OpenUnitInterval → ℂ) j)) = ![toM fa, toM fb] := by
    funext j
    fin_cases j <;> rfl
  rw [e1, h] at he
  have h0 := (toM_eq_zero hm).1 he.symm
  intro s
  have h2 : MvPolynomial.eval (fun j => (![fa, fb] : Fin 2 → OpenUnitInterval → ℂ) j s) P = 0 := congrFun h0 s
  have e2 : (fun j => (![fa, fb] : Fin 2 → OpenUnitInterval → ℂ) j s) = ![fa s, fb s] := by
    funext j
    fin_cases j <;> rfl
  rwa [e2] at h2

theorem ax_schanuel_j_step [IsDomain AnalyticOnUnitIntervalAlgebra] (hASj : ZilberPinkModular.AxSchanuelModularJ) (h2b : R2b) (h2c : R2c) (h2e : R2e)
    (h2f : R2f) (h3c : R3c) (h4 : R4) (hT1 : T1) {n : ℕ} (U : Finset (Fin n)) (hU : U.Nonempty)
    (ζ : ℕ → Fin n → OpenUnitInterval → ℂ)
    (hg : ∀ᶠ m in hyp, ∀ i ∈ U, ζ m i ∈ AnalyticOnUnitIntervalAlgebra ∧ (∀ s, 0 < (ζ m i s).im) ∧
      ∃ s s', ζ m i s ≠ ζ m i s') :
    letI : Algebra (ZilberPinkModular.Z.Star ℂ) (ZilberPinkModular.Z.Star M0) := (starHom (algebraMap ℂ M0)).toAlgebra
    ((U.card : ℕ∞) + 1 ≤ ZilberPinkModular.rk (ZilberPinkModular.Z.Star ℂ) (gT ζ '' ↑U) + ZilberPinkModular.rk (ZilberPinkModular.Z.Star ℂ) (arcSequenceClass ζ '' ↑U)) ∨
      ∃ i ∈ U, ∃ k ∈ U, i ≠ k ∧ ∃ N : ℕ, ∀ᶠ m in hyp, ∀ s,
        ModRel N (ZilberPinkModular.modularJComplex (ζ m i s)) (ZilberPinkModular.modularJComplex (ζ m k s)) := by
  letI : Algebra (ZilberPinkModular.Z.Star ℂ) (ZilberPinkModular.Z.Star M0) := (starHom (algebraMap ℂ M0)).toAlgebra
  have h3c' : ∃ D : Derivation ℂ M0 M0, (∀ f : AnalyticOnUnitIntervalAlgebra, ∃ g : AnalyticOnUnitIntervalAlgebra, (g : OpenUnitInterval → ℂ) = dt f ∧
      D (algebraMap AnalyticOnUnitIntervalAlgebra M0 f) = algebraMap AnalyticOnUnitIntervalAlgebra M0 g) ∧
      ∀ u : M0, D u = 0 → ∃ c : ℂ, algebraMap ℂ M0 c = u := by
    unfold R3c at h3c
    exact h3c
  obtain ⟨D0, hDa, hDk⟩ := h3c'
  have hker : ∀ f : ZilberPinkModular.Z.Star M0, Filter.Germ.map D0 f = 0 → ∃ c : ZilberPinkModular.Z.Star ℂ, algebraMap (ZilberPinkModular.Z.Star ℂ) (ZilberPinkModular.Z.Star M0) c = f :=
    fun f hf => h2c ℂ M0 D0 hDk f hf
  haveI : IsAlgClosed (ZilberPinkModular.Z.Star ℂ) := h2b ℂ
  haveI : CharZero (ZilberPinkModular.Z.Star ℂ) := by
    letI : Algebra ℂ (ZilberPinkModular.Z.Star ℂ) := constC.toAlgebra
    exact charZero_of_injective_algebraMap constC.injective
  have hκ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hDt : ∀ i : U, Filter.Germ.map D0 (gT ζ i.1) ≠ 0 := by
    intro i h0
    rw [gT, Filter.Germ.map_coe, germ_eq_zero] at h0
    obtain ⟨m, hm0, hmg⟩ := (h0.and hg).exists
    obtain ⟨hmem, him, s, s', hss⟩ := hmg i.1 i.2
    have ht := (ramanujan_equations_toM h4 D0 hDa hmem him).1
    have hm0' : D0 (toM (tF (ζ m i.1))) = 0 := hm0
    obtain ⟨c, hc⟩ := hDk _ hm0'
    rw [← toM_const, toM_inj (const_mem c) ht] at hc
    apply hss
    have e1 := congrFun hc s
    have e2 := congrFun hc s'
    simp only [tF] at e1 e2
    have e3 : 2 * (Real.pi : ℂ) * Complex.I * ζ m i.1 s / 12 =
        2 * (Real.pi : ℂ) * Complex.I * ζ m i.1 s' / 12 := e1.symm.trans e2
    rw [div_left_inj' (by norm_num : (12 : ℂ) ≠ 0)] at e3
    exact mul_left_cancel₀ hκ e3
  have hQR : ∀ i : U, gQ ζ i.1 ^ 3 ≠ gR ζ i.1 ^ 2 := by
    intro i h0
    rw [gQ, gR, ← Filter.Germ.coe_pow, ← Filter.Germ.coe_pow, Filter.Germ.coe_eq] at h0
    obtain ⟨m, hm0, hmg⟩ := (h0.and hg).exists
    obtain ⟨hmem, him, -⟩ := hmg i.1 i.2
    have h1 := (ramanujan_equations_toM h4 D0 hDa hmem him).2.2.2.2.1
    exact h1 (sub_eq_zero.2 hm0)
  have h4' : (4 : ZilberPinkModular.Z.Star M0) = ((fun _ => (4 : M0) : ℕ → M0) : ZilberPinkModular.Z.Star M0) := rfl
  have h6' : (6 : ZilberPinkModular.Z.Star M0) = ((fun _ => (6 : M0) : ℕ → M0) : ZilberPinkModular.Z.Star M0) := rfl
  have h1728 : (1728 : ZilberPinkModular.Z.Star M0) = ((fun _ => (1728 : M0) : ℕ → M0) : ZilberPinkModular.Z.Star M0) := rfl
  have heqs : ∀ i : U, Filter.Germ.map D0 (gP ζ i.1) =
        Filter.Germ.map D0 (gT ζ i.1) * (gP ζ i.1 ^ 2 - gQ ζ i.1) ∧
      Filter.Germ.map D0 (gQ ζ i.1) =
        Filter.Germ.map D0 (gT ζ i.1) * (4 * (gP ζ i.1 * gQ ζ i.1 - gR ζ i.1)) ∧
      Filter.Germ.map D0 (gR ζ i.1) =
        Filter.Germ.map D0 (gT ζ i.1) * (6 * (gP ζ i.1 * gR ζ i.1 - gQ ζ i.1 ^ 2)) := by
    intro i
    simp only [gP, gT, gQ, gR, Filter.Germ.map_coe, h4', h6', ← Filter.Germ.coe_pow,
      ← Filter.Germ.coe_sub, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
    refine ⟨hg.mono fun m hm => ?_, hg.mono fun m hm => ?_, hg.mono fun m hm => ?_⟩
    · exact (ramanujan_equations_toM h4 D0 hDa (hm i.1 i.2).1 (hm i.1 i.2).2.1).2.1
    · exact (ramanujan_equations_toM h4 D0 hDa (hm i.1 i.2).1 (hm i.1 i.2).2.1).2.2.1
    · exact (ramanujan_equations_toM h4 D0 hDa (hm i.1 i.2).1 (hm i.1 i.2).2.1).2.2.2.1
  have hxY : ∀ i : U, ZilberPinkModular.jInvariantOfEisenstein (fun i : U => gQ ζ i.1) (fun i : U => gR ζ i.1) i = arcSequenceClass ζ i.1 := by
    intro i
    simp only [ZilberPinkModular.jInvariantOfEisenstein, gQ, gR, arcSequenceClass, h1728, ← Filter.Germ.coe_pow, ← Filter.Germ.coe_sub,
      ← Filter.Germ.coe_mul, ← Filter.Germ.coe_div, Filter.Germ.coe_eq]
    exact hg.mono fun m hm =>
      ((ramanujan_equations_toM h4 D0 hDa (hm i.1 i.2).1 (hm i.1 i.2).2.1).2.2.2.2.2).symm
  haveI : Nonempty U := ⟨⟨hU.choose, hU.choose_spec⟩⟩
  letI : Module (ZilberPinkModular.Z.Star ℂ) (ZilberPinkModular.Z.Star M0) := Algebra.toModule
  rcases hASj (ZilberPinkModular.Z.Star ℂ) (ZilberPinkModular.Z.Star M0)
      { toFun := Filter.Germ.map D0
        map_add' := fun x y => Filter.Germ.inductionOn₂ x y fun f g =>
          congrArg Filter.Germ.ofFun (funext fun m => D0.map_add (f m) (g m))
        map_smul' := fun c x => Filter.Germ.inductionOn₂ c x fun c f =>
          congrArg Filter.Germ.ofFun (funext fun m => by
            show D0 (algebraMap ℂ M0 (c m) * f m) = algebraMap ℂ M0 (c m) * D0 (f m)
            rw [← Algebra.smul_def, D0.map_smul, Algebra.smul_def])
        map_one_eq_zero' := congrArg Filter.Germ.ofFun (funext fun _ => D0.map_one_eq_zero)
        leibniz' := fun a b => Filter.Germ.inductionOn₂ a b fun f g =>
          congrArg Filter.Germ.ofFun (funext fun m => D0.leibniz (f m) (g m)) } hker U (fun i => gT ζ i.1) (fun i => gP ζ i.1)
      (fun i => gQ ζ i.1) (fun i => gR ζ i.1) hDt hQR heqs with h1 | ⟨i, k, hik, hrT, hrX⟩
  · left
    have e1 : Set.range (fun i : U => gT ζ i.1) = gT ζ '' ↑U := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.1, i.2, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
    have e2 : Set.range (ZilberPinkModular.jInvariantOfEisenstein (fun i : U => gQ ζ i.1) (fun i : U => gR ζ i.1)) =
        arcSequenceClass ζ '' ↑U := by
      rw [show ZilberPinkModular.jInvariantOfEisenstein (fun i : U => gQ ζ i.1) (fun i : U => gR ζ i.1) =
        fun i : U => arcSequenceClass ζ i.1 from funext hxY]
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.1, i.2, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
    rw [e1, e2, Fintype.card_coe] at h1
    exact h1
  · right
    refine ⟨i.1, i.2, k.1, k.2, fun h => hik (Subtype.ext h), ?_⟩
    rw [hxY, hxY] at hrX
    have hY := not_indep_of_rk _ _ hrX
    have hTz := not_indep_of_rk _ _ hrT
    have hκ' : (constC (2 * Real.pi * Complex.I / 12) : ZilberPinkModular.Z.Star ℂ) ≠ 0 := by
      rw [map_ne_zero]
      exact div_ne_zero hκ (by norm_num)
    have hTZ : ∀ j : Fin n, (∀ᶠ m in hyp, ζ m j ∈ AnalyticOnUnitIntervalAlgebra) →
        gT ζ j = algebraMap (ZilberPinkModular.Z.Star ℂ) (ZilberPinkModular.Z.Star M0) (constC (2 * Real.pi * Complex.I / 12)) * gZ ζ j := by
      intro j hj
      have e : algebraMap (ZilberPinkModular.Z.Star ℂ) (ZilberPinkModular.Z.Star M0) (constC (2 * Real.pi * Complex.I / 12)) =
          ((fun _ => algebraMap ℂ M0 (2 * Real.pi * Complex.I / 12) : ℕ → M0) : ZilberPinkModular.Z.Star M0) := rfl
      rw [e, gT, gZ, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
      refine hj.mono fun m hm => ?_
      show toM (tF (ζ m j)) = algebraMap ℂ M0 (2 * Real.pi * Complex.I / 12) * toM (ζ m j)
      rw [← toM_const, ← toM_mul (const_mem _) hm]
      congr 1
      funext s
      simp only [tF, Pi.mul_apply]
      ring
    have hi : ∀ᶠ m in hyp, ζ m i.1 ∈ AnalyticOnUnitIntervalAlgebra := hg.mono fun m hm => (hm i.1 i.2).1
    have hk : ∀ᶠ m in hyp, ζ m k.1 ∈ AnalyticOnUnitIntervalAlgebra := hg.mono fun m hm => (hm k.1 k.2).1
    have hZ : ¬ AlgebraicIndependent (ZilberPinkModular.Z.Star ℂ) ![gZ ζ i.1, gZ ζ k.1] := by
      intro hind
      apply hTz
      have h5 := algInd_scale _ hκ' _ _ hind
      rwa [← hTZ i.1 hi, ← hTZ k.1 hk] at h5
    rw [algebraicIndependent_iff] at hY hZ
    push Not at hY hZ
    obtain ⟨G, hG0, hGne⟩ := hY
    obtain ⟨H, hH0, hHne⟩ := hZ
    rw [MvPolynomial.aeval_def] at hG0 hH0
    obtain ⟨cG, hcG⟩ := los_relation_two_germs h2e (fun m => ![toM (fun s => ZilberPinkModular.modularJComplex (ζ m i.1 s)),
      toM (fun s => ZilberPinkModular.modularJComplex (ζ m k.1 s))]) G hGne (by
        have e : (fun j : Fin 2 => ((fun m => (![toM (fun s => ZilberPinkModular.modularJComplex (ζ m i.1 s)),
            toM (fun s => ZilberPinkModular.modularJComplex (ζ m k.1 s))] : Fin 2 → M0) j : ℕ → M0) : ZilberPinkModular.Z.Star M0)) =
            ![arcSequenceClass ζ i.1, arcSequenceClass ζ k.1] := by
          funext j
          fin_cases j <;> rfl
        rw [e]
        exact hG0)
    obtain ⟨cH, hcH⟩ := los_relation_two_germs h2e (fun m => ![toM (ζ m i.1), toM (ζ m k.1)]) H hHne (by
        have e : (fun j : Fin 2 => ((fun m => (![toM (ζ m i.1), toM (ζ m k.1)] : Fin 2 → M0) j :
            ℕ → M0) : ZilberPinkModular.Z.Star M0)) = ![gZ ζ i.1, gZ ζ k.1] := by
          funext j
          fin_cases j <;> rfl
        rw [e]
        exact hH0)
    have hfin : ∀ᶠ m in hyp, ∃ N : Fin (G.support.sup (fun s => s 1) + 1),
        ∀ s, ModRel N.1 (ZilberPinkModular.modularJComplex (ζ m i.1 s)) (ZilberPinkModular.modularJComplex (ζ m k.1 s)) := by
      refine (hcG.and (hcH.and hg)).mono fun m hm => ?_
      obtain ⟨⟨hGm0, hGm⟩, ⟨hHm0, hHm⟩, hm⟩ := hm
      obtain ⟨hmi, himi, hnci⟩ := hm i.1 i.2
      obtain ⟨hmk, himk, hnck⟩ := hm k.1 k.2
      obtain ⟨N, hNle, hN⟩ := hT1 (ζ m i.1) (ζ m k.1) hmi hmk himi himk hnci hnck _ _ hHm0 hGm0
        (eval_pair_zero hmi hmk _ hHm)
        (eval_pair_zero (modularJComplex_comp_mem_analyticAlgebra h4 hmi himi) (modularJComplex_comp_mem_analyticAlgebra h4 hmk himk) _ hGm)
      exact ⟨⟨N, Nat.lt_succ_of_le (hNle.trans (degreeOf_sum_le _ _ 1))⟩, hN⟩
    obtain ⟨N, hN⟩ := ev_fix h2f hfin
    exact ⟨N.1, hN⟩

theorem lin_ne {p q : ℤ} {z : ℂ} (hz : 0 < z.im) (h : p ≠ 0 ∨ q ≠ 0) : (p : ℂ) * z + q ≠ 0 := by
  intro h0
  have him : (p : ℝ) * z.im = 0 := by
    have h1 := congrArg Complex.im h0
    simpa using h1
  have hp : p = 0 := by
    rcases mul_eq_zero.1 him with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hz.ne'
  rcases h with h | h
  · exact h hp
  · subst hp
    simp at h0
    exact h h0

theorem bottom_row_ne_zero_of_det_pos {M : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 0 < M.det) : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0 := by
  by_contra h
  push Not at h
  rw [Matrix.det_fin_two, h.1, h.2] at hdet
  simp at hdet

theorem first_col_ne_zero_of_det_pos {M : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 0 < M.det) : -(M 1 0) ≠ 0 ∨ M 0 0 ≠ 0 := by
  by_contra h
  push Not at h
  have h1 : M 1 0 = 0 := neg_eq_zero.1 h.1
  rw [Matrix.det_fin_two, h1, h.2] at hdet
  simp at hdet

theorem const_iff_const_of_moebius_relation {f g : OpenUnitInterval → ℂ} (hfi : ∀ s, 0 < (f s).im) (hgi : ∀ s, 0 < (g s).im)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : 0 < M.det)
    (hrel : ∀ s, (M 0 0 : ℂ) * f s + (M 0 1 : ℂ) = g s * ((M 1 0 : ℂ) * f s + (M 1 1 : ℂ))) :
    (∀ s s', f s = f s') ↔ (∀ s s', g s = g s') := by
  have hg : ∀ s, g s = ((M 0 0 : ℂ) * f s + M 0 1) / ((M 1 0 : ℂ) * f s + M 1 1) := fun s =>
    (eq_div_iff (lin_ne (hfi s) (bottom_row_ne_zero_of_det_pos hdet))).2 (hrel s).symm
  have hf : ∀ s, f s = ((M 1 1 : ℂ) * g s - M 0 1) / (((-(M 1 0) : ℤ) : ℂ) * g s + M 0 0) :=
    fun s => by
      rw [eq_div_iff (lin_ne (hgi s) (first_col_ne_zero_of_det_pos hdet))]
      push_cast
      linear_combination hrel s
  constructor
  · intro h s s'
    rw [hg s, hg s', h s s']
  · intro h s s'
    rw [hf s, hf s', h s s']

theorem gT_eq_const_mul_gZ {n : ℕ} (ζ : ℕ → Fin n → OpenUnitInterval → ℂ) (j : Fin n) (hj : ∀ᶠ m in hyp, ζ m j ∈ AnalyticOnUnitIntervalAlgebra) :
    gT ζ j = starHom (algebraMap ℂ M0) (constC (2 * Real.pi * Complex.I / 12)) * gZ ζ j := by
  have e : starHom (algebraMap ℂ M0) (constC (2 * Real.pi * Complex.I / 12)) =
      ((fun _ => algebraMap ℂ M0 (2 * Real.pi * Complex.I / 12) : ℕ → M0) : ZilberPinkModular.Z.Star M0) := rfl
  rw [e, gT, gZ, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
  refine hj.mono fun m hm => ?_
  show toM (tF (ζ m j)) = algebraMap ℂ M0 (2 * Real.pi * Complex.I / 12) * toM (ζ m j)
  rw [← toM_const, ← toM_mul (const_mem _) hm]
  congr 1
  funext s
  simp only [tF, Pi.mul_apply]
  ring

theorem gZ_of_sub_eq_const [IsDomain AnalyticOnUnitIntervalAlgebra] {n : ℕ} (ζ : ℕ → Fin n → OpenUnitInterval → ℂ) (i i0 : Fin n)
    (h : ∀ᶠ m in hyp, ζ m i ∈ AnalyticOnUnitIntervalAlgebra ∧ ζ m i0 ∈ AnalyticOnUnitIntervalAlgebra ∧ ∃ c : ℂ, ∀ s, ζ m i s - ζ m i0 s = c) :
    letI : Algebra (ZilberPinkModular.Z.Star ℂ) (ZilberPinkModular.Z.Star M0) := (starHom (algebraMap ℂ M0)).toAlgebra
    ∀ K : IntermediateField (ZilberPinkModular.Z.Star ℂ) (ZilberPinkModular.Z.Star M0), gZ ζ i0 ∈ K → gZ ζ i ∈ K := by
  letI : Algebra (ZilberPinkModular.Z.Star ℂ) (ZilberPinkModular.Z.Star M0) := (starHom (algebraMap ℂ M0)).toAlgebra
  intro K h0
  obtain ⟨cm, hcm⟩ := ev_pick (Q := fun m (c : ℂ) => ζ m i ∈ AnalyticOnUnitIntervalAlgebra ∧ ζ m i0 ∈ AnalyticOnUnitIntervalAlgebra ∧
    ∀ s, ζ m i s - ζ m i0 s = c) (h.mono fun m ⟨h1, h2, c, hc⟩ => ⟨c, h1, h2, hc⟩)
  have e : gZ ζ i = gZ ζ i0 + algebraMap (ZilberPinkModular.Z.Star ℂ) (ZilberPinkModular.Z.Star M0) ((cm : ℕ → ℂ) : ZilberPinkModular.Z.Star ℂ) := by
    show _ = _ + ((fun m => algebraMap ℂ M0 (cm m) : ℕ → M0) : ZilberPinkModular.Z.Star M0)
    rw [gZ, gZ, ← Filter.Germ.coe_add, Filter.Germ.coe_eq]
    refine hcm.mono fun m ⟨h1, h2, hc⟩ => ?_
    show toM (ζ m i) = toM (ζ m i0) + algebraMap ℂ M0 (cm m)
    rw [← toM_const, ← toM_add h2 (const_mem _), toM_inj h1 (AnalyticOnUnitIntervalAlgebra.add_mem h2 (const_mem _))]
    funext s
    simp only [Pi.add_apply]
    linear_combination hc s
  rw [e]
  exact K.add_mem h0 (K.algebraMap_mem _)

theorem gZ_of_moebius_relation [IsDomain AnalyticOnUnitIntervalAlgebra] {n : ℕ} (ζ : ℕ → Fin n → OpenUnitInterval → ℂ) (i k : Fin n)
    (h : ∀ᶠ m in hyp, ζ m i ∈ AnalyticOnUnitIntervalAlgebra ∧ ζ m k ∈ AnalyticOnUnitIntervalAlgebra ∧ (∀ s, 0 < (ζ m k s).im) ∧
      ∃ g : Matrix (Fin 2) (Fin 2) ℤ, 0 < g.det ∧
        ∀ s, (g 0 0 : ℂ) * ζ m i s + (g 0 1 : ℂ) = ζ m k s * ((g 1 0 : ℂ) * ζ m i s + (g 1 1 : ℂ))) :
    letI : Algebra (ZilberPinkModular.Z.Star ℂ) (ZilberPinkModular.Z.Star M0) := (starHom (algebraMap ℂ M0)).toAlgebra
    ∀ K : IntermediateField (ZilberPinkModular.Z.Star ℂ) (ZilberPinkModular.Z.Star M0), gZ ζ k ∈ K → gZ ζ i ∈ K := by
  letI : Algebra (ZilberPinkModular.Z.Star ℂ) (ZilberPinkModular.Z.Star M0) := (starHom (algebraMap ℂ M0)).toAlgebra
  intro K hk
  obtain ⟨gm, hgm⟩ := ev_pick (Q := fun m (g : Matrix (Fin 2) (Fin 2) ℤ) => ζ m i ∈ AnalyticOnUnitIntervalAlgebra ∧
    ζ m k ∈ AnalyticOnUnitIntervalAlgebra ∧ (∀ s, 0 < (ζ m k s).im) ∧ 0 < g.det ∧
      ∀ s, (g 0 0 : ℂ) * ζ m i s + (g 0 1 : ℂ) = ζ m k s * ((g 1 0 : ℂ) * ζ m i s + (g 1 1 : ℂ)))
    (h.mono fun m ⟨h1, h2, h3, g, h4, h5⟩ => ⟨g, h1, h2, h3, h4, h5⟩)
  have hcst : ∀ u : ℕ → ℂ, algebraMap (ZilberPinkModular.Z.Star ℂ) (ZilberPinkModular.Z.Star M0) ((u : ℕ → ℂ) : ZilberPinkModular.Z.Star ℂ) =
      ((fun m => algebraMap ℂ M0 (u m) : ℕ → M0) : ZilberPinkModular.Z.Star M0) := fun u => rfl
  have hden : algebraMap (ZilberPinkModular.Z.Star ℂ) (ZilberPinkModular.Z.Star M0) ((fun m => (gm m 0 0 : ℂ) : ℕ → ℂ) : ZilberPinkModular.Z.Star ℂ) -
      algebraMap (ZilberPinkModular.Z.Star ℂ) (ZilberPinkModular.Z.Star M0) ((fun m => (gm m 1 0 : ℂ) : ℕ → ℂ) : ZilberPinkModular.Z.Star ℂ) * gZ ζ k ≠ 0 := by
    rw [hcst, hcst, gZ, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_sub]
    intro h0
    rw [germ_eq_zero] at h0
    obtain ⟨m, hm0, hm⟩ := (h0.and hgm).exists
    obtain ⟨-, hk', him, hdet, -⟩ := hm
    have hw : algebraMap ℂ AnalyticOnUnitIntervalAlgebra (gm m 0 0 : ℂ) - algebraMap ℂ AnalyticOnUnitIntervalAlgebra (gm m 1 0 : ℂ) *
        (⟨ζ m k, hk'⟩ : AnalyticOnUnitIntervalAlgebra) ≠ 0 := by
      intro hw0
      have h1 := congrArg (fun w : AnalyticOnUnitIntervalAlgebra => (w : OpenUnitInterval → ℂ) ⟨1 / 2, by norm_num, by norm_num⟩) hw0
      have h2 : (gm m 0 0 : ℂ) - (gm m 1 0 : ℂ) * ζ m k ⟨1 / 2, by norm_num, by norm_num⟩ = 0 := h1
      exact lin_ne (him _) (first_col_ne_zero_of_det_pos hdet) (by push_cast; linear_combination h2)
    apply hw
    apply IsFractionRing.injective AnalyticOnUnitIntervalAlgebra M0
    rw [map_zero, map_sub, map_mul, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, ← toM_eq_algebraMap hk']
    exact hm0
  have hnum : gZ ζ i * (algebraMap (ZilberPinkModular.Z.Star ℂ) (ZilberPinkModular.Z.Star M0) ((fun m => (gm m 0 0 : ℂ) : ℕ → ℂ) : ZilberPinkModular.Z.Star ℂ) -
      algebraMap (ZilberPinkModular.Z.Star ℂ) (ZilberPinkModular.Z.Star M0) ((fun m => (gm m 1 0 : ℂ) : ℕ → ℂ) : ZilberPinkModular.Z.Star ℂ) * gZ ζ k) =
      algebraMap (ZilberPinkModular.Z.Star ℂ) (ZilberPinkModular.Z.Star M0) ((fun m => (gm m 1 1 : ℂ) : ℕ → ℂ) : ZilberPinkModular.Z.Star ℂ) * gZ ζ k -
      algebraMap (ZilberPinkModular.Z.Star ℂ) (ZilberPinkModular.Z.Star M0) ((fun m => (gm m 0 1 : ℂ) : ℕ → ℂ) : ZilberPinkModular.Z.Star ℂ) := by
    rw [hcst, hcst, hcst, hcst, gZ, gZ, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_sub,
      ← Filter.Germ.coe_mul, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_sub, Filter.Germ.coe_eq]
    refine hgm.mono fun m hm => ?_
    obtain ⟨hi, hk', -, -, hrel⟩ := hm
    have hA : (⟨ζ m i, hi⟩ : AnalyticOnUnitIntervalAlgebra) * (algebraMap ℂ AnalyticOnUnitIntervalAlgebra (gm m 0 0 : ℂ) -
        algebraMap ℂ AnalyticOnUnitIntervalAlgebra (gm m 1 0 : ℂ) * (⟨ζ m k, hk'⟩ : AnalyticOnUnitIntervalAlgebra)) =
        algebraMap ℂ AnalyticOnUnitIntervalAlgebra (gm m 1 1 : ℂ) * (⟨ζ m k, hk'⟩ : AnalyticOnUnitIntervalAlgebra) - algebraMap ℂ AnalyticOnUnitIntervalAlgebra (gm m 0 1 : ℂ) := by
      apply Subtype.ext
      funext s
      show ζ m i s * ((gm m 0 0 : ℂ) - (gm m 1 0 : ℂ) * ζ m k s) =
        (gm m 1 1 : ℂ) * ζ m k s - (gm m 0 1 : ℂ)
      linear_combination hrel s
    have hB := congrArg (algebraMap AnalyticOnUnitIntervalAlgebra M0) hA
    simp only [map_mul, map_sub, ← IsScalarTower.algebraMap_apply] at hB
    show toM (ζ m i) * (algebraMap ℂ M0 _ - algebraMap ℂ M0 _ * toM (ζ m k)) =
      algebraMap ℂ M0 _ * toM (ζ m k) - algebraMap ℂ M0 _
    rw [toM_eq_algebraMap hi, toM_eq_algebraMap hk']
    exact hB
  rw [(eq_div_iff hden).2 hnum]
  exact K.div_mem (K.sub_mem (K.mul_mem (K.algebraMap_mem _) hk) (K.algebraMap_mem _))
    (K.sub_mem (K.algebraMap_mem _) (K.mul_mem (K.algebraMap_mem _) hk))

def ArcDataAt {n : ℕ} (K0 : IntermediateField ℚ ℂ) (T Cm : Finset (Fin n)) (a : Fin n → Fin n)
    (Gs : Finset (MvPolynomial (Fin n) K0)) (xm : Fin n → ℂ)
    (J T1 I : Finset (Fin n)) (b : Fin n → Fin n) (J' : Finset (Fin n)) (x0 : Fin n → ℂ)
    (ζ : Fin n → OpenUnitInterval → ℂ) : Prop :=
  Shape T Cm a xm ∧
  Disjoint T1 J ∧ I ⊆ T1 ∧ I.Nonempty ∧ T1.card + ((J \ Cm).image a).card ≤ I.card + T.card ∧
  (∀ i, i ∉ J → b i ∈ T1 ∧ ∃ N : ℕ, ModRel N (x0 i) (x0 (b i))) ∧
  (∀ G : MvPolynomial (Fin n) K0, MvPolynomial.aeval x0 G = 0 → MvPolynomial.aeval xm G = 0) ∧
  x0 ∈ ZilberPinkModular.ZeroSet (mapPolysToComplex Gs) ∧
  (∀ (N : ℕ) (i k : Fin n), ModRel N (x0 i) (x0 k) → ModRel N (xm i) (xm k)) ∧
  (∀ i, ζ i ∈ AnalyticOnUnitIntervalAlgebra) ∧ (∀ i s, 0 < (ζ i s).im) ∧
  (∀ G : MvPolynomial (Fin n) K0,
    (∀ s, MvPolynomial.aeval (fun i => ZilberPinkModular.modularJComplex (ζ i s)) G = 0) ↔ MvPolynomial.aeval x0 G = 0) ∧
  (∀ i ∈ I, ∃ s s' : OpenUnitInterval, ζ i s ≠ ζ i s') ∧
  (∀ i ∈ I, ∀ i' ∈ I, ∃ c : ℂ, ∀ s, ζ i s - ζ i' s = c) ∧
  (∀ (N : ℕ) (i k : Fin n), ModRel N (x0 i) (x0 k) →
    ∀ s, ModRel N (ZilberPinkModular.modularJComplex (ζ i s)) (ZilberPinkModular.modularJComplex (ζ k s))) ∧
  (∀ (N : ℕ) (i k : Fin n), (∀ s, ModRel N (ZilberPinkModular.modularJComplex (ζ i s)) (ZilberPinkModular.modularJComplex (ζ k s))) →
    ModRel N (x0 i) (x0 k)) ∧
  (∀ i ∈ J, ∀ s, ZilberPinkModular.modularJComplex (ζ i s) = xm i) ∧
  (∀ i, i ∈ J' ↔ i ∈ J ∨ ∀ s s' : OpenUnitInterval, ζ i s = ζ i s')


theorem exists_arcDataAt (hT2 : T2) {n : ℕ} (K0 : IntermediateField ℚ ℂ) (T Cm : Finset (Fin n))
    (a : Fin n → Fin n) (Gs : Finset (MvPolynomial (Fin n) K0)) (xm : Fin n → ℂ)
    (z : ℝ → Fin n → ℂ) (hS : Shape T Cm a xm) (h3 : K3Out K0 T Cm a (mapPolysToComplex Gs) z xm) :
    ∃ (J T1 I : Finset (Fin n)) (b : Fin n → Fin n) (J' : Finset (Fin n)) (x0 : Fin n → ℂ)
      (ζ : Fin n → OpenUnitInterval → ℂ), ArcDataAt K0 T Cm a Gs xm J T1 I b J' x0 ζ := by
  classical
  haveI : Nonempty OpenUnitInterval := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  obtain ⟨J, T1, I, x0, -, -, hT1J, hrel, -, hIT, hIne, hcard, hx0Z, hx0J, hind, halg, hF⟩ := h3
  have hsub : ∀ y, y ∈ ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ∪ (K0 : Set ℂ) ∪
      xm '' (J : Set (Fin n)) → y ∈ algebraicCoordAdjoinField K0 xm J :=
    fun y hy => IntermediateField.subset_adjoin ℚ _ hy
  have hQb : algebraicClosure ℚ ℂ ≤ algebraicCoordAdjoinField K0 xm J := fun y hy => hsub y (Or.inl (Or.inl hy))
  have hK0 : K0 ≤ algebraicCoordAdjoinField K0 xm J := fun y hy => hsub y (Or.inl (Or.inr hy))
  have hxJ : ∀ i ∈ J, xm i ∈ algebraicCoordAdjoinField K0 xm J := fun i hi => hsub _ (Or.inr ⟨i, hi, rfl⟩)
  obtain ⟨ζ, hζA, hζi, hζF, hζnc, hζdiff⟩ := hT2 (↥(algebraicCoordAdjoinField K0 xm J)) n x0 I hIne hind halg
  let ι0 : K0 →+* algebraicCoordAdjoinField K0 xm J := (IntermediateField.inclusion hK0).toRingHom
  have hmap : ∀ (v : Fin n → ℂ) (G : MvPolynomial (Fin n) K0),
      MvPolynomial.aeval v (MvPolynomial.map ι0 G) = MvPolynomial.aeval v G := by
    intro v G
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rfl
  choose b hb using hrel
  let b' : Fin n → Fin n := fun i => if h : i ∉ J then b i h else i
  refine ⟨J, T1, I, b', J ∪ Finset.univ.filter (fun i => ∀ s s' : OpenUnitInterval, ζ i s = ζ i s'), x0, ζ,
    hS, hT1J, hIT, hIne, hcard, ?_, ?_, hx0Z, ?_, hζA, hζi, ?_, hζnc, hζdiff, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hbi, N, -, hN⟩ := hb i hi
    have e : b' i = b i hi := dif_pos hi
    rw [e]
    exact ⟨hbi, N, hN⟩
  · intro G hG
    rw [← hmap xm G]
    exact hF _ (by rw [hmap]; exact hG)
  · intro N i k hN
    exact modRel_of_specialization ZilberPinkModularCurves.C.C3_holds hQb (ι := Unit) (fun _ => x0) xm
      (fun F hF0 => hF F (hF0 ())) N i k (fun _ => hN)
  · intro G
    rw [← hmap x0 G]
    simp only [← hmap _ G]
    exact hζF _
  · intro N i k hN s
    exact modRel_of_specialization ZilberPinkModularCurves.C.C3_holds hQb (ι := Unit) (fun _ => x0)
      (fun i => ZilberPinkModular.modularJComplex (ζ i s)) (fun F hF0 => (hζF F).2 (hF0 ()) s) N i k (fun _ => hN)
  · intro N i k hN
    exact modRel_of_specialization ZilberPinkModularCurves.C.C3_holds hQb (ι := OpenUnitInterval) (fun s i => ZilberPinkModular.modularJComplex (ζ i s)) x0
      (fun F hF0 => (hζF F).1 hF0) N i k hN
  · intro i hi s
    let F : MvPolynomial (Fin n) (algebraicCoordAdjoinField K0 xm J) :=
      MvPolynomial.X i - MvPolynomial.C (⟨xm i, hxJ i hi⟩ : algebraicCoordAdjoinField K0 xm J)
    have hc : algebraMap (algebraicCoordAdjoinField K0 xm J) ℂ ⟨xm i, hxJ i hi⟩ = xm i := rfl
    have h0 : MvPolynomial.aeval x0 F = 0 := by
      simp only [F, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hc, hx0J i hi, sub_self]
    have h1 := (hζF F).2 h0 s
    simp only [F, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hc] at h1
    exact sub_eq_zero.1 h1
  · intro i
    simp

theorem aeval_zero_of_span {n : ℕ} {K0 : IntermediateField ℚ ℂ}
    (Gs : Finset (MvPolynomial (Fin n) K0)) (y : Fin n → ℂ) (hy : y ∈ ZilberPinkModular.ZeroSet (mapPolysToComplex Gs))
    (G : MvPolynomial (Fin n) K0) (hG : G ∈ Ideal.span (Gs : Set (MvPolynomial (Fin n) K0))) :
    MvPolynomial.aeval y G = 0 := by
  have hle : Ideal.span (Gs : Set (MvPolynomial (Fin n) K0)) ≤
      RingHom.ker (MvPolynomial.aeval y).toRingHom := by
    rw [Ideal.span_le]
    intro G' hG'
    rw [SetLike.mem_coe, RingHom.mem_ker]
    have hmem : MvPolynomial.map (algebraMap K0 ℂ) G' ∈ mapPolysToComplex Gs := by
      unfold mapPolysToComplex
      convert Finset.mem_image_of_mem (MvPolynomial.map (algebraMap K0 ℂ)) hG'
    have h1 := hy _ hmem
    rw [MvPolynomial.eval_map] at h1
    exact h1
  exact hle hG

theorem rk_const_bound {K C F : Type} [Field K] [Field C] [Field F] [Algebra K C] [Algebra C F]
    [Algebra K F] [IsScalarTower K C F] (A B : Set F) (hB : B ⊆ Set.range (algebraMap C F)) :
    ZilberPinkModular.rk C A + ZilberPinkModular.rk K B ≤ ZilberPinkModular.rk K (A ∪ B) := by
  rw [ZilberPinkModular.S.R1Rank.R1c_holds K F A B, add_comm]
  gcongr
  let f : C →+* F := algebraMap C F
  let S : IntermediateField K F :=
    { f.fieldRange with
      algebraMap_mem' := fun k => (RingHom.mem_fieldRange).2
        ⟨algebraMap K C k, (IsScalarTower.algebraMap_apply K C F k).symm⟩ }
  have hle : IntermediateField.adjoin K B ≤ S := IntermediateField.adjoin_le_iff.2 (fun y hy => by
    obtain ⟨c, rfl⟩ := hB hy
    exact (RingHom.mem_fieldRange).2 ⟨c, rfl⟩)
  let e : C ≃+* f.fieldRange := f.rangeRestrictFieldEquiv
  let ψ0 : IntermediateField.adjoin K B →+* f.fieldRange :=
    { toFun := fun l => ⟨(l : F), hle l.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra (IntermediateField.adjoin K B) C := (e.symm.toRingHom.comp ψ0).toAlgebra
  haveI : IsScalarTower (IntermediateField.adjoin K B) C F :=
    IsScalarTower.of_algebraMap_eq (fun l => by
      show (l : F) = f (e.symm ⟨(l : F), hle l.2⟩)
      have h1 := congrArg Subtype.val (e.apply_symm_apply ⟨(l : F), hle l.2⟩)
      exact h1.symm)
  exact ZilberPinkModular.S.R1Rank.R1d_holds (IntermediateField.adjoin K B) C F A

theorem per_m_iff (h4 : R4) {n : ℕ} {K0 : IntermediateField ℚ ℂ} (ζ : Fin n → OpenUnitInterval → ℂ)
    (hA : ∀ i, ζ i ∈ AnalyticOnUnitIntervalAlgebra) (hIm : ∀ i s, 0 < (ζ i s).im) (G : MvPolynomial (Fin n) K0) :
    MvPolynomial.eval₂ (algebraMap ℂ M0) (fun i => toM (fun s => ZilberPinkModular.modularJComplex (ζ i s)))
        (MvPolynomial.map (algebraMap K0 ℂ) G) = 0 ↔
      ∀ s, MvPolynomial.aeval (fun i => ZilberPinkModular.modularJComplex (ζ i s)) G = 0 := by
  obtain ⟨hmem, heq⟩ : (fun s => MvPolynomial.eval (fun j => ZilberPinkModular.modularJComplex (ζ j s))
      (MvPolynomial.map (algebraMap K0 ℂ) G)) ∈ AnalyticOnUnitIntervalAlgebra ∧
      MvPolynomial.eval₂ (algebraMap ℂ M0) (fun i => toM (fun s => ZilberPinkModular.modularJComplex (ζ i s)))
        (MvPolynomial.map (algebraMap K0 ℂ) G) =
        toM (fun s => MvPolynomial.eval (fun j => ZilberPinkModular.modularJComplex (ζ j s))
          (MvPolynomial.map (algebraMap K0 ℂ) G)) :=
    eval_mem_and_eval2_toM_eq _ (fun i s => ZilberPinkModular.modularJComplex (ζ i s)) (fun i => modularJComplex_comp_mem_analyticAlgebra h4 (hA i) (hIm i))
  rw [heq, toM_eq_zero hmem]
  constructor
  · intro h s
    have h1 := congrFun h s
    simpa [MvPolynomial.eval_map, MvPolynomial.aeval_def] using h1
  · intro h
    funext s
    simpa [MvPolynomial.eval_map, MvPolynomial.aeval_def] using h s

theorem rk_img_le {C F : Type} [Field C] [Field F] [Algebra C F] {n : ℕ} (f : Fin n → F)
    (S : Finset (Fin n)) : ZilberPinkModular.rk C (f '' ↑S) ≤ S.card :=
  (rk_le_card _).trans ((Set.encard_image_le _ _).trans (Set.encard_coe_eq_coe_finsetCard S).le)

theorem K4_of (h2b : R2b) (h2c : R2c) (h2e : R2e) (h2f : R2f) (h3a : R3a) (h3b : R3b)
    (h3c : R3c) (h4 : R4) (hT1 : T1) (hT2 : T2) : K4 := by
  classical
  intro hASj n hcore K0 hK0 x r hx T Cm a Gs hTr hGs hdata
  haveI : IsDomain AnalyticOnUnitIntervalAlgebra := h3a
  letI iC : Algebra (ZilberPinkModular.Z.Star ℂ) (ZilberPinkModular.Z.Star M0) := (starHom (algebraMap ℂ M0)).toAlgebra
  letI iK : Algebra K0 (ZilberPinkModular.Z.Star ℂ) := (constC.comp (algebraMap K0 ℂ)).toAlgebra
  letI iKM : Algebra K0 (ZilberPinkModular.Z.Star M0) :=
    ((starHom (algebraMap ℂ M0)).comp (constC.comp (algebraMap K0 ℂ))).toAlgebra
  haveI iT : @IsScalarTower K0 (ZilberPinkModular.Z.Star ℂ) (ZilberPinkModular.Z.Star M0) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hev : ∀ᶠ m in hyp, ∃ d : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) ×
      (Fin n → Fin n) × Finset (Fin n), ∃ (x0 : Fin n → ℂ) (ζ : Fin n → OpenUnitInterval → ℂ),
        ArcDataAt K0 T Cm a Gs (x m) d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 x0 ζ := by
    refine hdata.mono fun m hm => ?_
    obtain ⟨hS, g, z, -, -, h3⟩ := hm
    obtain ⟨J, T1, I, b, J', x0, ζ, h⟩ := exists_arcDataAt hT2 K0 T Cm a Gs (x m) z hS h3
    exact ⟨(J, T1, I, b, J'), x0, ζ, h⟩
  haveI : Nonempty (Finset (Fin n) × Finset (Fin n) × Finset (Fin n) × (Fin n → Fin n) ×
      Finset (Fin n)) := ⟨(∅, ∅, ∅, id, ∅)⟩
  obtain ⟨⟨J, T1, I, b, J'⟩, hev2⟩ := ev_fix h2f hev
  obtain ⟨xz, hxz⟩ := ev_pick (β := (Fin n → ℂ) × (Fin n → OpenUnitInterval → ℂ))
    (Q := fun m p => ArcDataAt K0 T Cm a Gs (x m) J T1 I b J' p.1 p.2)
    (hev2.mono fun m ⟨x0, ζ, h⟩ => ⟨(x0, ζ), h⟩)
  let x0 : ℕ → Fin n → ℂ := fun m => (xz m).1
  let ζ : ℕ → Fin n → OpenUnitInterval → ℂ := fun m => (xz m).2
  have hP : ∀ᶠ m in hyp, ArcDataAt K0 T Cm a Gs (x m) J T1 I b J' (x0 m) (ζ m) := hxz
  obtain ⟨m0, hm0⟩ := hP.exists
  obtain ⟨-, hT1J, hIT, hIne, hcard, hbm, -, -, -, -, -, -, hncm, -, -, -, -, hJ'm⟩ := hm0
  have hbT1 : ∀ i, i ∉ J → b i ∈ T1 := fun i hi => (hbm i hi).1
  have hJJ' : ∀ i ∈ J, i ∈ J' := fun i hi => (hJ'm i).2 (Or.inl hi)
  have hIJ' : ∀ i ∈ I, i ∉ J' := by
    intro i hi hJ
    rcases (hJ'm i).1 hJ with h | h
    · exact Finset.disjoint_left.1 hT1J (hIT hi) h
    · obtain ⟨s, s', hss⟩ := hncm i hi
      exact hss (h s s')
  have hmob : ∀ i, i ∉ J → ∀ᶠ m in hyp, ζ m i ∈ AnalyticOnUnitIntervalAlgebra ∧ ζ m (b i) ∈ AnalyticOnUnitIntervalAlgebra ∧
      (∀ s, 0 < (ζ m i s).im) ∧ (∀ s, 0 < (ζ m (b i) s).im) ∧
      ∃ g : Matrix (Fin 2) (Fin 2) ℤ, 0 < g.det ∧ ∀ s, (g 0 0 : ℂ) * ζ m i s + (g 0 1 : ℂ) =
        ζ m (b i) s * ((g 1 0 : ℂ) * ζ m i s + (g 1 1 : ℂ)) := by
    intro i hi
    refine hP.mono fun m hm => ?_
    obtain ⟨-, -, -, -, -, hb6, -, -, -, hA, hIm, -, -, -, hfwd, -, -, -⟩ := hm
    obtain ⟨-, N, hN⟩ := hb6 i hi
    exact ⟨hA i, hA (b i), hIm i, hIm (b i), exists_integral_moebius_relation h3b ZilberPinkModularCurves.J.matrixOfModularRel_holds (hA i) (hA (b i))
      (hIm i) (hIm (b i)) N (hfwd N i (b i) hN)⟩
  have hbJ' : ∀ i, i ∉ J → (i ∈ J' ↔ b i ∈ J') := by
    intro i hi
    obtain ⟨m, hm, hmb⟩ := (hP.and (hmob i hi)).exists
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hJ'⟩ := hm
    obtain ⟨-, -, hIi, hIk, g, hdet, hrel⟩ := hmb
    have hbi : b i ∉ J := Finset.disjoint_left.1 hT1J (hbT1 i hi)
    rw [hJ', hJ']
    simp only [hi, hbi, false_or]
    exact const_iff_const_of_moebius_relation hIi hIk g hdet hrel
  obtain ⟨i0, hi0⟩ := hIne
  let U : Finset (Fin n) := J'ᶜ
  have hU : ∀ i, i ∈ U ↔ i ∉ J' := fun i => Finset.mem_compl
  have hUne : U.Nonempty := ⟨i0, (hU i0).2 (hIJ' i0 hi0)⟩
  have hgU : ∀ᶠ m in hyp, ∀ i ∈ U, ζ m i ∈ AnalyticOnUnitIntervalAlgebra ∧ (∀ s, 0 < (ζ m i s).im) ∧
      ∃ s s', ζ m i s ≠ ζ m i s' := by
    refine hP.mono fun m hm i hi => ?_
    obtain ⟨-, -, -, -, -, -, -, -, -, hA, hIm, -, -, -, -, -, -, hJ'⟩ := hm
    refine ⟨hA i, hIm i, ?_⟩
    by_contra hc
    push Not at hc
    exact (hU i).1 hi ((hJ' i).2 (Or.inr hc))
  rcases ax_schanuel_j_step hASj h2b h2c h2e h2f h3c h4 hT1 U hUne ζ hgU with h1 | ⟨i, -, k, -, hik, N, hN⟩
  swap
  · exfalso
    obtain ⟨m, ⟨hm, hNm⟩, hnot⟩ := ((hP.and hN).and (hx.2 N i k (Or.inl hik))).exists
    obtain ⟨-, -, -, -, -, -, -, -, h5, -, -, -, -, -, -, hback, -, -⟩ := hm
    exact hnot (h5 N i k (hback N i k hNm))

  let B : Finset (Fin n) := insert i0 (T1 \ (J' ∪ I))
  have hZmem1 : ∀ i ∈ T1, i ∉ J' →
      gZ ζ i ∈ IntermediateField.adjoin (ZilberPinkModular.Z.Star ℂ) (gZ ζ '' ↑B) := by
    intro i hi hiJ'
    by_cases hiI : i ∈ I
    · refine gZ_of_sub_eq_const ζ i i0 (hP.mono fun m hm => ?_) _
        (IntermediateField.subset_adjoin _ _ ⟨i0, Finset.mem_insert_self _ _, rfl⟩)
      obtain ⟨-, -, -, -, -, -, -, -, -, hA, -, -, -, hdiff, -, -, -, -⟩ := hm
      exact ⟨hA i, hA i0, hdiff i hiI i0 hi0⟩
    · exact IntermediateField.subset_adjoin _ _
        ⟨i, Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hi, by simp [hiJ', hiI]⟩), rfl⟩
  have hZmem : ∀ i ∈ U, gZ ζ i ∈ IntermediateField.adjoin (ZilberPinkModular.Z.Star ℂ) (gZ ζ '' ↑B) := by
    intro i hiU
    have hiJ' := (hU i).1 hiU
    by_cases hiT : i ∈ T1
    · exact hZmem1 i hiT hiJ'
    · have hiJ : i ∉ J := fun h => hiJ' (hJJ' i h)
      have hk := hZmem1 (b i) (hbT1 i hiJ) (fun h => hiJ' ((hbJ' i hiJ).2 h))
      exact gZ_of_moebius_relation ζ i (b i) ((hmob i hiJ).mono fun m hm =>
        ⟨hm.1, hm.2.1, hm.2.2.2.1, hm.2.2.2.2⟩) _ hk
  have hrkT : ZilberPinkModular.rk (ZilberPinkModular.Z.Star ℂ) (gT ζ '' ↑U) ≤ B.card := by
    refine (rk_le_of_sub_adjoin (gT ζ '' ↑U) (gZ ζ '' ↑B) ?_).trans
      ((Set.encard_image_le (gZ ζ) (↑B : Set (Fin n))).trans
        (Set.encard_coe_eq_coe_finsetCard B).le)
    rintro y ⟨i, hi, rfl⟩
    rw [gT_eq_const_mul_gZ ζ i (hP.mono fun m hm => hm.2.2.2.2.2.2.2.2.2.1 i)]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (hZmem i hi)
  have hX0 : ∀ G : MvPolynomial (Fin n) K0, MvPolynomial.aeval (xStar x) G = 0 ↔
      ∀ᶠ m in hyp, MvPolynomial.aeval (x m) G = 0 := by
    intro G
    rw [MvPolynomial.aeval_def, show algebraMap K0 (ZilberPinkModular.Z.Star ℂ) = constC.comp (algebraMap K0 ℂ) from rfl,
      ← MvPolynomial.eval₂_map, show xStar x = fun j => ((fun m => x m j : ℕ → ℂ) : ZilberPinkModular.Z.Star ℂ) from rfl,
      germ_eval₂ _ (RingHom.id ℂ) constC (fun _ => rfl) x, germ_eq_zero]
    simp only [MvPolynomial.eval₂_map, RingHom.id_comp, MvPolynomial.aeval_def]
  have hY0 : ∀ G : MvPolynomial (Fin n) K0, MvPolynomial.aeval (arcSequenceClass ζ) G = 0 ↔
      ∀ᶠ m in hyp, MvPolynomial.aeval (x0 m) G = 0 := by
    intro G
    rw [MvPolynomial.aeval_def, show algebraMap K0 (ZilberPinkModular.Z.Star M0) =
        ((starHom (algebraMap ℂ M0)).comp constC).comp (algebraMap K0 ℂ) from rfl,
      ← MvPolynomial.eval₂_map, show arcSequenceClass ζ = fun i =>
        ((fun m => toM (fun s => ZilberPinkModular.modularJComplex (ζ m i s)) : ℕ → M0) : ZilberPinkModular.Z.Star M0) from rfl,
      germ_eval₂ _ (algebraMap ℂ M0) ((starHom (algebraMap ℂ M0)).comp constC) (fun _ => rfl),
      germ_eq_zero]
    constructor
    · intro h
      refine (h.and hP).mono fun m hm => ?_
      obtain ⟨hm, hPm⟩ := hm
      obtain ⟨-, -, -, -, -, -, -, -, -, hA, hIm, hF12, -, -, -, -, -, -⟩ := hPm
      exact (hF12 G).1 ((per_m_iff h4 (ζ m) hA hIm G).1 hm)
    · intro h
      refine (h.and hP).mono fun m hm => ?_
      obtain ⟨hm, hPm⟩ := hm
      obtain ⟨-, -, -, -, -, -, -, -, -, hA, hIm, hF12, -, -, -, -, -, -⟩ := hPm
      exact (per_m_iff h4 (ζ m) hA hIm G).2 ((hF12 G).2 hm)
  have hid : ∀ G : MvPolynomial (Fin n) K0, MvPolynomial.aeval (arcSequenceClass ζ) G = 0 ↔
      MvPolynomial.aeval (xStar x) G = 0 := by
    intro G
    rw [hY0, hX0]
    constructor
    · intro h
      exact (h.and hP).mono fun m hm => hm.2.2.2.2.2.2.2.1 G hm.1
    · intro h
      have hG : G ∈ Ideal.span (Gs : Set (MvPolynomial (Fin n) K0)) := (hGs G).1 h
      exact hP.mono fun m hm => aeval_zero_of_span Gs (x0 m) hm.2.2.2.2.2.2.2.1 G hG
  have hR1e := ZilberPinkModular.S.R1Rank.R1e_holds K0 (ZilberPinkModular.Z.Star M0) (ZilberPinkModular.Z.Star ℂ) (Fin n) (arcSequenceClass ζ) (xStar x) hid
  have hB : arcSequenceClass ζ '' ↑J' ⊆ Set.range (algebraMap (ZilberPinkModular.Z.Star ℂ) (ZilberPinkModular.Z.Star M0)) := by
    rintro y ⟨i, hi, rfl⟩
    refine ⟨((fun m => ZilberPinkModular.modularJComplex (ζ m i ⟨1 / 2, by norm_num, by norm_num⟩) : ℕ → ℂ) : ZilberPinkModular.Z.Star ℂ), ?_⟩
    show ((fun m => algebraMap ℂ M0 (ZilberPinkModular.modularJComplex (ζ m i ⟨1 / 2, by norm_num, by norm_num⟩)) :
      ℕ → M0) : ZilberPinkModular.Z.Star M0) = arcSequenceClass ζ i
    rw [arcSequenceClass, Filter.Germ.coe_eq]
    refine hP.mono fun m hm => ?_
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hJx, hJ'⟩ := hm
    have hconst : (fun s => ZilberPinkModular.modularJComplex (ζ m i s)) =
        fun _ => ZilberPinkModular.modularJComplex (ζ m i ⟨1 / 2, by norm_num, by norm_num⟩) := by
      funext s
      rcases (hJ' i).1 hi with hJ | hc
      · rw [hJx i hJ s, hJx i hJ]
      · rw [hc s]
    show algebraMap ℂ M0 _ = toM _
    rw [hconst, toM_const]
  have hunion : arcSequenceClass ζ '' ↑U ∪ arcSequenceClass ζ '' ↑J' = arcSequenceClass ζ '' Set.univ := by
    rw [← Set.image_union]
    congr 1
    ext i
    by_cases h : i ∈ J' <;> simp [U]
  have hrkY := rk_const_bound (K := K0) (C := ZilberPinkModular.Z.Star ℂ) (F := ZilberPinkModular.Z.Star M0) (arcSequenceClass ζ '' ↑U) (arcSequenceClass ζ '' ↑J') hB
  rw [hunion] at hrkY

  let e := J'.orderEmbOfFin rfl
  let x' : ℕ → Fin J'.card → ℂ := fun m i => x m (e i)
  have hlt : J'.card < n := by
    have h1 : J' ≠ Finset.univ := fun h => hIJ' i0 hi0 (h ▸ Finset.mem_univ i0)
    simpa using (Finset.card_lt_iff_ne_univ J').2 h1
  have hpre : ∀ j ∈ J', ∃ j' : Fin J'.card, e j' = j := fun j hj => by
    have h1 : j ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hj
    exact h1
  have hCH : CoreHyp K0 x' (((J \ Cm).image a).card + (T1 ∩ J').card) 0 := by
    unfold CoreHyp
    refine ⟨hP.mono fun m hm => ⟨?_, by simp⟩, fun N i' k' h => hx.2 N (e i') (e k') ?_⟩
    · obtain ⟨hS, -, -, -, -, hb6, -, -, h5, -, -, -, -, -, -, -, -, -⟩ := hm
      let Tf : Finset (Fin n) := ((J \ Cm).image a).image
        (fun k => if h : ∃ i ∈ J \ Cm, a i = k then h.choose else k) ∪ (T1 ∩ J')
      show ∃ T'' : Finset (Fin J'.card), T''.card ≤ _ ∧ ∀ i, _
      refine ⟨Finset.univ.filter (fun i' => e i' ∈ Tf), ?_, fun i' => ?_⟩
      · calc (Finset.univ.filter (fun i' => e i' ∈ Tf)).card ≤ Tf.card :=
              Finset.card_le_card_of_injOn e (by intro i' hi'; exact (Finset.mem_filter.1 hi').2)
                e.injective.injOn
          _ ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
      · have hiJ' : e i' ∈ J' := Finset.orderEmbOfFin_mem J' rfl i'
        by_cases hiJ : e i' ∈ J
        · by_cases hiC : e i' ∈ Cm
          · left
            exact ⟨x m (e i'), (hS.1 (e i')).1 hiC, fun y hy => by
              rw [Set.mem_singleton_iff] at hy
              subst hy
              rfl⟩
          · right
            have hex : ∃ i ∈ J \ Cm, a i = a (e i') := ⟨e i', Finset.mem_sdiff.2 ⟨hiJ, hiC⟩, rfl⟩
            obtain ⟨hc1, hc2⟩ := hex.choose_spec
            obtain ⟨j'', hj''⟩ := hpre _ (hJJ' _ (Finset.mem_sdiff.1 hc1).1)
            refine ⟨j'', Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [hj'']
              apply Finset.mem_union_left
              rw [Finset.mem_image]
              exact ⟨a (e i'), Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨hiJ, hiC⟩), dif_pos hex⟩
            · obtain ⟨-, -, N1, hN1⟩ := hS.2.2.2 (e i') hiC
              obtain ⟨-, -, N2, hN2⟩ := hS.2.2.2 _ (Finset.mem_sdiff.1 hc1).2
              rw [hc2] at hN2
              obtain ⟨K, hK⟩ := ZilberPinkModularCurves.J.modularRelTrans_holds N2 N1 _ _ _ (ZilberPinkModularCurves.J.modularRelSymm_holds₂ _ _ _ hN2) hN1
              refine ⟨K, fun y hy => ?_⟩
              rw [Set.mem_singleton_iff] at hy
              subst hy
              show ModRel K (x m (e j'')) (x m (e i'))
              rw [hj'']
              exact hK
        · right
          have hbi := (hbJ' (e i') hiJ).1 hiJ'
          obtain ⟨j'', hj''⟩ := hpre _ hbi
          refine ⟨j'', Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [hj'']
            exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hbT1 _ hiJ, hbi⟩)
          · obtain ⟨-, N, hN⟩ := hb6 (e i') hiJ
            refine ⟨N, fun y hy => ?_⟩
            rw [Set.mem_singleton_iff] at hy
            subst hy
            show ModRel N (x m (e j'')) (x m (e i'))
            rw [hj'']
            exact ZilberPinkModularCurves.J.modularRelSymm_holds₂ _ _ _ (h5 N _ _ hN)
    · rcases h with h | h
      · exact Or.inl (e.injective.ne h)
      · exact Or.inr h
  have hcoreJ := hcore J'.card hlt K0 hK0 x' _ 0 hCH
  have hrange : Set.range (xStar x') = xStar x '' ↑J' := by
    rw [show xStar x' = xStar x ∘ e from rfl, Set.range_comp, Finset.range_orderEmbOfFin]
  have hv' : rkStar K0 (Set.range (xStar x')) = ZilberPinkModular.rk K0 (arcSequenceClass ζ '' ↑J') := by
    rw [hrange, hR1e]
    rfl
  have hv : rkStar K0 (Set.range (xStar x)) = ZilberPinkModular.rk K0 (arcSequenceClass ζ '' Set.univ) := by
    rw [← Set.image_univ, hR1e]
    rfl
  rw [hv]
  rw [hv'] at hcoreJ
  have hY1 : ZilberPinkModular.rk (ZilberPinkModular.Z.Star ℂ) (arcSequenceClass ζ '' ↑U) ≤ U.card := rk_img_le _ _
  have hY2 : ZilberPinkModular.rk K0 (arcSequenceClass ζ '' ↑J') ≤ J'.card := rk_img_le _ _
  have hY3 : ZilberPinkModular.rk K0 (arcSequenceClass ζ '' Set.univ) ≤ n := by
    rw [← Finset.coe_univ]
    exact (rk_img_le _ _).trans (by simp)
  have hUc : U.card = n - J'.card := by simp [U, Finset.card_compl]
  have hJle : J'.card ≤ n := by simpa using Finset.card_le_univ J'
  have hBc : B.card ≤ (T1 \ (J' ∪ I)).card + 1 := Finset.card_insert_le _ _
  have hsplit : (T1 \ (J' ∪ I)).card + (T1 ∩ (J' ∪ I)).card = T1.card :=
    Finset.card_sdiff_add_card_inter _ _
  have hdisj : Disjoint (T1 ∩ J') I :=
    Finset.disjoint_left.2 (fun i hi hiI => hIJ' i hiI (Finset.mem_inter.1 hi).2)
  have hsub : (T1 ∩ J') ∪ I ⊆ T1 ∩ (J' ∪ I) := by
    intro i hi
    rcases Finset.mem_union.1 hi with h | h
    · exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 h).1,
        Finset.mem_union_left _ (Finset.mem_inter.1 h).2⟩
    · exact Finset.mem_inter.2 ⟨hIT h, Finset.mem_union_right _ h⟩
  have hαI : (T1 ∩ J').card + I.card ≤ (T1 ∩ (J' ∪ I)).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  generalize ZilberPinkModular.rk (ZilberPinkModular.Z.Star ℂ) (gT ζ '' ↑U) = tR at h1 hrkT
  generalize ZilberPinkModular.rk (ZilberPinkModular.Z.Star ℂ) (arcSequenceClass ζ '' ↑U) = yR at h1 hrkY hY1
  generalize ZilberPinkModular.rk K0 (arcSequenceClass ζ '' ↑J') = vR' at hrkY hcoreJ hY2
  generalize ZilberPinkModular.rk K0 (arcSequenceClass ζ '' Set.univ) = vR at hrkY hY3 ⊢
  lift tR to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) hrkT
  lift yR to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) hY1
  lift vR' to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) hY2
  lift vR to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) hY3
  norm_cast at h1 hrkT hrkY hcoreJ ⊢
  omega

end

end ZilberPinkModular.Z.K4Core
