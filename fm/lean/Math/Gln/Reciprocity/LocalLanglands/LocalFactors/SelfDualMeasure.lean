import Gln.Reciprocity.LocalLanglands.LocalFactors.Propositions
import Gln.Reciprocity.LocalLanglands.GodementJacquet.Measure
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.AdditiveCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas

set_option autoImplicit false

open NumberField MeasureTheory

namespace LocalLanglandsTheory.LocalFactorsConductors
open WeilDeligneTheory (Pt psi nPsi GoodPsi)
open MainClauses.ArithmeticGeometry.Dict.StandardAdditiveCharacter (norm_le_iff norm_le_one psiAt_eq)
open GeneralLinearForms.RankinSelbergDefinitions (pv ev IsDif)

namespace SelfDualMeasureDifferent
variable {x : Pt} {ψ : AddChar x.K Circle}

theorem q_eq (x : Pt) : RamanujanSelberg.q x.v = x.q := congrArg Nat.cast (LocalCoefficients.wlf.weil.phi x).2.2.2.symm

theorem exists_norm (x : Pt) (n : ℤ) : ∃ u : x.K, ‖u‖ = RamanujanSelberg.q x.v ^ n := ⟨(SymplecticTransfer.unif x.v ^ (-n)).val, by rw [SymplecticTransfer.norm_unif_zpow, neg_neg]; rfl⟩

theorem ker (g : GoodPsi x ψ) (y : x.K) : (∀ z, ‖z‖ ≤ 1 → complexChar x ψ (z * y) = 1) ↔ ‖y‖ ≤ RamanujanSelberg.q x.v ^ nPsi x ψ := by
  have h := WeilDeligneTheory.F.trivial_iff_le_conductor x g
  refine ⟨fun hy => ?_, fun hy z hz => Circle.coe_eq_one.2 ((h _).2 le_rfl _ ((norm_le_iff _ _).1 ((norm_mul _ _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) hz).trans hy))))⟩
  rcases eq_or_ne y 0 with rfl | ne
  · exact norm_zero.trans_le (zpow_pos (SymplecticTransfer.residueCard_pos₃ x.v) _).le
  · obtain ⟨m, hm⟩ := SymplecticTransfer.exists_norm_zpow (v := x.v) ne
    refine hm.trans_le ((zpow_le_zpow_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ x.v)).2 ((h m).1 fun z hz => ?_))
    have := hy (z / y) (by rw [norm_div]; exact div_le_one_of_le₀ (((norm_le_iff z m).2 hz).trans hm.ge) (norm_nonneg _))
    rw [div_mul_cancel₀ _ ne] at this
    exact Circle.coe_eq_one.1 this

theorem eq_sd (g : GoodPsi x ψ) {μ : Measure x.K} {δ : x.Kˣ} (s : WeightedShifting.IsSelfDual μ (complexChar x ψ) δ) : μ = WeilDeligneTheory.sd x ψ := by
  obtain ⟨u, hu⟩ := exists_norm x (nPsi x ψ)
  have d : ‖δ.val‖ = RamanujanSelberg.q x.v ^ nPsi x ψ := le_antisymm ((ker g _).1 ((s.ker _).2 le_rfl)) (hu.ge.trans ((s.ker _).1 ((ker g _).2 hu.le)))
  have pos : (0 : ℝ) < x.q := q_eq x ▸ SymplecticTransfer.residueCard_pos₃ x.v
  obtain ⟨haar, vol⟩ := WeilDeligneTheory.psi'.sd x ψ g
  have := s.haar
  have e := Measure.isAddLeftInvariant_eq_smul μ (WeilDeligneTheory.sd x ψ)
  have o : {y : x.K | ‖y‖ ≤ ‖(1 : x.Kˣ).val‖} = x.O := Set.ext fun y => by rw [Units.val_one, norm_one]; exact norm_le_one y
  have r : ‖(1 : x.Kˣ).val‖ / √‖δ.val‖ = (x.q : ℝ) ^ (-(nPsi x ψ : ℝ) / 2) := by
    rw [Units.val_one, norm_one, d, q_eq, Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul pos.le, one_div, ← Real.rpow_neg pos.le]
    exact congrArg _ (by ring)
  have b := s.ball 1
  rw [o, r, e, measureReal_nnreal_smul_apply, vol, mul_eq_right₀ (Real.rpow_pos_of_pos pos _).ne', NNReal.coe_eq_one] at b
  rw [e, b, one_smul]

theorem psi_ev (y : x.K) : GeneralLinearForms.RankinSelbergDefinitions.psi (ev x.v y) = complexChar x (psi x) y := psiAt_eq (WeilDeligneTheory.F.psi_std x) y

theorem mul_ev (a : RamanujanSelberg.Ad x.k) (y : x.K) : a * ev x.v y = ev x.v (pv x.v a * y) := by
  have B := GeneralLinearForms.Proofs₂.AdeleNormBasics.ev' (k := x.k) x.v
  have fin (w : RamanujanSelberg.Pl x.k) : pv w (a * ev x.v y) = pv w (ev x.v (pv x.v a * y)) := by
    rcases eq_or_ne w x.v with rfl | ne
    · rw [map_mul, (B _).2.1, (B _).2.1]
    · rw [map_mul, (B _).2.2 w ne, (B _).2.2 w ne, mul_zero]
  exact Prod.ext (mul_zero _) (DFunLike.ext _ _ fin)

theorem different {D : (RamanujanSelberg.Ad x.k)ˣ} (h : IsDif D) : ‖pv x.v D.val‖ = RamanujanSelberg.q x.v ^ nPsi x (psi x) := by
  have k (y : x.K) : ‖pv x.v D.val * y‖ ≤ RamanujanSelberg.q x.v ^ nPsi x (psi x) ↔ ‖y‖ ≤ 1 :=
    (ker (WeilDeligneTheory.F.psi_good x) _).symm.trans (.trans (forall₂_congr fun z _ => by rw [mul_ev, psi_ev, mul_comm z, mul_assoc]) (h.2.2 x.v y))
  have ne : pv x.v D.val ≠ 0 := (D.isUnit.map (pv x.v)).ne_zero
  obtain ⟨u, hu⟩ := exists_norm x (nPsi x (psi x))
  refine le_antisymm (mul_one (pv x.v D.val) ▸ (k 1).2 norm_one.le) (hu.ge.trans ?_)
  have := (k (u / pv x.v D.val)).1 (by rw [mul_div_cancel₀ _ ne, hu])
  rwa [norm_div, div_le_one (norm_pos_iff.2 ne)] at this

end SelfDualMeasureDifferent
open SelfDualMeasureDifferent

theorem s_measure : St_measure := fun x => by
  have g := WeilDeligneTheory.F.psi_good x
  have m ψ (g : GoodPsi x ψ) : selfDual x ψ = WeilDeligneTheory.sd x ψ := have ⟨_, s⟩ := (j_measure x ψ g).1; eq_sd g s
  refine ⟨q_eq x, fun μ ψ => ⟨fun h => ?_, ?_⟩, m, GeneralLinearForms.Main.Top.adelic_analysis_aux_one x.k, fun D h => q_eq x ▸ different h⟩
  · obtain rfl : ψ = complexChar x (psi x) := AddChar.ext _ _ fun y => (h.1 y).trans (psi_ev y)
    obtain ⟨δ, s⟩ := h.2
    exact ⟨eq_sd g s, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun y => (psi_ev y).symm, m _ g ▸ (j_measure x _ g).1⟩

end LocalLanglandsTheory.LocalFactorsConductors
