import Gln.ZilberPink.SiegelEffective.ScaleArithmetic
import Gln.ZilberPink.Siegel.ThetaHeightExplicit.Main

set_option autoImplicit false

namespace SiegelEffective.G
open SiegelZilberPink.N AbcNumberFields.ThetaHeights AbcNumberFields.ThetaHeights.Relations

theorem le_div {j R a b : ℕ} (h : Le j R a) : Le j R (a / b) := Le.of_le (Nat.div_le_self _ _) h

def TowerBounded (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ n R, Big R → n ≤ R → f n ≤ powerTower c R

theorem TowerBounded.iter {c : ℕ} {f : ℕ → ℕ} (h : TowerBounded c f) (k : ℕ) : TowerBounded (k * c) f^[k] := fun n R hR hn => by
  induction k with
  | zero => rw [zero_mul]; exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply', add_mul, one_mul, add_comm, ← tw_tw]
    exact h _ _ (hR.tw _) ih

theorem TowerBounded.up {c : ℕ} {f : ℕ → ℕ} (h : TowerBounded c f) {n k R : ℕ} (hR : Big R) (hn : n ≤ E k R) (hc : c ≤ E k R) :
    f n ≤ E (k + 1) R := (h n _ (hR.E k) hn).trans (tw_mono_left hc _)

theorem tw_base : TowerBounded 99 ThetaHeightTheory.base := fun n R hR hn => by
  have e : ∀ x, AbcVojtaHyperbolicity.tower 3 x = 2 ^ 2 ^ 2 ^ x := fun _ => rfl
  refine (?_ : Le 99 R _) hR
  rw [ThetaHeightTheory.base, e]
  repeat' first | exact Le.atom (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.fact | apply Le.max | apply Le.sub | apply le_div) | exact Le.num

theorem tw_size : TowerBounded (99 * (99 * (99 * 99))) ThetaHeightTheory.size := by
  rw [ThetaHeightTheory.size]
  exact ((tw_base.iter 99).iter 99).iter 99

theorem TowerBounded.step {c : ℕ} {f : ℕ → ℕ} (h : TowerBounded c f) : TowerBounded (99 + c) (FibrePower.step f) := fun n R hR hn => by
  have h1 := h n R hR hn
  have h2 := hn.trans (le_tw c R)
  rw [← tw_tw]
  refine (?_ : Le 99 (powerTower c R) _) (hR.tw c)
  rw [FibrePower.step]
  repeat' first | exact Le.atom (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.fact | apply Le.max | apply Le.sub | apply le_div) | exact Le.num

variable {R g M n : ℕ}

theorem red_le (hR : Big R) (hg : g ≤ R) : 8 * red g ≤ E 1 R := step0 hR (by
  unfold red
  repeat' first | exact Le.atom (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.fact | apply Le.max | apply Le.sub | apply le_div) | exact Le.num)

theorem levB_mul_levI_le (hR : Big R) (hg : g ≤ R) (hr : red g ≤ R) (hn : n ≤ R) : thetaBaseLevel g n * thetaImageLevel g ≤ E 1 R := step0 hR (by
  unfold thetaBaseLevel thetaImageLevel thetaSeparationLevel thetaSeparationDegree halfNormalEmbeddingLevel levF levC
  repeat' first | exact Le.atom (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.fact | apply Le.max | apply Le.sub | apply le_div) | exact Le.num)

theorem dec_le (hR : Big R) (hg : g ≤ R) (hn : n ≤ R) : dec g n ≤ E 1 R := step0 hR (by
  unfold dec
  repeat' first | exact Le.atom (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.fact | apply Le.max | apply Le.sub | apply le_div) | exact Le.num)

theorem levR_le (hR : Big R) (hg : g ≤ R) : nullRelationLevel g ≤ E 1 R := step0 hR (by
  unfold nullRelationLevel thetaLevel levelAt detDenom siegelDenom siegelDim
  repeat' first | exact Le.atom (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.fact | apply Le.max | apply Le.sub | apply le_div) | exact Le.num)

theorem form_le {k H e C δ : ℕ} (hR : Big R) (hg : g ≤ R) (hM : M ≤ R) (hk : k ≤ R) (hH : H ≤ R) (he : e ≤ R)
    (hC : C ≤ R) (hδ : δ ≤ R) : formSize g M k H e C δ ≤ E 2 R := by
  have h0 : relDim g ≤ E 1 R := step0 hR (by
    unfold relDim
    repeat' first | exact Le.atom (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.fact | apply Le.max | apply Le.sub | apply le_div) | exact Le.num)
  have h1 : systemSide g M (relDim g + 2) k C ≤ E 1 R := step0 hR (by
    unfold systemSide keyCount relDim
    repeat' first | exact Le.atom (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.fact | apply Le.max | apply Le.sub | apply le_div) | exact Le.num)
  have h2 := up0 1 hk
  have h3 := up0 1 hH
  have h4 := up0 1 he
  have h5 := up0 1 hC
  have h6 := up0 1 hδ
  refine step (k := 1) hR ?_
  unfold formSize systemHeight systemEntry systemWeight
  repeat' first | exact Le.atom (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.fact | apply Le.max | apply Le.sub | apply le_div) | exact Le.num

theorem rel_le (hR : Big R) (hg : g ≤ R) (hM : M ≤ R) : rel g M ≤ E 4 R := by
  have k : ∀ {g k H e C δ : ℕ}, Le 99 R g → Le 99 R k → Le 99 R H → Le 99 R e → Le 99 R C → Le 99 R δ →
      formSize g M k H e C δ ≤ E 3 R := fun a b c d e f => E_E 2 1 R ▸ form_le (hR.E 1) (step0 hR a) (up0 1 hM)
        (step0 hR b) (step0 hR c) (step0 hR d) (step0 hR e) (step0 hR f)
  have h1 : formSize g M 1 (2 ^ g) 0 (max 1 (vanishingSlope g M)) 1 ≤ E 3 R := by
    unfold vanishingSlope siegelDenom
    apply k
    repeat' first | exact Le.atom (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.fact | apply Le.max | apply Le.sub | apply le_div) | exact Le.num
  have h2 : formSize g M (frameDeg g) (frameH g) (frameE g) (max 1 (vanishingSlope g M)) (M ^ (2 * relDim g)) ≤
      E 3 R := by
    unfold vanishingSlope siegelDenom frameH frameE frameDeg relDim
    apply k
    repeat' first | exact Le.atom (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.fact | apply Le.max | apply Le.sub | apply le_div) | exact Le.num
  have h3 : formSize g M (g + 2) (gradientDetCoeffSize g) (gradientDetGrowthExponent g) (max 1 (vanishingSlope g M)) (M ^ g) ≤ E 3 R := by
    unfold vanishingSlope siegelDenom gradientDetCoeffSize gradientDetGrowthExponent relDim
    apply k
    repeat' first | exact Le.atom (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.fact | apply Le.max | apply Le.sub | apply le_div) | exact Le.num
  have h4 : formSize (g + 1) M 1 (2 ^ (g + 1)) 0 (max 1 (vanishingSlope (g + 1) M)) 1 ≤ E 3 R := by
    unfold vanishingSlope siegelDenom
    apply k
    repeat' first | exact Le.atom (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.fact | apply Le.max | apply Le.sub | apply le_div) | exact Le.num
  have h5 := up0 3 hM
  refine step (k := 3) hR ?_
  unfold rel levelSize
  repeat' first | exact Le.atom (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.fact | apply Le.max | apply Le.sub | apply le_div) | exact Le.num

section
open ThetaBound
variable {c : ℕ} {G : ℕ → ℕ}

theorem eqn_le (hR : Big R) (hg : g ≤ R) : siegelLevel g ≤ E 1 R ∧ equationBound g (siegelLevel g) ≤ E 1 R := by
  refine ⟨step0 hR ?_, step0 hR ?_⟩
  · unfold siegelLevel
    repeat' first | exact Le.atom (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.fact | apply Le.max | apply Le.sub | apply le_div) | exact Le.num
  · unfold equationBound equationDegree siegelLevel
    repeat' first | exact Le.atom (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.fact | apply Le.max | apply Le.sub | apply le_div) | exact Le.num

theorem steps_le (h : TowerBounded c G) (hR : Big R) (hg : g ≤ R) (hc : c ≤ E 1 R) : steps G g ≤ E 3 R := by
  obtain ⟨h1, h2⟩ := eqn_le hR hg
  have h3 := up0 1 hg
  refine (h.step.iter _).up (k := 2) hR (step (k := 1) hR ?_) (step (k := 1) hR ?_) <;>
    unfold ThetaBound.size copies parameters
  all_goals repeat' first | exact Le.atom (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.fact | apply Le.max | apply Le.sub | apply le_div) | exact Le.num

theorem levS_le (h : TowerBounded c G) (hR : Big R) (hg : g ≤ R) (hc : c ≤ E 1 R) : siegelFactorialLevel G g ≤ E 4 R := by
  have h1 := up (k := 3) (eqn_le hR hg).1
  have h2 := up (k := 3) (eqn_le hR hg).2
  have h3 := up0 3 hg
  have h4 := steps_le h hR hg hc
  refine step (k := 3) hR ?_
  unfold siegelFactorialLevel degree
  rw [← steps]
  unfold copies parameters
  repeat' first | exact Le.atom (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.fact | apply Le.max | apply Le.sub | apply le_div) | exact Le.num

theorem sz_le (h : TowerBounded c G) (hR : Big R) (hg : g ≤ R) (hM : M ≤ R) (hc : c ≤ E 1 R) :
    szA G g M ≤ E 6 R ∧ szB G g ≤ E 6 R := by
  have h0 := steps_le h hR hg hc
  have h1 : ∑ n ∈ Finset.range (steps G g), G n ≤ E 5 R := step (k := 4) hR (Le.sum
    (Le.atom (by rw [Finset.card_range]; exact up h0))
    fun n hn => Le.atom (h.up hR ((Finset.mem_range.1 hn).le.trans h0) (up hc)))
  have h2 : systemBound g M (4 * (g + 1).factorial) ≤ E 5 R := up (j := 1) (step0 hR (by
    unfold systemBound conjugateBound expansionBound valueBound familyDegree detPower
    repeat' first | exact Le.atom (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.fact | apply Le.max | apply Le.sub | apply le_div) | exact Le.num))
  have h3 := up (k := 5) h0
  refine ⟨step (k := 5) hR ?_, step (k := 5) hR ?_⟩
  · unfold szA ModularCone.heightLoss ModularCone.relationSize ModularCone.relationLength ModularCone.relationDegree
    repeat' first | exact Le.atom (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.fact | apply Le.max | apply Le.sub | apply le_div) | exact Le.num
  · unfold szB
    repeat' first | exact Le.atom (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.fact | apply Le.max | apply Le.sub | apply le_div) | exact Le.num

end

theorem num_le (hR : Big R) : 99 * (99 * (99 * 99)) ≤ E 1 R :=
  step0 hR (Le.mul Le.num (Le.mul Le.num (Le.mul Le.num Le.num)))

theorem low_le (hR : Big R) (hg : g ≤ R) (hM : M ≤ R) : powerTower 3 (g + 8) ≤ E 1 R ∧ M ^ (2 * g) ≤ E 1 R := by
  rw [show powerTower 3 (g + 8) = 2 ^ 2 ^ 2 ^ (g + 8) from rfl]
  refine ⟨step0 hR ?_, step0 hR ?_⟩
  all_goals repeat' first | exact Le.atom (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.fact | apply Le.max | apply Le.sub | apply le_div) | exact Le.num

end SiegelEffective.G
