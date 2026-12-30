import Gln.GaussianModel.RankTwo.Multipliers.Balls.SmallBall.Radius
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.SmallBalls.RadiusContinuity

namespace RankTwoForms.Origin₃
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf SubsystemClass
open Balls

variable {K K' L M : Ground} {O : Origin₃ K} {B : Ball} {u : ℕ → ℕ} {X : ℕ → SubsystemClass (Fun L.k)} {P : ℕ → Sys (Fun K.k)}

theorem error_of_eq (O : Origin₃ K) {z w : Centre K L} (a : z.toHom = w.toHom) (b : z.vanishing (O.prod B.members) = w.vanishing (O.prod B.members)) :
    O.error z B = O.error w B := by
  have h : O.ham z B = O.ham w B := by unfold ham; rw [b]
  have r : O.rest z B = O.rest w B := by simp only [rest, divisor, a, h]
  ext u X
  exact congrArg (limUnder _) (funext fun n => congrArg₂ (fun ξ H => (L.S.exact ξ (L.S.complete H)).share (X n)) r (congrFun h _))

namespace Small
variable (h : O.Small B) (z : Centre K L) (t : Tendsto u (hyperfilter ℕ) atTop)
include h t

theorem error_push (f : L.Hom M) (x : L.OverSub X) : O.error (z.push f) B u (fun n => f.subsystemClassMap (X n)) = O.error z B u X := by
  obtain ⟨Y, m, y⟩ := exists_fixed x
  rw [m.error_eq₃, (m.map f).error_eq₃]
  have i (n) := f.change.ideal (O.isIdeal z B (u n))
  have d (n) : M.S.div (f.subsystemClassMap (O.ideal z B n)) = M.S.div (O.ham (z.push f) B n) := by
    rw [hamming_push, ← f.change.cl_div (O.isIdeal ..).1, ← f.change.cl_div (O.fixed_hamming ..), div_ideal]
  have e := h.error_le_add (z.push f) t (.of_forall fun n => ⟨O.fixed_hamming .., O.hamming_push z B _ f ▸ SitedFieldEmbedding.subsystemMap_mono _ (O.hamming_le_ideal z B (u n)), i n, d _⟩)
    ((h.proper.tendsto_share _).comp t)
  have r : O.rest (z.push f) B = f.cl (O.rest z B) := by rw [rest, rest, map_sub, h.proper.divisor_push, ← Ground.Hom.cl_comp]; rfl
  have := le_of_tendsto_of_tendsto ((h.tendsto_dot (z.push f) t (y.mono fun _ => f.change.fixedSub)).sub (h.tendsto_dot z t y)).abs
    (h.tendsto_dot (z.push f) t (.of_forall fun n => (i n).1)) (y.mono fun n y => by
    have q {α β} (l : α ≼ β) := (l.smul (by positivity : 0 ≤ (u n : ℝ)⁻¹)).dot (h.proper.nef_rest (z.push f))
    have a := q (localShare_triangle (O.isIdeal (z.push f) B (u n)) (i n) (f.change.fixedSub y))
    have b := q (localShare_triangle (i n) (O.isIdeal (z.push f) B (u n)) (f.change.fixedSub y))
    rw [localShare_swap _ (O.ideal ..), d, div_ideal, sub_self, add_zero] at b
    have c : M.S.localShare (f.subsystemClassMap (O.ideal z B (u n))) (f.subsystemClassMap (Y n)) = f.cl (L.S.localShare (O.ideal z B (u n)) (Y n)) := by
      simp only [localShare, map_sub, f.change.cl_div (O.isIdeal ..).1, f.change.cl_div ((O.isIdeal ..).1.add y), SitedFieldEmbedding.subsystemMap_add]
    simp only [c, r, dot_smul_right, dot_add_right, IsChange.dot_cl] at a b ⊢
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩)
  rw [h.error_hamming_one _ t le_rfl, sub_self, add_zero] at e
  have w := mul_pos two_pos h.weight_pos
  exact mul_right_cancel₀ w.ne' (eq_of_abs_sub_nonpos (this.trans (mul_nonpos_of_nonpos_of_nonneg e w.le)))

theorem error_subsys (w : Centre K M) {X : ℕ → SubsystemClass (Fun K.k)} (x : K.OverSub X) :
    O.error z B u (fun n => z.subsystemClassMap (X n)) = O.error w B u fun n => w.subsystemClassMap (X n) := by
  obtain ⟨_, y, l⟩ := Centre.exists_least K
  suffices ∀ {L} (z : Centre K L), O.error z B u (fun n => z.subsystemClassMap (X n)) = O.error y B u fun n => y.subsystemClassMap (X n) by rw [this z, this w]
  intro L z
  obtain ⟨f, a, b⟩ := l L z
  rw [← h.error_push y t f (overSub_map _ x), O.error_of_eq (z := y.push f) (w := z) a (by rw [y.vanishing_push, b _ (O.fixed_prod _).isOver])]
  simp only [← a, subsystemClassMk_comp]

theorem error_vanishing (p : K.S.V.family.Over P) : O.error z B u (fun n => z.vanishing (P n)) = O.variation B u P := by
  obtain ⟨_, y, l⟩ := Centre.exists_least K
  suffices ∀ {L} (z : Centre K L), O.error z B u (fun n => z.vanishing (P n)) = O.error y B u fun n => y.vanishing (P n) by rw [variation, this z, this K.centre]
  intro L z
  obtain ⟨f, a, b⟩ := l L z
  rw [← h.error_push y t f (y.overSub_vanishing p), O.error_of_eq (z := y.push f) (w := z) a (by rw [y.vanishing_push, b _ (O.fixed_prod _).isOver])]
  exact O.error_congr _ _ _ (Eventually.mono p fun n p => (b _ p).symm)

omit z in
theorem variation_map (f : K.Hom K') (p : K.S.V.family.Over P) : (O.map f).variation B u (fun n => (Fun.map f.emb).sysMap (P n)) = O.variation B u P := by
  rw [← h.error_vanishing (K'.centre.restrict f) t p, O.error_restrict _ _ _ _ (Centre.overSub_vanishing _ p)]
  exact error_congr _ _ _ _ (Eventually.mono p fun n p => (Centre.vanishing_restrict _ f p).symm)

end Small
end RankTwoForms.Origin₃
