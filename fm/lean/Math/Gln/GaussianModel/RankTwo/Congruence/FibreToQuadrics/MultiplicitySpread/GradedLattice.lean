import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.PointExponent
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.MeanLength

noncomputable section
namespace RankTwoForms.Congruence.Spread
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField
open scoped Classical
variable {K : Lin} [Tensor K] [ValuedField K] {M F G N : K.Mod Unit} {R : Set Site} {θ H ζ x e ε μ s : ℝ}

structure IsColength (M : K.Mod Unit) (f : K.Mod Unit → ℝ) (s : ℝ) : Prop where
  zero : f M = 0
  anti {F G : K.Mod Unit} (_ : G ≤ F) (_ : M ≲ G := by within) : f F ≤ f G
  super (F G : K.Mod Unit) (_ : F ⊔ G ≤ M := by order) (_ : M ≲ F ⊓ G := by within) : f F + f G ≤ f (F ⊔ G) + f (F ⊓ G)
  twist (θ : ℝ) (F : K.Mod Unit) (_ : F ≤ M := by order) (_ : M ≲ F := by within) (_ : 0 ≤ θ := by linarith) : f (twist θ F) = f F + θ * s

theorem len_chain (X : K.Sub Unit) (l : G ≤ F) (u : F ≤ M) (v : M ≲ G := by within) : len M (G ⊔ sub X) = len M (F ⊔ sub X) + len F (G ⊔ sub X) := by
  rw [len_eq_of_le_left u (G ⊔ sub X), ← sup_assoc, sup_of_le_left l]

theorem isColength (b : M ≲ ball 0) (X : K.Sub Unit) : IsColength M (fun F => len M (F ⊔ sub X)) (exc (span M) X) where
  zero := len_of_le le_sup_left
  anti _ _ := by gcongr
  super F G l v := by
    have : M ≲ F := v.trans (by within)
    rw [len_chain X le_sup_left l, len_chain (G := F ⊓ G) X inf_le_right (le_sup_right.trans l), sup_comm F G, len_sup_of_le le_sup_left]
    linarith [len_mono_right G (sup_le_sup_right (inf_le_left : F ⊓ G ≤ F) (sub X)) (by within [le_sup_right.trans l])]
  twist θ F l v p := by
    rw [len_chain X ((twist θ).mono l) (twist_le M p), len_target M X p, add_comm, ← len_twist θ M (F ⊔ sub X)]; simp

theorem IsColength.mul {f} (h : IsColength M f s) (t : ℝ) (p : 0 ≤ t := by positivity) : IsColength M (t * f ·) (t * s) :=
  ⟨by simp [h.zero], fun l v => by grw [h.anti l v], fun F G l v => by linear_combination t * h.super F G l v, fun θ F l v q => by rw [h.twist θ F l v q]; ring⟩

theorem isColength_mean (b : M ≲ ball 0) {P : Type} (w : Weight P) (A : P → K.Sub Unit) :
    IsColength M (fun F => w fun z => len M (F ⊔ sub (A z))) (w.share A (span M)) := by
  have h z := isColength b (A z)
  have bdd F (v : M ≲ F) : Bdd fun z => len M (F ⊔ sub (A z)) := bdd_len ..
  refine ⟨by simp [(h _).zero], fun {F G} l v => ?_, fun F G l v => ?_, fun θ F l v q => ?_⟩
  · exact w.mono (fun z => (h z).anti l v) (bdd _ (by within)) (bdd _ v)
  · have ⟨a, b⟩ : M ≲ F ∧ M ≲ G := ⟨v.trans (by within), v.trans (by within)⟩
    have := bdd _ a; have := bdd _ b; have := bdd _ v; have := bdd (F ⊔ G) (by within)
    rw [← w.map_add, ← w.map_add]; exact w.mono fun z => (h z).super F G l v
  · simp [(h _).twist θ F l v q, Weight.share]

structure Between (R : Set Site) (N F G : K.Mod Unit) : Prop where
  ge : N ≤ G
  le : G ≤ F
  off : Lies Rᶜ G

variable (M e μ) in
structure Volumes where
  (c ρ v : K.Mod Unit → ℝ)
  (sc sρ sv : ℝ)
  source : IsColength M c sc
  box : IsColength M ρ sρ
  target : IsColength M v sv
  modular (F G : K.Mod Unit) (_ : F ≤ M := by order) (_ : M ≲ F ⊓ G := by within) : c (F ⊔ G) + c (F ⊓ G) = c F + c G
  sc_le : sc ≤ 1 + e
  sρ_le : sρ ≤ μ * (1 + e)
  auxiliaryValue_le : sv ≤ 1
  flat {θ : ℝ} {N : K.Mod Unit} : 1 ≤ θ → twist θ M ≤ N → N ≤ M → θ * (1 - e) ≤ c N + θ * sv - v N

namespace Volumes
variable (V : Volumes M e μ)

def cost (F : K.Mod Unit) : ℝ := V.c F - V.ρ F - e * V.v F

def share (θ : ℝ) (F G : K.Mod Unit) : ℝ := V.v F + θ * V.sv - V.v G

variable (R θ H ζ F) in
structure Worst : Prop extends Between R (twist H M) M F where
  one_le : 1 ≤ θ
  le_depth : θ ≤ H
  lies : Lies Rᶜ M
  min {N : K.Mod Unit} : Between R (twist H M) M N → V.cost F ≤ V.cost N + ζ

variable (R θ F ε x) in
def Improves : Prop := ∀ G, Between R (twist θ F) F G → ∃ G', Between R (twist θ F) F G' ∧ V.ρ G' - V.ρ F + x * V.share θ F G' ≤
  V.c G - V.c F + x * V.share θ F G + θ * (min x μ - (1 - 30 * e) * min x 1 - if x ∈ Set.uIcc 1 μ then ε else 0)

namespace Worst
variable {V} (h : V.Worst F R θ H ζ) (g : Between R (twist θ F) F G)
include h

theorem within : M ≲ F := ⟨_, h.ge⟩

include g

theorem within' : M ≲ G := h.within.trans ⟨_, g.ge⟩

theorem sup : Between R (twist θ F) F (G ⊔ twist H M) ∧ V.c (G ⊔ twist H M) - V.v (G ⊔ twist H M) ≤ V.c G - V.v G + θ * e := by
  obtain ⟨⟨lo, hi, -⟩, θ1, θH, -⟩ := id h
  have := h.within' g; have := g.le
  refine ⟨⟨le_sup_of_le_left g.ge, sup_le g.le lo, ?_⟩, ?_⟩
  · exact Class.sup _ g.off (Lies.twist h.lies _)
  have k : twist H (twist (-H) G ⊓ M) = G ⊓ twist H M := by simp [twist_twist, twist_zero]
  have a := V.source.twist H (twist (-H) G ⊓ M); have b := V.target.twist H (twist (-H) G ⊓ M)
  rw [k] at a b
  have f := V.flat (N := twist (-H) G ⊓ M) θ1 (le_inf (by simpa [twist_twist] using (twist (-H)).mono (((twist θ).mono lo).trans g.ge)) (twist_le _ (by linarith))) inf_le_right
  linarith [V.modular G (twist H M), V.target.super G (twist H M), V.source.twist H M, V.target.twist H M, V.source.zero, V.target.zero,
    mul_le_mul_of_nonneg_left V.auxiliaryValue_le (zero_le_one.trans θ1)]

theorem inf : Between R (twist θ F) F (G ⊓ twist θ M) ∧ V.c (G ⊓ twist θ M) - V.v (G ⊓ twist θ M) ≤ V.c G - V.v G + 2 * θ * e := by
  obtain ⟨⟨lo, hi, -⟩, θ1, θH, -⟩ := id h
  have := h.within' g; have := g.le; have := twist_le M (zero_le_one.trans θ1)
  refine ⟨⟨le_inf g.ge ((twist θ).mono hi), inf_le_of_left_le g.le, Class.inf _ g.off (Lies.twist h.lies _)⟩, ?_⟩
  linarith [V.flat (N := G ⊔ twist θ M) θ1 le_sup_right (by order), V.modular G (twist θ M), V.target.super G (twist θ M), V.source.twist θ M,
    V.target.twist θ M, V.source.zero, V.target.zero, mul_le_mul_of_nonneg_left V.sc_le (zero_le_one.trans θ1)]

theorem full (e0 : 0 ≤ e) (e1 : e ≤ 1) (z : ζ ≤ e * e) : θ * ((1 - 3 * e) * e) ≤ V.c G - V.c F + e * V.share θ F G := by
  obtain ⟨g', s⟩ := h.sup g
  have m := h.min ⟨le_sup_right, g'.le.trans h.le, g'.off⟩
  have := h.within' g; have := sub_nonneg.2 e1
  have f := V.flat h.one_le (twist_le M (zero_le_one.trans h.one_le)) le_rfl
  simp only [cost, share, V.source.zero, V.target.zero] at m f ⊢
  linear_combination m + V.box.anti g'.le + e * s + (1 - e) * V.source.anti (le_sup_left : G ≤ G ⊔ twist H M) + e * f + z + e * e * h.one_le

omit g in
theorem improves (e0 : 0 ≤ e) (hμ : μ ∈ Set.Icc (1 / 2) 2) (x0 : 0 ≤ x) (z : ζ ≤ e * Min.min x 1)
    (gap : ∀ N, Between R (twist H M) (twist θ M) N → V.cost F + θ * (V.sc - (Min.min μ 1 - ε)) ≤ V.cost N) : V.Improves F R θ x ε := fun G g => by
  obtain ⟨⟨⟨lo, hi, -⟩, θ1, θH, -⟩, μ1, μ2⟩ := And.intro h hμ
  have θ0 : 0 ≤ θ := by linarith
  have := h.within' g; have := h.within
  have pos := mul_nonneg θ0 e0
  unfold share
  split_ifs with mem
  · obtain ⟨g₁, s₁⟩ := h.sup g
    obtain ⟨g₂, s₂⟩ := h.inf g₁
    have k := gap _ ⟨le_inf le_sup_right (by gcongr), inf_le_right, g₂.off⟩
    have bound {G} (g : Between R (twist θ F) F G) : V.c F ≤ V.c G ∧ V.c G ≤ V.c F + θ * (1 + e) :=
      ⟨V.source.anti g.le (h.within' g), by grw [V.source.anti g.ge, V.source.twist θ F, V.sc_le]⟩
    have f := V.flat θ1 le_rfl (twist_le M θ0)
    rw [V.source.twist θ M, V.target.twist θ M, V.source.zero, V.target.zero] at f
    have v := V.target.anti g₂.le
    refine ⟨_, g₂, ?_⟩
    unfold cost at k
    obtain ⟨a, b⟩ | ⟨a, b⟩ := Set.mem_uIcc.1 mem
    · rw [min_eq_left b, min_eq_right a]; rw [min_eq_right (a.trans b)] at k
      have := sub_nonneg.2 a
      linear_combination k + f + e * v + x * (s₁ + s₂) + (x - 1) * ((bound g).2 + (bound g₂).1) + 4 * θ * e * b.trans μ2 + 22 * pos
    · rw [min_eq_left b, min_eq_right a]; rw [min_eq_left (a.trans b)] at k
      have := sub_nonneg.2 b
      linear_combination k + f + e * v + x * (s₁ + s₂) + (1 - x) * ((bound g).1 + (bound g₂).2) + 28 * θ * e * μ1.trans a + 12 * pos
  obtain ⟨a, b⟩ | ⟨a, b⟩ : x ≤ 1 ∧ x ≤ μ ∨ 1 ≤ x ∧ μ ≤ x := by rw [Set.mem_uIcc] at mem; clear * - mem; grind
  · obtain ⟨g', s⟩ := h.sup g
    have m := h.min ⟨le_sup_right, g'.le.trans hi, g'.off⟩
    simp only [min_eq_left, a, b, cost] at z m ⊢
    have := sub_nonneg.2 a
    exact ⟨_, g', by linear_combination m + e * V.target.anti g'.le + x * s + (1 - x) * V.source.anti (le_sup_left : G ≤ G ⊔ twist H M) + z + e * x * θ1 + 28 * x * pos⟩
  obtain ⟨g', s⟩ := h.inf g
  have le : twist (-θ) (G ⊓ twist θ M) ≤ M := by simp [twist_twist, twist_zero]
  have m := h.min ⟨lo.trans (by simpa only [twist_twist, neg_add_cancel, twist_zero] using (twist (-θ)).mono g'.ge), le, Lies.twist g'.off _⟩
  have t₁ := V.source.twist θ _ le; have t₂ := V.box.twist θ _ le; have t₃ := V.target.twist θ _ le
  simp only [min_eq_right, a, b, cost, twist_twist, add_neg_cancel, twist_zero] at z m t₁ t₂ t₃ ⊢
  have := sub_nonneg.2 a
  exact ⟨_, g', by
    linear_combination m - t₁ + t₂ + e * t₃ + e * V.target.anti g'.le + s + (x - 1) * V.target.anti (inf_le_left : G ⊓ twist θ M ≤ G) + z + e * θ1 +
      θ * V.sρ_le + θ * e * (V.auxiliaryValue_le + μ2) + V.flat θ1 le_rfl (twist_le M θ0) + V.source.twist θ M - V.target.twist θ M + V.source.zero - V.target.zero + 23 * pos⟩

end Worst

theorem mul_sub_le_functional_add_for_cost {b Θ : ℝ} (o : Lies Rᶜ M) (hb : b ∈ Set.Ioc 0 e) (e1 : e ≤ 1) (hμ : μ ∈ Set.Icc (1 / 2) 2) (ε0 : 0 ≤ ε)
    (no : ∀ F ≤ M, M ≲ F → Lies Rᶜ F → ∃ θ ∈ Set.Icc 1 Θ, (∀ G, Between R (twist θ F) F G → θ * ((1 - 3 * e) * e) ≤ V.c G - V.c F + e * V.share θ F G) →
      ¬∀ x ≥ b, V.Improves F R θ x ε) (H0 : 0 ≤ H) (f : Between R (twist H M) M F) : H * (min μ 1 - ε) - Θ ≤ V.cost F + H * (V.sρ + e * V.sv) := by
  obtain ⟨b0, be⟩ := hb
  have e0 := b0.trans_le be
  obtain ⟨n, lt⟩ := exists_nat_gt H
  induction n generalizing H F with
  | zero => exact absurd lt (by simpa)
  | succ n ih =>
  have low {F} (f : Between R (twist H M) M F) : 0 ≤ V.cost F + H * (V.sρ + e * V.sv) := by
    grw [cost, ← V.source.anti f.le ⟨_, f.ge⟩, V.box.anti f.ge, V.target.anti f.ge, V.box.twist H M, V.target.twist H M, V.source.zero, V.box.zero, V.target.zero]
    linarith
  by_contra! bad
  have deep : Θ ≤ H := by nlinarith [low f, min_le_right μ 1]
  obtain ⟨m, glb⟩ := Real.exists_isGLB (s := V.cost '' {F | Between R (twist H M) M F}) ⟨_, F, f, rfl⟩
    ⟨_, Set.forall_mem_image.2 fun _ f => neg_le_iff_add_nonneg.2 (low f)⟩
  obtain ⟨_, ⟨N, h, rfl⟩, -, near⟩ := glb.exists_between (lt_min (lt_add_of_pos_right m (mul_pos e0 b0)) ((glb.1 ⟨F, f, rfl⟩).trans_lt (lt_sub_iff_add_lt.2 bad)))
  rw [lt_min_iff] at near
  obtain ⟨θ, ⟨θ1, θΘ⟩, no⟩ := no N h.le ⟨_, h.ge⟩ h.off
  have worst : V.Worst N R θ H (e * b) := ⟨h, θ1, θΘ.trans deep, o, fun g => by linarith [glb.1 ⟨_, g, rfl⟩]⟩
  refine no (fun G g => worst.full g e0.le e1 (by gcongr)) fun x l => worst.improves e0.le hμ (by linarith) (by gcongr; exact le_min l (be.trans e1)) fun G g => ?_
  have le : twist (-θ) G ≤ M := by simpa [twist_twist, twist_zero] using (twist (-θ)).mono g.le
  have : M ≲ G := ⟨_, g.ge⟩
  have k := ih (H := -θ + H) (by linarith) ⟨by simpa only [twist_twist] using (twist (-θ)).mono g.ge, le, Lies.twist g.off _⟩ (by push_cast at lt; linarith)
  have t₁ := V.source.twist θ _ le; have t₂ := V.box.twist θ _ le; have t₃ := V.target.twist θ _ le
  simp only [cost, twist_twist, add_neg_cancel, twist_zero] at k near t₁ t₂ t₃ ⊢
  linear_combination k + near.2.le - t₁ + t₂ + e * t₃

end Volumes
end RankTwoForms.Congruence.Spread
