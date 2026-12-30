import Gln.GaussianModel.LanglandsGroup.Constants.Spread
import Gln.GaussianModel.Foundations.Integers.Main
import Gln.GaussianModel.MaassForms.RichFields.SupermodularMaximisers

namespace LanglandsGroupTheory.Constants
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Lin.Sub Filter Topology SteinbergRankThree.Constants.Points
open GaussianFoundations.Integers.Criterion (hull hull_le le_hull)

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {ι : Type} [Finite ι] {F P : SubField L} {A B : L.Sub ι}

variable (N F) in
noncomputable def fixing : Subgroup Z.ker := N.galExt.action.fixing (F.preimage N.field.incl)

theorem isClosed_fixing : IsClosed (fixing N F : Set Z.ker) := N.galExt.action.isClosed_fixing _

theorem mem_fixing (l : F ≤ N.field) {g : Z.ker} : g ∈ fixing N F ↔ ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, F X → N.act g X = X := by
  refine ⟨fun h _ _ X x => ?_, fun h _ _ X x => N.field.incl.eq_iff.1 ((N.galExt.incl_action ..).trans (h x))⟩
  obtain ⟨Y, rfl⟩ := N.field.exists_incl (l x)
  exact (N.galExt.incl_action ..).symm.trans (congrArg (N.field.incl ·) (h x))

theorem act_of_fixing (l : F ≤ N.field) {g : Z.ker} (m : g ∈ fixing N F) (a : (constants L ⊔ F) A) : N.act g A = A :=
  (sup_le (c := agree (N.act g) (.refl ⊤)) (by intro _ _ _ x; exact ⟨⟨N.act.constants_le x, trivial⟩, N.act.const _ x⟩)
    (by intro _ _ _ x; exact ⟨⟨l x, trivial⟩, (mem_fixing l).1 m x⟩) a).2

section spread
variable {n w : ℕ} {m : ℝ} {T : Set Site} {K : Fin n → L.Sub (Fin w)}

variable (N K) in
noncomputable def spread (A : L.Sub ι) : L.Sub (Fin w × ι) := glue K fun a => N.act (Z.real (3 * a)) A

theorem spread_mem (k : ∀ a, P (K a)) (a : ∀ t, P (N.act (Z.real t) A)) : P (spread N K A) := P.inter fun _ => P.sup (P.left (k _)) (P.right (a _))

theorem act_spread (k : ∀ a, N.field (K a)) (a : N.field A) {g} (e : ∀ a, N.act g (K a) = K a) : N.act g (spread N K A) = spread N K (N.act g A) := by
  have b z := N.act.mem z a
  rw [spread, glue, PHom.map_inter _ fun _ => N.field.sup (N.field.left (k _)) (N.field.right (b _))]
  exact congrArg inter (funext fun i => by simp [N.field.left (k i), N.field.right (b _), k i, b, a, e, Z.real_comm _ g])

variable (h : Cells T m K) (a : N.field A) (o : On Tᶜ A) (b : N.field B) (o' : On Tᶜ B)
include h a o

theorem rk_spread : rk (spread N K A) = w * rk A := by
  have := h.card
  simp only [Nat.card_fin, Fintype.card_fin] at this
  simp [spread, h.rk_glue fun _ => N.act.on _ a o, a, ← this]; ring

include b o'

theorem spread_inf : spread N K (A ⊓ B) = spread N K A ⊓ spread N K B := by
  simp only [spread, h.glue_inf (fun _ => N.act.on _ a o) fun _ => N.act.on _ b o', PHom.map_inf _ a b]

theorem excess_spread : exc (spread N K A) (spread N K B) = w * exc A B := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← spread_inf h a o b o', rk_spread h a o, rk_spread h (N.field.inf a b) ((On _).inf o o'), mul_sub]

theorem spread_mono (l : A ≤ B) : spread N K A ≤ spread N K B := by rw [← excess_eq_zero₂, excess_spread h a o b o', excess_eq_zero₂.2 l, mul_zero]

theorem spread_sup : spread N K (A ⊔ B) = spread N K A ⊔ spread N K B := by
  have c := N.field.sup a b
  have s := (On _).sup o o'
  refine (eq_of_le_of_rk_le (sup_le (spread_mono h a o c s le_sup_left) (spread_mono h b o' c s le_sup_right)) ?_).symm
  have := rk_sup_add_inf (spread N K A) (spread N K B)
  rw [← spread_inf h a o b o', rk_spread h a o, rk_spread h b o', rk_spread h (N.field.inf a b) ((On _).inf o o')] at this
  rw [rk_spread h c s]
  linear_combination w * rk_sup_add_inf A B - this

end spread

variable [HasCopies L]

theorem neutral_of_recurrent (a : N.field A) (h : ∀ ε > 0, ∃ᶠ t in atBot, dist (N.act (Z.real t) A) A < ε) : Neutral A := by
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  refine R.ext.neutral_iff.1 <| neutral_iff_le.2 <| bdl_and_height_le_of_approximation fun ε p => ?_
  obtain ⟨B, m : R.curve.Expr B, l⟩ := Metric.mem_closure_iff.1 (R.alg a) _ (half_pos p)
  obtain ⟨C, k⟩ := Rigid.exists_ht_le m
  obtain ⟨ξ, d, s⟩ := ((h _ (half_pos p)).and_eventually ((Real.tendsto_exp_atBot.const_mul C).eventually_le_const (u := ε) (by simpa))).exists
  refine ⟨_, R.curve.isBundle_of_expr (R.curve.expr_tr (Z.real ξ) m), ?_, (k _).trans (by simpa)⟩
  rw [← (R.curve.tr (Z.real ξ)).dist_eq (R.alg a) (R.curve.alg_of_expr m), R.tr_ext a] at l
  rw [← R.ext.dist_eq] at d
  exact (dist_triangle_left ..).trans ((add_le_add l.le d.le).trans (add_halves ε).le)

theorem neutral_of_compact (a : N.field A) {s : Set (L.Sub ι)} (k : IsCompact s) (m : ∀ t, N.act (Z.real t) A ∈ s) : Neutral A := by
  obtain ⟨_, -, φ, mono, lim⟩ := k.tendsto_subseq fun n : ℕ => m n
  refine neutral_of_recurrent a fun ε p => ?_
  obtain ⟨n, h⟩ := Metric.cauchySeq_iff'.1 lim.cauchySeq ε p
  refine (tendsto_atBot_add_const_left _ (φ n : ℝ) (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp mono.tendsto_atTop))).frequently
    ((eventually_ge_atTop n).mono fun i l => ?_).frequently
  rw [← (N.act (Z.real (φ i))).dist_eq (N.act.mem _ a) a, N.act.apply_apply _ _ a, ← Z.real_add, dist_comm]
  simpa using h i l

theorem exists_shadow (hi : P ≤ N.field) (flow : ∀ t, P ≤ (N.act (Z.real t)).preimage P) {Γ : L.Sub ι} (g : Neutral Γ) {δ : ℝ} (p : 0 ≤ δ) :
    ∃ C, P C ∧ Neutral C ∧ exc C Γ ≤ δ * rk C ∧ ∀ X, P X → δ * exc X C ≤ exc X Γ := by
  have super : Maass.Supermodular (P ·) fun X => δ * rk X - exc X Γ := by
    refine ⟨⟨⊤, P.top⟩, P.sup, P.inf, fun {X Y} _ _ => ?_, fun _ => (P.closed ι).inter
      (isClosed_le (g := fun X => δ * rk X - exc X Γ) continuous_const (by fun_prop)), δ * Nat.card ι,
      fun X _ => by nlinarith [exc_nonneg X Γ, rk_le_card X]⟩
    have := rk_sup_add_inf (X ⊓ Γ) (Y ⊓ Γ)
    rw [← inf_inf_distrib_right] at this
    simp only [excess_eq_rank_sub_rank_inf₂]
    linear_combination (1 - δ) * rk_sup_add_inf X Y - this + rk_mono (sup_le (inf_le_inf_right Γ le_sup_left) (inf_le_inf_right Γ (le_sup_right : Y ≤ X ⊔ Y)))
  have best := super.least
  have c := hi best.mem
  have fixed t := eq_of_le_of_rk_le (best.of_le (flow t best.mem).2 <| by
    rw [← (N.act (Z.real t)).exc_apply_apply c (N.act.constants_le g), N.act.const _ g, (N.act _).rk_eq c]).leastMax_le ((N.act _).rk_eq c).le
  generalize leastMax (P ·) (fun X => δ * rk X - exc X Γ) = C at *
  refine ⟨C, best.mem, neutral_of_compact c isCompact_singleton fun t => (fixed t).symm, by simpa [rk_bot, excess_eq_zero₂.2 bot_le] using best.le P.bot, fun X x => ?_⟩
  rw [exc]
  linarith [best.le (P.sup x best.mem), excess_sup_le₂ X C Γ]

namespace IsBase
variable (h : IsBase N F)
include h

theorem mem_of_fixing (a : N.field A) (e : ∀ g ∈ fixing N F, N.act g A = A) : (constants L ⊔ F) A :=
  N.facts.intermediate h.field_le (h.stable le_rfl).le a fun g k => e g ((mem_fixing h.le).2 fun _ _ X x => k _ X (SubField.sup_right x))

theorem hull_eq (a : N.field A) : hull (constants L ⊔ F) A = ⨆ g : fixing N F, N.act g A := by
  have m (g : fixing N F) := N.act.mem g a
  have k := Criterion.hull_mem (constants L ⊔ F) A
  refine le_antisymm (hull_le (h.mem_of_fixing (N.field.iSup_mem m) fun g mem => ?_) (le_iSup_of_le 1 (N.act.one_apply a).ge))
    (iSup_le fun g => act_of_fixing h.le g.2 k ▸ PHom.mono _ a ((h.stable le_rfl).le k) (le_hull ..))
  rw [PartialRankEmbedding.map_iSup _ N.field.closed m]
  exact (Equiv.mulRight (⟨g, mem⟩ : fixing N F)).iSup_congr fun _ => N.act.mul_apply _ _ a

theorem hull_mem (lo : F ≤ P) (hi : P ≤ N.field) (flow : ∀ t, P ≤ (N.act (Z.real t)).preimage P) (x : P A) :
    (P ⊓ constants L ⊔ F) (hull (constants L ⊔ F) A) := by
  refine ((P ⊓ constants L ⊔ F).closed ι).closure_subset (Metric.mem_closure_iff.2 fun γ pos => ?_)
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt pos 3
  have a := hi x
  obtain ⟨s, near⟩ := ((tendsto_finsetSup fun g : fixing N F => N.act g A).eventually (Metric.ball_mem_nhds _ e)).exists
  obtain ⟨δ, d, thin⟩ := exists_pos_mul_lt e (Nat.card ι)
  obtain ⟨η, y, tiny⟩ := exists_pos_mul_lt e (s.card + δ)
  obtain ⟨S, count, o⟩ := exists_on A
  have mem := Criterion.hull_mem (constants L ⊔ F) A
  obtain ⟨T, n, w, m, Γ, K, l, g, k, p⟩ := h.interpolated_sup inf_le_right le_rfl mem count _ (mul_pos d y)
  replace o := On.mono o l
  have oH := Criterion.on_hull (constants L ⊔ F) o
  have le := le_hull (constants L ⊔ F) A
  rw [← h.hull_eq a] at near
  replace mem := (h.stable le_rfl).le mem
  generalize hull (constants L ⊔ F) A = H at *
  obtain ⟨C, c, neutral, up, down⟩ := exists_shadow hi flow g d.le
  have dist : dist Γ (spread N K H) ≤ δ * η * w := by simpa [spread] using p.near
  have one : exc (spread N K A) C ≤ η * w := le_of_mul_le_mul_left (by
    grw [down _ (spread_mem (fun i => lo (k i)) fun t => (flow t x).2), spread_mono p.toCells a o mem oH le, excess_le_dist₂, dist_comm, dist, mul_assoc]) d
  have sum (s : Finset (fixing N F)) : N.field (s.sup (N.act · A)) := N.field.finsetSup fun _ _ => N.act.mem _ a
  have on (s : Finset (fixing N F)) : On Tᶜ (s.sup (N.act · A)) := (On _).finsetSup fun _ _ => N.act.on _ a o
  have many (s : Finset (fixing N F)) : exc (spread N K (s.sup (N.act · A))) C ≤ s.card * (η * w) := by
    induction s using Finset.cons_induction with
    | empty => grw [excess_le_rk₂, rk_spread p.toCells (sum _) (on _)]; simp [rk_bot]
    | cons g s _ ih =>
      rw [← (N.act g).exc_apply_apply (spread_mem (fun i => h.le (k i)) fun _ => N.act.mem _ a) (hi c), N.act.const _ neutral,
        act_spread (fun i => h.le (k i)) a fun i => (mem_fixing h.le).1 g.2 (k i)] at one
      grw [Finset.sup_cons, spread_sup p.toCells (N.act.mem _ a) (N.act.on _ a o) (sum s) (on s), excess_sup_le₂, one, ih]
      simp; linarith
  have p' : SteinbergRankThree.Constants.Points.Presents T m (3 * ε) C K fun a => N.act (Z.real (3 * a)) H := ⟨p.toCells, p.off, by
    rw [dist_comm] at near
    grw [← spread, dist_eq_excess_add_excess, excess_triangle₄ C Γ, up, rk_le_card, excess_le_dist₂ Γ, dist, excess_triangle₄ _ (spread N K (s.sup (N.act · A))), many,
      excess_spread p.toCells mem oH (sum s) (on s), excess_le_dist₂, near.le]
    simp only [Nat.card_prod, Nat.card_fin, Nat.cast_mul]
    linear_combination (w : ℝ) * (thin.le + tiny.le)⟩
  have stable := h.stable (c := P ⊓ constants L) inf_le_right
  obtain ⟨i, U, u, d⟩ := p'.exists_near (F := P ⊓ constants L ⊔ F) (h.packings.mono (inf_le_left.trans le_sup_right)) (SubField.sup_left ⟨c, neutral⟩)
    (fun i => SubField.sup_right (k i)) small
  rw [← (N.act (Z.real (3 * i))⁻¹).dist_eq (N.act.mem _ mem) (stable.le u)] at d
  exact ⟨_, stable.act_mem (Z.real (3 * i))⁻¹ u, by simpa [mem, N.act.one_apply] using d⟩

end IsBase

end LanglandsGroupTheory.Constants
