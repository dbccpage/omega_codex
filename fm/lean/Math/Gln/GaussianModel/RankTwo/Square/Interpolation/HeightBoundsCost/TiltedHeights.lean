import Gln.GaussianModel.RankTwo.Square.Functions
import Gln.GaussianModel.RankTwo.Square.Kernels.Flow
import Gln.GaussianModel.Foundations.Integers.GaloisExtensions.ExactCovers
import Gln.GaussianModel.MaassForms.RichFields.RichSubfields

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology Real

variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {P P' : SubField L} {X X' Z Z' : L.Sub ι} {Y : L.Sub κ} {E E' : L.Sub Unit} {a b c d w : ℝ}

def fee (a b : ℝ) (Z X : L.Sub ι) : ℝ := ht Z + |a| * exc X Z + |b| * exc Z X

def tilt (P : SubField L) (a b : ℝ) (X : L.Sub ι) : ℝ := ⨅ Z : {Z : L.Sub ι // P Z ∧ Bdl Z}, fee a b Z.1 X

instance : Nonempty {Z : L.Sub ι // P Z ∧ Bdl Z} := ⟨⊤, P.top, Bdl.top⟩

theorem tiltedHeight_nonneg₂ (z : Bdl Z) (a b X) : 0 ≤ fee a b Z X := by grw [fee, ← ht_nonneg z, ← exc_nonneg, ← exc_nonneg]; simp
theorem perturbedHeight_same : fee b b Z X = ht Z + |b| * dist Z X := by rw [fee, dist_eq_excess_add_excess]; ring

theorem perturbedHeight_le_add (a b) (Z X X' : L.Sub ι) : fee a b Z X ≤ fee a b Z X' + |a| * exc X X' + |b| * exc X' X := by
  unfold fee; linear_combination |a| * excess_triangle₄ X X' Z + |b| * excess_triangle₄ Z X' X

theorem perturbedHeight_sup_add_inf (z : Bdl Z) (z' : Bdl Z') (a b X X') : fee a b (Z ⊔ Z') (X ⊔ X') + fee a b (Z ⊓ Z') (X ⊓ X') ≤ fee a b Z X + fee a b Z' X' := by
  have k (Z Z' X X' : L.Sub ι) := sum_excess_sorted_le₂ (fun i => if i = 0 then Z else Z') (fun i => if i = 0 then X else X') 2
  simp [Finset.sum_range_succ, sorted_succ] at k
  unfold fee; linear_combination ht_sup_add_inf z z' + |a| * k X X' Z Z' + |b| * k Z Z' X X'

theorem perturbedHeight_perm (z : Bdl Z) (g) : fee a b (perm g Z) (perm g X) = fee a b Z X := by simp [fee, ht_perm g z]

theorem tilt_le (p : P Z) (z : Bdl Z) (a b X) : tilt P a b X ≤ fee a b Z X :=
  ciInf_le (f := fun Z : {Z : L.Sub ι // P Z ∧ Bdl Z} => fee a b Z.1 X) ⟨0, Set.forall_mem_range.2 fun Z => tiltedHeight_nonneg₂ Z.2.2 ..⟩ ⟨Z, p, z⟩

theorem le_tilt (h : ∀ Z, P Z → Bdl Z → c ≤ fee a b Z X) : c ≤ tilt P a b X := le_ciInf fun Z => h _ Z.2.1 Z.2.2

@[simp] theorem tilt_nonneg (P a b) (X : L.Sub ι) : 0 ≤ tilt P a b X := le_tilt fun _ _ z => tiltedHeight_nonneg₂ z ..
theorem tilt_le_ht (p : P X) (x : Bdl X) (a b) : tilt P a b X ≤ ht X := by simpa [fee] using tilt_le p x a b X
theorem tilt_le_rk (P a b) (X : L.Sub ι) : tilt P a b X ≤ |a| * rk X := by simpa [fee, excess_eq_zero₂.2 bot_le] using tilt_le (P.toClass.bot) Bdl.bot a b X
theorem tilt_le_card (P a b) (X : L.Sub ι) : tilt P a b X ≤ |a| * Nat.card ι := by grw [tilt_le_rk, rk_le_card]
theorem tilt_neutral (p : P X) (n : Neutral X) : tilt P a b X = 0 := ((tilt_le_ht p n.1 a b).trans n.2.le).antisymm (tilt_nonneg ..)
@[simp] theorem tilt_top : tilt P a b (⊤ : L.Sub ι) = 0 := tilt_neutral P.top Neutral.top
@[simp] theorem tilt_bot : tilt P a b (⊥ : L.Sub ι) = 0 := tilt_neutral P.toClass.bot Neutral.bot
theorem tilt_anti (l : P' ≤ P) : tilt P a b X ≤ tilt P' a b X := le_tilt fun _ p z => tilt_le (l p) z ..
theorem tilt_mono (l : |a| ≤ |c|) (k : |b| ≤ |d|) : tilt P a b X ≤ tilt P c d X := le_tilt fun Z p z => by grw [tilt_le p z, fee, fee, l, k] <;> simp

theorem tilt_le_add (P a b) (X X' : L.Sub ι) : tilt P a b X ≤ tilt P a b X' + (|a| + |b|) * dist X X' := sub_le_iff_le_add.1 <| le_tilt fun Z p z => by
  grw [tilt_le p z, perturbedHeight_le_add a b Z X X', excess_le_dist₂, excess_le_dist₂, dist_comm X']; linarith

@[fun_prop] theorem continuous_tilt : Continuous (tilt P a b : L.Sub ι → ℝ) := (LipschitzWith.of_le_add_mul' _ (tilt_le_add P a b)).continuous

theorem le_mul_tilt (i : Indep X Y) (n : 0 ≤ c) (h : ∀ Z, P Z → Bdl Z → Indep Z Y → d ≤ c * fee a b Z X) : d ≤ c * tilt P a b X := by
  rw [tilt, Real.mul_iInf_of_nonneg n]
  refine le_ciInf fun ⟨Z, p, z⟩ => ?_
  obtain ⟨S, T, -, t, k, x, y⟩ := i.exists_countable
  obtain ⟨g, e, o⟩ := Maass.exists_perm_off t (On.mono x k.subset_compl_right) Z
  have := h _ (P.perm_mem g p) ((subbundle_perm_iff g).2 z) (On.indep_compl y o).symm
  rwa [← e, perturbedHeight_perm z] at this

theorem tilt_sup_add_inf (P a b) (X X' : L.Sub ι) : tilt P a b (X ⊔ X') + tilt P a b (X ⊓ X') ≤ tilt P a b X + tilt P a b X' :=
  sub_le_iff_le_add.1 <| le_tilt fun Z p z => sub_le_comm.1 <| le_tilt fun Z' p' z' => by
    grw [tilt_le (P.toClass.sup p p') (Bdl.sup z z'), tilt_le (P.inf p p') (Bdl.inf z z'), perturbedHeight_sup_add_inf z z']; simp

theorem tilt_sup_le : tilt P a b (X ⊔ X') ≤ tilt P a b X + tilt P a b X' := by linarith [tilt_sup_add_inf P a b X X', tilt_nonneg P a b (X ⊓ X')]
theorem tilt_inf_le : tilt P a b (X ⊓ X') ≤ tilt P a b X + tilt P a b X' := by linarith [tilt_sup_add_inf P a b X X', tilt_nonneg P a b (X ⊔ X')]

theorem tilt_map_le (f : Mat ι κ) : tilt P a b (X.map f) ≤ tilt P a b X := le_tilt fun Z p z => by
  grw [tilt_le (P.map (f := f) p) (Bdl.map z), fee, fee, ht_map_le f z, excess_map_le₃, excess_map_le₃]

theorem tilt_comap_le (f : Mat κ ι) : tilt P a b (X.comap f) ≤ tilt P a b X := le_tilt fun Z p z => by
  grw [tilt_le (P.comap (f := f) p) (Bdl.comap z), fee, fee, ht_comap_le f z, excess_comap_le₄, excess_comap_le₄]

@[simp] theorem tilt_perm (g) : tilt P a b (perm g X) = tilt P a b X := by
  have k g (X : L.Sub ι) : tilt P a b (perm g X) ≤ tilt P a b X := le_tilt fun Z p z => by grw [tilt_le (P.perm_mem g p) ((subbundle_perm_iff g).2 z), perturbedHeight_perm z]
  exact (k g X).antisymm (by simpa [← perm_mul] using k g⁻¹ (perm g X))

theorem tilt_eq_hp : tilt ⊤ a b X = |a| * rk X - Rules.hp (|a| + |b|) X |a| := by
  have e Z : fee a b Z X = |a| * rk X - (-ht Z - |(|a| + |b|)| * exc Z X + |a| * rk Z) := by rw [abs_of_nonneg (a := |a| + |b|) (by positivity), fee, excess_swap₂]; ring
  exact le_antisymm (by grw [tilt_le SubField.top_apply (Rules.subbundle_smoothing (|a| + |b|) X |a|), e, Rules.hp_eq]) (le_tilt fun Z _ z => by grw [e, Rules.le_hp z])

theorem sum_tilt_sorted_le (P a b) (X : ℕ → L.Sub ι) (j) : ∑ r ∈ .range j, tilt P a b (sorted X j (r + 1)) ≤ ∑ i ∈ .range j, tilt P a b (X i) :=
  sum_sorted_le (fun _ => True) _ (fun _ => id) (fun _ => id) (fun _ _ => tilt_sup_add_inf ..) fun _ _ => trivial

theorem mul_tilt_le_layer (i : Indep X E) (i' : Indep X E') : (rk E - rk E') * tilt P a b X ≤ tilt P a b (E'.pow ι ⊔ X ⊓ E.pow ι) := by
  obtain ⟨S, T, cS, cT, d, oX, o⟩ := (show Indep X (E.prod E') by indep).exists_countable
  have oE : On T E := by simpa using (On T).map (f := .fst) o
  have oE' : On T E' := by simpa using (On T).map (f := .snd) o
  obtain ⟨g, c, -⟩ := exists_copies ℕ cS cT cS d
  set s := tilt P a b X
  set w := (|a| + |b|) * Nat.card ι
  set N := sorted fun a => perm (g a) (E'.pow ι ⊔ X ⊓ E.pow ι)
  have near {j r} (l : r < j) : dist X (N j (r + 1)) ≤ Nat.card ι * (1 - binTail (rk E) j (r + 1)) + Nat.card ι * binTail (rk E') j (r + 1) := by
    simp only [N, Hom.map_sup, Hom.map_inf, Lax.map_pow, On.fixed oX (c.fix _), dist_eq_excess_add_excess]
    rw [← c.rk_sorted oE, ← c.rk_sorted oE', ← rk_pow]
    gcongr
    · grw [← rk_le_card X]
      · rw [← exc_pow_eq_rk_mul_one_sub (.symm (.sorted fun a _ => (c.indep_shared oX oE a).symm))]
        refine (excess_mono₃ le_rfl (sorted_mono (fun _ _ => le_sup_right) _)).trans ?_
        grw [sorted_inf_pow (fun a _ => c.indep_shared oX oE a) (by positivity), excess_inf_le₂, excess_self₃, zero_add]
      · exact sub_nonneg.2 (rk_le_one _)
    · grw [sorted_mono (Y := fun a => X ⊔ (perm (g a) E').pow ι) fun _ _ => by order,
        sorted_sup_pow (fun a _ => c.indep_shared oX oE' a) l, excess_sup_le₂, excess_self₃, zero_add, excess_le_rk₂]
  have e0 := sub_nonneg.2 (rk_le_one E)
  have e1 := sub_le_self 1 (rk_nonneg E)
  refine le_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun ε => (rk E - rk E') * s - ε * (2 * (s + w)))
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) (eventually_nhdsWithin_of_forall fun ε e => ?_)
  obtain ⟨j, j0, k⟩ := ((eventually_gt_atTop 0).and (eventually_sum_min_binTail e)).exists
  have key : ∀ r ∈ Finset.range j, s ≤ tilt P a b (N j (r + 1)) + min s (w * binTail (1 - rk E) j (j - 1 - r + 1)) + min s (w * binTail (rk E') j (r + 1)) := fun r m => by
    have l := Finset.mem_range.1 m
    have : s ≤ tilt P a b (N j (r + 1)) + w * (1 - binTail (rk E) j (r + 1)) + w * binTail (rk E') j (r + 1) := by
      linear_combination tilt_le_add P a b X (N j (r + 1)) + (|a| + |b|) * near l
    rw [one_sub_binTail, show j + 1 - (r + 1) = j - 1 - r + 1 by omega] at this
    have w0 : 0 ≤ w := by positivity
    simp only [min_def]
    split_ifs <;> linarith [tilt_nonneg P a b X, tilt_nonneg P a b (N j (r + 1)), mul_nonneg w0 (binTail_nonneg e0 e1 j (j - 1 - r + 1)),
      mul_nonneg w0 (binTail_nonneg (rk_nonneg E') (rk_le_one E') j (r + 1))]
  have sum := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib] at sum
  grw [Finset.sum_range_reflect fun r => min s (w * binTail (1 - rk E) j (r + 1)), sum_tilt_sorted_le, k _ s w e0 e1 (tilt_nonneg ..) (by positivity),
    k _ s w (rk_nonneg _) (rk_le_one _) (tilt_nonneg ..) (by positivity)] at sum
  simp only [tilt_perm, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
  exact le_of_mul_le_mul_left (by linarith) (Nat.cast_pos.2 j0)

theorem mul_tilt_le_inf (i : Indep X E) : rk E * tilt P a b X ≤ tilt P a b (X ⊓ E.pow ι) := by simpa [rk_bot] using mul_tilt_le_layer (P := P) (a := a) (b := b) i .bot_right

theorem mul_tilt_le_sup (i : Indep X E) : (1 - rk E) * tilt P a b X ≤ tilt P a b (X ⊔ E.pow ι) := by
  simpa [sup_comm] using mul_tilt_le_layer (P := P) (a := a) (b := b) .top_right i

theorem tilt_sup_pow_le (p : P E) (e : Bdl E) (i : Indep X E) : tilt P a b (X ⊔ E.pow ι) ≤ (1 - rk E) * tilt P a b X + Nat.card ι * ht E :=
  sub_le_iff_le_add.1 <| le_mul_tilt i (sub_nonneg.2 (rk_le_one E)) fun Z q z j => by
    grw [tilt_le (Z := Z ⊔ E.pow ι) (by in_class) (by in_class), fee, fee, ht_sup_pow z e, excess_sup_pow₂ j i, excess_sup_pow₂ i j]
    linarith [mul_nonneg (rk_nonneg Z) (ht_nonneg e)]

theorem tilt_pack {Φ : L.Sub (ι ⊕ Unit)} (k : IsPacking Φ) (n : Neutral Φ) (p : P Φ) (i : Indep X Φ) : tilt P a b (pack Φ X) = (Nat.card ι : ℝ)⁻¹ * tilt P a b X := by
  refine le_antisymm (le_mul_tilt i (by positivity) fun Z q z j => ?_) ?_
  · grw [tilt_le (P.toClass.pack p q) (Bdl.pack n.1 z), fee, fee, k.ht_pack n z, k.excess_pack_eq_div_card j i, k.excess_pack_eq_div_card i j]
    exact le_of_eq (by ring)
  · grw [← k.rk_base, mul_tilt_le_inf i.base, ← k.packs.unpack_pack]
    refine le_tilt fun Z q z => (tilt_le (P.toClass.unpack p q) (Bdl.unpack n.1 z) ..).trans ?_
    simp only [fee, k.packs.ht_unpack n z, k.packs.exc_unpack_unpack, le_rfl]

class ExactField (P : SubField L) : Prop where
  tilt_eq {ι : Type} [Finite ι] {X : L.Sub ι} : P X → ∀ a b, tilt P a b X = tilt ⊤ a b X

instance : ExactField (⊤ : SubField L) := ⟨fun _ _ _ => rfl⟩

theorem exactField_of_smoothing (c : constants L ≤ P) (h : ∀ X : L.Sub Unit, P X → ∀ b w, P (Rules.smoothing b X w)) : ExactField P := by
  refine ⟨fun {ι _ X} x a b => le_antisymm ?_ (tilt_anti le_top)⟩
  obtain _ | _ := isEmpty_or_nonempty ι
  · grw [tilt_le_card]; simp
  obtain ⟨S, s, o⟩ := exists_on X
  obtain ⟨Φ, k, n, n', o'⟩ := exists_fresh_packing L ι s
  have p : P Φ := c ⟨n, n'⟩
  have i := On.indep_compl o o'
  rw [← mul_le_mul_iff_right₀ (inv_pos.2 (Nat.cast_pos.2 (Nat.card_pos (α := ι)))), ← tilt_pack k ⟨n, n'⟩ p i, ← tilt_pack k ⟨n, n'⟩ SubField.top_apply i]
  grw [tilt_le (h _ (P.toClass.pack p x) (|a| + |b|) |a|) (Rules.subbundle_smoothing ..), tilt_eq_hp, Rules.hp_eq, abs_of_nonneg (a := |a| + |b|) (by positivity), fee, excess_swap₂]
  linarith

namespace ExactField
variable [ExactField P] (x : P X)
include x

theorem smoothing_mem (n : 0 ≤ w) (l : w < b) : P (Rules.smoothing b X w) := by
  let S := (Rules.inside ⊤).price X b
  have near v (n : 0 ≤ v) (l : v ≤ b) ε (e : 0 < ε) : ∃ Z, P Z ∧ S.P Z ∧ S.gap v Z ≤ ε := by
    obtain ⟨⟨Z, p, z⟩, h⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (tilt P v (b - v) X) e)
    refine ⟨Z, p, ⟨z, le_top⟩, (?_ : Rules.hp b X v - (-ht Z - |b| * exc Z X + _) ≤ ε)⟩
    rw [tilt_eq x, tilt_eq_hp, fee, excess_swap₂, abs_of_nonneg n, abs_of_nonneg (sub_nonneg.2 l), add_sub_cancel] at h
    rw [abs_of_nonneg (n.trans l)]; linarith
  refine (P.closed _).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
  obtain ⟨u, d, k, k'⟩ := (((Metric.tendsto_nhds.1 (S.tendsto_best w) _ (half_pos e)).filter_mono (nhdsWithin_mono w Set.Ioi_subset_Ici_self)).and (Ioo_mem_nhdsGT l)).exists
  have := sub_pos.2 k
  obtain ⟨Z, p, z, g⟩ := near ((w + u) / 2) (by linarith) (by linarith) ((u - w) * ε / 8) (by positivity)
  refine ⟨Z, p, lt_of_mul_lt_mul_left (?_ : _ * (exc (S.best w) Z + exc Z (S.best w)) < _) this.le⟩
  linear_combination 2 * (S.mul_excess_le_gap_add_gap (S.best_mem w) z w ((w + u) / 2) + S.mul_excess_le_gap_add_gap z (S.best_mem u) ((w + u) / 2) u + S.gap_best w + S.gap_best u) + 4 * g +
    (u - w) * (excess_triangle₄ Z (S.best u) (S.best w) + excess_le_dist₂ (S.best u) (S.best w) + d)

theorem peak_mem (n : 0 ≤ w) : P (Rules.peak X w) := (P.closed _).mem_of_tendsto (Rules.tendsto_smoothing X w)
  ((tendsto_natCast_atTop_atTop.eventually_gt_atTop w).mono fun _ => smoothing_mem x n)

end ExactField

variable [HasCopies L] {Θ : Integers.Theta L}

instance : ExactField Θ.field := by
  obtain ⟨L₁, _, ⟨Λ⟩⟩ := GaussianFoundations.Limit.exists_power L
  obtain ⟨b, f, -, ⟨W⟩⟩ := Θ.code.exists_windows
  have rich : Probe.Rich b Neutral fun t => Λ.emb (Θ.A (posFlow.out t)) := W.rich f ⟨Λ.1, Nat.hyperfilter_le_atTop⟩ fun _ => Λ.to_emb _
  obtain ⟨L₂, _, ψ, keeps, s, h⟩ := RichFamilyGivesCurve.out rich (Θ.map Λ.emb.weak).faithful.injective
    fun u _ g z _ n => (Θ.map Λ.emb.weak).code.rk_translate g z n u
  obtain ⟨c, e, const, -⟩ := h
  replace keeps := keeps.comp Λ.keeps
  specialize s (Λ.hasSwaps_neutral fun _ => HasCopies.swaps)
  replace e t : c.A t = ψ.comp Λ.emb (Θ.A (posFlow.out t)) := congrFun e t
  have alg : Θ.field ≤ .preimage (ψ.comp Λ.emb).toFieldEmbedding ⟨c.Alg, c.closed_alg, fun _ _ => c.alg_perm.2⟩ :=
    fieldOf_le.2 ⟨fun _ _ _ n => c.alg_of_const (const (Λ.emb.neutral_iff.2 n)), fun t => by have := c.alg_code (posFlow.of t); rwa [e] at this⟩
  generalize ψ.comp Λ.emb = φ at keeps e alg
  have above : c.Alg ≤ φ.above Θ.field.toClass := c.alg_le (φ.closed_above Θ.field.closed) (fun _ _ _ h => φ.neutral_le_above Θ.constants_le (c.C.neutral h))
    fun g z => by rw [e, ← φ.map_perm]; exact φ.above_self (Θ.field.perm_mem g (Θ.mem _))
  refine exactField_of_smoothing Θ.constants_le fun X x b w => φ.mem_of_above keeps s (above ?_)
  rw [GaussianFoundations.Integers.Twist.ext_smoothing _ keeps s]
  exact c.alg_smoothing (alg x) b w

theorem tilt_tr (x : Θ.field X) (t : Posn) (a b) : tilt ⊤ (exp t.1 * a) (exp t.1 * b) (Θ.tr t X) = exp t.1 * tilt ⊤ a b X := by
  have k {X : L.Sub ι} (x : Θ.field X) (t : Posn) a b : tilt ⊤ (exp t.1 * a) (exp t.1 * b) (Θ.tr t X) ≤ exp t.1 * tilt ⊤ a b X :=
    ExactField.tilt_eq x a b ▸ le_mul_tilt (Y := (⊤ : L.Sub Unit)) .top_right (exp_pos t.1).le fun Z p z _ => by
      grw [tilt_le SubField.top_apply (Θ.bundle_transport t p z), fee, fee, Θ.ht_tr t p z, (Θ.tr t).exc_apply_apply p x, (Θ.tr t).exc_apply_apply x p, abs_mul, abs_mul, abs_exp]
      linarith
  refine (k x t a b).antisymm ?_
  simpa only [Θ.tr_neg_tr t x, Prod.fst_neg, exp_neg, inv_mul_cancel_left₀ (exp_ne_zero t.1), le_inv_mul_iff₀ (exp_pos t.1)] using k (Θ.tr_mem t x) (-t) (exp t.1 * a) (exp t.1 * b)

end RankTwoForms.Square
