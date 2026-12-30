import Gln.GaussianModel.Foundations.Moduli.Tripod.Truncation
import Gln.GaussianModel.Foundations.Moduli.Tripod.NearlyEqualRanks

noncomputable section
namespace GaussianFoundations.Moduli.Tripod
open Lin.Sub Set Filter Galois
open Lines (Flags Ind Space shiftEmb leftHalf rightHalf)
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {A A' : Flags Ω} {T t δ : ℝ} {k : ℕ} {F : Finset A.space.I} {F' : Finset A'.space.I}

abbrev half (s : Site ↪ Site) (A : Flags Ω) (F : Finset A.space.I) := (truncate A F).map (shiftEmb Ω s ·)

theorem half_eq (h : A.IsTripod) (s F) : ∃ g, half s A F = (truncate A F).map (perm g ·) :=
  let ⟨_, c, o⟩ := (valid_truncate h F).exists_on
  (Site.exists_extend c s.injective.injOn).imp fun _ e => o.map_congr fun _ o => (Lines.isShift s).eq o e

theorem half_on (s F) : (half s A F).In (On (range s)) :=
  have k (X : Ind Ω A.space.I) : On (range s) (shiftEmb Ω s (X.on F)) := by simpa using Ind.on_shift s X F
  ⟨k _, fun _ => ⟨k _, k _, k _⟩⟩

theorem close_half (h : A.IsTripod) (h' : A'.IsTripod) : (half leftHalf A F).Close δ (half rightHalf A' F') ↔ (truncate A F).Close δ (truncate A' F') := by
  obtain ⟨g, e⟩ := half_eq h leftHalf F; obtain ⟨g', e'⟩ := half_eq h' rightHalf F'; simp only [e, e', Rough.close_perm_left, Rough.close_perm_right]

variable (T k F F') in
structure View : Prop where
  a : A.IsTripod
  a' : A'.IsTripod
  u : Cut (range leftHalf) (half leftHalf A F) T k
  v : Cut (range leftHalf)ᶜ (half rightHalf A' F') T k
  left : Within (A.deg T) F
  right : Within (A'.deg T) F'

theorem eventually_view (h : A.IsTripod) (h' : A'.IsTripod) (p : 0 < T) (q : 0 < k) :
    ∀ᶠ F : Finset A.space.I × Finset A'.space.I in atTop ×ˢ atTop, View T k F.1 F.2 :=
  (((eventually_near h (tolerance_pos₂ p q)).and (eventually_within (h.isSpace T))).prod_mk
    ((eventually_near h' (tolerance_pos₂ p q)).and (eventually_within (h'.isSpace T)))).mono fun _ ⟨a, b⟩ =>
    ⟨h, h', ⟨p, q, half_on .., a.1.map _⟩, ⟨p, q, (half_on ..).on Lines.isCompl_halves.compl_eq.ge, b.1.map _⟩, a.2, b.2⟩

variable (F F') in
def down (Y : (A.space.tens A'.space).Sub) : Ω.Sub (F × F') := Ind.part (I := A.space.I × A'.space.I) Y.1 (Prod.map Subtype.val Subtype.val)

theorem le_down {y : A.space.Sub} {z : A'.space.Sub} {Y} (l : y.tens z ≤ Y) :
    (shiftEmb Ω leftHalf (y.1.on F)).tens (shiftEmb Ω rightHalf (z.1.on F')) ≤ down F F' Y :=
  (Ind.part_tens _ _ Subtype.val_injective Subtype.val_injective).ge.trans (Ind.part_mono (le_sup_right.trans ((Space.Sub.val_tens y z).ge.trans l)) _)

namespace View
variable (w : View T k F F') (Y Z : (A.space.tens A'.space).Sub)
local notation "B" => Lin.Sub.tens (Rough.A (half leftHalf A F) T) (Rough.A (half rightHalf A' F') T)
local notation "N" => Rough.null (half leftHalf A F) (half rightHalf A' F')

abbrev P := w.u.plane w.v

def ind : (w.u.prod w.v).Sub := ⟨B ⊓ down F F' Y ⊔ N, trivial, le_sup_right, sup_le_sup_right inf_le_left _⟩

theorem ind_mono : Monotone w.ind := fun _ _ l => sup_le_sup_right (inf_le_inf_left B (Ind.part_mono l _)) _

include w in
private theorem cut : (B ⊓ down F F' Z ⊔ N) ⊓ (B ⊓ down F F' Y) = B ⊓ down F F' Y ⊓ down F F' Z := by
  suffices h : N ⊓ B ≤ down F F' Z by rw [← inf_assoc, sup_inf_assoc_of_le _ inf_le_left, sup_eq_left.2 (le_inf inf_le_right h), inf_right_comm]
  rw [tens, ← inf_assoc, Rough.null, sup_inf_assoc_of_le _ (left_mono (w.u.near.le_A T)), sup_comm,
    sup_inf_assoc_of_le _ (inf_le_left.trans (right_mono (w.v.near.le_A T))), inf_comm]
  exact sup_le (le_down (y := A.deg T) (z := ⊥) (by simp)) (le_down (y := ⊥) (z := A'.deg T) (by simp))

theorem ind_inf : w.ind (Y ⊓ Z) = w.ind Y ⊓ w.ind Z := RankedSubquotient.Sub.ext <| by
  simp only [RankedSubquotient.val_inf, ind]; rw [inf_comm (_ ⊔ _), ← inf_sup_assoc_of_le _ le_sup_right, cut w, inf_assoc]
  exact congrArg (B ⊓ · ⊔ N) (Ind.part_inf ..)

theorem excess_eq : ((A.deg T).tens (A'.deg T) ⊓ Y).excess Z = .ofReal (A.unit * A'.unit * (T ^ 2 * exc (w.ind Y) (w.ind Z))) := by
  have e : exc (w.ind Y).1 (w.ind Z).1 = exc (B ⊓ down F F' Y) (down F F' Z) := by
    rw [excess_eq_rank_sub_rank_inf₂ _ (down ..), ← cut w, inf_comm (_ ⊔ _), ← excess_eq_rank_sub_rank_inf₂]; simp only [exc, ind, ← sup_sup_distrib_right]; rw [sup_assoc]
  rw [← w.u.excess_val_div_unit w.v, e]; erw [mul_div_cancel₀ _ (mul_pos w.a.unit_pos w.a'.unit_pos).ne']
  let b : Ind Ω (A.space.I × A'.space.I) := A.space.bot.tens A'.space.top ⊔ A.space.top.tens A'.space.bot
  have top : b ⊔ (A.deg T).1.tens (A'.deg T).1 = b ⊔ .of (Prod.map Subtype.val Subtype.val) B := by
    have k : Ind.of (Prod.map Subtype.val Subtype.val) B = (Ind.of Subtype.val ((A.deg T).1.on F)).tens (.of Subtype.val ((A'.deg T).1.on F')) := by
      simp only [Ind.tens_eq, Ind.map_of, Ind.of_cross_of Subtype.val_injective Subtype.val_injective]; rfl
    conv_lhs => rw [← w.left.eq, Ind.sup_tens, ← sup_assoc, sup_eq_left.2 (le_sup_of_le_left (Ind.tens_mono le_rfl (A'.deg T).2.2)), ← w.right.eq,
      Ind.tens_sup, ← sup_assoc, sup_eq_left.2 (le_sup_of_le_right (Ind.tens_mono ((Ind.of_part_le ..).trans (A.deg T).2.2) le_rfl)), ← k]
  have key (Y Z : Ind Ω (A.space.I × A'.space.I)) (y : b ≤ Y) (z : b ≤ Z) : ((b ⊔ (A.deg T).1.tens (A'.deg T).1) ⊓ Y).excess Z =
      .ofReal (exc (B ⊓ Y.part (Prod.map Subtype.val Subtype.val)) (Z.part (Prod.map Subtype.val Subtype.val))) := by
    rw [top, sup_inf_assoc_of_le _ y, Ind.isExcess.sup_eq, Ind.isExcess.of_le (le_sup_of_le_right z), zero_add, ← Ind.of_inf_part, Ind.excess_of]
  exact (congrArg (fun X => Ind.excess (X ⊓ Y.1) Z.1) (Space.Sub.val_tens ..)).trans (key Y.1 Z.1 Y.2.1 Z.2.1)

section
variable {y : A.space.Sub} {z : A'.space.Sub} {a : w.u.toRankedSubquotient.Sub} {b : w.v.toRankedSubquotient.Sub}
  (e : a.1 = (half leftHalf A F).A T ⊓ shiftEmb Ω leftHalf (y.1.on F)) (e' : b.1 = (half rightHalf A' F').A T ⊓ shiftEmb Ω rightHalf (z.1.on F'))
include e e'

theorem le_ind : w.P.l a ⊓ w.P.r b ≤ w.ind (y.tens z) :=
  (w.u.val_l_r w.v a b).trans_le (sup_le_sup_right (by rw [e, e', tens_inf]; exact inf_le_inf_left _ (le_down le_rfl)) _)

theorem ind_box : w.P.l a ⊔ w.P.r b = w.ind (y.tens ⊤ ⊔ .tens ⊤ z) := by
  have top (s) (A : Flags Ω) (F) : (half s A F).A T = (half s A F).A T ⊓ shiftEmb Ω s ((⊤ : A.space.Sub).1.on F) :=
    left_eq_inf.2 ((shiftEmb Ω s).mono (Ind.part_mono (A.deg T).2.2 _))
  refine eq_of_le_of_rk_le (sup_le ?_ ?_) ?_
  · simpa using (w.le_ind (b := ⊤) e (top ..)).trans (w.ind_mono (le_sup_left (b := .tens ⊤ z)))
  · simpa using (w.le_ind (a := ⊤) (top ..) e').trans (w.ind_mono (le_sup_right (a := y.tens ⊤)))
  have t : w.ind ⊤ = ⊤ := by simpa using w.le_ind (a := ⊤) (b := ⊤) (top ..) (top ..)
  have : exc ⊤ (w.ind (y.tens ⊤ ⊔ .tens ⊤ z)) = exc ⊤ a * exc ⊤ b := by
    have k {s S} {A : Flags Ω} {F} {u : Cut S (half s A F) T k} {a : u.toRankedSubquotient.Sub} {Y} (e : a.1 = (half s A F).A T ⊓ shiftEmb Ω s Y) :
        exc ⊤ a = exc ((A.deg T).1.on F) Y / (A.unit * T) := by
      rw [RankedSubquotient.exc_eq_div_unit, excess_of_ge₂ (show a.1 ≤ (⊤ : u.toRankedSubquotient.Sub).1 from a.4), e, ← (shiftEmb Ω s).excess_hom_eq, excess_eq_rank_sub_rank_inf₂]; rfl
    have r := w.excess_eq ⊤ (y.tens ⊤ ⊔ .tens ⊤ z); have := w.a.unit_pos; have := w.a'.unit_pos; have := w.u.pos
    rw [inf_top_eq, Space.Sub.excess_tens, w.left.excess, w.right.excess, ← ENNReal.ofReal_mul (exc_nonneg ..), t,
      ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (by simp) (by simp)) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (by simp)))] at r
    rw [k e, k e', div_mul_div_comm, r]; field_simp
  have r := (congrArg rk w.P.l.map_top').symm.trans (w.P.rk_l ⊤); simp only [excess_of_ge₂ le_top] at this; rw [Plane.rk_sup]; linarith

end

theorem ind_bot : w.ind ⊥ = ⊥ := by
  simpa using (w.ind_box (y := ⊥) (z := ⊥) (a := ⊥) (b := ⊥) (right_eq_inf.2 (w.u.near.le_A T)) (right_eq_inf.2 (w.v.near.le_A T))).symm

theorem ind_total {y : ℝ → A.space.Sub} {z : ℝ → A'.space.Sub} {a : ℝ → w.u.toRankedSubquotient.Sub} {b : ℝ → w.v.toRankedSubquotient.Sub}
    (e : ∀ t, (a t).1 = (half leftHalf A F).A T ⊓ shiftEmb Ω leftHalf ((y (T * t)).1.on F))
    (e' : ∀ t, (b t).1 = (half rightHalf A' F').A T ⊓ shiftEmb Ω rightHalf ((z (T * t)).1.on F'))
    (h : Monotone y ∧ Monotone z ∨ Antitone y ∧ Antitone z) (t) : (∀ s ∈ Icc 0 t, w.P.l (a s) ⊓ w.P.r (b (t - s)) ≤ w.ind (Flags.total y z (T * t))) ∧
      w.ind (Flags.total y z (T * t)) ≤ stair (12 * k ^ 2) (fun s => w.P.l (a s)) (fun s => w.P.r (b s)) t := by
  have key (s) : w.ind (Flags.total y z (T * t)) ≤ w.P.l (a s) ⊔ w.P.r (b (t - s)) := (w.ind_box (e _) (e' _)).ge.trans' <| w.ind_mono <|
    have l : Monotone fun X : A.space.Sub => X.tens (⊤ : A'.space.Sub) := fun _ _ _ => by dsimp only; gcongr
    have r : Monotone fun X : A'.space.Sub => (⊤ : A.space.Sub).tens X := fun _ _ _ => by dsimp only; gcongr
    iSup_le fun c => by
      simpa only [mul_sub, Function.comp, Space.Sub.tens_inf_tens, inf_top_eq, top_inf_eq]
        using box_le (h.imp (.imp l.comp r.comp) (.imp l.comp_antitone r.comp_antitone)) c (T * s) (T * t)
  exact ⟨fun s _ => (w.le_ind (e _) (e' _)).trans (w.ind_mono (le_iSup_of_le (T * s) (by rw [mul_sub]))),
    Finset.le_inf fun s _ => le_inf (key s) ((key (t - s)).trans (by rw [sub_sub_cancel, sup_comm]))⟩

theorem ind_R (m : t ∈ Icc 0 1) : w.ind (Flags.total A.deg A'.deg (T * t)) ≤ w.P.R t ∧
    exc (w.P.R t) (w.ind (Flags.total A.deg A'.deg (T * t))) ≤ 2 * (k : ℝ)⁻¹ ^ 2 := by
  obtain ⟨a, b : _ ≤ w.P.R t⟩ := w.ind_total (y := A.deg) (z := A'.deg) w.u.val_A w.v.val_A (.inl ⟨w.a.mono, w.a'.mono⟩) t
  exact ⟨b, by linarith [excess_of_ge₂ b, w.P.tri_le_rk m.2 a, w.P.rk_R_le m.2, mesh (k := k)]⟩

theorem ind_X (m : t ∈ Icc 0 1) : w.ind (Flags.total A.x A'.x (T * t)) ≤ w.P.X t ∧
    exc (w.P.X t) (w.ind (Flags.total A.x A'.x (T * t))) ≤ 2 * (k : ℝ)⁻¹ ^ 2 := by
  obtain ⟨a, b : _ ≤ w.P.X t⟩ := w.ind_total (y := A.x) (z := A'.x) w.u.val_x w.v.val_x (.inr ⟨w.a.flag_x.anti, w.a'.flag_x.anti⟩) t
  have := w.P.swap.rk_M_le m; rw [Plane.swap_M] at this
  exact ⟨b, by linarith [excess_of_ge₂ b, w.P.swap.sub_tri_le_rk m a, mesh (k := k)]⟩

theorem ind_M (m : t ∈ Icc 0 1) : w.ind (Flags.total A.m A'.m (T * t)) ≤ w.P.M t ∧
    exc (w.P.M t) (w.ind (Flags.total A.m A'.m (T * t))) ≤ 2 * (k : ℝ)⁻¹ ^ 2 := by
  obtain ⟨a, b : _ ≤ w.P.M t⟩ := w.ind_total (y := A.m) (z := A'.m) w.u.val_m w.v.val_m (.inr ⟨w.a.flag_m.anti, w.a'.flag_m.anti⟩) t
  exact ⟨b, by linarith [excess_of_ge₂ b, w.P.sub_tri_le_rk m a, w.P.rk_M_le m, mesh (k := k)]⟩

end GaussianFoundations.Moduli.Tripod.View
