import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Minimisers

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {T U Q : Set Site} {X Y Z : K.Mod ι} {r c ε : ℝ}

section
variable {S G : K.Mod κ} {J : K.Mod (ι × κ)}

def hallLen' (T : Set Site) (S : K.Mod κ) (r : ℝ) (X : K.Mod ι) (J : K.Mod (ι × κ)) : ℝ :=
  ⨅ Y : {Y // Y ≤ X ∧ X ≲ Y ∧ Lies Tᶜ Y}, r * len X Y.1 + len (Y.1 ⊡ S) J

theorem hallLen'_le (S : K.Mod κ) (r : ℝ) (J) (i : Y ≤ X) (v : X ≲ Y := by within) (y : Lies Tᶜ Y := by sites) (l : 0 ≤ r := by positivity) :
    hallLen' T S r X J ≤ r * len X Y + len (Y ⊡ S) J :=
  ciInf_le_of_le ⟨0, Set.forall_mem_range.2 fun _ => add_nonneg (mul_nonneg l (len_nonneg ..)) (len_nonneg ..)⟩ ⟨Y, i, v, y⟩ le_rfl

theorem le_hallLen' (h : ∀ Y ≤ X, X ≲ Y → Lies Tᶜ Y → c ≤ r * len X Y + len (Y ⊡ S) J) (x : Lies Tᶜ X := by sites) : c ≤ hallLen' T S r X J :=
  @le_ciInf _ _ _ ⟨⟨X, le_rfl, .rfl, x⟩⟩ _ _ fun Y => h _ Y.2.1 Y.2.2.1 Y.2.2.2

theorem exists_hallLen'_eq (r : ℝ) (w : X ⊡ S ≲ J) (cT : T.Countable) (s : Lies T S := by sites) (x : Lies Tᶜ X := by sites) (l : 0 ≤ r := by positivity) :
    ∃ Y ≤ X, X ≲ Y ∧ (∀ U, Lies U X → Lies (T ∪ U) J → Lies U Y) ∧ r * len X Y + len (Y ⊡ S) J = hallLen' T S r X J := by
  obtain ⟨t, p, k⟩ := w.exists_pos
  have z := twist_le X p.le
  have W {Y} (i : Y ≤ X) (y : Lies Tᶜ Y) : Y ⊡ S ≲ J := (product_mono_left i).trans_within w
  have h : Submodular (Set.Icc (twist t X) X ∩ {Y | Lies Tᶜ Y}) fun Y => r * len X Y + len (Y ⊡ S) J := by
    refine ⟨⟨X, ⟨z, le_rfl⟩, x⟩, ⟨X, _, within_twist t X, Set.inter_subset_left⟩,
      fun a b => ⟨⟨le_sup_of_le_left a.1.1, sup_le a.1.2 b.1.2⟩, (Lies Tᶜ).sup a.2 b.2⟩,
      fun a b => ⟨⟨le_inf a.1.1 b.1.1, inf_le_of_left_le a.1.2⟩, (Lies Tᶜ).inf a.2 b.2⟩, ?_,
      fun c => ContinuousOn.preimage_isClosed_of_isClosed (continuousOn_of_len (r + frk S) ?_) (isClosed_Icc.inter (Lies.closed _)) isClosed_Iic,
      0, fun _ _ => add_nonneg (mul_nonneg l (len_nonneg ..)) (len_nonneg ..)⟩
    · rintro Y Z ⟨⟨_, i⟩, y : Lies _ _⟩ ⟨⟨_, j⟩, z : Lies _ _⟩
      rw [sup_product, inf_product]
      linear_combination len_submodular_left _ _ _ ((W i y).sup (W j z)) + r * len_modular_right i Z
    · rintro Y ⟨-, y : Lies _ _⟩ Z ⟨⟨_, j⟩, z : Lies _ _⟩ a b
      grw [len_triangle X Z Y, len_triangle _ _ _ (a.product .rfl) (W j z), len_product_left ..]
      linarith [mul_nonneg l (len_nonneg Y Z), mul_nonneg (fibreRank_nonneg S) (len_nonneg Z Y)]
  have lies {S} := h.lies_greatestMin (S := S)
  obtain ⟨⟨⟨lo, hi⟩, y : Lies _ _⟩, m⟩ := h.greatest
  generalize greatestMin (K := K) (ι := ι) _ _ = Y at lies lo hi y m
  refine ⟨Y, hi, ⟨t, lo⟩, fun U a b => ?_, (le_hallLen' fun Z i v o => ?_).antisymm (hallLen'_le S r J hi)⟩
  · obtain ⟨V, v, cV, a⟩ := Lies.exists_countable a; obtain ⟨V', v', cV', b⟩ := Lies.exists_countable b
    refine Lies.mono (Lies.inter y (lies (cT.union (cV.union cV')) ?_)) (by sites)
    rintro g f Z ⟨⟨i, j⟩, o⟩
    have e : move g X = X := Lies.fixed (by sites) f
    refine ⟨⟨⟨by simpa [e] using (move g).mono i, e ▸ (move g).mono j⟩, lies_move.2 (Lies.mono o fun a n m => n ?_)⟩, ?_⟩
    · rwa [← g.injective (f _ (.inl m))]
    · rw [← len_move g X Z, ← len_move g (Z ⊡ S), move_product, e, Lies.fixed (X := S) (by sites) f, Lies.fixed (X := J) (by sites) f]
  · refine (m (Y := Z ⊔ twist t X) ⟨⟨le_sup_right, sup_le i z⟩, Class.sup _ o (Lies.twist x t)⟩).trans ?_
    grw [sup_product, twist_product, len_sup_of_le k, len_mono_right X (le_sup_left (a := Z)) v]

theorem len_product_le (w : Y ⊡ G ≲ J) (v : X ≲ Y := by within) (a : Apart X G := by sites) (b : Apart Y G := by sites) :
    len (X ⊡ G) J ≤ rk (span G) * len X Y + len (Y ⊡ G) J := by
  have := len_nonneg X Y
  grw [len_triangle _ _ _ (v.product .rfl) w, len_product_left .., fibreRank_le, mul_comm]

theorem len_le_hallLen' (i : G ≤ S) (w : X ⊡ S ≲ J) (cT : T.Countable) (g : Lies (T ∪ Q) G) (s : Lies T S := by sites) (x : Lies (T ∪ Q)ᶜ X := by sites)
    (j : Lies Qᶜ J := by sites) : len (X ⊡ G) J ≤ hallLen' T S (rk (span G)) X J := by
  obtain ⟨Y, l, v, o, e⟩ := exists_hallLen'_eq _ w cT s (by sites) (rk_nonneg (span G))
  replace o := o _ x (by sites)
  have u : Y ⊡ S ≲ J := (product_mono_left l).trans_within w
  have k : Y ⊡ G ≤ Y ⊡ S := product_mono_right i
  grw [len_product_le (k.trans_within u) v, len_mono_left k _ u, e]

end

variable {S G : K.Mod Unit} {J : K.Mod ι}

theorem Hall.product_eq_left (S : K.Mod Unit) (Y : K.Mod ι) : Y ⊡ S = (S • Y).left Unit := by ext; simp [smul_eq_product', Unique.forall_iff]

theorem Hall.len_product_unit (w : S • Y ≲ J) : len (Y ⊡ S) (J.left Unit) = len (S • Y) J := by simp [product_eq_left, len_left _ _ w]

theorem Hall.within_unit (w : S • Y ≲ J) : Y ⊡ S ≲ J.left Unit := product_eq_left S Y ▸ w.left

def hallLen (T : Set Site) (S : K.Mod Unit) (r : ℝ) (X J : K.Mod ι) : ℝ := hallLen' T S r X (J.left Unit)

structure IsPencil (T : Set Site) (S : K.Mod Unit) (X J : K.Mod ι) : Prop where
  countable : T.Countable
  within : S • X ≲ J
  on_sites : Lies T S := by sites
  off : Lies Tᶜ X := by sites

structure IsHallMin (T : Set Site) (S : K.Mod Unit) (r : ℝ) (X J Y : K.Mod ι) : Prop where
  pencil : IsPencil T S X J
  nonneg : 0 ≤ r
  le : Y ≤ X
  within : X ≲ Y
  lies {U : Set Site} : Lies U X → Lies (T ∪ U) J → Lies U Y
  eq : r * len X Y + len (S • Y) J = hallLen T S r X J

def HasRatio (T : Set Site) (S : K.Mod Unit) (r : ℝ) (X J : K.Mod ι) : Prop := ∀ Y ≤ X, X ≲ Y → Lies Tᶜ Y → len (S • X) (S • Y ⊔ J) ≤ r * len X Y

structure IsSection (T Q : Set Site) (S G : K.Mod Unit) (r : ℝ) : Prop where
  countable : Q.Countable
  disjoint : Disjoint T Q
  on_sites : Lies (T ∪ Q) G
  le : G ≤ S
  saturated : S ⊓ sub (span G) = G
  rk_eq : rk (span G) = r

namespace IsPencil
variable (p : IsPencil T S X J)
include p

theorem smul_le (i : Y ≤ X) (y : Lies Tᶜ Y := by sites) : S • Y ≤ S • X := smul_le_right i ⟨T, p.on_sites, y⟩ ⟨T, p.on_sites, p.off⟩

theorem of_le (i : Y ≤ X) (y : Lies Tᶜ Y := by sites) : IsPencil T S Y J := ⟨p.countable, (p.smul_le i).trans_within p.within, p.on_sites, y⟩

theorem len_eq (i : Y ≤ X) (y : Lies Tᶜ Y := by sites) : len (S • X) J = len (S • X) (S • Y ⊔ J) + len (S • Y) J := len_eq_of_le_left (p.smul_le i) _ p.within

theorem hallLen_le (r : ℝ) (i : Y ≤ X) (v : X ≲ Y := by within) (y : Lies Tᶜ Y := by sites) (l : 0 ≤ r := by positivity) :
    hallLen T S r X J ≤ r * len X Y + len (S • Y) J := Hall.len_product_unit (p.of_le i).within ▸ hallLen'_le S r _ i

theorem le_hallLen (h : ∀ Y ≤ X, X ≲ Y → Lies Tᶜ Y → c ≤ r * len X Y + len (S • Y) J) : c ≤ hallLen T S r X J :=
  le_hallLen' (fun Y i v y => Hall.len_product_unit (p.of_le i).within ▸ h Y i v y) p.off

theorem hallLen_le_len (r : ℝ) (l : 0 ≤ r := by positivity) : hallLen T S r X J ≤ len (S • X) J := by simpa using p.hallLen_le r le_rfl .rfl p.off

theorem hallLen_nonneg (r : ℝ) (l : 0 ≤ r := by positivity) : 0 ≤ hallLen T S r X J :=
  p.le_hallLen fun _ _ _ _ => add_nonneg (mul_nonneg l (len_nonneg ..)) (len_nonneg ..)

theorem exists_isHallMin (r : ℝ) (l : 0 ≤ r := by positivity) : ∃ Y, IsHallMin T S r X J Y := by
  obtain ⟨Y, i, v, o, e⟩ := exists_hallLen'_eq r (Hall.within_unit p.within) p.countable p.on_sites p.off
  exact ⟨Y, p, l, i, v, fun a b => o _ a (Class.left _ b), Hall.len_product_unit (p.of_le i (o _ p.off (by simp))).within ▸ e⟩

theorem len_le_hallLen (i : G ≤ S) (g : Lies (T ∪ Q) G) (x : Lies Qᶜ X := by sites) (j : Lies Qᶜ J := by sites) :
    len (G • X) J ≤ hallLen T S (rk (span G)) X J := by
  obtain ⟨c, w, s, o⟩ := p
  rw [← Hall.len_product_unit ((smul_le_left i).trans_within w)]; exact len_le_hallLen' i (Hall.within_unit w) c g

theorem hasRatio_iff (l : 0 ≤ r := by positivity) : HasRatio T S r X J ↔ len (S • X) J ≤ hallLen T S r X J :=
  ⟨fun h => p.le_hallLen fun Y i v y => by linarith [h Y i v y, p.len_eq i], fun h Y i v y => by linarith [p.hallLen_le r i, p.len_eq i]⟩

theorem hallLen_le_add_kernel (r : ℝ) {J' : K.Mod ι} (w : S • X ≲ J') (l : 0 ≤ r := by positivity) :
    hallLen T S r X J ≤ hallLen T S r X J' + len (S • X ⊓ J') J :=
  sub_le_iff_le_add.1 <| le_hallLen { p with within := w } fun Y i v y => by
    have a := p.smul_le i; have := p.within
    grw [p.hallLen_le r i, len_mono_right (S • Y) (inf_le_right (a := J') (b := J)), len_inf_eq .., len_mono_left (inf_le_inf_right J' a) J]
    linarith

end IsPencil

namespace IsHallMin
variable (h : IsHallMin T S r X J Y)
include h

theorem off : Lies Tᶜ Y := h.lies h.pencil.off (by simp)

theorem isPencil : IsPencil T S Y J := h.pencil.of_le h.le h.off

theorem hasRatio : HasRatio T S r Y J := fun Z i v z => by
  linear_combination h.eq + h.pencil.hallLen_le r (i.trans h.le) (h.within.trans v) z h.nonneg - h.isPencil.len_eq i - r * len_add i h.le (h.within.trans v)

theorem mul_len_le (i : Z ≤ X) (z : Lies Tᶜ Z := by sites) : r * len Z Y ≤ len (S • Z) (S • Y ⊔ J) := by
  have y := h.off; have s := h.pencil.on_sites
  have a := h.pencil.hallLen_le r (sup_le i h.le) (h.within.trans_le le_sup_right) (by sites) h.nonneg
  have b := len_eq_of_le_left i Y h.within
  rw [smul_sup_eq, len_sup_eq _ _ _ ((h.pencil.of_le i).within.sup h.isPencil.within)] at a
  linear_combination h.eq + a - r * b

theorem len_le_of_general (i : G ≤ S) (k : rk (span G) ≤ r) (e : hallLen T S r X J ≤ len (G • X) J + ε) (g : Lies (T ∪ Q) G) (x : Lies Qᶜ X := by sites)
    (j : Lies Qᶜ J := by sites) : len (S • Y) (G • Y ⊔ J) ≤ ε := by
  have y := h.off; have y' := h.lies x (Lies.inr j); have ⟨_, _, s, o⟩ := h.pencil
  have l : G • Y ≤ S • Y := smul_le_left i
  have := len_nonneg X Y
  grw [len_triangle _ _ _ (Within.rfl.smul h.within) (l.trans_within h.isPencil.within), len_smul_right _ _ _ h.within, fibreRank_le, k, ← h.eq,
    len_eq_of_le_left l _ h.isPencil.within] at e
  linarith

end IsHallMin

theorem IsPencil.exists_hasRatio (p : IsPencil T S X J) {y η η' : ℝ} (δ : ℝ) (a : len (S • X) J ≤ y * len X Z + η)
    (b : ∀ Y ≤ X, Lies Tᶜ Y → y * len Y Z ≤ len (S • Y) J + η') (w : X ≲ Z := by within) (y0 : 0 ≤ y := by positivity) (d : 0 ≤ δ := by positivity) :
    ∃ Y, IsHallMin T S (y + δ) X J Y ∧ HasRatio T S (y + δ) Y J ∧ δ * len X Y ≤ η + η' := by
  obtain ⟨Y, h⟩ := p.exists_isHallMin (y + δ)
  exact ⟨Y, h, h.hasRatio, by linear_combination h.eq + p.hallLen_le_len (y + δ) + a + b Y h.le h.off + y * len_triangle X Y Z h.within (h.le.trans_within w)⟩

end RankTwoForms.ValuedField
