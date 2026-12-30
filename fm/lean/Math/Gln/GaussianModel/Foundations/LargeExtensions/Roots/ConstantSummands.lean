import Gln.GaussianModel.Foundations.Slopes.SubquotientSlopes
import Gln.GaussianModel.Foundations.Sites.Independence
import Gln.GaussianModel.Foundations.Limit.OptimalRepresentatives

noncomputable section
namespace GaussianFoundations.Roots
open Lin.Sub Topology Limit
open Filter (Tendsto atTop atBot)
variable {L : Lin} {ι : Type} [Finite ι] {X X' Y Z : L.Sub ι} {a m s : ℝ}

section
variable [Ranked L] [Degrees L] {D : ι → L.Div}

theorem le_of_layers [Complete L] {P : L.Sub ι → Prop} (f : L.Sub ι → ℝ) {c : ℝ} (hc : 0 ≤ c) (b : Bdl X) (p : P X)
    (q : ∀ t, P ((hn D).step ⊥ X t))
    (H : ∀ Y' Y s, P Y' → P Y → IsSubbundlePair Y' Y → SlopesLe D Y' Y s → f Y - f Y' ≤ c * (s * (rk Y - rk Y'))) : f X - f ⊥ ≤ c * deg D X := by
  have h := isSubbundlePair_bot b
  obtain ⟨V, -, v⟩ := exists_abs_le D
  have top : SlopesLe D ⊥ X (ddeg V) := .of_neutral (by simp) (fun i => (le_abs_self _).trans (v i)) X
  have k t : f X - f ⊥ ≤ c * (deg D X + (hn D).h1 ⊥ X (-t)) := by
    have k := HarderNarasimhanLattice.le_of_increments (f := fun s => c * deg D ((hn D).step ⊥ X (-s)) * -1 + f ((hn D).step ⊥ X (-s)))
      (m := fun s => c * rk ((hn D).step ⊥ X (-s))) (min_le_left (-t) (-ddeg V - 1)) fun t s _ l _ => by
        have r := (hn D).pair_steps h (neg_le_neg l)
        have := H _ _ (-t) (q _) (q _) r (((hn D).le_quot_step h _).sub ((hn D).step_le h _))
        have := mul_le_mul_of_nonneg_left ((hn D).ge_step h (-s) _ r.left bot_le r.le) hc
        linarith
    rw [(hn D).step_eq_left h top (t := -min _ _) (by linarith [min_le_right (-t) (-ddeg V - 1)]), neg_neg, deg_bot] at k
    rw [(hn D).h1_step h]
    linarith [H _ _ t (q t) p ((hn D).step_pair h t) ((hn D).le_quot_step h t)]
  simpa only [add_zero] using ge_of_tendsto' ((((hn D).tendsto_h1 h).const_add (deg D X)).const_mul c) fun t => by simpa only [neg_neg] using k (-t)

structure Cut (L : Lin) [Ranked L] [Degrees L] where
  (E E' : L.Sub Unit)
  isCompl : IsCompl E E'
  neutral : Neutral E
  neutral' : Neutral E'

namespace Cut
variable (c : Cut L)

def symm : Cut L := ⟨c.E', c.E, c.isCompl.symm, c.neutral', c.neutral⟩
def part (X : L.Sub ι) : L.Sub ι := X ⊓ c.E.pow ι

@[simp] theorem symm_symm : c.symm.symm = c := rfl
theorem rk_symm : rk c.symm.E = 1 - rk c.E := by
  have := rk_sup_add_inf c.E c.E'; simp [c.isCompl.sup_eq_top, c.isCompl.inf_eq_bot] at this; exact eq_sub_of_add_eq' this.symm
theorem pow_inf : c.E.pow ι ⊓ c.symm.E.pow ι = ⊥ := by simp [← Lin.Sub.pow_inf, symm, c.isCompl.inf_eq_bot]
theorem pow_sup : c.E.pow ι ⊔ c.symm.E.pow ι = ⊤ := by simp [← Lin.Sub.pow_sup, symm, c.isCompl.sup_eq_top]
theorem neutral_pow : Neutral (c.E.pow ι) := Neutral.pow c.neutral
theorem bundle_part (h : Bdl X) : Bdl (c.part X) := Bdl.inf h c.neutral_pow.1
@[gcongr] theorem mono (h : X ≤ Y) : c.part X ≤ c.part Y := inf_le_inf_right _ h
theorem isSubbundlePair_part (h : IsSubbundlePair X' X) : IsSubbundlePair (c.part X') (c.part X) := ⟨c.bundle_part h.left, c.bundle_part h.right, c.mono h.le⟩
theorem rk_le : rk (c.part X) ≤ Nat.card ι * rk c.E := (rk_mono inf_le_right).trans (rk_pow _).le
@[simp] theorem part_bot : c.part (⊥ : L.Sub ι) = ⊥ := bot_inf_eq _
theorem part_inf : c.part (X ⊓ Y) = c.part X ⊓ c.part Y := inf_inf_distrib_right ..
theorem part_inf_symm : c.part X ⊓ c.symm.part Y = ⊥ := by simp [part, inf_inf_inf_comm X, c.pow_inf]
theorem rk_sup : rk (c.part X ⊔ c.symm.part Y) = rk (c.part X) + rk (c.symm.part Y) := by simp [← rk_sup_add_inf, part_inf_symm]

theorem slopesLe (H : SlopesLe D X' X s) (h : IsSubbundlePair X' X) : SlopesLe D (c.part X') (c.part X) s :=
  H.inf (.self _ _ _) h (.refl c.neutral_pow.1)

def Splits (X : L.Sub ι) : Prop := X ≤ c.part X ⊔ c.symm.part X

theorem part_sup_part : c.part (c.part X ⊔ c.symm.part Y) = c.part X := by
  rw [part, sup_inf_assoc_of_le _ (show c.part X ≤ _ from inf_le_right), part.eq_1 c.symm, inf_assoc, inf_comm _ (c.E.pow ι), pow_inf]; simp

theorem part_sup_le (h : c.Splits X) : c.part (X ⊔ c.symm.E.pow ι) ≤ c.part X :=
  (c.mono (sup_le (h.trans (sup_le_sup_left (mono _ le_top) _)) (le_sup_of_le_right (le_inf le_top le_rfl)))).trans (c.part_sup_part (Y := ⊤)).le

theorem splits_sup_part : c.Splits (c.part X ⊔ c.symm.part Y) :=
  sup_le_sup (le_inf le_sup_left inf_le_right) (le_inf le_sup_right inf_le_right)

theorem deg_le_graded (D) (b : Bdl X) : deg D X ≤ deg D (c.part X) + deg D (c.symm.part (X ⊔ c.E.pow ι)) := by
  have := Fintype.ofFinite ι
  have h := deg_sup_add_inf D b c.neutral_pow.1
  have k := deg_sup_add_inf D (Bdl.sup b c.neutral_pow.1) c.symm.neutral_pow.1
  have e (c : Cut L) : deg D (c.E.pow ι) = rk c.E * ∑ i, ddeg (D i) := by rw [deg, c.neutral_pow.2, vol_pow, sub_zero]
  rw [sup_assoc, pow_sup, sup_top_eq, deg_top, e, rk_symm] at k; rw [e] at h
  unfold part; linarith

theorem le_deg_sup (D) (b : Bdl X) (b' : Bdl Y) : deg D (c.part X) + deg D (c.symm.part Y) ≤ deg D (c.part X ⊔ c.symm.part Y) := by
  simpa [part_inf_symm] using deg_sup_add_inf D (c.bundle_part b) (c.symm.bundle_part b')

namespace Splits
variable {c} (h : c.Splits X) (k : c.Splits Y)

theorem bot : c.Splits (⊥ : L.Sub ι) := bot_le

include h
theorem symm : c.symm.Splits X := h.trans (sup_comm ..).le
theorem eq : c.part X ⊔ c.symm.part X = X := (sup_le inf_le_left inf_le_left).antisymm h
theorem rk_eq : rk X = rk (c.part X) + rk (c.symm.part X) := by rw [← rk_sup, h.eq]

theorem deg_eq (D) (b : Bdl X) : deg D X = deg D (c.part X) + deg D (c.symm.part X) := by
  refine le_antisymm ?_ (by simpa [h.eq] using c.le_deg_sup D b b)
  rw [← (c.symm.part_sup_le h.symm).antisymm (mono _ le_sup_left)]
  exact c.deg_le_graded D b

include k
theorem sup : c.Splits (X ⊔ Y) := sup_le (h.trans (by gcongr <;> simp)) (k.trans (by gcongr <;> simp))

theorem part_sup : c.part (X ⊔ Y) = c.part X ⊔ c.part Y := by
  refine le_antisymm (le_trans ?_ ((c.part_sup_part (X := c.part X ⊔ c.part Y) (Y := ⊤)).le.trans inf_le_left))
    (sup_le (c.mono le_sup_left) (c.mono le_sup_right))
  exact c.mono (sup_le (h.trans (sup_le_sup (le_inf le_sup_left inf_le_right) (mono _ le_top)))
    (k.trans (sup_le_sup (le_inf le_sup_right inf_le_right) (mono _ le_top))))

theorem inf : c.Splits (X ⊓ Y) := by
  refine (eq_of_le_of_rk_le (sup_le inf_le_left inf_le_left) (le_of_le_of_eq ?_ c.rk_sup.symm)).ge
  have := (h.sup k).rk_eq
  rw [h.part_sup k, h.symm.part_sup k.symm] at this
  rw [part_inf, part_inf]
  linarith [h.rk_eq, k.rk_eq, rk_sup_add_inf X Y, rk_sup_add_inf (c.part X) (c.part Y), rk_sup_add_inf (c.symm.part X) (c.symm.part Y)]

theorem deg_sup (x : Bdl X) (y : Bdl Y) (e : deg D (X ⊔ Y) = deg D X + deg D Y - deg D (X ⊓ Y)) :
    deg D (c.part (X ⊔ Y)) = deg D (c.part X) + deg D (c.part Y) - deg D (c.part (X ⊓ Y)) := by
  have p := deg_sup_add_inf D (c.bundle_part x) (c.bundle_part y)
  have q := deg_sup_add_inf D (c.symm.bundle_part x) (c.symm.bundle_part y)
  rw [← h.part_sup k, ← part_inf] at p; rw [← h.symm.part_sup k.symm, ← part_inf] at q
  linarith [h.deg_eq D x, k.deg_eq D y, (h.sup k).deg_eq D (Bdl.sup x y), (h.inf k).deg_eq D (Bdl.inf x y)]

theorem step [Complete L] (p : IsSubbundlePair X Y) (t : ℝ) : c.Splits ((hn D).step X Y t) := by
  have b := (hn D).step_mem p t
  have l := (hn D).le_step p t; have l' := (hn D).step_le p t; have e := (hn D).h0_step p t
  have M {x} := (hn D).le_step_of_max (x := x) (t := t) p
  generalize (hn D).step X Y t = Z at *
  have b' := Bdl.sup b c.neutral_pow.1
  have r : rk (c.part Z ⊔ c.symm.part (Z ⊔ c.E.pow ι)) = rk Z := by
    have h := rk_sup_add_inf Z (c.E.pow ι); have k := rk_sup_add_inf (Z ⊔ c.E.pow ι) (c.symm.E.pow ι)
    rw [sup_assoc, pow_sup, sup_top_eq, rk_top, rk_pow, rk_symm] at k; rw [rk_pow] at h
    rw [rk_sup]; unfold part; linarith
  rw [← eq_of_le_of_rk_le (M (Bdl.sup (c.bundle_part b) (c.symm.bundle_part b')) (h.trans (sup_le_sup (mono _ l) (mono _ (le_sup_of_le_left l)))) ?_ ?_) r.ge]
  · exact c.splits_sup_part
  · exact sup_le (inf_le_of_left_le l') ((mono _ (sup_le_sup_right l' _)).trans ((c.symm.part_sup_le k.symm).trans inf_le_left))
  · rw [e, r]; linarith [c.deg_le_graded D b, c.le_deg_sup D b b']

omit k in
theorem stable (b : Bdl X) (p : 0 ≤ a) (H : Stable a 0 X) : Stable a 0 (c.part X) := fun Z z => by
  have e := h.deg_eq 0 b
  have d : dist (c.part Z ⊔ c.symm.part X) X ≤ dist Z (c.part X) := by
    have p := dist_sup_sup (c.part Z) (c.symm.part X) (c.part X) (c.symm.part X)
    rw [h.eq, dist_self, add_zero] at p
    exact p.trans (by simpa [part] using dist_inf_inf Z (c.E.pow ι) (c.part X) (c.E.pow ι))
  simp only [deg_zero] at e
  linarith [H _ (Bdl.sup (c.bundle_part z) (c.symm.bundle_part b)), ht_sup_le (c.bundle_part z) (c.symm.bundle_part b), mul_le_mul_of_nonneg_left d p,
    show ht (c.part Z) ≤ _ from ht_inf_neutral z c.neutral_pow]

end Splits

structure Even (X : L.Sub ι) : Prop where
  splits : c.Splits X
  rk_eq : rk (c.part X) = rk c.E * rk X

variable {c}

theorem Even.symm (h : c.Even X) : c.symm.Even X := ⟨h.splits.symm, by rw [rk_symm]; linarith [h.rk_eq, h.splits.rk_eq]⟩

theorem Even.dist_eq (h : c.Even X) (k : c.Even Y) (i : c.Even (X ⊓ Y)) : dist (c.part X) (c.part Y) = rk c.E * dist X Y := by
  simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, ← part_inf, h.rk_eq, k.rk_eq, i.rk_eq]; ring

theorem Even.deg_eq [Complete L] (h : c.Even X) (b : Bdl X) (q : ∀ t, c.Even ((hn D).step ⊥ X t)) :
    deg D (c.part X) = rk c.E * deg D X := by
  have k (c : Cut L) (h : c.Even X) (q : ∀ t, c.Even ((hn D).step ⊥ X t)) : deg D (c.part X) ≤ rk c.E * deg D X := by
    simpa using le_of_layers (P := c.Even) (fun Y => deg D (c.part Y)) (rk_nonneg c.E) b h q fun Y' Y s y' y p H => by
      have := (c.slopesLe H p).deg_le (c.isSubbundlePair_part p)
      rw [y.rk_eq, y'.rk_eq] at this; linarith
  have := k c.symm h.symm fun t => (q t).symm
  rw [rk_symm] at this
  linarith [k c h q, h.splits.deg_eq D b]

end Cut
end

theorem Cut.even_of_indep [Tensor L] [Degrees L] (c : Cut L) (h : Indep X c.E) (h' : Indep X c.E') : c.Even X :=
  ⟨le_of_le_of_eq (by simp [symm, c.isCompl.sup_eq_top]) (inf_pow_sup h h'), (rk_inf_pow h).trans (mul_comm ..)⟩

end GaussianFoundations.Roots
