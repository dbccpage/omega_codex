import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.Basic
import Gln.GaussianModel.SteinbergForms.Leaf.Weight.Defs
import Gln.GaussianModel.SteinbergForms.Leaf.Period.MooreDeterminant

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter Finset
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {n : ℕ} {Y U V : Set (Pt n)} {f g : Pt n → ℂ_[ℓ]} {u v w : Pt n → ℝ≥0} {c : ℝ≥0} {ι : Type*}

@[simp] theorem nnnorm_toC (a : Cl) : ‖toC a‖₊ = ‖a‖₊ := NNReal.eq (norm_toC a)

theorem exists_nat_negPower_le (p : 0 < c) : ∃ k : ℕ, pw k ≤ c := (NNReal.exists_pow_lt_of_lt_one p (powNeg_lt_one_iff.2 one_pos)).imp fun k h => by simpa [negPower_pow] using h.le

omit [SteinbergRankThree.Datum] in
theorem nn_eq_of_lt {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E] {a b : E} (h : ‖a - b‖₊ < ‖a‖₊) : ‖b‖₊ = ‖a‖₊ :=
  NNReal.eq (norm_eq_of_lt ((norm_sub_rev ..).trans_lt h))

theorem max_eq_of_near {a b : ℂ_[ℓ]} {q ε : ℝ≥0} (l : q < 1) (h : ‖a - b‖₊ ≤ q * max ε ‖a‖₊) : max ε ‖b‖₊ = max ε ‖a‖₊ := by
  obtain k | k := le_or_gt ‖a‖₊ ε
  · rw [max_eq_left k] at h ⊢; exact max_eq_left ((nn_le_iff (h.trans (mul_le_of_le_one_left' l.le))).1 k)
  · rw [max_eq_right k.le] at h; rw [nn_eq_of_lt (h.trans_lt (mul_lt_of_lt_one_left k.pos l))]

def Above (Y : Set (Pt n)) (w : Pt n → ℝ≥0) : Prop := ∃ c > 0, ∀ z ∈ Y, c ≤ w z
namespace Above
theorem const (p : 0 < c) : Above Y fun _ => c := ⟨c, p, by simp⟩
theorem mono (h : Above Y v) (l : ∀ z ∈ Y, v z ≤ w z) : Above Y w := h.imp fun _ h => ⟨h.1, fun z m => (h.2 z m).trans (l z m)⟩
theorem subset (h : Above Y v) (l : U ⊆ Y) : Above U v := h.imp fun _ h => ⟨h.1, fun z m => h.2 z (l m)⟩
theorem mul : Above Y v → Above Y w → Above Y (v * w) | ⟨_, p, h⟩, ⟨_, q, k⟩ => ⟨_, mul_pos p q, fun z m => mul_le_mul' (h z m) (k z m)⟩
theorem pos (h : Above Y v) {z} (m : z ∈ Y) : 0 < v z := let ⟨_, p, h⟩ := h; p.trans_le (h z m)
end Above

def Leading (Y : Set (Pt n)) (f : Pt n → ℂ_[ℓ]) : Prop := ∃ q < 1, ∀ ε > 0, ∃ g, Analytic Y g ∧ ∀ z ∈ Y, ‖f z - toC (g z)‖₊ ≤ q * max ε ‖f z‖₊

namespace Leading
theorem of_near (h : ∀ ε > 0, ∃ g, Analytic Y g ∧ ∀ z ∈ Y, ‖f z - toC (g z)‖₊ ≤ ε) : Leading Y f :=
  ⟨pw 1, by simp, fun ε p => (h _ (mul_pos (negPower_pos 1) p)).imp fun g h => ⟨h.1, fun z m => by grw [h.2 z m, ← le_max_left]⟩⟩
theorem of_analytic {g} (h : Analytic Y g) : Leading Y fun z => toC (g z) := of_near fun _ _ => ⟨g, h, by simp⟩
theorem const (a) : Leading Y fun _ => a := of_near fun _ p =>
  let ⟨b, h⟩ := (InC.dense (K := Cl)).exists_dist_lt a (NNReal.coe_pos.2 p); ⟨_, (analytic Y).algebraMap_mem b, fun _ _ => (dist_eq_norm ..).ge.trans h.le⟩
theorem subset : Leading Y f → U ⊆ Y → Leading U f
  | ⟨q, l, h⟩, s => ⟨q, l, fun ε p => (h ε p).imp fun _ h => ⟨h.1.imp fun _ h => h.subset s, fun z m => h.2 z (s m)⟩⟩

theorem exists_le (h : Leading Y f) : ∃ C > 0, ∀ z ∈ Y, ‖f z‖₊ ≤ C := by
  obtain ⟨q, l, h⟩ := h
  obtain ⟨g, ⟨s, a⟩, h⟩ := h 1 one_pos
  obtain ⟨C, b⟩ := a.exists_le
  exact ⟨max 1 C, by simp, fun z m => (le_max_right 1 _).trans (by grw [← max_eq_of_near l (h z m), nnnorm_toC, b z m])⟩

theorem near (h : Leading Y f) {r} (p : r < 1) (k : ∀ z ∈ Y, ‖g z - f z‖₊ ≤ r * ‖g z‖₊) : Leading Y g := by
  obtain ⟨q, l, h⟩ := h
  refine ⟨max q r, max_lt l p, fun ε e => (h ε e).imp fun a h => ⟨h.1, fun z m => ?_⟩⟩
  rw [← sub_add_sub_cancel _ (f z)]; refine nn_add_le ((k z m).trans (mul_le_mul' le_sup_right le_sup_right)) ?_
  grw [h.2 z m, (nn_le_iff ((k z m).trans (mul_le_of_le_one_left' p.le))).1 le_rfl, ← le_max_left q r]
theorem congr (h : Leading Y f) (e : Y.EqOn f g) : Leading Y g := h.near one_pos fun z m => by simp [e m]

theorem mul (h : Leading Y f) (k : Leading Y g) : Leading Y (f * g) := by
  obtain ⟨⟨C, c, A⟩, D, d, B⟩ := And.intro h.exists_le k.exists_le
  obtain ⟨⟨q, l, h⟩, r, p, k⟩ := And.intro h k
  refine ⟨max q r, max_lt l p, fun ε e => ?_⟩
  obtain ⟨⟨a, x, h⟩, b, y, k⟩ := And.intro (h _ (div_pos e d)) (k _ (lt_min d (div_pos e c)))
  refine ⟨_, (analytic Y).mul_mem x y, fun z m => ?_⟩
  rw [show (f * g) z - toC ((a * b) z) = (f z - toC (a z)) * toC (b z) + (g z - toC (b z)) * f z by simp; ring]
  have M : ‖f z‖₊ * max (min D (ε / C)) ‖g z‖₊ ≤ max ε ‖(f * g) z‖₊ := by
    rw [mul_max]; exact max_le_max (by grw [A z m, min_le_right, mul_div_cancel₀ _ c.ne']) (by simp)
  refine nn_add_le ?_ ?_ <;> rw [nnnorm_mul]
  · grw [h z m, (le_max_right _ _).trans (max_eq_of_near p (k z m)).le, mul_assoc, max_mul (ε / D)]
    exact mul_le_mul' le_sup_left (max_le (by grw [min_le_left, B z m]; simp [d.ne']) M)
  · grw [k z m, mul_assoc, mul_comm _ ‖f z‖₊]; exact mul_le_mul' le_sup_right M

theorem inv (h : Leading Y f) (b : Above Y (‖f ·‖₊)) : Leading Y f⁻¹ := by
  obtain ⟨⟨q, l, h⟩, c, p, b⟩ := And.intro h b
  obtain ⟨g, ⟨s, a⟩, h⟩ := h c p
  replace h (z m) := max_eq_right (b z m) ▸ h z m
  have e (z m) := nn_eq_of_lt ((h z m).trans_lt (mul_lt_of_lt_one_left (p.trans_le (b z m)) l))
  refine ⟨q, l, fun ε _ => ⟨_, ⟨s, a.inv p fun z m => by rw [← nnnorm_toC, e z m]; exact b z m⟩, fun z m => ?_⟩⟩
  have o := p.trans_le (b z m)
  grw [Pi.inv_apply, Pi.inv_apply, map_inv₀, inv_sub_inv (nnnorm_pos.1 o) (nnnorm_pos.1 (e z m ▸ o)), nnnorm_div, ← neg_sub, nnnorm_neg, h z m, ← le_max_right]
  rw [nnnorm_mul, e z m, nnnorm_inv, mul_div_mul_right _ _ o.ne', div_eq_mul_inv]
theorem div (h : Leading Y f) (k : Leading Y g) (b : Above Y (‖g ·‖₊)) : Leading Y (f / g) := div_eq_mul_inv f g ▸ h.mul (k.inv b)
end Leading

def Gens (P : (Pt n → ℂ_[ℓ]) → Prop) (Y : Set (Pt n)) (w : Pt n → ℝ≥0) : Prop := ∃ t : Finset _, (∀ f ∈ t, P f) ∧ ∀ z ∈ Y, w z = t.sup (‖· z‖₊)

namespace Gens
variable {P Q R : (Pt n → ℂ_[ℓ]) → Prop}
theorem single (h : P f) : Gens P Y (‖f ·‖₊) := ⟨{f}, by simpa, by simp⟩
theorem congr (h : Gens P Y v) (e : Y.EqOn v w) : Gens P Y w := h.imp fun _ h => ⟨h.1, fun z m => e m ▸ h.2 z m⟩
theorem mono (h : Gens P Y v) (k : ∀ f, P f → (∀ z ∈ Y, ‖f z‖₊ ≤ v z) → Q f) : Gens Q Y v :=
  let ⟨t, a, h⟩ := h; ⟨t, fun f m => k f (a f m) fun z y => h z y ▸ le_sup_of_le m le_rfl, h⟩
open Classical in
theorem sup : Gens P Y v → Gens P Y w → Gens P Y (v ⊔ w) | ⟨s, a, h⟩, ⟨t, b, k⟩ => ⟨s ∪ t, by grind, fun z m => by simp [sup_union, h z m, k z m]⟩
open Classical in
theorem mul' (H : ∀ f g, P f → Q g → R (f * g)) : Gens P Y v → Gens Q Y w → Gens R Y (v * w)
  | ⟨s, a, h⟩, ⟨t, b, k⟩ => ⟨image₂ (· * ·) s t, forall_mem_image₂.2 fun f x g y => H f g (a f x) (b g y), fun z m => by
    simp [sup_image₂_left, h z m, k z m, ← NNReal.mul_finset_sup, ← NNReal.finset_sup_mul]⟩
theorem finsetSup {s : Finset ι} {w : ι → Pt n → ℝ≥0} (h : ∀ i ∈ s, Gens P Y (w i)) : Gens P Y fun z => s.sup (w · z) := by
  simp only [← Finset.sup_apply]; exact sup_induction (p := Gens P Y) ⟨∅, by simp, by simp⟩ (fun _ h _ => h.sup) h
theorem mul : Gens (Leading Y) Y v → Gens (Leading Y) Y w → Gens (Leading Y) Y (v * w) := mul' fun _ _ => .mul
theorem pw (q : ℚ) : Gens (Leading Y) Y fun _ => pw q := by simpa using single (Y := Y) (Leading.const (Y := Y) (toC (scalar q)))

theorem exists_le (h : Gens (Leading Y) Y w) : ∃ C > 0, ∀ z ∈ Y, w z ≤ C := by
  obtain ⟨t, a, h⟩ := h
  choose! C _ b using fun f m => (a f m).exists_le
  exact ⟨max 1 (t.sup C), by simp, fun z y => h z y ▸ le_sup_of_le_right (sup_mono_fun fun f m => b f m z y)⟩

theorem nef (h : Gens (Leading Y) Y w) (b : Above Y w) : ∀ᶠ s : Stage in atTop, s.Nef Y w := by
  classical
  obtain ⟨⟨t, a, h⟩, c, p, b⟩ := And.intro h b
  choose! q l a using a
  choose! g a e using fun f m => a f m _ (half_pos p)
  filter_upwards [t.eventually_all.2 fun f m => let ⟨s, a⟩ := a f m; (eventually_ge_atTop s).mono fun _ => a.mono] with s a
  refine ⟨t.image g, by simpa, fun z y => ?_⟩
  have : max (c / 2) (w z) = max (c / 2) ((t.image g).sup (‖· z‖₊)) := eq_of_forall_ge_iff fun d => by
    simp only [h z y, max_le_iff, Finset.sup_le_iff, forall_mem_image]
    exact and_congr_right fun k => forall₂_congr fun f m => by simpa [k] using congrArg (· ≤ d) (max_eq_of_near (l f m) (e f m z y)).symm
  have := (half_lt_self p).trans_le (b z y); grind
end Gens

variable [NeZero n]

def patches (Y : Set (Pt n)) : Filter (Set (Pt n)) :=
  ⨅ (t : Finset (Set (Pt n))) (_ : Y ⊆ ⋃₀ t ∧ ∀ V ∈ t, Affinoid V ∧ V ⊆ Y), 𝓟 {U | Affinoid U ∧ ∃ V ∈ t, U ⊆ V}

namespace Affinoid
variable {P : Set (Pt n) → Prop}
omit [NeZero n] in
theorem cover_inter {s t : Finset (Set (Pt n))} [DecidableEq (Set (Pt n))] (a : Y ⊆ ⋃₀ s) (b : Y ⊆ ⋃₀ t) : Y ⊆ ⋃₀ image₂ (· ∩ ·) s t := fun _ m =>
  let ⟨_, x, u⟩ := a m; let ⟨_, y, v⟩ := b m; ⟨_, mem_image₂_of_mem x y, u, v⟩

theorem exists_patches (h : Affinoid Y) (e : ∀ᶠ V in patches Y, P V) : ∃ t : Finset (Set (Pt n)), Y ⊆ ⋃₀ t ∧ ∀ V ∈ t, Affinoid V ∧ V ⊆ Y ∧ P V := by
  classical
  obtain ⟨t, ⟨a, b⟩, k⟩ := (hasBasis_biInf_principal' (p := fun t : Finset (Set (Pt n)) => Y ⊆ ⋃₀ t ∧ ∀ V ∈ t, Affinoid V ∧ V ⊆ Y)
    (s := fun t => {U | Affinoid U ∧ ∃ V ∈ t, U ⊆ V}) (fun s a t b => ⟨_, ⟨cover_inter a.1 b.1, forall_mem_image₂.2 fun U x V y =>
      ⟨(a.2 U x).1.inter (b.2 V y).1, fun _ m => (a.2 U x).2 m.1⟩⟩, by
        constructor <;> rintro W ⟨h, _, m, l⟩ <;> obtain ⟨U, x, V, y, rfl⟩ := mem_image₂.1 m
        exacts [⟨h, U, x, fun _ m => (l m).1⟩, ⟨h, V, y, fun _ m => (l m).2⟩]⟩) ⟨{Y}, by simpa⟩).eventually_iff.1 e
  exact ⟨t, a, fun V m => ⟨(b V m).1, (b V m).2, k ⟨(b V m).1, V, m, le_rfl⟩⟩⟩

theorem _root_.SteinbergForms.Leaf.eventually_patches {s : Finset ι} {V : ι → Set (Pt n)} (c : ∀ z ∈ Y, ∃ i ∈ s, z ∈ V i)
    (h : ∀ i ∈ s, Affinoid (V i) ∧ V i ⊆ Y) : ∀ᶠ U in patches Y, Affinoid U ∧ ∃ i ∈ s, U ⊆ V i := by
  classical exact mem_iInf_of_mem (s.image V) (mem_iInf_of_mem ⟨fun z m => by simpa using c z m, by simpa⟩ (by simp))

theorem patch (h : Affinoid Y) : ∀ᶠ U in patches Y, Affinoid U ∧ U ⊆ Y := by
  simpa using eventually_patches (s := {()}) (V := fun _ => Y) (Y := Y) (by simp) (by simpa)

theorem patch_nef (h : Affinoid Y) {s : Stage} (k : s.Nef Y w) (b : Above Y w) : ∀ᶠ U in patches Y, ∃ g, Analytic Y g ∧ ∀ z ∈ U, w z = ‖g z‖₊ := by
  obtain ⟨⟨t, a, e⟩, c, p, b⟩ := And.intro k b
  have E (f) (m : f ∈ t) (z) (y : z ∈ Y) (l : ∀ g : t, ‖g.1 z‖₊ ≤ ‖f z‖₊) : w z = ‖f z‖₊ := e z y ▸ (Finset.sup_le fun g m => l ⟨g, m⟩).antisymm (le_sup_of_le m le_rfl)
  refine (eventually_patches (s := t) (V := fun f => {z ∈ Y | ∀ g : t, ‖g.1 z‖₊ ≤ ‖f z‖₊}) (fun z y => ?_) fun f m =>
    ⟨h.sep ⟨s, a f m⟩ (fun g : t => ⟨s, a g g.2⟩) p fun z y l => E f m z y l ▸ b z y, fun _ => And.left⟩).mono
      fun U ⟨_, f, m, l⟩ => ⟨f, ⟨s, a f m⟩, fun z y => E f m z (l y).1 (l y).2⟩
  obtain ⟨f, m, l⟩ := t.exists_max_image (‖· z‖₊) (((Finset.le_sup_iff p).1 (e z y ▸ b z y)).imp fun _ => And.left)
  exact ⟨f, m, y, fun g => l g g.2⟩
end Affinoid

theorem vertical_iff : Vertical w ↔ ∀ Y, Affinoid Y → ∃ u v, Gens (Leading Y) Y u ∧ Gens (Leading Y) Y v ∧ Above Y u ∧ Above Y v ∧ ∀ z ∈ Y, w z = u z / v z := by
  refine forall₂_congr fun Y _ => ⟨fun ⟨s, u, v, a, b, c, p, h⟩ => ?_, fun ⟨u, v, a, b, x, y, h⟩ => ?_⟩
  · have {w} : s.Nef Y w → Gens (Leading Y) Y w := fun ⟨t, a, e⟩ => (Gens.finsetSup fun f m => .single (.of_analytic ⟨s, a f m⟩)).congr fun z m => by simp [e z m]
    exact ⟨u, v, this a, this b, ⟨c, p, fun z m => (h z m).1⟩, ⟨c, p, fun z m => (h z m).2.1⟩, fun z m => (h z m).2.2⟩
  obtain ⟨s, a, b⟩ := ((a.nef x).and (b.nef y)).exists
  obtain ⟨⟨c, p, x⟩, d, q, y⟩ := And.intro x y
  exact ⟨s, u, v, a, b, _, lt_min p q, fun z m => ⟨inf_le_of_left_le (x z m), inf_le_of_right_le (y z m), h z m⟩⟩

namespace Vertical
theorem of_gens (h : ∀ Y, Affinoid Y → Gens (Leading Y) Y w ∧ Above Y w) : Vertical w :=
  vertical_iff.2 fun Y y => ⟨w, _, (h Y y).1, .pw 0, (h Y y).2, .const (negPower_pos _), by simp⟩
protected theorem pw (q : ℚ) : Vertical fun _ : Pt n => pw q := of_gens fun _ _ => ⟨.pw q, .const (negPower_pos _)⟩
theorem one : Vertical (1 : Pt n → ℝ≥0) := by simpa using! Vertical.pw (n := n) 0
theorem of_leading (h : ∀ Y, Affinoid Y → Leading Y f) (q : ℚ) : Vertical fun z => max (pw q) ‖f z‖₊ :=
  of_gens fun Y y => ⟨(Gens.pw q).sup (.single (h Y y)), _, negPower_pos q, by simp⟩
theorem congr (h : Vertical v) (e : ∀ z, Roots.log z.base ≠ 0 → v z = w z) : Vertical w := vertical_iff.2 fun Y y => by
  obtain ⟨⟨a, b, A, B, p, q, h⟩, _, _, c, o, k⟩ := And.intro (vertical_iff.1 h Y y) y.1
  exact ⟨a, b, A, B, p, q, fun z m => e z (norm_pos_iff.1 (o.trans_le (k z m).2)) ▸ h z m⟩
theorem inv (h : Vertical v) : Vertical v⁻¹ := vertical_iff.2 fun Y y =>
  let ⟨a, b, A, B, p, q, h⟩ := vertical_iff.1 h Y y; ⟨b, a, B, A, q, p, fun z m => by simp [h z m]⟩
theorem mul (h : Vertical v) (k : Vertical w) : Vertical (v * w) := vertical_iff.2 fun Y y => by
  obtain ⟨⟨a, b, A, B, p, q, h⟩, c, d, C, D, r, s, k⟩ := And.intro (vertical_iff.1 h Y y) (vertical_iff.1 k Y y)
  exact ⟨_, _, A.mul C, B.mul D, p.mul r, q.mul s, fun z m => by simp [h z m, k z m, div_mul_div_comm]⟩
theorem sup (h : Vertical v) (k : Vertical w) : Vertical (v ⊔ w) := vertical_iff.2 fun Y y => by
  obtain ⟨⟨a, b, A, B, p, q, h⟩, c, d, C, D, r, s, k⟩ := And.intro (vertical_iff.1 h Y y) (vertical_iff.1 k Y y)
  refine ⟨_, _, (A.mul D).sup (B.mul C), B.mul D, (p.mul s).mono fun _ _ => le_sup_left, q.mul s, fun z m => ?_⟩
  simp [h z m, k z m, ← max_div_div_right, mul_div_mul_right _ _ (s.pos m).ne', mul_div_mul_left _ _ (q.pos m).ne']
theorem div (h : Vertical v) (k : Vertical w) : Vertical (v / w) := div_eq_mul_inv v w ▸ h.mul k.inv
theorem inf (h : Vertical v) (k : Vertical w) : Vertical (v ⊓ w) := ((h.mul k).div (h.sup k)).congr fun z _ => by
  by_cases o : max (v z) (w z) = 0; exacts [by simp_all, (div_eq_iff o).2 (min_mul_max ..).symm]
theorem pow (h : Vertical v) (k : ℕ) : Vertical (v ^ k) := k.rec (pow_zero v ▸ one) fun k i => pow_succ v k ▸ i.mul h
theorem prod {s : Finset ι} {w : ι → Pt n → ℝ≥0} (h : ∀ i ∈ s, Vertical (w i)) : Vertical (∏ i ∈ s, w i) := prod_induction _ _ (fun _ _ => mul) one h
theorem sup' {s : Finset ι} (o : s.Nonempty) {w : ι → Pt n → ℝ≥0} (h : ∀ i ∈ s, Vertical (w i)) : Vertical (s.sup' o w) := sup'_induction _ _ (fun _ h _ => h.sup) h
theorem inf' {s : Finset ι} (o : s.Nonempty) {w : ι → Pt n → ℝ≥0} (h : ∀ i ∈ s, Vertical (w i)) : Vertical (s.inf' o w) := inf'_induction _ _ (fun _ h _ => h.inf) h

theorem above (h : Vertical w) (b : Bounded Y) : Above Y w := by
  obtain ⟨V, y, l⟩ := b.exists_affinoid
  obtain ⟨a, b, -, B, ⟨c, o, p⟩, q, h⟩ := vertical_iff.1 h V y
  obtain ⟨C, r, B⟩ := B.exists_le
  exact Above.subset ⟨_, div_pos o r, fun z m => h z m ▸ div_le_div₀ zero_le (p z m) (q.pos m) (B z m)⟩ l
theorem exists_le (h : Vertical w) (b : Bounded Y) : ∃ C > 0, ∀ z ∈ Y, w z ≤ C :=
  let ⟨c, p, k⟩ := h.inv.above b; ⟨c⁻¹, inv_pos.2 p, fun z m => le_inv_of_le_inv₀ p (k z m)⟩

theorem flat (h : Vertical w) (y : Affinoid Y) : ∀ᶠ U in patches Y, ∃ g, Analytic U g ∧ ∀ z ∈ U, w z = ‖g z‖₊ := by
  obtain ⟨s, u, v, a, b, c, p, h⟩ := h Y y
  filter_upwards [y.patch, y.patch_nef a ⟨c, p, fun z m => (h z m).1⟩, y.patch_nef b ⟨c, p, fun z m => (h z m).2.1⟩] with U ⟨_, l⟩ ⟨f, ⟨s, a⟩, e⟩ ⟨g, ⟨t, b⟩, k⟩
  exact ⟨f * g⁻¹, (analytic U).mul_mem ⟨s, a.subset l⟩ ⟨t, (b.subset l).inv p fun z m => k z m ▸ (h z (l m)).2.1⟩,
    fun z m => by simp [(h z (l m)).2.2, e z m, k z m, div_eq_mul_inv]⟩
end Vertical

def Special (U : Set (Pt n)) : Prop := ∀ Y, Affinoid Y → ∃ t : Finset (Set (Pt n)), Y ∩ U ⊆ ⋃₀ t ∧ ∀ V ∈ t, Affinoid V ∧ V ⊆ Y ∩ U

omit [NeZero n] in
theorem cover_bind {P : Set (Pt n) → Prop} {t : Finset (Set (Pt n))} (c : Y ⊆ ⋃₀ t) (h : ∀ V ∈ t, ∃ s : Finset (Set (Pt n)), Y ∩ V ⊆ ⋃₀ s ∧ ∀ V ∈ s, P V) :
    ∃ s : Finset (Set (Pt n)), Y ⊆ ⋃₀ s ∧ ∀ V ∈ s, P V := by
  classical
  choose! s a b using h
  exact ⟨t.biUnion s, fun z m => let ⟨V, x, y⟩ := c m; let ⟨U, u, v⟩ := a V x ⟨m, y⟩; ⟨U, mem_biUnion.2 ⟨V, x, u⟩, v⟩, by grind⟩

theorem Vertical.special (h : Vertical v) (k : Vertical w) : Special {z | v z ≤ w z} := fun Y y => by
  obtain ⟨t, c, H⟩ := y.exists_patches ((h.flat y).and (k.flat y))
  obtain ⟨d, p, b⟩ := k.above y.1
  refine cover_bind (Set.inter_subset_left.trans c) fun V m => ?_
  obtain ⟨a, l, ⟨f, F, e⟩, g, G, i⟩ := H V m
  have := a.sep G (fun _ : Unit => F) p fun z m _ => i z m ▸ b z (l m)
  exact ⟨{_}, fun z m => ⟨_, mem_singleton_self _, show z ∈ {z ∈ V | ∀ _ : Unit, ‖f z‖₊ ≤ ‖g z‖₊} by grind⟩,
    fun U m => mem_singleton.1 m ▸ ⟨this, fun z m => ⟨l m.1, (e z m.1).trans_le ((m.2 ()).trans (i z m.1).ge)⟩⟩⟩

namespace Special
theorem univ : Special (.univ : Set (Pt n)) := fun Y y => ⟨{Y}, by simp, by simpa⟩
theorem inter (h : Special U) (k : Special V) : Special (U ∩ V) := fun Y y => by
  obtain ⟨t, c, H⟩ := h Y y
  exact cover_bind (fun z m => c ⟨m.1, m.2.1⟩) fun W m => (k W (H W m).1).imp fun s a => ⟨fun z m => a.1 ⟨m.2, m.1.2.2⟩, by grind⟩

theorem exists_patches (h : Special U) {P : Set (Pt n) → Prop} (k : ∀ V ⊆ U, Affinoid V → ∀ᶠ W in patches V, P W) (b : Bounded Y) (l : Y ⊆ U) :
    ∃ t : Finset (Set (Pt n)), Y ⊆ ⋃₀ t ∧ ∀ V ∈ t, Affinoid V ∧ P V := by
  obtain ⟨Ω, y, i⟩ := b.exists_affinoid
  obtain ⟨t, c, H⟩ := h Ω y
  exact cover_bind (fun z m => c ⟨i m, l m⟩) fun W m => ((H W m).1.exists_patches (k W (fun _ x => ((H W m).2 x).2) (H W m).1)).imp
    fun s a => ⟨fun z m => a.1 m.2, by grind⟩

theorem nearly (h : Special U) (k : ∀ V ⊆ U, Affinoid V → ∀ᶠ W in patches V, Leading W f) (b : Bounded Y) (l : Y ⊆ U) (a : Above Y w)
    (le : ∀ z ∈ Y, ‖f z‖₊ ≤ w z) : Nearly Y w f := by
  obtain ⟨⟨t, c, H⟩, ε, p, a⟩ := And.intro (h.exists_patches k b l) a
  choose! y q o H using H
  exact ⟨t.sup q, (Finset.sup_lt_iff one_pos).2 o, t, c, fun V m => ⟨y V m, (H V m ε p).imp fun g h =>
    ⟨h.1, fun z x => (h.2 z x.2).trans (mul_le_mul' (le_sup m) (max_le (a z x.1) (le z x.1)))⟩⟩⟩
end Special

end SteinbergForms.Leaf
