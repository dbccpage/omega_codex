import Gln.GaussianModel.Foundations.Sites.Supports

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function

abbrev Sym := Equiv.Perm Site

variable {α β γ δ ι : Type*} [MulAction Sym α] [MulAction Sym β] [MulAction Sym γ] [MulAction Sym δ]
  {x : α} {y : β} {z : γ} {S T : Set Site} {g h : Sym}

def Lies (S : Set Site) (x : α) : Prop := ∃ T ⊆ S, T.Countable ∧ ∀ g : Sym, (∀ s ∈ T, g s = s) → g • x = x

namespace Lies

theorem mono (l : Lies S x) (h : S ⊆ T) : Lies T x := l.imp fun _ k => ⟨k.1.trans h, k.2⟩
theorem fixed (l : Lies S x) (h : ∀ s ∈ S, g s = s) : g • x = x := let ⟨_, s, _, e⟩ := l; e g fun _ m => h _ (s m)

theorem of (l : Lies S x) (f : ∀ g : Sym, g • x = x → g • y = y) : Lies S y := l.imp fun _ k => ⟨k.1, k.2.1, fun g h => f g (k.2.2 g h)⟩

theorem of_fixed (f : ∀ g : Sym, g • x = x) : Lies S x := ⟨∅, by simp [f]⟩
theorem exists_countable (l : Lies S x) : ∃ T ⊆ S, T.Countable ∧ Lies T x := l.imp fun T k => ⟨k.1, k.2.1, T, .rfl, k.2⟩

theorem congr (l : Lies S x) (e : ∀ s ∈ S, g s = h s) : g • x = h • x := by
  rw [← inv_smul_eq_iff, ← mul_smul]; exact l.fixed fun s m => by simp [e s m]

theorem image (l : Lies S x) (g : Sym) : Lies (g '' S) (g • x) := by
  obtain ⟨T, s, c, l⟩ := l.exists_countable
  exact ⟨g '' T, image_mono s, c.image g, fun k e => by rw [← mul_smul]; exact l.congr fun s m => e _ ⟨s, m, rfl⟩⟩

theorem inter (hS : Lies S x) (hT : Lies T x) : Lies (S ∩ T) x := by
  obtain ⟨A, hA, cA, oA⟩ := hS.exists_countable
  obtain ⟨B, hB, cB, oB⟩ := hT.exists_countable
  refine ⟨A ∩ B, inter_subset_inter hA hB, cA.mono inter_subset_left, fun g hg => ?_⟩
  have cD : (B \ A).Countable := cB.mono fun _ h => h.1
  obtain ⟨h, fix, d⟩ := exists_copy cA cD (cA.union (cA.image g)) disjoint_sdiff_right
  rw [disjoint_union_left] at d
  obtain ⟨k, k1, k2⟩ := Site.exists_glue₂ cA (cD.image h) g 1 d.1 (by simpa using d.2)
  rw [← oA.congr k1]
  refine fixed (oA.fixed fix ▸ oB.image h) ?_
  rintro _ ⟨s, hs, rfl⟩
  by_cases m : s ∈ A
  · rw [fix s m, k1 s m, hg s ⟨m, hs⟩]
  · exact k2 _ ⟨s, ⟨hs, m⟩, rfl⟩

theorem exists_copy (l : Lies Tᶜ x) (c : T.Countable) (k : Lies S y) : ∃ g : Sym, g • x = x ∧ Lies Tᶜ (g • y) := by
  obtain ⟨A, hA, cA, oA⟩ := l.exists_countable
  obtain ⟨B, -, cB, oB⟩ := k.exists_countable
  obtain ⟨g, fix, d⟩ := GaussianFoundations.exists_copy cA (cB.mono fun _ h => h.1) c (disjoint_sdiff_right (t := B))
  refine ⟨g, oA.fixed fix, (oB.image g).mono ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  by_cases m : s ∈ A
  · rw [fix s m]; exact hA m
  · exact d.notMem_of_mem_right ⟨s, ⟨hs, m⟩, rfl⟩

end Lies

theorem lies_iff (c : S.Countable) : Lies S x ↔ ∀ g : Sym, (∀ s ∈ S, g s = s) → g • x = x := ⟨fun l _ => l.fixed, fun h => ⟨S, .rfl, c, h⟩⟩

@[simp] theorem lies_prod : Lies S (x, y) ↔ Lies S x ∧ Lies S y :=
  ⟨fun l => ⟨l.of (by simp +contextual), l.of (by simp)⟩, fun ⟨⟨A, a, c, e⟩, B, b, d, f⟩ =>
    ⟨A ∪ B, union_subset a b, c.union d, fun g h => Prod.ext (e g fun s m => h s (.inl m)) (f g fun s m => h s (.inr m))⟩⟩

theorem Lies.apply {x : ι → α} (l : Lies S x) (i) : Lies S (x i) := l.of fun _ e => congrFun e i

theorem lies_pi [Countable ι] {x : ι → α} : Lies S x ↔ ∀ i, Lies S (x i) := by
  refine ⟨Lies.apply, fun l => ?_⟩
  choose T s c e using l
  exact ⟨⋃ i, T i, iUnion_subset s, countable_iUnion c, fun g h => funext fun i => e i g fun s m => h s (mem_iUnion_of_mem i m)⟩

variable (α) in
class Nominal : Prop where
  lies (x : α) : Lies univ x

instance [Nominal α] [Nominal β] : Nominal (α × β) := ⟨fun _ => lies_prod.2 ⟨Nominal.lies _, Nominal.lies _⟩⟩
instance [Countable ι] [Nominal α] : Nominal (ι → α) := ⟨fun _ => lies_pi.2 fun _ => Nominal.lies _⟩

theorem exists_lies [Nominal α] (x : α) : ∃ S : Set Site, S.Countable ∧ Lies S x := (Nominal.lies x).exists_countable.imp fun _ h => h.2

def Apart (x : α) (y : β) : Prop := ∃ S, Lies S x ∧ Lies Sᶜ y

@[inherit_doc] scoped infix:50 " ⫫ " => Apart

theorem Lies.apart (l : Lies S x) (k : Lies T y) (d : Disjoint S T) : x ⫫ y := ⟨S, l, k.mono d.subset_compl_left⟩

namespace Apart

@[symm] theorem symm : x ⫫ y → y ⫫ x := fun ⟨S, l, k⟩ => ⟨Sᶜ, k, by simpa⟩
theorem of (a : x ⫫ z) (f : ∀ g : Sym, g • x = x → g • y = y) : y ⫫ z := a.imp fun _ h => ⟨h.1.of f, h.2⟩
theorem of_fixed [Nominal γ] (f : ∀ g : Sym, g • x = x) : x ⫫ z := ⟨∅, .of_fixed f, by simpa using Nominal.lies z⟩

theorem exists_countable : x ⫫ y → ∃ T : Set Site, T.Countable ∧ Lies Tᶜ x ∧ Lies T y := fun ⟨_, l, k⟩ =>
  k.exists_countable.imp fun _ h => ⟨h.2.1, l.mono (subset_compl_comm.1 h.1), h.2.2⟩

theorem prod : x ⫫ z → y ⫫ z → (x, y) ⫫ z := fun ⟨S, l, k⟩ ⟨T, m, n⟩ =>
  ⟨S ∪ T, lies_prod.2 ⟨l.mono subset_union_left, m.mono subset_union_right⟩, by simpa using k.inter n⟩

theorem of₂ {w : δ} (a : x ⫫ z) (b : y ⫫ z) (f : ∀ g : Sym, g • x = x → g • y = y → g • w = w) : w ⫫ z := (a.prod b).of (by simpa using f)
theorem apply {x : ι → α} (a : x ⫫ z) (i) : x i ⫫ z := a.of fun _ e => congrFun e i

theorem smul (g : Sym) : x ⫫ y → g • x ⫫ g • y := fun ⟨S, l, k⟩ => ⟨g '' S, l.image g, g.image_compl S ▸ k.image g⟩

theorem exists_copy [Nominal β] (a : x ⫫ z) (y : β) : ∃ g : Sym, g • x = x ∧ g • y ⫫ z := by
  obtain ⟨T, c, l, k⟩ := a.exists_countable
  exact (l.exists_copy c (Nominal.lies y)).imp fun g h => ⟨h.1, symm ⟨T, k, h.2⟩⟩

theorem fixed (a : x ⫫ x) (g : Sym) : g • x = x := let ⟨_, l, k⟩ := a; (l.inter k).fixed (by simp)

end Apart

theorem apart_comm : x ⫫ y ↔ y ⫫ x := ⟨.symm, .symm⟩
@[simp] theorem smul_apart_smul : g • x ⫫ g • y ↔ x ⫫ y := ⟨fun a => by simpa using a.smul g⁻¹, .smul g⟩
@[simp] theorem prod_apart : (x, y) ⫫ z ↔ x ⫫ z ∧ y ⫫ z := ⟨fun a => ⟨a.of (by simp +contextual), a.of (by simp)⟩, fun a => a.1.prod a.2⟩
@[simp] theorem apart_prod : z ⫫ (x, y) ↔ z ⫫ x ∧ z ⫫ y := by simp [apart_comm (x := z)]

theorem pi_apart [Finite ι] [Nominal γ] {x : ι → α} : x ⫫ z ↔ ∀ i, x i ⫫ z := by
  refine ⟨Apart.apply, fun a => ?_⟩
  choose S l k using a
  have := Fintype.ofFinite ι
  have (t : Finset ι) : Lies (⋂ i ∈ t, (S i)ᶜ) z := by
    classical induction t using Finset.induction with
    | empty => simpa using Nominal.lies z
    | insert i t _ q => simpa using (k i).inter q
  exact ⟨⋃ i, S i, lies_pi.2 fun i => (l i).mono (subset_iUnion S i), by simpa using this .univ⟩

theorem exists_apart_copy [Nominal α] [Nominal γ] (x : α) (z : γ) : ∃ g : Sym, g • x ⫫ z :=
  ((pi_apart (x := fun _ : Empty => x) (z := z)).2 (by simp)).exists_copy x |>.imp fun _ h => h.2

syntax "apart_step" : tactic
macro_rules | `(tactic| apart_step) => `(tactic| with_reducible apply Apart.prod)

@[ext] structure Frame where
  toFun : ℕ → Site
  injective : Injective toFun

namespace Frame
variable {a b : Frame}

instance : CoeFun Frame fun _ => ℕ → Site := ⟨toFun⟩

instance : MulAction Sym Frame where
  smul g a := ⟨g ∘ a, g.injective.comp a.injective⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem smul_apply (n) : (g • a) n = g (a n) := rfl
theorem smul_eq_iff : g • a = b ↔ ∀ n, g (a n) = b n := by simp [Frame.ext_iff, funext_iff]
theorem lies (a : Frame) : Lies (range a) a := (Laurent.lies_iff (countable_range _)).2 (by simp [smul_eq_iff])
instance : Nominal Frame := ⟨fun a => a.lies.mono (subset_univ _)⟩

theorem lies_iff : Lies S a ↔ range a ⊆ S := by
  refine ⟨fun ⟨T, s, c, e⟩ => range_subset_iff.2 fun n => s (by_contra fun h => ?_), a.lies.mono⟩
  obtain ⟨u, -, k⟩ := Site.exists_new Unit (c.insert (a n))
  have := smul_eq_iff.1 (e (.swap (a n) (u ())) fun s m => Equiv.swap_apply_of_ne_of_ne (by grind) (by grind)) n
  exact k () (by simp at this; simp [this])

theorem apart_iff : a ⫫ x ↔ Lies (range a)ᶜ x := ⟨fun ⟨_, l, k⟩ => k.mono (compl_subset_compl.2 (lies_iff.1 l)), fun l => ⟨_, a.lies, l⟩⟩
theorem apart_frame : a ⫫ b ↔ ∀ m n, a m ≠ b n := by rw [apart_iff, lies_iff, range_subset_iff, forall_comm]; simp
theorem apart_pi [Countable ι] {x : ι → α} : a ⫫ x ↔ ∀ i, a ⫫ x i := by simp only [apart_iff, lies_pi]

theorem exists_family (ι : Type*) [Countable ι] [Nominal α] (x : α) : ∃ a : ι → Frame, Pairwise (a · ⫫ a ·) ∧ ∀ i, a i ⫫ x := by
  obtain ⟨S, c, l⟩ := exists_lies x
  obtain ⟨u, i, k⟩ := Site.exists_new (ι × ℕ) c
  exact ⟨fun j => ⟨fun n => u (j, n), fun _ _ e => by simpa using i e⟩, fun _ _ h => by simp [apart_frame, i.eq_iff, h],
    fun j => apart_iff.2 (l.mono (by grind))⟩

theorem exists_fresh [Nominal α] (x : α) : ∃ a : Frame, a ⫫ x := let ⟨a, _, h⟩ := exists_family Unit x; ⟨a (), h ()⟩

instance instNonempty : Nonempty Frame := let ⟨u, i, _⟩ := Site.exists_new ℕ countable_empty; ⟨u, i⟩
instance instInhabited : Inhabited Frame := Classical.inhabited_of_nonempty'

theorem exists_perm [Finite ι] [Nominal α] {a b : ι → Frame} (p : Pairwise (a · ⫫ a ·)) (q : Pairwise (b · ⫫ b ·))
    (h : ∀ i, a i ⫫ x) (k : ∀ i, b i ⫫ x) : ∃ g : Sym, g • x = x ∧ ∀ i, g • a i = b i := by
  obtain ⟨T, c, l, o⟩ := ((pi_apart.2 h).prod (pi_apart.2 k)).exists_countable
  simp only [lies_prod, lies_pi, lies_iff, range_subset_iff] at l
  have := c.to_subtype
  have inj {a : ι → Frame} (p : Pairwise (a · ⫫ a ·)) (l : ∀ i n, a i n ∈ Tᶜ) : Injective (Sum.elim (fun s : T => s.1) fun p : ι × ℕ => a p.1 p.2) :=
    Subtype.val_injective.sumElim (fun ⟨i, m⟩ ⟨j, n⟩ e => by
      obtain rfl : i = j := p.eq fun h => apart_frame.1 h _ _ e
      simpa using (a i).injective e) fun s p e => l p.1 p.2 (e ▸ s.2)
  obtain ⟨g, e⟩ := Site.exists_perm fun x y => (inj p l.1).eq_iff.trans ((inj q l.2).eq_iff (a := x) (b := y)).symm
  exact ⟨g, o.fixed fun s m => e (.inl ⟨s, m⟩), fun i => smul_eq_iff.2 fun n => e (.inr (i, n))⟩

theorem exists_perm₁ [Nominal α] (h : a ⫫ x) (k : b ⫫ x) : ∃ g : Sym, g • x = x ∧ g • a = b := by
  simpa using exists_perm (a := fun _ : Unit => a) (b := fun _ => b) Subsingleton.pairwise Subsingleton.pairwise (fun _ => h) fun _ => k

theorem exists_smul_eq (a b : Frame) : ∃ g : Sym, g • a = b :=
  (Site.exists_perm fun m n => a.injective.eq_iff.trans (b.injective.eq_iff (a := m) (b := n)).symm).imp fun _ => smul_eq_iff.2

theorem exists_perm₂ {a' b' : Frame} (h : a ⫫ b) (k : a' ⫫ b') : ∃ g : Sym, g • a = a' ∧ g • b = b' := by
  obtain ⟨g, rfl⟩ := exists_smul_eq a a'
  obtain ⟨f, e⟩ := exists_perm₁ (h.symm.smul g) k.symm
  exact ⟨f * g, by simpa [mul_smul]⟩

theorem _root_.GaussianFoundations.Laurent.Apart.exists_frame (h : x ⫫ z) : ∃ a : Frame, a ⫫ z ∧ Lies (range a) x := by
  obtain ⟨T, c, l, o⟩ := h.exists_countable
  obtain ⟨S, s, d, l⟩ := l.exists_countable
  obtain ⟨u, i, k⟩ := Site.exists_new ℕ c
  have := (d.union (countable_range u)).to_subtype
  have := ((infinite_range_of_injective i).mono (subset_union_right (s := S))).to_subtype
  obtain ⟨e⟩ : Nonempty (ℕ ≃ ↥(S ∪ range u)) := nonempty_equiv_of_countable
  refine ⟨⟨Subtype.val ∘ e, Subtype.val_injective.comp e.injective⟩, Apart.symm ⟨T, o, lies_iff.2 ?_⟩, l.mono ?_⟩ <;>
    simp only [e.surjective.range_comp, Subtype.range_coe] <;> grind

theorem exists_hom (h : ∀ g : Sym, g • a = a → g • x = x) : ∃ f : Frame →[Sym] α, f a = x := by
  choose p e using exists_smul_eq a
  have k {g g' : Sym} (e : g • a = g' • a) : g • x = g' • x := by rw [← inv_smul_eq_iff, ← mul_smul] at e ⊢; exact h _ e
  exact ⟨⟨fun b => p b • x, fun g b => (k (by simp [mul_smul, e])).trans (mul_smul ..)⟩, h _ (e a)⟩

def fst (a : Frame) : Frame := ⟨fun n => a (2 * n), fun _ _ e => by simpa using a.injective e⟩
def snd (a : Frame) : Frame := ⟨fun n => a (2 * n + 1), fun _ _ e => by simpa using a.injective e⟩

@[simp] theorem smul_fst : g • a.fst = (g • a).fst := rfl
@[simp] theorem smul_snd : g • a.snd = (g • a).snd := rfl
@[simp] theorem fst_apart_snd : a.fst ⫫ a.snd := apart_frame.2 fun _ _ e => by have := a.injective e; omega
@[simp] theorem snd_apart_fst : a.snd ⫫ a.fst := fst_apart_snd.symm
theorem fst_apart (h : a ⫫ z) : a.fst ⫫ z := h.of (by simp +contextual)
theorem snd_apart (h : a ⫫ z) : a.snd ⫫ z := h.of (by simp +contextual)

theorem apart_fst (h : z ⫫ a) : z ⫫ a.fst := (fst_apart h.symm).symm
theorem apart_snd (h : z ⫫ a) : z ⫫ a.snd := (snd_apart h.symm).symm

theorem ext_parts (h : a.fst = b.fst) (k : a.snd = b.snd) : a = b := by
  ext n; obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  exacts [congrArg (· m) h, congrArg (· m) k]

theorem apart_of_parts (h : a.fst ⫫ z) (k : a.snd ⫫ z) : a ⫫ z := h.of₂ k fun g => ext_parts (a := g • a)

theorem exists_parts (h : a ⫫ b) : ∃ p : Frame, p.fst = a ∧ p.snd = b :=
  let ⟨g, e⟩ := exists_perm₂ (fst_apart_snd (a := a)) h; ⟨g • a, e⟩

end Frame

theorem Apart.hom (f : α →[Sym] β) (h : x ⫫ z) : f x ⫫ z := h.of fun g e => by rw [← map_smul, e]

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible apply Apart.hom)

syntax "apart_close" : tactic

macro_rules | `(tactic| apart_close) => `(tactic| with_reducible first
  | assumption | (apply Apart.symm; assumption) | exact Frame.fst_apart_snd | exact Frame.snd_apart_fst
  | (apply Frame.fst_apart; apart_close) | (apply Frame.snd_apart; apart_close)
  | (apply Frame.apart_fst; apart_close) | (apply Frame.apart_snd; apart_close))

macro "apart" : tactic => `(tactic| focus (
  (repeat' first | apart_close | apart_step) <;> (apply Apart.symm; repeat' first | apart_close | apart_step) <;> fail "apart failed"))

end GaussianFoundations.Laurent
