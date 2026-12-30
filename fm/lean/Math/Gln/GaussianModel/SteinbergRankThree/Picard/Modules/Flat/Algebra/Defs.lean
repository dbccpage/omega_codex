import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Defs

namespace SteinbergRankThree.Picard.Modules.Flat

open GaussianFoundations Lin.Sub Filter Finset

variable {Ω : Lin} [Ranked Ω] {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α] {h l J : ℕ}

noncomputable def kernelImageRank (g : κ → ι → Ω.Map Unit Unit) (p : ι → α → Ω.Map Unit Unit) (t : Ω.Map Unit Unit) (Y : ι → Ω.Sub Unit)
    (Z : κ → Ω.Sub Unit) (Y' : α → Ω.Sub Unit) (Z' : ι → Ω.Sub Unit) : ℝ :=
  exc ((t.right ι).image (.pi Y ⊓ (Lin.Map.matrix g).preimage (.pi Z))) ((Lin.Map.matrix p).image (.pi Y') ⊔ .pi Z')

def Almost (μ : ℕ → ℝ) (P : ℕ → ℝ → Prop) : Prop := ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, P n (ε * μ n)

abbrev Deg (J : ℕ) := ℕ × (Fin J → ℕ)

abbrev Deg.up (c : Fin J) (e : Deg J) : Deg J := (e.1, e.2 + Pi.single c 1)

structure Deg.IsNarrowCorner (h : ℕ) (c : Fin J) (e : Deg J) : Prop where
  auxiliary_le : e.1 ≤ h
  leaf_le : e.2 ≤ 1
  idle : e.2 c = 0

variable (Ω J) in
structure Pieces where
  (top bot : Deg J → Ω.Sub Unit)

def Pieces.Maps (X : Pieces Ω J) (f : Ω.Map Unit Unit) (e e' : Deg J) : Prop := f.image (X.top e) ≤ X.top e' ∧ f.image (X.bot e) ≤ X.bot e'

variable (Ω h l J) in
structure Ops where
  own : ℕ → Fin h → Ω.Map Unit Unit
  leaf : Fin J → ℕ → Fin l → Ω.Map Unit Unit
  netAction_comm (a i c d j x) : own a i (leaf c d j x) = leaf c d j (own a i x)
  leaf_comm {c c'} (d i d' j x) : c ≠ c' → leaf c d i (leaf c' d' j x) = leaf c' d' j (leaf c d i x)

namespace Ops

variable (o : Ops Ω h l J)

structure Acts (X : Pieces Ω J) (D : ℕ) : Prop where
  own {a k} (i) : a < h → (∀ c, k c ≤ D) → X.Maps (o.own a i) (a, k) (a + 1, k)
  leaf {a k c} (j) : a ≤ h → (∀ c, k c ≤ D) → k c < D → X.Maps (o.leaf c (k c) j) (a, k) (a, k + Pi.single c 1)
  netAction_comm {a k x} (i j) : x ∈ X.top (a, k) → o.own (a + 1) i (o.own a j x) = o.own (a + 1) j (o.own a i x)
  leaf_comm {a k x} (c i j) : x ∈ X.top (a, k) → o.leaf c (k c + 1) i (o.leaf c (k c) j x) = o.leaf c (k c + 1) j (o.leaf c (k c) i x)

inductive Word (c : Fin J) : Deg J → Deg J → Ω.Map Unit Unit → Prop
  | zero (e e') : Word c e e' 0
  | one (e) : Word c e e 1
  | own {a k} (i) : a < h → k ≤ 1 → Word c (a, k) (a + 1, k) (o.own a i)
  | leaf {a k c'} (j) : a ≤ h → k ≤ 1 → k c' = 0 → c' ≠ c → Word c (a, k) (a, k + Pi.single c' 1) (o.leaf c' 0 j)
  | sub {e e' f g} : Word c e e' f → Word c e e' g → Word c e e' (f - g)
  | mul {e e' e'' f g} : Word c e' e'' f → Word c e e' g → Word c e e'' (f * g)

end Ops

structure Standard (o : ℕ → Ops Ω h l J) (X : ℕ → Pieces Ω J) (μ : ℕ → ℝ) : Prop where
  pos : ∀ᶠ n in hyperfilter ℕ, 0 < μ n
  acts (D) : ∀ᶠ n in hyperfilter ℕ, (o n).Acts (X n) D
  size {a} : a ≤ h → ∃ C : ℝ, ∀ k, ∀ᶠ n in hyperfilter ℕ, exc ((X n).top (a, k)) ((X n).bot (a, k)) ≤ C * (1 + ∑ c, (k c : ℝ)) ^ 2 * μ n
  own (k) : Almost μ fun n => Exact (o n).own (fun a => (X n).top (a, k)) fun a => (X n).bot (a, k)
  leaf {a} (k : Fin J → ℕ) (c) : a ≤ h → Almost μ fun n =>
    Exact (fun d => (o n).leaf c (k c + d)) (fun d => (X n).top (a, k + Pi.single c d)) fun d => (X n).bot (a, k + Pi.single c d)

structure Follows (o : ℕ → Ops Ω h l J) (X : ℕ → ℕ → Pieces Ω J) (μ : ℕ → ℕ → ℝ) (W : ℕ → Pieces Ω J) (ν : ℕ → ℝ) : Prop where
  pos : ∀ᶠ n in hyperfilter ℕ, 0 < ν n
  acts : ∀ᶠ n in hyperfilter ℕ, (o n).Acts (W n) 1
  kills {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α] {c} {e : ι → Deg J} {e₁ : κ → Deg J} {e₀ : α → Deg J}
    {g : ℕ → κ → ι → Ω.Map Unit Unit} {p : ℕ → ι → α → Ω.Map Unit Unit} (j) :
    (∀ i, (e i).IsNarrowCorner h c) → (∀ k, (e₁ k).IsNarrowCorner h c) → (∀ a, (e₀ a).IsNarrowCorner h c) →
    (∀ n k i, (o n).Word c (e i) (e₁ k) (g n k i)) → (∀ n i a, (o n).Word c (e₀ a) (e i) (p n i a)) →
    (∀ m, Almost (μ m) fun n ε => kernelImageRank (g n) (p n) 1 ((X m n).top ∘ e) ((X m n).bot ∘ e₁) ((X m n).top ∘ e₀) ((X m n).bot ∘ e) ≤ ε) →
      Almost ν fun n ε => kernelImageRank (g n) (p n) ((o n).leaf c 0 j) ((W n).top ∘ e) ((W n).bot ∘ e₁)
        ((W n).top ∘ Deg.up c ∘ e₀) ((W n).bot ∘ Deg.up c ∘ e) ≤ ε
  generate {α : Type} [Fintype α] {c} {e : Deg J} {e₀ : α → Deg J} {p : ℕ → α → Ω.Map Unit Unit} :
    e.IsNarrowCorner h c → (∀ a, (e₀ a).IsNarrowCorner h c) → (∀ n a, (o n).Word c (e₀ a) e (p n a)) →
    (∀ m, Almost (μ m) fun n ε => exc ((X m n).top e) ((univ.sup fun a => (p n a).image ((X m n).top (e₀ a))) ⊔ (X m n).bot e) ≤ ε) →
      Almost ν fun n ε => exc ((W n).top (e.up c)) ((univ.sup fun a => (p n a).image ((W n).top ((e₀ a).up c))) ⊔ (W n).bot (e.up c)) ≤ ε

end SteinbergRankThree.Picard.Modules.Flat
