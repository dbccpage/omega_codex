import Gln.GaussianModel.Foundations.Flag.CompleteLattice

noncomputable section
namespace GaussianFoundations.Moduli.Germ
open Set MeasureTheory
variable {α : Type} [Lattice α] [BoundedOrder α] [RankLattice α]

def latticeCorank (Y : α) : ℝ := 1 - rk Y

structure IsLegs (lies : Set (Fin 4) → α → Prop) : Prop where
  rk_top : rk (⊤ : α) = 1
  lat (S) : Flag.IsLat (lies S)
  closed (S) : IsClosed {Y | lies S Y}
  mono {S T Y} : lies S Y → S ⊆ T → lies T Y
  indep {S T Y Z} : lies S Y → lies T Z → Disjoint S T → rk (Y ⊓ Z) = rk Y * rk Z

def Below (N : ℝ) (y y' z : ℝ → α) : Prop :=
  ∀ ⦃a b a' b'⦄, 0 ≤ a → 0 ≤ b → 0 ≤ a' → 0 ≤ b' → a' + b' = a + b → a + b ≤ N → y a ⊓ z b ≤ y' a' ⊔ z b'

structure IsSum (y z s : ℝ → α) : Prop where
  anti : Antitone s
  inf_le {a b} : 0 ≤ a → 0 ≤ b → y a ⊓ z b ≤ s (a + b)
  le_sup {a b} : 0 ≤ a → 0 ≤ b → s (a + b) ≤ y a ⊔ z b

structure IsCube (R : ℝ) (lies : Set (Fin 4) → α → Prop) (x : Fin 4 → ℝ → α) (u : Fin 4 → Fin 4 → ℝ → α) : Prop extends IsLegs lies where
  on_x (i a) : lies {i} (x i a)
  anti_x (i) : Antitone (x i)
  corank_x_eq (i) {a} : 0 ≤ a → a ≤ R → latticeCorank (x i a) = a / R
  symm (i j) : u i j = u j i
  on_u {i j} : i ≠ j → ∀ c, lies {i, j} (u i j c)
  anti_u {i j} : i ≠ j → Antitone (u i j)
  corank_u_eq {i j b c} : i ≠ j → 0 ≤ b → 0 ≤ c → b + c ≤ R → latticeCorank (u i j c ⊔ x j b) = c * b / R ^ 2
  u_below {i j} : i ≠ j → Below R (u i j) (x i) (x j)
  x_below {i j} : i ≠ j → Below R (x i) (u i j) (x j)
  orders {i j a b c} : i ≠ j → 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c ≤ R → latticeCorank (x i a ⊓ x j b ⊔ u i j c) ≤ (a + b) * c / R ^ 2
  pair {i j k b c c'} : i ≠ j → k ≠ j → i ≠ k → 0 ≤ b → 0 ≤ c → 0 ≤ c' → b + c + c' ≤ R →
    c * c' * b / R ^ 3 ≤ latticeCorank (u i j c ⊔ u k j c' ⊔ x j b)
  triangle {i j k b c c' a a'} : i ≠ j → k ≠ j → i ≠ k → 0 ≤ b → 0 ≤ c → 0 ≤ c' → 0 ≤ a → 0 ≤ a' → a + a' = c + c' → b + c + c' ≤ R →
    (u i j c ⊔ x j b) ⊓ (u k j c' ⊔ x j b) ≤ (u i k a ⊔ x k b) ⊔ (u k j a' ⊔ x j b)

def side (N : ℝ) (i : Fin 4) : ℝ := (i.1 + 1) * N

variable [CompleteSpace α]

def event (N : ℝ) (y : Fin 4 → ℝ → α) (U : Set (Fin 4 → ℝ)) : α :=
  Flag.lub fun c : {c // c ∈ U ∧ ∀ i, c i ∈ Icc 0 N} => Finset.univ.inf fun i => y i (c.1 i)

def IsLaw (N : ℝ) (y : Fin 4 → ℝ → α) : Prop := ∀ ⦃U⦄, IsUpperSet U →
  rk (event N y U) = volume.real {p : Fin 4 → ℝ | (∀ i, p i ∈ Icc 0 (side N i)) ∧ (fun i => min (p i) N) ∈ U} / (24 * N ^ 4)

structure IsFamily (N : ℝ) (lies : Set (Fin 4) → α → Prop) (e : Fin 4 → Fin 4 → ℝ → α) : Prop extends IsLegs lies where
  on_edge {i j} : j ≤ i → ∀ a, lies {i, j} (e i j a)
  anti {i j} : j ≤ i → Antitone (e i j)
  corank_edge {i j a} : j ≤ i → 0 ≤ a → a ≤ N → latticeCorank (e i j a) = a / side N i
  tree (p : Fin 4 → Fin 4) : (∀ i, p i ≤ i) → IsLaw N fun i => e i (p i)
  root {i j} : j < i → Below N (e i j) (e i i) (e j j) ∧ Below N (e i i) (e i j) (e j j)
  triangle {i j k} : k < j → j < i → Below N (e i j) (e i k) (e j k) ∧ Below N (e i k) (e i j) (e j k)
  orders {i j a b c} : j < i → 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c ≤ N →
    latticeCorank (e i i a ⊓ e j j b ⊔ e i j c) ≤ (a + b) * c / (side N i * side N j)

structure Cuts where
  (w δ : ℝ)
  n : ℕ

structure Cuts.Beyond (I : Cuts) (j ε : ℝ) : Prop where
  far : j ≤ I.w
  pos : 0 < I.δ
  fine : j * I.δ ≤ 1
  long : ε ≤ I.n * I.δ

variable (α) in
structure Slabs extends Cuts where
  ρ : ℝ
  (x y u s : ℝ → α)

def plus (y z : ℝ → α) (t : ℝ) : α := Flag.lub fun a : Icc 0 t => y a ⊓ z (t - a)

namespace Slabs
variable (V V' : Slabs α) (i : ℕ)

def unit : ℝ := V.n * V.δ * V.ρ
def zero : α := V.s (V.w + i * V.δ + V.δ)
def induce (Y : α) : α := (Y ⊔ V.zero i) ⊓ V.s (V.w + i * V.δ)
def A (t : ℝ) : α := V.induce i (V.y (V.w + i * V.δ - t))
def X (a : ℝ) : α := V.induce i (V.x a)
def M (c : ℝ) : α := V.induce i (V.u c)

def Near (ε : ℝ) : Prop := ∀ t ∈ Icc 0 ε⁻¹, ∀ a ∈ Icc 0 ε⁻¹, ∀ c ∈ Icc 0 ε⁻¹,
  |(∑ i ∈ .range V.n, exc (V.A i t ⊓ V.X i a ⊓ V.M i c) (V.zero i)) / V.unit - max (t - a - c) 0| ≤ ε

def excess (Y Z : ℕ → ℕ → α) : ℝ :=
  (∑ i ∈ .range V.n, ∑ j ∈ .range V'.n, exc (Y i j) (Z i j ⊔ (V.zero i ⊔ V'.zero j))) / (V.unit * V'.unit)

def IsGraph (ε : ℝ) (G : ℝ → ℕ → ℕ → α) : Prop := Antitone G ∧ ∀ t ∈ Icc 0 ε⁻¹, ∀ c ∈ Icc 0 ε⁻¹,
  max (t - c) 0 ^ 2 / 2 - ε ≤ V.excess V' (fun i j => G c i j ⊓ plus (V.A i) (V'.A j) t) ⊥ ∧
  V.excess V' (G c) (fun i j => plus (V.X i) (V'.X j) t) ≤ max (t - c) 0 ^ 2 / 2 + ε ∧
  V.excess V' (G c) (fun i j => plus (V.M i) (V'.M j) t) ≤ max (t - c) 0 ^ 2 / 2 + ε

structure Close (ε : ℝ) : Prop where
  left : V.Near ε
  right : V'.Near ε
  graph : ∃ G, V.IsGraph V' ε G

end Slabs

class Strips : Prop where
  out {ε : ℝ} : 0 < ε → ∃ j, ∀ I I' : Cuts, I.Beyond j ε → I'.Beyond j ε → ∀ᶠ N in Filter.atTop,
    ∀ {α : Type} [Lattice α] [BoundedOrder α] [RankLattice α] [CompleteSpace α] {lies e} {s s' : ℝ → α},
      IsFamily N lies e → IsSum (e 3 3) (e 0 0) s → IsSum (e 2 2) (e 1 1) s' →
        Slabs.Close ⟨I, (4 * N ^ 2)⁻¹, e 3 3, e 0 0, e 3 0, s⟩ ⟨I', (6 * N ^ 2)⁻¹, e 2 2, e 1 1, e 2 1, s'⟩ ε

class Trees : Prop where
  out {α β : Type} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β] [CompleteSpace β]
    {N : ℝ} {lies x u} {Z : α} (q : α → β) : 0 < N → IsCube (8 * N) lies x u → Z = Finset.univ.sup (fun i => x i (side N i)) → q.Surjective →
    (∀ X Y, exc (q X) (q Y) = exc X (Y ⊔ Z) / latticeCorank Z) → ∃ lies', IsFamily N lies' fun i j a => q (if i = j then x i a else u i j a)

end GaussianFoundations.Moduli.Germ
