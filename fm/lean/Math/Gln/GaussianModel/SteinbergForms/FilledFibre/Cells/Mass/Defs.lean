import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.LeafPieces
import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.Basic

noncomputable section
namespace SteinbergForms.Filling.Cells
open SteinbergRankThree.Half Filter Set SteinbergForms.Leaf
open SteinbergForms.Local (ring add_le)
open SteinbergRankThree.Datum (ℓ)

variable [SteinbergRankThree.Datum] {n : ℕ} {S α ι ν : Type}

instance instIsDirectedOrderProdCoefFinset : IsDirectedOrder (Coef × Finset α) := by classical infer_instance

def closed {R : Type} [CommRing R] [Algebra R Cl] (Y : Set S) (A : Subalgebra R (S → Cl)) : Subalgebra R (S → Cl) where
  carrier := {f | (∃ M > 0, ∀ y ∈ Y, ‖f y‖ ≤ M) ∧ ∀ ε > 0, ∃ g ∈ A, ∀ y ∈ Y, ‖g y - f y‖ ≤ ε}
  algebraMap_mem' c := ⟨⟨‖algebraMap R Cl c‖ + 1, by positivity, by simp⟩, fun ε p => ⟨_, A.algebraMap_mem c, by simp [p.le]⟩⟩
  add_mem' := fun ⟨⟨M, p, a⟩, h⟩ ⟨⟨N, q, b⟩, k⟩ => ⟨⟨M + N, by positivity, fun s m => norm_add_le_of_le (a s m) (b s m)⟩, fun ε p =>
    let ⟨_, a, h⟩ := h ε p; let ⟨_, b, k⟩ := k ε p; ⟨_, add_mem a b, fun s m => by simpa [add_sub_add_comm] using add_le (h s m) (k s m)⟩⟩
  mul_mem' {f g} := fun ⟨⟨M, p, a⟩, h⟩ ⟨⟨N, q, b⟩, k⟩ => ⟨⟨M * N, by positivity, fun s m => norm_mul_le_of_le (a s m) (b s m)⟩, fun ε o => by
    obtain ⟨F, i, h⟩ := h (ε / N) (by positivity)
    obtain ⟨G, j, k⟩ := k (min (ε / M) N) (by positivity)
    refine ⟨_, mul_mem i j, fun s m => ?_⟩
    have l := add_le ((k s m).trans (min_le_right ..)) (b s m)
    rw [sub_add_cancel] at l
    rw [show (F * G) s - (f * g) s = (F s - f s) * G s + (G s - g s) * f s by simp; ring]
    exact add_le (by grw [norm_mul, h s m, l, div_mul_cancel₀ _ q.ne']) (by grw [norm_mul, k s m, a s m, min_le_left, div_mul_cancel₀ _ p.ne'])⟩

def polysIn (u : α → S → Cl) (s : Coef × Finset α) : Subalgebra s.1.field (S → Cl) := Algebra.adjoin _ (u '' s.2)

def regular (Y : Set S) (u : α → S → Cl) : Subalgebra Cl (S → Cl) where
  carrier := {f | ∀ᶠ s in atTop, f ∈ closed Y (polysIn u s)}
  algebraMap_mem' c := prod_atTop_atTop_eq (α := Coef) (β := Finset α) ▸
    ((Coef.eventually_mem c).prod_inl _).mono fun s m => Subalgebra.algebraMap_mem _ (⟨c, m⟩ : s.1.field)
  add_mem' a b := b.mp (a.mono fun _ => add_mem)
  mul_mem' a b := b.mp (a.mono fun _ => mul_mem)

variable (n) in
def coords (u : α → S → Cl) (k : ℕ) (j : Fin n × Fin n ⊕ α) (p : S × Pt n) : Cl := Sum.elim (zeta k · p.2) (u · p.1) j

def total (Y : Set S) (P : S → Set (Pt n)) : Set (S × Pt n) := {p | p.1 ∈ Y ∧ p.2 ∈ P p.1}

def ofLevel (k : ℕ) (P : Set (Pt n)) : Subalgebra Cl (Pt n → Cl) where
  carrier := {f | ∀ᶠ 𝕜 in atTop, Stage.Analytic (𝕜, k) P f}
  algebraMap_mem' c := (Coef.eventually_mem c).mono fun _ m => .const (c := c) m
  add_mem' a b := b.mp (a.mono fun _ => .add)
  mul_mem' a b := b.mp (a.mono fun _ => .mul)

variable [Fintype ι] [Fintype ν]

def power {M : Type} [CommMonoid M] (x : ι → M) (J : ι →₀ ℕ) : M := ∏ i, x i ^ J i

structure Expands (P : Set (Pt n)) (Z : ι → Pt n → Cl) (k : ℕ) (β : ν → Pt n → Cl) (c : ν → (ι →₀ ℕ) → (Pt n → Cl) →ₗ[Cl] Cl) (C : ℝ → ℝ) : Prop where
  periodic : ∀ z ∈ P, ∀ w, (∀ p, zeta k p w = zeta k p z) → w ∈ P
  bdd : ∃ R < 1, ∀ z ∈ P, ‖z.entry‖ ≤ R
  Z_mem (i) : Z i ∈ ring (zeta k)
  β_mem (a) : β a ∈ ring (zeta k)
  Z_le (i) : ∀ z ∈ P, ‖Z i z‖ ≤ 1
  β_le (a) : ∀ z ∈ P, ‖β a z‖ ≤ 1
  one_le (ε) : 1 ≤ C ε
  le {f ε r B} : f ∈ ofLevel k P → 0 < ε → (∀ i, r i ∈ Icc ε 1) → 0 ≤ B → (∀ z ∈ inner P (‖Z · ·‖) r, ‖f z‖ ≤ B) → ∀ a J, ‖c a J f‖ * power r J ≤ C ε * B
  tendsto {f} : f ∈ ofLevel k P → ∀ a, Tendsto (c a · f) cofinite (nhds 0)
  rest {f B} (F : Finset (ι →₀ ℕ)) : f ∈ ofLevel k P → 0 ≤ B → ∀ z ∈ P, (∀ a, ∀ J ∉ F, ‖c a J f‖ * power (‖Z · z‖) J ≤ B) →
    ‖f z - ∑ a, ∑ J ∈ F, c a J f * (power (Z · z) J * β a z)‖ ≤ B
  shift {f} : f ∈ ofLevel k P → ∀ a I J, c a J (power Z I * f) = open Classical in if I ≤ J then c a (J - I) f else 0
  rational : ∀ᶠ 𝕜 in atTop, ∀ f, Stage.Analytic (𝕜, k) P f → ∀ a J, c a J f ∈ 𝕜
  fixes : ∀ᶠ 𝕜 in atTop, Stage.Fixes (𝕜, k) (· ∈ P)

structure IsSplit (P : Set (Pt n)) (Z : ι → Pt n → Cl) (k m : ℕ) (β : ν → Pt n → Cl) (c : ν → (ι →₀ ℕ) → (Pt n → Cl) →ₗ[Cl] Cl) (C : ℝ → ℝ) : Prop
    extends Expands P Z k β c C where
  trace : ∑ a, c a 0 (β a) = m

def Agrees (P : Set (Pt n)) (ρ : ι → Pt n → ℝ) (ε : ℝ) (Z : ι → Pt n → Cl) : Prop := ∀ i, ∀ z ∈ P, max ‖Z i z‖ ε = max (ρ i z) ε

def HasDegree (P : Set (Pt n)) (Z : ι → Pt n → Cl) (k m : ℕ) : Prop := ∃ (ν : Type) (_ : Fintype ν) (β : ν → _) (c C : _), IsSplit P Z k m β c C

def HasMass (P : Set (Pt n)) (ρ : ι → Pt n → ℝ) (μ : ℚ) : Prop :=
  ∀ ε > 0, ∃ Z, Agrees P ρ ε Z ∧ ∀ᶠ k in atTop, ∃ m, HasDegree P Z k m ∧ m = μ * ℓ ^ (k * (n * n))

def mass (P : Set (Pt n)) (ρ : ι → Pt n → ℝ) : ℚ := Classical.epsilon (HasMass P ρ)

structure Charts (Y : Set S) (u : α → S → Cl) (P : S → Set (Pt n)) (Z : ι → S × Pt n → Cl) (k : ℕ) where
  ν : Type
  [fintype : Fintype ν]
  β : ν → S × Pt n → Cl
  c : S → ν → (ι →₀ ℕ) → (Pt n → Cl) →ₗ[Cl] Cl
  C : ℝ → ℝ
  deg : S → ℕ
  Z_mem (i) : Z i ∈ ring (coords n u k)
  β_mem (a) : β a ∈ ring (coords n u k)
  split : ∀ y ∈ Y, IsSplit (P y) (fun i z => Z i (y, z)) k (deg y) (fun a z => β a (y, z)) (c y) C
  along : ∀ᶠ s in atTop, ∀ F ∈ closed (total Y P) (polysIn (coords n u k) (s.1, Finset.univ.disjSum s.2)), ∀ a J,
    (fun y => c y a J fun z => F (y, z)) ∈ closed Y (polysIn u s)

attribute [instance] Charts.fintype

def integral (V : Set (Pt n)) (f : {f : analytic V // ∀ z ∈ V, ‖f.1 z‖ ≤ 1}) : Pt n → Cl := f.1.1

end SteinbergForms.Filling.Cells
