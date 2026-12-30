import Gln.Reciprocity.FontaineMazur.DeRham.Loss.JetLattices
import Gln.Reciprocity.FontaineMazur.GrowingRank.LengthIndependence
import Gln.Reciprocity.FontaineMazur.JetTransfer.Basic

noncomputable section

open Filter Polynomial NumberField IsDedekindDomain MetricLattice FontaineMazurTheory.Format
open scoped BigOperators

namespace FontaineMazurTheory.DeRham.Jet

variable {α : Type} {Λ : DepthSpace} {G : Ground Λ}

def marked (A : Set α → ℝ → G.Sub) (y : α → RealFiltration G.Sub) : G.Sub :=
  ⨆ a, Transfer.sections (A {a}) (y a)

def coker (Y : G.Lat) (K : G.Sub) : ℝ := -val (K.cut G.o (G.tensor.lat Y G.o))

def ofCoeffs {O : Type} [CommRing O] {n : ℕ} : (α × Fin n → O) →ₗ[O] α → O[X] :=
  .pi fun a => ∑ j : Fin n, (monomial (j : ℕ)).comp (.proj (a, j))

abbrev order (R h : ℝ) : ℕ := ⌊R * h⌋₊ + 1

variable (α) in
abbrev Slots (R h : ℝ) : Type := α × Fin (order R h)

variable [Fintype α] [Nonempty α] {F : Type} [Field F] [NumberField F] {P : PrimeDepths Λ} {V : FieldDepths P F}
  (Φ : Formats G V) (𝔭 : HeightOneSpectrum (𝓞 F))

instance (R : ℝ) : Narrow (Slots α R) := by
  refine ⟨Fintype.card α + |R|, (eventually_ge_atTop 1).mono fun h le => ?_⟩
  have h₁ : (⌊R * h⌋₊ : ℝ) ≤ |R| * h :=
    (Nat.cast_le.2 (Nat.floor_mono (by gcongr; exact le_abs_self R))).trans (Nat.floor_le (by positivity))
  rw [add_mul, Real.exp_add, Fintype.card_prod, Fintype.card_fin]
  push_cast
  gcongr
  · nlinarith [Real.add_one_le_exp (Fintype.card α * h), (Fintype.card α).cast_nonneg (α := ℝ)]
  · linarith [Real.add_one_le_exp (|R| * h)]

def coord (R : ℝ) (s : Set α) (t : ℝ) : G.Sub :=
  Φ.sub (α := Slots α R) (fun _ => default) fun h => .pi {i | i.1 ∉ s ∨ (i.2 : ℕ) < ⌊t * h⌋₊} fun _ => ⊥

def lat (R : ℝ) (Y : ℝ → Submodule (𝓞 F) (α → (𝓞 F)[X])) : G.Lat :=
  Φ.lat (α := Slots α R) (fun _ => default) 𝔭 fun h => (Y h).comap ofCoeffs

def colen (R : ℝ) (Y : ℕ → Submodule (𝓞 F) (α → (𝓞 F)[X])) (y : α → RealFiltration G.Sub) : ℝ :=
  R * coker (lat Φ 𝔭 R fun h => Y (order R h)) (marked (coord Φ R) y)

def loss (Δ : ℕ) (Y : ℕ → Submodule (𝓞 F) (α → (𝓞 F)[X])) (y : α → RealFiltration G.Sub) : ℝ :=
  limUnder atTop fun a : ℝ =>
    Δ / 2 * (𝔼 i, ‖(y i).translate (-a)‖ ^ 2) - colen Φ 𝔭 (2 * a) Y (fun i => (y i).translate (-a)) / size (V 𝔭)

end FontaineMazurTheory.DeRham.Jet
