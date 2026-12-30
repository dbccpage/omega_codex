import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.Frequencies

noncomputable section

open MeasureTheory Real Set NumberField

namespace FontaineMazurTheory.Local.Tower

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ}
  {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] (T : Tower K Ω G)

def CarriesInfinity : Prop :=
  ∀ D, Weil.IsTest D → 0 ≤ D → tsupport D ⊆ Ioi 0 → Weil.pairing D 0 ≤ ∫ v, ∫ φ, D φ.u ∂T.kernel v

def archTotal : Measure (Pt K) := (volume.restrict {v | T.prime v = 0}).bind T.kernel

def archMass (v : T.Place) : ℝ :=
  if T.prime v = 0 then (∫⁻ φ in rectangle (Ioc 0 1) (T.gal.ker : Set K), .ofReal (1 - exp (-φ.u)) ∂T.kernel v).toReal else 0

structure IsRealPlace (v : T.Place) : Prop where
  pos : 0 < T.archMass v
  kernel_eq : ∀ {s}, MeasurableSet s → s ⊆ Ioi 0 →
    T.kernel v (rectangle s T.gal.ker) = ∫⁻ t in s, .ofReal (T.archMass v / (1 - exp (-t)))
  exists_u_eq : ∀ t, ∃ φ ∈ localSet (T.kernel v), φ.u = t ∧ T.gal φ.sheet = 1
  exists_conj : ∃ j ∈ localSet (T.kernel v), j.u = 0 ∧ (∃ e : Ω →+* ℂ, ComplexEmbedding.IsConj e (T.gal j.sheet)) ∧
    ∀ φ ∈ localSet (T.kernel v), T.gal φ.sheet = 1 ∨ T.gal φ.sheet = T.gal j.sheet

structure IsComplexChart (v : T.Place) (ψ : K → ℂ) (h : ℂˣ →* Pt K) : Prop where
  continuous : Continuous h
  u_eq : ∀ z, (h z).u = 2 * log ‖(z : ℂ)‖
  character : ∀ z, ψ (h z).sheet = z / ‖(z : ℂ)‖
  mem_range : ∀ φ, φ ∈ range h ↔ φ ∈ localSet (T.kernel v) ∧ T.gal φ.sheet = 1
  conj : ∀ j ∈ localSet (T.kernel v), T.gal j.sheet ≠ 1 → ∀ z, j * h z * j⁻¹ = h (star z)

end FontaineMazurTheory.Local.Tower
