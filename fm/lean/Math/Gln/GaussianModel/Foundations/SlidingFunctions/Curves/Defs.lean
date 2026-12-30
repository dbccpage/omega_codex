import Gln.GaussianModel.Foundations.SlidingFunctions.Defs
import Gln.GaussianModel.Foundations.Statement.SlidingFunctions
import Gln.GaussianModel.Foundations.Motives.Trace.Energy
import Gln.GaussianModel.Foundations.Graphs.Excess

noncomputable section
namespace GaussianFoundations.Motives.Curve
open Filter MeasureTheory Set Places Graphs
open Rules (IsOpenProfile mass comass)
open Integers (placesOver)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (C : Curve D Z)

structure SharpAt (p : Nat.Primes) (v : L.Place) : Prop where
  ord_pos : 0 < D.ord p v
  period {w : ℕ} {ψ} (k : ℤ) : IsOpenProfile ψ → mass ψ < w → val v (C.K w (Z.shift (C.frob (p, v) ^ k) ψ)) = val v (C.K w ψ)
  crossing {w : ℕ} {ψ α} {h : ℝ} (k : ℕ) : IsOpenProfile ψ → IsOpenProfile α → mass ψ < w → 0 < h →
    (∀ z, 0 < α (z * C.frob (p, v) ^ k) → α (z * C.frob (p, v) ^ k) + h / Z.exp z ≤ ψ z) → ReductionLE v (h * Real.log p * D.ord p v) (C.K w ψ) (C.K w α)
  excAt_zero {w : ℕ} {φ α} : IsOpenProfile φ → IsOpenProfile α → mass φ < w → mass α < w →
    excessAtDepth (C.K w φ) (C.K w α) v 0 = exc (val v (C.K w φ)) (val v (C.K w α))
  twist {w w' : ℕ} {χ φ α} : IsOpenProfile χ → IsOpenProfile φ → IsOpenProfile α → mass χ + mass (φ ⊔ α) < w → mass (φ ⊔ α) < w' →
    ∀ a, w * excessAtDepth (C.K w (χ + φ)) (C.K w (χ + α)) v a = w' * excessAtDepth (C.K w' φ) (C.K w' α) v a
  length {w : ℕ} {φ α} {m : ℝ} : IsOpenProfile φ → IsOpenProfile α → Continuous φ → Continuous α → mass (φ ⊔ α) < w →
    (∀ k ≠ (1 : ℤ), ∀ z ∈ tsupport φ, z * C.frob (p, v) ^ k ∉ tsupport α) → 0 ≤ m → (∀ z ∈ tsupport φ, ∀ y, Z.exp z * (φ z + α y) < m) →
      m * Real.log p * D.ord p v * mass α - w * excessUpToDepth (C.K w φ) (C.K w α) v (m * Real.log p * D.ord p v) =
        Real.log p * D.ord p v * ∫ z, Z.exp z * φ z * α (z * C.frob (p, v))

class Sharp : Prop where
  out : ∀ p ∈ C.good, ∀ᵐ v ∂placesOver D p, C.SharpAt p v

theorem sharp [C.Sharp] {p} (good : p ∈ C.good) : ∀ᵐ v ∂placesOver D p, C.SharpAt p v := Sharp.out p good

structure IsFiniteEnergyCutoff (χ : Z → ℝ) : Prop where
  continuous : Continuous χ
  nonneg : 0 ≤ χ
  mul_real (z t) : χ (z * Z.real t) = χ z
  finite : C.energy ((Z.pos ⁻¹' Ioo 0 1).indicator χ) ≠ ∞

end Motives.Curve

namespace SlidingFunctions
open GaussianFoundations.Motives Filter MeasureTheory Set Galois
open Integers (placesOver Cover Acts)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Z' : Flow} (T : Tower D Z)

structure IsShortUnimodal (φ : ℝ → ℝ) : Prop where
  mem (ξ) : φ ξ ∈ Icc 0 1
  lsc : LowerSemicontinuous φ
  once : QuasiconcaveOn ℝ univ φ
  short : ∃ a, Function.support φ ⊆ Ioo a (a + 1 / 2)

structure Tower.Curves {F : Frobenii D} {N : SubField L} {ρ : Acts Z N} (M : Motives.Tower F ρ) : Prop where
  frob : M.frob = T.θ
  galois : M.galois = T.galois
  inertia : M.inertia = T.inertia
  sharp {Z' : Flow} (q : Onto Z Z') (h) : (M.curve q h).Sharp
  exists_auxiliaryFunction {Z' : Flow} (q : Onto Z Z') (h) {A U : Set Z'} : IsClosed A → IsOpen U → A ⊆ U →
    ∃ χ, (M.curve q h).IsFiniteEnergyCutoff χ ∧ χ ≤ 1 ∧ ∀ z, (Z'.phase z ∈ A → χ z = 1) ∧ (Z'.phase z ∉ U → χ z = 0)
  energy_le {Z' : Flow} (q : Onto Z Z') (h) {χ} : (M.curve q h).IsFiniteEnergyCutoff χ →
    ∃ C : ℝ, ∀ (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E] (φ), IsShortUnimodal φ →
      ∑' g : GalQ ⧸ E.fixingSubgroup, M.energy (Trace.part (fun z => ↑(M.galois z)) g fun z => χ (q z) * φ (Z.pos z)) ≤
        .ofReal (C * (genus E + Real.log (∫ ξ, φ ξ)⁻¹) * ∫ ξ, Real.exp ξ * φ ξ)

class HasCurves : Prop where
  out : ∃ (F : Frobenii D) (N : SubField L) (ρ : Acts Z N) (M : Motives.Tower F ρ), T.Curves M

namespace Tower

namespace Curves
variable {T} {F : Frobenii D} {N : SubField L} {ρ : Acts Z N} {M : Motives.Tower F ρ} (h : T.Curves M)

def copy : Motives.Tower F ρ := { M with
  frob := T.θ, galois := T.galois, inertia := T.inertia, measurable_frob := T.measurable_θ, pos_frob := T.pos_θ, surjective := T.surjective
  equidistributed := T.equidistributed, pos_inertia := T.pos_inertia, galois_inertia := T.galois_inertia
  isCode := h.frob ▸ M.isCode, frob_curve := h.frob ▸ M.frob_curve, good_iff := h.inertia ▸ M.good_iff
  galois_frob := h.frob ▸ h.galois ▸ M.galois_frob, energy_strip := h.galois ▸ M.energy_strip }

theorem copy_eq : h.copy = M := by simp only [copy, ← h.frob, ← h.galois, ← h.inertia]

theorem curves_copy : T.Curves h.copy := h.copy_eq.symm ▸ h

end Curves

structure HasLFunctions : Prop where
  lie {Z' : Flow} (q : Onto Z Z') : Z'.Lie → ∃ (N : ℕ) (g : ℕ → Z'.ker), Statement.HasLFunctions N g ∧ ∀ p : Nat.Primes, g p = Z'.phase (q (T.cls p))

variable [h : HasCurves T]

def old : Motives.Tower h.out.choose h.out.choose_spec.choose_spec.choose := h.out.choose_spec.choose_spec.choose_spec.choose_spec.copy

@[simp] theorem underlying_frobenius : T.old.frob = T.θ := rfl
@[simp] theorem underlying_galois : T.old.galois = T.galois := rfl
@[simp] theorem underlying_inertia : T.old.inertia = T.inertia := rfl

theorem curves : T.Curves T.old := Curves.curves_copy _

instance (q : Onto Z Z') (lie) : (T.old.curve q lie).Sharp := T.curves.sharp q lie

end Tower

variable (Θ : Integers.Theta L) (F : Frobenii Θ.primes)

structure Ground : Prop where
  large : Integers.Large L
  readings : HasReadings L
  appendix : Appendix Θ F
  extension : ∃ (Z₀ : Flow) (M₀ : Cover Θ Z₀), ∀ (Z : Flow) (M : Cover Θ Z), M₀.field ≤ M.field → ∃ E : Extension Θ F Z, E.toCover = M
  exists_tower {Z : Flow} (E : Extension Θ F Z) : ∃ T : Tower Θ.primes Z, T.toFrobenius = E.toFrobenius ∧ T.HasLFunctions ∧
    ∃ M : Motives.Tower F E.act, T.Curves M ∧ ∀ (Z' : Flow) (q : Onto Z Z') (h), ∃ N, (M.curve q h).BelongsTo N ∧ Restriction E.toCover N q

namespace Ground
variable {Θ F} (G : Ground Θ F) (E : Extension Θ F Z)

def tower : Tower Θ.primes Z :=
  letI T := (G.exists_tower E).choose
  haveI e : T.toFrobenius = E.toFrobenius := (G.exists_tower E).choose_spec.1
  { T with
    toFrobenius := E.toFrobenius, isPart := e ▸ T.isPart, equidistributed := e ▸ T.equidistributed, galois_inertia := e ▸ T.galois_inertia
    law := e ▸ T.law }

@[simp] theorem tower_toFrobenius : (G.tower E).toFrobenius = E.toFrobenius := rfl

private theorem tower_eq : G.tower E = (G.exists_tower E).choose := by
  have ext (T T' : Tower Θ.primes Z) : T.toFrobenius = T'.toFrobenius → T.inertia = T'.inertia → T.cls = T'.cls → T = T' := by
    cases T; cases T'; simp +contextual
  exact ext _ _ (G.exists_tower E).choose_spec.1.symm rfl rfl

theorem hasLFunctions : (G.tower E).HasLFunctions := G.tower_eq E ▸ (G.exists_tower E).choose_spec.2.1

theorem exists_tower_curves_belongsTo : ∃ M : Motives.Tower F E.act, (G.tower E).Curves M ∧
    ∀ (Z' : Flow) (q : Onto Z Z') (h), ∃ N, (M.curve q h).BelongsTo N ∧ Restriction E.toCover N q := G.tower_eq E ▸ (G.exists_tower E).choose_spec.2.2

def old : Motives.Tower F E.act := (G.exists_tower_curves_belongsTo E).choose_spec.1.copy

@[simp] theorem underlying_frobenius : (G.old E).frob = E.θ := rfl
@[simp] theorem underlying_galois : (G.old E).galois = E.galois := rfl
@[simp] theorem underlying_inertia : (G.old E).inertia = (G.tower E).inertia := rfl

theorem curves : (G.tower E).Curves (G.old E) := Tower.Curves.curves_copy _

theorem belongsTo (q : Onto Z Z') (h) : ∃ N, ((G.old E).curve q h).BelongsTo N ∧ Restriction E.toCover N q := (G.exists_tower_curves_belongsTo E).choose_spec.2 Z' q h

instance : HasCurves (G.tower E) := ⟨_, _, _, _, G.curves E⟩

instance (q : Onto Z Z') (lie) : ((G.old E).curve q lie).Sharp := (G.curves E).sharp q lie

include G in
theorem exists_extension (Z : ℕ → Flow) (N : ∀ i, Cover Θ (Z i)) : ∃ (Z' : Flow) (E : Extension Θ F Z'), ∀ i, (N i).field ≤ E.field := by
  obtain ⟨Z₀, M₀, h⟩ := G.extension
  obtain ⟨Z', M, -, le⟩ := G.appendix.composita (fun n => n.casesOn Z₀ Z) fun n => n.casesOn M₀ N
  obtain ⟨E, rfl⟩ := h Z' M (le 0)
  exact ⟨Z', E, fun i => le (i + 1)⟩

end Ground
end GaussianFoundations.SlidingFunctions
