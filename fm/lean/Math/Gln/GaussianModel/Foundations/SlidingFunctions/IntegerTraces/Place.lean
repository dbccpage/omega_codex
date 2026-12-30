import Gln.GaussianModel.Foundations.SlidingFunctions.Defs
import Gln.GaussianModel.Foundations.Motives.Arithmetic.GaloisFrobenius

namespace GaussianFoundations.SlidingFunctions.Traces
open GaussianFoundations.Motives Filter MeasureTheory Set
open Integers (placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {p : Nat.Primes}
  {H : Subgroup GalQ} {σ : GalQ}

def ConjMod (p : ℕ) (H : Subgroup GalQ) (σ τ : GalQ) : Prop := ∃ g ∈ H, (g * σ * g⁻¹)⁻¹ * τ ∈ inertia p

theorem measurableSet_conjMod (o : IsOpen (H : Set GalQ)) (σ) : MeasurableSet {z | ConjMod p H σ (T.galois z)} := by
  have c := ((H.isClosed_of_isOpen o).isCompact.prod (isClosed_inertia p).isCompact).image (f := fun x => x.1 * σ * x.1⁻¹ * x.2) (by fun_prop)
  convert (c.isClosed.preimage (map_continuous T.galois)).measurableSet
  exact Set.ext fun z => ⟨fun ⟨g, m, i⟩ => ⟨(g, _), ⟨m, i⟩, mul_inv_cancel_left ..⟩,
    fun ⟨x, m, e⟩ => ⟨x.1, m.1, by rw [← e, inv_mul_cancel_left]; exact m.2⟩⟩

theorem conjMod_mul {z u : Z} (m : u ∈ T.inertia p) : ConjMod p H σ (T.galois (z * u)) ↔ ConjMod p H σ (T.galois z) := by
  simp only [ConjMod, map_mul, ← mul_assoc, mul_mem_cancel_right (T.galois_inertia p u m)]

theorem isFrobMod_cls (p : Nat.Primes) : IsFrobMod p (T.galois (T.cls p)) := by
  have a : ∀ᵐ v ∂placesOver D p, ConjMod p ⊤ (T.galois (T.cls p)) (T.galois (T.θ (p, v))) :=
    (T.law p (measurableSet_conjMod T (H := ⊤) isOpen_univ _).compl fun z h u m => mt (conjMod_mul T m).1 h).trans
      (measure_mono_null (fun g h => h.2 ⟨T.galois g, trivial, by simp [mul_assoc]⟩) measure_empty)
  obtain ⟨v, ⟨g, -, i⟩, f⟩ := (a.and (T.isFrobenius p)).exists
  simpa [mul_assoc] using (IsFrobMod.mul f (inv_mem i)).conj g⁻¹

theorem measure_conjMod_pos (o : IsOpen (H : Set GalQ)) (f : IsFrobMod p σ) : 0 < placesOver D p {v | ConjMod p H σ (T.galois (T.θ (p, v)))} := by
  refine lt_of_lt_of_eq ?_ (T.law p (measurableSet_conjMod T o σ) fun z h u m => (conjMod_mul T m).2 h).symm
  obtain ⟨g, i⟩ := f.exists_conj p.2 (isFrobMod_cls T p)
  obtain ⟨z, e⟩ := T.surjective g⁻¹
  let t := Z.real (Z.pos z - 1 / 2)
  have u : IsOpen {y | Z.pos y ∈ Ioo 0 1 ∧ T.galois (y * t) * g ∈ H} :=
    (isOpen_Ioo.preimage Z.continuous_pos).inter (o.preimage (f := fun y => T.galois (y * t) * g) (by fun_prop))
  refine (u.measure_pos volume ⟨z * t⁻¹, by norm_num [t, Z.pos_mul, Z.pos_real], by simp [e]⟩).trans_le
    (measure_mono fun y h => ⟨⟨h.1.1.le, by simpa using h.1.2⟩, _, h.2, ?_⟩)
  rw [show y * T.cls p * y⁻¹ = y * t * T.cls p * (y * t)⁻¹ by rw [mul_assoc y t, Z.real_comm]; simp [t, mul_assoc]]
  convert (inertia_normal p).conj_mem _ i (T.galois (y * t)) using 1
  simp [mul_assoc]

end GaussianFoundations.SlidingFunctions.Traces
