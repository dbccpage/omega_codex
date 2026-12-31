import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThickBoxes.PartialFractions.ThreeVariables
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThickBoxes.PartialFractions.OneVariable
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.MarkedTests
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.BoundedMaps

namespace SteinbergRankThree.Coordinates.Many.Thick
open Filter GaussianFoundations Maass Maass.Adic Half Fractions MvPowerSeries Matrix
open Fintype (card)

variable {σ : Scale} {K : Lin} [Tensor K] [Complete K] {R S P E : Type} [CommRing R] [Finite S] [Fintype P] [Nonempty P]
  [NontriviallyNormedField E] [IsUltrametricDist E]

theorem Fractions.portion_le (𝒜 : Adic σ E K) (𝒢 : Grid E S) (hρ : 𝒢.ρ ≠ 0) {x : P → E} (inj : x.Injective) {φ} (hφ : 𝒢.IsFrac x φ) (Y : S → K.Sub Unit)
    {n : σ → ℕ} {l : ℕ} (pos : ∀ i, 0 < n i) (le : ∀ i, n i ≤ l * σ.N i) (H : ℕ) {T : ℕ} (hT : 0 < T) :
    portion 𝒜 (fun s => Kills fun i => fractions φ (n i) (H * σ.N i) (T * σ.N i) s) Y .univ ≤
      portion 𝒜 (fun s => Kills fun i => 𝒢.plain (card P * n i) (H * σ.N i) (T * σ.N i) s) Y .univ := by
  classical
  have c (s j) : Converges (𝒢.coord s j) := (converges_C _).add ((converges_C _).mul ((converges_X _).add
    ((convergent E _).sum_mem fun _ _ => (converges_C _).mul (converges_X _))))
  have d (s j p) : Converges (𝒢.coord s j - C (x p)) := (convergent E _).sub_mem (c s j) (converges_C _)
  have size : HasSize (fun i => (Fin 3 → Fin (card P * n i)) × Box (T * σ.N i)) _ 1 := .self
    (by simpa using ((((Scale.Poly.const (card P)).mul (((Scale.Poly.const l).mul .N).mono (.of_forall le))).pow 3).mul (((Scale.Poly.const T).mul .N).pow 3)))
    (.of_forall fun i => ⟨fun _ => ⟨0, Nat.mul_pos Fintype.card_pos (pos i)⟩, fun _ => ⟨0, Nat.mul_pos hT (σ.N_pos i)⟩⟩)
  have b := bounded_tripleKroneckerPower (bounded_clear (x := x) (ρ := 𝒢.ρ) le) fun i => T * σ.N i
  refine le_of_mul_le_mul_left (portion_le_of_injective 𝒜 ⟨by simpa using size.1, by simpa using size.2⟩ size (Set.toFinite _)
    (fun s _ => isCond_kills (bounded_cube fun j => ?_)) (fun s _ => isCond_kills (bounded_cube fun j => ?_))
    (fun i => (tripleKroneckerPower (T * σ.N i) (clear x 𝒢.ρ (n i))).mulVecLin) (fun _ => b.moderate) (fun y _ h => ?_) fun s _ y _ h => ?_) one_pos
  · exact .pow (fun p => (d s j p).of_mul_eq hρ (hφ s j p)) (fun _ => Prod.fst) _ fun i (u : P × Fin (n i)) => Nat.succ_le_of_lt (u.2.2.trans_le (le i))
  · exact .pow (l := card P * l) (c s) (fun _ _ => j) _ fun i a => by grw [a.2.le, le, mul_assoc]
  · simpa only [mulVecLin_apply, mulVec_mulVec, tripleKroneckerPower_mul, parts_mul_clear inj hρ, tripleKroneckerPower_one, one_mulVec] using
      (bounded_tripleKroneckerPower (bounded_parts (ρ := 𝒢.ρ) inj le) fun i => T * σ.N i).null h
  · have e (i j) (u : P × Fin (n i)) := aeval_numerator x 𝒢.ρ u (hφ s j u.1)
    simp only [Kills, Grid.plain, mulVecLin_apply, mulVec_mulVec, cube_mul_tripleKroneckerPower, sum_clear, e, ← c_eq_algebraMap]
    have m (j) := Mild.pow (α := fun _ => Unit) (fun _ : Unit => (convergent E _).prod_mem (t := .univ) fun p _ => d s j p) (fun _ => id) (fun i _ => n i) fun i _ => le i
    exact null_cube_mul (q := fun i j => (∏ p, (𝒢.coord s j - C (x p))) ^ n i) (f := fun i j (u : P × Fin (n i)) => φ s j u.1 ^ (u.2.1 + 1)) m h

variable [Datum] [AdicAction σ K]

omit [Finite S] in
theorem Fractions.passing_map {ι κ : σ → Type} [∀ i, Fintype (ι i)] (𝕜 : Coef) (Y : S → K.Sub Unit) (b : Tests S κ ι 𝕜.field) :
    (passing 𝕜 Y fun s i => (b s i).map (algebraMap 𝕜.field Cl)) = portion (adic K 𝕜) (fun s => Kills (b s)) Y .univ := by
  refine portion_congr _ fun s _ x _ => ?_
  have e (i r) : ‖((b s i).map (algebraMap 𝕜.field Cl) *ᵥ fun u => (x i u : Cl)) r‖ = ‖(b s i *ᵥ x i) r‖ :=
    congrArg norm (RingHom.map_mulVec (algebraMap 𝕜.field Cl) (b s i) (x i) r).symm
  simp only [Kills, Adic.Null, e]

theorem fractions_le_plain (𝒢 : Grid R S) (f : R →+* Cl) {𝕜 : Coef} (mem : ∀ x, f x ∈ 𝕜) (hρ : f 𝒢.ρ ≠ 0) {pole : P → R}
    (inj : Function.Injective (f ∘ pole)) {φ} (hφ : 𝒢.IsFrac pole φ) (Y : S → K.Sub Unit) {v : ℝ} (hv : 0 < v) (H : ℕ) {T : ℕ} (hT : 0 < T) :
    passing 𝕜 Y (fun s (i : σ) => (fractions φ ⌈v * σ.N i⌉₊ (H * σ.N i) (T * σ.N i) s).map f) ≤
      passing 𝕜 Y fun s (i : σ) => (𝒢.plain (Fintype.card P * ⌈v * σ.N i⌉₊) (H * σ.N i) (T * σ.N i) s).map f := by
  obtain ⟨g, rfl⟩ : ∃ g : R →+* 𝕜.field, (algebraMap 𝕜.field Cl).comp g = f := ⟨f.codRestrict 𝕜.field mem, rfl⟩
  let 𝒢' : Grid 𝕜.field S := ⟨fun s j => g (𝒢.pos s j), fun s k j => g (𝒢.vel s k j), g 𝒢.ρ⟩
  have e (s j) : (𝒢.coord s j).map g = 𝒢'.coord s j := by simp [Grid.coord, Grid.slide, 𝒢']
  simp only [RingHom.coe_comp, ← Matrix.map_map]
  rw [passing_map, passing_map]
  simp only [fractions, Grid.plain, cube_map, map_pow, e]
  exact portion_le (adic K 𝕜) 𝒢' (x := g ∘ pole) (φ := fun s j p => (φ s j p).map g) (by simpa using hρ) (.of_comp (f := algebraMap 𝕜.field Cl) inj)
    (fun s j p => by simpa [e] using congrArg (MvPowerSeries.map g) (hφ s j p)) Y (l := ⌈v⌉₊)
    (fun i => Nat.ceil_pos.2 (mul_pos hv (mod_cast σ.N_pos i))) (fun i => Nat.ceil_le.2 (by push_cast; gcongr; exact Nat.le_ceil v)) H hT

end SteinbergRankThree.Coordinates.Many.Thick
