import Gln.GaussianModel.MaassForms.RemoteFields.Defs

noncomputable section
namespace Maass.Remote
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {I J : Type} {D : PrimeDivisors L Nat.Primes} {𝒱 : Ultrafilter I} {𝒰 : Ultrafilter ℕ}
  {x : I → PrimePlace L} {A B : Set (PrimePlace L)} {n : ℕ}

theorem window_eq_iff_mem_primesIn {y : PrimePlace L} : win y = n ↔ y.1 ∈ primesIn 1 n := by
  rw [win, Nat.floor_eq_iff (log_prime_pos _).le, mem_primesIn, Set.mem_Ico]

theorem depth_nonneg (D : PrimeDivisors L Nat.Primes) (y : PrimePlace L) : 0 ≤ depth D y := mul_nonneg (weight_pos _).le (order_nonneg ..)

theorem window_mono (h : ∀ y ∈ A, win y = n → y ∈ B) : window D 1 n A ≤ window D 1 n B := by
  rw [window_apply, window_apply]
  exact Finset.sum_le_sum fun p m => mul_le_mul' le_rfl (measure_mono fun v a => h (p, v) a (window_eq_iff_mem_primesIn.2 m))

theorem tendsto_window_inMeasure (l : Filter ℕ) : Tendsto win (inMeasure l fun n : ℕ => window D 1 n) l := fun S s =>
  tendsto_const_nhds.congr' <| mem_of_superset s fun n m =>
    (nonpos_iff_eq_zero.1 ((window_mono (A := (win ⁻¹' S)ᶜ) (B := ∅) fun y a e => a (show win y ∈ S from e ▸ m)).trans_eq measure_empty)).symm

theorem map_window_eq (h : Tendsto x 𝒱 (inMeasure 𝒰 fun n : ℕ => window D 1 n)) : (𝒱.map fun i => win (x i)) = 𝒰 :=
  Ultrafilter.coe_le_coe.1 ((tendsto_window_inMeasure _).comp h)

namespace AvoidsNegligiblePlaceSets
variable (h : AvoidsNegligiblePlaceSets D 𝒱 x)
include h

theorem tendsto_atTop_along_ultrafilter : Tendsto (fun i => win (x i)) 𝒱 atTop := have ⟨_, l, t⟩ := h; ((tendsto_window_inMeasure _).comp t).mono_right l

theorem comp {𝒲 : Ultrafilter J} {f : J → I} (t : Tendsto f 𝒲 𝒱) : AvoidsNegligiblePlaceSets D 𝒲 fun j => x (f j) := h.imp fun _ k => ⟨k.1, k.2.comp t⟩

theorem eventually_notMem (z : Tendsto (fun i => window D 1 (win (x i)) A) 𝒱 (𝓝 0)) : ∀ᶠ i in 𝒱, x i ∉ A := by
  obtain ⟨𝒰, -, t⟩ := h
  obtain rfl := map_window_eq t
  exact t (compl_mem_comk.2 z)

theorem exists_le_window (a : ∀ᶠ i in 𝒱, x i ∈ A) : ∃ c > 0, ∀ᶠ i in 𝒱, c ≤ window D 1 (win (x i)) A := by
  by_contra k
  refine (a.and (h.eventually_notMem (A := A) (ENNReal.tendsto_nhds_zero.2 fun c p => ?_))).exists.elim fun _ m => m.2 m.1
  exact (Ultrafilter.eventually_not.2 fun e => k ⟨c, p, e⟩).mono fun _ => le_of_not_ge

theorem exists_seq (a : ∀ᶠ i in 𝒱, x i ∈ A) {Q : ℕ → ℕ → Prop} (q : ∀ k, ∀ᶠ i in 𝒱, Q k (win (x i))) :
    ∃ c > 0, ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ k, c ≤ window D 1 (t k) A ∧ Q k (t k) :=
  have ⟨c, p, e⟩ := h.exists_le_window a
  ⟨c, p, extraction_forall_of_frequently (P := fun k n => c ≤ window D 1 n A ∧ Q k n) fun k => h.tendsto_atTop_along_ultrafilter.frequently (e.and (q k)).frequently⟩

theorem tendsto_most : Tendsto x 𝒱 (most D) := fun A m =>
  (h.eventually_notMem ((most_iff.2 m 1).comp (tendsto_natCast_atTop_atTop.comp h.tendsto_atTop_along_ultrafilter))).mono fun _ => not_not.1

theorem tendsto_likely : Tendsto x 𝒱 (likely D) := h.tendsto_most.mono_right most_le_likely

theorem depth_pos : ∀ᶠ i in 𝒱, 0 < depth D (x i) := (h.tendsto_likely.eventually likely_order_pos).mono fun _ => mul_pos (weight_pos _)

end AvoidsNegligiblePlaceSets
end Maass.Remote
