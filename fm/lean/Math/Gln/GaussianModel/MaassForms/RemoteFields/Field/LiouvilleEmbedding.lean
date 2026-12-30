import Gln.GaussianModel.MaassForms.RemoteFields.Field.ConstantsAsLimits
import Gln.GaussianModel.MaassForms.RemoteFields.Depth.Basic
import Gln.GaussianModel.MaassForms.RichFields.Point
import Gln.GaussianModel.Foundations.Motives.Reductions.Liouville

noncomputable section
namespace Maass.Remote
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Lin.Sub Filter Topology MeasureTheory
variable {L Ω : Lin} [World L] [Sheaves L] [Places L] {I ι κ : Type} [Finite ι] [Finite κ] {D : PrimeDivisors L Nat.Primes} {𝒱 : Ultrafilter I}
  {x : I → PrimePlace L} (f : Mat ι κ) {X : L.Sub ι} {B : ℕ → L.Sub ι} {h η : ℝ}

theorem cost_rk_map_sub_rkAt_height_bound (b : Bdl X) : Motives.HasTotalLengthLeCost (ht X) fun v a => rk (X.map f) - rkAt v a f X := by
  refine ⟨_, integrable_locLen ((Sheaf.sheaf X).map f), .of_forall (locLen_nonneg _), ?_, ?_⟩
  · rw [integral_locLen, ← Sheaf.height_sheaf b]; linarith [Sheaf.height_map_le f (Sheaf.sheaf X), hiddenDegree_nonneg ((Sheaf.sheaf X).map f)]
  filter_upwards [ae_mul_tail_le ((Sheaf.sheaf X).map f)] with v l _ a p
  refine le_of_eq_of_le ?_ (l a p.le)
  rw [rkAt_eq _ _ _ b, sheafCorank, Hom.map_map, Sheaf.sat_sheaf b]; ring

variable (D) in
def drops (X : L.Sub ι) (h η : ℝ) : Set (PrimePlace L) := {y | η < rk (X.map f) - rkAt y.2 (h * depth D y) f X}

variable (D) in
theorem window_drops_le (b : Bdl X) (p : 0 < h) (e : 0 < η) : ∃ c : Nat.Primes → ℝ, 0 ≤ c ∧ (∀ S, ∑ p ∈ S, c p ≤ ht X) ∧
    ∀ ℓ P, window D ℓ P (drops (D := D) f X h η) ≤ .ofReal ((∑ p ∈ primesIn ℓ P, c p) / (h * η)) := by
  obtain ⟨c, z, s, l⟩ := (cost_rk_map_sub_rkAt_height_bound f b).exists_bound D
  refine ⟨c, z, s, fun ℓ P => ?_⟩
  rw [window_apply, Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun q _ => div_nonneg (z q) (mul_pos p e).le]
  refine Finset.sum_le_sum fun q _ => ?_
  have w := weight_pos q
  grw [measure_mono (t := {v | ∃ Δ ≥ h * (Real.log q / q), η < rk (X.map f) - rkAt v (Δ * D.ord q v) f X})
    fun v m => ⟨_, le_rfl, by rw [mul_assoc]; exact m⟩]
  rw [← ofReal_measureReal, ← ENNReal.ofReal_mul w.le]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (mul_pos p e)).2 (le_of_eq_of_le (by ring) (l q _ (mul_pos p w).le η e.le)))

theorem AvoidsNegligiblePlaceSets.eventually_notMem_drops (H : AvoidsNegligiblePlaceSets D 𝒱 x) (b : Bdl X) (p : 0 < h) (e : 0 < η) : ∀ᶠ i in 𝒱, x i ∉ drops (D := D) f X h η := by
  obtain ⟨c, z, s, l⟩ := window_drops_le (D := D) f b p e
  have t : Tendsto (fun P => ∑ p ∈ primesIn 1 P, c p) atTop (𝓝 0) := fun U u => by
    obtain ⟨S, k⟩ := (summable_of_sum_le z s).vanishing u
    exact (eventually_primesIn S.eventually_cofinite_notMem 1).mono fun P d => k _ (Finset.disjoint_left.2 d)
  refine H.eventually_notMem (tendsto_nhds_bot_mono' ?_ fun i => l 1 _)
  simpa using ENNReal.tendsto_ofReal ((t.comp (tendsto_natCast_atTop_atTop.comp H.tendsto_atTop_along_ultrafilter)).div_const (h * η))

theorem AvoidsNegligiblePlaceSets.keeps_low (H : AvoidsNegligiblePlaceSets D 𝒱 x) (b : IsLow 𝒱 x B) (p : 0 < h) (e : 0 < η) : ∀ᶠ i in 𝒱, x i ∉ drops (D := D) f (B (win (x i))) h η := by
  obtain ⟨A, a⟩ : ∃ A : Set (PrimePlace L), ∀ y, y ∈ A ↔ y ∈ drops (D := D) f (B (win y)) h η := ⟨{y | _}, fun _ => Set.mem_ofPred⟩
  refine (H.eventually_notMem (A := A) (tendsto_nhds_bot_mono' (by simpa using ENNReal.tendsto_ofReal (b.tendsto.div_const (h * η)))
    fun i => ?_)).mono fun _ => mt (a _).2
  generalize win (x i) = n
  obtain ⟨c, -, s, l⟩ := window_drops_le (D := D) f (b.bdl n) p e
  exact (window_mono fun y m e => e ▸ (a y).1 m).trans ((l _ _).trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (s _) (mul_pos p e).le)))

namespace IsRemote
variable [Tensor Ω] {Θ : Theta L} {red : Point (FieldUltrapower 𝒱 L) Ω} (r : IsRemote Θ x red)
include r

theorem le_rk_map_ultrapowerDiagonal (X : L.Sub ι) : rk (X.map f) ≤ rk ((red (udiag 𝒱 L X)).map f) := by
  refine isBundle_induction (p := fun X => rk (X.map f) ≤ rk ((red (udiag 𝒱 L X)).map f)) X (isClosed_le (by fun_prop)
    (continuous_rk.comp ((continuous_map f).comp (red.continuous.comp (udiag 𝒱 L).continuous)))) fun X b => le_of_forall_sub_le fun η e => ?_
  rw [← ulim_const_eq_ultrapowerDiagonal]
  exact r.isReduction.le_rk_map (eventually_mem_nhdsWithin.frequently.mono fun h p => (r.heavy.eventually_notMem_drops f b p e).mono fun i l => sub_le_comm.1 (not_lt.1 l))

theorem le_rk_map_low {Y : (FieldUltrapower 𝒱 L).Sub ι} (m : low 𝒱 x Y) : rk (Y.map f) ≤ rk ((red Y).map f) := by
  obtain ⟨B, b, rfl⟩ := (low_iff r.heavy.tendsto_atTop_along_ultrafilter).1 m
  refine le_of_forall_sub_le fun η e => r.isReduction.le_rk_map (eventually_mem_nhdsWithin.frequently.mono fun h p => ?_)
  filter_upwards [r.heavy.keeps_low f b p (half_pos e),
    (tendsto_rk_ultralimit 𝒱 fun i => (B (win (x i))).map f).eventually_const_lt (sub_lt_self _ (half_pos e))] with i l k
  rw [ultralimit_map₂] at k
  linarith [not_lt.1 (Set.notMem_ofPred_iff.1 l)]

def emb : SitedFieldEmbedding L Ω := (red.comp (udiag 𝒱 L).toPoint).toSitedFieldEmbedding fun ι _ X Y => by
  simpa [← Lin.Sub.sup_eq_map] using r.le_rk_map_ultrapowerDiagonal (.fst + .snd) (X.prod Y)

def lowEmb : PartialFieldEmb (low 𝒱 x) Ω := (red.toPPoint _).toPartialFieldEmb fun ι _ X Y a b => by
  simpa [← Lin.Sub.sup_eq_map] using r.le_rk_map_low (.fst + .snd) ((low 𝒱 x).toClass.prod a b)

@[simp] theorem emb_apply : r.emb X = red (udiag 𝒱 L X) := rfl
@[simp] theorem lowEmb_apply (Y : (FieldUltrapower 𝒱 L).Sub ι) : r.lowEmb Y = red Y := rfl

end IsRemote
end Maass.Remote
