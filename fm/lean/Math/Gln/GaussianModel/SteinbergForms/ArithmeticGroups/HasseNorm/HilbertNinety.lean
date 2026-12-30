import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HasseNorm.Main
import Mathlib.Algebra.Module.Submodule.Union

noncomputable section
namespace SteinbergForms.Hasse
open NumberField Module TensorProduct Finset
open GaussianFoundations.Ideles hiding ord
set_option linter.unusedSectionVars false

variable {F K : Type} [Field F] [NumberField F] [IsTotallyComplex F] [Field K] [NumberField K] [Algebra F K] {S : Finset (Place F)} {σ : Gal(K/F)} {n : ℕ}

theorem exists_idempotents {ι : Type} [Fintype ι] {y : ι → Away S} (h : ∑ i, y i = 1) : ∃ e, CompleteOrthogonalIdempotents e ∧ ∀ i, y i ∣ e i := by
  classical
  have ne := nonempty_of_sum_ne_zero (h.trans_ne one_ne_zero)
  have some (w) : ∃ i, (Away.inf (y i)).2 w ≠ 0 := by by_contra! z; simpa [Prod.snd_sum, z] using congr((Away.inf $h).2 w)
  choose a a0 using some
  have (v) (m : v ∉ S) : ∃ i, 1 ≤ ‖Away.fin v m (y i)‖ := by
    simpa only [← map_sum, h, map_one, norm_one, mem_univ, true_and] using IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty ne fun i => Away.fin v m (y i)
  choose b l using this
  have b0 v m := norm_pos_iff.1 (one_pos.trans_le (l v m))
  choose z p q using fun i => exists_away (S := S) (0, fun w => if i = a w then ((Away.inf (y i)).2 w)⁻¹ else 0)
    (fun v => if m : v ∈ S then 0 else if i = b v m then (Away.fin v m (y i))⁻¹ else 0) <| .of_forall fun v => by
      split_ifs with m e
      exacts [by simp, by rw [norm_inv, e]; exact inv_le_one_of_one_le₀ (l v m), by simp]
  replace p i w : (Away.inf (y i * z i)).2 w = if i = a w then 1 else 0 := by split_ifs with e <;> simp [p, e, a0]
  replace q i v m : Away.fin v m (y i * z i) = if i = b v m then 1 else 0 := by split_ifs with e <;> simp [q, m, e, b0]
  have ext {x y : Away S} (a : ∀ w, (Away.inf x).2 w = (Away.inf y).2 w) :=
    Away.ext_fin (Prod.ext (funext fun w => (not_real (InfinitePlace.embedding_of_isReal w.2)).elim) (funext a))
  refine ⟨fun i => y i * z i, CompleteOrthogonalIdempotents.iff_ortho_complete.2 ⟨fun i j n => ext (fun w => ?_) fun v m => ?_, ext (fun w => ?_) fun v m => ?_⟩,
    fun _ => dvd_mul_right ..⟩
  · rw [map_mul, Prod.snd_mul, Pi.mul_apply, p, p]; simp; grind
  · rw [map_mul, q, q]; simp; grind
  · simp only [map_sum, Prod.snd_sum, Finset.sum_apply, p]; simp
  · simp only [map_sum, q]; simp

theorem span_ninety (h : Generates σ n) {R : Type} [CommRing R] [Algebra F R] {t : R ⊗[F] K} (e : Algebra.norm R t = 1) :
    Ideal.span (Algebra.norm R '' {s | t * act R σ s = s}) = ⊤ := by
  have := h.isGalois
  let u (k : ℕ) := ∏ i ∈ range k, act R (σ ^ i) t
  obtain ⟨L, val⟩ : ∃ L : K →ₗ[F] R ⊗[F] K, ∀ x, L x = ∑ k ∈ range n, u k * 1 ⊗ₜ (σ ^ k) x :=
    ⟨∑ k ∈ range n, LinearMap.mulLeft F (u k) ∘ₗ mk F R K 1 ∘ₗ (σ ^ k).toLinearMap, fun _ => LinearMap.sum_apply ..⟩
  have fix (x) : t * act R σ (L x) = L x := by
    have a (k) : t * act R σ (u k * 1 ⊗ₜ (σ ^ k) x) = u (k + 1) * 1 ⊗ₜ (σ ^ (k + 1)) x := by
      rw [map_mul, ← mul_assoc, mul_comm t]; simp only [u, prod_range_succ', map_prod, act_act, pow_succ', pow_zero, map_one]; rfl
    rw [val, map_sum, mul_sum, ← sub_eq_zero, ← sum_sub_distrib]
    simp only [a, sum_range_sub fun k => u k * 1 ⊗ₜ (σ ^ k) x]
    simp only [u, h.prod (act R · t), ← algebraMap_norm, e, h.pow_eq, map_one, prod_range_zero, pow_zero, sub_self]
  by_contra ne
  obtain ⟨m, _, le⟩ := Ideal.exists_le_maximal _ ne
  obtain ⟨k, _, _, φ, z⟩ : ∃ (k : Type) (_ : Field k) (_ : Algebra F k) (φ : R →ₐ[F] k), ∀ x, φ (Algebra.norm R (L x)) = 0 :=
    ⟨_, Ideal.Quotient.field m, _, Ideal.Quotient.mkₐ F m, fun x => Ideal.Quotient.eq_zero_iff_mem.2 (le (Ideal.subset_span ⟨_, fix x, rfl⟩))⟩
  let π := Algebra.TensorProduct.map φ (.id F K)
  have := IsArtinianRing.of_finite k (k ⊗[F] K)
  obtain ⟨x, o⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun P : MaximalSpectrum (k ⊗[F] K) => (P.asIdeal.restrictScalars F).comap (π.toLinearMap ∘ₗ L)) fun P e => by
      let q := (Ideal.Quotient.mk P.asIdeal).comp π.toRingHom
      let χ := q.comp Algebra.TensorProduct.includeRight.toRingHom
      refine one_ne_zero ((map_one q).symm.trans <| Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom K _).comp
        (fun i : Fin n => (χ.comp (σ ^ i.1).toRingHom).toMonoidHom) fun i j e => h.bijective.1 (AlgEquiv.ext fun x => χ.injective congr($e x)))
        (fun i => q (u i)) (funext fun x => ?_) ⟨0, h.pos⟩)
      have : q (L x) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (e.ge (x := x) trivial)
      simp only [val, map_sum, map_mul, sum_range] at this
      exact (Finset.sum_apply ..).trans this
  obtain ⟨P, p, m⟩ := exists_max_ideal_of_mem_nonunits (a := π (L x)) fun u => (isUnit_norm.2 u).ne_zero ((norm_map ..).trans (z x))
  exact o ⟨P, p⟩ m

theorem exists_ninety (h : Generates σ n) {t : Away S ⊗[F] K} (e : Algebra.norm (Away S) t = 1) : ∃ s, IsUnit s ∧ t * act _ σ s = s := by
  classical
  have := h.isGalois
  obtain ⟨k, r, y, one⟩ := Submodule.mem_span_set'.1 ((Ideal.eq_top_iff_one _).1 (span_ninety h e))
  choose s fix e using fun i => (y i).2
  obtain ⟨c, o, d⟩ := exists_idempotents one
  refine ⟨∑ i, c i • s i, isUnit_of_dvd_one ?_, by simp only [map_sum, map_smul, mul_sum, mul_smul_comm]; exact sum_congr rfl fun i _ => congrArg _ (fix i)⟩
  rw [← map_one (algebraMap (Away S) _), ← o.complete, map_sum]
  refine dvd_sum fun i _ => ?_
  obtain ⟨w, f⟩ : s i ∣ algebraMap _ _ (c i) := .trans (by
    rw [← e, algebraMap_norm]; simpa using dvd_prod_of_mem (act (Away S) · (s i)) (mem_univ 1)) (map_dvd _ ((dvd_mul_left ..).trans (d i)))
  refine ⟨c i • w, ?_⟩
  rw [mul_smul_comm, ← smul_mul_assoc, smul_sum]
  simp only [smul_smul, o.mul_eq, ite_smul, zero_smul, sum_ite_eq, mem_univ, ite_true]
  rw [smul_mul_assoc, ← f, Algebra.smul_def, ← map_mul, o.idem]

end SteinbergForms.Hasse
