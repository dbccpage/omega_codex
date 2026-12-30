import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.GlobalEquation.GaussSum
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.GlobalEquation.Lemmas
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.ThetaSeries.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.BasicFunctions

noncomputable section

namespace SteinbergRankThree.Analysis.Standard.Whole

open NumberField GaussianFoundations.Ideles Filter Topology ComplexConjugate
open MeasureTheory hiding integral
open Euler hiding part coords_part
open Statement (Eigenform)
open Automorphic.Tate (psi coe_psi_add)
open mixedEmbedding (mixedSpace)

variable [Datum] (f : Eigenform E D) (χ : Global)

def tensor {P : Finset Spot} (Φ : ∀ p : P, Alg (loc p).K → ℂ) (x : AdelicAlgebra) : ℂ := ∏ p : P, Φ p (part p x)

def test (Φ : ∀ p : placesWithInfinite f.S, Alg (loc p).K → ℂ) (x : AdelicAlgebra) : ℂ := tensor Φ x * conj (outside f χ x)

theorem tensor_congr {P Φ x y} (h : ∀ p ∈ P, part p x = part p y) : tensor (P := P) Φ x = tensor Φ y :=
  Finset.prod_congr rfl fun p _ => congrArg _ (h p p.2)

theorem inside_tensor (Φ) : Inside f (tensor (P := placesWithInfinite f.S) Φ) := fun v h x m => tensor_congr fun p k => by
  rw [map_add, add_eq_left]; exact congrFun (parts_emb (f.ι v h) h m) ⟨p, k⟩

theorem transform_test : ∃ c, ∀ Φ ξ, transform psi (test f χ Φ) ξ =
    tensor (fun p => transform (loc p.1).e (Φ p)) ξ * (outside f χ ((diff f.S * period f χ).1 • ξ) * c) := by
  obtain ⟨ν, _, s⟩ := exists_add_split volume (.pi fun _ => volume) (parts (placesWithInfinite f.S)).toAddMonoidHom (join _).toAddMonoidHom
    (continuous_parts _) continuous_join parts_join fun _ _ _ => add_comm ..
  refine (exists_gauss χ ν).imp fun c g Φ ξ => ?_
  rw [← g]; unfold tensor transform
  rw [← integral_fintype_prod_eq_prod]
  refine s _ _ _ fun y k => ?_
  show test f χ Φ (join _ y + k) * psi (trd ((join _ y + k.1) * ξ)) = _
  have z (p : placesWithInfinite f.S) : part p k = 0 := congrFun k.2 p
  rw [test, outside_congr f χ (y := k) fun v h => by rw [map_add, mat_join _ h, zero_add], add_mul, map_add, coe_psi_add, join_mul, psi_join,
    Finset.prod_mul_distrib, mul_mul_mul_comm]
  simp only [tensor, map_add, part_join, z, add_zero, Pi.mul_apply, parts_apply]

theorem part_coords (p y) : part p (Alg.coords.symm y) = Alg.coords.symm fun i => val p (y i) :=
  Alg.coords.injective (funext fun i => by rw [coords_part]; simp only [ContinuousLinearEquiv.apply_symm_apply])

theorem part_withArch (v) (u : Fin 9 → mixedSpace E) (y : Fin 9 → Adele E) :
    part (.inl v) (Alg.coords.symm fun i => withArch (u i) (y i)) = part (.inl v) (Alg.coords.symm y) := by
  rw [part_coords, part_coords]; exact congrArg _ (funext fun _ => ev_withArch ..)

variable {f} {Φ : ∀ p : placesWithInfinite f.S, Alg (loc p).K → ℂ} (t : ∀ p : placesWithInfinite f.S, (loc p).IsTest (Φ p))
include t

theorem test_support : ∃ N : ℕ, N ≠ 0 ∧ ∀ x, test f χ Φ x ≠ 0 → ∀ i, N * Alg.coords x i ∈ integral E := by
  obtain ⟨N, n, a⟩ := exists_denominator f
  obtain ⟨M, m, b⟩ := Automorphic.Tate.exists_denominator_compact (isCompact_iUnion fun i =>
    (isCompact_univ_pi fun p => (t p).compact.isCompact).image (f := fun y => Alg.coords (join _ y) i) (by fun_prop))
  refine ⟨N * M, mul_ne_zero n m, fun x h i v => ?_⟩
  obtain ⟨h, o⟩ := mul_ne_zero_iff.1 h
  by_cases k : v ∈ f.S
  · have := b _ (Set.mem_iUnion.2 ⟨i, parts _ x, fun p _ => subset_closure (Finset.prod_ne_zero_iff.1 h p (by simp)), rfl⟩)
    have e (p : placesWithInfinite f.S) := congrArg (Alg.coords · i) (part_join (parts (placesWithInfinite f.S) x) p)
    simp only [parts_apply, coords_part] at e
    replace e := e ⟨.inl v, by simpa⟩
    have := Automorphic.Tate.integral_of_dvd this (dvd_mul_left M N) v
    rwa [map_mul, show ev v (Alg.coords _ i) = ev v (Alg.coords x i) from e, ← map_mul] at this
  · rw [mul_comm N, Nat.cast_mul, mul_assoc, map_mul, norm_mul, map_natCast]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_nat_le v M)).trans
      (a v k x (mem_order.1 (not_not.1 fun h => o (by rw [outside_eq_zero h, map_zero])) v k) i)

open Classical in
theorem test_period : ∃ N : ℕ, N ≠ 0 ∧ ∀ u, (∀ i, u i ∈ small E N 0) → ∀ x, test f χ Φ (x + Alg.coords.symm u) = test f χ Φ x := by
  have a : ∀ᶠ z in 𝓝 0, (period f χ)⁻¹.1 • z ∈ order f :=
    ((isOpen_order f).preimage (continuous_const_smul _)).mem_nhds (by rw [Set.mem_preimage, smul_zero]; exact zero_mem _)
  have b {p Ψ} (h : (loc p).IsTest Ψ) : ∀ᶠ z in 𝓝 0, (∀ w, part (.inr w) z = 0) → ∀ x, Ψ (x + part p z) = Ψ x := by
    obtain v | w := p
    · exact ((continuous_part.tendsto' 0 0 (map_zero _)).eventually (eventually_periodic (f := Ψ)
        (by simpa [Function.comp_def] using IsLocallyConstant.comp_continuous h.smooth Alg.coords.continuous) h.compact)).mono fun _ h _ => h
    · exact .of_forall fun z h x => by rw [h, add_zero]
  have := (Alg.coords.symm.continuous.tendsto' 0 0 (map_zero _)).eventually (a.and (eventually_all.2 fun p => b (t p)))
  rw [nhds_pi] at this
  obtain ⟨⟨_, N⟩, ⟨_, n⟩, h⟩ := (hasBasis_small (K := E)).pi_self.eventually_iff.1 this
  refine ⟨N, n, fun u s x => ?_⟩
  obtain ⟨a, b⟩ := @h u fun i _ => small_mono dvd_rfl (by positivity) (s i)
  have e := outside_add f χ x a
  rw [smul_smul, Units.mul_inv, one_smul] at e
  rw [test, e]
  refine congrArg (· * _) (Finset.prod_congr rfl fun p _ => ?_)
  rw [map_add, b p fun w => ?_]
  rw [part_coords, ContinuousLinearEquiv.map_eq_zero_iff]
  exact funext fun i => by rw [val_inr, norm_le_zero_iff.1 (s i).1]; rfl

open Classical in
theorem test_slice (y : Fin 9 → Adele E) :
    ∃ g : SchwartzMap (Fin 9 → mixedSpace E) ℂ, ∀ u, test f χ Φ (Alg.coords.symm fun i => withArch (u i) (y i)) = g u := by
  refine ⟨HasCompactSupport.toSchwartzMap (f := fun u => test f χ Φ (Alg.coords.symm fun i => withArch (u i) (y i))) ?_ ?_, fun _ => rfl⟩
  · have c (p) := (t p).compact.isCompact.image Alg.coords.continuous
    refine .of_support_subset_isCompact (IsCompact.image (isCompact_univ_pi (X := fun _ => Fin 9 → ℝ) fun w => c ⟨_, inr_mem w⟩)
      (f := fun (z : InfinitePlace E → Fin 9 → ℝ) i => ((fun w => z w.1 i, 0) : mixedSpace E)) (by fun_prop)) fun u h =>
      ⟨fun w i => (u i).1 ⟨w, IsTotallyReal.isReal w⟩, fun w _ => ?_, funext fun i => Prod.ext rfl (Subsingleton.elim ..)⟩
    refine ⟨_, subset_closure (Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h) ⟨_, inr_mem w⟩ (by simp)), funext fun i => ?_⟩
    rw [coords_part, ContinuousLinearEquiv.apply_symm_apply, val_inr, arch_withArch]
  have b {p Ψ} (h : (loc p).IsTest Ψ) :
      ContDiff ℝ (⊤ : ℕ∞) fun u : Fin 9 → mixedSpace E => Ψ (part p (Alg.coords.symm fun i => withArch (u i) (y i))) := by
    obtain v | w := p
    · rw [funext fun u => congrArg Ψ (part_withArch v u y)]; exact contDiff_const
    · have k : ContDiff ℝ (⊤ : ℕ∞) fun (u : Fin 9 → mixedSpace E) i => (u i).1 ⟨w, IsTotallyReal.isReal w⟩ := by fun_prop
      convert ContDiff.comp (𝕜 := ℝ) (F := Fin 9 → ℝ) h.smooth k using 2 with u
      rw [part_coords]; exact congrArg Ψ (congrArg _ (funext fun i => by rw [val_inr, arch_withArch]))
  refine (contDiff_prod fun p _ => b (t p)).mul ?_
  simp only [fun u => outside_congr f χ fun v h => (mat_eq_iff _).2 (part_withArch v u y)]
  exact contDiff_const

theorem isBruhat_test : IsBruhat (test f χ Φ) := by
  obtain ⟨N, n, a⟩ := test_support χ t
  obtain ⟨M, m, b⟩ := test_period χ t
  refine Automorphic.Tate.Bruhat.of_slices (mul_ne_zero n m) (fun y h i => ?_) (fun y u h => ?_) (test_slice χ t)
  · simpa only [ContinuousLinearEquiv.apply_symm_apply] using Automorphic.Tate.integral_of_dvd (a _ h i) (dvd_mul_right N M)
  · rw [map_add]; exact b u (fun i => small_mono (dvd_mul_left M N) le_rfl (h i)) _

end SteinbergRankThree.Analysis.Standard.Whole
