import Gln.GaussianModel.MaassForms.TwoLegs.Reciprocity.ClassField.Adeles
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.AdelesAwayFromPrime

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations.Ideles NumberField Module
open Maass.Legs.ReciprocityClassField.ClassField (both ext_both adeleMap_both₂ both_self exists_additive exists_norm_ev_adeleMap_eq_pow arch_both ev_both)
export Maass.Legs.ReciprocityClassField.ClassField (adeleMap₃ continuous_adeleMap₄ adeleMap_algebraMap₆)

variable {K F M : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Field M] [NumberField M] (f : K →+* F) (g : F →+* M)

def primeUnder (w : Place F) : Place K := letI := f.toAlgebra; w.under (𝓞 K)

theorem primeUnder_eq_below : primeUnder f = Maass.Legs.ReciprocityClassField.ClassField.below f := rfl
theorem primeUnder_surjective : (primeUnder f).Surjective := Maass.Legs.ReciprocityClassField.ClassField.below_surjective f

theorem adeleMap_comp₂ : ∀ x, adeleMap₃ (g.comp f) x = adeleMap₃ g (adeleMap₃ f x) := ext_both (by simp)

theorem ev_adeleMap_eq_iff {w : Place F} {x y} : ev w (adeleMap₃ f x) = ev w (adeleMap₃ f y) ↔ ev (primeUnder f w) x = ev (primeUnder f w) y := by
  obtain ⟨e, n, (h : ∀ x, _ = ‖ev (primeUnder f w) x‖ ^ e)⟩ := exists_norm_ev_adeleMap_eq_pow f w
  simpa [n, sub_eq_zero] using congrArg (· = 0) (h (x - y))

theorem ev_adeleMap_eq_zero {w : Place F} {x} : ev w (adeleMap₃ f x) = 0 ↔ ev (primeUnder f w) x = 0 := by simpa only [map_zero] using ev_adeleMap_eq_iff f (w := w) (x := x) (y := 0)

theorem arch_adeleMap_eq_zero {x} (h : arch x = 0) : arch (adeleMap₃ f x) = 0 :=
  (Maass.Legs.ReciprocityClassField.ClassField.arch_adeleMap₃ f (h.trans (map_zero _).symm)).trans (map_zero _)

theorem exists_adeleLinear (l : F →ₗ[ℚ] K) : ∃ Φ : Adele F → Adele K, Continuous Φ ∧ ∀ a, Φ (both F a) = both K (l a.1, l a.2) := by
  classical
  obtain ⟨d, n, h⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image fun k => l (integralBasis F k))
  obtain ⟨Φ, c, e⟩ := exists_additive (d • l) fun a i => by
    have m : a ∈ Submodule.span ℤ (Set.range (integralBasis F)) := (mem_span_integralBasis F).2 ⟨⟨a, i⟩, rfl⟩
    exact (Submodule.span_le (p := (integralClosure ℤ K).toSubmodule.comap (d • l).toAddMonoidHom.toIntLinearMap)).2
      (Set.range_subset_iff.2 fun k => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))) m
  exact ⟨fun x => both K ((d : K)⁻¹, (d : K)⁻¹) * Φ x, by fun_prop, fun a => by simp only [e, ← map_mul]; simp [n]⟩

variable [Algebra K F] {ι : Type} [Fintype ι] (b : Basis ι K F)

theorem exists_adeleCoords : ∃ e : Adele F ≃ₜ+ (ι → Adele K), (∀ u, e.symm u = ∑ i, adeleMap₃ (algebraMap K F) (u i) * algebraMap F _ (b i)) ∧
    ∀ a i, e (both F a) i = both K (b.repr a.1 i, b.repr a.2 i) := by
  choose Φ c e using fun i => exists_adeleLinear ((b.coord i).restrictScalars ℚ)
  let s (u : ι → Adele K) := ∑ i, adeleMap₃ (algebraMap K F) (u i) * algebraMap F _ (b i)
  have cs : Continuous s := continuous_finsetSum _ fun i _ => ((continuous_adeleMap₄ _).comp (continuous_apply i)).mul continuous_const
  have k (a : ι → K × K) : s (fun i => both K (a i)) = both F (∑ i, (a i).1 • b i, ∑ i, (a i).2 • b i) := by
    simp only [s, adeleMap_both₂, ← both_self, ← map_mul, ← map_sum]
    congr 1; ext <;> simp [Prod.fst_sum, Prod.snd_sum, Algebra.smul_def]
  refine ⟨.symm { toFun := s, invFun := fun x i => Φ i x, left_inv := fun u => funext fun i => ?_, right_inv := ?_, map_add' := ?_
                  continuous_toFun := cs, continuous_invFun := continuous_pi c }, fun _ => rfl, fun a i => e i a⟩
  · refine (DenseRange.piMap fun _ : ι => Maass.Legs.ReciprocityClassField.ClassField.dense_both (K := K)).induction_on u
      (isClosed_eq ((c i).comp cs) (continuous_apply i)) fun a => ?_
    refine (congrArg (Φ i) (k a)).trans ((e i _).trans ?_)
    simp only [LinearMap.restrictScalars_apply, Basis.coord_apply, Basis.repr_sum_self]; rfl
  · refine ext_both (fun x y => ?_) (cs.comp (continuous_pi c)) continuous_id
    simp only [e, k, LinearMap.restrictScalars_apply, Basis.coord_apply, Basis.sum_repr]
  · simp [s, add_mul, Finset.sum_add_distrib]

def adeleCoords : Adele F ≃ₜ+ (ι → Adele K) := (exists_adeleCoords b).choose

theorem adeleCoords_symm (u) : (adeleCoords b).symm u = ∑ i, adeleMap₃ (algebraMap K F) (u i) * algebraMap F _ (b i) :=
  (exists_adeleCoords b).choose_spec.1 u

theorem adeleCoords_both (a i) : adeleCoords b (both F a) i = both K (b.repr a.1 i, b.repr a.2 i) := (exists_adeleCoords b).choose_spec.2 a i

@[fun_prop] theorem continuous_adeleCoords : Continuous (adeleCoords b) := (adeleCoords b).continuous

theorem isHomeomorph_sum_adeleMap : IsHomeomorph fun u : ι → Adele K => ∑ i, adeleMap₃ (algebraMap K F) (u i) * algebraMap F _ (b i) := by
  simp only [← adeleCoords_symm]; exact (adeleCoords b).symm.toHomeomorph.isHomeomorph

theorem sum_adeleCoords (x) : ∑ i, adeleMap₃ (algebraMap K F) (adeleCoords b x i) * algebraMap F _ (b i) = x := by
  rw [← adeleCoords_symm, ContinuousAddEquiv.symm_apply_apply]

@[simp] theorem adeleCoords_algebraMap (a i) : adeleCoords b (algebraMap F _ a) i = algebraMap K _ (b.repr a i) := by
  rw [← both_self, adeleCoords_both, both_self]

@[simp] theorem adeleCoords_adeleMap_mul (c x i) : adeleCoords b (adeleMap₃ (algebraMap K F) c * x) i = c * adeleCoords b x i := by
  obtain ⟨u, rfl⟩ := (adeleCoords b).symm.surjective x
  rw [show adeleMap₃ _ c * (adeleCoords b).symm u = (adeleCoords b).symm fun i => c * u i by simp [adeleCoords_symm, Finset.mul_sum, mul_assoc]]
  simp

theorem adeleMap_mul_eq_iff {c x y} : adeleMap₃ (algebraMap K F) c * x = adeleMap₃ (algebraMap K F) c * y ↔ ∀ i, c * adeleCoords b x i = c * adeleCoords b y i := by
  simp only [← (adeleCoords b).injective.eq_iff, funext_iff, adeleCoords_adeleMap_mul]

theorem adele_ext_iff {x y : Adele K} : x = y ↔ arch x = arch y ∧ ∀ v, ev v x = ev v y := ⟨fun h => by simp [h], fun h => Adele.ext h.1 h.2⟩

theorem ev_adeleCoords_eq_iff {v : Place K} {x y} :
    (∀ i, ev v (adeleCoords b x i) = ev v (adeleCoords b y i)) ↔ ∀ w, primeUnder (algebraMap K F) w = v → ev w x = ev w y := by
  have z (u) : ev u (adeleAt v 1) = 0 ↔ u ≠ v := ⟨by rintro h rfl; simp at h, (ev_adeleAt_ne · _)⟩
  have k (w) := ev_adeleMap_eq_iff (algebraMap K F) (w := w) (x := adeleAt v 1) (y := 0)
  simp only [map_zero, z] at k
  have := (adeleMap_mul_eq_iff b (c := adeleAt v 1) (x := x) (y := y)).symm
  simpa only [adele_ext_iff, map_mul, arch_adeleAt, Maass.Legs.ReciprocityClassField.ClassField.arch_adeleMap₃ (algebraMap K F) (x := adeleAt v 1) (r := 0) (by rw [arch_adeleAt, map_zero]),
    map_zero, zero_mul, true_and, mul_eq_mul_left_iff, z, k, ← imp_iff_or_not, forall_eq] using this

theorem arch_adeleCoords_eq_iff {x y} : (∀ i, arch (adeleCoords b x i) = arch (adeleCoords b y i)) ↔ arch x = arch y := by
  have := (adeleMap_mul_eq_iff b (c := both K (1, 0)) (x := x) (y := y)).symm
  simpa only [adele_ext_iff, adeleMap_both₂, map_mul, arch_both, ev_both, map_one, map_zero, one_mul, zero_mul, implies_true, and_true] using this

end SteinbergRankThree
