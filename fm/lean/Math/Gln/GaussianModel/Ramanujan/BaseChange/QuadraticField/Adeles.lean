import Gln.GaussianModel.Ramanujan.BaseChange.LocalHaarMeasure
import Gln.GaussianModel.Ramanujan.Automorphic.Volume.Torus

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Quadratic
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology mixedEmbedding Module
open scoped Classical
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]

variable (E) in
def both : E × E →+* Adele E where
  toFun a := withArch (mixedEmbedding E a.1) (algebraMap E _ a.2)
  map_one' := by apply Adele.ext <;> simp
  map_zero' := by apply Adele.ext <;> simp
  map_mul' _ _ := by apply Adele.ext <;> simp
  map_add' _ _ := by apply Adele.ext <;> simp

@[simp] theorem arch_both (a) : arch (both E a) = mixedEmbedding E a.1 := arch_withArch ..
@[simp] theorem ev_both (v a) : ev v (both E a) = algebraMap E _ a.2 := rfl
theorem both_self (a : E) : both E (a, a) = algebraMap E _ a := Adele.ext (by simp) fun _ => rfl

theorem dense_both : DenseRange (both E) := fun z => mem_closure_iff_nhds.2 fun V o => by
  obtain ⟨N, n, sub⟩ := exists_small_subset ((continuous_sub_left z).tendsto' 0 z (sub_zero z) o)
  obtain ⟨a, d⟩ := ((InfiniteAdeleRing.ringEquiv_mixedSpace E).surjective.denseRange.comp (InfiniteAdeleRing.denseRange_algebraMap E)
    (continuous_arch.comp (Continuous.prodMk_left 0))).exists_dist_lt (arch z) (ε := (N : ℝ)⁻¹) (by positivity)
  obtain ⟨b, m⟩ := exists_add_integral (algebraMap E _ (N : E)⁻¹ * z)
  refine ⟨both E (a, -(N * b)), sub_sub_cancel z (both E _) ▸ sub ⟨?_, fun v => ?_⟩, _, rfl⟩
  · rw [map_sub, arch_both, ← dist_eq_norm, ← arch_algebraMap]; exact d.le
  · refine le_of_eq_of_le ?_ (mul_le_of_le_one_right (norm_nonneg _) (m v))
    simp only [← norm_mul, map_sub, map_add, map_mul, map_neg, ev_both, ev_algebraMap]
    rw [map_inv₀, map_natCast, mul_add, mul_inv_cancel_left₀ (mod_cast n), sub_neg_eq_add]

theorem ext_both {T : Type} [TopologicalSpace T] [T2Space T] {f g : Adele E → T} (h : ∀ a b, f (both E (a, b)) = g (both E (a, b)))
    (c : Continuous f := by fun_prop) (d : Continuous g := by fun_prop) : ∀ x, f x = g x := congrFun (dense_both.equalizer c d (funext fun _ => h ..))

theorem both_multiples {a} {N : ℕ} (n : N ≠ 0) : both E a ∈ multiples E N ↔ IsIntegral ℤ ((N : ℚ)⁻¹ • a.2) := by
  rw [isIntegral_iff, inv_natCast_smul_eq ℚ E, smul_eq_mul]
  exact forall_congr' fun v => by rw [ev_both, map_mul, map_inv₀, map_natCast, norm_mul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.2 (mod_cast n))]

theorem exists_linear (f : E →ₗ[ℚ] L) : ∃ g : mixedSpace E →L[ℝ] mixedSpace L, ∀ a, g (mixedEmbedding E a) = mixedEmbedding L (f a) := by
  let g := (latticeBasis E).constr ℝ fun k => mixedEmbedding L (f (integralBasis E k))
  exact ⟨g.toContinuousLinearMap, LinearMap.congr_fun <| (integralBasis E).ext (f₁ := (g.toAddMonoidHom.comp (mixedEmbedding E).toAddMonoidHom).toRatLinearMap)
    (f₂ := (mixedEmbedding L).toAddMonoidHom.toRatLinearMap.comp f) fun k => (congrArg g (latticeBasis_apply E k).symm).trans (Basis.constr_basis ..)⟩

theorem exists_additive (f : E →ₗ[ℚ] L) (int : ∀ a, IsIntegral ℤ a → IsIntegral ℤ (f a)) :
    ∃ Φ : Adele E → Adele L, Continuous Φ ∧ ∀ a, Φ (both E a) = both L (f a.1, f a.2) := by
  let := IsTopologicalAddGroup.rightUniformSpace (Adele E)
  let := IsTopologicalAddGroup.rightUniformSpace (Adele L)
  have := isUniformAddGroup_of_addCommGroup (G := Adele E)
  have := isUniformAddGroup_of_addCommGroup (G := Adele L)
  have : CompleteSpace (Adele L) := IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace _
  let : UniformSpace (E × E) := .comap (both E) inferInstance
  have : IsUniformAddGroup (E × E) := .comap (both E)
  have ind : IsUniformInducing (both E) := ⟨rfl⟩
  obtain ⟨g, e⟩ := exists_linear f
  have u := uniformContinuous_of_tendsto_zero (f := (both L).toAddMonoidHom.comp (f.prodMap f).toAddMonoidHom) <| hasBasis_small.tendsto_right_iff.2 fun N n => by
    filter_upwards [ind.uniformContinuous.continuous.tendsto' 0 0 (map_zero _) (inter_mem ((isOpen_multiples n).mem_nhds (zero_mem _))
      ((g.continuous.comp continuous_arch).tendsto' 0 0 (by simp) (Metric.closedBall_mem_nhds _ (ε := (N : ℝ)⁻¹) (by positivity))))] with a ⟨m, l⟩
    exact ⟨by simpa [e] using l, (both_multiples n).2 (map_smul f .. ▸ int _ ((both_multiples n).1 m))⟩
  exact ⟨_, (uniformContinuous_uniformly_extend ind dense_both u).continuous, uniformly_extend_of_ind ind dense_both u⟩

theorem exists_extend (f : E → L) (add : ∀ a b, f (a + b) = f a + f b) : ∃ Φ : Adele E → Adele L, Continuous Φ ∧ ∀ a, Φ (both E a) = both L (f a.1, f a.2) := by
  let l := (AddMonoidHom.mk' f add).toRatLinearMap
  obtain ⟨d, n, h⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image fun k => l (integralBasis E k))
  obtain ⟨Φ, c, e⟩ := exists_additive (d • l) fun a i => by
    have m : a ∈ Submodule.span ℤ (Set.range (integralBasis E)) := (mem_span_integralBasis E).2 ⟨⟨a, i⟩, rfl⟩
    exact (Submodule.span_le (p := (integralClosure ℤ L).toSubmodule.comap (d • l).toAddMonoidHom.toIntLinearMap)).2
      (Set.range_subset_iff.2 fun k => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))) m
  exact ⟨fun x => both L ((d : L)⁻¹, (d : L)⁻¹) * Φ x, by fun_prop, fun a => by simp only [e, ← map_mul]; simp [n, l]⟩

theorem addChar_both_eq_fourierChar_trace (a x y : E) : adeleClassCharacter a (both E (x, y)) = Real.fourierChar (Algebra.trace ℚ E (a * (x - y))) := by
  rw [adeleClassCharacter_apply, show algebraMap E _ a * both E (x, y) = withArch (mixedEmbedding E (a * (x - y))) 0 + algebraMap E _ (a * y) from
    Adele.ext (by simp; ring) (by simp), psi.map_add_eq_mul, psi_algebraMap, mul_one, psi_withArch, tr_embedding]

section
variable {R : Type} [CommRing R] {c : R}

theorem first_add (x y : Quad c) : first (x + y) = first x + first y := by simp [first]; ring

theorem first_mul (x y : Quad c) : first (x * y) = first x * first y + c * (first x - x.re) * (first y - y.re) := by simp [first]; ring

theorem second_mul (x y : Quad c) : (x * y).re = x.re * y.re + c * (first x - x.re) * (first y - y.re) := by simp [first]

theorem ext_first {x y : Quad c} (a : first x = first y) (b : x.re = y.re) : x = y := by rw [← pair_first x, a, b, pair_first]

theorem pair_self (a : R) : pair c a a = algebraMap R _ a := by ext <;> simp [pair]

end

variable {c : E}

theorem exists_coordinates (e : L ≃+* Quad c) : ∃ Φ : Adele L ≃+* Quad (algebraMap E (Adele E) c), IsHomeomorph (fun x => (first (Φ x), (Φ x).re)) ∧
    ∀ a, Φ (both L a) = pair _ (both E (first (e a.1), first (e a.2))) (both E ((e a.1).re, (e a.2).re)) := by
  obtain ⟨A, _, a⟩ := exists_extend (fun x => first (e x)) (by simp [first_add])
  obtain ⟨B, _, b⟩ := exists_extend (fun x => (e x).re) (by simp)
  obtain ⟨A', _, a'⟩ := exists_extend (fun x => e.symm (pair c x 0)) fun x y => by rw [← map_add]; congr 1; ext <;> simp [pair]
  obtain ⟨B', _, b'⟩ := exists_extend (fun x => e.symm (pair c 0 x)) fun x y => by rw [← map_add]; congr 1; ext <;> simp [pair, add_comm]
  let H : Adele L ≃ₜ Adele E × Adele E :=
    { toFun x := (A x, B x)
      invFun x := A' x.1 + B' x.2
      left_inv := ext_both fun x y => by
        have (z : Quad c) : pair c (first z) 0 + pair c 0 z.re = z := ext_first (by simp [first_add]) (by simp)
        simp only [a, b, a', b', ← map_add, Prod.mk_add_mk, this, e.symm_apply_apply]
      right_inv := Prod.forall.2 <| dense_both.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) fun x y => by
        simp only [a', b', ← map_add (both L), a, b]; simp [first_add] }
  refine ⟨{ toFun x := pair _ (A x) (B x), invFun z := H.symm (first z, z.re), left_inv x := by simp only [first_pair]; exact H.left_inv x
            right_inv z := .trans congr(pair _ $(H.right_inv (first z, z.re)).1 $(H.right_inv (first z, z.re)).2) (pair_first z)
            map_mul' x y := ext_first ?_ ?_, map_add' x y := ext_first ?_ ?_ }, by simp only [RingEquiv.coe_mk, Equiv.coe_fn_mk, first_pair]; exact H.isHomeomorph,
    fun x => congr(pair _ $(a x) $(b x))⟩
  all_goals
    simp only [first_mul, second_mul, first_add, QuadraticAlgebra.re_add, first_pair, re_pair]
    revert x y
    refine dense_both.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) fun x y => ?_
    simp only [← both_self, ← map_mul, ← map_add, ← map_sub, a, b]
    simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_add, Prod.snd_add, e.map_mul, e.map_add, first_mul, second_mul, first_add]; rfl

end RamanujanBound.Change.Quadratic
