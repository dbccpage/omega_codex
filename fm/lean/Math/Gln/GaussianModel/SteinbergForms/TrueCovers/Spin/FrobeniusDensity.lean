import Gln.GaussianModel.SteinbergForms.TrueCovers.Spin.ClassFunctionRank

noncomputable section
namespace SteinbergForms.Actual
open GaussianFoundations GaussianFoundations.Integers Filter Topology LanglandsGroupTheory
open GaussianFoundations.Ideles (Place pnorm)

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {φ : G → ℂ}

theorem exists_matrices (h : IsCoefficient φ) : ∃ (d : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (T : (Fin d → ℂ) →ₗ[ℂ] G → ℂ) (v : _), Continuous ρ ∧
    Function.Injective T ∧ (Continuous fun x : _ × G => T x.1 x.2) ∧ ∀ g k, T ((ρ g⁻¹).mulVec v) k = φ (g * k) := by
  have := finite_translates h
  have := Module.Free.of_divisionRing ℂ (translates φ)
  have B := Module.finBasis ℂ (translates φ)
  have c (f : translates φ) : Continuous f.1 := Submodule.span_induction (Set.forall_mem_range.2 fun g => h.continuous.comp (continuous_const_mul g)) continuous_const
    (fun _ _ _ _ => .add) (fun c _ _ k => k.const_smul c) f.2
  let R : G →* Module.End ℂ (translates φ) := ⟨⟨fun g => (LinearMap.funLeft ℂ ℂ (g⁻¹ * ·)).restrict <| (Submodule.span_le (p := (translates φ).comap _)).2 <|
    Set.range_subset_iff.2 fun k => Submodule.subset_span ⟨k * g⁻¹, by ext; simp [mul_assoc]⟩, by ext; simp⟩, fun _ _ => by ext; simp [mul_assoc]; rfl⟩
  refine ⟨_, (LinearMap.toMatrixAlgEquiv B : _ →* _).comp R, (translates φ).subtype ∘ₗ B.equivFun.symm.1, B.repr ⟨φ, Submodule.subset_span ⟨1, by simp⟩⟩,
    continuous_matrix fun i j => ?_, Subtype.val_injective.comp B.equivFun.symm.injective, ?_, fun g k => ?_⟩
  · exact ((B.coord i).continuous_of_finiteDimensional.comp (f := (R · (B j))) (.subtype_mk (continuous_pi fun k => (c _).comp (continuous_inv.mul_const k)) _)).congr
      fun _ => (LinearMap.toMatrixAlgEquiv_apply ..).symm
  · simpa using continuous_finsetSum _ fun i _ => (continuous_apply i).fst'.fun_mul (c (B i)).snd'
  · refine (congrArg (fun x => (B.equivFun.symm x).1 k) (LinearMap.toMatrix_mulVec_repr B B (R g⁻¹) _)).trans ?_
    rw [← B.equivFun_apply, LinearEquiv.symm_apply_apply]; exact congrArg (φ <| · * k) (inv_inv g)

end

variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} {F : Type} [Field F] [NumberField F] {Λ : Labels N F}
  {φ ψ : Λ.group → ℂ} {a : Place F → ℂ}

open scoped Matrix.Norms.Operator in
theorem Interpolates.all (h : Interpolates Λ φ a) : ∀ᶠ v in cofinite, (pnorm v).Prime → ∀ u, Λ.IsFrob v u → φ u = a v := by
  obtain ⟨d, ρ, T, x, c, -, -, e⟩ := exists_matrices h.coefficient
  filter_upwards [h.value, Λ.eventually_conj ⟨ρ.toHomUnits, Units.continuous_iff.2 ⟨c, c.comp continuous_inv⟩⟩
    (Galois.noSmallSubgroups_of_injective (Units.coeHom (Matrix (Fin d) (Fin d) ℂ)) Units.continuous_val Units.val_injective)] with v val conj p u frob
  obtain ⟨w, f, val⟩ := val p
  obtain ⟨g, k⟩ := conj w u f frob
  rw [← val g, ← mul_one u, ← e, show ρ u⁻¹ = ρ (g * w * g⁻¹)⁻¹ from congrArg Units.inv k, e, mul_one]

theorem eq_of_frobenius (h : IsCoefficient φ) (k : IsCoefficient ψ) (e : ∀ᶠ v in cofinite, (pnorm v).Prime → ∀ u, Λ.IsFrob v u → φ u = ψ u) (g) : φ g = ψ g := by
  obtain ⟨d, ρ, T, v, -, inj, c, val⟩ := exists_matrices ((coefficients _).sub_mem h k)
  by_contra n
  let r : Λ.group := ⟨_, RayClassTheory.real_mem Λ.isOpen 1⟩
  let x (k : ℕ) := (ρ (r ^ k)⁻¹).mulVec v
  have ne (k) : x k ≠ 0 := fun z => n <| sub_eq_zero.1 <| by simpa using (val (r ^ k) ((r ^ k)⁻¹ * g)).symm.trans congr(T $z _)
  obtain ⟨y, one, lim⟩ := (isCompact_sphere (0 : Fin d → ℂ) 1).exists_mapClusterPt_of_frequently (l := atTop) (f := fun k => (‖x k‖⁻¹ : ℂ) • x k)
    (.of_forall fun k => by simp [norm_smul, ne])
  obtain ⟨z, n⟩ := Function.ne_iff.1 ((map_ne_zero_iff T inj).2 (ne_zero_of_mem_unit_sphere ⟨y, one⟩))
  obtain ⟨A, a, U, u, sub⟩ := mem_nhds_prod_iff.1 ((c.tendsto (y, z)).eventually_ne n)
  obtain ⟨k, i, w, j, e⟩ := ((lim.frequently a).and_eventually (dense_in_subgroup (N := N) (Q := fun u => φ u = ψ u) Λ.isOpen (by
    filter_upwards [Λ.eventually_prime, Maass.Legs.eventually_primesAbove.2 e] with p h e u frob
    obtain ⟨v, m, dvd, w, eq, f⟩ := h u frob
    have one := Nat.dvd_one.1 ((dvd 1).1 (by simp))
    obtain rfl : w = u := by simpa [one] using eq
    exact e v m (by simpa [pnorm_eq_pow m, one] using p.2) w f) u)).exists
  refine sub (Set.mk_mem_prod i j) ?_
  simp only [map_smul, Pi.smul_apply, x, val, (Commute.pow_left (a := r) (b := w) (Subtype.ext (Z.real_comm ..)) k).eq, Pi.sub_apply]
  exact mul_eq_zero_of_right _ (sub_eq_zero.2 e)

end SteinbergForms.Actual
