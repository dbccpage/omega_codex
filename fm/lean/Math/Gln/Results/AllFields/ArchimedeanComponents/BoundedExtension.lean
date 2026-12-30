import Gln.Results.AllFields.ArchimedeanComponents.Steps
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathSymplectic.Lemmas

set_option autoImplicit false

open Set Filter Topology Function Matrix
open scoped ComplexConjugate InnerProductSpace Nat

noncomputable section
namespace MainClauses.ArithmeticGeometry.Infinity
open SymplecticTransfer (URep)
open LocalHarmonicAnalysis (UnitaryContinuousRep ur)
open LocalHarmonicAnalysis.NumberFieldFlath
open AutomorphicRepresentationsGL (UnitaryMaximalCompact matrixExpGL)
open AutomorphicRepresentationsGL.Loc (expG_add expG_zero expG_neg)

namespace Extend
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (σ : URep (GL (Fin n) 𝕜))

theorem scalar (A : Module.End ℂ (KFiniteVectorSpace σ)) (hK : ∀ k (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) u, A (kV σ hk u) = kV σ hk (A u))
    (hD : ∀ X u, A (DL σ X u) = DL σ X (A u)) : ∃ c : ℂ, ∀ v, A v = c • v := by
  by_cases z : ∀ u : KFiniteVectorSpace σ, u = 0
  · exact ⟨0, fun v => (z _).trans (z _).symm⟩
  obtain ⟨u, u0⟩ := not_forall.1 z
  have : FiniteDimensional ℂ (sp σ u.1) := u.2
  obtain ⟨W, fd, hW⟩ := adm_fd σ (fd_V σ (kSpan_invariant σ u.1))
  let L := Submodule.span ℂ (range fun m : ℕ => (A ^ m) u)
  have : FiniteDimensional ℂ L := by
    have := LocalHarmonicAnalysis.Lr.C.fd_comap σ W
    refine Submodule.finiteDimensional_of_le (S₂ := W.comap (KFiniteVectorSpace σ).subtype) (Submodule.span_le.2 ?_)
    rintro _ ⟨m, rfl⟩
    obtain ⟨c, c1, c2⟩ := exists_bounded_equivariant_extension σ (kSpan_invariant σ u.1) ((KFiniteVectorSpace σ).subtype ∘ₗ (A ^ m) ∘ₗ Submodule.inclusion (fd_V σ (kSpan_invariant σ u.1)))
      fun k hk x => by
        have : ∀ (m : ℕ) y, (A ^ m) (kV σ hk y) = kV σ hk ((A ^ m) y) := fun m y => by
          induction m with
          | zero => rfl
          | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, hK]; rfl
        exact congrArg Subtype.val (this m ⟨x.1, _⟩)
    have := hW c c1 _ (mem_kSpan_self σ u.1)
    rwa [c2 ⟨u.1, mem_kSpan_self σ u.1⟩] at this
  have st : ∀ x ∈ L, A x ∈ L := (Submodule.span_le (p := L.comap A)).2 (by
    rintro _ ⟨m, rfl⟩; exact Submodule.subset_span ⟨m + 1, by simp [pow_succ']⟩)
  have : Nontrivial L := ⟨⟨u, Submodule.subset_span ⟨0, rfl⟩⟩, 0, fun e => u0 (congrArg Subtype.val e)⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (A.restrict st)
  obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
  have e : A x.1 = c • x.1 := congrArg Subtype.val hx.apply_eq_smul
  have top := kFinite_submodule_eq_top_of_invariant σ (A.eigenspace c) (fun k hk v hv => by
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      rw [hK, hv]; exact Subtype.ext (map_smul (σ.ρ k) c v.1))
    (fun X v hv => by
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      rw [hD, hv, map_smul])
    ((Submodule.ne_bot_iff _).2 ⟨x.1, Module.End.mem_eigenspace_iff.2 e, fun z => hx.2 (Subtype.ext z)⟩)
  exact ⟨c, fun v => Module.End.mem_eigenspace_iff.1 (top.ge Submodule.mem_top)⟩

theorem growth (X : Mx 𝕜 n) (u : KFiniteVectorSpace σ) : ∃ r : ℝ, 0 < r ∧ ∀ m : ℕ, ‖(DL σ X ^ m) u‖ ≤ ‖u‖ * r ^ m * m ! := by
  obtain ⟨N, hN, hu⟩ := gr_ex σ u
  obtain ⟨c0, c00, hc⟩ := gr_step σ
  obtain ⟨R, hR, hb⟩ := gr_bd σ X
  have k : ∀ m : ℕ, Gr σ (N + m * c0) ((DL σ X ^ m) u) ∧ ‖(DL σ X ^ m) u‖ ≤ ‖u‖ * (R * (1 + N + c0)) ^ m * m ! := fun m => by
    induction m with
    | zero => exact ⟨by simpa using hu, by simp⟩
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply]
      refine ⟨by simpa [add_mul, add_assoc] using hc _ (by positivity) _ ih.1 X, (hb _ (by positivity) _ ih.1).trans ?_⟩
      have : 1 + (N + m * c0) ≤ (1 + N + c0) * (m + 1) := by nlinarith [show (0 : ℝ) ≤ m by positivity]
      calc _ ≤ R * ((1 + N + c0) * (m + 1)) * (‖u‖ * (R * (1 + N + c0)) ^ m * m !) := by gcongr; exact ih.2
        _ = _ := by rw [Nat.factorial_succ]; push_cast; ring
  exact ⟨_, by positivity, fun m => (k m).2⟩

structure Weak (R : UnitaryContinuousRep (GL (Fin n) 𝕜)) (T : KFiniteVectorSpace σ →ₗ[ℂ] R.E) : Prop where
  K : ∀ k (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) u, T (kV σ hk u) = R.ρ k (T u)
  D : ∀ X u y, HasDerivAt (fun t : ℝ => ⟪y, R.ρ (matrixExpGL X t) (T u)⟫_ℂ) ⟪y, T (DL σ X u)⟫_ℂ 0

variable {σ} {R : UnitaryContinuousRep (GL (Fin n) 𝕜)} {T : KFiniteVectorSpace σ →ₗ[ℂ] R.E}

theorem Weak.skew (h : Weak σ R T) (X : Mx 𝕜 n) (u v : KFiniteVectorSpace σ) : ⟪T (DL σ X v), T u⟫_ℂ = -⟪T v, T (DL σ X u)⟫_ℂ := by
  have a := h.D X u (T v)
  rw [← neg_zero] at a
  have := (h.D X v (T u)).star.unique ((a.scomp (0 : ℝ) (hasDerivAt_neg 0)).congr_of_eventuallyEq (.of_forall fun t => by
    show star ⟪T u, R.ρ (matrixExpGL X t) (T v)⟫_ℂ = ⟪T v, R.ρ (matrixExpGL X (-t)) (T u)⟫_ℂ
    rw [expG_neg, ← R.adj]; exact inner_conj_symm _ _))
  exact (inner_conj_symm _ _).symm.trans (this.trans (neg_one_smul ℝ _))

theorem Weak.riesz (h : Weak σ R T) (v : KFiniteVectorSpace σ) : ∃ a : KFiniteVectorSpace σ, ∀ u : KFiniteVectorSpace σ, ⟪a, u⟫_ℂ = ⟪T v, T u⟫_ℂ := by
  have : FiniteDimensional ℂ (sp σ v.1) := v.2
  let U := LinearMap.range (T ∘ₗ Submodule.inclusion (fd_V σ (kSpan_invariant σ v.1)))
  let L : R.E →ₗ[ℂ] (UnitaryMaximalCompact 𝕜 (Fin n) → ℂ) := LinearMap.pi fun k => (innerSL ℂ (T (kV σ k.2 v))).toLinearMap
  refine LocalHarmonicAnalysis.Lr.C.riesz σ ((innerSL ℂ (T v)).toLinearMap ∘ₗ T) (U.map L) fun y =>
    ⟨U.starProjection (T y), U.starProjection_apply_mem _, funext fun k => ?_⟩
  have e := U.sub_starProjection_mem_orthogonal (T y) (T (kV σ k.2 v)) ⟨⟨_, kSpan_invariant σ _ _ k.2 _ (mem_kSpan_self σ _)⟩, rfl⟩
  rw [inner_sub_right, sub_eq_zero] at e
  show ⟪T (kV σ k.2 v), U.starProjection (T y)⟫_ℂ = ⟪T v, T (kV σ (inv_mem k.2) y)⟫_ℂ
  rw [← e, h.K, h.K, R.adj]

theorem Weak.form (h : Weak σ R T) : ∃ c : ℂ, ∀ u v : KFiniteVectorSpace σ, ⟪T v, T u⟫_ℂ = c * ⟪v, u⟫_ℂ := by
  choose a ha using h.riesz
  let A : Module.End ℂ (KFiniteVectorSpace σ) :=
    { toFun := a
      map_add' := fun x y => ext_inner_right ℂ fun z => by rw [inner_add_left, ha, ha, ha, map_add, inner_add_left]
      map_smul' := fun c x => ext_inner_right ℂ fun z => by
        rw [RingHom.id_apply, inner_smul_left, ha, ha, map_smul, inner_smul_left] }
  obtain ⟨c, hc⟩ := scalar σ A
    (fun k hk u => ext_inner_right ℂ fun z => by
      show ⟪a _, z⟫_ℂ = ⟪σ.ρ k (a u).1, z.1⟫_ℂ
      rw [ha, h.K, R.adj, ← h.K _ (inv_mem hk), ← ha, in_inv]; rfl)
    fun X u => ext_inner_right ℂ fun z => by
      show ⟪a _, z⟫_ℂ = ⟪DL σ X (a u), z⟫_ℂ
      rw [ha, h.skew, D_skew, ha]
  exact ⟨conj c, fun u v => by rw [← ha, show a v = _ from hc v, inner_smul_left]⟩

theorem Weak.bound (h : Weak σ R T) : ∃ C : ℝ, ∀ u, ‖T u‖ ≤ C * ‖(KFiniteVectorSpace σ).subtype u‖ := by
  obtain ⟨c, hc⟩ := h.form
  refine ⟨√‖c‖, fun u => ?_⟩
  have k : ‖T u‖ ^ 2 = ‖c‖ * ‖u‖ ^ 2 := by
    have := congrArg norm (hc u u)
    rw [norm_mul, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
    simpa only [norm_pow, norm_algebraMap', norm_norm] using this
  show ‖T u‖ ≤ √‖c‖ * ‖u‖
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow, Real.sq_sqrt (norm_nonneg _), k]

theorem Weak.D' (h : Weak σ R T) (X : Mx 𝕜 n) (u : KFiniteVectorSpace σ) (y : R.E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ⟪y, R.ρ (matrixExpGL X s) (T u)⟫_ℂ) ⟪y, R.ρ (matrixExpGL X t) (T (DL σ X u))⟫_ℂ t := by
  have a := h.D X u (R.ρ (matrixExpGL X t)⁻¹ y)
  rw [← sub_self t] at a
  refine ((a.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
  · show ⟪y, R.ρ (matrixExpGL X s) (T u)⟫_ℂ = ⟪R.ρ (matrixExpGL X t)⁻¹ y, R.ρ (matrixExpGL X (s - t)) (T u)⟫_ℂ
    rw [R.adj, inv_inv, ← R.mul, ← expG_add, add_sub_cancel]
  · rw [R.adj, inv_inv]

theorem Weak.exp (h : Weak σ R T) (S : σ.E →L[ℂ] R.E) (hS : ∀ u : KFiniteVectorSpace σ, S u.1 = T u) (X : Mx 𝕜 n) (u : KFiniteVectorSpace σ) :
    S (σ.ρ (matrixExpGL X 1) u.1) = R.ρ (matrixExpGL X 1) (S u.1) := by
  obtain ⟨r, r0, hr⟩ := growth σ X u
  refine ext_inner_left ℂ fun y => (sub_eq_zero.1 ?_).symm
  rw [hS]
  refine eq_zero_of_factorial_deriv_bound (f := fun m t => ⟪y, R.ρ (matrixExpGL X t) (T ((DL σ X ^ m) u))⟫_ℂ - ⟪y, S (σ.ρ (matrixExpGL X t) ((DL σ X ^ m) u).1)⟫_ℂ)
    (C := 2 * ‖y‖ * ‖S‖ * ‖u‖) (fun m t => ?_) r0 (fun m t => ?_) fun m => ?_
  · have a := (hasDerivAt_const t y).inner ℂ ((S.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_rho_expG σ X ((DL σ X ^ m) u) t))
    rw [inner_zero_left, add_zero] at a
    simp only [pow_succ', Module.End.mul_apply]
    exact (h.D' X _ y t).fun_sub a
  · have a1 : ‖⟪y, R.ρ (matrixExpGL X t) (T ((DL σ X ^ m) u))⟫_ℂ‖ ≤ ‖y‖ * (‖S‖ * ‖(DL σ X ^ m) u‖) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (by
        rw [LinearIsometryEquiv.norm_map, ← hS]; exact S.le_opNorm _) (norm_nonneg _))
    have a2 : ‖⟪y, S (σ.ρ (matrixExpGL X t) ((DL σ X ^ m) u).1)⟫_ℂ‖ ≤ ‖y‖ * (‖S‖ * ‖(DL σ X ^ m) u‖) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((S.le_opNorm _).trans_eq (by
        rw [LinearIsometryEquiv.norm_map]; rfl)) (norm_nonneg _))
    have a3 : ‖y‖ * (‖S‖ * ‖(DL σ X ^ m) u‖) ≤ ‖y‖ * (‖S‖ * (‖u‖ * r ^ m * m !)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hr m) (norm_nonneg _)) (norm_nonneg _)
    exact (norm_sub_le _ _).trans ((add_le_add (a1.trans a3) (a2.trans a3)).trans_eq (by ring))
  · show ⟪y, R.ρ (matrixExpGL X 0) _⟫_ℂ - ⟪y, S ((ur σ).ρ (matrixExpGL X 0) _)⟫_ℂ = 0
    rw [expG_zero, R.one, (ur σ).one, hS, sub_self]

theorem Weak.extend (h : Weak σ R T) (dn : DenseRange (KFiniteVectorSpace σ).subtype) :
    ∃ S : σ.E →L[ℂ] R.E, (∀ g u, S (σ.ρ g u) = R.ρ g (S u)) ∧ ∀ u : KFiniteVectorSpace σ, S u.1 = T u := by
  obtain ⟨S, hS⟩ : ∃ S : σ.E →L[ℂ] R.E, ∀ u : KFiniteVectorSpace σ, S u.1 = T u := ⟨_, LinearMap.extendOfNorm_eq dn h.bound⟩
  have d : ∀ g, (∀ u : KFiniteVectorSpace σ, S (σ.ρ g u.1) = R.ρ g (S u.1)) → ∀ u, S (σ.ρ g u) = R.ρ g (S u) := fun g a u =>
    dn.induction_on (p := fun u => S (σ.ρ g u) = R.ρ g (S u)) u
      (isClosed_eq (S.continuous.comp (σ.ρ g).continuous) ((R.ρ g).continuous.comp S.continuous)) a
  refine ⟨S, gl_gen (P := fun g => ∀ u, S (σ.ρ g u) = R.ρ g (S u)) (fun k hk => d k fun u => ?_)
    (fun X => d _ (h.exp S hS X)) fun a b ha hb u => ?_, hS⟩
  · rw [hS, ← h.K k hk, ← hS]; rfl
  · rw [R.mul, ← hb, ← ha]; exact congrArg S ((ur σ).mul a b u)
end Extend

theorem s_schur : St_schur := fun _ _ _ _ σ => ⟨WhittakerFunctionals.schur_op σ, fun σ' S hS S0 => by
  obtain ⟨a, ha⟩ := @exists_ne _ σ.nontriv 0
  have h : LocalHarmonicAnalysis.BoundedIntertwiners σ (ur σ') (MonoidHom.id _) ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨S, hS, S0⟩
  obtain ⟨x, hx⟩ := LocalHarmonicAnalysis.GlobalFlathSymplectic.hom_co h a
  exact LocalHarmonicAnalysis.unitaryEquiv_of_coefficient_eq σ σ' ha hx⟩

theorem s_extend (b : St_bridge) (m : St_module) : St_extend := fun 𝕜 _ n hn σ R T hT => by
  obtain ⟨b1, b2, -⟩ := b 𝕜 n hn σ
  have dn : Dense (KFiniteVectorSpace σ : Set σ.E) := b1 ▸ (m 𝕜 n hn σ).1.dense
  have w : Extend.Weak σ R (T ∘ₗ (KFiniteVectorSpace σ).subtype) :=
    ⟨fun k hk u => (hT u.1 (b1.ge u.2)).1 k ((Matrix.mem_unitaryGroup_iff'.trans AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.symm).2 hk),
      fun X u y => (hT u.1 (b1.ge u.2)).2 X _ ((b2 X u _).2 rfl) y⟩
  obtain ⟨S, h1, h2⟩ := w.extend dn.denseRange_val
  exact ⟨S, h1, fun u hu => h2 ⟨u, b1.le hu⟩⟩

end MainClauses.ArithmeticGeometry.Infinity
