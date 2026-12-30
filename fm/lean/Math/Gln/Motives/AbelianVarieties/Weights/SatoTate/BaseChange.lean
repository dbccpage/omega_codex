import Gln.Motives.AbelianVarieties.Weights.Representation.Eigenvalues

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Weights.SatoTate
open Module Matrix Weights.Rep
variable {k L Γ V n : Type} [Field k] [Field L] [Group Γ] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [Fintype n] [DecidableEq n]

omit [FiniteDimensional k V] in
theorem trace_mul_eq_zero {ρ : Representation k Γ V} {x : End k V} (h : ∀ σ, LinearMap.trace k V (ρ σ * x) = 0) (b) :
    LinearMap.trace k V (ρ.asAlgebraHom b * x) = 0 := by
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [add_mul, ha, hb]
  | single g c => simp [h]

theorem nondeg_of_semisimple [IsAlgClosed k] [CharZero k] {ρ : Representation k Γ V} (h : ρ.IsSemisimpleRepresentation)
    (a) (ha : ∀ σ, LinearMap.trace k V (ρ σ * ρ.asAlgebraHom a) = 0) : ρ.asAlgebraHom a = 0 := by
  have := (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).1 h
  have fix (b) (v : V) (hv : ρ.asAlgebraHom (b * a) v = v) : v = 0 := by_contra fun v0 => by
    have e : eigs (ρ.asAlgebraHom (b * a)) = eigs (0 : End k V) := multiset_eq_of_sum_pow fun j => by
      simp only [← eigs_pow, ← trace_eq_sum]
      cases j with
      | zero => simp only [pow_zero]
      | succ j => rw [← map_pow, pow_succ, ← mul_assoc, map_mul, trace_mul_eq_zero ha]; simp
    have r := End.hasEigenvalue_of_hasEigenvector (f := ρ.asAlgebraHom (b * a)) (μ := 1)
      ⟨End.mem_eigenspace_iff.2 (by rw [hv, one_smul]), v0⟩
    rw [End.hasEigenvalue_iff_isRoot_charpoly, charpoly_eq_prod, e, ← charpoly_eq_prod] at r
    simp [LinearMap.charpoly_zero] at r
  suffices ∀ v : ρ.asModule, a • v = 0 from LinearMap.ext this
  intro v
  have hv := (IsSemisimpleModule.sSup_simples_eq_top (MonoidAlgebra k Γ) ρ.asModule).ge (Submodule.mem_top (x := v))
  rw [sSup_eq_iSup'] at hv
  refine Submodule.iSup_induction _ (motive := fun v => a • v = 0) hv (fun m v hv => by_contra fun ne => ?_) (smul_zero a)
    fun x y hx hy => by rw [smul_add, hx, hy, add_zero]
  have e := ((isSimpleModule_iff_isAtom.1 m.2).le_iff.1 ((Submodule.span_singleton_le_iff_mem _ _).2
    (m.1.smul_mem a hv))).resolve_left (mt Submodule.span_singleton_eq_bot.1 ne)
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (e.ge hv)
  rw [smul_smul] at hb
  exact ne ((congrArg (fun v : ρ.asModule => a • v) (fix b v hb)).trans (smul_zero a))

theorem complement_of_nondeg {ρ : Representation k Γ V}
    (h : ∀ a, (∀ σ, LinearMap.trace k V (ρ σ * ρ.asAlgebraHom a) = 0) → ρ.asAlgebraHom a = 0)
    (W : Submodule k V) (hW : ∀ σ, ∀ w ∈ W, ρ σ w ∈ W) :
    ∃ W' : Submodule k V, (∀ σ, ∀ w ∈ W', ρ σ w ∈ W') ∧ IsCompl W W' := by
  let A := ρ.asAlgebraHom.range
  let g (σ : Γ) : A := ⟨ρ σ, _, ρ.asAlgebraHom_of σ⟩
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  have : IsSemisimpleRing A := IsArtinianRing.isSemisimpleRing_iff_jacobson.2 <| eq_bot_iff.2 fun x hx => by
    obtain ⟨m, hm⟩ := IsSemiprimaryRing.isNilpotent (R := A)
    have nil (σ) : IsNilpotent (g σ * x) := ⟨m, hm.le (Ideal.pow_mem_pow (Ideal.mul_mem_left _ _ hx) m)⟩
    obtain ⟨_, a, rfl⟩ := x
    exact Subtype.ext (h a fun σ => (LinearMap.isNilpotent_trace_of_isNilpotent ((nil σ).map A.val)).eq_zero)
  let U : Submodule A V := { W.toAddSubmonoid with
    smul_mem' := by
      rintro ⟨_, a, rfl⟩ v (hv : v ∈ W)
      change ρ.asAlgebraHom a v ∈ W
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simpa using add_mem ha hb
      | single g c => simpa using W.smul_mem c (hW g v hv) }
  obtain ⟨U', c⟩ := exists_isCompl U
  exact ⟨U'.restrictScalars k, fun σ w hw => U'.smul_mem (g σ) hw, (Submodule.isCompl_restrictScalars_iff k).2 c⟩

def along (j : k →+* L) (ρ : Representation k Γ (n → k)) : Γ →* Matrix n n L :=
  j.mapMatrix.toMonoidHom.comp (LinearMap.toMatrixAlgEquiv'.toMulEquiv.toMonoidHom.comp ρ)

theorem along_apply (j : k →+* L) (ρ : Representation k Γ (n → k)) (σ) : along j ρ σ = (ρ σ).toMatrix'.map j := rfl

theorem charpoly_along (j : k →+* L) (ρ : Representation k Γ (n → k)) (σ) :
    (along j ρ σ).charpoly = (ρ σ).charpoly.map j := by
  rw [along_apply, charpoly_map, ← charpoly_toLin', toLin'_toMatrix']

theorem complement_along [IsAlgClosed k] [CharZero k] (j : k →+* L) {ρ : Representation k Γ (n → k)}
    (h : ρ.IsSemisimpleRepresentation) (W : Submodule L (n → L)) (hW : ∀ σ, ∀ w ∈ W, along j ρ σ *ᵥ w ∈ W) :
    ∃ W' : Submodule L (n → L), (∀ σ, ∀ w ∈ W', along j ρ σ *ᵥ w ∈ W') ∧ IsCompl W W' := by
  let π : Representation L Γ (n → L) := Matrix.toLinAlgEquiv'.toMulEquiv.toMonoidHom.comp (along j ρ)
  have hπ (σ) : (π σ).toMatrix' = (ρ σ).toMatrix'.map j := LinearMap.toMatrix'_toLin' _
  have tr {K : Type} [Field K] (x y : End K (n → K)) :
      LinearMap.trace K _ (x * y) = ∑ i, ∑ l, x.toMatrix' i l * y.toMatrix' l i := by
    rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K n), LinearMap.toMatrix_mul]; rfl
  refine complement_of_nondeg (ρ := π) (fun a ha => LinearMap.toMatrix'.injective ?_) W hW
  let _ := j.toAlgebra
  rw [map_zero]
  refine Matrix.ext fun i l => (forall_dual_apply_eq_zero_iff k _).1 fun φ => ?_
  have hφ (c x) : φ (j c * x) = c * φ x := φ.map_smul c x
  obtain ⟨b, hb⟩ : ∃ b, (ρ.asAlgebraHom b).toMatrix' = (π.asAlgebraHom a).toMatrix'.map φ := by
    clear ha
    induction a using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb =>
      obtain ⟨x, hx⟩ := ha
      obtain ⟨y, hy⟩ := hb
      exact ⟨x + y, by simp only [map_add, hx, hy, Matrix.map_add _ φ.map_add]⟩
    | single g c =>
      refine ⟨MonoidAlgebra.single g (φ c), Matrix.ext fun i l => ?_⟩
      simp only [Representation.asAlgebraHom_single, map_smul, hπ, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      rw [mul_comm c, hφ, mul_comm]
  rw [nondeg_of_semisimple h b fun σ => by
    simpa only [tr, hb, hπ, map_sum, Matrix.map_apply, hφ, map_zero] using congrArg φ (ha σ), map_zero] at hb
  exact (congrFun₂ hb i l).symm

end Weights.SatoTate
