import Gln.Results.Clauses.LFunctions.SerreFactors.Steps
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.UnramifiedAwayFromEll
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.NilpotentExpLog
import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.EulerFactors.Places

set_option autoImplicit false

open NumberField IsDedekindDomain Polynomial Matrix FontaineMazurTheory.Automorphy.CMFields

namespace MainClauses.ArithmeticGeometry.Factor

section Linear

variable {E E' : Type} [Field E] [Field E'] {r : ℕ}

theorem charpoly_semilinear {U U' : Type} [AddCommGroup U] [Module E U] [FiniteDimensional E U] [AddCommGroup U'] [Module E' U']
    [FiniteDimensional E' U'] (σ : E ≃+* E') (e : U' ≃+ U) (smul : ∀ c u, e (c • u) = σ.symm c • e u) {f : Module.End E U}
    {f' : Module.End E' U'} (comm : ∀ u, e (f' u) = f (e u)) : f'.charpoly = f.charpoly.map σ.toRingHom := by
  let b := Module.finBasis E U
  let φ : U' ≃ₗ[E'] (Fin (Module.finrank E U) → E') :=
    { toFun u i := σ (b.equivFun (e u) i)
      invFun x := e.symm (b.equivFun.symm fun i => σ.symm (x i))
      map_add' u v := by funext i; simp only [map_add, Pi.add_apply]
      map_smul' c u := by
        funext i
        simp only [smul, map_smul, Pi.smul_apply, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply, RingHom.id_apply]
      left_inv u := by
        simp only [RingEquiv.symm_apply_apply]
        exact (congrArg e.symm (b.equivFun.symm_apply_apply _)).trans (e.symm_apply_apply u)
      right_inv x := by
        funext i
        simp only [AddEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, RingEquiv.apply_symm_apply] }
  let b' := Module.Basis.ofEquivFun φ
  have repr (u i) : b'.repr u i = σ (b.repr (e u) i) := rfl
  have base (j) : e (b' j) = b j := by
    refine b.repr.injective (Finsupp.ext fun i => σ.injective ?_)
    rw [← repr, b.repr_self, b'.repr_self, Finsupp.single_apply, Finsupp.single_apply, apply_ite σ, map_one, map_zero]
  rw [← f'.charpoly_toMatrix b', ← f.charpoly_toMatrix b, ← Matrix.charpoly_map]
  congr 1
  ext i j
  rw [map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, repr, comm, base]
  rfl

theorem symm_comp_mulVec (σ : E ≃+* E') (M : Matrix (Fin r) (Fin r) E) (v : Fin r → E') :
    σ.symm ∘ (M.map σ.toRingHom *ᵥ v) = M *ᵥ (σ.symm ∘ v) := by
  funext i
  simp [mulVec, dotProduct]

theorem hasCharpolyOn_map (σ : E ≃+* E') {M : Matrix (Fin r) (Fin r) E} {U : Submodule E (Fin r → E)} {U' : Submodule E' (Fin r → E')}
    {Q : E[X]} (h : FontaineMazurTheory.HasCharpolyOn M U Q) (mem : ∀ v, v ∈ U' ↔ σ.symm ∘ v ∈ U) :
    FontaineMazurTheory.HasCharpolyOn (M.map σ.toRingHom) U' (Q.map σ.toRingHom) := by
  obtain ⟨keeps, rfl⟩ := h
  have back (v : Fin r → E) : σ.symm ∘ σ ∘ v = v := funext fun i => σ.symm_apply_apply _
  refine ⟨fun v hv => (mem _).2 ?_, ?_⟩
  · rw [mulVecLin_apply, symm_comp_mulVec]
    exact keeps _ ((mem v).1 hv)
  let e : U' ≃+ U :=
    { toFun u := ⟨σ.symm ∘ u.val, (mem _).1 u.2⟩
      invFun u := ⟨σ ∘ u.val, (mem _).2 ((back u.val).symm ▸ u.2)⟩
      left_inv u := Subtype.ext (funext fun i => σ.apply_symm_apply _)
      right_inv u := Subtype.ext (back _)
      map_add' u v := Subtype.ext (funext fun i => map_add σ.symm _ _) }
  exact charpoly_semilinear σ e (fun c u => Subtype.ext (funext fun i => map_mul σ.symm _ _))
    fun u => Subtype.ext (symm_comp_mulVec σ M u.val)

theorem hasCharpolyOn_congr {M M' : Matrix (Fin r) (Fin r) E} {U : Submodule E (Fin r → E)} {Q : E[X]} (h : FontaineMazurTheory.HasCharpolyOn M U Q)
    (eq : ∀ v ∈ U, M' *ᵥ v = M *ᵥ v) : FontaineMazurTheory.HasCharpolyOn M' U Q := by
  obtain ⟨keeps, rfl⟩ := h
  refine ⟨fun v hv => ?_, congrArg _ (LinearMap.ext fun u => Subtype.ext (eq _ u.2))⟩
  rw [mulVecLin_apply, eq v hv]
  exact keeps v hv

theorem detOn_eq_prod [IsAlgClosed E] {M : Matrix (Fin r) (Fin r) E} {U : Submodule E (Fin r → E)} {Q : E[X]} (h : FontaineMazurTheory.HasCharpolyOn M U Q)
    {c : E} (ne : c ≠ 0) : WeilDeligneTheory.detOn (1 - c • M) U = (Q.roots.map fun α => 1 - α * c).prod := by
  obtain ⟨keeps, rfl⟩ := h
  have act (v : Fin r → E) : (1 - c • M).mulVecLin v = v - c • M.mulVecLin v := by
    rw [mulVecLin_apply, mulVecLin_apply, sub_mulVec, one_mulVec, smul_mulVec]
  have keeps' : ∀ v ∈ U, (1 - c • M).mulVecLin v ∈ U := fun v hv => by
    rw [act]
    exact U.sub_mem hv (U.smul_mem c (keeps v hv))
  have eq : (1 - c • M).mulVecLin.restrict keeps' = c • (algebraMap E (Module.End E U) c⁻¹ - M.mulVecLin.restrict keeps) := by
    refine LinearMap.ext fun u => Subtype.ext ((act u.val).trans ?_)
    show _ = c • (c⁻¹ • u.val - M.mulVecLin u.val)
    rw [smul_sub, smul_inv_smul₀ ne]
  rw [WeilDeligneTheory.detOn, dif_pos keeps', eq, LinearMap.det_smul, ← LinearMap.eval_charpoly,
    (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (LinearMap.charpoly_monic _),
    ← (M.mulVecLin.restrict keeps).charpoly_natDegree, ← IsAlgClosed.card_roots_eq_natDegree, ← Multiset.prod_replicate,
    ← Multiset.map_const', ← Multiset.prod_map_mul]
  exact congrArg _ (Multiset.map_congr rfl fun α _ => by rw [mul_sub, mul_inv_cancel₀ ne, mul_comm])

theorem exp_mulVec_eq_iff [CharZero E] {M : Matrix (Fin r) (Fin r) E} (nil : IsNilpotent M) {v : Fin r → E} :
    IsNilpotent.exp M *ᵥ v = v ↔ M *ᵥ v = 0 := by
  obtain ⟨Y, comm, eq⟩ := WeilDeligneTheory.exp_expand nil
  have c := comm M (Commute.refl M)
  have inj := mulVec_injective_iff_isUnit.2 (c.isNilpotent_mul_right nil).isUnit_one_add
  have eq' : IsNilpotent.exp M = 1 + (1 + M * Y) * M := eq.trans (by rw [add_mul, one_mul, mul_assoc M Y, ← c.eq, mul_assoc, add_assoc])
  rw [eq', add_mulVec, one_mulVec, add_eq_left, ← mulVec_mulVec]
  exact inj.eq_iff' (mulVec_zero _)

variable {k : CharactersWithLocalConditions.Fld} {P : Ideal CharactersWithLocalConditions.Zb}

theorem mem_invN {V : WeilDeligneTheory.WeilDeligneRep₂ k P E r} {v : Fin r → E} :
    v ∈ V.invN ↔ (∀ τ : WeilDeligneTheory.WW k P, (τ : CharactersWithLocalConditions.G) ∈ WeilDeligneTheory.LocalInertiaGroup k P → V.ρ τ *ᵥ v = v) ∧ V.N *ᵥ v = 0 := by
  simp only [WeilDeligneTheory.WeilDeligneRep₂.invN, WeilDeligneTheory.WeilDeligneRep₂.inv, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec,
    sub_eq_zero]

theorem mem_invN_map (σ : E ≃+* E') (V : WeilDeligneTheory.WeilDeligneRep₂ k P E r) (v : Fin r → E') : v ∈ (V.map σ.toRingHom).invN ↔ σ.symm ∘ v ∈ V.invN := by
  have inj : Function.Injective fun v : Fin r → E' => σ.symm ∘ v := σ.symm.injective.comp_left
  rw [mem_invN, mem_invN]
  refine and_congr (forall₂_congr fun τ _ => ?_) ?_
  · rw [← symm_comp_mulVec]
    exact inj.eq_iff.symm
  · rw [← symm_comp_mulVec]
    exact (inj.eq_iff' (funext fun i => map_zero σ.symm)).symm

end Linear

variable {ℓ r : ℕ} [Fact ℓ.Prime]

section Local

variable {x : WeilDeligneTheory.Pt} {R : CharactersWithLocalConditions.G → Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} {V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P (PadicAlgCl ℓ) r}

theorem mem_invN_iff_inertia_fixed (hV : WeilDeligneTheory.IsAttachedWeilDeligne x.k x.P R V) {v : Fin r → PadicAlgCl ℓ} : v ∈ V.invN ↔ ∀ τ ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P, R τ *ᵥ v = v := by
  obtain ⟨Φ, t, -, ⟨add, -, a, mem, ne⟩, h⟩ := hV
  have le := (WeilDeligneTheory.weil.le x).1
  have eq (τ) (hτ : τ ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P) : R τ *ᵥ v = V.ρ ⟨τ, le hτ⟩ *ᵥ IsNilpotent.exp (t τ • V.N) *ᵥ v := by
    rw [mulVec_mulVec, ← h 0 τ hτ ⟨τ, le hτ⟩ (by simp)]
  have fix (zero : V.N *ᵥ v = 0) (τ) : IsNilpotent.exp (t τ • V.N) *ᵥ v = v :=
    (exp_mulVec_eq_iff (V.nil.smul _)).2 (by rw [smul_mulVec, zero, smul_zero])
  rw [mem_invN]
  refine ⟨fun hv τ hτ => by rw [eq τ hτ, fix hv.2, hv.1 _ hτ], fun hv => ?_⟩
  have zero : V.N *ᵥ v = 0 := by
    obtain ⟨N, fd, one⟩ := V.smooth
    obtain ⟨m, pos, hm⟩ := WeilDeligneTheory.exists_pow_Gal N a
    have pow (n : ℕ) : t (a ^ (n + 1)) = ((n + 1 : ℕ) : PadicAlgCl ℓ) * t a := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, add _ (pow_mem mem _) _ mem, ih]; push_cast; ring
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have := hv _ (pow_mem mem (n + 1))
    rw [eq _ (pow_mem mem _), one _ (pow_mem mem _) hm, one_mulVec] at this
    have := (exp_mulVec_eq_iff (V.nil.smul _)).1 this
    rw [smul_mulVec, smul_eq_zero, pow] at this
    exact this.resolve_left (mul_ne_zero (Nat.cast_ne_zero.2 n.succ_ne_zero) ne)
  refine ⟨fun τ hτ => ?_, zero⟩
  have := eq τ hτ
  rw [fix zero, hv τ hτ] at this
  exact this.symm

theorem fr_mulVec (hV : WeilDeligneTheory.IsAttachedWeilDeligne x.k x.P R V) {v : Fin r → PadicAlgCl ℓ} (zero : V.N *ᵥ v = 0) : V.Fr *ᵥ v = R (WeilDeligneTheory.Phi x.k x.P) *ᵥ v := by
  obtain ⟨Φ, t, frob, -, h⟩ := hV
  obtain ⟨mem, deg, -⟩ := WeilDeligneTheory.weil.phi x
  have mem' : Φ⁻¹ ∈ x.W := Subgroup.subset_closure frob
  have inert : Φ⁻¹ * WeilDeligneTheory.Phi x.k x.P ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P := (WeilDeligneTheory.weil.ker x _ (mul_mem mem' mem)).1.1 (by
    rw [WeilDeligneTheory.weil.mul x _ mem' _ mem, deg, (WeilDeligneTheory.weil.ker x _ mem').2.2 frob, add_neg_cancel])
  have eq : R (WeilDeligneTheory.Phi x.k x.P) = _ := h 1 _ inert ⟨_, mem⟩ (by simp)
  have fix : IsNilpotent.exp (t (Φ⁻¹ * WeilDeligneTheory.Phi x.k x.P) • V.N) *ᵥ v = v :=
    (exp_mulVec_eq_iff (V.nil.smul _)).2 (by rw [smul_mulVec, zero, smul_zero])
  rw [eq, ← mulVec_mulVec, fix, WeilDeligneTheory.WeilDeligneRep₂.Fr, WeilDeligneTheory.subgroupExtendByZero₃, dif_pos mem]

theorem fr_map (σ : PadicAlgCl ℓ ≃+* ℂ) : (V.map σ.toRingHom).Fr = V.Fr.map σ.toRingHom := by
  have mem := (WeilDeligneTheory.weil.phi x).1
  rw [WeilDeligneTheory.WeilDeligneRep₂.Fr, WeilDeligneTheory.WeilDeligneRep₂.Fr, WeilDeligneTheory.subgroupExtendByZero₃, WeilDeligneTheory.subgroupExtendByZero₃, dif_pos mem, dif_pos mem]
  rfl

theorem isFrob_phi_inv (x : WeilDeligneTheory.Pt) : CharactersWithLocalConditions.IsFrob x.k x.P (WeilDeligneTheory.Phi x.k x.P)⁻¹ := by
  obtain ⟨mem, deg, -⟩ := WeilDeligneTheory.weil.phi x
  have add := WeilDeligneTheory.weil.mul x _ (inv_mem mem) _ mem
  rw [inv_mul_cancel, (WeilDeligneTheory.weil.ker x 1 (one_mem _)).1.2 (one_mem _), deg] at add
  exact (WeilDeligneTheory.weil.ker x _ (inv_mem mem)).2.1 (by omega)

end Local

theorem away : St_away := by
  intro F _ ℓ _ σ r R v V hV
  have : IsGalois F CharactersWithLocalConditions.Qb := .tower_top_of_isGalois ℚ F CharactersWithLocalConditions.Qb
  obtain ⟨Q, hQ⟩ := FontaineMazurTheory.Automorphy.Sharp.exists_hasFactors R
  refine ⟨Q v, fun 𝔓 max lies g frob => hQ v 𝔓 g max lies frob, fun s => ?_⟩
  have frob := isFrob_phi_inv (WeilDeligneTheory.ptV F v)
  obtain ⟨-, -, one, q⟩ := WeilDeligneTheory.weil.phi (WeilDeligneTheory.ptV F v)
  replace q : GaloisComparison.qq F (WeilDeligneTheory.ptV F v).P = Ideal.absNorm v.asIdeal := q
  obtain ⟨g, hg⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_restrict (F := F) frob.1
  have h := hQ v (WeilDeligneTheory.ptV F v).P g (WeilDeligneTheory.ptV F v).max ⟨(WeilDeligneTheory.ptV F v).ov.symm⟩ fun y => by
    have := frob.2 y
    rw [← hg] at this
    rw [← q]
    exact this
  have space : FontaineMazurTheory.fixedVectors R ((WeilDeligneTheory.ptV F v).P.inertia Gal(CharactersWithLocalConditions.Qb/F)) = V.invN := by
    ext u
    rw [mem_invN_iff_inertia_fixed (x := WeilDeligneTheory.ptV F v) hV]
    refine ⟨fun hu τ hτ => ?_, fun hu τ hτ => ?_⟩
    · obtain ⟨τ, rfl⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_restrict (F := F) hτ.2
      rw [ReciprocityAllWeights.LocalGlobalCompatibility.matrixOf_restrict]
      exact hu τ hτ.1
    · rw [← ReciprocityAllWeights.LocalGlobalCompatibility.matrixOf_restrict]
      exact hu _ ⟨hτ, ReciprocityAllWeights.LocalGlobalCompatibility.restrict_mem τ⟩
  have phi : WeilDeligneTheory.Phi (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P = g⁻¹.restrictScalars ℚ := (inv_inv _).symm.trans (congrArg _ hg.symm)
  rw [space] at h
  replace h : FontaineMazurTheory.HasCharpolyOn V.Fr V.invN (Q v) := hasCharpolyOn_congr h fun u hu => by
    rw [fr_mulVec (x := WeilDeligneTheory.ptV F v) hV (mem_invN.1 hu).2, phi, ReciprocityAllWeights.LocalGlobalCompatibility.matrixOf_restrict]
  rw [WeilDeligneTheory.WeilDeligneRep₂.InverseLFactor₂, fr_map (x := WeilDeligneTheory.ptV F v), ← q]
  refine detOn_eq_prod (hasCharpolyOn_map σ h (mem_invN_map σ V)) fun zero => ?_
  exact (zero_lt_one.trans one).ne' (Nat.cast_eq_zero.1 (Complex.cpow_eq_zero_iff _ _ |>.1 zero).1)

end MainClauses.ArithmeticGeometry.Factor
