import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.FiltrationComponents

set_option autoImplicit false

noncomputable section

open TensorProduct Matrix PadicHodge PadicHodge.G
open scoped Classical

namespace MainClauses.ArithmeticGeometry.Ring

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

open FiltrationComponents

namespace DeRhamFiltrationJumps

def Adapted (a : Fin n → ℤ) (V : Matrix (Fin n) (Fin n) (BdR p)) : Prop :=
  ∀ i v, (∀ k, (V *ᵥ v) k ∈ deRhamFiltration p i) ↔ ∀ l, v l ∈ deRhamFiltration p (i - a l)

variable {a : Fin n → ℤ}

theorem plus_mulVec (M : Matrix (Fin n) (Fin n) (BdRPlus p)) {i v} (h : ∀ k, v k ∈ deRhamFiltration p i) (k) :
    (M.map (W.dD p) *ᵥ v) k ∈ deRhamFiltration p i := sum_mem (t := Finset.univ) fun l _ => zero_mul_mem (d_mem (M k l)) (h l)

theorem Adapted.mul {V} (h : Adapted a V) (M : GL (Fin n) (BdRPlus p)) : Adapted a (M.val.map (W.dD p) * V) := fun i v => by
  rw [← h, ← mulVec_mulVec]
  refine ⟨fun k => ?_, plus_mulVec _⟩
  have := plus_mulVec M⁻¹.val k
  rwa [mulVec_mulVec, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec] at this

theorem adapted_diagonal : Adapted a (diagonal fun l => (W.tU p ^ a l).val) := fun i v =>
  forall_congr' fun k => by rw [mulVec_diagonal, t_mul_iff]

theorem Adapted.act (h1 : ∀ x : BdR p, σD 1 x = x) {V} (h : Adapted a V) (g : Γ p) : Adapted a (V.map (σD g)) := fun i v => by
  have k : ∀ j x, σD g x ∈ deRhamFiltration p j ↔ x ∈ deRhamFiltration p j := fun j x =>
    ⟨fun h => by simpa only [← W.sD_mul, inv_mul_cancel, h1] using act_mem g⁻¹ h, act_mem g⟩
  obtain ⟨w, rfl⟩ : ∃ w, v = σD g ∘ w :=
    ⟨σD g⁻¹ ∘ v, funext fun l => by simp only [Function.comp_apply, ← W.sD_mul, mul_inv_cancel, h1]⟩
  rw [← comp_mulVec]
  simp only [Function.comp_apply, k]
  exact h i w

variable {K : PadicCoeffField p} {ρ : Γ p → GL (Fin n) (Qp p)} {τ : Γ p}

theorem exists_basis (b : Base p) (h : IsRep K ρ) (d : HasBasis σD K ρ) (τ : Γ p) :
    ∃ (V : GL (Fin n) (Qp p ⊗[ℤ_[p]] BdR p)) (a : Fin n → ℤ),
      (∀ g ∈ K.fixingSubgroup, (ρ g).val.map (algebraMap _ _) * V.val.map (coeffTensorMap (Qp p) (σD g)) = V.val) ∧
      (∀ δ, δ * τ ∈ K.fixingSubgroup → Adapted a (V.val.map (W.nz (W.fZ p) δ))) ∧
      ∀ h', HasHT K.fixingSubgroup ρ τ h' ↔ h' = Finset.univ.val.map a := by
  obtain ⟨V, hV⟩ := d
  have r := (b.words.rep n K ρ).2 h
  obtain ⟨γ, M, a, e, hb⟩ := W.deRham_exists_diagonal_tU_pow_form r V (fun g hg => (b.words.act_eq _ _ _ _ _ _).trans (hV g hg)) τ
  let j : Qp p →+* Qp p ⊗[ℤ_[p]] BdR p := (algebraMap _ _).comp (τ : Qp p →+* Qp p)
  have i : ∀ g ∈ K.fixingSubgroup, (ρ g).val.map (algebraMap _ _) * (V.val * γ.val.map j).map (coeffTensorMap (Qp p) (σD g)) =
      V.val * γ.val.map j := fun g hg => by
    rw [Matrix.map_mul, ← mul_assoc, hV g hg]
    congr 1
    ext k l
    exact (coeffTensorMap (Qp p) (σD g)).commutes (τ (γ.val k l))
  refine ⟨V * GeneralLinearGroup.map j γ, a, i, fun δ hδ => ?_,
    fun h' => ⟨fun k => W.hasHodgeTateWeights_unique k (hb.has r), fun k => k ▸ hb.has r⟩⟩
  have e' : (V.val * γ.val.map j).map (W.nz (W.fZ p) τ⁻¹) = M.val.map (W.dD p) * diagonal fun l => (W.tU p ^ a l).val := by
    rw [Matrix.map_mul, ← e]
    congr 1
    ext k l
    exact (W.nz_alg (W.fZ p) τ⁻¹ (τ (γ.val k l))).trans (congrArg (W.fZ p) (τ.symm_apply_apply _))
  have := ((adapted_diagonal (a := a).mul M).act b.laws.action_deRham.1 (δ * τ)).mul
    (GeneralLinearGroup.map ((fD p).comp (δ : Qp p →+* Qp p)) (ρ (δ * τ)))
  rw [← e'] at this
  change Adapted a ((V.val * γ.val.map j).map _)
  rw [← i _ hδ, Matrix.map_mul]
  convert this using 2
  · ext k l
    exact W.nz_alg (W.fZ p) δ ((ρ (δ * τ)).val k l)
  · ext k l
    have := nz_cmap_equivariant (δ * τ) τ⁻¹ ((V.val * γ.val.map j) k l)
    rwa [mul_inv_cancel_right] at this

theorem nz_smul (δ : Γ p) (c : Qp p) (x) : W.nz (W.fZ p) δ (c • x) = W.fZ p (δ c) * W.nz (W.fZ p) δ x := by
  rw [Algebra.smul_def, map_mul, W.nz_alg]

theorem nz_one (δ : Γ p) (c) : W.nz (W.fZ p) δ (1 ⊗ₜ c) = c := by rw [W.nz_tmul, map_one, map_one, one_mul]

theorem exists_idem (hK : FiniteDimensional ℚ_[p] K) (τ : Γ p) : ∃ e : Qp p ⊗[ℤ_[p]] BdR p,
    ∀ δ, W.nz (W.fZ p) δ e = if δ * τ ∈ K.fixingSubgroup then 1 else 0 := by
  refine (W.nz_spec _).2.2 _ (K.fixingSubgroup.comap (MulAut.conj τ⁻¹).toMonoidHom)
    (K.fixingSubgroup_isOpen.preimage (f := fun u => τ⁻¹ * u * τ⁻¹⁻¹) (by fun_prop)) fun u hu δ => ?_
  rw [show δ * u * τ = δ * τ * (τ⁻¹ * u * τ⁻¹⁻¹) by group]
  simp only [mul_mem_cancel_right (show τ⁻¹ * u * τ⁻¹⁻¹ ∈ K.fixingSubgroup from hu)]

theorem mem_dRPart {d} : d ∈ deRhamEmbeddingPart K ρ τ ↔
    d ∈ FontaineDdR K ρ ∧ ∀ δ, δ * τ ∉ K.fixingSubgroup → ∀ k, W.nz (W.fZ p) δ (d k) = 0 := by
  refine and_congr_right' ⟨fun h δ hδ k => ?_, fun h => Submodule.subset_span fun a ha => funext fun k =>
    (W.nz_spec (W.fZ p)).1 _ _ fun δ => ?_⟩
  · induction h using Submodule.span_induction with
    | mem x hx =>
      simp only [IntermediateField.mem_fixingSubgroup_iff, not_forall] at hδ
      obtain ⟨a, ha, ne⟩ := hδ
      have := congrArg (W.nz (W.fZ p) δ) (congrFun (hx a ha) k)
      rw [Pi.smul_apply, Pi.smul_apply, nz_smul, smul_eq_mul, map_mul, nz_one, eq_comm, ← sub_eq_zero, ← sub_mul, ← map_sub] at this
      exact ((sub_ne_zero.2 ne).isUnit.map (W.fZ p)).mul_right_eq_zero.1 this
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [Pi.add_apply, map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [Pi.smul_apply, nz_smul, hx, mul_zero]
  · rw [Pi.smul_apply, Pi.smul_apply, nz_smul, smul_eq_mul, map_mul, nz_one]
    by_cases hδ : δ * τ ∈ K.fixingSubgroup
    · rw [← AlgEquiv.mul_apply, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hδ a ha]
    · rw [h δ hδ, mul_zero, mul_zero]

theorem nz_mulVec {δ : Γ p} (V : Matrix (Fin n) (Fin n) (Qp p ⊗[ℤ_[p]] BdR p)) {u} (h : ∀ k, W.nz (W.fZ p) δ (u k) = 0) (k) :
    W.nz (W.fZ p) δ ((V *ᵥ u) k) = 0 := by simp [mulVec, dotProduct, h]

section
variable {e : Qp p ⊗[ℤ_[p]] BdR p} (he : ∀ δ, W.nz (W.fZ p) δ e = if δ * τ ∈ K.fixingSubgroup then 1 else 0)
  {V : GL (Fin n) (Qp p ⊗[ℤ_[p]] BdR p)}
  (hV : ∀ g ∈ K.fixingSubgroup, (ρ g).val.map (algebraMap _ _) * V.val.map (coeffTensorMap (Qp p) (σD g)) = V.val)
  (ha : ∀ δ, δ * τ ∈ K.fixingSubgroup → Adapted a (V.val.map (W.nz (W.fZ p) δ)))

variable (e V) in
def part : (Fin n → Qp p) →ₗ[Qp p] Fin n → Qp p ⊗[ℤ_[p]] BdR p :=
  V.val.mulVecLin.restrictScalars _ ∘ₗ (LinearMap.toSpanSingleton (Qp p) _ e).compLeft _

theorem part_apply (y) : part e V y = V.val *ᵥ fun l => y l • e := rfl

include he

theorem nz_idem (c : Qp p) : W.nz (W.fZ p) τ⁻¹ (c • e) = W.fZ p (τ⁻¹ c) := by
  rw [nz_smul, he, inv_mul_cancel, ite_eq_left (one_mem _), mul_one]

theorem part_injective : Function.Injective (part e V) := fun y z h => funext fun l => by
  have := congrArg (W.nz (W.fZ p) τ⁻¹) (congrFun (mulVec_injective_of_isUnit V.isUnit h) l)
  change W.nz _ _ (y l • e) = W.nz _ _ (z l • e) at this
  rw [nz_idem he, nz_idem he] at this
  exact τ⁻¹.injective ((W.fZ p).toRingHom.injective this)

theorem act_idem {g} (hg : g ∈ K.fixingSubgroup) : coeffTensorMap (Qp p) (σD g) e = e := (W.nz_spec (W.fZ p)).1 _ _ fun δ => by
  have := nz_cmap_equivariant g (g⁻¹ * δ) e
  rw [mul_inv_cancel_left] at this
  rw [this, he, he, mul_assoc, apply_ite (σD g), map_one, map_zero]
  simp only [mul_mem_cancel_left (inv_mem hg)]

include hV in
theorem range_part (c : Constants p) (hK : FiniteDimensional ℚ_[p] K) : LinearMap.range (part e V) = deRhamEmbeddingPart K ρ τ := by
  ext d
  rw [mem_dRPart]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(mulVec_mem_D hV).2 fun g hg l => (map_smul _ _ _).trans (congrArg _ (act_idem he hg)),
      fun δ hδ => nz_mulVec _ fun k => (nz_smul _ _ _).trans (by rw [he, ite_eq_right hδ, mul_zero])⟩
  · rintro ⟨h1, h2⟩
    rw [← mulVec_inv V d, mulVec_mem_D hV] at h1
    have : ∀ l, ∃ y, ∀ δ, δ * τ ∈ K.fixingSubgroup → W.nz (W.fZ p) δ ((V⁻¹.val *ᵥ d) l) = W.fZ p (δ y) := fun l =>
      inv_induction c hK (P := fun x => ∃ y, ∀ δ, δ * τ ∈ K.fixingSubgroup → W.nz (W.fZ p) δ x = W.fZ p (δ y)) ⟨0, by simp⟩
        (fun b a ha => ⟨b * τ a, fun δ hδ => by
          rw [W.nz_tmul, map_mul, map_mul, ← AlgEquiv.mul_apply, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hδ a ha]⟩)
        (fun _ _ ⟨x, hx⟩ ⟨y, hy⟩ => ⟨x + y, fun δ hδ => by simp only [map_add, hx δ hδ, hy δ hδ]⟩) fun g hg => h1 g hg l
    choose y hy using this
    refine ⟨y, (congrArg (V.val *ᵥ ·) (funext fun l => (W.nz_spec (W.fZ p)).1 _ _ fun δ => (nz_smul _ _ _).trans ?_)).trans
      (mulVec_inv V d)⟩
    rw [he]
    split_ifs with hδ
    · rw [mul_one, hy l δ hδ]; rfl
    · rw [mul_zero, nz_mulVec _ (h2 δ hδ)]

include ha

theorem comap_part (i : ℤ) : (DeRhamFiltrationTensor p _ n i).comap (part e V) = Pi.spanSubset _ {l | i ≤ a l} := by
  ext y
  rw [Submodule.mem_comap, mem_Fil_iff, Pi.mem_spanSubset_iff, part_apply]
  refine ⟨fun h l hl => ?_, fun h δ => ?_⟩
  · have := (ha τ⁻¹ (by simp) i (W.nz (W.fZ p) τ⁻¹ ∘ fun l => y l • e)).1 (by rw [← comp_mulVec]; exact h τ⁻¹) l
    rw [Function.comp_apply, nz_idem he, f_mem_iff] at this
    exact (map_eq_zero τ⁻¹).1 (this (sub_pos.2 (not_le.1 hl)))
  · by_cases hδ : δ * τ ∈ K.fixingSubgroup
    · have := (ha δ hδ i (W.nz (W.fZ p) δ ∘ fun l => y l • e)).2 fun l => by
        rw [Function.comp_apply, nz_smul, he, ite_eq_left hδ, mul_one, f_mem_iff]
        exact fun hl => by rw [h l (not_le.2 (sub_pos.1 hl)), map_zero]
      rwa [← comp_mulVec] at this
    · intro k
      rw [nz_mulVec _ fun l => by rw [nz_smul, he, ite_eq_right hδ, mul_zero]]
      exact zero_mem _

theorem coord_mem {i x} (hx : x ∈ DeRhamFiltrationTensor p _ n i) (l) : e * (V⁻¹.val *ᵥ x) l ∈ (deRhamFiltration p (i - a l)).baseChange (Qp p) :=
  mem_baseChange_iff.2 fun δ => by
    rw [map_mul, he]
    split_ifs with hδ
    · rw [one_mul]
      refine (ha δ hδ i (W.nz (W.fZ p) δ ∘ (V⁻¹.val *ᵥ x))).1 ?_ l
      rw [← comp_mulVec, mulVec_inv]
      exact mem_Fil_iff.1 hx δ
    · rw [zero_mul]
      exact zero_mem _

end

theorem count_eq (i : ℤ) : {l | i ≤ a l}.ncard - {l | i + 1 ≤ a l}.ncard = (Finset.univ.val.map a).count i := by
  rw [← Set.ncard_sdiff (s := {l | i + 1 ≤ a l}) (t := {l | i ≤ a l}) (fun l (h : i + 1 ≤ a l) => (show i ≤ a l by omega)), Multiset.count_map, ← Finset.filter_val,
    ← Finset.card_def, ← Set.ncard_coe_finset]
  congr 1
  ext l
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
  omega

theorem smul_mem_Fil {i j : ℤ} {c} (hc : c ∈ deRhamFiltration p (i - j)) {d} (hd : d ∈ DeRhamFiltrationTensor p (Qp p) n j) :
    ((1 : Qp p) ⊗ₜ[ℤ_[p]] c) • d ∈ DeRhamFiltrationTensor p (Qp p) n i := mem_Fil_iff.2 fun δ k => by
  rw [Pi.smul_apply, smul_eq_mul, map_mul, nz_one]
  simpa using fil_mul hc (mem_Fil_iff.1 hd δ k)

theorem filtration_of (b : Base p) (h : IsRep K ρ) (d : HasBasis σD K ρ) : Filtration K ρ where
  weights τ := by
    obtain ⟨V, a, hV, ha, hT⟩ := exists_basis b h d τ
    obtain ⟨e, he⟩ := exists_idem h.finite τ
    have k : ∀ i, Module.finrank (Qp p) ↥(deRhamEmbeddingPart K ρ τ ⊓ DeRhamFiltrationTensor p _ n i) = {l | i ≤ a l}.ncard := fun i => by
      rw [← range_part he hV b.const h.finite, ← Submodule.map_comap_eq, comap_part he ha,
        ← (Submodule.equivMapOfInjective _ (part_injective he) _).finrank_eq, Pi.dim_spanSubset]
    refine ⟨_, by simp, ?_, fun i => by rw [gradedPieceDim, k, k, count_eq], hT⟩
    rw [← range_part he hV b.const h.finite, LinearMap.finrank_range_of_inj (part_injective he), Module.finrank_fin_fun]
  strict i := by
    refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
    · have := h.finite
      have := K.fixingSubgroup.quotient_finite_of_isOpen K.fixingSubgroup_isOpen
      have := Fintype.ofFinite (Γ p ⧸ K.fixingSubgroup)
      choose e he using exists_idem h.finite
      have s : ∑ q : Γ p ⧸ K.fixingSubgroup, e q.out = 1 := (W.nz_spec (W.fZ p)).1 _ _ fun δ => by
        have : ∀ q : Γ p ⧸ K.fixingSubgroup, δ * q.out ∈ K.fixingSubgroup ↔ (δ⁻¹ : Γ p) = q := fun q => by
          conv_rhs => rw [← q.out_eq', QuotientGroup.eq, inv_inv]
        simp only [map_sum, he, this, map_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [← one_smul (Qp p ⊗[ℤ_[p]] BdR p) x, ← s, Finset.sum_smul]
      refine sum_mem fun q _ => ?_
      obtain ⟨V, a, hV, ha, -⟩ := exists_basis b h d q.out
      have e2 : e q.out * e q.out = e q.out := (W.nz_spec (W.fZ p)).1 _ _ fun δ => by
        rw [map_mul, he]; split_ifs <;> simp
      have : e q.out • x = ∑ l, (e q.out * (V⁻¹.val *ᵥ x) l) • part (e q.out) V (Pi.single l 1) := by
        simp only [part_apply, ← mulVec_smul, ← mulVec_sum]
        conv_lhs => rw [← mulVec_inv V x, ← mulVec_smul]
        congr 1
        ext l
        simp [Pi.single_apply, mul_right_comm _ _ (e q.out), e2]
      rw [this]
      refine sum_mem fun l _ => ?_
      have m : part (e q.out) V (Pi.single l 1) ∈ FontaineDdR K ρ ⊓ DeRhamFiltrationTensor p _ n (a l) :=
        ⟨((range_part (he _) hV b.const h.finite).le ⟨_, rfl⟩).1, (comap_part (he _) ha _).ge
          (Pi.mem_spanSubset_iff.2 fun k hk => Pi.single_eq_of_ne (by rintro rfl; exact hk (le_refl (a k))) _)⟩
      refine mem_baseChange_induction (P := fun z => z • part (e q.out) V (Pi.single l 1) ∈ Submodule.span _ _) (fun r c hc => ?_)
        (fun _ _ hx hy => ?_) (coord_mem (he _) ha hx l)
      · rw [← mul_one r, ← smul_eq_mul, ← smul_tmul', smul_assoc]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, c, hc, _, m, rfl⟩)
      · rw [add_smul]; exact add_mem hx hy
    · rintro _ ⟨j, c, hc, d, hd, rfl⟩
      exact smul_mem_Fil hc hd.2

end DeRhamFiltrationJumps

theorem filtration (b : Base p) (s : St_basis p) (K : PadicCoeffField p) (ρ : Γ p → GL (Fin n) (Qp p)) (h : IsRep K ρ)
    (_a : Admissibility K ρ) (d : IsDeRham K ρ) : Filtration K ρ :=
  DeRhamFiltrationJumps.filtration_of b h ((s n K ρ h).2.2.1 d)

end MainClauses.ArithmeticGeometry.Ring
