import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.AdmissibilityInvariants
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline

set_option autoImplicit false

noncomputable section

open TensorProduct Matrix PadicHodge

namespace MainClauses.ArithmeticGeometry.Ring

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

namespace Admissible

theorem continuous_orbit (a : ℂ_[p]) : Continuous fun g : Γ p => σC g a := by
  refine Metric.continuous_iff'.2 fun s ε pos => ?_
  obtain ⟨U, op, near⟩ := C_cont a pos
  have : ∀ᶠ g in nhds s, s⁻¹ * g ∈ U := (op.preimage (continuous_const_mul s⁻¹)).mem_nhds (by simpa using U.one_mem)
  refine this.mono fun g hg => ?_
  have := near _ hg
  rwa [← norm_σC s, map_sub, ← σC_mul, mul_inv_cancel_left, ← dist_eq_norm] at this

variable {K L : PadicCoeffField p} {ρ : Γ p → GL (Fin n) (Qp p)} (b : Base p) (d : DeRhamAdmissibility p) (m : St_monodromy p) (h : IsRep K ρ)

theorem exists_finite_mem_Dst_of_mem_Dpst (fin : FiniteDimensional ℚ_[p] K) {x} (hx : x ∈ FontaineDpst K ρ) : ∃ L, K ≤ L ∧ FiniteDimensional ℚ_[p] L ∧ x ∈ FontaineDst L ρ := by
  let U : Submodule (Qp p) (Fin n → Qp p ⊗[ℤ_[p]] Bst p) :=
    { carrier := {x | ∃ L, K ≤ L ∧ FiniteDimensional ℚ_[p] L ∧ x ∈ FontaineDst L ρ}
      zero_mem' := ⟨K, le_rfl, fin, zero_mem _⟩
      add_mem' := by
        rintro x y ⟨L, le, _, hx⟩ ⟨L', -, _, hy⟩
        exact ⟨L ⊔ L', le.trans le_sup_left, inferInstance, add_mem (D_mono le_sup_left hx) (D_mono le_sup_right hy)⟩
      smul_mem' := fun c _ ⟨L, le, fin, hx⟩ => ⟨L, le, fin, Submodule.smul_mem _ c hx⟩ }
  exact (iSup_le fun L => iSup₂_le fun le fin x hx => ⟨L, le, fin, hx⟩ : FontaineDpst K ρ ≤ U) hx

theorem span_map_semistableToDeRham_eq_top {M : Submodule (Qp p) (Fin n → Qp p ⊗[ℤ_[p]] Bst p)} (span : Submodule.span (Qp p ⊗[ℤ_[p]] Bst p) M.carrier = ⊤) :
    Submodule.span (Qp p ⊗[ℤ_[p]] BdR p) (M.map (semistableToDeRham p _ n)).carrier = ⊤ :=
  span_top (coeffTensorMap (Qp p) (semistableRingToDeRhamRing p)).toRingHom (fun v hv => ⟨v, hv, rfl⟩) span

include b

theorem continuous_character {x : BdR p} (ne : x ≠ 0) {c : Γ p → Qp p} {H : Set (Γ p)} (hc : ∀ g ∈ H, W.fZ p (c g) * σD g x = x) :
    ContinuousOn c H := by
  obtain ⟨_, -, -, onto, ker, -, t⟩ := b.laws.deRham
  rw [← W.dD_injective (W.tUnit_bdR_val.symm.trans t)] at ker
  have irr : Irreducible (W.tD p) := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2
    ((IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ onto)).symm.trans ker)
  obtain ⟨k, y, e⟩ := W.D_rep x
  have : y ≠ 0 := by
    rintro rfl
    exact ne (((W.tU p).isUnit.pow k).mul_right_eq_zero.1 (e.symm.trans (map_zero _)))
  obtain ⟨j, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible this irr
  rw [W.tUnit_bdR_val] at e
  have eps : Continuous (G.eC (p := p)) :=
    ((UniformSpace.Completion.continuous_coe (Qp p)).comp (W.cont_eps (p := p) 1)).congr fun g => (G.coe_epsL_zpow_eq_eC_zpow g 1).trans (zpow_one _)
  have nz (g : Γ p) : σC g (thD p u) * G.eC g ^ j ≠ 0 :=
    mul_ne_zero ((u.isUnit.map _).map _).ne_zero (pow_ne_zero _ (G.cyclotomicCharacter_padicComplex_ne_zero g))
  have cont : Continuous fun g : Γ p => G.eC g ^ k * thD p u / (σC g (thD p u) * G.eC g ^ j) :=
    ((eps.pow k).mul continuous_const).div ((continuous_orbit (thD p u)).mul (eps.pow j)) nz
  refine (UniformSpace.Completion.coe_isometry (α := Qp p)).isEmbedding.isInducing.continuousOn_iff.2
    (cont.continuousOn.congr fun g hg => ?_)
  obtain ⟨z, hz, hz'⟩ : ∃ z, σDp g (W.tD p) = z * W.tD p ∧ thD p z = G.eC g := ⟨_, W.galois_tBdRPlus g, G.thetaBdR_algClosureToBdRPlus _⟩
  have e' := congrArg (σD g) e
  rw [W.sD_d, map_mul (σD g), map_pow (σD g), W.sD_d, map_mul, map_pow, hz] at e'
  have key : G.fD p (c g) * (σDp g u * z ^ j) = z ^ k * u := by
    refine mul_right_cancel₀ (pow_ne_zero j irr.ne_zero) (W.dD_injective ?_)
    have k1 : W.dD p (G.fD p (c g)) * σD g x = x := hc g hg
    simp only [map_mul, map_pow, mul_pow] at e e' ⊢
    linear_combination W.dD p (G.fD p (c g)) * e' + W.dD p z ^ k * W.dD p (W.tD p) ^ k * k1 - W.dD p z ^ k * e
  have key := congrArg (thD p) key
  simp only [map_mul, map_pow, G.thetaBdR_algClosureToBdRPlus, G.thetaBdR_galois, hz'] at key
  exact eq_div_of_mul_eq (nz g) key

include h

theorem descent (le : K ≤ L) (fin : FiniteDimensional ℚ_[p] L) (hb : HasBasis σD L ρ) : HasBasis σD K ρ :=
  ((b.words.adm n K ρ).2.2.1 (((local_admissibility_laws p).desc n _ _ ρ (IntermediateField.fixingSubgroup_le le) ((b.words.rep n K ρ).2 h)).1
    ((b.words.adm n L ρ).2.2.2 ⟨IsRep.res h le fin, hb⟩))).2

include m in
theorem basis_in {M} (le : M ≤ FontaineDst K ρ) (span : Submodule.span (Qp p ⊗[ℤ_[p]] BdR p) (M.map (semistableToDeRham p _ n)).carrier = ⊤) :
    ∃ Y : GL (Fin n) (Qp p ⊗[ℤ_[p]] Bst p), ∀ j, (fun l => Y.val l j) ∈ M := by
  obtain ⟨_, ⟨X, rfl⟩, hX⟩ := exists_isUnit_matrix_of_span_deRham b _ span
  choose v hv e using hX
  obtain ⟨L, le', fin, -, hb⟩ := m n K ρ h (basis_iff.2 ⟨X, fun j => e j ▸ semistableToDeRham_mem_deRhamModule b (le (hv j))⟩)
  obtain ⟨V, hV⟩ := basis_iff.1 hb
  let Y : Matrix (Fin n) (Fin n) _ := .of fun l j => v j l
  have eY : (coeffTensorMap (Qp p) (semistableRingToDeRhamRing p)).mapMatrix Y = X.val := Matrix.ext fun l j => congrFun (e j) l
  have unit : IsUnit (V⁻¹.val * Y).det := by
    refine unit_of_integral (coeffTensorMap (Qp p) (semistableRingToDeRhamRing p)) (W.coeffTensorMap_injective b.inj) (W.inv_int L.fixingSubgroup_isOpen _ fun g hg => ?_) ?_
    · rw [b.words.inducedMapEq]
      refine (square (F := (semistableRingToDeRhamRing p).toLinearMap) (b.laws.toDeRham_act g) _).symm.trans (congrArg (coeffTensorMap (Qp p) (semistableRingToDeRhamRing p)) ?_)
      rw [AlgHom.map_det]
      exact congrArg det (Matrix.ext fun i j => coord_fixed V hV (D_mono le' (le (hv j))) i g hg)
    · rw [AlgHom.map_det, map_mul, eY, ← isUnit_iff_isUnit_det]
      exact (V⁻¹.isUnit.map _).mul X.isUnit
  rw [det_mul] at unit
  obtain ⟨U, eU⟩ := (isUnit_iff_isUnit_det Y).2 (isUnit_of_mul_isUnit_right unit)
  exact ⟨U, fun j => by rw [eU]; exact hv j⟩

include d

theorem finite_st : FiniteDimensional (Qp p) (FontaineDst K ρ) :=
  have := (d n K ρ h).1
  .of_injective ((semistableToDeRham p _ n).restrict fun _ => semistableToDeRham_mem_deRhamModule b) fun _ _ e => Subtype.ext (onPeriods_inj b.inj (congrArg Subtype.val e))

theorem st_dim : Module.finrank (Qp p) (FontaineDst K ρ) ≤ n * Module.finrank ℚ_[p] (unramifiedPart K) ∧
    (IsSemistable K ρ ↔ IsDeRham K ρ ∧ scalarExtensionInDeRham K (FontaineDst K ρ) = FontaineDdR K ρ) := by
  have := h.finite
  have := finite_st b d h
  obtain ⟨_, le, -⟩ := d n K ρ h
  have e := finrank_scalarExtensionInDeRham b (subobject b (K := K) (ρ := ρ))
  have le' := Submodule.finrank_mono (overK_le b (K := K) (ρ := ρ))
  have : FiniteDimensional ℚ_[p] (unramifiedPart K) := .of_injective
    (IntermediateField.inclusion (inf_le_left : unramifiedPart K ≤ K)).toLinearMap (RingHom.injective _)
  have pos : 0 < Module.finrank ℚ_[p] K := Module.finrank_pos
  have pos' : 0 < Module.finrank ℚ_[p] (unramifiedPart K) := Module.finrank_pos
  refine ⟨Nat.le_of_mul_le_mul_right ?_ pos, fun s => ?_, fun ⟨r, s⟩ => Nat.eq_of_mul_eq_mul_right pos ?_⟩
  · rw [← e, mul_right_comm]
    exact Nat.mul_le_mul_right _ (le'.trans le)
  · rw [s, mul_right_comm] at e
    have e := Nat.eq_of_mul_eq_mul_right pos' e
    exact ⟨le_antisymm le (e ▸ le'), Submodule.eq_of_le_of_finrank_le (overK_le b) (e ▸ le)⟩
  · rw [← e, s, r, mul_right_comm]

theorem cris_dim : IsCrystalline K ρ ↔ IsSemistable K ρ ∧ FontaineDst K ρ ≤ LinearMap.ker (mono p _ n) := by
  have := finite_st b d h
  have e := (Submodule.equivMapOfInjective _ (onPeriods_inj b.laws.mono_exact.1) (Dcris K ρ)).finrank_eq
  rw [cris_eq b] at e
  have le := (st_dim b d h).1
  refine ⟨fun s => ?_, fun ⟨s, r⟩ => ?_⟩
  · have e := e.symm.trans s
    have k := Submodule.eq_of_le_of_finrank_le inf_le_left (e ▸ le)
    exact ⟨by rwa [k] at e, inf_eq_left.1 k⟩
  · rw [inf_eq_left.2 r] at e
    exact e.trans s

theorem st_of_basis (hb : HasBasis σS K ρ) : IsSemistable K ρ :=
  have := h.finite
  (st_dim b d h).2.2 ⟨(d n K ρ h).2.2.1.2 (basis_map _ b.laws.toDeRham_act hb), scalarExtensionInDeRham_eq_deRhamModule b hb⟩

theorem cris_of_basis (hb : HasBasis σB K ρ) : IsCrystalline K ρ := by
  have := h.finite
  refine (cris_dim b d h).2 ⟨st_of_basis b d h (basis_map _ cris_act hb), fun x hx => ?_⟩
  obtain ⟨Y, k⟩ := basis_iff.1 hb
  let Y' : GL (Fin n) _ := Units.map (coeffTensorMap (Qp p) (crisToSt p)).mapMatrix.toRingHom.toMonoidHom Y
  rw [expand Y' x]
  refine sum_mem fun j _ => funext fun l => (ker_mono b _).2 ?_
  obtain ⟨y, e⟩ := fixed_cris b (coord_fixed Y' (fun j => map_D (F := (crisToSt p).toLinearMap) cris_act (k j)) hx j)
  exact ⟨y * Y.val l j, by rw [map_mul, e]; rfl⟩

include m

theorem basis_of_st (s : IsSemistable K ρ) : HasBasis σS K ρ := by
  obtain ⟨r, e⟩ := (st_dim b d h).2.1 s
  refine basis_iff.2 (basis_in b m h le_rfl (top_unique (((d n K ρ h).2.2.2.1 r).ge.trans (Submodule.span_le.2 ?_))))
  rw [← e]
  refine (Submodule.span_le (p := (Submodule.span (Qp p ⊗[ℤ_[p]] BdR p) _).restrictScalars (Qp p))).2 ?_
  rintro _ ⟨a, -, x, hx, rfl⟩
  exact Submodule.smul_mem (Submodule.span (Qp p ⊗[ℤ_[p]] BdR p) _) _ (Submodule.subset_span ⟨x, hx, rfl⟩)

omit d in
theorem basis_of_span (s : Submodule.span (Qp p ⊗[ℤ_[p]] Bst p) (FontaineDst K ρ ⊓ LinearMap.ker (mono p _ n)).carrier = ⊤) :
    HasBasis σB K ρ := by
  obtain ⟨Y, k⟩ := basis_in b m h inf_le_left (span_map_semistableToDeRham_eq_top s)
  rw [← cris_eq b] at k
  let r : Bst p →ₐ[ℤ_[p]] Bcris p := (Polynomial.aeval (0 : Bcris p)).restrictScalars _
  have back (x) : coeffTensorMap (Qp p) r (coeffTensorMap (Qp p) (crisToSt p) x) = x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a x => exact congrArg (fun z => a ⊗ₜ[ℤ_[p]] z) ((Polynomial.aeval (0 : Bcris p)).commutes x)
    | add x y a c => simp only [map_add, a, c]
  refine basis_iff.2 ⟨Units.map (coeffTensorMap (Qp p) r).mapMatrix.toRingHom.toMonoidHom Y, fun j => ?_⟩
  obtain ⟨x, hx, e⟩ := k j
  rwa [show x = fun l => coeffTensorMap (Qp p) r (Y.val l j) from funext fun l => (back _).symm.trans (congrArg _ (congrFun e l))] at hx

theorem basis_of_cris (s : IsCrystalline K ρ) : HasBasis σB K ρ := by
  obtain ⟨s, r⟩ := (cris_dim b d h).1 s
  exact basis_of_span b m h (by rw [inf_eq_left.2 r]; exact span_of_basis (basis_of_st b d m h s))

end Admissible

open Admissible

variable (b : Base p) (d : DeRhamAdmissibility p) (m : St_monodromy p)
include b d m

theorem basis : St_basis p := fun n K ρ h =>
  ⟨⟨basis_of_cris b d m h, cris_of_basis b d h⟩, ⟨basis_of_st b d m h, st_of_basis b d h⟩, (d n K ρ h).2.2.1⟩

theorem admissibility (K : PadicCoeffField p) (ρ : Γ p → GL (Fin n) (Qp p)) (h : IsRep K ρ) : Admissibility K ρ := by
  have := h.finite
  have fin := finite_st b d h
  have inj := onPeriods_inj (n := n) b.laws.mono_exact.1
  have injφ : Function.Injective (semistableFrobenius p (Qp p) n) := onPeriods_inj b.cris.phi_injective
  obtain ⟨c, s, r⟩ := basis b d m n K ρ h
  obtain ⟨wc, ws, wr⟩ := b.words.adm n K ρ
  have split (k : IsDeRham K ρ) : ∃ L, IsSplitting K ρ L :=
    let ⟨L, le, fin, normal, hb⟩ := m n K ρ h (r.1 k)
    ⟨L, le, fin, fun g _ => normal g, st_of_basis b d (IsRep.res h le fin) hb⟩
  have span (k : ∃ L, IsSplitting K ρ L) : Submodule.span (Qp p ⊗[ℤ_[p]] Bst p) (FontaineDpst K ρ).carrier = ⊤ :=
    let ⟨L, k⟩ := k
    top_unique ((span_of_basis (basis_of_st b d m (IsRep.res h k.le k.finite) k.semistable)).ge.trans (Submodule.span_mono
      (le_iSup_of_le L (le_iSup₂_of_le k.le k.finite le_rfl) : FontaineDst L ρ ≤ FontaineDpst K ρ)))
  have back (k : Submodule.span (Qp p ⊗[ℤ_[p]] Bst p) (FontaineDpst K ρ).carrier = ⊤) : IsDeRham K ρ := by
    obtain ⟨_, ⟨X, rfl⟩, hX⟩ := exists_isUnit_matrix_of_span_deRham b _ (span_map_semistableToDeRham_eq_top k)
    choose v hv e using hX
    choose L _ fin hL using fun j => exists_finite_mem_Dst_of_mem_Dpst h.finite (hv j)
    exact r.2 (descent b h (L := K ⊔ ⨆ j, L j) le_sup_left inferInstance
      (basis_iff.2 ⟨X, fun j => e j ▸ semistableToDeRham_mem_deRhamModule b (D_mono ((le_iSup L j).trans le_sup_right) (hL j))⟩))
  refine ⟨⟨.of_injective ((onPeriods _ n (crisToSt p).toLinearMap).restrict (q := FontaineDst K ρ) fun _ => map_D cris_act)
      fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e)), fin, (d n K ρ h).1⟩,
    ⟨(st_dim b d h).1, (d n K ρ h).2.1⟩, ⟨inj, cris_eq b⟩, ⟨onPeriods_inj b.inj, overK_le b, fun M k => ?_⟩,
    ⟨subobject b, ?_, injφ, mono_phi b, ?_⟩,
    ⟨⟨fun k => span_of_basis (c.1 k), fun k => c.2 (basis_of_span b m h ?_)⟩, by rw [c, wc, and_iff_right h], cris_dim b d h⟩,
    ⟨⟨fun k => span_of_basis (s.1 k), fun k => s.2 (basis_iff.2 (basis_in b m h le_rfl (span_map_semistableToDeRham_eq_top k)))⟩, by rw [s, ws, and_iff_right h],
      (st_dim b d h).2⟩,
    ⟨(d n K ρ h).2.2.2, by rw [r, wr, and_iff_right h]⟩, ⟨split, fun k => back (span k)⟩, fun k => span (split k), back⟩
  · have := Submodule.finiteDimensional_of_le k.le
    exact finrank_scalarExtensionInDeRham b k
  · exact Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 (subobject b).phi)
      (Submodule.equivMapOfInjective _ injφ _).finrank_eq.symm
  · obtain ⟨t, e⟩ := Module.Finite.iff_fg.1 fin
    obtain ⟨k, hk⟩ := ((Filter.eventually_all_finset t).2 fun x _ => mono_nil x).exists
    exact ⟨k, e ▸ Submodule.span_le.2 hk⟩
  · rw [← cris_eq b]
    exact span_top (coeffTensorMap (Qp p) (crisToSt p)).toRingHom (fun v hv => ⟨v, hv, rfl⟩) k

theorem regular : Regular p := by
  have unit {x : Bst p} (ne : x ≠ 0) : IsUnit (semistableRingToDeRhamRing p x) :=
    let ⟨y, e⟩ := (field b).mul_inv_cancel ((map_ne_zero_iff _ b.inj).2 ne)
    .of_mul_eq_one y e
  refine ⟨b.inj, fun K fin => ⟨fun x y ne k => ?_, fun x ne k => ?_⟩⟩
  · obtain ⟨z, e⟩ := (unit ne).dvd (a := semistableRingToDeRhamRing p x)
    obtain ⟨a, ha, rfl⟩ := (b.const.deRham K fin z).1 fun g hg => by
      have k := congrArg (semistableRingToDeRhamRing p) (k g hg)
      simp only [map_mul, b.laws.toDeRham_act, e] at k
      exact (((unit ne).map (σD g)).mul (unit ne)).mul_left_cancel (by linear_combination k)
    have mem : a ∈ unramifiedPart K := by_contra fun no => by
      have ind : LinearIndependent (unramifiedPart K) ![(1 : Qp p), a] :=
        (LinearIndependent.pair_iff' one_ne_zero).2 fun c e => no (by
          rw [← e, ← Algebra.algebraMap_eq_smul_one]; exact c.2)
      have := b.const.disjoint K 2 ![1, a] ![-x, y] (Fin.forall_fin_two.2 ⟨one_mem K, ha⟩) ind (by
        simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one, map_one, map_neg, e]; ring)
      exact ne (congrFun this 1)
    obtain ⟨c, hc⟩ := (b.const.semistable K fin).2 a mem
    have hc := (b.laws.toDeRham_cris.2 c).trans hc
    exact ⟨crisToSt p c, ((b.const.semistable K fin).1 _).2 ⟨a, mem, hc⟩, b.inj (by rw [map_mul, hc, e, mul_comm])⟩
  · have := (field b).nontrivial
    have k' : ∀ g ∈ K.fixingSubgroup, ∃ r : ℚ_[p]ˣ, W.fZ p (algebraMap _ _ r.val) * σD g (semistableRingToDeRhamRing p x) = semistableRingToDeRhamRing p x := fun g hg => by
      obtain ⟨a, e⟩ := k g hg
      rw [b.laws.toDeRham_act] at e
      have : a ≠ 0 := by
        rintro rfl
        exact ((unit ne).map (σD g)).ne_zero (by rw [e, map_zero, map_zero, zero_mul])
      refine ⟨(Units.mk0 a this)⁻¹, ?_⟩
      rw [e, ← mul_assoc, ← map_mul, ← map_mul, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ this, map_one, map_one, one_mul]
    choose! r hr using k'
    let F := Units.map ((Matrix.scalar (Fin 1)).comp (algebraMap ℚ_[p] (Qp p))).toMonoidHom
    have h : IsRep K fun g => F (r g) := by
      refine ⟨fin, fun g hg s hs => (congrArg F ?_).trans (map_mul F _ _), ?_⟩
      · refine Units.ext ((algebraMap ℚ_[p] (Qp p)).injective ((W.fZ p).toRingHom.injective
          (((unit ne).map (σD (g * s))).mul_right_cancel ((hr _ (mul_mem hg hs)).trans ?_))))
        have := congrArg (σD g) (hr s hs)
        rw [map_mul, b.laws.action_deRham.2.2, AlgEquiv.commutes, ← b.laws.action_deRham.2.1] at this
        change _ = W.fZ p _ * _
        rw [Units.val_mul, map_mul, map_mul, mul_assoc, this, hr g hg]
      · exact (Continuous.matrix_diagonal (continuous_pi fun _ => continuous_id)).comp_continuousOn
          (continuous_character b (unit ne).ne_zero hr)
    let v : Fin 1 → Qp p ⊗[ℤ_[p]] Bst p := fun _ => 1 ⊗ₜ x
    have mem : v ∈ FontaineDst K fun g => F (r g) := mem_D.2 fun g hg => funext fun l => W.coeffTensorMap_injective b.inj (by
      obtain rfl : l = 0 := Subsingleton.elim _ _
      rw [mulVec, dotProduct, Fin.sum_univ_one, map_mul]
      change (algebraMap _ (Qp p) (r g).val ⊗ₜ[ℤ_[p]] semistableRingToDeRhamRing p 1) * (1 ⊗ₜ semistableRingToDeRhamRing p (σS g x)) = 1 ⊗ₜ semistableRingToDeRhamRing p x
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_one, one_mul, Algebra.algebraMap_eq_smul_one, Z.q_tmul Z.q2, b.laws.toDeRham_act,
        show Z.q2.q (r g).val = W.fZ p (algebraMap _ _ (r g).val) from congrArg (W.dD p) (G.algClosureToBdRPlus_padic _).symm, hr g hg])
    obtain ⟨Y, hY⟩ := basis_in b m h ((Submodule.span_singleton_le_iff_mem _ _).2 mem) (Submodule.eq_top_iff'.2 fun y => by
      obtain ⟨c, e⟩ := ((unit ne).map (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := Qp p))).dvd (a := y 0)
      rw [show y = c • semistableToDeRham p _ 1 v from funext fun l => by rw [Subsingleton.elim l 0, e, mul_comm]; rfl]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, Submodule.mem_span_singleton_self v, rfl⟩))
    obtain ⟨a, e⟩ := Submodule.mem_span_singleton.1 (hY 0)
    have u := (isUnit_iff_isUnit_det _).1 Y.isUnit
    rw [det_fin_one, ← show a • (1 : Qp p) ⊗ₜ[ℤ_[p]] x = Y.val 0 0 from congrFun e 0, Algebra.smul_def] at u
    obtain ⟨z, e⟩ := (isUnit_of_mul_isUnit_right u).exists_left_inv
    obtain ⟨q, -⟩ := exists_QA_NS_mul_comm b
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℚ_[p] (one_ne_zero (α := Qp p))
    have e := congrArg (Z.co q l) e
    rw [Z.co_mul, Algebra.TensorProduct.one_def, Z.co_tmul, hl, map_one, one_mul] at e
    exact .of_mul_eq_one_right _ e

end MainClauses.ArithmeticGeometry.Ring
