import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.Steps
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.DeRhamLinearAlgebra
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.BergerMonodromy
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Constants
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Induced

set_option autoImplicit false

noncomputable section

open TensorProduct Matrix Filter Topology FontaineMazurTheory FontaineMazurTheory.Local.Periods FontaineMazurTheory.Local.Parameters.AtEll FontaineMazurTheory.Automorphy.CMFields ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
open FontaineMazurTheory.DeRham.Kummer (action admissible)
open PadicHodge (Γ Qp PadicCoeffField BdR σD σS coeffTensorMap)

namespace MainClauses.ArithmeticGeometry.Ring

namespace Monodromy

theorem exists_restriction {k E L : Type} [Field k] [CharZero k] [Field E] [Field L] [Algebra k E] [Algebra k L] [FiniteDimensional k E]
    (ι : E →ₐ[k] L) (n : Type) [Fintype n] [DecidableEq n] :
    ∃ (m : ℕ) (Ψ : Matrix n n E →* Matrix (Fin m) (Fin m) k) (P : Matrix n (Fin m) L) (S : Matrix (Fin m) n L), P * S = 1 ∧
      (∀ Z, P * (Ψ Z).map (algebraMap k L) = Z.map ι * P ∧ (Ψ Z).map (algebraMap k L) * S = S * Z.map ι) ∧
      ∀ a b, ∃ (l : L →ₗ[k] k) (i j : n), ∀ Z, Ψ Z a b = l (ι (Z i j)) := by
  obtain ⟨d, Φ, u, v, one, hu, hv⟩ := exists_summand k E
  let e := (Fintype.equivFin (n × Fin d)).symm
  obtain ⟨r, hr⟩ := ι.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 ι.injective)
  refine ⟨_, ((reindexAlgEquiv k k e.symm).toRingEquiv.toRingHom.comp
      ((compRingEquiv n (Fin d) k).toRingHom.comp Φ.toRingHom.mapMatrix)).toMonoidHom,
    .of fun i a => if i = (e a).1 then ι (u (e a).2) else 0, .of fun a i => if (e a).1 = i then ι (v (e a).2) else 0, ?_, fun Z => ⟨?_, ?_⟩,
    fun a b => ⟨entryLinearMap k k (e a).2 (e b).2 ∘ₗ Φ.toLinearMap ∘ₗ r, (e a).1, (e b).1, fun Z => ?_⟩⟩
  · ext i j
    refine (e.sum_comp fun a => (if i = a.1 then ι (u a.2) else 0) * if a.1 = j then ι (v a.2) else 0).trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i (by simp +contextual [eq_comm]) (by simp), one_apply]
    split_ifs with h
    · simpa using congrArg ι one
    · simp
  · ext i b
    refine (e.sum_comp fun a => (if i = a.1 then ι (u a.2) else 0) * algebraMap k L (Φ (Z a.1 (e b).1) a.2 (e b).2)).trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i (by simp +contextual [eq_comm]) (by simp)]
    simpa [mul_apply, Algebra.smul_def, mul_comm] using congrArg ι (hu (Z i (e b).1) (e b).2)
  · ext a j
    refine (e.sum_comp fun b => algebraMap k L (Φ (Z (e a).1 b.1) (e a).2 b.2) * if b.1 = j then ι (v b.2) else 0).trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single j (by simp +contextual) (by simp)]
    simpa [mul_apply, Algebra.smul_def, mul_comm] using congrArg ι (hv (Z (e a).1 j) (e a).2)
  · exact congrArg (fun x => Φ x (e a).2 (e b).2) (LinearMap.congr_fun hr (Z _ _)).symm

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {K : PadicCoeffField p} {ρ : Γ p → GL (Fin n) (Qp p)}

theorem mem_iff (L : PadicCoeffField p) {a : Qp p} : a ∈ L ↔ ∀ g ∈ L.fixingSubgroup, g a = a := by
  conv_lhs => rw [← InfiniteGalois.fixedField_fixingSubgroup L]
  exact IntermediateField.mem_fixedField_iff ..

theorem exists_primitive (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] : ∃ a ∈ K, ∀ g : Γ p, g a = a → g ∈ K.fixingSubgroup := by
  obtain ⟨a, ha⟩ := Field.exists_primitive_element ℚ_[p] K
  have e := congrArg IntermediateField.lift ha
  rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top] at e
  exact ⟨a, a.2, fun g h => (IntermediateField.le_iff_le (MulAction.stabilizer (Γ p) a.val) K).1
    (e.ge.trans (IntermediateField.adjoin_simple_le_iff.2 ((IntermediateField.mem_fixedField_iff ..).2 fun _ k => k))) h⟩

theorem rep_one (h : IsRep K ρ) : ρ 1 = 1 := by simpa using h.mul 1 (one_mem _) 1 (one_mem _)

theorem entry_mem (h : IsRep K ρ) (b : HasBasis σD K ρ) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]
    (mem : ∀ g ∈ K.fixingSubgroup, ∀ i j, (ρ g).val i j ∈ E) (l : Qp p →ₗ[ℚ_[p]] ℚ_[p]) (i j) :
    (K.fixingSubgroup : Set (Γ p)).indicator (fun g => l ((ρ g).val i j)) ∈ Range.deRhamFunctions p := by
  have := h.finite
  have clopen : IsClopen (K.fixingSubgroup : Set (Γ p)) := ⟨K.fixingSubgroup_isClosed, K.fixingSubgroup_isOpen⟩
  refine Range.mem_deRhamFunctions.2 ⟨continuous_indicator (by simp [clopen.frontier_eq]) ?_, ?_⟩
  · rw [clopen.1.closure_eq]
    have : FiniteDimensional ℚ_[p] E.toSubmodule := ‹FiniteDimensional ℚ_[p] E›
    have c : ContinuousOn l E.toSubmodule := continuousOn_iff_continuous_domRestrict.2 (l.domRestrict E.toSubmodule).continuous_of_finiteDimensional
    exact c.comp ((continuous_id.matrix_elem i j).comp_continuousOn h.continuous) fun g hg => mem g hg i j
  obtain ⟨f, linear, moves, -⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.DeRham.exists_equiv p
  replace moves (g x) : f (σD g x) = action p g (f x) := moves g x
  let q : PadicHodge.Z.PadicAlgebraStructure p (BdR p) := ⟨f.symm.toRingHom.comp (algebraMap _ _), fun c => f.symm_apply_eq.2 (linear c).symm⟩
  have hq (c) : f (q.q c) = algebraMap _ _ c := f.apply_symm_apply _
  have pair (x y : Qp p ⊗[ℤ_[p]] BdR p) : (fun g : Γ p => f (PadicHodge.Z.co q l (coeffTensorMap (Qp p) (σD g⁻¹) x * y))) ∈ admissible (action p) ⊤ := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, zero_mul]; exact zero_mem _
    | add x x' hx hx' => simp only [map_add, add_mul]; exact add_mem hx hx'
    | tmul a b =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero, mul_zero]; exact zero_mem _
      | add x x' hx hx' => simp only [map_add, mul_add]; exact add_mem hx hx'
      | tmul c d =>
        refine DeRham.Kummer.mem_admissible.2 ⟨1, fun _ => f b, fun _ => f (q.q (l (a * c)) * d), fun _ => trivial, fun g => ?_⟩
        rw [Fin.sum_univ_one, ← moves, ← map_mul, coeffTensorMap, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, PadicHodge.Z.co_tmul,
          mul_right_comm, mul_assoc, AlgHom.id_apply]
  obtain ⟨W, hW⟩ := b
  have onH : ∃ F ∈ admissible (action p) ⊤, ∀ g ∈ K.fixingSubgroup, algebraMap ℚ_[p] _ (l ((ρ g).val i j)) = F g := by
    refine ⟨_, sum_mem fun k (_ : k ∈ Finset.univ) => pair (W.val i k) (W⁻¹.val k j), fun g hg => ?_⟩
    have e : W.val.map (coeffTensorMap (Qp p) (σD g⁻¹)) * W⁻¹.val = (ρ g).val.map (algebraMap _ _) := by
      rw [Units.mul_inv_eq_iff_eq_mul]
      conv_rhs => rw [← hW g⁻¹ (inv_mem hg), ← mul_assoc, ← Matrix.map_mul, ← Units.val_mul, ← h.mul _ hg _ (inv_mem hg), mul_inv_cancel,
        rep_one h, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), one_mul]
    rw [Finset.sum_apply, ← map_sum, ← map_sum, ← hq, ← mul_one (q.q _), ← PadicHodge.Z.co_tmul]
    exact congrArg (fun x => f (PadicHodge.Z.co q l x)) (congrFun₂ e i j).symm
  obtain ⟨F, hF, eq⟩ := onH
  obtain ⟨a, ha, prim⟩ := exists_primitive K
  have act (g : Γ p) : action p g (f (PadicHodge.W.fZ p a)) = f (PadicHodge.W.fZ p (g a)) := by rw [← moves, PadicHodge.W.fZ_σ]
  have := K.fixingSubgroup.quotient_finite_of_isOpen clopen.2
  refine DeRham.Kummer.mem_admissible_of_cosets (x := f (PadicHodge.W.fZ p a)) Algebra.mem_top
    ((Set.finite_range fun c : Γ p ⧸ K.fixingSubgroup => f (PadicHodge.W.fZ p (c.out a))).subset ?_) fun γ => ?_
  · rintro _ ⟨g, rfl⟩
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul K.fixingSubgroup g
    exact ⟨g, by simp only [hu, act, AlgEquiv.mul_apply, (mem_iff K).1 ha u u.2]⟩
  have inside (g : Γ p) (e : action p g (f (PadicHodge.W.fZ p a)) = f (PadicHodge.W.fZ p a)) : g ∈ K.fixingSubgroup :=
    prim g ((f.toRingHom.comp (PadicHodge.W.fZ p).toRingHom).injective ((act g).symm.trans e))
  by_cases hγ : γ ∈ K.fixingSubgroup
  · refine ⟨_, DeRham.Kummer.translate_mem_admissible hF γ, fun g e => ?_⟩
    have m := mul_mem (inside g e) hγ
    rw [Set.indicator_of_mem m, ← eq _ m, AlgEquiv.commutes]
  · refine ⟨0, zero_mem _, fun g e => ?_⟩
    rw [Set.indicator_of_notMem fun m => hγ ((mul_mem_cancel_left (inside g e)).1 m), map_zero, Pi.zero_apply]

theorem exists_rational (w : St_words p) (h : IsRep K ρ) (b : HasBasis σD K ρ) :
    ∃ (m : ℕ) (R : Γ p →* Matrix (Fin m) (Fin m) ℚ_[p]) (π : Matrix (Fin n) (Fin m) (Qp p)) (s : Matrix (Fin m) (Fin n) (Qp p)),
      (∀ a b, (R · a b) ∈ Range.deRhamFunctions p) ∧ π * s = 1 ∧ ∀ g ∈ K.fixingSubgroup,
        π * (R g).map (algebraMap _ (Qp p)) = (ρ g).val * π ∧ (R g).map (algebraMap _ (Qp p)) * s = s * (ρ g).val := by
  classical
  have := h.finite
  obtain ⟨U, op, fix⟩ := PadicHodge.W.fix_fld ((w.rep n K ρ).2 h)
  obtain ⟨E, _, rfl⟩ := (PadicHodge.trans p).fixed U op
  have mem : ∀ g ∈ K.fixingSubgroup, ∀ i j, (ρ g).val i j ∈ E := fun g hg i j => (mem_iff E).2 fun u hu => congrFun₂ (fix u hu g hg) i j
  let z (g : Γ p) : Matrix (Fin n) (Fin n) E := if hg : g ∈ K.fixingSubgroup then .of fun i j => ⟨_, mem g hg i j⟩ else 0
  have hz {g} (hg : g ∈ K.fixingSubgroup) : (z g).map E.val = (ρ g).val := by simp only [z, dite_eq_left hg]; rfl
  have inj := Matrix.map_injective (m := Fin n) (n := Fin n) E.val.injective
  have ext : Above.IsExtended K.fixingSubgroup z := ⟨fun g hg => dite_eq_right hg,
    inj ((hz (one_mem _)).trans (by rw [rep_one h]; exact (Matrix.map_one _ (map_zero _) (map_one _)).symm)),
    fun g hg k hk => inj ((hz (mul_mem hg hk)).trans (by rw [h.mul g hg k hk, Units.val_mul, ← hz hg, ← hz hk]; exact Matrix.map_mul.symm))⟩
  have := K.fixingSubgroup.quotient_finite_of_isOpen K.fixingSubgroup_isOpen
  have := Fintype.ofFinite (Γ p ⧸ K.fixingSubgroup)
  obtain ⟨m, Ψ, P, S, one, comm, entry⟩ := exists_restriction E.val ((Γ p ⧸ K.fixingSubgroup) × Fin n)
  refine ⟨m, Ψ.comp ext.induced, (Above.onto K.fixingSubgroup z 1).map E.val * P, S * (Above.into K.fixingSubgroup z 1).map E.val, fun a c => ?_, ?_, fun g hg => ⟨?_, ?_⟩⟩
  · obtain ⟨l, x, y, e⟩ := entry a c
    have k := Range.inv_mem_deRhamFunctions _ (Range.right_mem_deRhamFunctions _ (Range.inv_mem_deRhamFunctions _
      (Range.right_mem_deRhamFunctions _ (entry_mem h b mem l x.2 y.2) y.1.out)) x.1.out)
    refine (congrArg (· ∈ Range.deRhamFunctions p) (funext fun g => ?_)).mp k
    rw [MonoidHom.comp_apply, e, ext.induced_apply, _root_.mul_inv_rev, inv_inv]
    by_cases hg : x.1.out⁻¹ * g * y.1.out ∈ K.fixingSubgroup
    · rw [Set.indicator_of_mem hg, ← hz hg, map_apply]
    · rw [Set.indicator_of_notMem hg, ext.zero _ hg, Matrix.zero_apply, map_zero, map_zero]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, one, Matrix.one_mul, ← Matrix.map_mul, ext.onto_mul_into]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  · rw [MonoidHom.comp_apply, Matrix.mul_assoc, (comm _).1, ← Matrix.mul_assoc, ← Matrix.map_mul, ext.onto_mul_induced hg, Matrix.map_mul, hz hg,
      Matrix.mul_assoc]
  · have into := ext.induced_mul_into (x := 1) (g := g)
    rw [inv_one, one_mul, mul_one] at into
    rw [MonoidHom.comp_apply, ← Matrix.mul_assoc, (comm _).2, Matrix.mul_assoc, ← Matrix.map_mul, into hg, Matrix.map_mul, hz hg, Matrix.mul_assoc]

theorem exists_fixes {m : ℕ} (R : Γ p →* Matrix (Fin m) (Fin m) ℚ_[p]) (h : ∀ a b, (R · a b) ∈ Range.deRhamFunctions p) :
    ∃ V : Matrix (Fin m) (Fin m) (PeriodRing p), IsUnit V.det ∧ ∀ᶠ g in 𝓝 1, Fixes (fun g => (R g).map (algebraMap _ (Qp p))) g V := by
  have cont : Continuous R := continuous_matrix fun a b => (Range.mem_deRhamFunctions.1 (h a b)).1
  obtain ⟨U, -, det, hU⟩ := DeRham.Kummer.exists_periodMatrix DeRham.Kummer.exists_of_fixed_action R fun a b => (Range.mem_deRhamFunctions.1 (h a b)).2
  obtain ⟨U', -, det', hU'⟩ := DeRham.Kummer.exists_periodMatrix DeRham.Kummer.exists_of_fixed_action (DeRham.Kummer.dual R)
    fun a b => (Range.mem_deRhamFunctions.1 (Range.inv_mem_deRhamFunctions _ (h b a))).2
  obtain ⟨M, A, hA⟩ := BergerDeRhamPotSemistable.exists_isPeriods (ρ := R) R cont det hU (mul_one 1) (.of_forall fun g => (Commute.one_left _).eq)
  obtain ⟨M', A', hA'⟩ := BergerDeRhamPotSemistable.exists_isPeriods (ρ := DeRham.Kummer.dual R) (DeRham.Kummer.dual R)
    (cont.comp continuous_inv).matrix_transpose det' hU' (mul_one 1) (.of_forall fun g => (Commute.one_left _).eq)
  exact hA.exists_fixes (hA.isUnit_det hA' (.of_forall fun g => by
    rw [DeRham.Kummer.dual_apply, transpose_transpose, ← map_mul, inv_mul_cancel, map_one]))

theorem isIntegral_of_mem {c : PeriodRing p} (h : c ∈ constants p) : IsIntegral (Qp p) c :=
  mem_of_constants h (integralClosure (Qp p) _).toSubmodule fun k x =>
    ((IsIntegral.of_finite ℚ_[p] x).map ((ofMaxAlg p).comp k.j)).tower_top

theorem exists_basis {M : Γ p → Matrix (Fin n) (Fin n) (Qp p)} (F : Frame M) :
    ∃ W : Matrix (Fin n) (Fin n) (PeriodRing p), IsUnit W ∧ ∀ᶠ g in 𝓝 1, Fixes M g W := by
  obtain ⟨C, mem, unit⟩ := DeRhamPeriodLinearAlgebra.exists_basis F.U F.V F.mul_eq (constants p) (F.mul_mem F.left) fun _ => isIntegral_of_mem
  refine ⟨_, unit, ?_⟩
  filter_upwards [F.left, eventually_all.2 fun a => eventually_all.2 fun b => mem_constants.1 (mem a b)] with g e k
  rw [Fixes, map_mul_alg, ← Matrix.mul_assoc, e]
  exact congrArg _ (Matrix.ext k)

theorem nonempty_frame (w : St_words p) (h : IsRep K ρ) (b : HasBasis σD K ρ) : Nonempty (Frame fun g => (ρ g).val) := by
  have := h.finite
  obtain ⟨m, R, π, s, dR, one, comm⟩ := exists_rational w h b
  obtain ⟨V, unit, fixes⟩ := exists_fixes R dR
  have near := fixes.and (K.fixingSubgroup_isOpen.mem_nhds (one_mem K.fixingSubgroup))
  refine ⟨⟨Fin m, up π * V, V⁻¹ * up s, ?_, near.mono fun g k => k.1.mul_left (comm g k.2).1, near.mono fun g k => ?_⟩⟩
  · rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ unit, ← up_mul, one, up_one]
  · have a : V.map (act g) * V⁻¹.map (act g) = 1 := by
      rw [← map_mul_alg, mul_nonsing_inv _ unit]; exact Matrix.map_one _ (map_zero _) (map_one _)
    have c : V⁻¹ * up ((R g).map (algebraMap _ (Qp p))) * V.map (act g) = 1 := by rw [Matrix.mul_assoc, k.1, nonsing_inv_mul _ unit]
    rw [FixesRows, map_mul_alg, map_up, ← left_inv_eq_right_inv c a, Matrix.mul_assoc, Matrix.mul_assoc, ← up_mul, ← up_mul, (comm g k.2).2]

end Monodromy

open Monodromy in
theorem monodromy (p : ℕ) [Fact p.Prime] (w : St_words p) : St_monodromy p := fun n K ρ h b => by
  have := h.finite
  obtain ⟨F⟩ := nonempty_frame w h b
  obtain ⟨V, unit, fixes⟩ := exists_basis F
  obtain ⟨α, hα⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_toFontaine p
  obtain ⟨O, sub, isOpen, one⟩ := eventually_nhds_iff.1 (fixes.and (K.fixingSubgroup_isOpen.mem_nhds (one_mem K.fixingSubgroup)))
  obtain ⟨H, le⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen one
  obtain ⟨L, fin, e⟩ := (PadicHodge.trans p).fixed H.toSubgroup H.isOpen
  obtain ⟨W, hW⟩ := unit.map α.mapMatrix
  refine ⟨L, fun a ha => (mem_iff L).2 fun g hg => (mem_iff K).1 ha g (sub g (le (e ▸ hg :))).2, fin, fun g a ha => (mem_iff L).2 fun u hu => ?_,
    W, fun g hg => ?_⟩
  · have := (mem_iff L).1 ha (g⁻¹ * u * g) (e ▸ H.isNormal'.conj_mem' u (e ▸ hu :) g :)
    simpa using congrArg g this
  rw [hW, ← w.inducedMapEq]
  refine Eq.trans ?_ ((map_mul α.mapMatrix _ _).symm.trans (congrArg α.mapMatrix (sub g (le (e ▸ hg :))).1))
  exact congrArg₂ _ (Matrix.ext fun i j => (α.commutes _).symm) (Matrix.ext fun i j => (hα.act g _).symm)

end MainClauses.ArithmeticGeometry.Ring
