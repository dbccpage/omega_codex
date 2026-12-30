import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.BrauerNesbitt
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.HeckeCentralCharacters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Param
open AutomorphicRepresentationsGL WeilDeligneTheory LocalLanglandsTheory Chars
open CharactersWithLocalConditions (Fld Gal)
open Transfer (Grp)

theorem unitary_ext {a b : Lift.U 1} (h : a.val.det = b.val.det) : a = b := Subtype.ext (Matrix.ext fun i j => by
  rw [det_fin_one, det_fin_one] at h
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h])

theorem det_eq (a : LocalLanglandsTheory.Mat 1) : a.det = a.trace := (det_fin_one a).trans (trace_fin_one a).symm

theorem s_characters : St_characters := fun D B cA key k _ => by
  have L := B.lawsA k
  have mem := Transfer.Global.mem B (k := k)
  have ex (χ : {χ : Hecke k // BaseChangeAndInduction.UH χ}) : ∃ r : Rep D k 1, IsAttachedParameter (isobaricOfHecke χ.1) D (mat r) := by
    obtain ⟨R, a⟩ : ∃ R : D.Z → LocalLanglandsTheory.Mat 1, IsAttachedParameter (isobaricOfHecke χ.1) D R := L.par _ (LocalLanglandsTheory.Chars.unit_isobaricOfHecke χ.2)
    obtain ⟨r, e⟩ := exists_rep B a.2.1
    exact ⟨r, a.1, isRep_mat r B, a.2.2.mono fun v h p x σ m c w => by
      rw [e _ ((B.weil.inW k _ _ _ _ _ _ w).2 c)]
      exact h p x σ m c w⟩
  choose f hf using ex
  have inj (χ) {η : Hecke k} {R : D.Z → LocalLanglandsTheory.Mat 1} (a : IsAttachedParameter (isobaricOfHecke η) D R) : χ.1 = η ↔ ∀ z : Grp D k, (f χ z).val.det = (R z).det := by
    refine .trans ⟨congrArg isobaricOfHecke, one1_injective⟩ ((L.inj _ _ _ _ _ _ (hf χ) a).trans ⟨fun h z => ?_, fun h z m => ?_⟩)
    · rw [det_eq, det_eq, ← mat_coe]
      exact h z ((mem _).2 z.2)
    · have := h ⟨z, (mem _).1 m⟩
      rwa [← mat_coe, det_eq, det_eq] at this
  have bij : Function.Bijective f := by
    refine ⟨fun χ η e => Subtype.ext ((inj χ (hf η)).2 fun z => by rw [e, mat_coe]), fun r => ?_⟩
    obtain ⟨A, a⟩ := L.aut _ _ (isRep_mat r B)
    obtain ⟨χ, u, rfl⟩ := exists_hecke a.1 (L.dim _ _ _ a)
    exact ⟨⟨χ, u⟩, ContinuousMonoidHom.ext fun z => unitary_ext (((inj ⟨χ, u⟩ a).1 rfl z).trans (by rw [mat_coe]))⟩
  refine ⟨Equiv.ofBijective f bij, fun χ => ⟨(key _ _ _ _).2 (hf χ), fun η ξ => ?_, fun p x hP σ c => ?_, fun n ρ => ⟨fun A Y r a y => ?_, fun π a => ?_⟩⟩⟩
  · have a := attached_twist B η.2 (hf χ) (hf η)
    rw [((B.chars B.prerequisites₃).1 k η.1 _ η.2 (hf η).1).2.2.2.2.1] at a
    have e : ξ.1.χ = χ.1.χ * η.1.χ ↔ ξ.1 = χ.1.mul η.1 := ⟨fun h => by
      obtain ⟨⟨_, _, _⟩, _⟩ := ξ
      obtain rfl := h
      rfl, fun h => congrArg Hecke.χ h⟩
    refine e.trans ((inj ξ a).trans (forall_congr' fun z => ?_))
    have d : ((mat (f η) z).det • mat (f χ) z).det = (f χ z * f η z).val.det := by
      rw [det_smul, Fintype.card_fin, pow_one, mat_coe, mat_coe, mul_comm, ← det_mul]
      rfl
    exact ⟨fun h => unitary_ext (h.trans d), fun h => (congrArg (fun a : Lift.U 1 => a.val.det) h).trans d.symm⟩
  · have C := cA k _ _ _ (hf χ)
    exact (det_eq _).trans ((C.fin p x c σ σ.2).trans ((dif_pos hP).trans
      (trP_hecke_eq_loc B.prerequisites₃ (ptP k inferInstance (D.prime p x) hP) χ.1 (C.temperedFin _ hP) σ c)))
  · have t := attached_twist B χ.2 ((key _ _ _ _).1 a) (hf χ)
    exact eq_iff r B ((key _ _ _ _).1 y) t ⟨fun g a h b => t.2.1.mul g h ((mem _).2 a) ((mem _).2 b), fun g a => t.2.1.unitary g ((mem _).2 a),
      fun g a => by rw [(on_mat ρ).off g a, smul_zero]⟩ fun _ _ => rfl
  · obtain ⟨ω, o⟩ := π.f.exists_cc
    refine .trans ⟨fun h => π.f.cc_unique h o, fun h => h ▸ o⟩ ((inj χ (attached_det B ((key _ _ _ _).1 a) o)).trans (forall_congr' fun z => ?_))
    rw [det_smul, Fintype.card_fin, pow_one, det_one, mul_one, mat_coe]
    exact eq_comm

end MainClauses.ArithmeticGeometry.Param
