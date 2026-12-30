import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Specialisation.FiniteIndexSubgroups
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Specialisation.IntegralClosurePoints
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Algebraic.Integral

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂

theorem index_comap_fix_ne_zero {Γ Ω : Type} [Group Γ] [Field Ω] (π : Γ →* RingAut Ω) (w : Finset Ω)
    (h : ∀ x ∈ w, (Set.range fun γ => π γ x).Finite) : ((fix (w : Set Ω)).comap π).index ≠ 0 := by
  let : MulAction Γ Ω := MulAction.compHom Ω π
  have : (fix (w : Set Ω)).comap π = ⨅ x : w, MulAction.stabilizer Γ x.1 := by
    ext γ
    rw [Subgroup.mem_comap, mem_fix, Subgroup.mem_iInf]
    exact ⟨fun k x => k x.1 x.2, fun k x hx => k ⟨x, hx⟩⟩
  rw [this]
  refine Subgroup.index_iInf_ne_zero fun x => ?_
  rw [MulAction.index_stabilizer]
  exact ((Set.ncard_pos (h x.1 x.2)).2 ⟨x.1, MulAction.mem_orbit_self x.1⟩).ne'

section
variable {C Ω ι : Type} [Field C] [Field Ω] [Algebra (MvPolynomial ι C) Ω]

def OnCoeff (ι : Type) [Algebra (MvPolynomial ι C) Ω] (σ : RingAut C) (σ' : RingAut Ω) : Prop :=
  ∀ p : MvPolynomial ι C, σ' (algebraMap _ Ω p) = algebraMap _ Ω (MvPolynomial.mapEquiv ι σ p)

theorem exists_finite_conj [FaithfulSMul (MvPolynomial ι C) Ω] (x : Ω) (hx : IsAlgebraic (MvPolynomial ι C) x) :
    ∃ (e : Finset C) (Z : Set Ω), Z.Finite ∧ ∀ σ ∈ fix (e : Set C), ∀ σ' : RingAut Ω, OnCoeff ι σ σ' → σ' x ∈ Z := by
  classical
  obtain ⟨f, hf, h0⟩ := hx
  refine ⟨f.support.biUnion fun n => (f.coeff n).support.image fun m => (f.coeff n).coeff m, f.rootSet Ω, f.rootSet_finite Ω,
    fun σ hσ σ' h => ?_⟩
  have k (n : ℕ) (hn : n ∈ f.support) : MvPolynomial.mapEquiv ι σ (f.coeff n) = f.coeff n := by
    ext m
    rw [MvPolynomial.mapEquiv_apply, MvPolynomial.coeff_map]
    by_cases hm : m ∈ (f.coeff n).support
    · exact mem_fix.1 hσ _ (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨n, hn, Finset.mem_image_of_mem _ hm⟩))
    · rw [MvPolynomial.notMem_support_iff.1 hm, map_zero]
  rw [Polynomial.mem_rootSet]
  refine ⟨hf, ?_⟩
  have := congrArg σ' h0
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at this ⊢
  rw [map_sum, map_zero] at this
  rw [← this]
  exact Finset.sum_congr rfl fun n hn => by rw [map_mul, map_pow, h, k n hn]

def pairs (φ : integralClosure (MvPolynomial ι C) Ω →+* C) : Subgroup (RingAut C × RingAut Ω) where
  carrier := {a | OnCoeff ι a.1 a.2 ∧ ∀ x y : integralClosure (MvPolynomial ι C) Ω, y.1 = a.2 x.1 → φ y = a.1 (φ x)}
  one_mem' := ⟨fun p => congrArg (algebraMap _ Ω) (MvPolynomial.map_id p).symm, fun x y h => congrArg φ (Subtype.ext h)⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨fun p => ?_, fun x y h => ?_⟩
    · change a.2 (b.2 _) = _
      rw [hb, ha]
      exact congrArg (algebraMap _ Ω) (MvPolynomial.map_map _ _ p)
    · let z : integralClosure (MvPolynomial ι C) Ω :=
        ⟨b.2 x.1, isIntegral_of_above (MvPolynomial.mapEquiv ι b.1).toRingHom b.2 hb x.2⟩
      exact (ha' z y h).trans (congrArg a.1 (hb' x z rfl))
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨fun p => ?_, fun x y h => ?_⟩
    · change RingEquiv.symm a.2 _ = algebraMap _ Ω ((MvPolynomial.mapEquiv ι a.1).symm p)
      rw [RingEquiv.symm_apply_eq, ha, RingEquiv.apply_symm_apply]
    · change _ = RingEquiv.symm a.1 _
      rw [RingEquiv.eq_symm_apply]
      exact (ha' y x ((RingEquiv.eq_symm_apply a.2).1 h).symm).symm

theorem exists_large_pairs [Fintype ι] [CharZero C] [IsAlgClosed Ω] [FaithfulSMul (MvPolynomial ι C) Ω]
    (φ : integralClosure (MvPolynomial ι C) Ω →+* C) (hφ : ∀ c, φ (algebraMap _ _ (MvPolynomial.C c : MvPolynomial ι C)) = c)
    (w : Finset Ω) (hw : ∀ x ∈ w, IsAlgebraic (MvPolynomial ι C) x) (G : Subgroup (RingAut Ω))
    (hG : G.relIndex (fix (w : Set Ω)) ≠ 0) : ∃ H : Subgroup (RingAut C), Large H ∧ ∀ σ ∈ H, ∃ σ' ∈ G, (σ, σ') ∈ pairs φ := by
  classical
  choose e Z hZ he using fun x : w => exists_finite_conj x.1 (hw x.1 x.2)
  let E : Finset C := Finset.univ.biUnion e ∪ Finset.univ.image fun i => φ (algebraMap _ _ (MvPolynomial.X i : MvPolynomial ι C))
  let D := pairs φ ⊓ (fix (E : Set C)).comap (MonoidHom.fst _ _)
  let π : D →* RingAut Ω := (MonoidHom.snd _ _).comp D.subtype
  let ρ : D →* fix (E : Set C) := ((MonoidHom.fst _ _).comp D.subtype).codRestrict _ fun a => a.2.2
  have hρ : Function.Surjective ρ := by
    rintro ⟨σ, hσ⟩
    obtain ⟨Φ, h1, h2⟩ := exists_lift φ (fun c => ⟨_, hφ c⟩) (MvPolynomial.mapEquiv ι σ) σ fun p => by
      induction p using MvPolynomial.induction_on with
      | C a => rw [MvPolynomial.mapEquiv_apply, MvPolynomial.map_C, hφ, hφ]; rfl
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, hp]
        rw [MvPolynomial.mapEquiv_apply, MvPolynomial.map_X, mem_fix.1 hσ _ (Finset.mem_coe.2 (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i))))]
    exact ⟨⟨(σ, Φ), ⟨h1, h2⟩, hσ⟩, rfl⟩
  have h1 := index_comap_fix_ne_zero π w fun x hx => (hZ ⟨x, hx⟩).subset (by
    rintro _ ⟨a, rfl⟩
    refine he ⟨x, hx⟩ a.1.1 (fix_anti ?_ a.2.2) a.1.2 a.2.1.1
    exact Finset.coe_subset.2 ((Finset.subset_biUnion_of_mem e (Finset.mem_univ _)).trans Finset.subset_union_left))
  have h2 : (G.comap π).index ≠ 0 := by
    rw [← Subgroup.relIndex_top_right] at h1 ⊢
    exact Subgroup.relIndex_ne_zero_trans (Subgroup.relIndex_comap_ne_zero π hG) h1
  refine ⟨((G.comap π).map ρ).map (fix (E : Set C)).subtype, ⟨E, ?_⟩, ?_⟩
  · rw [Subgroup.relIndex, Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _)]
    exact ne_zero_of_dvd_ne_zero h2 (Subgroup.index_map_dvd _ hρ)
  · rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a.1.2, ha, a.2.1⟩
end

theorem stSpec : StSpec := by
  intro C Ω _ _ _ _ _ _ s
  classical
  have two (R : Subalgebra C Ω) (le : R ≤ intCl C s) (ev : R →ₐ[C] C) (hs : (s : Set Ω) ⊆ R) :
      ∃ φ : intCl C s →ₐ[C] C, φ.comp (Subalgebra.inclusion le) = ev := by
    refine exists_algHom_extend _ (Subalgebra.inclusion_injective le) (fun x => ?_) ev
    have h : IsIntegral R x.1 := IsIntegral.map_of_comp_eq (Subalgebra.inclusion (Algebra.adjoin_le hs)).toRingHom (RingHom.id Ω)
      rfl (show IsIntegral (Algebra.adjoin C (s : Set Ω)) x.1 from x.2)
    exact RingHom.IsIntegralElem.of_map (g := (intCl C s).val.toRingHom) Subtype.val_injective h
  have : Algebra.FiniteType C (Algebra.adjoin C (s : Set Ω)) := (Subalgebra.fg_iff_finiteType _).1 ⟨s, rfl⟩
  obtain ⟨n, g, hg, hI⟩ := exists_integral_inj_algHom_of_fg C (Algebra.adjoin C (s : Set Ω))
  have le : Algebra.adjoin C (s : Set Ω) ≤ intCl C s := fun x hx =>
    isIntegral_algebraMap (R := Algebra.adjoin C (s : Set Ω)) (A := Ω) (x := ⟨x, hx⟩)
  refine ⟨?_, two, fun φ c G hc hG => ?_⟩
  · obtain ⟨ev, -⟩ := exists_algHom_extend g hg hI (MvPolynomial.aeval fun _ => 0)
    exact ⟨(two _ le ev Algebra.subset_adjoin).choose⟩
  let := g.toRingHom.toAlgebra
  let : Algebra (MvPolynomial (Fin n) C) Ω := ((Algebra.adjoin C (s : Set Ω)).val.comp g).toRingHom.toAlgebra
  have : IsScalarTower (MvPolynomial (Fin n) C) (Algebra.adjoin C (s : Set Ω)) Ω := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral (MvPolynomial (Fin n) C) (Algebra.adjoin C (s : Set Ω)) := ⟨hI⟩
  have : FaithfulSMul (MvPolynomial (Fin n) C) Ω :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Subtype.val_injective.comp hg)
  have mem (x : Ω) : x ∈ intCl C s ↔ IsIntegral (MvPolynomial (Fin n) C) x :=
    ⟨fun h => isIntegral_trans (A := Algebra.adjoin C (s : Set Ω)) x h, fun h => h.tower_top⟩
  have hC (x : C) : algebraMap (MvPolynomial (Fin n) C) Ω (MvPolynomial.C x) = algebraMap C Ω x :=
    ((Algebra.adjoin C (s : Set Ω)).val.comp g).commutes x
  let k : integralClosure (MvPolynomial (Fin n) C) Ω →+* intCl C s :=
    (integralClosure (MvPolynomial (Fin n) C) Ω).val.toRingHom.codRestrict _ fun x => (mem _).2 x.2
  obtain ⟨H, hH, h⟩ := exists_large_pairs (φ.toRingHom.comp k)
    (fun x => (congrArg φ (Subtype.ext (hC x))).trans (φ.commutes x)) (s ∪ c)
    (fun x hx => (Finset.mem_union.1 hx).elim (fun hx => ((mem x).1 (le (Algebra.subset_adjoin hx))).isAlgebraic)
      fun hx => (hc x hx).restrictScalars_of_isIntegral _)
    (G ⊓ fix (s : Set Ω)) (Subgroup.relIndex_inf_ne_zero ((stLarge Ω).2.2 _ _ _ (by simp) hG)
      (by rw [Subgroup.relIndex_eq_one.2 (fix_anti (by simp))]; exact one_ne_zero))
  refine ⟨H, hH, fun σ hσ => ?_⟩
  obtain ⟨σ', ⟨h1, h2⟩, h3, h4⟩ := h σ hσ
  refine ⟨σ', h1, h2, fun x => ?_, fun x => ?_⟩
  · have := h3 (MvPolynomial.C x)
    rwa [MvPolynomial.mapEquiv_apply, MvPolynomial.map_C, hC, hC] at this
  · have hy := isIntegral_of_above (MvPolynomial.mapEquiv (Fin n) σ).toRingHom σ' h3 ((mem _).1 x.2)
    exact ⟨⟨σ' x.1, (mem _).2 hy⟩, rfl, h4 ⟨x.1, (mem _).1 x.2⟩ ⟨_, hy⟩ rfl⟩

end AbelianMotives.ClassicalResults₂.HalfTwist₂
