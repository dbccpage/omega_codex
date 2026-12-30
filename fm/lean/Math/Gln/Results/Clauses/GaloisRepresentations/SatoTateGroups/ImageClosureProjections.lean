import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.Steps
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.Chebotarev

set_option autoImplicit false

noncomputable section

open NumberField Filter Topology Function Matrix
open GeneralLinearForms.MainStatements₂ (unitaryMatrixEigenvalues)
open GeneralLinearForms.Unique (Over componentMapKernel)

namespace MainClauses.ArithmeticGeometry.Name
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param MainClauses.ArithmeticGeometry.Joint
open CharactersWithLocalConditions (Fld)
open Lift (U)
open Transfer (Grp)

namespace Fibre

theorem locallyConstant {G Δ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group Δ] (r : G →* Δ) (h : IsOpen (r.ker : Set G)) : IsLocallyConstant r :=
  (IsLocallyConstant.iff_exists_open _).2 fun x => ⟨(fun y => x⁻¹ * y) ⁻¹' r.ker, h.preimage (continuous_const.mul continuous_id), by simp, fun y hy => by
    have : r (x⁻¹ * y) = 1 := hy
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this.symm⟩

theorem exists_restrict {k E E' : Type} [Field k] [Field E] [Field E'] [Algebra k E] [Algebra k E'] (L : IntermediateField k E) [FiniteDimensional k L] [Normal k L] (c : E ≃ₐ[k] E') :
    ∃ r : Gal(E'/k) →* Gal(L/k), IsLocallyConstant r ∧ ∀ g s, r g = s ↔ ∀ a : L, g (c a) = c (s a) := by
  let r : Gal(E'/k) →* Gal(L/k) := (AlgEquiv.restrictNormalHom L).comp c.autCongr.symm.toMonoidHom
  have e (g s) : r g = s ↔ ∀ a : L, g (c a) = c (s a) := AlgEquiv.ext_iff.trans (forall_congr' fun a => by
    rw [Subtype.ext_iff, show ((r g a : L) : E) = c.symm (g (c a)) from AlgEquiv.restrictNormalHom_apply L _ a, c.symm_apply_eq])
  have : FiniteDimensional k (L.map c.toAlgHom) := (L.equivMap c.toAlgHom).toLinearEquiv.finiteDimensional
  refine ⟨r, locallyConstant r (Subgroup.isOpen_mono (fun g hg => ?_) (L.map c.toAlgHom).fixingSubgroup_isOpen), e⟩
  exact (e g 1).2 fun a => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ ⟨a, a.2, rfl⟩

theorem exists_sum (n m : ℕ) : ∃ s : U n × U m →ₜ* U (n + m), (∀ x, unitaryMatrixEigenvalues (s x) = unitaryMatrixEigenvalues x.1 + unitaryMatrixEigenvalues x.2) ∧ ∀ x, s x = 1 → x = 1 := by
  have mul (A A' : Matrix (Fin n) (Fin n) ℂ) (B B' : Matrix (Fin m) (Fin m) ℂ) : sum (A * A') (B * B') = sum A B * sum A' B' := by
    simp [sum, fromBlocks_multiply]
  have one : sum (1 : Matrix (Fin n) (Fin n) ℂ) (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by simp [sum]
  have st (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ) : star (sum A B) = sum (star A) (star B) := by
    simp [sum, star_eq_conjTranspose, fromBlocks_conjTranspose]
  refine ⟨⟨MonoidHom.mk' (fun x => ⟨sum x.1.val x.2.val, mem_unitaryGroup_iff'.2 (by rw [st, ← mul, x.1.2.1, x.2.2.1, one])⟩) fun x y => Subtype.ext (mul _ _ _ _),
    Continuous.subtype_mk (((continuous_subtype_val.comp continuous_fst).matrix_fromBlocks continuous_const continuous_const
      (continuous_subtype_val.comp continuous_snd)).matrix_reindex _ _) _⟩, fun x => ?_, fun x h => ?_⟩
  · show (sum x.1.val x.2.val).charpoly.roots = x.1.val.charpoly.roots + x.2.val.charpoly.roots
    rw [sum, charpoly_reindex, charpoly_fromBlocks_zero₁₂, Polynomial.roots_mul ((charpoly_monic _).mul (charpoly_monic _)).ne_zero]
  · have e : sum x.1.val x.2.val = sum 1 1 := (congrArg Subtype.val h).trans one.symm
    have := fromBlocks_inj.1 ((reindex finSumFinEquiv finSumFinEquiv).injective e)
    exact Prod.ext (Subtype.ext this.1) (Subtype.ext this.2.2.2)

theorem exists_map {D : Datum} {k : Fld} {H H' : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H'] [T2Space H'] (φ : Grp D k →ₜ* H) (ψ : Grp D k →ₜ* H') (s : H →ₜ* H') (e : ∀ z, ψ z = s (φ z)) :
    ∃ π : image φ →ₜ* image ψ, (∀ u, (π u).val = s u.val) ∧ Surjective π := by
  have := compact_image φ
  let π : image φ →ₜ* image ψ := ⟨(s.toMonoidHom.comp (image φ).subtype).codRestrict _ fun u =>
    map_mem_closure (f := s) (x := u.val) (s := Set.range φ) (t := Set.range ψ) s.continuous u.2 (by rintro _ ⟨z, rfl⟩; exact ⟨z, e z⟩), (s.continuous.comp continuous_subtype_val).subtype_mk _⟩
  exact ⟨π, fun _ => rfl, fun y => (dense_toImage ψ).induction_on (p := fun y => y ∈ Set.range π) y (isCompact_range π.continuous).isClosed
    fun z => ⟨toImage φ z, Subtype.ext (e z).symm⟩⟩

end Fibre

theorem s_sum (G : St_generic) : St_sum := fun D k _ n m ρ γ a => by
  have := (G k).1
  have := compact_unitary
  obtain ⟨s, ei, inj⟩ := Fibre.exists_sum n m
  let t := s.comp ((ContinuousMonoidHom.id _).prodMap a)
  obtain ⟨π, e, sj⟩ := Fibre.exists_map (ρ.prod γ) (t.comp (ρ.prod γ)) t fun _ => rfl
  exact ⟨_, π, fun z => ⟨ei _, Subtype.ext (e _)⟩, sj, fun u h => Prod.ext_iff.1 (inj (u.val.1, a u.val.2) ((e u).symm.trans (congrArg Subtype.val h)))⟩

theorem s_fibre (G : St_generic) : St_fibre := fun D k _ n ρ L q c γ F Γ => by
  have := (G k).1
  have := compact_unitary
  have := F.finite
  have := F.galois
  obtain ⟨r, lc, hr⟩ := Fibre.exists_restrict L c
  obtain ⟨j, hj, sj⟩ := Fibre.exists_map (ρ.prod γ) ρ (.fst _ _) fun _ => rfl
  let δ : image (ρ.prod γ) →ₜ* AbsGaloisGroupOf k := ⟨(MonoidHom.snd _ _).comp (image _).subtype, continuous_snd.comp continuous_subtype_val⟩
  have ker : (q.ker : Set (image ρ)) = connectedComponent 1 := Set.ext F.components.2
  have lq := Fibre.locallyConstant q (q.ker.isOpen_of_isClosed_of_finiteIndex (ker ▸ isClosed_connectedComponent))
  have same (u) : q (j u) = r (δ u) := by
    refine (dense_toImage (ρ.prod γ)).induction_on (p := fun u => q (j u) = r (δ u)) u
      (isOpen_compl_iff.1 ((lq.comp_continuous j.continuous).prodMk (lc.comp_continuous δ.continuous) {p | p.1 ≠ p.2})) fun z => ((hr _ _).2 fun a => ?_).symm
    rw [show j (toImage _ z) = toImage ρ z from Subtype.ext (hj _), F.gal]
    exact Γ.apply z a
  have up (y : image ρ) (h : q y = 1) : (y.val, 1) ∈ image (ρ.prod γ) := by
    refine Subgroup.topologicalClosure_minimal _ (t := (image (ρ.prod γ)).comap (MonoidHom.inl (U n) (AbsGaloisGroupOf k))) ((Subgroup.closure_le _).2 ?_)
      (by exact (ρ.prod γ).toMonoidHom.range.isClosed_topologicalClosure.preimage (f := fun u : U n => (u, (1 : AbsGaloisGroupOf k))) (continuous_id.prodMk continuous_const)) ((F.generated y).1 h)
    rintro u ⟨x, t, e⟩
    have g : D.gal (x⁻¹ * D.ι t * x) = 1 := by simp [D.ι_gal]
    let z : Grp D k := ⟨x⁻¹ * D.ι t * x, Subgroup.mem_comap.2 (g ▸ Subgroup.one_mem _)⟩
    refine Subgroup.le_topologicalClosure _ ⟨z, Prod.ext (Subtype.ext (e.trans (mat_coe ρ z)).symm) (AlgEquiv.ext fun b => ?_)⟩
    obtain ⟨a, rfl⟩ := c.surjective b
    exact (Γ.apply z a).trans (congrArg (fun s : GQ => c (s a)) g)
  refine ⟨r, j, δ, fun s => ⟨lc.isClopen_fiber s, Set.ext fun g => hr g s⟩, fun u => ⟨hj u, rfl⟩, sj, ⟨fun g => (Γ.onto g).elim fun z e => ⟨toImage _ z, e⟩, ⟨1, Subgroup.one_mem _⟩, ?_⟩,
    same, fun y h => ⟨⟨_, up y h⟩, rfl, Subtype.ext (hj _)⟩⟩
  have e : Subtype.val '' (componentMapKernel δ : Set (image (ρ.prod γ))) = (fun y : image ρ => (y.val, (1 : AbsGaloisGroupOf k))) '' connectedComponent 1 := by
    refine Set.ext fun p => ⟨?_, ?_⟩
    · rintro ⟨u, h, rfl⟩
      have h : δ u = 1 := h
      exact ⟨j u, (F.components.2 _).1 (by rw [same, h, map_one]), Prod.ext (hj u) h.symm⟩
    · rintro ⟨y, h, rfl⟩
      exact ⟨⟨_, up y ((F.components.2 y).2 h)⟩, rfl, rfl⟩
  refine IsInducing.subtypeVal.isPreconnected_image.1 ((congrArg IsPreconnected e).mpr ?_)
  exact isPreconnected_connectedComponent.image _ (continuous_subtype_val.prodMk continuous_const).continuousOn

end MainClauses.ArithmeticGeometry.Name
