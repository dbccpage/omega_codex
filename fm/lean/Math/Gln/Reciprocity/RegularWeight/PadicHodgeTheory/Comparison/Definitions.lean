import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GlobalReciprocity
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.StableLattice
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.TransportToPlaces
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Statements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.HodgeTateWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Subcharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
section

open DworkFamily.St

namespace RegularReciprocity.PadicHodgeComparison
variable {p n : ℕ} [Fact p.Prime]

theorem crys_iff (H : Subgroup (Γ p)) (ρ : LocalGaloisMatrixFunction p n) : DworkFamily.St.IsCrystallineRep H ρ ↔ PadicHodge.Crys H ρ := Iff.rfl
theorem deRham_iff₂ (H : Subgroup (Γ p)) (ρ : LocalGaloisMatrixFunction p n) : DworkFamily.St.IsDeRhamLocalRep H ρ ↔ PadicHodge.DeR H ρ := Iff.rfl
theorem hasHodgeTateWeights_iff (H : Subgroup (Γ p)) (ρ : LocalGaloisMatrixFunction p n) (γ : Γ p) (M : Multiset ℤ) :
    DworkFamily.St.HasHodgeTateWeightMultiset H ρ γ M ↔ PadicHodge.HasHT H ρ γ M := Iff.rfl
theorem isRepL_iff (H : Subgroup (Γ p)) (ρ : LocalGaloisMatrixFunction p n) : DworkFamily.St.IsContinuousRepOnOpenSubgroup H ρ ↔ PadicHodge.IsRepL H ρ := Iff.rfl
theorem semistable_iff₂ (H : Subgroup (Γ p)) (ρ : LocalGaloisMatrixFunction p n) : RegularReciprocity.St.IsSemistableRep H ρ ↔ PadicHodge.SSt H ρ := Iff.rfl
theorem res_eq (j : Qb →+* Ql p) : DworkFamily.St.res j = PadicHodge.res j := rfl
theorem ind_iff (j : Qb →+* Ql p) (P : Ideal Zb) : DworkFamily.St.Ind j P ↔ PadicHodge.Ind j P := Iff.rfl
theorem locR_eq_locH (j : Qb →+* Ql p) (k : Fld) (P : Ideal Zb) : DworkFamily.St.localGaloisSubgroup j k P = PadicHodge.localGaloisComap j k P := rfl

end RegularReciprocity.PadicHodgeComparison
end
section

open scoped Pointwise
open DworkFamily.St

namespace RegularReciprocity.PadicHodgeComparison
open St
variable {p n : ℕ} [Fact p.Prime]

structure Ctx (p : ℕ) [Fact p.Prime] : Prop where
  law : PadicHodge.T.HodgeTateDeRhamProperties p
  tr : PadicHodge.T.Trans p
  cs : ∀ (n : ℕ) (H : Subgroup (Γ p)) (ρ : LocalGaloisMatrixFunction p n), IsCrystallineRep H ρ → IsSemistableRep H ρ
  ram : ∀ N : Fld, IsFiniteOverRat N → ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Ine P ≤ Gal N

theorem loc_move (C : Ctx p) {H H' : Subgroup (Γ p)} {ρ ρ' : LocalGaloisMatrixFunction p n} (X : GL (Fin n) (PadicAlgClosure p))
    (o : IsOpen (H' : Set (Γ p))) (le : H' ≤ H) (e : ∀ g ∈ H', ρ' g = X * ρ g * X⁻¹) :
    (IsCrystallineRep H ρ → IsCrystallineRep H' ρ') ∧ (IsSemistableRep H ρ → IsSemistableRep H' ρ') ∧
      ∀ M, IsDeRhamLocalRep H ρ ∧ HasHodgeTateWeightMultiset H ρ 1 M → IsDeRhamLocalRep H' ρ' ∧ HasHodgeTateWeightMultiset H' ρ' 1 M := by
  obtain ⟨a, b, c, d, -⟩ := C.law.res n H H' ρ ρ' X 1 o (fun g hg => by simpa using le hg)
    (fun g hg => by simpa using e g hg)
  refine ⟨a, b, fun M h => ⟨c h.1, ?_⟩⟩
  have t := (d (C.law.hodgeTateOfDeRham _ _ _ h.1)).2 1 M
  rw [mul_one] at t
  exact t.1 h.2

theorem loc_desc (C : Ctx p) {H H' : Subgroup (Γ p)} {ρ : LocalGaloisMatrixFunction p n} (o : IsOpen (H' : Set (Γ p)))
    (le : H' ≤ H) (r : IsContinuousRepOnOpenSubgroup H ρ) {M : Multiset ℤ} (h : IsDeRhamLocalRep H' ρ ∧ HasHodgeTateWeightMultiset H' ρ 1 M) :
    IsDeRhamLocalRep H ρ ∧ HasHodgeTateWeightMultiset H ρ 1 M := by
  have d : IsDeRhamLocalRep H ρ := (C.law.desc n H H' ρ le r).1 h.1
  refine ⟨d, ?_⟩
  obtain ⟨-, -, -, e, -⟩ := C.law.res n H H' ρ ρ 1 1 o (fun g hg => by simpa using le hg)
    (fun g hg => by simp)
  have t := (e (C.law.hodgeTateOfDeRham _ _ _ d)).2 1 M
  rw [mul_one] at t
  exact t.2 h.2

theorem mem_locR {j : Qb →+* Ql p} {k : Fld} {P : Ideal Zb} {g : Γ p} :
    g ∈ localGaloisSubgroup j k P ↔ res j g ∈ DecompositionGroupAt P ∧ res j g ∈ Gal k := Iff.rfl

theorem mem_gal {k : Fld} {g : AbsGaloisRat} : g ∈ Gal k ↔ ∀ x ∈ k, g x = x := by
  rw [Gal, IntermediateField.mem_fixingSubgroup_iff]

theorem gal_anti {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k := fun _ hg =>
  mem_gal.2 fun x hx => mem_gal.1 hg x (h hx)

theorem ind_max (C : Ctx p) {j : Qb →+* Ql p} {P : Ideal Zb} (h : Ind j P) :
    P.IsMaximal ∧ (p : Zb) ∈ P := by
  obtain ⟨Q, m, q, hQ⟩ := C.tr.ind j
  obtain rfl : P = Q := Ideal.ext fun x => (h x).trans (hQ x).symm
  exact ⟨m, q⟩

theorem open_loc (C : Ctx p) {j : Qb →+* Ql p} {P : Ideal Zb} (k : Fld) (h : Ind j P) (fd : IsFiniteOverRat k) :
    IsOpen (localGaloisSubgroup j k P : Set (Γ p)) := (C.tr.op P j k h fd).1

theorem isRepL_of (C : Ctx p) {F : Fld} {P : Ideal Zb} {j : Qb →+* Ql p} {ρ : Rep p n} (fd : IsFiniteOverRat F)
    (h : Ind j P) (r : IsRep F ρ) : IsContinuousRepOnOpenSubgroup (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) := by
  refine ⟨open_loc C F h fd, fun a ha b hb => ?_, ?_⟩
  · change ρ (res j (a * b)) = ρ (res j a) * ρ (res j b)
    rw [map_mul]
    exact r.1 _ (mem_locR.1 ha).2 _ (mem_locR.1 hb).2
  · exact r.2.comp (C.tr.inj j).2.1.continuousOn fun g hg => (mem_locR.1 hg).2

theorem res_spec' (j : Qb →+* Ql p) (γ : Γ p) (x : Qb) : j (res j γ x) = γ (j x) := PadicHodge.res_spec j γ x

theorem res_comp' (j : Qb →+* Ql p) (s : AbsGaloisRat) (γ : Γ p) :
    res (j.comp (s : Qb →+* Qb)) γ = s⁻¹ * res j γ * s :=
  AlgEquiv.ext fun x => (j.comp (s : Qb →+* Qb)).injective (by
    rw [res_spec']; simp [res_spec'])

theorem ind_comp {j : Qb →+* Ql p} {P : Ideal Zb} (h : Ind j P) (s : AbsGaloisRat) :
    Ind (j.comp (s : Qb →+* Qb)) (s⁻¹ • P) := fun x => by
  rw [Ideal.mem_inv_pointwise_smul_iff, h]; rfl

theorem dec_conj {P : Ideal Zb} {g : AbsGaloisRat} (s : AbsGaloisRat) (h : g ∈ DecompositionGroupAt P) : s⁻¹ * g * s ∈ DecompositionGroupAt (s⁻¹ • P) := by
  have h' : g • P = P := h
  change (s⁻¹ * g * s) • (s⁻¹ • P) = s⁻¹ • P
  rw [mul_smul, mul_smul, smul_inv_smul, h']

theorem conj_mem_inertia_smul₇ {P : Ideal Zb} {g : AbsGaloisRat} (s : AbsGaloisRat) (h : g ∈ Ine P) : s⁻¹ * g * s ∈ Ine (s⁻¹ • P) := by
  have h' : ∀ x : Zb, g • x - x ∈ P := h
  change ∀ x : Zb, (s⁻¹ * g * s) • x - x ∈ s⁻¹ • P
  intro x
  rw [Ideal.mem_inv_pointwise_smul_iff, smul_sub, mul_smul, mul_smul, smul_smul s s⁻¹, mul_inv_cancel, one_smul]
  exact h' _

theorem nat_smul (s : AbsGaloisRat) (q : ℕ) : s • (q : Zb) = q := map_natCast (MulSemiringAction.toRingHom AbsGaloisRat Zb s) q

theorem off_conj {P : Ideal Zb} {B : Finset ℕ} (s : AbsGaloisRat) (h : Off B P) : Off B (s⁻¹ • P) := fun q hq pq c => by
  rw [Ideal.mem_inv_pointwise_smul_iff, nat_smul] at c
  exact h q hq pq c

theorem gal_map (F : Fld) (s : AbsGaloisRat) {g : AbsGaloisRat} (h : g ∈ Gal (F.map (s : Qb →ₐ[ℚ] Qb))) : s⁻¹ * g * s ∈ Gal F :=
  mem_gal.2 fun x hx => by
    have := mem_gal.1 h (s x) ⟨x, hx, rfl⟩
    simp [AlgEquiv.mul_apply, this]

theorem fin_map (F : Fld) (s : AbsGaloisRat) (fd : IsFiniteOverRat F) : IsFiniteOverRat (F.map (s : Qb →ₐ[ℚ] Qb)) :=
  (IntermediateField.intermediateFieldMap s F).toLinearEquiv.finiteDimensional

theorem mv_loc (C : Ctx p) {K K' : Fld} {s : AbsGaloisRat} {X : GL (Fin n) (PadicAlgClosure p)} {ρ ρ' : Rep p n}
    {j : Qb →+* Ql p} {P : Ideal Zb} (fd : IsFiniteOverRat K') (h : Ind j P)
    (hG : ∀ g ∈ Gal K', s⁻¹ * g * s ∈ Gal K) (hρ : ∀ g ∈ Gal K', ρ' g = X * ρ (s⁻¹ * g * s) * X⁻¹) :
    (IsCrystallineRep (localGaloisSubgroup (j.comp (s : Qb →+* Qb)) K (s⁻¹ • P)) (pullbackToLocalGalois (j.comp (s : Qb →+* Qb)) ρ) →
      IsCrystallineRep (localGaloisSubgroup j K' P) (pullbackToLocalGalois j ρ')) ∧
    (IsSemistableRep (localGaloisSubgroup (j.comp (s : Qb →+* Qb)) K (s⁻¹ • P)) (pullbackToLocalGalois (j.comp (s : Qb →+* Qb)) ρ) →
      IsSemistableRep (localGaloisSubgroup j K' P) (pullbackToLocalGalois j ρ')) ∧
    ∀ M, IsDeRhamLocalRep (localGaloisSubgroup (j.comp (s : Qb →+* Qb)) K (s⁻¹ • P)) (pullbackToLocalGalois (j.comp (s : Qb →+* Qb)) ρ) ∧
        HasHodgeTateWeightMultiset (localGaloisSubgroup (j.comp (s : Qb →+* Qb)) K (s⁻¹ • P)) (pullbackToLocalGalois (j.comp (s : Qb →+* Qb)) ρ) 1 M →
      IsDeRhamLocalRep (localGaloisSubgroup j K' P) (pullbackToLocalGalois j ρ') ∧ HasHodgeTateWeightMultiset (localGaloisSubgroup j K' P) (pullbackToLocalGalois j ρ') 1 M :=
  loc_move C X (open_loc C K' h fd)
    (fun g hg => mem_locR.2 (by
      rw [res_comp']
      exact ⟨dec_conj s (mem_locR.1 hg).1, hG _ (mem_locR.1 hg).2⟩))
    (fun g hg => by
      change ρ' (res j g) = X * ρ (res (j.comp (s : Qb →+* Qb)) g) * X⁻¹
      rw [res_comp']
      exact hρ _ (mem_locR.1 hg).2)

end RegularReciprocity.PadicHodgeComparison
end
section

open scoped Pointwise
open DworkFamily.St

namespace RegularReciprocity.PadicHodgeComparison
open St
variable {p n : ℕ} [Fact p.Prime]

theorem rep_move {F F' : Fld} {s : AbsGaloisRat} {X : GL (Fin n) (PadicAlgClosure p)} {ρ ρ' : Rep p n} (r : IsRep F ρ)
    (hG : ∀ g ∈ Gal F', s⁻¹ * g * s ∈ Gal F) (hρ : ∀ g ∈ Gal F', ρ' g = X * ρ (s⁻¹ * g * s) * X⁻¹) :
    IsRep F' ρ' := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · have e : s⁻¹ * (a * b) * s = (s⁻¹ * a * s) * (s⁻¹ * b * s) := by group
    rw [hρ _ (mul_mem ha hb), hρ _ ha, hρ _ hb, e, r.1 _ (hG _ ha) _ (hG _ hb)]
    group
  · have c : Continuous fun g : AbsGaloisRat => s⁻¹ * g * s := by fun_prop
    have h1 : ContinuousOn (fun g : AbsGaloisRat => (ρ (s⁻¹ * g * s)).val) (Gal F' : Set AbsGaloisRat) :=
      r.2.comp c.continuousOn fun g hg => hG g hg
    have h2 : ContinuousOn (fun g : AbsGaloisRat => X.val * (ρ (s⁻¹ * g * s)).val * (X⁻¹ : GL (Fin n) (PadicAlgClosure p)).val)
        (Gal F' : Set AbsGaloisRat) := (continuousOn_const.mul h1).mul continuousOn_const
    refine h2.congr fun g hg => ?_
    simp [hρ g hg]

theorem geo_move (C : Ctx p) {k : Kind} {F F' : Fld} {s : AbsGaloisRat} {X : GL (Fin n) (PadicAlgClosure p)} {μ μ' : HTw p}
    {ρ ρ' : Rep p n} (fd' : IsFiniteOverRat F') (hG : ∀ g ∈ Gal F', s⁻¹ * g * s ∈ Gal F)
    (hρ : ∀ g ∈ Gal F', ρ' g = X * ρ (s⁻¹ * g * s) * X⁻¹)
    (hμ : ∀ j, μ' j = μ (j.comp (s : Qb →+* Qb))) (h : Geo k F μ ρ) : Geo k F' μ' ρ' where
  rep := rep_move h.rep hG hρ
  unr := by
    obtain ⟨B, hB⟩ := h.unr
    refine ⟨B, fun P m o g hg => ?_⟩
    have m' : (s⁻¹ • P).IsMaximal := by
      exact Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv AbsGaloisRat Zb s⁻¹)
    have := hB (s⁻¹ • P) m' (off_conj s o) _ ⟨conj_mem_inertia_smul₇ s hg.1, hG _ hg.2⟩
    rw [hρ g hg.2, this]
    simp
  loc P m q := by
    have m' : (s⁻¹ • P).IsMaximal := by
      exact Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv AbsGaloisRat Zb s⁻¹)
    have q' : (p : Zb) ∈ s⁻¹ • P := by
      rw [Ideal.mem_inv_pointwise_smul_iff, nat_smul]; exact q
    obtain ⟨a, b⟩ := h.loc _ m' q'
    have sup : ∀ K : Fld, IsFiniteOverRat K → IsFiniteOverRat (K.map (s : Qb →ₐ[ℚ] Qb) ⊔ F') := fun K f =>
      have := fin_map K s f
      IntermediateField.finiteDimensional_sup _ _
    have g1 : ∀ K : Fld, ∀ g ∈ Gal (K.map (s : Qb →ₐ[ℚ] Qb) ⊔ F'), s⁻¹ * g * s ∈ Gal K := fun K g hg =>
      gal_map K s (gal_anti le_sup_left hg)
    have g2 : ∀ K : Fld, ∀ g ∈ Gal (K.map (s : Qb →ₐ[ℚ] Qb) ⊔ F'), ρ' g = X * ρ (s⁻¹ * g * s) * X⁻¹ :=
      fun K g hg => hρ g (gal_anti le_sup_right hg)
    refine ⟨?_, fun j hj => ?_⟩
    · cases k <;> dsimp only [LocAt] at a ⊢
      · obtain ⟨K, l, f, c⟩ := a
        exact ⟨_, le_sup_right, sup K f, fun j hj =>
          (mv_loc C (sup K f) hj (g1 K) (g2 K)).1 (c _ (ind_comp hj s))⟩
      · obtain ⟨K, l, f, c⟩ := a
        exact ⟨_, le_sup_right, sup K f, fun j hj =>
          (mv_loc C (sup K f) hj (g1 K) (g2 K)).2.1 (c _ (ind_comp hj s))⟩
    · rw [hμ]
      exact (mv_loc C fd' hj hG hρ).2.2 _ (b _ (ind_comp hj s))
  card j := by rw [hμ]; exact h.card _

theorem geo_desc (C : Ctx p) {k : Kind} {F L : Fld} {μ : HTw p} {ρ : Rep p n} (fL : IsFiniteOverRat L) (le : F ≤ L)
    (r : IsRep F ρ) (h : Geo k L μ ρ) : Geo k F μ ρ where
  rep := r
  unr := by
    obtain ⟨B₁, h₁⟩ := h.unr
    obtain ⟨B₂, h₂⟩ := C.ram L fL
    refine ⟨B₁ ∪ B₂, fun P m o g hg => h₁ P m (fun q hq => o q (Finset.mem_union_left _ hq)) g
      ⟨hg.1, h₂ P m (fun q hq => o q (Finset.mem_union_right _ hq)) hg.1⟩⟩
  loc P m q := by
    have fF : IsFiniteOverRat F := FiniteDimensional.of_injective (IntermediateField.inclusion le).toLinearMap
      (IntermediateField.inclusion le).injective
    obtain ⟨a, b⟩ := h.loc P m q
    refine ⟨?_, fun j hj => loc_desc C (open_loc C L hj fL)
      (fun g hg => mem_locR.2 ⟨(mem_locR.1 hg).1, gal_anti le (mem_locR.1 hg).2⟩)
      (isRepL_of C fF hj r) (b j hj)⟩
    cases k <;> dsimp only [LocAt] at a ⊢
    · obtain ⟨K, l, f, c⟩ := a
      exact ⟨K, le.trans l, f, c⟩
    · obtain ⟨K, l, f, c⟩ := a
      exact ⟨K, le.trans l, f, c⟩
  card := h.card

theorem geo_weights_unique (C : Ctx p) {k k' : Kind} {F : Fld} {μ μ' : HTw p} {ρ : Rep p n} (h : Geo k F μ ρ)
    (h' : Geo k' F μ' ρ) : μ = μ' := funext fun j => by
  obtain ⟨P, m, q, hj⟩ := C.tr.ind j
  exact Multiset.ext.2 fun i => (((h.loc P m q).2 j hj).2 i).trans (((h'.loc P m q).2 j hj).2 i).symm

theorem exists_comp' (j j' : Qb →+* Ql p) : ∃ s : AbsGaloisRat, j' = j.comp (s : Qb →+* Qb) := by
  let _ := j.toAlgebra
  exact ⟨j'.toRatAlgHom.restrictNormal' Qb,
    RingHom.ext fun x => (j'.toRatAlgHom.restrictNormal_commutes Qb x).symm⟩

theorem geo_weights_eq_of_eqOn_field (C : Ctx p) {k : Kind} {F : Fld} {μ : HTw p} {ρ : Rep p n} (fd : IsFiniteOverRat F) (h : Geo k F μ ρ)
    {j j' : Qb →+* Ql p} (e : ∀ x ∈ F, j x = j' x) : μ j = μ j' := by
  obtain ⟨s, rfl⟩ := exists_comp' j j'
  have hs : s ∈ Gal F := mem_gal.2 fun x hx => j.injective (e x hx).symm
  have hc : ∀ g ∈ Gal F, s⁻¹ * g * s ∈ Gal F := fun g hg => mul_mem (mul_mem (inv_mem hs) hg) hs
  have g : Geo k F (fun j => μ (j.comp (s : Qb →+* Qb))) ρ := geo_move C (s := s) (X := ρ s) fd hc
    (fun g hg => by
      have a := h.rep.1 s hs _ (hc g hg)
      have b := h.rep.1 g hg s hs
      have c : s * (s⁻¹ * g * s) = g * s := by group
      rw [c, b] at a
      rw [← a]; group)
    (fun _ => rfl) h
  exact congrFun (geo_weights_unique C h g) j

theorem geo_kind (C : Ctx p) {k : Kind} {F : Fld} {μ : HTw p} {ρ : Rep p n} (h : Geo .pcr F μ ρ) : Geo k F μ ρ where
  rep := h.rep
  unr := h.unr
  loc P m q := by
    obtain ⟨a, b⟩ := h.loc P m q
    refine ⟨?_, b⟩
    cases k <;> dsimp only [LocAt] at a ⊢
    · exact a
    · obtain ⟨K, l, f, c⟩ := a
      exact ⟨K, l, f, fun j hj => C.cs _ _ _ (c j hj)⟩
  card := h.card

theorem geo_deRham_of_geo {k : Kind} {F : Fld} {μ : HTw p} {ρ : Rep p n} (h : Geo k F μ ρ) : Geo .dR F μ ρ where
  rep := h.rep
  unr := h.unr
  loc P m q := ⟨trivial, (h.loc P m q).2⟩
  card := h.card

end RegularReciprocity.PadicHodgeComparison
end
section

open DworkFamily.St

namespace RegularReciprocity
open St

theorem PadicHodgeComparison.ctx (p : ℕ) [Fact p.Prime] : PadicHodgeComparison.Ctx p where
  law := PadicHodge.local_admissibility_laws p
  tr := PadicHodge.trans p
  cs _ _ _ h := PadicHodge.semistable_of_crystalline h
  ram _ f := AutomorphicRepresentationsGL.ae_Ine_le_gal f

theorem hRes : GeometricRestriction := fun p _ _ _ _ _ _ _ _ le h =>
  PadicHodgeComparison.geo_move (PadicHodgeComparison.ctx p) (s := 1) (X := 1) ‹_›
    (fun g hg => by simpa using PadicHodgeComparison.gal_anti le hg) (fun g _ => by simp) (fun j => by
      have : ((1 : AbsGaloisRat) : Qb →+* Qb) = RingHom.id Qb := rfl
      rw [this, RingHom.comp_id]) h

theorem hIso : GeometricIsoInvariance := fun p _ _ _ _ _ _ _ f ⟨X, e⟩ h =>
  PadicHodgeComparison.geo_move (PadicHodgeComparison.ctx p) (s := 1) (X := X) f (fun g hg => by simpa using hg)
    (fun g hg => by simpa using e g hg) (fun j => by
      have : ((1 : AbsGaloisRat) : Qb →+* Qb) = RingHom.id Qb := rfl
      rw [this, RingHom.comp_id]) h

theorem hDesc : GeometricDescent := fun p _ _ _ _ _ _ _ fL le r h => PadicHodgeComparison.geo_desc (PadicHodgeComparison.ctx p) fL le r h

theorem hConj : GeometricConjugation := fun p _ _ _ _ _ s _ _ _ f' m h =>
  PadicHodgeComparison.geo_move (PadicHodgeComparison.ctx p) (s := s) (X := 1) f' (fun g hg => (m g).1 hg)
    (fun g _ => by simp [conjugateRep]) (fun _ => rfl) h

theorem hUniq : HodgeTateWeightsUnique₂ := fun p _ _ _ _ _ _ _ _ f h h' =>
  ⟨PadicHodgeComparison.geo_weights_unique (PadicHodgeComparison.ctx p) h h', fun _ _ e => PadicHodgeComparison.geo_weights_eq_of_eqOn_field (PadicHodgeComparison.ctx p) f h e⟩

theorem hKind : GeometricKindImplications := fun p _ _ _ _ _ _ _ =>
  ⟨PadicHodgeComparison.geo_kind (PadicHodgeComparison.ctx p), PadicHodgeComparison.geo_deRham_of_geo⟩

end RegularReciprocity
end
section

open scoped Matrix Kronecker
open DworkFamily.St Matrix

namespace RegularReciprocity.LocalRepRestriction
open St PadicHodgeComparison
variable {p n m : ℕ} [Fact p.Prime]

structure SL (p : ℕ) [Fact p.Prime] : Prop where
  tens : ∀ n m (H : Subgroup (Γ p)) (ρ : LocalGaloisMatrixFunction p n) (σ : LocalGaloisMatrixFunction p m) (τ : LocalGaloisMatrixFunction p (n * m)),
    (∀ g ∈ H, (τ g).val = reindex finProdFinEquiv finProdFinEquiv ((ρ g).val ⊗ₖ (σ g).val)) →
    IsSemistableRep H ρ → IsSemistableRep H σ → IsSemistableRep H τ
  dual : ∀ n (H : Subgroup (Γ p)) (ρ τ : LocalGaloisMatrixFunction p n), (∀ g ∈ H, (τ g).val = (ρ g)⁻¹.valᵀ) →
    IsSemistableRep H ρ → IsSemistableRep H τ

theorem rep_one_eq {F : Fld} {ρ : Rep p n} (r : IsRep F ρ) : ρ 1 = 1 := by
  have := r.1 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at this
  simpa using this

theorem rep_inv_eq {F : Fld} {ρ : Rep p n} (r : IsRep F ρ) {g : AbsGaloisRat} (hg : g ∈ Gal F) : ρ g⁻¹ = (ρ g)⁻¹ := by
  have := r.1 g hg g⁻¹ (inv_mem hg)
  rw [mul_inv_cancel, rep_one_eq r] at this
  exact eq_inv_of_mul_eq_one_right this.symm

theorem rep_tens {F : Fld} {ρ : Rep p n} {σ : Rep p m} {τ : Rep p (n * m)} (e : IsTens (Gal F) ρ σ τ)
    (h : IsRep F ρ) (h' : IsRep F σ) : IsRep F τ := by
  refine ⟨fun a ha b hb => Units.ext ?_, ContinuousOn.congr ?_ e⟩
  · simp [e _ (mul_mem ha hb), e a ha, e b hb, h.1 a ha b hb, h'.1 a ha b hb, mul_kronecker_mul]
  · refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    exact (continuousOn_pi.1 (continuousOn_pi.1 h.2 _) _).mul
      (continuousOn_pi.1 (continuousOn_pi.1 h'.2 _) _)

theorem rep_dual {F : Fld} {ρ τ : Rep p n} (e : IsDual (Gal F) ρ τ) (h : IsRep F ρ) : IsRep F τ := by
  refine ⟨fun a ha b hb => Units.ext ?_, ContinuousOn.congr (f := fun g => (ρ g⁻¹).valᵀ) ?_
    fun g hg => by simp only [e g hg, rep_inv_eq h hg]⟩
  · rw [Units.val_mul, e _ (mul_mem ha hb), e a ha, e b hb, h.1 a ha b hb, _root_.mul_inv_rev,
      Units.val_mul, transpose_mul]
  · exact (continuous_id.matrix_transpose).comp_continuousOn
      (h.2.comp continuous_inv.continuousOn fun g hg => inv_mem hg)

theorem unr_tens {F : Fld} {ρ : Rep p n} {σ : Rep p m} {τ : Rep p (n * m)} (e : IsTens (Gal F) ρ σ τ)
    (h : IsUnramifiedAlmostEverywhere F ρ) (h' : IsUnramifiedAlmostEverywhere F σ) : IsUnramifiedAlmostEverywhere F τ := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨B', hB'⟩ := h'
  refine ⟨B ∪ B', fun P mP o g hg => Units.ext ?_⟩
  have o1 : Off B P := fun q hq => o q (Finset.mem_union_left _ hq)
  have o2 : Off B' P := fun q hq => o q (Finset.mem_union_right _ hq)
  rw [e g hg.2, hB P mP o1 g hg, hB' P mP o2 g hg]
  simp

theorem unr_dual {F : Fld} {ρ τ : Rep p n} (e : IsDual (Gal F) ρ τ) (h : IsUnramifiedAlmostEverywhere F ρ) : IsUnramifiedAlmostEverywhere F τ := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun P mP o g hg => Units.ext ?_⟩
  rw [e g hg.2, hB P mP o g hg]
  simp

theorem loc_le {K K' : Fld} (le : K ≤ K') {j : Qb →+* Ql p} {P : Ideal Zb} : localGaloisSubgroup j K' P ≤ localGaloisSubgroup j K P :=
  fun _ hg => mem_locR.2 ⟨(mem_locR.1 hg).1, gal_anti le (mem_locR.1 hg).2⟩

theorem res_cs (C : Ctx p) {K K' : Fld} (le : K ≤ K') (fd : IsFiniteOverRat K') {j : Qb →+* Ql p} {P : Ideal Zb}
    (hj : Ind j P) {ρ : Rep p n} :
    (IsCrystallineRep (localGaloisSubgroup j K P) (pullbackToLocalGalois j ρ) → IsCrystallineRep (localGaloisSubgroup j K' P) (pullbackToLocalGalois j ρ)) ∧
      (IsSemistableRep (localGaloisSubgroup j K P) (pullbackToLocalGalois j ρ) → IsSemistableRep (localGaloisSubgroup j K' P) (pullbackToLocalGalois j ρ)) :=
  let h := loc_move C (ρ := pullbackToLocalGalois j ρ) (ρ' := pullbackToLocalGalois j ρ) 1 (open_loc C K' hj fd) (loc_le le)
    (fun g _ => by simp)
  ⟨h.1, h.2.1⟩

theorem fd_sup {K K' : Fld} (f : IsFiniteOverRat K) (f' : IsFiniteOverRat K') : IsFiniteOverRat (K ⊔ K') := by
  have := f; have := f'
  exact IntermediateField.finiteDimensional_sup _ _

end RegularReciprocity.LocalRepRestriction
end
section

open scoped Matrix Kronecker
open DworkFamily.St Matrix

namespace RegularReciprocity.LocalRepRestriction
open St PadicHodgeComparison
variable {p n m : ℕ} [Fact p.Prime]

theorem pull_tens {F F' : Fld} (le : F ≤ F') {j : Qb →+* Ql p} {P : Ideal Zb} {ρ : Rep p n} {σ : Rep p m}
    {τ : Rep p (n * m)} (e : IsTens (Gal F) ρ σ τ) : ∀ g ∈ localGaloisSubgroup j F' P, (pullbackToLocalGalois j τ g).val =
      reindex finProdFinEquiv finProdFinEquiv ((pullbackToLocalGalois j ρ g).val ⊗ₖ (pullbackToLocalGalois j σ g).val) :=
  fun _ hg => e _ (gal_anti le (mem_locR.1 hg).2)

theorem pull_dual {F F' : Fld} (le : F ≤ F') {j : Qb →+* Ql p} {P : Ideal Zb} {ρ τ : Rep p n}
    (e : IsDual (Gal F) ρ τ) : ∀ g ∈ localGaloisSubgroup j F' P, (pullbackToLocalGalois j τ g).val = (pullbackToLocalGalois j ρ g)⁻¹.valᵀ :=
  fun _ hg => e _ (gal_anti le (mem_locR.1 hg).2)

theorem loc_tens (C : Ctx p) (S : SL p) {k : Kind} {F : Fld} {P : Ideal Zb} {ρ : Rep p n} {σ : Rep p m}
    {τ : Rep p (n * m)} (e : IsTens (Gal F) ρ σ τ) (h : LocAt k F P ρ) (h' : LocAt k F P σ) :
    LocAt k F P τ := by
  cases k <;> dsimp only [LocAt] at h h' ⊢
  · obtain ⟨K, l, f, c⟩ := h
    obtain ⟨K', l', f', c'⟩ := h'
    refine ⟨K ⊔ K', le_trans l le_sup_left, fd_sup f f', fun j hj => ?_⟩
    exact (C.law.tens n m _ _ _ _ (pull_tens (le_trans l le_sup_left) e)).1
      ((res_cs C le_sup_left (fd_sup f f') hj).1 (c j hj)) ((res_cs C le_sup_right (fd_sup f f') hj).1 (c' j hj))
  · obtain ⟨K, l, f, c⟩ := h
    obtain ⟨K', l', f', c'⟩ := h'
    refine ⟨K ⊔ K', le_trans l le_sup_left, fd_sup f f', fun j hj => ?_⟩
    exact S.tens n m _ _ _ _ (pull_tens (le_trans l le_sup_left) e)
      ((res_cs C le_sup_left (fd_sup f f') hj).2 (c j hj)) ((res_cs C le_sup_right (fd_sup f f') hj).2 (c' j hj))

theorem loc_dual (C : Ctx p) (S : SL p) {k : Kind} {F : Fld} {P : Ideal Zb} {ρ τ : Rep p n}
    (e : IsDual (Gal F) ρ τ) (h : LocAt k F P ρ) : LocAt k F P τ := by
  cases k <;> dsimp only [LocAt] at h ⊢
  · obtain ⟨K, l, f, c⟩ := h
    exact ⟨K, l, f, fun j hj => (C.law.dual n _ _ _ (pull_dual l e)).1 (c j hj)⟩
  · obtain ⟨K, l, f, c⟩ := h
    exact ⟨K, l, f, fun j hj => S.dual n _ _ _ (pull_dual l e) (c j hj)⟩

theorem deRham_hasHT_tensor (C : Ctx p) {F : Fld} {P : Ideal Zb} {j : Qb →+* Ql p} {ρ : Rep p n} {σ : Rep p m}
    {τ : Rep p (n * m)} (e : IsTens (Gal F) ρ σ τ) {M M' : Multiset ℤ}
    (h : IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) ∧ HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) 1 M)
    (h' : IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j σ) ∧ HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j σ) 1 M') :
    IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j τ) ∧ HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j τ) 1 (pairwiseSums M M') := by
  obtain ⟨-, d, t⟩ := C.law.tens n m _ _ _ _ (pull_tens le_rfl e)
  exact ⟨d h.1 h'.1, (t (C.law.hodgeTateOfDeRham _ _ _ h.1) (C.law.hodgeTateOfDeRham _ _ _ h'.1)).2 1 M M' h.2 h'.2⟩

theorem deRham_hasHT_dual (C : Ctx p) {F : Fld} {P : Ideal Zb} {j : Qb →+* Ql p} {ρ τ : Rep p n}
    (e : IsDual (Gal F) ρ τ) {M : Multiset ℤ}
    (h : IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) ∧ HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) 1 M) :
    IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j τ) ∧ HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j τ) 1 (M.map (- ·)) := by
  obtain ⟨-, d, t⟩ := C.law.dual n _ _ _ (pull_dual le_rfl e)
  exact ⟨d h.1, (t (C.law.hodgeTateOfDeRham _ _ _ h.1)).2 1 M h.2⟩

theorem geo_tens (C : Ctx p) (S : SL p) {k : Kind} {F : Fld} {μ ν : HTw p} {ρ : Rep p n} {σ : Rep p m}
    {τ : Rep p (n * m)} (e : IsTens (Gal F) ρ σ τ) (h : Geo k F μ ρ) (h' : Geo k F ν σ) :
    Geo k F (fun j => pairwiseSums (μ j) (ν j)) τ where
  rep := rep_tens e h.rep h'.rep
  unr := unr_tens e h.unr h'.unr
  loc P mP q := ⟨loc_tens C S e (h.loc P mP q).1 (h'.loc P mP q).1, fun j hj =>
    deRham_hasHT_tensor C e ((h.loc P mP q).2 j hj) ((h'.loc P mP q).2 j hj)⟩
  card j := by
    simp [pairwiseSums, Multiset.card_bind, h.card j, h'.card j]

theorem geo_dual (C : Ctx p) (S : SL p) {k : Kind} {F : Fld} {μ : HTw p} {ρ τ : Rep p n}
    (e : IsDual (Gal F) ρ τ) (h : Geo k F μ ρ) : Geo k F (fun j => (μ j).map (- ·)) τ where
  rep := rep_dual e h.rep
  unr := unr_dual e h.unr
  loc P mP q := ⟨loc_dual C S e (h.loc P mP q).1, fun j hj => deRham_hasHT_dual C e ((h.loc P mP q).2 j hj)⟩
  card j := by simp [h.card j]

end RegularReciprocity.LocalRepRestriction
end
section

open scoped Matrix Kronecker
open DworkFamily.St Matrix

namespace RegularReciprocity.LocalRepRestriction
open St PadicHodgeComparison
variable {p n m : ℕ} [Fact p.Prime]

theorem loc_kind (C : Ctx p) {k : Kind} {F : Fld} {P : Ideal Zb} {ρ : Rep p n} (h : LocAt .pcr F P ρ) :
    LocAt k F P ρ := by
  cases k
  · exact h
  · obtain ⟨K, l, f, c⟩ := h
    exact ⟨K, l, f, fun j hj => C.cs _ _ _ (c j hj)⟩
  · trivial

theorem geo_of_geo_potCrystalline (C : Ctx p) {k : Kind} {F : Fld} {μ : HTw p} {ρ : Rep p n} (h : Geo .pcr F μ ρ) :
    Geo k F μ ρ := ⟨h.rep, h.unr, fun P mP q => ⟨loc_kind C (h.loc P mP q).1, (h.loc P mP q).2⟩, h.card⟩

theorem geo_congr (C : Ctx p) {k : Kind} {F : Fld} {μ : HTw p} {ρ ρ' : Rep p n} (fd : IsFiniteOverRat F)
    (e : ∀ g ∈ Gal F, ρ' g = ρ g) (h : Geo k F μ ρ) : Geo k F μ ρ' := by
  have em : ∀ {K : Fld}, F ≤ K → ∀ {j : Qb →+* Ql p} {P : Ideal Zb}, ∀ g ∈ localGaloisSubgroup j K P,
      pullbackToLocalGalois j ρ' g = 1 * pullbackToLocalGalois j ρ g * 1⁻¹ := fun l _ _ g hg => by
    simp [pullbackToLocalGalois, e _ (gal_anti l (mem_locR.1 hg).2)]
  refine ⟨⟨fun a ha b hb => ?_, h.rep.2.congr fun g hg => by simp only [e g hg]⟩, ?_, fun P mP q => ?_, h.card⟩
  · rw [e _ (mul_mem ha hb), e a ha, e b hb]; exact h.rep.1 a ha b hb
  · obtain ⟨B, hB⟩ := h.unr
    exact ⟨B, fun P mP o g hg => by rw [e g hg.2]; exact hB P mP o g hg⟩
  · obtain ⟨a, b⟩ := h.loc P mP q
    refine ⟨?_, fun j hj => (loc_move C 1 (open_loc C F hj fd) le_rfl (em le_rfl)).2.2 _ (b j hj)⟩
    cases k <;> dsimp only [LocAt] at a ⊢
    · obtain ⟨K, l, f, c⟩ := a
      exact ⟨K, l, f, fun j hj => (loc_move C 1 (open_loc C K hj f) le_rfl (em l)).1 (c j hj)⟩
    · obtain ⟨K, l, f, c⟩ := a
      exact ⟨K, l, f, fun j hj => (loc_move C 1 (open_loc C K hj f) le_rfl (em l)).2.1 (c j hj)⟩

theorem geo_cast (C : Ctx p) {k : Kind} {F : Fld} {μ : HTw p} (hm : m = n) {ρ : Rep p m} {ρ' : Rep p n}
    (fd : IsFiniteOverRat F) (e : ∀ g ∈ Gal F, (ρ' g).val = reindex (finCongr hm) (finCongr hm) (ρ g).val)
    (h : Geo k F μ ρ) : Geo k F μ ρ' := by
  subst hm
  exact geo_congr C fd (fun g hg => Units.ext (by rw [e g hg]; simp)) h

noncomputable def tw1 (χ : AbsGaloisRat → (Ql p)ˣ) (ρ : Rep p n) : Rep p (1 * n) := fun g =>
  Units.map (reindexAlgEquiv (Ql p) (Ql p) (finCongr (Nat.one_mul n).symm)).toRingEquiv.toMonoidHom
    (twRep χ ρ g)

theorem finProdFinEquiv_symm_snd_one_mul (i : Fin (1 * n)) : (finProdFinEquiv.symm i).2 = Fin.cast (Nat.one_mul n) i := by
  rw [finProdFinEquiv_symm_apply]
  ext
  simp [Fin.modNat, Nat.mod_eq_of_lt (by simpa using i.2 : (i : ℕ) < n)]

theorem tw1_eq_kronecker (χ : AbsGaloisRat → (Ql p)ˣ) (ρ : Rep p n) (g : AbsGaloisRat) : (tw1 χ ρ g).val =
    reindex finProdFinEquiv finProdFinEquiv ((chRep χ g).val ⊗ₖ (ρ g).val) := by
  ext i k
  have mn : ∀ i : Fin (1 * n), i.modNat = Fin.cast (Nat.one_mul n) i := fun i => by
    simpa [finProdFinEquiv_symm_apply] using finProdFinEquiv_symm_snd_one_mul i
  simp [tw1, twRep, chRep]
  rw [Subsingleton.elim k.divNat i.divNat, diagonal_apply_eq, mn i, mn k]

theorem twRep_eq_reindex_tw1 (χ : AbsGaloisRat → (Ql p)ˣ) (ρ : Rep p n) (g : AbsGaloisRat) : (twRep χ ρ g).val =
    reindex (finCongr (Nat.one_mul n)) (finCongr (Nat.one_mul n)) (tw1 χ ρ g).val := by
  ext i k
  simp [tw1]

theorem geo_twist (C : Ctx p) (S : SL p) {k : Kind} {F : Fld} (fd : IsFiniteOverRat F) {μ : HTw p}
    {a : (Qb →+* Ql p) → ℤ} {χ : AbsGaloisRat → (Ql p)ˣ} {ρ : Rep p n}
    (hχ : Geo .pcr F (fun j => {a j}) (chRep χ)) (h : Geo k F μ ρ) :
    Geo k F (fun j => (μ j).map (· + a j)) (twRep χ ρ) := by
  have t := geo_tens C S (fun g _ => tw1_eq_kronecker χ ρ g) (geo_of_geo_potCrystalline C hχ) h
  have e : (fun j => pairwiseSums {a j} (μ j)) = fun j => (μ j).map (· + a j) := by
    funext j; simp [pairwiseSums, add_comm]
  rw [e] at t
  exact geo_cast C (Nat.one_mul n) fd (fun g _ => twRep_eq_reindex_tw1 χ ρ g) t

end RegularReciprocity.LocalRepRestriction
end
section

open scoped Matrix
open DworkFamily.St Matrix

namespace RegularReciprocity.LocalRepRestriction
open St PadicHodgeComparison
variable {p : ℕ} [Fact p.Prime]

structure CyclotomicCharacterProperties₂ (p : ℕ) [Fact p.Prime] : Prop where
  cont : Continuous (eps p)
  ine : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∀ g ∈ Ine P, eps p g = 1
  op : ∀ N : Fld, IsFiniteOverRat N → IsOpen (Gal N : Set AbsGaloisRat)
  ne : ∀ g, eps p g ≠ 0

theorem fd_le {F N : Fld} (le : F ≤ N) (f : IsFiniteOverRat N) : IsFiniteOverRat F := by
  have := f
  exact FiniteDimensional.of_injective (IntermediateField.inclusion le).toLinearMap
    (IntermediateField.inclusion le).injective

theorem chi_cont (E : CyclotomicCharacterProperties₂ p) {F N : Fld} {a : ℤ} {χ : AbsGaloisRat → (Ql p)ˣ} (fN : IsFiniteOverRat N) (le : F ≤ N)
    (hom : ∀ g ∈ Gal F, ∀ h ∈ Gal F, χ (g * h) = χ g * χ h) (hN : ∀ g ∈ Gal N, (χ g : Ql p) = eps p g ^ a) :
    ContinuousOn (fun g => (χ g : Ql p)) (Gal F) := by
  intro g0 h0
  refine ContinuousAt.continuousWithinAt ?_
  have c1 : Continuous fun g : AbsGaloisRat => g0⁻¹ * g := by fun_prop
  have o : IsOpen ((fun g : AbsGaloisRat => g0⁻¹ * g) ⁻¹' (Gal N : Set AbsGaloisRat)) := (E.op N fN).preimage c1
  have m0 : g0 ∈ (fun g : AbsGaloisRat => g0⁻¹ * g) ⁻¹' (Gal N : Set AbsGaloisRat) := by simp
  have ev : (fun g => (χ g0 : Ql p) * eps p (g0⁻¹ * g) ^ a) =ᶠ[nhds g0] fun g => (χ g : Ql p) := by
    filter_upwards [o.mem_nhds m0] with g hg
    have hg' : g0⁻¹ * g ∈ Gal F := gal_anti le hg
    have e1 : g = g0 * (g0⁻¹ * g) := by group
    rw [← hN _ hg]
    conv_rhs => rw [e1]
    rw [hom _ h0 _ hg', Units.val_mul]
  refine ContinuousAt.congr ?_ ev
  refine continuousAt_const.mul (ContinuousAt.zpow₀ (E.cont.comp c1).continuousAt a (Or.inl (E.ne _)))

theorem geo_eps (C : Ctx p) (E : CyclotomicCharacterProperties₂ p) {F N : Fld} {a : ℤ} {χ : AbsGaloisRat → (Ql p)ˣ} (fN : IsFiniteOverRat N) (le : F ≤ N)
    (hom : ∀ g ∈ Gal F, ∀ h ∈ Gal F, χ (g * h) = χ g * χ h) (hN : ∀ g ∈ Gal N, (χ g : Ql p) = eps p g ^ a) :
    Geo .pcr F (fun _ => {-a}) (chRep χ) := by
  have fF : IsFiniteOverRat F := fd_le le fN
  have rep : IsRep F (chRep χ) := by
    refine ⟨fun g hg h hh => ?_, ?_⟩
    · simp [chRep, hom g hg h hh]
    · refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun k => ?_
      simpa [chRep, Subsingleton.elim i k] using chi_cont E fN le hom hN
  have locN : ∀ {P : Ideal Zb} {j : Qb →+* Ql p}, Ind j P → IsCrystallineRep (localGaloisSubgroup j N P) (pullbackToLocalGalois j (chRep χ)) ∧
      HasHodgeTateWeightMultiset (localGaloisSubgroup j N P) (pullbackToLocalGalois j (chRep χ)) 1 {-a} := fun {P j} hj => by
    have o := open_loc C N hj fN
    have e : ∀ g ∈ localGaloisSubgroup j N P, (pullbackToLocalGalois j (chRep χ) g).val =
        ((localCyclotomicCharacter g ^ a : (PadicAlgClosure p)ˣ) : PadicAlgClosure p) • ((1 : LocalGaloisMatrixFunction p 1) g).val := by
      intro g hg
      have h1 := hN _ (mem_locR.1 hg).2
      have h2 : eps p (res j g) = (localCyclotomicCharacter g : PadicAlgClosure p) := C.tr.eps j g
      rw [h2] at h1
      ext i k
      simp [pullbackToLocalGalois, chRep, h1, Subsingleton.elim i k]
    obtain ⟨c, -, -, t⟩ := C.law.twist 1 _ 1 _ a e
    obtain ⟨c1, t1⟩ := C.law.triv 1 _ o
    refine ⟨c c1, fun i => ?_⟩
    show Multiset.count i {-a} = Module.finrank (PadicAlgClosure p) (PadicHodge.HodgeTateSpace (localGaloisSubgroup j N P) (pullbackToLocalGalois j (chRep χ)) 1 i)
    rw [t 1 i, ← t1 1 (i + a)]
    simp only [Multiset.count_singleton, Multiset.count_replicate]
    split_ifs <;> omega
  refine ⟨rep, ?_, fun P mP q => ⟨⟨N, le, fN, fun j hj => (locN hj).1⟩, fun j hj => ?_⟩, fun _ => by simp⟩
  · obtain ⟨B, hB⟩ := C.ram N fN
    refine ⟨insert p B, fun P mP o g hg => Units.ext ?_⟩
    have gN : g ∈ Gal N := hB P mP (fun q hq => o q (Finset.mem_insert_of_mem hq)) hg.1
    have pP : (p : Zb) ∉ P := o p (Finset.mem_insert_self _ _) Fact.out
    have := hN g gN
    rw [E.ine P mP pP g hg.1, _root_.one_zpow] at this
    ext i k
    simp [chRep, this, Subsingleton.elim i k]
  · have r := isRepL_of C fF hj rep
    have o := open_loc C N hj fN
    exact loc_desc C o (loc_le le) r ⟨C.law.cris_dR _ _ _ (locN hj).1, (locN hj).2⟩

end RegularReciprocity.LocalRepRestriction
end
section

open DworkFamily.St

namespace RegularReciprocity
open St

theorem LocalRepRestriction.ctx (p : ℕ) [Fact p.Prime] : PadicHodgeComparison.Ctx p where
  law := PadicHodge.local_admissibility_laws p
  tr := PadicHodge.trans p
  cs _ _ _ h := PadicHodge.semistable_of_crystalline h
  ram _ f := AutomorphicRepresentationsGL.ae_Ine_le_gal f

theorem LocalRepRestriction.sl (p : ℕ) [Fact p.Prime] : LocalRepRestriction.SL p where
  tens _ _ _ _ _ _ e h h' := ⟨PadicHodge.W.rep_tens e h.1 h'.1, (PadicHodge.W.IsAdmissibleOver.tens e (PadicHodge.W.ad h.2) (PadicHodge.W.ad h'.2)).adm⟩
  dual _ _ _ _ e h := ⟨PadicHodge.W.rep_dual e h.1, (PadicHodge.W.IsAdmissibleOver.dual e (PadicHodge.W.ad h.2)).adm⟩

theorem LocalRepRestriction.ec (p : ℕ) [Fact p.Prime] : LocalRepRestriction.CyclotomicCharacterProperties₂ p where
  cont := LocalLiftingRing.B.eps_cont
  ine _ m h _ hg := LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia m h hg
  op N f := by
    have := f
    exact CharactersWithLocalConditions.isOpen_Gal N
  ne g := by simp [eps]

theorem hTens : GeometricTensorProduct := fun p _ _ _ _ _ _ _ _ _ _ _ e h h' =>
  LocalRepRestriction.geo_tens (LocalRepRestriction.ctx p) (LocalRepRestriction.sl p) e h h'

theorem hDual : GeometricDual := fun p _ _ _ _ _ _ _ _ e h => LocalRepRestriction.geo_dual (LocalRepRestriction.ctx p) (LocalRepRestriction.sl p) e h

theorem hTwist : HTwist := fun p _ =>
  ⟨fun _ _ _ _ _ _ _ fd hχ h => LocalRepRestriction.geo_twist (LocalRepRestriction.ctx p) (LocalRepRestriction.sl p) fd hχ h,
    fun _ _ _ _ fN le hom hN => LocalRepRestriction.geo_eps (LocalRepRestriction.ctx p) (LocalRepRestriction.ec p) fN le hom hN⟩

end RegularReciprocity
end
section

open scoped Pointwise
open DworkFamily.St

namespace RegularReciprocity.DeRhamCharPotCrystalline
open St
variable {p : ℕ} [Fact p.Prime]

def ChO (p : ℕ) [Fact p.Prime] : Prop := ∀ (F : Fld) [NumberField F] (r : AutomorphyLiftingStatement.Rep 1 (AutomorphyLiftingStatement.Ol p)),
  AutomorphyLiftingStatement.IsRep (CharactersWithLocalConditions.Gal F) r → (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ M, PadicHodge.deRhamWithHodgeTateWeights 1 p F P r M) →
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P r

theorem rep_of {F : Fld} {ρ : Rep p 1} {r : AutomorphyLiftingStatement.Rep 1 (AutomorphyLiftingStatement.Ol p)} {X : GL (Fin 1) (Ql p)}
    (e : ∀ g ∈ Gal F, AutomorphyLiftingStatement.gen r g = X * ρ g * X⁻¹) (h : IsRep F ρ) : AutomorphyLiftingStatement.IsRep (CharactersWithLocalConditions.Gal F) r := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · have key : AutomorphyLiftingStatement.gen r (a * b) = AutomorphyLiftingStatement.gen r a * AutomorphyLiftingStatement.gen r b := by
      rw [e _ ((Gal F).mul_mem ha hb), e a ha, e b hb, h.1 a ha b hb]; group
    apply Units.ext; ext i j
    have t := congrArg (fun M : GL (Fin 1) (Ql p) => (M : Matrix (Fin 1) (Fin 1) (Ql p)) i j) key
    simpa [AutomorphyLiftingStatement.gen, Matrix.mul_apply] using t
  · have c0 : ContinuousOn (fun g => (X : Matrix (Fin 1) (Fin 1) (Ql p)) * (ρ g : Matrix (Fin 1) (Fin 1) (Ql p)) *
        ((X⁻¹ : GL (Fin 1) (Ql p)) : Matrix (Fin 1) (Fin 1) (Ql p))) (Gal F) :=
      (continuousOn_const.mul h.2).mul continuousOn_const
    refine c0.congr fun g hg => ?_
    show (AutomorphyLiftingStatement.gen r g : Matrix (Fin 1) (Fin 1) (Ql p)) = _
    rw [e g hg]; rfl

theorem hChar_of (C : ∀ (p : ℕ) [Fact p.Prime], PadicHodgeComparison.Ctx p) (L : DworkFamily.T.StableLatticeExists₅) (h : ∀ (p : ℕ) [Fact p.Prime], ChO p) :
    DeRhamCharacterPotCrystalline := by
  intro p _ F μ ρ f g
  have : NumberField F := ⟨⟩
  obtain ⟨X, r, e⟩ := L p 1 F f ρ g.rep
  have hr := rep_of e g.rep
  have hd : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ M, PadicHodge.deRhamWithHodgeTateWeights 1 p F P r M := fun P hP hp =>
    ⟨μ, ⟨f, hP, hp, fun a ha b hb => hr.1 a ha.2 b hb.2, hr.2.mono inf_le_right⟩, fun j hj =>
      (PadicHodgeComparison.loc_move (C p) (X := X) (PadicHodgeComparison.open_loc (C p) F hj f) le_rfl (fun γ hγ =>
        e _ (PadicHodgeComparison.mem_locR.1 hγ).2)).2.2 (μ j) ((g.loc P hP hp).2 j hj)⟩
  refine ⟨g.rep, g.unr, fun P hP hp => ⟨?_, (g.loc P hP hp).2⟩, g.card⟩
  obtain ⟨k', le, fk, c⟩ := h p F r hr hd P hP hp
  refine ⟨k', le, fk, fun j hj => ?_⟩
  refine (PadicHodgeComparison.loc_move (C p) (X := X⁻¹) (PadicHodgeComparison.open_loc (C p) k' hj fk) le_rfl (fun γ hγ => ?_)).1 (c.2 j hj)
  have m : res j γ ∈ Gal F := PadicHodgeComparison.gal_anti le (PadicHodgeComparison.mem_locR.1 hγ).2
  show ρ (res j γ) = X⁻¹ * AutomorphyLiftingStatement.gen r (PadicHodge.res j γ) * X⁻¹⁻¹
  rw [← PadicHodgeComparison.res_eq, e _ m]; group

end RegularReciprocity.DeRhamCharPotCrystalline
end
section

open scoped Matrix TensorProduct
open DworkFamily.St Matrix

namespace RegularReciprocity.BlockDiagonalGeometric
open St PadicHodgeComparison
variable {p n : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I] {d : I → ℕ}

def bd {α : Type} [Zero α] (f : Fin n ≃ Σ i, Fin (d i)) (M : ∀ i, Matrix (Fin (d i)) (Fin (d i)) α) :
    Matrix (Fin n) (Fin n) α :=
  (blockDiagonal' M).submatrix f f

theorem bd_mul {α : Type} [CommRing α] (f : Fin n ≃ Σ i, Fin (d i)) (M N : ∀ i, Matrix (Fin (d i)) (Fin (d i)) α) :
    bd f (fun i => M i * N i) = bd f M * bd f N := by
  simp only [bd, ← blockDiagonal'_mul, submatrix_mul_equiv]

theorem bd_one {α : Type} [CommRing α] (f : Fin n ≃ Σ i, Fin (d i)) :
    bd f (fun i => (1 : Matrix (Fin (d i)) (Fin (d i)) α)) = 1 := by
  show (blockDiagonal' (1 : ∀ i, Matrix (Fin (d i)) (Fin (d i)) α)).submatrix f f = 1
  rw [blockDiagonal'_one, submatrix_one_equiv]

theorem bd_map {α β : Type} [CommRing α] [CommRing β] (f : Fin n ≃ Σ i, Fin (d i))
    (M : ∀ i, Matrix (Fin (d i)) (Fin (d i)) α) (φ : α → β) (h : φ 0 = 0) :
    (bd f M).map φ = bd f (fun i => (M i).map φ) := by
  simp only [bd]
  rw [← blockDiagonal'_map _ _ h]
  rfl

theorem bd_mulVec {α : Type} [CommRing α] (f : Fin n ≃ Σ i, Fin (d i)) (M : ∀ i, Matrix (Fin (d i)) (Fin (d i)) α)
    (v : Fin n → α) (k : I) (l : Fin (d k)) :
    (bd f M *ᵥ v) (f.symm ⟨k, l⟩) = (M k *ᵥ fun l' => v (f.symm ⟨k, l'⟩)) l := by
  simp only [bd, mulVec, dotProduct, submatrix_apply, Equiv.apply_symm_apply]
  rw [← f.symm.sum_comp]
  simp only [Equiv.apply_symm_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single k]
  · simp only [blockDiagonal'_apply_eq]
  · intro j _ hj
    exact Finset.sum_eq_zero fun y _ => by rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm hj), zero_mul]
  · intro h; exact absurd (Finset.mem_univ k) h

def bdU {α : Type} [CommRing α] (f : Fin n ≃ Σ i, Fin (d i)) (W : ∀ i, GL (Fin (d i)) α) : GL (Fin n) α :=
  ⟨bd f fun i => (W i).val, bd f fun i => (W i)⁻¹.val,
    by rw [← bd_mul]; simp only [Units.mul_inv]; exact bd_one f,
    by rw [← bd_mul]; simp only [Units.inv_mul]; exact bd_one f⟩

theorem rep_bd {G : Type} [Group G] [TopologicalSpace G] {H : Subgroup G} (f : Fin n ≃ Σ i, Fin (d i))
    {D : G → GL (Fin n) (PadicAlgClosure p)} {τ : ∀ i, G → GL (Fin (d i)) (PadicAlgClosure p)}
    (hD : ∀ g ∈ H, (D g).val = bd f fun i => (τ i g).val)
    (h1 : ∀ i, ∀ a ∈ H, ∀ b ∈ H, τ i (a * b) = τ i a * τ i b) (h2 : ∀ i, ContinuousOn (fun g => (τ i g).val) H) :
    (∀ a ∈ H, ∀ b ∈ H, D (a * b) = D a * D b) ∧ ContinuousOn (fun g => (D g).val) H := by
  constructor
  · intro a ha b hb
    apply Units.ext
    rw [Units.val_mul, hD _ (H.mul_mem ha hb), hD a ha, hD b hb, ← bd_mul]
    exact congrArg (bd f) (funext fun i => by rw [h1 i a ha b hb, Units.val_mul])
  · refine ContinuousOn.congr (f := fun g => bd f fun i => (τ i g).val) ?_ hD
    refine continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => ?_
    simp only [bd, submatrix_apply]
    generalize f a = u
    generalize f b = w
    obtain ⟨i, x⟩ := u
    obtain ⟨j, y⟩ := w
    by_cases hij : i = j
    · subst hij
      simp only [blockDiagonal'_apply_eq]
      exact continuousOn_pi.1 (continuousOn_pi.1 (h2 i) x) y
    · simp only [blockDiagonal'_apply_ne _ _ _ hij]
      exact continuousOn_const

theorem adm_bd {R B : Type} [CommRing R] [CommRing B] [Algebra R (PadicAlgClosure p)] [Algebra R B]
    {σ : Γ p → B →ₐ[R] B} {H : Subgroup (Γ p)} (f : Fin n ≃ Σ i, Fin (d i))
    {D : LocalGaloisMatrixFunction p n} {τ : ∀ i, LocalGaloisMatrixFunction p (d i)} (hD : ∀ g ∈ H, (D g).val = bd f fun i => (τ i g).val)
    (h : ∀ i, Adm σ H (τ i)) : Adm σ H D := by
  choose W hW using h
  refine ⟨bdU f W, fun g hg => ?_⟩
  simp only [act, bdU, hD g hg, bd_map _ _ _ (map_zero _), ← bd_mul]
  exact congrArg (bd f) (funext fun i => hW i g hg)

end RegularReciprocity.BlockDiagonalGeometric
end
section

open scoped Matrix TensorProduct
open DworkFamily.St Matrix

namespace RegularReciprocity.BlockDiagonalGeometric
open St PadicHodgeComparison
variable {p n : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I] {d : I → ℕ}

theorem mem_hodgeTateSpace {H : Subgroup (Γ p)} {ρ : LocalGaloisMatrixFunction p n} {γ : Γ p} {m : ℤ} {x : Fin n → PadicAlgClosure p ⊗[ℚ_[p]] ℂ_[p]} :
    x ∈ HodgeTateSpace H ρ γ m ↔ (∀ g ∈ H, ((localCyclotomicCharacter g ^ m : (PadicAlgClosure p)ˣ) : PadicAlgClosure p) •
      ((ρ g).val.map (algebraMap _ _) *ᵥ fun l => baseChangeAlgHom (σCa g) (x l)) = x) ∧
    ∀ a : PadicAlgClosure p, (∀ g ∈ H, g a = a) → ∀ l, γ a • x l = ((1 : PadicAlgClosure p) ⊗ₜ (a : ℂ_[p])) * x l := Iff.rfl

theorem card_eq (f : Fin n ≃ Σ i, Fin (d i)) : n = ∑ i, d i := by
  have := Fintype.card_congr f
  simpa [Fintype.card_sigma] using this

def htE {H : Subgroup (Γ p)} (f : Fin n ≃ Σ i, Fin (d i)) {D : LocalGaloisMatrixFunction p n} {τ : ∀ i, LocalGaloisMatrixFunction p (d i)}
    (hD : ∀ g ∈ H, (D g).val = bd f fun i => (τ i g).val) (γ : Γ p) (m : ℤ) :
    HodgeTateSpace H D γ m ≃ₗ[PadicAlgClosure p] ∀ k, HodgeTateSpace H (τ k) γ m where
  toFun x k := ⟨fun l => x.1 (f.symm ⟨k, l⟩), mem_hodgeTateSpace.2 ⟨fun g hg => funext fun l => by
      have h := congrFun ((mem_hodgeTateSpace.1 x.2).1 g hg) (f.symm ⟨k, l⟩)
      rw [Pi.smul_apply, hD g hg, bd_map _ _ _ (map_zero _), bd_mulVec] at h
      rw [Pi.smul_apply]
      exact h,
    fun a ha l => (mem_hodgeTateSpace.1 x.2).2 a ha _⟩⟩
  map_add' x y := rfl
  map_smul' c x := rfl
  invFun y := ⟨fun a => (y (f a).1).1 (f a).2, mem_hodgeTateSpace.2 ⟨fun g hg => funext fun a => by
      rw [← f.symm_apply_apply a]
      generalize f a = s
      obtain ⟨k, l⟩ := s
      rw [Pi.smul_apply, hD g hg, bd_map _ _ _ (map_zero _), bd_mulVec]
      have hz : ∀ l', (y (f (f.symm ⟨k, l'⟩)).1).1 (f (f.symm ⟨k, l'⟩)).2 = (y k).1 l' := fun l' => by
        rw [Equiv.apply_symm_apply]
      simp only [hz]
      exact congrFun ((mem_hodgeTateSpace.1 (y k).2).1 g hg) l,
    fun b hb a => (mem_hodgeTateSpace.1 (y (f a).1).2).2 b hb _⟩⟩
  left_inv x := Subtype.ext (funext fun a => by simp)
  right_inv y := funext fun k => Subtype.ext (funext fun l => by
    show (y (f (f.symm ⟨k, l⟩)).1).1 (f (f.symm ⟨k, l⟩)).2 = (y k).1 l
    rw [Equiv.apply_symm_apply])

theorem finrank_pi_le {K : Type} [Field K] {ι : Type} [Fintype ι] (V : ι → Type) [∀ i, AddCommGroup (V i)]
    [∀ i, Module K (V i)] : Module.finrank K (∀ i, V i) ≤ ∑ i, Module.finrank K (V i) := by
  classical
  by_cases h : ∀ i, Module.Finite K (V i)
  · rw [Module.finrank_pi_fintype]
  · simp only [not_forall] at h
    obtain ⟨i, hi⟩ := h
    rw [Module.finrank_of_not_finite]
    · exact Nat.zero_le _
    · intro hf
      exact hi (Module.Finite.of_surjective (LinearMap.proj (R := K) (φ := V) i)
        fun v => ⟨Pi.single i v, by simp⟩)

theorem ht_sum {H : Subgroup (Γ p)} (f : Fin n ≃ Σ i, Fin (d i)) {D : LocalGaloisMatrixFunction p n} {τ : ∀ i, LocalGaloisMatrixFunction p (d i)}
    (hD : ∀ g ∈ H, (D g).val = bd f fun i => (τ i g).val) {γ : Γ p} {ν : I → Multiset ℤ}
    (hν : ∀ k, HasHodgeTateWeightMultiset H (τ k) γ (ν k)) (hc : ∀ k, (ν k).card = d k) (hM : ∃ M, M.card = n ∧ HasHodgeTateWeightMultiset H D γ M) :
    HasHodgeTateWeightMultiset H D γ (∑ k, ν k) := by
  obtain ⟨M, hMc, hM⟩ := hM
  have le : M ≤ ∑ k, ν k := by
    rw [Multiset.le_iff_count]
    intro m
    rw [hM m, Multiset.count_sum', LinearEquiv.finrank_eq (htE f hD γ m)]
    exact (finrank_pi_le _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => (hν k m).symm))
  have e : M = ∑ k, ν k := Multiset.eq_of_le_of_card_le le (by
    rw [Multiset.card_sum, hMc, card_eq f]
    exact le_of_eq (Finset.sum_congr rfl fun k _ => hc k))
  rw [← e]
  exact hM

end RegularReciprocity.BlockDiagonalGeometric
end
section

open scoped Matrix TensorProduct
open DworkFamily.St Matrix

namespace RegularReciprocity.BlockDiagonalGeometric
open St PadicHodgeComparison
variable {p n : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I] {d : I → ℕ}

theorem sum_equiv {F : Fld} {ρ : Rep p n} {σ : ∀ i, Rep p (d i)} (h : IsSum (Gal F) ρ σ) :
    ∃ (f : Fin n ≃ Σ i, Fin (d i)) (X : GL (Fin n) (PadicAlgClosure p)),
      ∀ g ∈ Gal F, (X * ρ g * X⁻¹).val = bd f fun i => (σ i g).val := by
  obtain ⟨e, he⟩ := h
  have hc : Fintype.card (Fin n) = Fintype.card (Σ i, Fin (d i)) := by
    have := e.finrank_eq
    simp only [Module.finrank_pi_fintype, Module.finrank_fin_fun] at this
    simpa [Fintype.card_sigma] using this
  let f := Fintype.equivOfCardEq hc
  let E : (Fin n → PadicAlgClosure p) ≃ₗ[PadicAlgClosure p] (Fin n → PadicAlgClosure p) := e.trans
    ((LinearEquiv.piCurry (PadicAlgClosure p) (fun i (_ : Fin (d i)) => PadicAlgClosure p)).symm.trans (LinearEquiv.funCongrLeft (PadicAlgClosure p) (PadicAlgClosure p) f))
  have hE : ∀ v k l, E v (f.symm ⟨k, l⟩) = e v k l := by
    intro v k l
    show e v (f (f.symm ⟨k, l⟩)).1 (f (f.symm ⟨k, l⟩)).2 = e v k l
    rw [Equiv.apply_symm_apply]
  let X : GL (Fin n) (PadicAlgClosure p) := ⟨LinearMap.toMatrix' E.toLinearMap, LinearMap.toMatrix' E.symm.toLinearMap,
    by rw [← LinearMap.toMatrix'_comp]; simp, by rw [← LinearMap.toMatrix'_comp]; simp⟩
  have hX : ∀ v, X.val *ᵥ v = E v := fun v => LinearMap.toMatrix'_mulVec _ v
  refine ⟨f, X, fun g hg => ?_⟩
  have key : X.val * (ρ g).val = (bd f fun i => (σ i g).val) * X.val := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hX]
    funext a
    rw [← f.symm_apply_apply a]
    generalize f a = s
    obtain ⟨k, l⟩ := s
    rw [bd_mulVec, hE, he g hg v k]
    simp only [hE]
  rw [Units.val_mul, Units.val_mul, key, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

theorem isRepL_of_blockDiagonal {H : Subgroup (Γ p)} (o : IsOpen (H : Set (Γ p))) (f : Fin n ≃ Σ i, Fin (d i))
    {D : LocalGaloisMatrixFunction p n} {τ : ∀ i, LocalGaloisMatrixFunction p (d i)} (hD : ∀ g ∈ H, (D g).val = bd f fun i => (τ i g).val)
    (h : ∀ i, IsContinuousRepOnOpenSubgroup H (τ i)) : IsContinuousRepOnOpenSubgroup H D :=
  ⟨o, rep_bd f hD (fun i => (h i).2.1) (fun i => (h i).2.2)⟩

theorem loc_bd {H : Subgroup (Γ p)} (o : IsOpen (H : Set (Γ p))) (f : Fin n ≃ Σ i, Fin (d i))
    {D : LocalGaloisMatrixFunction p n} {τ : ∀ i, LocalGaloisMatrixFunction p (d i)} (hD : ∀ g ∈ H, (D g).val = bd f fun i => (τ i g).val) :
    ((∀ i, IsCrystallineRep H (τ i)) → IsCrystallineRep H D) ∧ ((∀ i, IsSemistableRep H (τ i)) → IsSemistableRep H D) ∧ ((∀ i, IsDeRhamLocalRep H (τ i)) → IsDeRhamLocalRep H D) :=
  ⟨fun h => ⟨isRepL_of_blockDiagonal o f hD fun i => (h i).1, adm_bd f hD fun i => (h i).2⟩,
    fun h => ⟨isRepL_of_blockDiagonal o f hD fun i => (h i).1, adm_bd f hD fun i => (h i).2⟩,
    fun h => ⟨isRepL_of_blockDiagonal o f hD fun i => (h i).1, adm_bd f hD fun i => (h i).2⟩⟩

end RegularReciprocity.BlockDiagonalGeometric
end
section

open scoped Matrix TensorProduct
open DworkFamily.St Matrix

namespace RegularReciprocity.BlockDiagonalGeometric
open St PadicHodgeComparison LocalRepRestriction
variable {p n : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I] {d : I → ℕ}

theorem geo_sum (C : Ctx p) {k : Kind} {F : Fld} (fd : IsFiniteOverRat F) {ν : I → HTw p} {ρ : Rep p n}
    {σ : ∀ i, Rep p (d i)} (e : IsSum (Gal F) ρ σ) (h : ∀ i, Geo k F (ν i) (σ i)) :
    Geo k F (fun j => ∑ i, ν i j) ρ := by
  obtain ⟨f, X, hX⟩ := sum_equiv e
  let D : Rep p n := fun g => X * ρ g * X⁻¹
  have hD : ∀ g ∈ Gal F, (D g).val = bd f fun i => (σ i g).val := hX
  have hρ : ∀ g, ρ g = X⁻¹ * D g * X := fun g => by simp [D, mul_assoc]
  have rD := rep_bd (H := Gal F) f hD (fun i => (h i).rep.1) (fun i => (h i).rep.2)
  have tr : ∀ (H : Subgroup (Γ p)) (j : Qb →+* Ql p), ∀ g ∈ H,
      pullbackToLocalGalois j ρ g = X⁻¹ * pullbackToLocalGalois j D (1⁻¹ * g * 1) * X⁻¹⁻¹ := fun H j g _ => by
    simp only [inv_one, one_mul, mul_one, inv_inv]
    exact hρ _
  have hDl : ∀ (F' : Fld), F ≤ F' → ∀ (j : Qb →+* Ql p) (P : Ideal Zb), ∀ g ∈ localGaloisSubgroup j F' P,
      (pullbackToLocalGalois j D g).val = bd f fun i => (pullbackToLocalGalois j (σ i) g).val :=
    fun F' le j P g hg => hD _ (gal_anti le (mem_locR.1 hg).2)
  refine ⟨⟨fun a ha b hb => ?_, ?_⟩, ?_, fun P mP q => ⟨?_, fun j hj => ?_⟩, fun j => ?_⟩
  · rw [hρ (a * b), hρ a, hρ b, rD.1 a ha b hb]
    group
  · have : (fun g => (ρ g).val) = fun g => X⁻¹.val * (D g).val * X.val := funext fun g => by
      rw [hρ g, Units.val_mul, Units.val_mul]
    rw [this]
    exact ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).comp_continuousOn rD.2
  · choose B hB using fun i => (h i).unr
    refine ⟨Finset.univ.biUnion B, fun P mP o g hg => ?_⟩
    have hg2 : g ∈ Gal F := (Subgroup.mem_inf.1 hg).2
    have h1 : ∀ i, σ i g = 1 := fun i =>
      hB i P mP (fun q hq => o q (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hq⟩)) g hg
    have hD1 : D g = 1 := Units.ext (by rw [hD g hg2]; simp only [h1, Units.val_one]; exact bd_one f)
    rw [hρ g, hD1]
    simp
  · have hl : ∀ i, LocAt k F P (σ i) := fun i => ((h i).loc P mP q).1
    cases k <;> dsimp only [LocAt] at hl ⊢
    · choose K hK1 hK2 hK3 using hl
      have fK : IsFiniteOverRat (⨆ i, K i) := by
        have := hK2
        exact IntermediateField.finiteDimensional_iSup_of_finite
      have fF : IsFiniteOverRat (F ⊔ ⨆ i, K i) := fd_sup fd fK
      refine ⟨F ⊔ ⨆ i, K i, le_sup_left, fF, fun j hj => ?_⟩
      have o := open_loc C (F ⊔ ⨆ i, K i) hj fF
      have cD := (loc_bd o f (hDl _ le_sup_left j P)).1 fun i =>
        (res_cs C ((le_iSup K i).trans le_sup_right) fF hj).1 (hK3 i j hj)
      exact (C.law.res n _ _ _ _ X⁻¹ 1 o (fun g hg => by simpa using hg) (tr _ j)).1 cD
    · choose K hK1 hK2 hK3 using hl
      have fK : IsFiniteOverRat (⨆ i, K i) := by
        have := hK2
        exact IntermediateField.finiteDimensional_iSup_of_finite
      have fF : IsFiniteOverRat (F ⊔ ⨆ i, K i) := fd_sup fd fK
      refine ⟨F ⊔ ⨆ i, K i, le_sup_left, fF, fun j hj => ?_⟩
      have o := open_loc C (F ⊔ ⨆ i, K i) hj fF
      have cD := (loc_bd o f (hDl _ le_sup_left j P)).2.1 fun i =>
        (res_cs C ((le_iSup K i).trans le_sup_right) fF hj).2 (hK3 i j hj)
      exact (C.law.res n _ _ _ _ X⁻¹ 1 o (fun g hg => by simpa using hg) (tr _ j)).2.1 cD
  · have hi := fun i => ((h i).loc P mP q).2 j hj
    have o := open_loc C F hj fd
    have dD := (loc_bd o f (hDl F le_rfl j P)).2.2 fun i => (hi i).1
    have htl := C.law.hodgeTateOfDeRham _ _ _ dD
    have hs := ht_sum f (hDl F le_rfl j P) (fun i => (hi i).2) (fun i => (h i).card j) (htl.2 1)
    obtain ⟨-, -, dR, ht, -⟩ := C.law.res n _ _ _ _ X⁻¹ 1 o (fun g hg => by simpa using hg) (tr _ j)
    have t := (ht htl).2 1 (∑ i, ν i j)
    rw [mul_one] at t
    exact ⟨dR dD, t.1 hs⟩
  · rw [Multiset.card_sum, card_eq f]
    exact Finset.sum_congr rfl fun i _ => (h i).card j

end RegularReciprocity.BlockDiagonalGeometric
end
section

open DworkFamily.St

namespace RegularReciprocity
open St

theorem hSum (B : Basic) : GeometricDirectSum := fun p _ _ _ _ _ _ _ _ _ _ fd e h => by
  classical
  exact BlockDiagonalGeometric.geo_sum (LocalRepRestriction.ctx p) fd e h

end RegularReciprocity
end
section

open scoped Pointwise
open DworkFamily.St

namespace RegularReciprocity.DeRhamCharTotallyReal
open St
variable {p : ℕ} [Fact p.Prime]

def ChR (p : ℕ) [Fact p.Prime] : Prop := ∀ (F : Fld) [NumberField F] (r : AutomorphyLiftingStatement.Rep 1 (AutomorphyLiftingStatement.Ol p)), NumberField.IsTotallyReal F →
  AutomorphyLiftingStatement.IsRep (CharactersWithLocalConditions.Gal F) r → (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ M, PadicHodge.deRhamWithHodgeTateWeights 1 p F P r M) →
  ∃ (a : ℤ) (M : ℕ), 0 < M ∧ ∀ g ∈ Gal F, ((AutomorphyLiftingStatement.gen r g).val 0 0) ^ M = eps p g ^ (a * (M : ℤ))

theorem conj_ent (X : GL (Fin 1) (Ql p)) (c : (Ql p)ˣ) :
    (X * Matrix.GeneralLinearGroup.scalar (Fin 1) c * X⁻¹ : GL (Fin 1) (Ql p)).val 0 0 = c := by
  have h1 : (X.val * (X⁻¹ : GL (Fin 1) (Ql p)).val) 0 0 = 1 := by rw [← Units.val_mul, mul_inv_cancel]; simp
  simp only [Matrix.mul_apply, Fin.sum_univ_one] at h1
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, Matrix.GeneralLinearGroup.scalar]
  simp
  have hne : (X : Matrix (Fin 1) (Fin 1) (Ql p)) 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one h1
  rw [mul_comm _ (c : Ql p), mul_assoc, mul_inv_cancel₀ hne, mul_one]

theorem open_one (B : Basic) {F : Fld} (f : IsFiniteOverRat F) (ψ : AbsGaloisRat → Ql p) (hc : ContinuousOn ψ (Gal F)) {M : ℕ} (M0 : 0 < M)
    (h : ∀ g ∈ Gal F, ψ g ^ M = 1) : IsOpen {g | g ∈ Gal F ∧ ψ g = 1} := by
  classical
  let S : Set (Ql p) := {x | x ^ M = 1 ∧ x ≠ 1}
  have fS : S.Finite := ((Polynomial.nthRoots M (1 : Ql p)).toFinset.finite_toSet).subset fun x hx => by
    simpa [Polynomial.mem_nthRoots M0] using hx.1
  have o := hc.isOpen_inter_preimage ((B.gal.2.1 F f).1) fS.isClosed.isOpen_compl
  convert o using 1
  ext g
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, S, SetLike.mem_coe]
  constructor
  · rintro ⟨hg, e⟩; exact ⟨hg, fun q => q.2 e⟩
  · rintro ⟨hg, e⟩; exact ⟨hg, by_contra fun n => e ⟨h g hg, n⟩⟩

theorem hCharR_of (B : Basic) (C : ∀ (p : ℕ) [Fact p.Prime], PadicHodgeComparison.Ctx p) (L : DworkFamily.T.StableLatticeExists₅)
    (h : ∀ (p : ℕ) [Fact p.Prime], ChR p) : HCharR := by
  intro p _ F μ χ hF g
  obtain ⟨_, tr⟩ := hF
  have f : IsFiniteOverRat F := inferInstance
  obtain ⟨X, r, e⟩ := L p 1 F f (chRep χ) g.rep
  have hr := DeRhamCharPotCrystalline.rep_of e g.rep
  have hd : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ M, PadicHodge.deRhamWithHodgeTateWeights 1 p F P r M := fun P hP hp =>
    ⟨μ, ⟨f, hP, hp, fun a ha b hb => hr.1 a ha.2 b hb.2, hr.2.mono inf_le_right⟩, fun j hj =>
      (PadicHodgeComparison.loc_move (C p) (X := X) (PadicHodgeComparison.open_loc (C p) F hj f) le_rfl (fun γ hγ =>
        e _ (PadicHodgeComparison.mem_locR.1 hγ).2)).2.2 (μ j) ((g.loc P hP hp).2 j hj)⟩
  obtain ⟨a, M, M0, hM⟩ := h p F r tr hr hd
  have ent : ∀ x ∈ Gal F, (AutomorphyLiftingStatement.gen r x).val 0 0 = χ x := fun x hx => by
    rw [e x hx]; exact conj_ent X (χ x)
  have ab := B.ab.2 p
  have ne : ∀ x, eps p x ≠ 0 := fun x => (ab.2.2.2.1 x x).2
  let ψ : AbsGaloisRat → Ql p := fun x => (χ x : Ql p) * (eps p x ^ a)⁻¹
  have hc : ContinuousOn ψ (Gal F) := by
    have c0 : ContinuousOn (fun x => (χ x : Ql p)) (Gal F) := by
      have := (continuous_apply_apply (0 : Fin 1) (0 : Fin 1)).comp_continuousOn g.rep.2
      refine this.congr fun x _ => ?_
      simp [chRep, Matrix.GeneralLinearGroup.scalar, Function.comp, Matrix.diagonal_apply_eq]
    refine c0.mul ((((ab.2.2.2.2.1).zpow₀ a fun x => .inl (ne x)).inv₀ fun x => zpow_ne_zero _ (ne x)).continuousOn)
  have pw : ∀ x ∈ Gal F, ψ x ^ M = 1 := fun x hx => by
    show ((χ x : Ql p) * (eps p x ^ a)⁻¹) ^ M = 1
    rw [← ent x hx, mul_pow, hM x hx, inv_pow, ← zpow_natCast (eps p x ^ a), ← zpow_mul]
    exact mul_inv_cancel₀ (zpow_ne_zero _ (ne x))
  have o := open_one B f ψ hc M0 pw
  have mχ : ∀ x ∈ Gal F, ∀ y ∈ Gal F, (χ (x * y) : Ql p) = χ x * χ y := fun x hx y hy => by
    have := congrArg (fun A : GL (Fin 1) (Ql p) => (A : Matrix (Fin 1) (Fin 1) (Ql p)) 0 0) (g.rep.1 x hx y hy)
    simpa [chRep, Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply] using this
  have mψ : ∀ x ∈ Gal F, ∀ y ∈ Gal F, ψ (x * y) = ψ x * ψ y := fun x hx y hy => by
    simp only [ψ, mχ x hx y hy, (ab.2.2.2.1 x y).1, mul_zpow, mul_inv]; ring
  have ψ1 : ψ 1 = 1 := by
    have e1 := mψ 1 (Gal F).one_mem 1 (Gal F).one_mem
    rw [mul_one] at e1
    have n0 : ψ 1 ≠ 0 := fun z => by
      have := pw 1 (Gal F).one_mem; rw [z, zero_pow M0.ne'] at this; exact zero_ne_one this
    exact (mul_eq_left₀ n0).1 e1.symm
  have iψ : ∀ x ∈ Gal F, ψ x = 1 → ψ x⁻¹ = 1 := fun x hx h1 => by
    have := mψ x⁻¹ ((Gal F).inv_mem hx) x hx
    rwa [inv_mul_cancel, ψ1, h1, mul_one, eq_comm] at this
  let K : Subgroup AbsGaloisRat :=
    { carrier := {x | x ∈ Gal F ∧ ψ x = 1},
      mul_mem' := fun {x y} hx hy => ⟨(Gal F).mul_mem hx.1 hy.1, by rw [mψ x hx.1 y hy.1, hx.2, hy.2, one_mul]⟩,
      one_mem' := ⟨(Gal F).one_mem, ψ1⟩,
      inv_mem' := fun {x} hx => ⟨(Gal F).inv_mem hx.1, iψ x hx.1 hx.2⟩ }
  obtain ⟨N, fN, hN⟩ := B.gal.2.2.1 K o
  have le : Gal N ≤ Gal F := hN ▸ fun x hx => hx.1
  refine ⟨a, N, fN, (B.gal.1 F N).1.1 le, fun x hx => ?_⟩
  have m : x ∈ K := hN ▸ hx
  exact (mul_inv_eq_one₀ (zpow_ne_zero _ (ne x))).1 m.2

end RegularReciprocity.DeRhamCharTotallyReal
end
section

open DworkFamily.St

namespace RegularReciprocity.CyclotomicCharIntegral
open St PadicHodgeComparison
variable {p : ℕ} [Fact p.Prime]

theorem chRep_val (χ : AbsGaloisRat → (Ql p)ˣ) (g : AbsGaloisRat) (x y : Fin 1) : (chRep χ g).val x y = (χ g : Ql p) := by
  simp [chRep, Matrix.GeneralLinearGroup.scalar, Subsingleton.elim x y]

theorem chRep_eq_one {χ : AbsGaloisRat → (Ql p)ˣ} {g : AbsGaloisRat} (h : χ g = 1) : chRep χ g = 1 := by
  ext x y; rw [chRep_val, h, Subsingleton.elim x y]; simp

theorem isRep_chRep_iff {F : Fld} {χ : AbsGaloisRat → (Ql p)ˣ} : IsRep F (chRep χ) ↔
    (∀ a ∈ Gal F, ∀ b ∈ Gal F, χ (a * b) = χ a * χ b) ∧ ContinuousOn (fun g => (χ g : Ql p)) (Gal F) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a ha b hb => Units.ext ?_, ?_⟩
    · have := congrArg (fun M : GL (Fin 1) (Ql p) => M.val 0 0) (h1 a ha b hb)
      simpa [chRep_val, Matrix.mul_apply] using this
    · have := (continuousOn_pi.1 (continuousOn_pi.1 h2 0) 0)
      simpa [chRep_val] using this
  · rintro ⟨h1, h2⟩
    refine ⟨fun a ha b hb => ?_, ?_⟩
    · ext x y; simp [chRep_val, Matrix.mul_apply, h1 a ha b hb, Subsingleton.elim x y]
    · refine continuousOn_pi.2 fun x => continuousOn_pi.2 fun y => ?_
      simpa [chRep_val] using h2

theorem isRep_div {F : Fld} {θ ψ : AbsGaloisRat → (Ql p)ˣ} (hθ : IsRep F (chRep θ)) (hψ : IsRep F (chRep ψ)) :
    IsRep F (chRep fun g => θ g * (ψ g)⁻¹) := by
  rw [isRep_chRep_iff] at *
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · simp only [hθ.1 a ha b hb, hψ.1 a ha b hb, mul_inv]
    exact mul_mul_mul_comm _ _ _ _
  · refine (hθ.2.mul (hψ.2.inv₀ fun g _ => (ψ g).ne_zero)).congr fun g _ => ?_
    simp

theorem deRham_and_hasHT_character_transfer (C : Ctx p) {F : Fld} (fd : IsFiniteOverRat F) {P : Ideal Zb} {j : Qb →+* Ql p} (hj : Ind j P)
    {θ ψ : AbsGaloisRat → (Ql p)ˣ} (hθ : IsRep F (chRep θ)) (hψ : IsRep F (chRep ψ))
    (e : ∀ g ∈ Ine P ⊓ Gal F, θ g = ψ g) {M : Multiset ℤ}
    (h : IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j (chRep ψ)) ∧ HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j (chRep ψ)) 1 M) :
    IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j (chRep θ)) ∧ HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j (chRep θ)) 1 M := by
  have rL := isRepL_of C fd hj (isRep_div hθ hψ)
  obtain ⟨cr, ht⟩ := C.law.unr 1 _ _ rL fun g hg d => by
    have i : res j g ∈ Ine P := (C.tr.ine P j g hj).2 d
    exact chRep_eq_one (by rw [e _ ⟨i, (mem_locR.1 hg).2⟩, mul_inv_cancel])
  have T := C.law.tens 1 1 (localGaloisSubgroup j F P) (pullbackToLocalGalois j (chRep fun g => θ g * (ψ g)⁻¹)) (pullbackToLocalGalois j (chRep ψ))
    (pullbackToLocalGalois j (chRep θ)) fun g _ => by
      ext x y
      fin_cases x; fin_cases y
      simp [pullbackToLocalGalois, chRep_val, Matrix.kroneckerMap_apply]
  have d0 := C.law.cris_dR _ _ _ cr
  refine ⟨T.2.1 d0 h.1, ?_⟩
  have := (T.2.2 (C.law.hodgeTateOfDeRham _ _ _ d0) (C.law.hodgeTateOfDeRham _ _ _ h.1)).2 1 _ M (ht 1) h.2
  have e2 : ((Multiset.replicate 1 (0 : ℤ)).bind fun a => M.map (a + ·)) = M := by simp
  rw [e2] at this
  exact this

theorem geo_of_loc (C : Ctx p) {E : Fld} (fd : IsFiniteOverRat E) {θ : AbsGaloisRat → (Ql p)ˣ} {a : (Qb →+* Ql p) → ℤ}
    (r : IsRep E (chRep θ)) (u : IsUnramifiedAlmostEverywhere E (chRep θ))
    (h : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ ψ : AbsGaloisRat → (Ql p)ˣ, IsRep E (chRep ψ) ∧
      (∀ g ∈ Ine P ⊓ Gal E, θ g = ψ g) ∧ ∀ j, Ind j P → IsDeRhamLocalRep (localGaloisSubgroup j E P) (pullbackToLocalGalois j (chRep ψ)) ∧
        HasHodgeTateWeightMultiset (localGaloisSubgroup j E P) (pullbackToLocalGalois j (chRep ψ)) 1 {a j}) :
    Geo .dR E (fun j => {a j}) (chRep θ) where
  rep := r
  unr := u
  loc P hP hp := ⟨trivial, fun j hj => by
    obtain ⟨ψ, r', e, d⟩ := h P hP hp
    exact deRham_and_hasHT_character_transfer C fd hj r r' e (d j hj)⟩
  card _ := rfl

theorem loc_eps (C : Ctx p) {F : Fld} (fd : IsFiniteOverRat F) {P : Ideal Zb} {j : Qb →+* Ql p} (hj : Ind j P)
    {u : AbsGaloisRat → (Ql p)ˣ} (e : ℤ) (hu : ∀ g, (u g : Ql p) = eps p g ^ e) :
    IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j (chRep u)) ∧ HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j (chRep u)) 1 {-e} := by
  have tw := C.law.twist 1 (localGaloisSubgroup j F P) 1 (pullbackToLocalGalois j (chRep u)) e fun g _ => by
    ext x y
    fin_cases x; fin_cases y
    simp [pullbackToLocalGalois, chRep_val, hu]
    exact congrArg (· ^ e) (C.tr.eps j g)
  have tv := C.law.triv 1 (localGaloisSubgroup j F P) (open_loc C F hj fd)
  refine ⟨tw.2.2.1 (C.law.cris_dR _ _ _ tv.1), (PadicHodgeComparison.hasHodgeTateWeights_iff _ _ _ _).2 fun i => ?_⟩
  have h2 := tv.2 1 (i + e)
  rw [tw.2.2.2 1 i]
  refine Eq.trans ?_ h2
  simp only [Multiset.count_singleton, Multiset.count_replicate]
  by_cases h : i = -e
  · subst h; simp
  · rw [if_neg h, if_neg (by omega)]

end RegularReciprocity.CyclotomicCharIntegral


open scoped Pointwise
open DworkFamily.St

namespace RegularReciprocity.CyclotomicCharIntegral
open St PadicHodgeComparison
variable {p : ℕ} [Fact p.Prime]

theorem max_over' {q : ℕ} (hp : q.Prime) : ∃ P : Ideal Zb, P.IsMaximal ∧ (q : Zb) ∈ P := by
  have hm : (Ideal.span {(q : ℤ)}).IsMaximal :=
    (PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp).irreducible)
  obtain ⟨P, hP, e⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) (Ideal.span {(q : ℤ)})
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective ℤ Zb)]; exact bot_le)
  refine ⟨P, hP, ?_⟩
  have : (q : ℤ) ∈ P.comap (algebraMap ℤ Zb) := e ▸ Ideal.mem_span_singleton_self _
  simpa using this

theorem ind_smul {j : Qb →+* Ql p} {s : AbsGaloisRat} {Q : Ideal Zb} (h : Ind j (s • Q)) :
    Ind (j.comp (s : Qb →+* Qb)) Q := fun x => by
  rw [← Ideal.smul_mem_pointwise_smul_iff (a := s), h]; rfl

theorem ind_uniq {j : Qb →+* Ql p} {P Q : Ideal Zb} (h : Ind j P) (h' : Ind j Q) : P = Q :=
  Ideal.ext fun x => (h x).trans (h' x).symm

theorem mem_smul_nat {P : Ideal Zb} (s : AbsGaloisRat) {q : ℕ} (h : (q : Zb) ∈ P) : (q : Zb) ∈ s • P := by
  rw [← nat_smul s q]; exact Ideal.smul_mem_pointwise_smul_iff.2 h

noncomputable def fieldValuedCharacter (θ : AbsGaloisRat → (AutomorphyLiftingStatement.Ol p)ˣ) : AbsGaloisRat → (Ql p)ˣ := fun g => WeilDeligneTheory.A.uq p (θ g)

theorem isRep_chRep_fieldValuedCharacter {F : Fld} {θ : AbsGaloisRat → (AutomorphyLiftingStatement.Ol p)ˣ} (h : TensorProductLifting.IsCh (Gal F) θ) : IsRep F (chRep (fieldValuedCharacter θ)) := by
  rw [isRep_chRep_iff]
  exact ⟨fun a ha b hb => by simp [fieldValuedCharacter, h.1 a ha b hb], h.2⟩

theorem pullL_eq_pullR_chRep (j : Qb →+* Ql p) (ψ : AbsGaloisRat → (AutomorphyLiftingStatement.Ol p)ˣ) :
    PadicHodge.localPullbackRep j (WeilDeligneTheory.r1 ψ) = pullbackToLocalGalois j (chRep (fieldValuedCharacter ψ)) := by
  funext γ; ext x y
  rw [WeilDeligneTheory.A.pullback_rankOne_val]
  simp [pullbackToLocalGalois, chRep_val, fieldValuedCharacter]
  rfl

theorem fieldValuedCharacter_epsO_zpow (e : ℤ) (g : AbsGaloisRat) : (fieldValuedCharacter (fun g => WeilDeligneTheory.A.integralCyclotomicCharacter₂ p g ^ e) g : Ql p) = eps p g ^ e := by
  simp only [fieldValuedCharacter, map_zpow, Units.val_zpow_eq_zpow_val, WeilDeligneTheory.A.coe_integralUnit_inclusion, WeilDeligneTheory.A.coe_integralCyclotomicCharacter]
  rfl

theorem epsO_conj (s g : AbsGaloisRat) : WeilDeligneTheory.A.integralCyclotomicCharacter₂ p (s * g * s⁻¹) = WeilDeligneTheory.A.integralCyclotomicCharacter₂ p g := by
  simp only [map_mul, map_inv]; rw [mul_comm, inv_mul_cancel_left]

end RegularReciprocity.CyclotomicCharIntegral
end
section

open scoped Pointwise
open DworkFamily.St

namespace RegularReciprocity.CyclotomicCharIntegral
open St PadicHodgeComparison

theorem thetaW_of_cmCharacterExistence (h25 : WeilDeligneTheory.CMCharacterExistence) (hcf : WeilDeligneTheory.T.ChrFin 1) (hch : DeRhamCharacterPotCrystalline) (C : ∀ (p : ℕ) [Fact p.Prime], Ctx p)
    (B : Basic) : ThetaW := by
  intro p _ E A hE
  obtain ⟨nf, cmE⟩ := hE.1
  have fd : IsFiniteOverRat E := inferInstance
  obtain ⟨c, hc⟩ := B.cm.1
  have cc : c * c = 1 := (B.cm.2.1 c hc).1
  have cE : c ∉ Gal E := ((B.cm.2.2.2.2 E fd).2.2.1.1 hE.1).2 c hc
  have rel2 : (⊥ : Fld).relfinrank E = 2 := by rw [IntermediateField.relfinrank_bot_left]; exact hE.2.1
  have i2 : (Gal E).index = 2 := by
    have := (CharactersWithLocalConditions.relfinrank_eq (bot_le : (⊥ : Fld) ≤ E)).1
    rw [rel2] at this
    have top : CharactersWithLocalConditions.Gal (⊥ : Fld) = ⊤ := eq_top_iff.2 fun g _ => AutomorphyLiftingStatement.Gal_bot g
    rw [top, Subgroup.relIndex_top_right] at this
    exact this.symm
  have par : ∀ a b : AbsGaloisRat, a * b ∈ Gal E ↔ (a ∈ Gal E ↔ b ∈ Gal E) := fun a b => Subgroup.mul_mem_iff_of_index_two i2
  obtain ⟨P0, m0, h0⟩ := max_over' (Fact.out : p.Prime)
  let P : Bool → Ideal Zb := fun b => cond b P0 (c • P0)
  have pP : ∀ b, (P b).IsMaximal ∧ (p : Zb) ∈ P b := fun b => by
    cases b
    · exact ⟨WeilDeligneTheory.A.max_smul m0 c, mem_smul_nat c h0⟩
    · exact ⟨m0, h0⟩
  have dg : ∀ b, ∀ s : AbsGaloisRat, s • P b = P b → s ∈ Gal E := fun b s h => hE.2.2 _ (pP b).1 (pP b).2 h
  have dist : ∀ b b' (g : AbsGaloisRat), g ∈ Gal E → P b' = g • P b → b = b' := by
    intro b b' g hg e
    cases b <;> cases b'
    · rfl
    · change P0 = g • c • P0 at e
      have := dg true (g * c) (by change (g * c) • P0 = P0; rw [mul_smul]; exact e.symm)
      exact absurd (((par g c).1 this).1 hg) cE
    · change c • P0 = g • P0 at e
      have := dg true (c * g) (by change (c * g) • P0 = P0; rw [mul_smul, ← e, ← mul_smul c c P0, cc, one_smul])
      exact absurd (((par c g).1 this).2 hg) cE
    · rfl
  have cover : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → ∃ b, ∃ g ∈ Gal E, Q = g • P b := by
    intro Q hQ hp
    obtain ⟨g, e⟩ := AutomorphyLiftingStatement.same_bot Fact.out m0 hQ h0 hp
    by_cases hg : g ∈ Gal E
    · exact ⟨true, g, hg, e⟩
    · refine ⟨false, g * c, (par g c).2 (iff_of_false hg cE), ?_⟩
      change Q = (g * c) • c • P0
      rw [e, mul_smul, ← mul_smul c c P0, cc, one_smul]
  have fdb : IsFiniteOverRat (⊥ : Fld) := inferInstance
  have trb : AutomorphyLiftingStatement.TR (⊥ : Fld) := by
    obtain ⟨_, h⟩ := ((B.cm.2.2.2.2 ⊥ fdb).2.1).2 fun c _ => AutomorphyLiftingStatement.Gal_bot c
    exact ⟨fdb, h⟩
  let ψ : Bool → AbsGaloisRat → (AutomorphyLiftingStatement.Ol p)ˣ := fun b g => WeilDeligneTheory.A.integralCyclotomicCharacter₂ p g ^ (cond b (-A) A)
  have chψ : ∀ b (H : Subgroup AbsGaloisRat), TensorProductLifting.IsCh H (ψ b) := fun b H => WeilDeligneTheory.A.isWeilCharacter_zpow WeilDeligneTheory.A.isWeilCharacter_integralCyclotomicCharacter _
  obtain ⟨θ, a1, a2, a3⟩ := h25 p ⊥ E Bool P (fun _ => 1) ψ trb bot_le rel2 inferInstance
    (fun b => (pP b).1) (fun b b' ⟨g, hg, e⟩ => dist b b' g hg e)
    (fun Q hQ hp => (cover Q hQ hp).elim fun b ⟨g, hg, e⟩ => ⟨b, g, hg, e⟩)
    (fun b s _ => (cover _ (WeilDeligneTheory.A.max_smul (pP b).1 s) (mem_smul_nat s (pP b).2)).elim
      fun b' ⟨g, hg, e⟩ => ⟨b', g, hg, e⟩)
    (WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.2 ⟨fun _ _ _ _ => by simp, continuousOn_const⟩) (fun b => WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.2 (chψ b _))
    (fun i i' s _ hs e g _ => by
      have ne : i ≠ i' := fun h => hs (dg i s (by subst h; exact e.symm))
      simp only [ψ, epsO_conj]
      rcases i with _ | _ <;> rcases i' with _ | _
      · exact absurd rfl ne
      · simp
      · simp
      · exact absurd rfl ne)
    (fun i _ j hj => by rw [pullL_eq_pullR_chRep]; exact (loc_eps (C p) fd hj _ (fieldValuedCharacter_epsO_zpow _)).1)
    (fun b g hg => dg b g (CharactersWithLocalConditions.Ine_le_Dec _ hg.1)) (fun _ _ _ _ _ _ => rfl)
  have a1' := WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.1 a1
  have rθ : IsRep E (chRep (fieldValuedCharacter θ)) := isRep_chRep_fieldValuedCharacter a1'
  have side : ∀ (j : Qb →+* Ql p) b (g : AbsGaloisRat), g ∈ Gal E → Ind j (g • P b) → ∀ b' (g' : AbsGaloisRat), g' ∈ Gal E →
      Ind j (g' • P b') → b = b' := fun j b g hg h b' g' hg' h' =>
    dist b b' (g'⁻¹ * g) (mul_mem (inv_mem hg') hg) (by rw [mul_smul, ind_uniq h h', inv_smul_smul])
  classical
  let a : (Qb →+* Ql p) → ℤ := fun j => if ∃ g ∈ Gal E, Ind j (g • P true) then A else -A
  have aj : ∀ j b (g : AbsGaloisRat), g ∈ Gal E → Ind j (g • P b) → a j = cond b A (-A) := by
    intro j b g hg h
    cases b
    · refine if_neg ?_
      rintro ⟨g', hg', h'⟩
      exact Bool.false_ne_true (side j false g hg h true g' hg' h')
    · exact if_pos ⟨g, hg, h⟩
  have jb : ∀ j : Qb →+* Ql p, ∃ b, ∃ g ∈ Gal E, Ind j (g • P b) := fun j => by
    obtain ⟨Q, mQ, pQ, hQ⟩ := (C p).tr.ind j
    obtain ⟨b, g, hg, rfl⟩ := cover Q mQ pQ
    exact ⟨b, g, hg, hQ⟩
  have unr : IsUnramifiedAlmostEverywhere E (chRep (fieldValuedCharacter θ)) := by
    obtain ⟨N, fN, hN⟩ := hcf p E θ fd a1
    obtain ⟨B0, hB⟩ := (C p).ram N fN
    refine ⟨insert p B0, fun Q hQ off g hg => chRep_eq_one ?_⟩
    have t := hN Q hQ (off p (Finset.mem_insert_self _ _) Fact.out) g
      ⟨hg.1, hB Q hQ (fun q hq => off q (Finset.mem_insert_of_mem hq)) hg.1⟩
    simp [fieldValuedCharacter, t]
  have geoDR : Geo .dR E (fun j => {a j}) (chRep (fieldValuedCharacter θ)) := geo_of_loc (C p) fd rθ unr fun Q hQ hp => by
    obtain ⟨b, g, hg, rfl⟩ := cover Q hQ hp
    refine ⟨fieldValuedCharacter (ψ b), isRep_chRep_fieldValuedCharacter (chψ b _), fun x hx => ?_, fun j hj => ?_⟩
    · have m : g⁻¹ * x * g ∈ WeilDeligneTheory.LocalInertiaGroup E (P b) :=
        ⟨by have := PadicHodgeComparison.conj_mem_inertia_smul₇ g hx.1; simp only [inv_smul_smul] at this; exact this,
          (mul_mem (mul_mem (inv_mem hg) hx.2) hg : g⁻¹ * x * g ∈ Gal E)⟩
      have e1 := a3 b _ m
      rw [WeilDeligneTheory.A.hom_conj a1'.1 hg hx.2, WeilDeligneTheory.A.hom_conj (chψ b (Gal E)).1 hg hx.2] at e1
      simp only [fieldValuedCharacter, e1]
    · rw [aj j b g hg hj]
      have := loc_eps (C p) fd hj (cond b (-A) A) (fieldValuedCharacter_epsO_zpow _)
      have e2 : ({-(cond b (-A) A)} : Multiset ℤ) = {cond b A (-A)} := by cases b <;> simp
      rw [e2] at this
      exact this
  refine ⟨fieldValuedCharacter θ, a, hch p E _ (chRep (fieldValuedCharacter θ)) fd geoDR, fun j => ?_, fun c' hc' => ⟨fun j => ?_, fun g hg => ?_⟩⟩
  · by_cases h : ∃ g ∈ Gal E, Ind j (g • P true)
    · exact .inl (if_pos h)
    · exact .inr (if_neg h)
  · have cc' : c' * c' = 1 := (B.cm.2.1 c' hc').1
    have cE' : c' ∉ Gal E := ((B.cm.2.2.2.2 E fd).2.2.1.1 hE.1).2 c' hc'
    obtain ⟨b, g, hg, hj⟩ := jb j
    have mem : c' * g * c ∈ Gal E := (par _ c).2 (iff_of_false (fun h => cE' (((par c' g).1 h).2 hg)) cE)
    have hI : Ind (j.comp (c' : Qb →+* Qb)) ((c' * g * c) • P (!b)) := by
      have e1 : (c' * g * c) • P (!b) = c' • g • P b := by
        cases b
        · change (c' * g * c) • P0 = c' • g • c • P0
          rw [mul_smul, mul_smul]
        · change (c' * g * c) • c • P0 = c' • g • P0
          rw [mul_smul, mul_smul, ← mul_smul c c P0, cc, one_smul]
      rw [e1]
      apply ind_smul
      rwa [← mul_smul, cc', one_smul]
    rw [aj _ _ _ mem hI, aj j b g hg hj]
    cases b <;> simp
  · have cc' : c' * c' = 1 := (B.cm.2.1 c' hc').1
    have cE' : c' ∉ Gal E := ((B.cm.2.2.2.2 E fd).2.2.1.1 hE.1).2 c' hc'
    have hinv : c'⁻¹ = c' := inv_eq_of_mul_eq_one_right cc'
    have e : θ g * θ (c' * g * c') = 1 := by simpa [hinv] using a2 c' (AutomorphyLiftingStatement.Gal_bot c') cE' g hg
    simp only [fieldValuedCharacter, ← map_mul, e, map_one]

end RegularReciprocity.CyclotomicCharIntegral
end
