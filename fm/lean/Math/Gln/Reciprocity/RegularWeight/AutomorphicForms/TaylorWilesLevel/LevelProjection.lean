import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Annihilators.CocycleCriterion
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AllWeights.RingComparison
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.ComplexBaseChange
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace TaylorWilesLevelProjection
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] {E : LocalLiftingRing.Cf l} {J : NormFunctor.LvJ L m}
  {S : Finset (Pl L)} {q n : ℕ} (Y : WeightedShifting.TaylorWilesLevelData₂ E J S q n)
abbrev K1 : Subgroup (GLa L m) := Y.D.lev (NormFunctor.IwahoriPowerSubgroupPi Y.w m (l ^ n))
def S0 (l : ℕ) (S₂ : Finset (Pl L)) : Finset (Pl L) := S₂.filter (· ∉ UnitaryTraceFormula.ovP L l)

variable {Y}
theorem mem_K1 (hp : ∀ g i, Y.D.p g i = localComponentGL (Y.w i) g) {g : GLa L m} :
    g ∈ K1 Y ↔ (∀ v, v ∉ UnitaryTraceFormula.ovP L l → localComponentGL v g ∈ J v) ∧ ∀ i, localComponentGL (Y.w i) g ∈ NormFunctor.IwahoriPowerSubgroup (Y.w i) m (l ^ n) := by
  show g ∈ prodGL (fun w => if w ∈ UnitaryTraceFormula.ovP L l then ⊤ else J w) ⊓ (NormFunctor.IwahoriPowerSubgroupPi Y.w m (l ^ n)).comap Y.D.p ↔ _
  rw [Subgroup.mem_inf, Subgroup.mem_comap, ProjectionToPlacesOverL.mem_prod, Subgroup.mem_pi]
  refine and_congr ⟨fun h v hv => ?_, fun h v => ?_⟩ ⟨fun h i => ?_, fun h i _ => ?_⟩
  · have := h v; rwa [if_neg hv] at this
  · by_cases hv : v ∈ UnitaryTraceFormula.ovP L l
    · rw [if_pos hv]; exact Subgroup.mem_top _
    · rw [if_neg hv]; exact h v hv
  · rw [← hp]; exact h i (Set.mem_univ _)
  · rw [hp]; exact h i

theorem mem_levelTaylorWiles_iff {S₂ : Finset (Pl L)} {g : GLa L m} :
    g ∈ (WeightedShifting.levelTaylorWiles l m q (l ^ n) S₂ Y.w).K ↔ ∀ v, localComponentGL v g ∈ (if v ∈ S₂ then ⊤ else
      if ∃ i, Y.w i = v then NormFunctor.IwahoriPowerSubgroup (v := v) m (l ^ n) else SymplecticTransfer.IntegralGLSubgroup v (Fin m)) :=
  ProjectionToPlacesOverL.mem_prod

theorem iwahoriPowerSubgroup_le₂ (v : Pl L) : NormFunctor.IwahoriPowerSubgroup (v := v) m (l ^ n) ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin m) := fun x hx => by
  rw [NormFunctor.LocalComponentCommutation.integralGL_eq_Kx]; exact NormFunctor.HeckeFixedSubmoduleBasics.iwahori_le_maximalCompact₃ (NormFunctor.HeckeFixedSubmoduleBasics.iwahoriPowerSubgroup_le_iwahori₂ hx)

variable {e : GLa L m →* GLa L m} {S₂ : Finset (Pl L)}
  (hc : ∀ g w, localComponentGL w (e g) = if w ∈ S0 l S₂ then localComponentGL w g else 1)
include hc

theorem cmp_fS (g : GLa L m) (v : Pl L) :
    localComponentGL v ((e g)⁻¹ * g) = if v ∈ S0 l S₂ then 1 else localComponentGL v g := by
  rw [map_mul, map_inv, hc]
  split_ifs <;> simp

theorem mem_S0 {v : Pl L} : v ∈ S0 l S₂ ↔ v ∈ S₂ ∧ v ∉ UnitaryTraceFormula.ovP L l := by
  simp [S0]

theorem sPart (hp : ∀ g i, Y.D.p g i = localComponentGL (Y.w i) g) (hJ : NormFunctor.IsHyperspecialOutsideLevel l J S) (hS : S ⊆ S₂)
    (hw : ∀ i, Y.w i ∉ S₂) (hi : ∀ g, e (e g) = e g) (hm : ∀ g h, e h = 1 → e g * h = h * e g) :
    SPartProjection (NormFunctor.arithmeticSubgroupEmbedding l J) (K1 Y) (WeightedShifting.levelTaylorWiles l m q (l ^ n) S₂ Y.w).K ((WeightedShifting.arithmeticGroupOfLevel m S₂ J).subgroupOf (NormFunctor.levelArithmeticSubgroup l J)) e where
  idem := hi
  comm := hm
  eK k hk := by
    rw [mem_K1 hp] at hk ⊢
    refine ⟨fun v hv => ?_, fun i => ?_⟩
    · rw [hc]; split_ifs
      · exact hk.1 v hv
      · exact one_mem _
    · rw [hc, if_neg fun h => hw i (mem_S0 hc |>.1 h).1]; exact one_mem _
  memP g := by
    rw [mem_levelTaylorWiles_iff, mem_K1 hp]
    constructor
    · intro h
      refine ⟨fun v hv => ?_, fun i => ?_⟩
      · rw [cmp_fS hc]
        split_ifs with h0
        · exact one_mem _
        · have hv2 : v ∉ S₂ := fun h2 => h0 ((mem_S0 hc).2 ⟨h2, hv⟩)
          have hvS : v ∉ S := fun h' => hv2 (hS h')
          have := h v
          rw [if_neg hv2] at this
          rw [hJ.off v hvS]
          split_ifs at this
          · exact iwahoriPowerSubgroup_le₂ v this
          · exact this
      · have hw0 : Y.w i ∉ S0 l S₂ := fun h0 => hw i ((mem_S0 hc).1 h0).1
        rw [cmp_fS hc, if_neg hw0]
        have := h (Y.w i)
        rwa [if_neg (hw i), if_pos ⟨i, rfl⟩] at this
    · rintro ⟨h1, h2⟩ v
      split_ifs with hv hex
      · exact Subgroup.mem_top _
      · obtain ⟨i, rfl⟩ := hex
        have := h2 i
        rwa [cmp_fS hc, if_neg fun h0 => hv ((mem_S0 hc).1 h0).1] at this
      · have hvS : v ∉ S := fun h' => hv (hS h')
        have hvl : v ∉ UnitaryTraceFormula.ovP L l := fun h' => hvS (hJ.ell v h')
        have := h1 v hvl
        rwa [cmp_fS hc, if_neg fun h0 => hv ((mem_S0 hc).1 h0).1, hJ.off v hvS] at this
  memG γ := by
    rw [Subgroup.mem_subgroupOf, mem_K1 hp]
    change (γ : GLq L m) ∈ ⨅ w ∈ S₂, (J w).comap ((localComponentGL w).comp (rationalToAdelicGL₅ L m)) ↔ _
    simp only [Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.coe_comp, Function.comp_apply]
    have hγ : (γ : GLq L m) ∈ ⨅ w ∈ UnitaryTraceFormula.ovP L l, (J w).comap ((localComponentGL w).comp (rationalToAdelicGL₅ L m)) := γ.2
    simp only [Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.coe_comp, Function.comp_apply] at hγ
    constructor
    · intro h
      refine ⟨fun v hv => ?_, fun i => ?_⟩
      · rw [hc]; split_ifs with h0
        · exact h v ((mem_S0 hc).1 h0).1
        · exact one_mem _
      · rw [hc, if_neg fun h0 => hw i ((mem_S0 hc).1 h0).1]; exact one_mem _
    · rintro ⟨h1, -⟩ v hv
      by_cases hl : v ∈ UnitaryTraceFormula.ovP L l
      · exact hγ v hl
      · have := h1 v hl
        rwa [hc, if_pos ((mem_S0 hc).2 ⟨hv, hl⟩)] at this
omit hc

theorem approx (hP : PartGL) (hp : ∀ g i, Y.D.p g i = localComponentGL (Y.w i) g) (hJ : NormFunctor.IsHyperspecialOutsideLevel l J S) (hS : S ⊆ S₂)
    (hw : ∀ i, Y.w i ∉ S₂) (hc : ∀ g w, localComponentGL w (e g) = if w ∈ S0 l S₂ then localComponentGL w g else 1) (g : GLa L m) :
    ∃ γ : NormFunctor.levelArithmeticSubgroup l J, e (NormFunctor.arithmeticSubgroupEmbedding l J γ * g) ∈ K1 Y := by
  obtain ⟨e₂, hc₂, -, -, hK⟩ := hP L m S₂
  obtain ⟨γ₀, hγ₀⟩ := hK (prodGL J) (ProjectionToPlacesOverL.lev_prod hJ.lev) (e g)
  rw [ProjectionToPlacesOverL.mem_prod] at hγ₀
  have key : ∀ v ∈ S₂, localComponentGL v (rationalToAdelicGL₅ L m γ₀) * localComponentGL v (e g) ∈ J v := fun v hv => by
    have := hγ₀ v; rwa [hc₂, if_pos hv, map_mul] at this
  have hg : γ₀ ∈ NormFunctor.levelArithmeticSubgroup l J := by
    change γ₀ ∈ ⨅ w ∈ UnitaryTraceFormula.ovP L l, (J w).comap ((localComponentGL w).comp (rationalToAdelicGL₅ L m))
    simp only [Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.coe_comp, Function.comp_apply]
    intro v hv
    have := key v (hS (hJ.ell v hv))
    rwa [hc, if_neg fun h0 => ((mem_S0 hc).1 h0).2 hv, mul_one] at this
  refine ⟨⟨γ₀, hg⟩, ?_⟩
  rw [mem_K1 hp]
  refine ⟨fun v hv => ?_, fun i => ?_⟩
  · rw [hc]; split_ifs with h0
    · have := key v ((mem_S0 hc).1 h0).1
      rwa [hc, if_pos h0, ← map_mul] at this
    · exact one_mem _
  · rw [hc, if_neg fun h0 => hw i ((mem_S0 hc).1 h0).1]; exact one_mem _
end TaylorWilesLevelProjection
end IntegralDuality
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL Level)
open AutomorphyLiftingStatement (Ol)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace KillingAtTaylorWilesLevel
open CocycleLevelKilling TaylorWilesLevelProjection
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] {E : LocalLiftingRing.Cf l} {J : NormFunctor.LvJ L m}
  {S : Finset (Pl L)} {q n : ℕ} (Y : WeightedShifting.TaylorWilesLevelData₂ E J S q n) (S₂ : Finset (Pl L))
def oJ : WeightedShifting.TaylorWilesVariableIndexGL m q (WeightedShifting.addTaylorWilesPlaces S₂ Y.w) → MonoidAlgebra (Ol l) (GLa L m) :=
  Sum.elim (fun x => ArithmeticGroupCohomology.dbl (Ol l) (localToAdelicGL x.1.1) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin m))
      (if x.2.2 then UnitaryTraceFormula.tk x.1.1 m x.2.1 else (UnitaryTraceFormula.tk x.1.1 m x.2.1)⁻¹))
    (Sum.elim (fun z => MonoidAlgebra.single (localToAdelicGL (Y.w z.1) (TameTaylorWilesSystems.diagonalPowerOnSet (Y.u z.1) {z.2})) 1)
      (Sum.elim (fun z => ArithmeticGroupCohomology.dbl (Ol l) (localToAdelicGL (Y.w z.1)) (NormFunctor.IwahoriPowerSubgroup (v := Y.w z.1) m (l ^ n))
          (TameTaylorWilesSystems.diagonalPowerOnSet (Y.ϖ z.1) (TameTaylorWilesSystems.firstS m ((z.2 : ℕ) + 1))))
        fun z => ArithmeticGroupCohomology.dbl (Ol l) (localToAdelicGL (cP (Y.w z.1))) (SymplecticTransfer.IntegralGLSubgroup (cP (Y.w z.1)) (Fin m)) (UnitaryTraceFormula.tk (cP (Y.w z.1)) m z.2)))
variable {Y S₂}
theorem op_sub {a : (WeightedShifting.levelTaylorWiles l m q (l ^ n) S₂ Y.w).Act (WeightedShifting.HeckeRingGLTaylorWiles l m q (WeightedShifting.addTaylorWilesPlaces S₂ Y.w))} (hs : WeightedShifting.IsHeckeActionGLTaylorWiles Y.ϖ Y.u a) :
    ∀ i, a.op (X i) - oJ Y S₂ i ∈ (WeightedShifting.levelTaylorWiles l m q (l ^ n) S₂ Y.w).ideal := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  rintro (x | z | z | z)
  exacts [h1 x, h2 z, h3 z, h4 z]

theorem e_loc {e : GLa L m →* GLa L m} (hc : ∀ g w, localComponentGL w (e g) = if w ∈ S0 l S₂ then localComponentGL w g else 1)
    {v : Pl L} (hv : v ∉ S₂) (x : GL (Fin m) (Fv L v)) : e (localToAdelicGL v x) = 1 :=
  ProjectionToPlacesOverL.gl_ext fun w => by
    rw [hc, map_one]
    split_ifs with h
    · exact ProjectionToPlacesOverL.cmp_loc_ne (fun e' => hv (by rw [← e']; exact ((mem_S0 hc).1 h).1)) _
    · rfl

theorem onKer_operatorFamily {e : GLa L m →* GLa L m} (hc : ∀ g w, localComponentGL w (e g) = if w ∈ S0 l S₂ then localComponentGL w g else 1)
    (hw : ∀ i, Y.w i ∉ S₂) (hcS : ∀ v ∈ S₂, cP v ∈ S₂) (i : WeightedShifting.TaylorWilesVariableIndexGL m q (WeightedShifting.addTaylorWilesPlaces S₂ Y.w)) : OnKer e (oJ Y S₂ i) := by
  have hd : ∀ {v : Pl L} (K : Subgroup (GL (Fin m) (Fv L v))) (δ : GL (Fin m) (Fv L v)), v ∉ S₂ →
      OnKer e (ArithmeticGroupCohomology.dbl (Ol l) (localToAdelicGL v) K δ) := fun K δ hv g hg => by
    obtain ⟨h, rfl⟩ := dbl_supp _ K δ g hg
    exact e_loc hc hv h
  have hcw : ∀ i, cP (Y.w i) ∉ S₂ := fun i h => hw i (by rw [← UnitaryLift.conjPlace_conjPlace₆ (Y.w i)]; exact hcS _ h)
  rcases i with x | z | z | z
  · refine hd _ _ fun h => x.1.2.1 ?_
    simp only [WeightedShifting.addTaylorWilesPlaces, Finset.mem_union]; exact Or.inl (Or.inl h)
  · exact onKer_single (e_loc hc (hw z.1) _) 1
  · exact hd _ _ (hw z.1)
  · exact hd _ _ (hcw z.1)
theorem comm_lev {S' 𝒢 I : Type} [CommRing S'] [Group 𝒢] {Lv : Level S' 𝒢} (a : Lv.Act (MvPolynomial I S'))
    (o : I → MonoidAlgebra S' 𝒢) (ho : ∀ i, a.op (X i) - o i ∈ Lv.ideal) (i j : I) :
    o i ∈ Lv.hecke ∧ o i * o j - o j * o i ∈ Lv.ideal := by
  have hh : ∀ i, o i ∈ Lv.hecke := fun i => by
    have := sub_mem (a.mem (X i)) (ProjectionToPlacesOverL.ideal_le_hecke _ (ho i)); simpa using this
  refine ⟨hh i, ?_⟩
  have hi : o i - a.op (X i) ∈ Lv.ideal := by rw [← neg_sub]; exact neg_mem (ho i)
  have hj : o j - a.op (X j) ∈ Lv.ideal := by rw [← neg_sub]; exact neg_mem (ho j)
  have e1 := ProjectionToPlacesOverL.mul_mod _ hi hj (hh j)
  have e2 := ProjectionToPlacesOverL.mul_mod _ hj hi (hh i)
  have e3 := ProjectionToPlacesOverL.comm_mod _ a (X i) (X j)
  have := add_mem (sub_mem e1 e2) e3
  convert this using 1; abel

section grp
theorem killsCohomology_coefW_of_group_iso {Λ T Γ Γ' 𝒢 N : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group Γ'] [Group 𝒢]
    [AddCommGroup N] [Module Λ N] {Lv : Level Λ 𝒢} (a : Lv.Act T) (ρ : Representation Λ Γ N)
    (ρ' : Representation Λ Γ' N) (ι : Γ →* 𝒢) (ι' : Γ' →* 𝒢) (p : Γ →* Γ') (q : Γ' →* Γ) (hpq : ∀ x, p (q x) = x)
    (hρ : ∀ γ, ρ' (p γ) = ρ γ) (hι : ∀ γ, ι' (p γ) = ι γ) (hρ' : ∀ γ, ρ (q γ) = ρ' γ) (hι' : ∀ γ, ι (q γ) = ι' γ)
    (t : T) {n : ℕ} (h : KillsCohomologyOnCocycles (AutomorphicCohomology.coefficientModule a ρ ι) n (fun v => t • v)) : KillsCohomologyOnCocycles (AutomorphicCohomology.coefficientModule a ρ' ι') n (fun v => t • v) :=
  killsCohomologyOnCocycles_of_group_iso p q hpq (AddMonoidHom.id _) (AddMonoidHom.id _)
    (fun γ x => ArithmeticGroupCohomology.Fn.ext (a := a) fun g => by
      show ρ' (p γ) (x.val ((ι' (p γ))⁻¹ * g)) = ρ γ (x.val ((ι γ)⁻¹ * g)); rw [hρ, hι])
    (fun γ x => ArithmeticGroupCohomology.Fn.ext (a := a) fun g => by
      show ρ (q γ) (x.val ((ι (q γ))⁻¹ * g)) = ρ' γ (x.val ((ι' γ)⁻¹ * g)); rw [hρ', hι'])
    (fun x => rfl) _ _ (fun x => rfl) h

variable {d b j : ℕ} {W : NormFunctor.levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (LocalLiftingRing.OE E)}
omit [IsCMField L] in
theorem iota_p (h : WeightedShifting.arithmeticGroupOfLevel m S₂ J ≤ NormFunctor.levelArithmeticSubgroup l J) (γ : WeightedShifting.arithmeticGroupOfLevel m S₂ J) :
    ((NormFunctor.arithmeticSubgroupEmbedding l J).comp ((WeightedShifting.arithmeticGroupOfLevel m S₂ J).subgroupOf (NormFunctor.levelArithmeticSubgroup l J)).subtype)
      ((Subgroup.subgroupOfEquivOfLe h).symm.toMonoidHom γ) = ((rationalToAdelicGL₅ L m).comp (WeightedShifting.arithmeticGroupOfLevel m S₂ J).subtype) γ := by
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, NormFunctor.arithmeticSubgroupEmbedding, MonoidHom.comp_apply,
    Subgroup.coe_subtype, Subgroup.coe_subtype, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom,
    Subgroup.subgroupOfEquivOfLe_symm_apply_coe_coe]
omit [IsCMField L] in
theorem iota_q (h : WeightedShifting.arithmeticGroupOfLevel m S₂ J ≤ NormFunctor.levelArithmeticSubgroup l J) (γ : (WeightedShifting.arithmeticGroupOfLevel m S₂ J).subgroupOf (NormFunctor.levelArithmeticSubgroup l J)) :
    ((rationalToAdelicGL₅ L m).comp (WeightedShifting.arithmeticGroupOfLevel m S₂ J).subtype) ((Subgroup.subgroupOfEquivOfLe h).toMonoidHom γ) =
      ((NormFunctor.arithmeticSubgroupEmbedding l J).comp ((WeightedShifting.arithmeticGroupOfLevel m S₂ J).subgroupOf (NormFunctor.levelArithmeticSubgroup l J)).subtype) γ := by
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, NormFunctor.arithmeticSubgroupEmbedding, MonoidHom.comp_apply,
    Subgroup.coe_subtype, Subgroup.coe_subtype, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom,
    Subgroup.subgroupOfEquivOfLe_apply_coe]
omit [IsCMField L] in
theorem rho_p (h : WeightedShifting.arithmeticGroupOfLevel m S₂ J ≤ NormFunctor.levelArithmeticSubgroup l J) (γ : WeightedShifting.arithmeticGroupOfLevel m S₂ J) :
    WeightedShifting.wRep l b d ((WeightedShifting.latticeRepOverIntegers W).comp ((WeightedShifting.arithmeticGroupOfLevel m S₂ J).subgroupOf (NormFunctor.levelArithmeticSubgroup l J)).subtype)
      ((Subgroup.subgroupOfEquivOfLe h).symm.toMonoidHom γ) = WeightedShifting.wRep l b d ((WeightedShifting.latticeRepOverIntegers W).comp (Subgroup.inclusion h)) γ := by
  have e1 : (((WeightedShifting.arithmeticGroupOfLevel m S₂ J).subgroupOf (NormFunctor.levelArithmeticSubgroup l J)).subtype ((Subgroup.subgroupOfEquivOfLe h).symm.toMonoidHom γ))
      = Subgroup.inclusion h γ := by
    apply Subtype.ext
    rw [Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom, Subgroup.subgroupOfEquivOfLe_symm_apply_coe_coe,
      Subgroup.coe_inclusion]
  have key : ((WeightedShifting.latticeRepOverIntegers W).comp ((WeightedShifting.arithmeticGroupOfLevel m S₂ J).subgroupOf (NormFunctor.levelArithmeticSubgroup l J)).subtype)
      ((Subgroup.subgroupOfEquivOfLe h).symm.toMonoidHom γ) = ((WeightedShifting.latticeRepOverIntegers W).comp (Subgroup.inclusion h)) γ := by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, e1]
  apply LinearMap.ext (R := Ol l); intro v
  simp only [WeightedShifting.wRep, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [key]
omit [IsCMField L] in
theorem rho_q (h : WeightedShifting.arithmeticGroupOfLevel m S₂ J ≤ NormFunctor.levelArithmeticSubgroup l J) (γ : (WeightedShifting.arithmeticGroupOfLevel m S₂ J).subgroupOf (NormFunctor.levelArithmeticSubgroup l J)) :
    WeightedShifting.wRep l b d ((WeightedShifting.latticeRepOverIntegers W).comp (Subgroup.inclusion h)) ((Subgroup.subgroupOfEquivOfLe h).toMonoidHom γ) =
      WeightedShifting.wRep l b d ((WeightedShifting.latticeRepOverIntegers W).comp ((WeightedShifting.arithmeticGroupOfLevel m S₂ J).subgroupOf (NormFunctor.levelArithmeticSubgroup l J)).subtype) γ := by
  have e1 : Subgroup.inclusion h ((Subgroup.subgroupOfEquivOfLe h).toMonoidHom γ) =
      ((WeightedShifting.arithmeticGroupOfLevel m S₂ J).subgroupOf (NormFunctor.levelArithmeticSubgroup l J)).subtype γ := by
    apply Subtype.ext
    rw [Subgroup.coe_inclusion, MulEquiv.coe_toMonoidHom, Subgroup.subgroupOfEquivOfLe_apply_coe, Subgroup.coe_subtype]
  have key : ((WeightedShifting.latticeRepOverIntegers W).comp (Subgroup.inclusion h)) ((Subgroup.subgroupOfEquivOfLe h).toMonoidHom γ) =
      ((WeightedShifting.latticeRepOverIntegers W).comp ((WeightedShifting.arithmeticGroupOfLevel m S₂ J).subgroupOf (NormFunctor.levelArithmeticSubgroup l J)).subtype) γ := by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, e1]
  apply LinearMap.ext (R := Ol l); intro v
  simp only [WeightedShifting.wRep, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [key]
theorem killsCohomology_coefW_congruenceSubgroup {T : Type} [CommRing T] [Algebra (Ol l) T] {Lv : Level (Ol l) (GLa L m)} (a : Lv.Act T)
    (h : WeightedShifting.arithmeticGroupOfLevel m S₂ J ≤ NormFunctor.levelArithmeticSubgroup l J) (t : T) (hJt : KillsCohomologyOnCocycles (AutomorphicCohomology.coefficientModule a (WeightedShifting.wRep l b d ((WeightedShifting.latticeRepOverIntegers W).comp (Subgroup.inclusion h)))
      ((rationalToAdelicGL₅ L m).comp (WeightedShifting.arithmeticGroupOfLevel m S₂ J).subtype)) j (fun v => t • v)) :
    KillsCohomologyOnCocycles (AutomorphicCohomology.coefficientModule a (WeightedShifting.wRep l b d ((WeightedShifting.latticeRepOverIntegers W).comp ((WeightedShifting.arithmeticGroupOfLevel m S₂ J).subgroupOf (NormFunctor.levelArithmeticSubgroup l J)).subtype))
      ((NormFunctor.arithmeticSubgroupEmbedding l J).comp ((WeightedShifting.arithmeticGroupOfLevel m S₂ J).subgroupOf (NormFunctor.levelArithmeticSubgroup l J)).subtype)) j (fun v => t • v) :=
  killsCohomology_coefW_of_group_iso a _ _ _ _ (Subgroup.subgroupOfEquivOfLe h).symm.toMonoidHom (Subgroup.subgroupOfEquivOfLe h).toMonoidHom
    (fun x => (Subgroup.subgroupOfEquivOfLe h).symm_apply_apply x) (rho_p h) (iota_p h) (rho_q h) (iota_q h) t hJt
end grp

variable {d b j : ℕ} {W : NormFunctor.levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (LocalLiftingRing.OE E)} {h : WeightedShifting.arithmeticGroupOfLevel m S₂ J ≤ NormFunctor.levelArithmeticSubgroup l J}
theorem kill_K1 (hP : PartGL) (hSh : ShP) (hp : ∀ g i, Y.D.p g i = localComponentGL (Y.w i) g) (hJ : NormFunctor.IsHyperspecialOutsideLevel l J S)
    (hS : S ⊆ S₂) (hcS : ∀ v ∈ S₂, cP v ∈ S₂) (hw : ∀ i, Y.w i ∉ S₂)
    {a : (WeightedShifting.levelTaylorWiles l m q (l ^ n) S₂ Y.w).Act (WeightedShifting.HeckeRingGLTaylorWiles l m q (WeightedShifting.addTaylorWilesPlaces S₂ Y.w))} (hs : WeightedShifting.IsHeckeActionGLTaylorWiles Y.ϖ Y.u a)
    {I : Ideal (WeightedShifting.HeckeRingGLTaylorWiles l m q (WeightedShifting.addTaylorWilesPlaces S₂ Y.w))} (hI : WeightedShifting.Kills I (WeightedShifting.TaylorWilesCongruenceCohomology a W h b j)) :
    ∃ a' : (Level.triv (Ol l) (K1 Y)).Act (WeightedShifting.HeckeRingGLTaylorWiles l m q (WeightedShifting.addTaylorWilesPlaces S₂ Y.w)), (∀ i, a'.op (X i) = oJ Y S₂ i) ∧
      ∀ t ∈ I, ∀ x : AutomorphicCohomology.coefficientCohomology a' (WeightedShifting.wRep l b d (WeightedShifting.latticeRepOverIntegers W)) (NormFunctor.arithmeticSubgroupEmbedding l J) j, t • x = 0 := by
  obtain ⟨e, hc, hi, hm, -⟩ := hP L m (S0 l S₂)
  have hsp := sPart hc hp hJ hS hw hi hm (q := q) (n := n)
  have hK := onKer_operatorFamily hc hw hcS (Y := Y) (l := l)
  have hL' : ∀ i, oJ Y S₂ i ∈ (Level.triv (Ol l) (WeightedShifting.levelTaylorWiles l m q (l ^ n) S₂ Y.w).K).hecke ∧
      ∀ i', oJ Y S₂ i * oJ Y S₂ i' - oJ Y S₂ i' * oJ Y S₂ i ∈
        (Level.triv (Ol l) (WeightedShifting.levelTaylorWiles l m q (l ^ n) S₂ Y.w).K).ideal := fun i =>
    ⟨(comm_lev a _ (op_sub hs) i i).1, fun i' => (comm_lev a _ (op_sub hs) i i').2⟩
  obtain ⟨a', -, ha'⟩ := (ArithmeticGroupCohomology.actMk (Ol l) (GLa L m) _ (Level.triv (Ol l) (K1 Y))).1 (oJ Y S₂)
    (fun i => hecke_of hsp (hK i) (hL' i).1)
    (fun i i' => ideal_of hsp (onKer_sub (onKer_mul (hK i) (hK i')) (onKer_mul (hK i') (hK i))) ((hL' i).2 i'))
  refine ⟨a', ha', ?_⟩
  intro t ht
  obtain ⟨Φ⟩ := hSh (Ol l) (WeightedShifting.HeckeRingGLTaylorWiles l m q (WeightedShifting.addTaylorWilesPlaces S₂ Y.w)) (NormFunctor.levelArithmeticSubgroup l J) (GLa L m) (Fin d → WeightedShifting.quotientByPow (Ol l) l b)
    (NormFunctor.arithmeticSubgroupEmbedding l J) (Level.triv (Ol l) (K1 Y)) (WeightedShifting.levelTaylorWiles l m q (l ^ n) S₂ Y.w)
    ((WeightedShifting.arithmeticGroupOfLevel m S₂ J).subgroupOf (NormFunctor.levelArithmeticSubgroup l J)) e a' a (WeightedShifting.wRep l b d (WeightedShifting.latticeRepOverIntegers W))
    (WeightedShifting.wRep l b d ((WeightedShifting.latticeRepOverIntegers W).comp ((WeightedShifting.arithmeticGroupOfLevel m S₂ J).subgroupOf (NormFunctor.levelArithmeticSubgroup l J)).subtype)) hsp
    (approx hP hp hJ hS hw hc) (fun k hk => rfl)
    (fun γ v hγ => by
      show _ = ((1 : (Ol l)ˣ)⁻¹ : (Ol l)ˣ) • _
      rw [inv_one, one_smul]; rfl)
    (fun t => by
      obtain ⟨x, hx1, hx2, hx3⟩ := two_levels _ _ a' a (oJ Y S₂) (fun i => by rw [ha', sub_self]; exact zero_mem _)
        (op_sub hs) (MonoidHom.mker e) (fun i g hg => hK i g hg) t
      exact ⟨x, fun g hg => hx1 g hg, hx2, hx3⟩) j
  refine (CoefficientCohomologyEigenclass.kills_iff Φ t).2 ?_
  refine (kills_iff _ j t).2 ?_
  have hJt := (kills_iff _ j t).1 (hI t ht)
  exact killsCohomology_coefW_congruenceSubgroup (W := W) a h t hJt
end KillingAtTaylorWilesLevel
end IntegralDuality
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa localToAdelicGL)
open AutomorphyLiftingStatement (Ol)
open IsDedekindDomain
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace HeckeSplittingStatements
def SplitT : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : LocalLiftingRing.Cf l) (b : ℕ), FiniteDimensional ℚ_[l] E →
  ∃ σ : WeightedShifting.quotientByPow (Ol l) l b →+ NormFunctor.IntegersModPrimePow E b,
    (∀ (o : LocalLiftingRing.OE E) (x : WeightedShifting.quotientByPow (Ol l) l b), σ (Ideal.Quotient.mk _ (WeightedShifting.integersInclusion E o) * x) = Ideal.Quotient.mk _ o * σ x) ∧
    ∀ o : LocalLiftingRing.OE E, σ (Ideal.Quotient.mk _ (WeightedShifting.integersInclusion E o)) = Ideal.Quotient.mk _ o
def SphericalHeckeInverseRelation : Prop := ∀ (L : CharactersWithLocalConditions.Fld) [NumberField L] (m : ℕ) (v : Pl L) (k : ℕ) (S N : Type) [CommRing S] [AddCommGroup N]
  [Module S N] (f : GLa L m → N), k ≤ m → (∀ x, ∀ c ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin m), f (x * localToAdelicGL v c) = f x) →
  ArithmeticGroupCohomology.transl N (ArithmeticGroupCohomology.dbl S (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin m)) (UnitaryTraceFormula.tk v m k)⁻¹) (ArithmeticGroupCohomology.transl N (NormFunctor.opS S (NormFunctor.sphX m v m)) f) =
    ArithmeticGroupCohomology.transl N (NormFunctor.opS S (NormFunctor.sphX m v (m - k))) f
def UOperatorEqDoubleCoset : Prop := ∀ (F : Type) [Field F] [NumberField F] (q m M : ℕ) (w : Fin q → HeightOneSpectrum (𝓞 F))
  (𝒢 : Type) [Group 𝒢] (K : Subgroup 𝒢) (D : NormFunctor.HyperspecialFactorData w m 𝒢 K) (S N : Type) [CommRing S] [AddCommGroup N] [Module S N]
  (i : Fin q) (δ : TameTaylorWilesSystems.Gv (w i) m) (X : Multiset 𝒢) (f : 𝒢 → N),
  D.IsDoubleCosetList (NormFunctor.IwahoriPowerSubgroupPi w m M) (Pi.mulSingle i δ) X → (∀ x, ∀ k ∈ NormFunctor.IwahoriPowerSubgroupPi w m M, f (x * D.j k) = f x) →
  ArithmeticGroupCohomology.transl N (NormFunctor.opS S X) f =
    ArithmeticGroupCohomology.transl N (ArithmeticGroupCohomology.dbl S (D.j.comp (MonoidHom.mulSingle (fun i => TameTaylorWilesSystems.Gv (w i) m) i)) (NormFunctor.IwahoriPowerSubgroup (w i) m M) δ) f
def LocEnd : Prop := ∀ (R Rl V : Type) [CommRing R] [CommRing Rl] [Algebra R Rl] (M : Submonoid R) [IsLocalization M Rl]
  [AddCommGroup V] [Module R V], (∀ s ∈ M, Function.Bijective fun v : V => s • v) →
  ∃ φ : Rl →+* Module.End R V, (∀ r v, φ (algebraMap R Rl r) v = r • v) ∧ ∀ y (u : Module.End R V), φ y * u = u * φ y
end HeckeSplittingStatements
end IntegralDuality
end
end
section
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa localToAdelicGL)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace DoubleCosetInverseOrbits
section gen
variable {G H S N : Type} [Group G] [Group H] [CommRing S] [AddCommGroup N] [Module S N] (j : H →* G)
  (K : Subgroup H)

theorem transl_dbl (δ : H) (hO : (MulAction.orbit K (δ : H ⧸ K)).Finite) (h : G → N) (x : G) :
    ArithmeticGroupCohomology.transl N (ArithmeticGroupCohomology.dbl S j K δ) h x = ∑ᶠ c ∈ MulAction.orbit K (δ : H ⧸ K), h (x * j c.out) := by
  rw [ArithmeticGroupCohomology.dbl, finsum_mem_eq_finite_toFinset_sum _ hO, finsum_mem_eq_finite_toFinset_sum _ hO, map_sum,
    LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ArithmeticGroupCohomology.transl_single, one_smul]

variable {K} in
theorem out_inv (f : G → N) (hf : ∀ x, ∀ c ∈ K, f (x * j c) = f x) (x : G) (y : H) :
    f (x * j (y : H ⧸ K).out) = f (x * j y) := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K y
  rw [hk, map_mul, ← mul_assoc, hf _ _ k.2]

theorem orb_central {z : H} (hz : ∀ y, Commute z y) :
    MulAction.orbit K (z : H ⧸ K) = {(z : H ⧸ K)} := by
  ext q
  simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, rfl⟩
    show ((k : H) • (z : H ⧸ K)) = z
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, ← (hz k).eq]
    exact QuotientGroup.eq.2 (by rw [mul_inv_rev, inv_mul_cancel_right]; exact inv_mem k.2)
  · rintro rfl; exact ⟨1, one_smul _ _⟩

variable {K} in
theorem transl_central (f : G → N) (hf : ∀ x, ∀ c ∈ K, f (x * j c) = f x) {z : H} (hz : ∀ y, Commute z y)
    (x : G) : ArithmeticGroupCohomology.transl N (ArithmeticGroupCohomology.dbl S j K z) f x = f (x * j z) := by
  rw [transl_dbl j K z (by rw [orb_central K hz]; exact Set.finite_singleton _), orb_central K hz,
    finsum_mem_singleton, out_inv j f hf]

theorem orb_smul {z : H} (hz : ∀ y, Commute z y) (a : H) :
    (fun q : H ⧸ K => z • q) '' MulAction.orbit K (a : H ⧸ K) = MulAction.orbit K ((z * a : H) : H ⧸ K) := by
  ext q
  simp only [Set.mem_image, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    refine ⟨k, ?_⟩
    show (k : H) • ((z * a : H) : H ⧸ K) = z • ((k : H) • (a : H ⧸ K))
    simp only [MulAction.Quotient.smul_mk, smul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, (hz k).eq]
  · rintro ⟨k, rfl⟩
    refine ⟨(k : H) • (a : H ⧸ K), ⟨k, rfl⟩, ?_⟩
    show z • ((k : H) • (a : H ⧸ K)) = (k : H) • ((z * a : H) : H ⧸ K)
    simp only [MulAction.Quotient.smul_mk, smul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, (hz k).eq]

theorem dbl_shift (f : G → N) (hf : ∀ x, ∀ c ∈ K, f (x * j c) = f x) {z a b : H} (hz : ∀ y, Commute z y)
    (hab : MulAction.orbit K ((z * a : H) : H ⧸ K) = MulAction.orbit K (b : H ⧸ K))
    (hb : (MulAction.orbit K (b : H ⧸ K)).Finite) :
    ArithmeticGroupCohomology.transl N (ArithmeticGroupCohomology.dbl S j K a) (ArithmeticGroupCohomology.transl N (ArithmeticGroupCohomology.dbl S j K z) f) = ArithmeticGroupCohomology.transl N (ArithmeticGroupCohomology.dbl S j K b) f := by
  have himg := (orb_smul K hz a).trans hab
  have hinj : Set.InjOn (fun q : H ⧸ K => z • q) (MulAction.orbit K (a : H ⧸ K)) :=
    (MulAction.injective z).injOn
  have ha : (MulAction.orbit K (a : H ⧸ K)).Finite := Set.Finite.of_finite_image (himg ▸ hb) hinj
  funext x
  rw [transl_dbl j K a ha, transl_dbl j K b hb, ← himg, finsum_mem_image hinj]
  refine finsum_mem_congr rfl fun q hq => ?_
  rw [transl_central j f hf hz]
  conv_rhs => rw [← QuotientGroup.out_eq' q]
  rw [show z • (QuotientGroup.mk (Quotient.out q) : H ⧸ K) = QuotientGroup.mk (z * Quotient.out q) from
    MulAction.Quotient.smul_mk _ _ _, out_inv j f hf, (hz _).eq, map_mul, mul_assoc]
end gen
section spec
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] {m : ℕ} (v : Pl L)

theorem commute_tk_self (y : GL (Fin m) (Fv L v)) : Commute (UnitaryTraceFormula.tk v m m) y := by
  show UnitaryTraceFormula.tk v m m * y = y * UnitaryTraceFormula.tk v m m
  apply Units.ext
  ext i j
  rw [Units.val_mul, Units.val_mul, UnitaryTraceFormula.tk, SymplecticTransfer.tμ, SymplecticTransfer.diagonalGL_val, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [Fin.is_lt, if_true, mul_comm]

theorem tk_mul_tk_inv (k : ℕ) : UnitaryTraceFormula.tk v m m * (UnitaryTraceFormula.tk v m k)⁻¹ =
    SymplecticTransfer.tμ m v (fun i => (if (i : ℕ) < m then 1 else 0) + -(if (i : ℕ) < k then 1 else 0)) := by
  rw [UnitaryTraceFormula.tk, UnitaryTraceFormula.tk, ← SymplecticTransfer.tμ_neg, ← SymplecticTransfer.tμ_add]; rfl

theorem perm_ex {k : ℕ} (hk : k ≤ m) : ∃ σ : Equiv.Perm (Fin m),
    ((fun i : Fin m => (if (i : ℕ) < m then (1 : ℤ) else 0) + -(if (i : ℕ) < k then 1 else 0)) ∘ σ) =
      fun i : Fin m => if (i : ℕ) < m - k then (1 : ℤ) else 0 := by
  rcases m with _ | n
  · exact ⟨1, funext fun i => i.elim0⟩
  · refine ⟨Equiv.addRight (Fin.ofNat (n + 1) k), funext fun i => ?_⟩
    have hv : ((Equiv.addRight (Fin.ofNat (n + 1) k)) i : ℕ) = ((i : ℕ) + k) % (n + 1) := by
      rw [Equiv.coe_addRight, Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod]
    simp only [Function.comp_apply]
    rw [hv]
    have hi := i.2
    rcases Nat.lt_or_ge ((i : ℕ) + k) (n + 1) with h | h
    · rw [Nat.mod_eq_of_lt h]; split_ifs <;> omega
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; split_ifs <;> omega

theorem orb_eq {k : ℕ} (hk : k ≤ m) :
    MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup v (Fin m))
      ((UnitaryTraceFormula.tk v m m * (UnitaryTraceFormula.tk v m k)⁻¹ : GL (Fin m) (Fv L v)) : GL (Fin m) (Fv L v) ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin m)) =
    MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup v (Fin m)) (UnitaryTraceFormula.tk v m (m - k) : GL (Fin m) (Fv L v) ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin m)) := by
  obtain ⟨σ, hσ⟩ := perm_ex hk
  have e : UnitaryTraceFormula.tk v m (m - k) = (SymplecticTransfer.permGL (Fv L v) σ)⁻¹ * (UnitaryTraceFormula.tk v m m * (UnitaryTraceFormula.tk v m k)⁻¹) * SymplecticTransfer.permGL (Fv L v) σ := by
    rw [tk_mul_tk_inv, SymplecticTransfer.tμ_perm, hσ]; rfl
  set P := SymplecticTransfer.permGL (Fv L v) σ
  set t := UnitaryTraceFormula.tk v m m * (UnitaryTraceFormula.tk v m k)⁻¹
  have e2 : ((P⁻¹ * t * P : GL (Fin m) (Fv L v)) : GL (Fin m) (Fv L v) ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin m)) =
      (⟨P⁻¹, inv_mem (SymplecticTransfer.permGL_mem σ)⟩ : SymplecticTransfer.IntegralGLSubgroup v (Fin m)) • (t : GL (Fin m) (Fv L v) ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin m)) := by
    show _ = (P⁻¹ : GL (Fin m) (Fv L v)) • (t : GL (Fin m) (Fv L v) ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin m))
    rw [MulAction.Quotient.smul_mk, smul_eq_mul]
    exact (QuotientGroup.eq.2 (by rw [show (P⁻¹ * t)⁻¹ * (P⁻¹ * t * P) = P by group]; exact SymplecticTransfer.permGL_mem σ)).symm
  rw [e, e2, MulAction.orbit_smul]
end spec
end DoubleCosetInverseOrbits
end IntegralDuality
end
end
section
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa localToAdelicGL)
noncomputable section
namespace IntegralDuality

theorem hkInv : IntegralDuality.HeckeSplittingStatements.SphericalHeckeInverseRelation := by
  intro L _ m v k S N _ _ _ f hk hf
  rw [NormFunctor.LocalComponentCommutation.opS_sphX_eq_dbl, NormFunctor.LocalComponentCommutation.opS_sphX_eq_dbl]
  exact DoubleCosetInverseOrbits.dbl_shift (localToAdelicGL v) _ f hf (DoubleCosetInverseOrbits.commute_tk_self v) (DoubleCosetInverseOrbits.orb_eq v hk) (NormFunctor.LocalComponentCommutation.finite_orbit_integralGL_tk v _)

end IntegralDuality
end
end
section
open NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace TaylorWilesLevelSplitting
variable {F : Type} [Field F] [NumberField F] {q m M : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)}

theorem iwahoriPowerSubgroupPi_mem {x : NormFunctor.GQ w m} : x ∈ NormFunctor.IwahoriPowerSubgroupPi w m M ↔ ∀ i, x i ∈ NormFunctor.IwahoriPowerSubgroup (w i) m M := by
  simp [NormFunctor.IwahoriPowerSubgroupPi, Subgroup.mem_pi]

theorem iwahoriPowerSubgroupPi_split (i : Fin q) {x : NormFunctor.GQ w m} (hi : x i ∈ NormFunctor.IwahoriPowerSubgroup (w i) m M)
    (ho : ∀ i', i' ≠ i → x i' ∈ NormFunctor.IwahoriPowerSubgroup (w i') m M) : x ∈ NormFunctor.IwahoriPowerSubgroupPi w m M := by
  refine iwahoriPowerSubgroupPi_mem.2 fun i' => ?_
  by_cases h : i' = i
  · rw [h]; exact hi
  · exact ho i' h

theorem single_mem (i : Fin q) {k : TameTaylorWilesSystems.Gv (w i) m} (hk : k ∈ NormFunctor.IwahoriPowerSubgroup (w i) m M) :
    (Pi.mulSingle i k : NormFunctor.GQ w m) ∈ NormFunctor.IwahoriPowerSubgroupPi w m M :=
  iwahoriPowerSubgroupPi_split i (by rw [Pi.mulSingle_eq_same]; exact hk) fun i' h => by rw [Pi.mulSingle_eq_of_ne h]; exact one_mem _

theorem off_mem (i : Fin q) (δ : TameTaylorWilesSystems.Gv (w i) m) {z c c' : NormFunctor.GQ w m} (hc : c ∈ NormFunctor.IwahoriPowerSubgroupPi w m M)
    (hc' : c' ∈ NormFunctor.IwahoriPowerSubgroupPi w m M) (e : z = c * Pi.mulSingle i δ * c') (i' : Fin q) (h : i' ≠ i) :
    z i' ∈ NormFunctor.IwahoriPowerSubgroup (w i') m M := by
  rw [e]
  simp only [Pi.mul_apply, Pi.mulSingle_eq_of_ne h, mul_one]
  exact mul_mem (iwahoriPowerSubgroupPi_mem.1 hc i') (iwahoriPowerSubgroupPi_mem.1 hc' i')

theorem rest_mem (i : Fin q) (δ : TameTaylorWilesSystems.Gv (w i) m) {z c c' : NormFunctor.GQ w m} (hc : c ∈ NormFunctor.IwahoriPowerSubgroupPi w m M)
    (hc' : c' ∈ NormFunctor.IwahoriPowerSubgroupPi w m M) (e : z = c * Pi.mulSingle i δ * c') :
    (Pi.mulSingle i (z i) : NormFunctor.GQ w m)⁻¹ * z ∈ NormFunctor.IwahoriPowerSubgroupPi w m M := by
  refine iwahoriPowerSubgroupPi_split i ?_ fun i' h => ?_
  · simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same, inv_mul_cancel]; exact one_mem _
  · simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_of_ne h, inv_one, one_mul]
    exact off_mem i δ hc hc' e i' h

variable {𝒢 : Type} [Group 𝒢] {K : Subgroup 𝒢}

theorem main (D : NormFunctor.HyperspecialFactorData w m 𝒢 K) (S N : Type) [CommRing S] [AddCommGroup N] [Module S N]
    (i : Fin q) (δ : TameTaylorWilesSystems.Gv (w i) m) (X : Multiset 𝒢) (f : 𝒢 → N)
    (hD : D.IsDoubleCosetList (NormFunctor.IwahoriPowerSubgroupPi w m M) (Pi.mulSingle i δ) X) (hf : ∀ x, ∀ k ∈ NormFunctor.IwahoriPowerSubgroupPi w m M, f (x * D.j k) = f x) :
    ArithmeticGroupCohomology.transl N (NormFunctor.opS S X) f =
      ArithmeticGroupCohomology.transl N (ArithmeticGroupCohomology.dbl S (D.j.comp (MonoidHom.mulSingle (fun i => TameTaylorWilesSystems.Gv (w i) m) i)) (NormFunctor.IwahoriPowerSubgroup (w i) m M) δ) f := by
  obtain ⟨Z, rfl, hZ, hU⟩ := hD
  set K1 := NormFunctor.IwahoriPowerSubgroup (w i) m M with hK1
  let φ : NormFunctor.GQ w m → TameTaylorWilesSystems.Gv (w i) m ⧸ K1 := fun z => QuotientGroup.mk (z i)
  have horb : MulAction.orbit K1 (δ : TameTaylorWilesSystems.Gv (w i) m ⧸ K1) = ↑(Z.image φ) := by
    ext o; constructor
    · rintro ⟨k, rfl⟩
      obtain ⟨z, ⟨hz, hz'⟩, -⟩ := hU (Pi.mulSingle i (k : TameTaylorWilesSystems.Gv (w i) m)) (single_mem i k.2)
      refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨z, hz, ?_⟩)
      have h1 := iwahoriPowerSubgroupPi_mem.1 hz' i
      simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same] at h1
      show (QuotientGroup.mk (z i) : TameTaylorWilesSystems.Gv (w i) m ⧸ K1) = QuotientGroup.mk ((k : TameTaylorWilesSystems.Gv (w i) m) * δ)
      exact QuotientGroup.eq.2 h1
    · intro ho
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ho)
      obtain ⟨c, hc, c', hc', e⟩ := hZ z hz
      refine ⟨⟨c i, iwahoriPowerSubgroupPi_mem.1 hc i⟩, ?_⟩
      show (QuotientGroup.mk (c i * δ) : TameTaylorWilesSystems.Gv (w i) m ⧸ K1) = QuotientGroup.mk (z i)
      rw [QuotientGroup.eq, e]
      simp only [Pi.mul_apply, Pi.mulSingle_eq_same]
      have e2 : (c i * δ)⁻¹ * (c i * δ * c' i) = c' i := by group
      rw [e2]; exact iwahoriPowerSubgroupPi_mem.1 hc' i
  have hinj : ∀ z1 ∈ Z, ∀ z2 ∈ Z, φ z1 = φ z2 → z1 = z2 := by
    intro z1 h1 z2 h2 he
    obtain ⟨c, hc, c', hc', e1⟩ := hZ z1 h1
    obtain ⟨d, hd, d', hd', e2⟩ := hZ z2 h2
    have hu1 : z1 ∈ Z ∧ z1⁻¹ * (c * Pi.mulSingle i δ) ∈ NormFunctor.IwahoriPowerSubgroupPi w m M := by
      refine ⟨h1, ?_⟩
      have e3 : z1⁻¹ * (c * Pi.mulSingle i δ) = c'⁻¹ := by rw [e1]; group
      rw [e3]; exact inv_mem hc'
    have hu2 : z2 ∈ Z ∧ z2⁻¹ * (c * Pi.mulSingle i δ) ∈ NormFunctor.IwahoriPowerSubgroupPi w m M := by
      refine ⟨h2, iwahoriPowerSubgroupPi_split i ?_ fun i' h => ?_⟩
      · have e := QuotientGroup.eq.1 he.symm
        have ez : z1 i = c i * δ * c' i := by rw [e1]; simp only [Pi.mul_apply, Pi.mulSingle_eq_same]
        simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same]
        have e4 : (z2 i)⁻¹ * (c i * δ) = ((z2 i)⁻¹ * z1 i) * (c' i)⁻¹ := by rw [ez]; group
        rw [e4]; exact mul_mem e (inv_mem (iwahoriPowerSubgroupPi_mem.1 hc' i))
      · simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_of_ne h, mul_one]
        exact mul_mem (inv_mem (off_mem i δ hd hd' e2 i' h)) (iwahoriPowerSubgroupPi_mem.1 hc i')
    exact (hU c hc).unique hu1 hu2
  have hval : ∀ x, ∀ z ∈ Z, f (x * D.j z) = f (x * D.j (Pi.mulSingle i (φ z).out)) := by
    intro x z hz
    obtain ⟨c, hc, c', hc', e⟩ := hZ z hz
    have hk : (z i)⁻¹ * (φ z).out ∈ K1 :=
      QuotientGroup.eq.1 (show (QuotientGroup.mk (z i) : TameTaylorWilesSystems.Gv (w i) m ⧸ K1) = QuotientGroup.mk (φ z).out from
        (QuotientGroup.out_eq' (φ z)).symm)
    have hy := rest_mem (M := M) i δ hc hc' e
    set y := (Pi.mulSingle i (z i) : NormFunctor.GQ w m)⁻¹ * z with hy'
    have hu : y⁻¹ * Pi.mulSingle i ((z i)⁻¹ * (φ z).out) ∈ NormFunctor.IwahoriPowerSubgroupPi w m M :=
      mul_mem (inv_mem hy) (single_mem i hk)
    have e5 : (Pi.mulSingle i (φ z).out : NormFunctor.GQ w m) = z * (y⁻¹ * Pi.mulSingle i ((z i)⁻¹ * (φ z).out)) := by
      rw [hy', mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, ← Pi.mulSingle_mul, mul_inv_cancel_left]
    rw [e5, map_mul, ← mul_assoc, hf _ _ hu]
  rw [ArithmeticGroupCohomology.dbl, horb, finsum_mem_coe_finset, Finset.sum_image hinj, NormFunctor.opS, Multiset.map_map,
    ← Finset.sum_eq_multiset_sum]
  ext x
  simp only [map_sum, LinearMap.sum_apply, Finset.sum_apply, ArithmeticGroupCohomology.transl_single, one_smul, Function.comp_apply,
    MonoidHom.comp_apply, MonoidHom.mulSingle_apply]
  exact Finset.sum_congr rfl fun z hz => hval x z hz
end TaylorWilesLevelSplitting
end IntegralDuality
end
end
section
noncomputable section
namespace IntegralDuality
theorem dcDbl : IntegralDuality.HeckeSplittingStatements.UOperatorEqDoubleCoset := by
  intro F _ _ q m M w 𝒢 _ K D S N _ _ _ i δ X f hD hf
  exact TaylorWilesLevelSplitting.main D S N i δ X f hD hf
end IntegralDuality
end
end
section
open AutomorphyLiftingStatement (Ol Ql)
open LocalLiftingRing (Cf OE)
noncomputable section
namespace IntegralDuality
namespace BaerCriterionTotalDivisibility

section baer
variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

theorem baer_quotient_span_singleton (n : R) (hn : n ≠ 0) (htot : ∀ a : R, n ∣ a ∨ a ∣ n) :
    Module.Baer (R ⧸ Ideal.span {n}) (R ⧸ Ideal.span {n}) := by
  intro I g
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal (I.comap (Ideal.Quotient.mk (Ideal.span {n})))).principal
  have hI : I = Ideal.span {Ideal.Quotient.mk (Ideal.span {n}) a} := by
    rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective I, ha, Ideal.submodule_span_eq,
      Ideal.map_span, Set.image_singleton]
  rcases htot a with hd | hd
  · refine ⟨0, fun x hx => ?_⟩
    have hc : Ideal.Quotient.mk (Ideal.span {n}) a = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 hd)
    rw [hI, hc, Ideal.mem_span_singleton', ] at hx
    obtain ⟨t, rfl⟩ := hx
    have : (⟨t * 0, by simp⟩ : I) = 0 := Subtype.ext (mul_zero t)
    simp only [LinearMap.zero_apply]
    rw [this, map_zero]
  · obtain ⟨e, he⟩ := hd
    have hcI : Ideal.Quotient.mk (Ideal.span {n}) a ∈ I := hI ▸ Ideal.mem_span_singleton_self _
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (g ⟨_, hcI⟩)
    have h0 : Ideal.Quotient.mk (Ideal.span {n}) e • (⟨_, hcI⟩ : I) = 0 := Subtype.ext (by
      simp only [smul_eq_mul, Submodule.coe_smul, ← map_mul, ZeroMemClass.coe_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨1, by rw [he]; ring⟩))
    have h1 : Ideal.Quotient.mk (Ideal.span {n}) (e * r) = 0 := by
      rw [map_mul, hr, ← smul_eq_mul, ← map_smul, h0, map_zero]
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h1)
    have he0 : e ≠ 0 := by rintro rfl; exact hn (by simpa using he)
    have hrs : r = a * s := mul_left_cancel₀ he0 (by rw [hs, he]; ring)
    refine ⟨LinearMap.toSpanSingleton _ _ (Ideal.Quotient.mk (Ideal.span {n}) s), fun x hx => ?_⟩
    have hx' := hx
    rw [hI, Ideal.mem_span_singleton'] at hx'
    obtain ⟨t, rfl⟩ := hx'
    have : (⟨t * Ideal.Quotient.mk (Ideal.span {n}) a, hx⟩ : I) = t • ⟨_, hcI⟩ := rfl
    rw [this, map_smul, ← hr, hrs, LinearMap.toSpanSingleton_apply, smul_eq_mul, smul_eq_mul, map_mul]
    ring
end baer

section split
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem comap_le (b : ℕ) :
    (Ideal.span {((l : Ol l)) ^ b}).comap (WeightedShifting.integersInclusion E) ≤ Ideal.span {((l : OE E)) ^ b} := by
  intro o ho
  rw [Ideal.mem_comap, Ideal.mem_span_singleton'] at ho
  obtain ⟨a, ha⟩ := ho
  have hv : (a : Ql l) * (l : Ql l) ^ b = (o : Ql l) := by
    have := congrArg (fun x : Ol l => (x : Ql l)) ha
    simpa [WeightedShifting.integersInclusion] using this
  have hl : (l : Ql l) ^ b ≠ 0 := pow_ne_zero _ LocalLiftingRing.l_ne
  have haE : (a : Ql l) ∈ E := by
    have : (a : Ql l) = (o : Ql l) / (l : Ql l) ^ b := by rw [← hv, mul_div_cancel_right₀ _ hl]
    rw [this]; exact div_mem o.2.1 (pow_mem (IntermediateField.natCast_mem E l) b)
  rw [Ideal.mem_span_singleton']
  exact ⟨⟨a, Subring.mem_inf.2 ⟨haE, a.2⟩⟩, Subtype.ext (by simpa using hv)⟩

theorem totDvd (b : ℕ) (a : OE E) : (l : OE E) ^ b ∣ a ∨ a ∣ (l : OE E) ^ b := by
  have hn : (((l : OE E) ^ b : OE E) : Ql l) ≠ 0 := by
    simpa using pow_ne_zero b (LocalLiftingRing.l_ne (l := l))
  by_cases ha : (a : Ql l) = 0
  · left; rw [show a = 0 from Subtype.ext ha]; exact dvd_zero _
  rcases le_total ‖(a : Ql l)‖ ‖(((l : OE E) ^ b : OE E) : Ql l)‖ with h | h
  · exact Or.inl (LocalLiftingRing.dvd_of_norm hn h)
  · exact Or.inr (LocalLiftingRing.dvd_of_norm ha h)

end split

end BaerCriterionTotalDivisibility


theorem splitT : IntegralDuality.HeckeSplittingStatements.SplitT := by
  intro l _ E b fd
  have := IntegralDuality.IntegerRingTorsionBound.isDiscreteValuationRing_coeffIntegers fd
  have hn : ((l : OE E) ^ b : OE E) ≠ 0 := pow_ne_zero _ fun h => LocalLiftingRing.l_ne (l := l) (by
    have := congrArg (fun x : OE E => (x : Ql l)) h
    simpa using this)
  have hle : Ideal.span {((l : OE E) ^ b : OE E)} ≤ (Ideal.span {((l : Ol l) ^ b : Ol l)}).comap (WeightedShifting.integersInclusion E) :=
    Ideal.span_le.2 (by
      rintro _ rfl; exact Ideal.mem_span_singleton.2 (by rw [map_pow, map_natCast]))
  let φ : NormFunctor.IntegersModPrimePow E b →+* WeightedShifting.quotientByPow (Ol l) l b := Ideal.quotientMap _ (WeightedShifting.integersInclusion E) hle
  let _ : Algebra (NormFunctor.IntegersModPrimePow E b) (WeightedShifting.quotientByPow (Ol l) l b) := φ.toAlgebra
  have hinj : Function.Injective (Algebra.linearMap (NormFunctor.IntegersModPrimePow E b) (WeightedShifting.quotientByPow (Ol l) l b)) :=
    Ideal.quotientMap_injective' (H := hle) (BaerCriterionTotalDivisibility.comap_le b)
  have : Module.Injective (NormFunctor.IntegersModPrimePow E b) (NormFunctor.IntegersModPrimePow E b) := (BaerCriterionTotalDivisibility.baer_quotient_span_singleton _ hn (BaerCriterionTotalDivisibility.totDvd b)).injective
  obtain ⟨h, hh⟩ := Module.Injective.out _ hinj (LinearMap.id : NormFunctor.IntegersModPrimePow E b →ₗ[NormFunctor.IntegersModPrimePow E b] NormFunctor.IntegersModPrimePow E b)
  refine ⟨h.toAddMonoidHom, fun o x => ?_, fun o => ?_⟩
  · have e : Ideal.Quotient.mk _ (WeightedShifting.integersInclusion E o) * x = (Ideal.Quotient.mk _ o : NormFunctor.IntegersModPrimePow E b) • x := by
      rw [Algebra.smul_def]; rfl
    show h _ = _
    rw [e, map_smul, smul_eq_mul]; rfl
  · exact hh (Ideal.Quotient.mk _ o)

end IntegralDuality

end
end
