import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.PointIdeals
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.CrystallineLifting
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.InducedCharacter
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Subcharacters
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.CohomologicalTriviality
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.HodgeTateWeightComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnitaryTwists
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
section
open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup BlockMatrix₃ GlobalLiftingData BlockLocalCondition OPt)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor.HodgeTateWeightBound
variable {p n : ℕ} [Fact p.Prime]

theorem dep {K : Fld} [FiniteDimensional ℚ K] {μ : HodgeTateWeightFamily p} {R : Rep n (Ol p)} (rep : IsRep (Gal K) R)
    (h : DeRhamReciprocity.IsPotCrystallineWithWeights K μ R) (j : Qb →+* Ql p) {σ : G} (hσ : σ ∈ Gal K) : μ (j.comp (σ : Qb →+* Qb)) = μ j := by
  have hL := PadicHodge.local_admissibility_laws p
  have hT := PadicHodge.trans p
  obtain ⟨P, hP, hp, hj⟩ := hT.ind j
  have hj' := DworkFamily.CyclotomicCyclicStep.ind_comp hj σ
  obtain ⟨P', hP', hp', hj''⟩ := hT.ind (j.comp (σ : Qb →+* Qb))
  obtain rfl := DworkFamily.CyclotomicCyclicStep.ind_uniq hj'' hj'
  have eqH := DworkFamily.CyclotomicCyclicStep.localSubgroup_comp_conj₂ (K := K) (M := K) (j := j) (P := P) hσ le_rfl
    (fun g hg x hx => (Gal K).mul_mem ((Gal K).mul_mem hg hx) ((Gal K).inv_mem hg))
  have d := (h P hP hp).2.2 j hj
  have d' := (h _ hP' hp').2.2 _ hj''
  rw [eqH] at d'
  have key : ∀ γ ∈ PadicHodge.localGaloisComap j K P, PadicHodge.localPullbackRep (j.comp (σ : Qb →+* Qb)) R γ =
      (gen R σ)⁻¹ * PadicHodge.localPullbackRep j R γ * (gen R σ)⁻¹⁻¹ := by
    intro γ hγ
    have hr : PadicHodge.res j γ ∈ Gal K := hγ.2
    have hg := rep.1.gen
    simp only [PadicHodge.localPullbackRep, DworkFamily.CyclotomicCyclicStep.res_comp, inv_inv]
    rw [hg _ ((Gal K).mul_mem ((Gal K).inv_mem hσ) hr) _ hσ, hg _ ((Gal K).inv_mem hσ) _ hr, hg.inv hσ]
  have r := PadicHodge.local_properties_restrict_iso hL (hT.op P j K hj inferInstance).1 le_rfl key
  have ht := ((r.2.2.2.1 (hL.hodgeTateOfDeRham _ _ _ d.1)).2 1 (μ j)).1 d.2
  exact (ht.uniq d'.2).symm

theorem mu_bdd {K : Fld} [FiniteDimensional ℚ K] {μ : HodgeTateWeightFamily p} {R : Rep n (Ol p)} (rep : IsRep (Gal K) R)
    (h : DeRhamReciprocity.IsPotCrystallineWithWeights K μ R) : ∃ C : ℕ, ∀ j, ∀ x ∈ μ j, |x| ≤ C := by
  obtain ⟨j₀, -, -⟩ := PadicHodge.exists_place (p := p)
  let r : G → (K →ₐ[ℚ] Qb) := fun g => g.toAlgHom.comp K.val
  have key : ∀ g g' : G, r g = r g' → μ (j₀.comp (g' : Qb →+* Qb)) = μ (j₀.comp (g : Qb →+* Qb)) := by
    intro g g' e
    have hs : g⁻¹ * g' ∈ Gal K := NormFunctor.ConjugateBoxCondition.mem_gal.2 fun x hx => by
      have := congrArg (fun f : K →ₐ[ℚ] Qb => f ⟨x, hx⟩) e
      change g x = g' x at this
      simp [AlgEquiv.mul_apply, ← this]
    have e2 : j₀.comp (g' : Qb →+* Qb) = (j₀.comp (g : Qb →+* Qb)).comp ((g⁻¹ * g' : G) : Qb →+* Qb) :=
      RingHom.ext fun x => by simp [AlgEquiv.mul_apply]
    rw [e2, dep rep h _ hs]
  have fin : (Set.range μ).Finite := by
    refine (Set.finite_range fun τ : Set.range r => μ (j₀.comp ((Classical.choose τ.2 : G) : Qb →+* Qb))).subset ?_
    rintro _ ⟨j, rfl⟩
    obtain ⟨g, hg⟩ := WeilDeligneTheory.S.emb_rel' j₀ j
    have ej : j = j₀.comp (g : Qb →+* Qb) := RingHom.ext fun x => (hg x).symm
    refine ⟨⟨r g, g, rfl⟩, ?_⟩
    rw [ej]
    exact key _ _ (Classical.choose_spec (⟨g, rfl⟩ : ∃ g', r g' = r g)).symm
  have fin2 : (⋃ M ∈ Set.range μ, {x : ℤ | x ∈ M}).Finite :=
    fin.biUnion fun M _ => M.toFinset.finite_toSet.subset fun x hx => by simpa using hx
  obtain ⟨C, hC⟩ := (fin2.image fun x => |x|).bddAbove
  exact ⟨C.toNat, fun j x hx => (hC ⟨x, Set.mem_biUnion ⟨j, rfl⟩ hx, rfl⟩).trans (Int.self_le_toNat C)⟩

theorem mem_wt {L : Fld} [NumberField L] (hm : 0 < n) {ι : Ql p ≃+* ℂ} {μ : HodgeTateWeightFamily p} {R' : Rep n (Ol p)}
    {π' : Cusp L (Fin n)} (A : DeRhamReciprocity.IsAttachedToUnitaryCuspForm False L ι (hf n) μ R' π') {wt : (L →+* ℂ) → Fin n → ℤ} (hw : π'.Wt wt)
    (τ : L →+* ℂ) (i : Fin n) : ∃ j, ∃ a ∈ μ j, wt τ i = a - ((n : ℤ) - 1) + ((i : ℕ) : ℤ) := by
  obtain ⟨j, hj⟩ := FramedDeformation.CrystallineLiftingExtension.ext_j ι τ
  have h := A.inf j
  rw [hj, (hw τ).2] at h
  have hi : -((wt τ i : ℂ) + AutomorphicRepresentationsGL.rhoB n i) ∈ Finset.univ.val.map fun i : Fin n => -((wt τ i : ℂ) + AutomorphicRepresentationsGL.rhoB n i) :=
    Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
  rw [h] at hi
  obtain ⟨a, ha, e1⟩ := Multiset.mem_map.1 hi
  refine ⟨j, a, ha, ?_⟩
  have e : ((hf n : ℤ) : ℂ) = (n : ℂ) - 1 := by
    simp only [hf]; push_cast [Nat.cast_sub (show 1 ≤ n by omega)]; ring
  rw [e] at e1
  simp only [AutomorphicRepresentationsGL.rhoB] at e1
  have : (wt τ i : ℂ) = ((a - ((n : ℤ) - 1) + ((i : ℕ) : ℤ) : ℤ) : ℂ) := by
    push_cast; linear_combination e1
  exact_mod_cast this

theorem wt_bound {L : Fld} [NumberField L] (hm : 0 < n) {ι : Ql p ≃+* ℂ} {μ : HodgeTateWeightFamily p} {R' : Rep n (Ol p)}
    {π' : Cusp L (Fin n)} (A : DeRhamReciprocity.IsAttachedToUnitaryCuspForm False L ι (hf n) μ R' π') {wt : (L →+* ℂ) → Fin n → ℤ} (hw : π'.Wt wt)
    {C : ℕ} (hC : ∀ j, ∀ x ∈ μ j, |x| ≤ C) (τ : L →+* ℂ) (i : Fin n) : |wt τ i| ≤ ((C + n : ℕ) : ℤ) := by
  obtain ⟨j, a, ha, e⟩ := mem_wt hm A hw τ i
  have h1 := abs_le.1 (hC j a ha)
  have h2 := i.2
  rw [e, abs_le]
  push_cast
  constructor <;> omega
theorem inf_of {L : Fld} [NumberField L] (hm : 0 < n) {ι : Ql p ≃+* ℂ} {μ : HodgeTateWeightFamily p} {R' : Rep n (Ol p)}
    {π' : Cusp L (Fin n)} (A : DeRhamReciprocity.IsAttachedToUnitaryCuspForm False L ι (hf n) μ R' π') {wt : (L →+* ℂ) → Fin n → ℤ} (hw : π'.Wt wt) :
    ∀ π : Cusp L (Fin n), π.Wt wt → ∀ j : Qb →+* Ql p,
      π.inf (rsC L (ι.toRingHom.comp j)) = (μ j).map fun a : ℤ => ((hf n : ℤ) : ℂ) / 2 - (a : ℂ) := by
  intro π hπ j
  rw [(hπ _).2, ← (hw _).2]
  exact A.inf j
end NormFunctor.HodgeTateWeightBound

end
end
section

open scoped NumberField Classical Polynomial
open NumberField Polynomial
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor.AbsoluteValueTwist
open CharactersWithLocalConditions AutomorphyLiftingStatement

variable {L : Fld} [NumberField L] {m : ℕ}

lemma twAbs_twAbs_neg (u : AutomorphicRepresentationsGL.Cusp L (Fin m)) (x : ℝ) : (u.twAbs (x : ℂ)).twAbs (-(x : ℂ)) = u := by
  rw [BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_add, add_neg_cancel, BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_zero]

lemma spherical_of_twist_abs {u : AutomorphicRepresentationsGL.Cusp L (Fin m)} {x : ℝ} {P : Ideal Zb} (h : PolarisedDeformation.Sph (u.twAbs (x : ℂ)) P) : PolarisedDeformation.Sph u P := by
  obtain ⟨hP, s⟩ := h
  refine ⟨hP, ?_⟩
  have := AutomorphicTensorProduct.Sl.sph_abs (-(x : ℂ)) s
  rwa [twAbs_twAbs_neg] at this

lemma cpow_sh (q : ℂ) (hq : q ≠ 0) (e : ℤ) (x : ℝ) (N : ℤ) (hN : 2 * x = N) :
    q ^ ((e : ℂ) / 2) * q ^ (-(x : ℂ)) = q ^ (((e - N : ℤ) : ℂ) / 2) := by
  have hx : (x : ℂ) = N / 2 := by
    have := congrArg (fun r : ℝ => (r : ℂ)) hN
    push_cast at this
    linear_combination this / 2
  rw [← Complex.cpow_add _ _ hq, hx]
  congr 1
  push_cast
  ring

lemma hp_tw {u : AutomorphicRepresentationsGL.Cusp L (Fin m)} (hm : 0 < m) (hu : u.Unitary) {x : ℝ} {N : ℤ} (hN : 2 * x = N) (e : ℤ)
    {P : Ideal Zb} (hP : P.IsMaximal) (s : PolarisedDeformation.Sph u P) :
    AutomorphyLifting.E.hp (u.twAbs (x : ℂ)) e P hP = AutomorphyLifting.E.hp u (e - N) P hP := by
  have s : (u.loc (PolarisedDeformation.pt L P hP).v).Sph := s.2
  obtain ⟨-, hs⟩ := BaseChangeAndInduction.UnitarityOfLifts.sat_twAbs BaseChangeAndInduction.Main.glob CyclicBaseChange.Top.inn.exp u hm hu _ s (x : ℂ)
  unfold AutomorphyLifting.E.hp
  rw [hs, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  have hq : (GaloisComparison.qq L P : ℂ) ≠ 0 := by
    have := SymplecticTransfer.residueCard_pos₃ (WeilDeligneTheory.ptP L inferInstance P hP).v
    rw [NormFunctor.SemisimpleLiftConjugate.residueCard_eq_natCast] at this
    exact_mod_cast this.ne'
  have e1 : ((SymplecticTransfer.qv (PolarisedDeformation.pt L P hP).v : ℝ) : ℂ) = (GaloisComparison.qq L P : ℂ) := by
    have := NormFunctor.SemisimpleLiftConjugate.residueCard_eq_natCast (L := L) P hP
    exact congrArg (fun r : ℝ => (r : ℂ)) this
  simp only [Function.comp]
  have key : ∀ t : ℂ, t = (GaloisComparison.qq L P : ℂ) → (GaloisComparison.qq L P : ℂ) ^ ((e : ℂ) / 2) * (z * t ^ (-(x : ℂ))) =
      (GaloisComparison.qq L P : ℂ) ^ (((e - N : ℤ) : ℂ) / 2) * z := by
    rintro t rfl
    rw [← cpow_sh _ hq e x N hN]; ring
  exact congrArg (fun c => X - C c) (key _ e1)

theorem endN : NormFunctor.C.EndN := by
  intro l _ m ι ν L _ _ R π wt hm hreg hw hν hatt
  obtain ⟨x, u, hu, rfl⟩ := BaseChangeAndInduction.CuspFormLocalComponents₂.exists_unitary_twAbs π hm
  obtain ⟨N, hN⟩ := NormFunctor.InfinitesimalCharacterTwist.two_x hm hu hw
  refine ⟨AutomorphyLifting.E.hf m - N, u, ⟨hu, fun h => h.elim, ?_, hreg, fun j => ?_⟩, fun P hP s => spherical_of_twist_abs s⟩
  · obtain ⟨hR, B, hB⟩ := hatt
    refine ⟨hR, B, fun P hP hO => ?_⟩
    obtain ⟨s, f⟩ := hB P hP hO
    have s' := spherical_of_twist_abs s
    refine ⟨s', ?_⟩
    rwa [← hp_tw hm hu hN _ hP s']
  · have h1 := hν _ hw j
    rw [NormFunctor.InfinitesimalCharacterTwist.inf_tw] at h1
    have hx : (x : ℂ) = N / 2 := by
      have := congrArg (fun r : ℝ => (r : ℂ)) hN
      push_cast at this
      linear_combination this / 2
    have h2 := congrArg (Multiset.map (· - (x : ℂ))) h1
    rw [Multiset.map_map, Multiset.map_map] at h2
    simp only [Function.comp_def, add_sub_cancel_right, Multiset.map_id'] at h2
    rw [h2]
    refine Multiset.map_congr rfl fun a _ => ?_
    rw [hx]; push_cast; ring
end NormFunctor.AbsoluteValueTwist
end
end
