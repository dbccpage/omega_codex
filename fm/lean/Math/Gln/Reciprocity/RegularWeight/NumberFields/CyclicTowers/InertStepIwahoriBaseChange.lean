import Gln.Reciprocity.RegularWeight.NumberFields.CyclicTowers.InertPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CharacterLPolynomials
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.ClassScalarProduct
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.BlockWeights.ProductInductionLaws
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.Recognition
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.ChoiceOfFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacters
import Gln.Reciprocity.RegularWeight.NumberFields.CyclicTowers.ResidueBoundSplitField
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Descent
import Gln.Reciprocity.RegularWeight.Families.Monodromy.GaloisChainAdjointIrreducible
import Gln.Reciprocity.RegularWeight.AutomorphicForms.ChangeOfWeight.WeightTwoCongruence
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.DiamondOperators
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.ResidualImage.TraceGramMatrix
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.MainTheorem
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.CuspidalSupport
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.LocalReciprocity
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.LiftingTheorems
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Pointwise
open AutomorphicRepresentationsGL (CycExt incl)

noncomputable section
namespace DeRhamReciprocity.F.IwahoriBaseChangeGram
namespace InertCyclicStep
open PolarisedDeformation

theorem step1 (ℓ : ℕ) (L Y : Fld) (P : Ideal Zb) (hℓ : ℓ.Prime) (hL : Fd L) (fY : FiniteDimensional ℚ Y)
    (leY : L ≤ Y) (gY : GalOver (kp L) Y) (hP : P.IsMaximal) (hs : Spl L P) :
    ∃ L', Step ℓ L L' ∧ LinearlyDisjointFromGalois L L' Y ∧ Ine P ⊓ Gal L ≤ Gal L' ∧ (∀ g ∈ Gal L, ∃ h ∈ Gal L', h⁻¹ * g ∈ loc L P) ∧
      GaloisComparison.qq L' P = GaloisComparison.qq L P ^ ℓ := by
  haveI := hL.1.fd
  haveI := CharactersWithLocalConditions.nf L
  obtain ⟨cmL, uL⟩ := fd_cm L hL
  have : Fact ℓ.Prime := ⟨hℓ⟩
  let v : AutomorphicTensorProduct.Pl L := (pt L P hP).v
  have hsplit : AutomorphicTensorProduct.Split v := (PolarisedDeformation.ke.spl_iff L P hP).1 hs
  let R : Finset (AutomorphicTensorProduct.Pl L) := {v}
  let c : ℂ := Complex.exp (2 * Real.pi * Complex.I / ℓ)
  have pr : IsPrimitiveRoot c ℓ := Complex.isPrimitiveRoot_exp ℓ hℓ.ne_zero
  let z : AutomorphicTensorProduct.Pl L → ℂ := fun u =>
    Classical.choose (BaseChangeAndInduction.QuadraticCharacterInduction.exists_q (WeilDeligneTheory.ptV L u) (c := c) (Complex.exp_ne_zero _))
  have hz : ∀ u, ((SymplecticTransfer.qv (WeilDeligneTheory.ptV L u).v : ℝ) : ℂ) ^ (-(z u)) = c := fun u =>
    Classical.choose_spec (BaseChangeAndInduction.QuadraticCharacterInduction.exists_q (WeilDeligneTheory.ptV L u) (c := c) (Complex.exp_ne_zero _))
  have pw : ∀ u, (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV L u) (z u)) ^ ℓ = 1 := fun u => by
    have pr' := pr
    rw [← hz u] at pr'
    exact MonoidHom.ext fun a => Units.ext (by
      show (((BaseChangeAndInduction.nu (WeilDeligneTheory.ptV L u) (z u) a) ^ ℓ : ℂˣ) : ℂ) = 1
      rw [Units.val_pow_eq_pow_val, BaseChangeAndInduction.QuadraticCharacterInduction.nu_apply, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        pr'.pow_eq_one, one_zpow])
  have n1 : ∀ u, BaseChangeAndInduction.nu (WeilDeligneTheory.ptV L u) (z u) ≠ 1 := fun u c' => by
    have pr' := pr
    rw [← hz u] at pr'
    exact pr'.ne_one hℓ.one_lt (BaseChangeAndInduction.QuadraticCharacterInduction.nu_eq_one.1 c')
  let η : ∀ u : AutomorphicTensorProduct.Pl L, BaseChangeAndInduction.Chr (WeilDeligneTheory.ptV L u) := fun u => if u ∈ R then BaseChangeAndInduction.nu (WeilDeligneTheory.ptV L u) (z u) else 1
  have ηR : ∀ u ∈ R, η u = BaseChangeAndInduction.nu (WeilDeligneTheory.ptV L u) (z u) := fun u h => if_pos h
  have gYL : GalOver L Y := ⟨leY, fun g hg h hh => gY.2 g (Gal_anti hL.1.le hg) h hh⟩
  obtain ⟨L', _, _, s, σ, ξ, C, ok, dj, hξ⟩ := AutomorphicTensorProduct.grunwaldWangPrimeDegreeSplit_holds L ℓ Y R η uL hℓ fY gYL fun w hw => by
    rw [ηR w hw]
    have e : w = v := Finset.mem_singleton.1 hw
    subst e
    exact ⟨BaseChangeAndInduction.nu_cont _, pw _, fun _ => ⟨hsplit, fun c' => hsplit (Finset.mem_singleton.1 c')⟩⟩
  have atR : ∀ u ∈ R, ¬ AutomorphicTensorProduct.SplitIn C.le u ∧ AutomorphicTensorProduct.UnrIn C.le u := fun u hu => by
    have l1 : BaseChangeAndInduction.lch ξ u = BaseChangeAndInduction.nu _ (z u) := (hξ u hu).trans (ηR u hu)
    refine ⟨fun c' => n1 u (by rw [← l1]; exact (BaseChangeAndInduction.splitIn_iff AutomorphicTensorProduct.places C hℓ u).1 c'), ?_⟩
    exact (AutomorphicTensorProduct.places L L' ℓ s σ ξ C hℓ u).2.2.2.1.2
      ((ClassFieldsTheory.D.cond_zero (AutomorphicRepresentationsGL.Hecke.loc_cont ξ _)).2 (BaseChangeAndInduction.QuadraticCharacterInduction.unr_iff.1 ⟨z u, l1⟩))
  have key := atR v (Finset.mem_singleton_self v)
  obtain ⟨i, l, q⟩ := DeRhamReciprocity.W.InertUnramifiedPlaces.at_P C hℓ hP key.1 key.2
  exact ⟨L', PolarisedDeformation.step_of_cyc C hℓ ok hL, dj, i, l, q⟩

end InertCyclicStep
end DeRhamReciprocity.F.IwahoriBaseChangeGram
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical

noncomputable section
namespace DeRhamReciprocity.F.IwahoriBaseChangeGram
namespace DisjointCyclicTower
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

lemma disj_comp {L L₁ L₂ Y Y₁ : Fld} (hY : Y ≤ Y₁) (h1 : LinearlyDisjointFromGalois L L₁ Y) (h2 : LinearlyDisjointFromGalois L₁ L₂ Y₁) :
    LinearlyDisjointFromGalois L L₂ Y := by
  intro g hg
  obtain ⟨k₁, m₁, e₁⟩ := h1 g hg
  obtain ⟨k₂, m₂, e₂⟩ := h2 k₁ m₁
  refine ⟨k₂, m₂, ?_⟩
  have := mul_mem (Gal_anti hY e₂) e₁
  simpa [mul_assoc] using this

def InertTowerProperty (f : ℕ) : Prop := ∀ (L Y : Fld) (P : Ideal Zb), Fd L → DeRhamReciprocity.IsAvoidField L Y → P.IsMaximal → Spl L P →
  ∃ L', FieldTower₃ L L' ∧ Fd L' ∧ LinearlyDisjointFromGalois L L' Y ∧ Ine P ⊓ Gal L ≤ Gal L' ∧ GaloisComparison.qq L' P = GaloisComparison.qq L P ^ f

lemma inertTowerProperty_one : InertTowerProperty 1 := fun L Y P hL _ _ _ => by
  refine ⟨L, Relation.ReflTransGen.refl, hL, fun g hg => ⟨g, hg, ?_⟩, inf_le_right, by simp⟩
  rw [inv_mul_cancel]; exact one_mem _

lemma inertTowerProperty_prime (ℓ : ℕ) (hℓ : ℓ.Prime) : InertTowerProperty ℓ := fun L Y P hL hY hP hs => by
  obtain ⟨L', st, dj, i, -, q⟩ := InertCyclicStep.step1 ℓ L Y P hℓ hL hY.fin hY.le hY.gal hP hs
  exact ⟨L', Relation.ReflTransGen.single ⟨ℓ, st⟩, st.2.1, dj, i, q⟩

lemma inertTowerProperty_mul (a b : ℕ) (ha : InertTowerProperty a) (hb : InertTowerProperty b) : InertTowerProperty (a * b) := fun L Y P hL hY hP hs => by
  obtain ⟨L₁, t₁, f₁, d₁, i₁, q₁⟩ := ha L Y P hL hY hP hs
  have le₁ := (PolarisedDeformation.ke.fieldTower_isUnramifiedCMField_and_le t₁ hL).2
  have := hY.fin
  have := f₁.1.fd
  obtain ⟨Y₁, fin₁, le₂, nrm⟩ := CharactersWithLocalConditions.exists_normal (Y ⊔ L₁)
  have av : DeRhamReciprocity.IsAvoidField L₁ Y₁ := ⟨fin₁, le_sup_right.trans le₂,
    ⟨(inf_le_left : PolarisedDeformation.kp L₁ ≤ L₁).trans (le_sup_right.trans le₂), fun g _ h hh => nrm g h hh⟩⟩
  obtain ⟨L₂, t₂, f₂, d₂, i₂, q₂⟩ := hb L₁ Y₁ P f₁ av hP (PolarisedDeformation.ke.spl_of_tower t₁ f₁ hs)
  refine ⟨L₂, t₁.trans t₂, f₂, disj_comp (le_sup_left.trans le₂) d₁ d₂,
    fun x hx => i₂ (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hx).1, i₁ hx⟩), ?_⟩
  rw [q₂, q₁, ← pow_mul]

theorem tp (f : ℕ) (hf : 0 < f) : InertTowerProperty f := by
  induction f using Nat.recOnMul with
  | zero => exact absurd hf (lt_irrefl 0)
  | one => exact inertTowerProperty_one
  | prime ℓ hℓ => exact inertTowerProperty_prime ℓ hℓ
  | mul a b ha hb =>
    exact inertTowerProperty_mul a b (ha (Nat.pos_of_mul_pos_right hf)) (hb (Nat.pos_of_mul_pos_left hf))

end DisjointCyclicTower
end DeRhamReciprocity.F.IwahoriBaseChangeGram
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open scoped Classical

noncomputable section
namespace DeRhamReciprocity.F.IwahoriBaseChangeGram
namespace CyclicBaseChangeStep
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

theorem regularAlgebraic_of_inf_eq {K K' : Fld} [NumberField K] [NumberField K'] {π : AutomorphicRepresentationsGL.Cusp K (Fin 2)} {π' : AutomorphicRepresentationsGL.Cusp K' (Fin 2)}
    (h : K ≤ K') (hi : ∀ φ, π'.inf (rsC K' φ) = π.inf (rsC K φ)) : π.IsRegularAlgebraic → π'.IsRegularAlgebraic := fun ⟨a, ha⟩ => by
  have inf' : ∀ τ : K' →+* ℂ, π'.inf τ = π.inf (τ.comp (AutomorphicRepresentationsGL.incl h)) := fun τ => by
    obtain ⟨ψ, hψ⟩ := AutomorphicRepresentationsGL.La.ext_emb τ
    have e : τ = rsC K' ψ := RingHom.ext fun a => (hψ a).symm
    subst e
    exact hi ψ
  exact ⟨fun τ => a (τ.comp (AutomorphicRepresentationsGL.incl h)), fun τ => ⟨(ha _).1, (inf' τ).trans (ha _).2⟩⟩

end CyclicBaseChangeStep

theorem iwahoriBaseChangeStronglyIrr_of (hAt : AutomorphyLifting.E.At) (hUp : PolarisedDeformation.K.Up) : IwahoriBaseChangeStronglyIrr := by
  intro p _ ι K _ π r P m Y hK hC hRA hAtt _ hSI hY hP hSpl hpP hIw
  haveI := hP
  have f0 : 0 < Nat.totient (p ^ m) := Nat.totient_pos.2 (pow_pos (Fact.out : p.Prime).pos m)
  obtain ⟨L, t, fL, dj, ine, qL⟩ := DisjointCyclicTower.tp _ f0 K Y P hK hY hP hSpl
  have hle : K ≤ L := (PolarisedDeformation.ke.fieldTower_isUnramifiedCMField_and_le t hK).2
  haveI := fL.1.fd
  haveI : NumberField L := CharactersWithLocalConditions.nf L
  have hIrr := hSI L hle inferInstance
  have H := (hAt p 2 K ι π (AutomorphyLifting.E.hf 2) r).2 two_pos hC.1 hAtt
  obtain ⟨πL, uL, bc⟩ := H.2.2.2.2.2.2 L t hIrr
  have U := hUp 2 K L π πL hK t hC.1 uL bc
  have UP := U.2.2.2.2.2.2 P
  have cop : Nat.Coprime (GaloisComparison.qq K P) (p ^ m) :=
    Nat.Coprime.pow_right m (DworkFamily.InitialDataFieldChoice.coprime_residueCard (Fact.out : p.Prime) hpP).symm
  refine ⟨L, inferInstance, πL, hle, t, fL, U.2.1 hC, CyclicBaseChangeStep.regularAlgebraic_of_inf_eq hle U.2.2.1 hRA, (H.1 L πL hle).1 bc,
    AutomorphicRepresentationsGL.semisimple_of_irreducible₈ hIrr, PolarisedDeformation.ke.spl_of_tower t fL hSpl, UP.2.2.1 hIw, ine, ?_, dj⟩
  rw [qL]
  exact Nat.ModEq.pow_totient cop

end DeRhamReciprocity.F.IwahoriBaseChangeGram
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open scoped Classical

noncomputable section
namespace DeRhamReciprocity.F.IwahoriBaseChangeGram
namespace PrimeNonzero
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

theorem pNe (p : ℕ) [Fact p.Prime] : (p : Ol p) ≠ 0 := by
  intro h
  have h2 : ((p : Ol p) : Ql p) = 0 := by rw [h]; rfl
  have h3 : ((p : ℕ) : Ql p) = 0 := by simpa using h2
  exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast h3)

end PrimeNonzero

theorem iwahoriBaseChangeBoundedGram_of (hAt : AutomorphyLifting.E.At) (hUp : PolarisedDeformation.K.Up) (hFr : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage) (hG : IwahoriDiamondInterpolation.TraceGramDetVanishes) (hW : ExistsTraceGramWitness)
    (hF : IwahoriUnramifiedTower) : IwahoriBaseChangeBoundedGram := by
  intro p _ ι K _ π r P hK hC hRA hA hS hB hP hSp hp hI
  have hR : IsRep (Gal K) r := hA.1
  obtain ⟨h, c, hhK, hgr⟩ := hW p K r hK hR hB
  obtain ⟨Y, hY, -, lift⟩ := hFr p K Unit (fun _ => 2) (fun _ => r) K hK (fun _ => hR) inferInstance
  obtain ⟨B, hBsph⟩ := hA.2
  refine ⟨c, fun m => ?_⟩
  obtain ⟨L, t, fL, dj, ine, hq, hBf, norms_le_uniformBound, hspl⟩ := hF p K Y P B m Fact.out hK hY hP hSp hp
  have hle : K ≤ L := (PolarisedDeformation.ke.fieldTower_isUnramifiedCMField_and_le t hK).2
  haveI := fL.1.fd
  haveI : NumberField L := CharactersWithLocalConditions.nf L
  have hl : ∀ a, ∃ x ∈ Gal L, r x = r (h a) := fun a => by
    obtain ⟨x, hx, -, -, e⟩ := lift L hle inferInstance dj (h a) (hhK a)
    exact ⟨x, hx, e ()⟩
  choose h' hh' he using hl
  have hRL : IsRep (Gal L) r :=
    ⟨fun a ha b hb => hR.1 a (Gal_anti hle ha) b (Gal_anti hle hb), hR.2.mono (Gal_anti hle)⟩
  have geq : IwahoriDiamondInterpolation.gram r h' = IwahoriDiamondInterpolation.gram r h := by
    unfold IwahoriDiamondInterpolation.gram
    congr 1
    ext a b
    simp only [Matrix.of_apply]
    rw [hR.1 _ (Gal_anti hle (hh' a)) _ (Gal_anti hle (hh' b)), hR.1 _ (hhK a) _ (hhK b), he a, he b]
  have hIrr : Irr (Gal L) (gen r) := by
    by_contra hn
    have z := hG p (Gal L) r h' hRL hh' hn
    rw [geq] at z
    rw [z] at hgr
    exact pow_ne_zero c (PrimeNonzero.pNe p) (zero_dvd_iff.1 hgr)
  have H := (hAt p 2 K ι π (AutomorphyLifting.E.hf 2) r).2 two_pos hC.1 hA
  obtain ⟨πL, uL, bc⟩ := H.2.2.2.2.2.2 L t hIrr
  have U := hUp 2 K L π πL hK t hC.1 uL bc
  have conjSelfDual₂ := U.2.1 hC
  have ra := CyclicBaseChangeStep.regularAlgebraic_of_inf_eq hle U.2.2.1 hRA
  refine ⟨L, inferInstance, πL, h', fL, conjSelfDual₂, ra, (H.1 L πL hle).1 bc, AutomorphicRepresentationsGL.semisimple_of_irreducible₈ hIrr,
    PolarisedDeformation.ke.spl_of_tower t fL hSp, (U.2.2.2.2.2.2 P).2.2.1 hI, ine, hq, ⟨by norm_num, fL, conjSelfDual₂, ra, fun P' hP' => by
      by_cases o : Off B P'
      · exact Or.inr ((U.2.2.2.2.2.2 P').2.1 (hBsph P' hP' o).1)
      · exact Or.inl (hspl P' hP' o)⟩, hBf, norms_le_uniformBound, hh', ?_⟩
  rw [geq]
  exact hgr

end DeRhamReciprocity.F.IwahoriBaseChangeGram
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open scoped Classical Pointwise

noncomputable section
namespace DeRhamReciprocity.F.IwahoriBaseChangeGram
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace AvoidFieldEnlargement

theorem exists_le_and_av {K Y : Fld} (K₁ : Fld) (hY : DeRhamReciprocity.IsAvoidField K Y) (f₁ : FiniteDimensional ℚ K₁) :
    ∃ Y₁ : Fld, Y ≤ Y₁ ∧ DeRhamReciprocity.IsAvoidField K₁ Y₁ := by
  have := hY.fin
  obtain ⟨Y₁, fin₁, le₂, nrm⟩ := CharactersWithLocalConditions.exists_normal (Y ⊔ K₁)
  exact ⟨Y₁, le_sup_left.trans le₂, ⟨fin₁, le_sup_right.trans le₂,
    ⟨(inf_le_left : PolarisedDeformation.kp K₁ ≤ K₁).trans (le_sup_right.trans le₂), fun g _ h hh => nrm g h hh⟩⟩⟩

end AvoidFieldEnlargement

theorem iwahoriUnramifiedTower_of (hFl : PolarisedDeformation.K.Fl) : IwahoriUnramifiedTower := by
  intro p K Y P B m pp hK hY hP hSp hp
  haveI : Fact p.Prime := ⟨pp⟩
  haveI := hP
  have fK : FiniteDimensional ℚ K := hK.1.fd
  obtain ⟨l, lp, lP⟩ := CharactersWithLocalConditions.exists_prime_under P
  have lne : l ≠ p := fun e => hp (e ▸ lP)
  have offl : ∀ Q : Ideal Zb, (l : Zb) ∈ Q → ¬ Off {l} Q := fun Q h o => o l (Finset.mem_singleton_self l) lp h
  let S : Set (Ideal Zb) := {Q | ∃ g ∈ Gal (kp K), Q = g • P}
  let Z : Set (Ideal Zb) := {Q | Q.IsMaximal ∧ ¬ Off {l} Q ∧ Q ∉ S}
  have PS : P ∈ S := ⟨1, one_mem _, (one_smul G P).symm⟩
  obtain ⟨K₁, t₁, f₁, d₁, hS₁, hZ₁⟩ := AutomorphyLifting.PrescribedCompletionTower.exists_tower_enlarge_split (N := ⊥) hFl hK hY.fin hY.gal inferInstance
    ⟨le_refl _, fun g _ h _ => Gal_bot _⟩ (S := S) (Z := Z) (B := {l})
    (fun Q hQ => by
      obtain ⟨g, _, e⟩ := hQ
      subst e
      exact ⟨LocalLiftingRing.smul_max g hP, offl _ (PolarisedDeformation.mh1.nat_mem_smul.2 lP)⟩)
    (fun Q hQ => ⟨hQ.1, hQ.2.1⟩)
    (fun Q hQ g' hg' => by
      obtain ⟨g, hg, e⟩ := hQ
      exact ⟨g' * g, mul_mem hg' hg, by rw [e, mul_smul]⟩)
    (fun Q hQ g hg => ⟨LocalLiftingRing.smul_max g hQ.1, fun o => hQ.2.1 (fun q hq qp a => o q hq qp (PolarisedDeformation.mh1.nat_mem_smul.2 a)),
      fun h' => by
        obtain ⟨g', hg', e⟩ := h'
        exact hQ.2.2 ⟨g⁻¹ * g', mul_mem (inv_mem hg) hg', by rw [mul_smul, ← e, inv_smul_smul]⟩⟩)
    (fun Q hQ h => hQ.2.2 h)
  have fd₁ : FiniteDimensional ℚ K₁ := f₁.1.fd
  have splall : ∀ Q : Ideal Zb, Q.IsMaximal → ¬ Off {l} Q → Spl K₁ Q := fun Q hQ o => by
    by_cases h : Q ∈ S
    · exact (hS₁ Q h).1
    · exact (hZ₁ Q ⟨hQ, o, h⟩).1
  have ine₁ : Ine P ⊓ Gal K ≤ loc K₁ P := fun x hx => by
    rw [(hS₁ P PS).2]
    exact Subgroup.mem_inf.2 ⟨Ideal.inertia_le_stabilizer _ (Subgroup.mem_inf.1 hx).1, (Subgroup.mem_inf.1 hx).2⟩
  obtain ⟨Y₁, le₁, av₁⟩ := AvoidFieldEnlargement.exists_le_and_av K₁ hY fd₁
  obtain ⟨K₂, t₂, bf₂, d₂, hB₂, hB'₂⟩ := DeRhamReciprocity.W.auxiliaryTowerImplication_holds hFl p 2 (p ^ m) K₁ ⊥ Y₁ (insert p (B.erase l)) {l} pp f₁
    inferInstance av₁ (Finset.disjoint_singleton_right.2 (by simp [lne])) (Finset.mem_insert_self _ _)
    (fun Q hQ o => splall Q hQ o)
  have f₂ : Fd K₂ := (PolarisedDeformation.ke.fieldTower_isUnramifiedCMField_and_le t₂ f₁).1
  have fd₂ : FiniteDimensional ℚ K₂ := f₂.1.fd
  have ine₂ : Ine P ⊓ Gal K ≤ Gal K₂ := fun x hx => hB'₂ P hP (offl P lP) (ine₁ hx)
  obtain ⟨Y₂, le₂, av₂⟩ := AvoidFieldEnlargement.exists_le_and_av K₂ av₁ fd₂
  have f0 : 0 < Nat.totient (p ^ m) := Nat.totient_pos.2 (pow_pos pp.pos m)
  obtain ⟨L, t₃, f₃, d₃, ine₃, q₃⟩ := DisjointCyclicTower.tp _ f0 K₂ Y₂ P f₂ av₂ hP (PolarisedDeformation.ke.spl_of_tower (t₁.trans t₂) f₂ hSp)
  have fd₃ : FiniteDimensional ℚ L := f₃.1.fd
  have le₃ : K₂ ≤ L := (PolarisedDeformation.ke.fieldTower_isUnramifiedCMField_and_le t₃ f₂).2
  refine ⟨L, t₁.trans (t₂.trans t₃), f₃, DisjointCyclicTower.disj_comp le₁ d₁ (DisjointCyclicTower.disj_comp le₂ d₂ d₃),
    fun x hx => ine₃ (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hx).1, ine₂ hx⟩), ?_, AutomorphyLifting.PrescribedCompletionTower.field_condition_of_tower bf₂ t₃,
    fun P' h1 h2 => ⟨GaloisComparison.two_le_residueCard₄ fd₃ h1, ?_⟩, fun P' h1 o => ?_⟩
  · rw [q₃]
    exact Nat.ModEq.pow_totient (Nat.Coprime.pow_right m (DworkFamily.InitialDataFieldChoice.coprime_residueCard pp hp).symm)
  · exact (hB₂ P' h1 (fun o => o p (Finset.mem_insert_self _ _) pp h2)).2.2 L le₃ fd₃
  · obtain ⟨q, hqB, hqp, hqP⟩ : ∃ q ∈ B, q.Prime ∧ (q : Zb) ∈ P' := by
      by_contra h
      exact o fun q hq pq a => h ⟨q, hq, pq, a⟩
    by_cases e : q = l
    · subst e
      exact PolarisedDeformation.ke.spl_of_tower (t₂.trans t₃) f₃ (splall P' h1 (offl P' hqP))
    · have m' : q ∈ insert p (B.erase l) := Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨e, hqB⟩)
      exact PolarisedDeformation.ke.spl_of_tower t₃ f₃ (hB₂ P' h1 (fun o' => o' q m' hqp hqP)).1

end DeRhamReciprocity.F.IwahoriBaseChangeGram
end
end
section

namespace DeRhamReciprocity.F.IwahoriBaseChangeGram

theorem iwahoriBaseChangeStronglyIrr_holds (hAt : AutomorphyLifting.E.At) (hUp : PolarisedDeformation.K.Up) : IwahoriBaseChangeStronglyIrr := iwahoriBaseChangeStronglyIrr_of hAt hUp

theorem iwahoriUnramifiedTower_holds (hFl : PolarisedDeformation.K.Fl) : IwahoriUnramifiedTower := iwahoriUnramifiedTower_of hFl

theorem iwahoriUnipotentBigImage_holds (hAt : AutomorphyLifting.E.At) (hUp : PolarisedDeformation.K.Up) (hFl : PolarisedDeformation.K.Fl) (hFr : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage) (hG : IwahoriDiamondInterpolation.TraceGramDetVanishes)
    (hW : ExistsTraceGramWitness) (hPS : IwahoriDiamondInterpolation.IwahoriPrincipalSeriesGram) : IwahoriUnipotentBigImage :=
  iwahoriUnipotentBigImage_of hPS (iwahoriBaseChangeBoundedGram_of hAt hUp hFr hG hW (iwahoriUnramifiedTower_of hFl))

theorem iwahori_level_of_gram_principalSeries (hAt : AutomorphyLifting.E.At) (hUp : PolarisedDeformation.K.Up) (hFl : PolarisedDeformation.K.Fl) (hFr : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage) (hG : IwahoriDiamondInterpolation.TraceGramDetVanishes)
    (hW : ExistsTraceGramWitness) (hPS : IwahoriDiamondInterpolation.IwahoriPrincipalSeriesGram) : CurveTowerCMGalois.IwahoriUnipotentBigImage :=
  iwahoriUnipotentBigImage_holds hAt hUp hFl hFr hG hW hPS

end DeRhamReciprocity.F.IwahoriBaseChangeGram

end
section

open scoped Matrix NNReal
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.TraceGramNonvanishing

theorem dvd_p_pow {p : ℕ} [Fact p.Prime] (x : Ol p) (hx : x ≠ 0) : ∃ c : ℕ, x ∣ (p : Ol p) ^ c := by
  have hx' : (x : Ql p) ≠ 0 := fun h => hx (Subtype.ext h)
  have hv : 0 < Valued.v (x : Ql p) := by
    rw [PadicAlgCl.valuation_def]; exact nnnorm_pos.2 hx'
  have hp1 : Valued.v ((p : ℕ) : Ql p) < 1 := by
    rw [PadicAlgCl.valuation_p]
    have : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    rw [one_div]; exact inv_lt_one_of_one_lt₀ this
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one hv hp1
  have hmem : ((p : Ql p) ^ c / (x : Ql p)) ∈ Ol p := by
    rw [Valuation.mem_valuationSubring_iff, map_div₀, map_pow]
    exact (div_le_one hv).2 hc.le
  refine ⟨c, ⟨_, hmem⟩, Subtype.ext ?_⟩
  push_cast
  rw [mul_div_cancel₀ _ hx']

variable {F : Type} [Field F]

theorem gram_ne (M : Fin 4 → Matrix (Fin 2) (Fin 2) F) (hb : LinearIndependent F M) :
    (Matrix.of fun a b => (M a * M b).trace).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  set X := ∑ b, c b • M b with hXd
  have h1 : ∀ a, (M a * X).trace = 0 := by
    intro a
    calc (M a * X).trace = ∑ b, (M a * M b).trace * c b := by
          simp only [X, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]
      _ = 0 := by simpa [Matrix.mulVec, dotProduct] using congrFun hc a
  let B := basisOfLinearIndependentOfCardEqFinrank hb (by simp [Module.finrank_matrix])
  have h2 : ∀ Y, (Y * X).trace = 0 := by
    intro Y
    rw [← B.sum_repr Y, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, coe_basisOfLinearIndependentOfCardEqFinrank, h1, smul_zero]
  have hX : X = 0 := by
    ext i j
    have := h2 (Matrix.single j i 1)
    simpa [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two, ite_and] using this
  exact hc0 (funext fun b => Fintype.linearIndependent_iff.1 hb c hX b)

theorem exists_four (S : Set (Matrix (Fin 2) (Fin 2) F)) (hS : Submodule.span F S = ⊤) :
    ∃ M : Fin 4 → Matrix (Fin 2) (Fin 2) F, (∀ a, M a ∈ S) ∧ LinearIndependent F M := by
  obtain ⟨t, hts, hspan, hli⟩ := exists_linearIndependent F S
  let b := Module.Basis.mk hli (by rw [Subtype.range_coe, hspan, hS])
  have : Finite t := Module.Finite.finite_basis b
  let := Fintype.ofFinite t
  have hc : Fintype.card t = 4 := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_matrix]; simp
  let e := Fintype.equivFinOfCardEq hc
  exact ⟨fun a => (e.symm a : Matrix (Fin 2) (Fin 2) F), fun a => hts (e.symm a).2,
    hli.comp e.symm e.symm.injective⟩

end DeRhamReciprocity.F.TraceGramNonvanishing
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.IwahoriBaseChangeGram

theorem existsTraceGramWitness_holds : ExistsTraceGramWitness := by
  intro p _ K r hK hr hB
  obtain ⟨-, N, hKN, -, hAd, -⟩ := hB
  have hirr : Irr (Gal N) (gen r) := DeRhamReciprocity.MonodromyResidualImage.AdjointIrreducibleTower.irrAd_holds p 2 (Gal N) (gen r) le_rfl hAd
  have hNK : Gal N ≤ Gal K := IntermediateField.fixingSubgroup_antitone hKN
  have hhom : IsHom (Gal N) (gen r) := (hr.1.mono hNK).gen
  have hsp := AutomorphyLiftingStatement.burnside (by norm_num) hhom hirr
  obtain ⟨M, hM, hli⟩ := DeRhamReciprocity.F.TraceGramNonvanishing.exists_four _ hsp
  choose h hhN hhM using hM
  have hne : IwahoriDiamondInterpolation.gram r h ≠ 0 := by
    intro h0
    apply DeRhamReciprocity.F.TraceGramNonvanishing.gram_ne M hli
    have := congrArg (algebraMap (Ol p) (Ql p)) h0
    rw [map_zero, IwahoriDiamondInterpolation.gram, RingHom.map_det] at this
    have key : (Matrix.of fun a b => (M a * M b).trace) = (algebraMap (Ol p) (Ql p)).mapMatrix
        (Matrix.of fun a b => ((r (h a * h b)).val).trace) := by
      ext a b
      have e : ∀ a, (gen r (h a)).val = M a := hhM
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ← e]
      rw [← Units.val_mul, ← hhom _ (hhN a) _ (hhN b)]
      simp [AutomorphyLiftingStatement.gen, Matrix.trace]
    rw [key]; exact this
  obtain ⟨c, hc⟩ := DeRhamReciprocity.F.TraceGramNonvanishing.dvd_p_pow _ hne
  exact ⟨h, c, fun a => hNK (hhN a), hc⟩

end DeRhamReciprocity.F.IwahoriBaseChangeGram

end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain

noncomputable section
namespace DeRhamReciprocity.F.IwahoriDiamondInterpolation.IwahoriCharacterFamily
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.A2 AutomorphyLifting.AdmissibleWeightFixedVector AutomorphyLifting.E.SphericalVectorStep DeRhamReciprocity.W DeRhamReciprocity.W.AdmissibleFamilyExistence
variable {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

def IwahoriOrCongruenceLevel (n m : ℕ) (isU : TameTaylorWilesSystems.Pl K → Prop) (w : TameTaylorWilesSystems.Pl K) : Subgroup (Gv w n) :=
  if isU w then IwahoriSubgroup₃ w n else SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) m

variable {m : ℕ} {isU : TameTaylorWilesSystems.Pl K → Prop} {w : TameTaylorWilesSystems.Pl K}

theorem JD_eq_Iw_of_isU (h : isU w) : IwahoriOrCongruenceLevel n m isU w = IwahoriSubgroup₃ w n := if_pos h
theorem JD_eq_principalCongruenceSubgroup (h : ¬ isU w) : IwahoriOrCongruenceLevel n m isU w = SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) m := if_neg h

theorem isOpen_JD (w : TameTaylorWilesSystems.Pl K) : IsOpen (IwahoriOrCongruenceLevel n m isU w : Set (Gv w n)) := by
  by_cases h : isU w
  · rw [JD_eq_Iw_of_isU h]; exact par_open _
  · rw [JD_eq_principalCongruenceSubgroup h]; exact SymplecticTransfer.principalCongruenceSubgroupGL_open m

theorem isCompact_JD (w : TameTaylorWilesSystems.Pl K) : IsCompact (IwahoriOrCongruenceLevel n m isU w : Set (Gv w n)) := by
  by_cases h : isU w
  · rw [JD_eq_Iw_of_isU h]; exact par_compact _
  · rw [JD_eq_principalCongruenceSubgroup h]; exact SymplecticTransfer.principalCongruenceSubgroupGL_compact m

theorem admissible_iwahoriOrCongruenceLevel_one {Q : Finset (TameTaylorWilesSystems.Pl K)} (hgd : ∀ w ∈ Q, Gd (PolarisedDeformation.kp K) ∅ w)
    (hap : ∀ w ∈ Q, ∀ w' ∈ Q, w ≠ w' → Apart (PolarisedDeformation.kp K) w w') :
    IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q (IwahoriOrCongruenceLevel n m isU) (fun _ _ => (1 : Ql l)) := by
  refine admJ_of_pairwise_apart (fun w hw => ⟨hgd w hw, ?_⟩) hap
  by_cases h : isU w
  · rw [JD_eq_Iw_of_isU h]; exact one_triv w
  · rw [JD_eq_principalCongruenceSubgroup h]; exact one_congruenceSubgroup w m


theorem admissible_iwahoriOrCongruenceLevel_family (ι : Ql l ≃+* ℂ) {k : ℕ} (hm : 0 < m) {Q : Finset (TameTaylorWilesSystems.Pl K)}
    (hUl : ∀ w, isU w → (l : 𝓞 K) ∉ w.asIdeal)
    (d : ∀ w : TameTaylorWilesSystems.Pl K, PlaceCharactersWithWeights l n w) (hd : ∀ w ∈ Q, IsLocalCharacterFamilyAt ι k m isU w (d w)) (hgd : ∀ w ∈ Q, Gd (PolarisedDeformation.kp K) ∅ w)
    (hap : ∀ w ∈ Q, ∀ w' ∈ Q, w ≠ w' → Apart (PolarisedDeformation.kp K) w w') (s : ∀ w, Fin (d w).N) :
    IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q (IwahoriOrCongruenceLevel n m isU) (fun w => (d w).η (s w)) := by
  refine admJ_of_pairwise_apart (fun w hw => ⟨hgd w hw, ?_⟩) hap
  obtain ⟨h1, h2, h3, -⟩ := hd w hw
  by_cases hu : isU w
  · obtain ⟨χ, hχ, he⟩ := h2 (hUl w hu) hu
    rw [JD_eq_Iw_of_isU hu, he (s w)]; exact one_iwahori_of_isTameChar w (χ (s w)) (hχ _).1
  · rw [JD_eq_principalCongruenceSubgroup hu]
    by_cases hl : (l : 𝓞 K) ∈ w.asIdeal
    · obtain ⟨ψ, β, hS, -, he⟩ := h1 hl
      rw [he (s w)]; exact one_w1 ι w hm ψ (β (s w)) (hS _)
    · rw [h3 hl hu (s w)]; exact one_congruenceSubgroup w m

theorem norm_sum_family_sub_one_le (ι : Ql l ≃+* ℂ) {k : ℕ} (hUl : ∀ w, isU w → (l : 𝓞 K) ∉ w.asIdeal) {d : PlaceCharactersWithWeights l n w}
    (hd : IsLocalCharacterFamilyAt ι k m isU w d) : ∀ g ∈ IwahoriOrCongruenceLevel n m isU w, ‖∑ s, d.c s * d.η s g - 1‖ ≤ ‖(l : Ql l)‖ ^ k := by
  obtain ⟨-, -, h3, h4⟩ := hd
  intro g hg
  by_cases hu : isU w
  · rw [JD_eq_Iw_of_isU hu] at hg
    exact h4 g (by rw [JJ_eq_iwahori_of_not_mem (hUl w hu)]; exact hg)
  · by_cases hl : (l : 𝓞 K) ∈ w.asIdeal
    · rw [JD_eq_principalCongruenceSubgroup hu] at hg
      exact h4 g (by rw [JJ_eq_principalCongruenceSubgroup_of_mem hl]; exact hg)
    · have e : ∀ x, ∑ s, d.c s * d.η s x = ∑ s, d.c s := fun x => by simp [h3 hl hu]
      have := h4 1 (one_mem _)
      rw [e] at this ⊢
      exact this

theorem family_mem_integers (ι : Ql l ≃+* ℂ) {k : ℕ} {d : PlaceCharactersWithWeights l n w} (hd : IsLocalCharacterFamilyAt ι k m isU w d)
    (hl : (l : 𝓞 K) ∉ w.asIdeal) : ∀ s, ∀ g ∈ IwahoriOrCongruenceLevel n m isU w, d.η s g ∈ Ol l := by
  obtain ⟨-, h2, h3, -⟩ := hd
  intro s g hg
  by_cases hu : isU w
  · obtain ⟨χ, hχ, he⟩ := h2 hl hu
    rw [JD_eq_Iw_of_isU hu] at hg
    rw [he s]
    exact UnitarySimilitudeShimura.Cl.mem_Ol.2 (TameTaylorWilesSystems.CgF.norm_blockChar_eq_one (hχ s).1 hg).le
  · rw [h3 hl hu s]; exact one_mem _

end DeRhamReciprocity.F.IwahoriDiamondInterpolation.IwahoriCharacterFamily
end
end
section

open scoped NumberField Classical Matrix Pointwise
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.F.IwahoriDiamondInterpolation
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.A2 AutomorphyLifting.AdmissibleWeightFixedVector AutomorphyLifting.E.SphericalVectorStep DeRhamReciprocity.W DeRhamReciprocity.W.AdmissibleFamilyExistence DeRhamReciprocity.W.AdmissibleCharacterFamily DeRhamReciprocity.F.IwahoriDiamondInterpolation.IwahoriCharacterFamily

theorem rankTwoDiamondInterpolation_of : RankTwoDiamondOfCongruence := by
  intro hU1 hC hE hLT hLP hO hFl hLo hAt hP' hT hG hLD hGAL hNT
  intro l k _ K _ ι π r U U₀ P₀ hk hr hBf hatt hUd hU0d hdisj hP₀U hUi hl hout
  have hfd := hr.fd
  have hn0 : 0 < 2 := by omega
  obtain ⟨𝒢, h1, hρ, hE1⟩ := hU1 l 2 K ι hr.one hBf
  obtain ⟨a, ha⟩ := hr.ra
  obtain ⟨𝒟⟩ := hE1 a (wtOk_of_conjSelfDual hr.conjSelfDual₂ ha)
  obtain ⟨𝒟'⟩ := hE1 a (wtOk_of_conjSelfDual hr.conjSelfDual₂ ha)
  obtain ⟨x₀, hg₀, hx₀⟩ := 𝒟.desc π ⟨hr.conjSelfDual₂, ha, fun P hP hs => (hr.gd P hP).resolve_left hs⟩
  have hspl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PolarisedDeformation.Spl K P := fun P hP h => (hBf.ell P hP h).1
  have hW := Ws_Wl_of_split (placeSetCondition_union hUd hU0d) hspl
  obtain ⟨Q, hq⟩ := exists_placeRepresentatives (T := ∅) hfd hFl splitPlaces_empty hW (by simp) (by simp) (by simp)
  have hov : ∀ {w : TameTaylorWilesSystems.Pl K} {P}, Ov w P → ((l : 𝓞 K) ∈ w.asIdeal ↔ (l : Zb) ∈ P) := fun {w P} o => by
    rw [← o.2]
    exact nat_mem_under K P l
  obtain ⟨P₀', hP₀', hl₀⟩ := AutomorphyLiftingStatement.exists_over (Fact.out : l.Prime)
  obtain ⟨w₀, hw₀, P₁, o₁, hs₁⟩ := hq.cov P₀' (.inr ⟨hP₀', hl₀⟩)
  have hl₁ : (l : 𝓞 K) ∈ w₀.asIdeal := (hov o₁).2 ((UnitaryFormTowers.same_nat hs₁ l).2 hl₀)
  have hε : (0 : ℝ) < ‖(l : Ql l)‖ ^ k :=
    pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) k
  obtain ⟨m₁, h₁⟩ := 𝒟.deepK _ hε
  obtain ⟨m₂, h₂⟩ := 𝒟'.deepK _ hε
  obtain ⟨m₃, h₃⟩ := hT K w₀ 2
  choose m₄ y₄ hy₀ hy₄ using fun w : TameTaylorWilesSystems.Pl K => fix_vec hG π w hn0
  obtain ⟨m, hmdef⟩ : ∃ m, m = m₁ + m₂ + m₃ + Q.sup m₄ + 1 := ⟨_, rfl⟩
  have hm : 0 < m := by omega
  let isU : TameTaylorWilesSystems.Pl K → Prop := fun w => ∃ P, Ov w P ∧ P ∈ U
  have hUl : ∀ w, isU w → (l : 𝓞 K) ∉ w.asIdeal := fun w ⟨P, o, hP⟩ h => hUd.ne P hP ((hov o).1 h)
  have hqP : ∀ w ∈ Q, (l : 𝓞 K) ∈ w.asIdeal → 2 ≤ Ideal.absNorm w.asIdeal ∧ l ^ k ≤ Ideal.absNorm w.asIdeal :=
    fun w hw h => by
      obtain ⟨P, o⟩ := exists_prime_over_place₂ w
      rw [← S1.residueCard_eq_absNorm₁₀ o]
      exact hl P o.1 ((hov o).1 h)
  have hqT : ∀ w ∈ Q, (l : 𝓞 K) ∉ w.asIdeal → isU w → l ^ (k + 2) ∣ Ideal.absNorm w.asIdeal - 1 :=
    fun w hw h hu => by
      obtain ⟨P, o, hPU⟩ := hu
      have h2 := (pow_dvd_residueCard_sub_one (N := k + 2) (by omega) inferInstance o.1 (hUd.ne P hPU) (hUi P hPU).2).1
      have h3 : _root_.TameTaylorWilesSystems.residueFieldCard₃ K P = Ideal.absNorm w.asIdeal := S1.residueCard_eq_absNorm₁₀ o
      rwa [h3] at h2
  obtain ⟨d, hd⟩ := fam_ex hLT hLP ι hk hm Q isU hqP hqT
  have hA1 : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q (IwahoriOrCongruenceLevel 2 m isU) (fun _ _ => (1 : Ql l)) := admissible_iwahoriOrCongruenceLevel_one hq.gd hq.apart
  have hAs := fun s => admissible_iwahoriOrCongruenceLevel_family ι hm hUl d hd hq.gd hq.apart s
  have hnU₀ : ¬ isU w₀ := fun h => hUl w₀ h hl₁
  have hsm : Small (Ol l) 𝒢.Δ (𝒢.D.levelAtPlaces Q (IwahoriOrCongruenceLevel 2 m isU)) := small_level_of_torsionFree 𝒢 Q _ hq.gd (fun w _ => isOpen_JD w) hw₀
    fun g hg k hk e => h₃ g (principalCongruenceSubgroupGL_le m₃ (SymplecticTransfer.principalCongruenceSubgroupGL_anti (by omega) (JD_eq_principalCongruenceSubgroup hnU₀ ▸ hg))) k hk e
  have hv0 := inf_levelForms_ne_bot_of_fixed_of_spherical 𝒢 𝒟.toUD0 hg₀ hx₀ hq (IwahoriOrCongruenceLevel 2 m isU) hA1 (fun w hw => by
    by_cases hu : isU w
    · obtain ⟨P, o, hPU⟩ := hu
      have hu' : isU w := ⟨P, o, hPU⟩
      rw [JD_eq_Iw_of_isU hu']
      obtain ⟨hP, y, h0, hy⟩ := (hUi P hPU).1
      have e := S1.place_eq_of_over o hP
      subst e
      exact ⟨y, h0, fun g hg => hy g (iwahoriSubgroup_le_iwahoriSubgroup hg)⟩
    · rw [JD_eq_principalCongruenceSubgroup hu]
      have hle : m₄ w ≤ m := by
        have : m₄ w ≤ Q.sup m₄ := Finset.le_sup hw
        omega
      exact ⟨y₄ w, hy₀ w, fun g hg => hy₄ w g (SymplecticTransfer.principalCongruenceSubgroupGL_anti hle hg)⟩)
    (fun P hP h => hout P hP (fun h' => h (.inl (.inl h'))) (fun h' => h (.inl (.inr h'))) fun h' => h (.inr ⟨hP, h'⟩))
  have hdeep : ∀ u ∈ 𝒢.D.levelAtPlaces Q (IwahoriOrCongruenceLevel 2 m isU), (∀ i j, ‖(𝒟.ξ u - 1) i j‖ ≤ ‖(l : Ql l)‖ ^ k) ∧
      ∀ i j, ‖(𝒟'.ξ u - 1) i j‖ ≤ ‖(l : Ql l)‖ ^ k := by
    intro u hu''
    obtain ⟨huU, hQu⟩ := (UnitaryFormTowers.mem_levelAtPlaces _ _ _ _).1 hu''
    have key : ∀ m', m' ≤ m → ∀ w : TameTaylorWilesSystems.Pl K, (l : 𝓞 K) ∈ w.asIdeal →
        ∃ w', ¬ Apart (PolarisedDeformation.kp K) w w' ∧ 𝒢.D.p w' u ∈ PrincipalCongruenceSubgroup₅ w' 2 m' := fun m' hm' w hw => by
      obtain ⟨P, o⟩ := exists_prime_over_place₂ w
      have hlP := (hov o).1 hw
      obtain ⟨w', hw', P', o', hs⟩ := hq.cov P (.inr ⟨o.1, hlP⟩)
      have hl' : (l : 𝓞 K) ∈ w'.asIdeal := (hov o').2 ((UnitaryFormTowers.same_nat hs l).2 hlP)
      exact ⟨w', fun ha => ha P P' o o' (UnitaryFormTowers.same_symm hs),
        principalCongruenceSubgroupGL_le m' (SymplecticTransfer.principalCongruenceSubgroupGL_anti hm' (JD_eq_principalCongruenceSubgroup (fun h => hUl w' h hl') ▸ hQu w' hw'))⟩
    exact ⟨h₁ u huU (key m₁ (by omega)), h₂ u huU (key m₂ (by omega))⟩
  have hsum : ∀ w ∈ Q, ∀ g ∈ IwahoriOrCongruenceLevel 2 m isU w, ‖∑ s, (d w).c s * (d w).η s g - 1‖ ≤ ‖(l : Ql l)‖ ^ k :=
    fun w hw g hg => norm_sum_family_sub_one_le ι hUl (hd w hw) g hg
  have hint : ∀ w ∈ Q, (l : 𝓞 K) ∉ w.asIdeal → ∀ s, ∀ g ∈ IwahoriOrCongruenceLevel 2 m isU w, (d w).η s g ∈ Ol l :=
    fun w hw hl s g hg => family_mem_integers ι (hd w hw) hl s g hg
  have : ∀ w, Nonempty (Fin (d w).N) := fun w => ⟨⟨0, (d w).pos⟩⟩
  obtain ⟨X₀, D, hD, hDc, hmem, hnear⟩ := hC l 2 k K ι 𝒢 a a 𝒟 𝒟' Q (IwahoriOrCongruenceLevel 2 m isU) (fun w => Fin (d w).N)
    (fun w => (d w).η) (fun w => (d w).c) hn0 hfd h1 hρ hA1 hAs hint hsm hsum hdeep x₀ hv0
  have hN := hE l 2 k K X₀ D (DgV l Q (IwahoriOrCongruenceLevel 2 m isU)) (𝒟.r x₀) (fun p => 𝒟'.r p.1.1)
    (fun p v => toO ((d v.1.1).η (p.1.2 v.1.1) v.2)) hn0 hD hDc (𝒟.cont x₀) (fun p => 𝒟'.cont _) hnear
  have hatt0 : AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf 2) (𝒟.r x₀) := hx₀ ▸ 𝒟.att x₀ hg₀
  have hcp := (((hAt l 2 K ι π (AutomorphyLifting.E.hf 2) r).2 hn0 hr.conjSelfDual₂.1 hatt).2.2.2.1 _ hatt0).1
  obtain ⟨w₁, hw₁, P', o', hsame⟩ := hq.cov P₀ (.inl (.inl hP₀U))
  have hP'U : P' ∈ U := by
    obtain ⟨g, hg, e⟩ := hsame
    have := hUd.inv P₀ hP₀U g⁻¹ (inv_mem hg)
    rw [e, inv_smul_smul] at this
    exact this
  have hU₁ : isU w₁ := ⟨P', o', hP'U⟩
  have hl₁' : (l : 𝓞 K) ∉ w₁.asIdeal := hUl w₁ hU₁
  obtain ⟨t, ht, hloc⟩ := hLD l 2 K ι w₁ P' P₀ hn0 hfd o' hsame (hUd.spl P₀ hP₀U) (hUd.ne P₀ hP₀U)
  let v₁ : {w : TameTaylorWilesSystems.Pl K // w ∈ Q ∧ (l : 𝓞 K) ∉ w.asIdeal} := ⟨w₁, hw₁, hl₁'⟩
  have htJ : ∀ g ∈ Ine P₀ ⊓ Gal K, ∀ i, t g i ∈ IwahoriOrCongruenceLevel 2 m isU w₁ := fun g hg i => by
    rw [JD_eq_Iw_of_isU hU₁]; exact ht g hg i
  let e : G → Fin 2 → Option (DgV l Q (IwahoriOrCongruenceLevel 2 m isU)) := fun g i =>
    if hg : g ∈ Ine P₀ ⊓ Gal K then some ⟨v₁, ⟨t g i, htJ g hg i⟩⟩ else none
  let z : X₀ → DgV l Q (IwahoriOrCongruenceLevel 2 m isU) → Ol l := fun p v => toO ((d v.1.1).η (p.1.2 v.1.1) v.2)
  have hN' : ∀ Qp : MvPolynomial ((Gal K × ℕ) ⊕ DgV l Q (IwahoriOrCongruenceLevel 2 m isU)) (Ol l),
      (∀ j : X₀, MvPolynomial.eval (Sum.elim (fun v : Gal K × ℕ => (𝒟'.r j.1.1 v.1).val.charpoly.coeff v.2) (z j)) Qp = 0) →
      (l : Ol l) ^ k ∣ MvPolynomial.eval (Sum.elim (fun v : Gal K × ℕ => (r v.1).val.charpoly.coeff v.2) fun _ => 1) Qp := by
    intro Qp hQp
    have e : (Sum.elim (fun v : Gal K × ℕ => (r v.1).val.charpoly.coeff v.2) fun _ : DgV l Q (IwahoriOrCongruenceLevel 2 m isU) => (1 : Ol l)) =
        Sum.elim (fun v : Gal K × ℕ => (𝒟.r x₀ v.1).val.charpoly.coeff v.2) fun _ : DgV l Q (IwahoriOrCongruenceLevel 2 m isU) => 1 := by
      funext v
      rcases v with v | v
      · simp only [Sum.elim_inl]
        rw [IntegralTraceDeterminant.charpoly_eq_of_generic_charpoly_eq r (𝒟.r x₀) v.1 (hcp v.1 v.1.2)]
      · simp only [Sum.elim_inr]
    rw [e]
    exact hN Qp hQp
  refine ⟨X₀, inferInstance, fun p => 𝒟'.r p.1.1, fun p g i => (e g i).elim 1 (z p), fun p => 𝒟'.cont _,
    hNT l K _ X₀ r (fun p => 𝒟'.r p.1.1) z k e hN', ?_⟩
  intro p hi g hg
  have hg' := 𝒟'.up _ hi
  have hm' := 𝒟'.mem _ hg'
  have hatt' := 𝒟'.att _ hg'
  have hcmp := (hGAL l 2 K ι (𝒟'.π p.1.1) hn0 hfd hm'.conjSelfDual₂ ⟨a, hm'.wt⟩).2 (𝒟'.r p.1.1) hatt'
    (IntegralTraceDeterminant.semisimple_of_irreducible₄ hi)
  obtain ⟨zv, h0, hz⟩ := (hO l 2 K ι 𝒢 _ 𝒟'.toUD0 Q (IwahoriOrCongruenceLevel 2 m isU) _ p.1.1 w₁ hg' (hAs p.1.2)
    (hmem p.1 p.2)).2 hw₁ (isCompact_JD w₁)
  obtain ⟨χ, hχ, he⟩ := (hd w₁ hw₁).2.1 hl₁' hU₁
  have hcp' := hloc (𝒟'.π p.1.1) (𝒟'.r p.1.1) (fun i y => ι (χ (p.1.2 w₁) i y)) hm'.conjSelfDual₂.1 hm'.conjSelfDual₂ hcmp (𝒟'.cont _)
    (fun i => S1.tame_map ι ((hχ (p.1.2 w₁)).1 i)) (fun i i' hii => by
      obtain ⟨y, hy1, hy2⟩ := (hχ (p.1.2 w₁)).2.2 i i' hii
      exact ⟨y, hy1, fun e => hy2 (ι.injective e)⟩)
    (iso_ne h0 fun g hg => by rw [hz g (JD_eq_Iw_of_isU hU₁ ▸ hg), he (p.1.2 w₁), S1.map_blockCharacter₂]) g hg
  have hint' : ∀ i, chB w₁ (fun i : Fin 2 => i.val) (χ (p.1.2 w₁)) (t g i) ∈ Ol l := fun i => by
    rw [← he (p.1.2 w₁)]; exact hint w₁ hw₁ hl₁' _ _ (htJ g hg i)
  have hζ : ∀ i, (e g i).elim 1 (z p) = toO (chB w₁ (fun i : Fin 2 => i.val) (χ (p.1.2 w₁)) (t g i)) := by
    intro i
    simp only [e, dif_pos hg, Option.elim, z, v₁]
    rw [he (p.1.2 w₁)]
  beta_reduce
  rw [hζ 0, hζ 1]
  apply IntegralTraceDeterminant.td ι
  rw [IntegralTraceDeterminant.coe_toIntegers₂ (hint' 0), IntegralTraceDeterminant.coe_toIntegers₂ (hint' 1), S1.map_blockCharacter₂, S1.map_blockCharacter₂, ← IntegralTraceDeterminant.gen_val, hcp',
    Fin.prod_univ_two]

end DeRhamReciprocity.F.IwahoriDiamondInterpolation
end
end
section

open scoped Classical

noncomputable section
namespace DeRhamReciprocity.F.IwahoriDiamondInterpolation
open _root_.TameTaylorWilesSystems hiding Aut

theorem iwahoriPrincipalSeriesGram_of_inputs (hU1 : DeRhamReciprocity.W.UnitaryDatumOneExists) (hAN : DeRhamReciprocity.W.AbsNear) (hSD : TameTaylorWilesSystems.TaylorWilesLevels.SplitDense) (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange)
    (hLT : DeRhamReciprocity.W.RegularTameCharacterCombination) (hLP : DeRhamReciprocity.W.LocalCharacterCombination) (hO : AutomorphyLifting.E.T.Out0) (hFl : PolarisedDeformation.K.Fl) (hLo : PolarisedDeformation.K.Lo) (hAt : AutomorphyLifting.E.At)
    (hW1 : SphericalHeckeEigenvalues₂.PrincipalSeriesOfType) (hKc : SphericalHeckeEigenvalues₂.CongruenceSubgroupTorsionFree) (hG : BaseChangeAndInduction.Glob) (hLD : InertiaDiamondAtConjugatePrime) (hGAL : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) : IwahoriPrincipalSeriesGram :=
  iwahoriPrincipalSeriesGram_of (iwahoriDiamondOfRankTwo_holds (rankTwoDiamondInterpolation_of hU1 (DiamondVariableCongruence.diamondCongruencePairs_holds hAN hSD hFm) denseExtensionWithVariables_holds₂ hLT hLP hO hFl hLo hAt
    hW1 hKc hG hLD hGAL nearTr_holds) decompositionFixesRootsOfUnity_holds (iwahoriLevelConjugatePlaces_of hG)) traceGramDetVanishes_holds

end DeRhamReciprocity.F.IwahoriDiamondInterpolation

end
end
section

open scoped Matrix NumberField Classical
open IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL WeilDeligneTheory BaseChangeAndInduction
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (IsUnlinkedSegmentProduct Sm Ex str)

noncomputable section
namespace DeRhamReciprocity.F.IwahoriDiamondInterpolation.PrincipalSeriesDistinctCharacters
open TameTaylorWilesSystems.SphericalHeckeEigenvalues₂

theorem principalSeries_of_distinct_on_units (hS : AutomorphicTensorProduct.UnitaryCuspSmallCentres) {K : Fld} [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) (hn : 0 < n)
    (hu : π.Unitary) {P : Ideal Zb} (hP : P.IsMaximal) (ξ : Fin n → Chr (PolarisedDeformation.pt K P hP))
    (hc : ∀ i, Continuous (ξ i))
    (hs : supp (PolarisedDeformation.clP π P hP) = Finset.univ.val.map fun i => ch (ξ i))
    (hr : ∀ i j, i ≠ j → ∃ u : (PolarisedDeformation.pt K P hP).Kˣ, ‖(u : (PolarisedDeformation.pt K P hP).K)‖ = 1 ∧ (ξ i u : ℂ) ≠ ξ j u) :
    PolarisedDeformation.IsUnlinkedPrincipalSeries π P ((Finset.univ.val.map ξ).map fun χ g => WeilDeligneTheory.chQ _ χ g) := by
  obtain ⟨M, hM, sm⟩ := hS K (AutomorphicTensorProduct.cf π hn) (PolarisedDeformation.pt K P hP).v hu
  have ht := small_exponent_of_ramified_ratios (x := ptV K (PolarisedDeformation.pt K P hP).v) (n := n) hM sm ξ hc hs hr
  refine ⟨hP, Finset.univ.val.map ξ, by rw [hs, Multiset.map_map]; rfl, fun χ hχ => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hχ
    obtain ⟨t, h1, h2⟩ := ht i
    exact ⟨hc i, t, by simpa using h1, fun a => by
      rw [AutomorphicTensorProduct.norm_nu, Complex.ofReal_re]
      exact h2 a⟩
  · rw [Multiset.rel_map_right]
    exact Multiset.rel_refl_of_refl_on fun _ _ _ _ => rfl

open TameTaylorWilesSystems hiding Aut
variable {K : Fld} [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {n : ℕ}

def dd (u : (Fv v)ˣ) (i : Fin n) : Fin n → (Fv v)ˣ := Pi.mulSingle i u

def dg (u : (Fv v)ˣ) (i : Fin n) : Gv v n :=
  ⟨Matrix.diagonal fun j => (dd u i j : Fv v), Matrix.diagonal fun j => ((dd u i j)⁻¹ : (Fv v)ˣ),
    by simp [Matrix.diagonal_mul_diagonal], by simp [Matrix.diagonal_mul_diagonal]⟩

theorem diagUnit_val (u : (Fv v)ˣ) (i a b : Fin n) :
    (dg u i).val a b = if a = b then (dd u i a : Fv v) else 0 := by
  simp [dg, Matrix.diagonal_apply]

theorem diagonalUnit_inv_apply (u : (Fv v)ˣ) (i a b : Fin n) :
    (dg u i)⁻¹.val a b = if a = b then (((dd u i a)⁻¹ : (Fv v)ˣ) : Fv v) else 0 := by
  simp [dg, Matrix.diagonal_apply]

theorem valuation_diagEntry_eq_one {u : (Fv v)ˣ} (hu : Valued.v (u : Fv v) = 1) (i j : Fin n) :
    Valued.v (dd u i j : Fv v) = 1 ∧ Valued.v (((dd u i j)⁻¹ : (Fv v)ˣ) : Fv v) = 1 := by
  by_cases h : j = i
  · subst h; simp [dd, hu]
  · simp [dd, Pi.mulSingle_eq_of_ne h]

theorem diagUnit_mem_iwahori {u : (Fv v)ˣ} (hu : Valued.v (u : Fv v) = 1) (i : Fin n) : dg u i ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v n := by
  refine Subgroup.subset_closure ⟨fun a b => ⟨?_, ?_⟩, fun a b hab => ?_⟩
  · rw [diagUnit_val]; split_ifs
    · exact (valuation_diagEntry_eq_one hu i a).1.le
    · simp
  · rw [diagonalUnit_inv_apply]; split_ifs
    · exact (valuation_diagEntry_eq_one hu i a).2.le
    · simp
  · have hne : a ≠ b := fun e => by subst e; exact lt_irrefl _ hab
    rw [diagUnit_val, if_neg hne]; simp

theorem borelChar_diagUnit {χ : Fin n → Fv v → ℂ} (hχ : ∀ j, TameTaylorWilesSystems.IsTameChar v (χ j)) (u : (Fv v)ˣ) (i : Fin n) :
    TameTaylorWilesSystems.chB v (fun j : Fin n => j.val) χ (dg u i) = χ i u := by
  unfold TameTaylorWilesSystems.chB
  simp_rw [TameTaylorWilesSystems.P1.blockDet_val_eq_diag, diagUnit_val, if_true]
  rw [Finset.prod_eq_single i (fun j _ hj => by simp only [dd]; rw [Pi.mulSingle_eq_of_ne hj]; exact (hχ j).1)
    (fun h => absurd (Finset.mem_univ i) h)]
  simp [dd]

end DeRhamReciprocity.F.IwahoriDiamondInterpolation.PrincipalSeriesDistinctCharacters
end
end
section

open scoped Matrix NumberField Classical
open IsDedekindDomain Polynomial
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.IwahoriDiamondInterpolation.SplitPlaceInertiaDiamond

theorem core (hS : AutomorphicTensorProduct.UnitaryCuspSmallCentres) (hG : BaseChangeAndInduction.Glob) : InertiaDiamondAtSplitPlace := by
  intro l n _ K _ ι w P hn hO hSpl hl
  obtain ⟨hP, hund⟩ := hO
  have hv : (PolarisedDeformation.pt K P hP).v = w := IsDedekindDomain.HeightOneSpectrum.ext hund
  subst hv
  have hW := WeilDeligneTheory.weil
  have hR := WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil
  have hII : ∀ g ∈ Ine P ⊓ Gal K, g ∈ (PolarisedDeformation.pt K P hP).W := fun g hg => (hW.le (PolarisedDeformation.pt K P hP)).1 hg
  have hval : ∀ g (hg : g ∈ Ine P ⊓ Gal K),
      Valued.v ((WeilDeligneTheory.weilReciprocityMap (PolarisedDeformation.pt K P hP) ⟨g, hII g hg⟩ : (PolarisedDeformation.pt K P hP).Kˣ) : (PolarisedDeformation.pt K P hP).K) = 1 := by
    intro g hg
    rw [hR.val, (hW.ker (PolarisedDeformation.pt K P hP) g (hII g hg)).1.2 hg]
    rfl
  refine ⟨fun g i => if h : g ∈ (PolarisedDeformation.pt K P hP).W then PrincipalSeriesDistinctCharacters.dg (WeilDeligneTheory.weilReciprocityMap (PolarisedDeformation.pt K P hP) ⟨g, h⟩) i else 1,
    fun g hg i => ?_, ?_⟩
  · simp only [dif_pos (hII g hg)]
    exact PrincipalSeriesDistinctCharacters.diagUnit_mem_iwahori (hval g hg) i
  intro π R χ hu hC hχ hreg hI g hg
  have hg' := (hG K n π (PolarisedDeformation.pt K P hP).v hn).1
  obtain ⟨ϖ, hϖ⟩ := TameTaylorWilesSystems.IntegralEigenvalues₂.exists_unif (PolarisedDeformation.pt K P hP).v
  obtain ⟨y, hy, y0, u, hu'⟩ := TameTaylorWilesSystems.P1.fs_reg (PolarisedDeformation.pt K P hP) n (π.loc (PolarisedDeformation.pt K P hP).v) χ ϖ hg' hχ hϖ hreg hI
  obtain ⟨ξ, hc, hs, hξ, -⟩ := TameTaylorWilesSystems.jac (PolarisedDeformation.pt K P hP) n (π.loc (PolarisedDeformation.pt K P hP).v) χ ϖ u hg' hχ hϖ y hy y0 hu'
  have nm1 : ∀ t : (PolarisedDeformation.pt K P hP).Kˣ, Valued.v (t : (PolarisedDeformation.pt K P hP).K) = 1 →
      ‖(t : (PolarisedDeformation.pt K P hP).K)‖ = 1 := fun t h => by
    have := SymplecticTransfer.norm_of_val (PolarisedDeformation.pt K P hP).v (x := (t : (PolarisedDeformation.pt K P hP).K)) (k := 0) (by rw [h]; rfl)
    simpa using this
  have hr : ∀ i j, i ≠ j → ∃ u : (PolarisedDeformation.pt K P hP).Kˣ, ‖(u : (PolarisedDeformation.pt K P hP).K)‖ = 1 ∧ (ξ i u : ℂ) ≠ ξ j u := by
    intro i j ne
    obtain ⟨c, hc1, hc2⟩ := hreg i j ne
    let c' : (PolarisedDeformation.pt K P hP).K := c
    have h1 : Valued.v c' = 1 := hc1
    have c0 : c' ≠ 0 := fun h => by rw [h, map_zero] at h1; exact zero_ne_one h1
    have hc3 : Valued.v ((Units.mk0 c' c0 : (PolarisedDeformation.pt K P hP).Kˣ) : (PolarisedDeformation.pt K P hP).K) = 1 := h1
    refine ⟨Units.mk0 c' c0, nm1 _ hc3, ?_⟩
    rw [hξ i _ hc3, hξ j _ hc3]; exact hc2
  have hPS := PrincipalSeriesDistinctCharacters.principalSeries_of_distinct_on_units hS π hn hu hP ξ hc hs hr
  obtain ⟨χ', Y, hmap, hd⟩ := ((hC.2 P hP hl).2 hSpl).1 _ hPS
  have e2 : (gen R g).val.charpoly.map (ι : Ql l →+* ℂ) = (Matrix.diagonal fun j => χ' j g).charpoly := by
    rw [← hd g hg, show (Y * gen R g * Y⁻¹).val.map ι = (Y * gen R g * Y⁻¹).val.map (ι : Ql l →+* ℂ) from rfl,
      Matrix.charpoly_map, Units.val_mul, Units.val_mul, Matrix.charpoly_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
  have e3 : (Finset.univ.val.map fun i => X - C (χ' i g)) =
      ((Finset.univ.val.map χ').map fun c : G → ℂ => X - C (c g)) := by rw [Multiset.map_map]; rfl
  rw [e2, Matrix.charpoly_diagonal, Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod, e3, hmap,
    Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun i _ => ?_
  have h5 := PrincipalSeriesDistinctCharacters.borelChar_diagUnit (K := K) (v := (PolarisedDeformation.pt K P hP).v) hχ (WeilDeligneTheory.weilReciprocityMap (PolarisedDeformation.pt K P hP) ⟨g, hII g hg⟩) i
  refine congrArg (fun z => X - C z) ?_
  simp only [WeilDeligneTheory.chQ, WeilDeligneTheory.subgroupExtendByZero₃, dif_pos (hII g hg)]
  exact (hξ i _ (hval g hg)).trans h5.symm

end DeRhamReciprocity.F.IwahoriDiamondInterpolation.SplitPlaceInertiaDiamond
end
end
section

namespace DeRhamReciprocity.F.IwahoriDiamondInterpolation

theorem inertiaDiamondOfGlobalisation_holds : InertiaDiamondOfGlobalisation := fun hS hG => SplitPlaceInertiaDiamond.core hS hG

theorem inertiaDiamondAtConjugatePrime_of : InertiaDiamondAtSplitPlace → InertiaDiamondAtConjugatePrime := InertiaDiamondElements.core

theorem inertiaDiamondAtConjugatePrime_holds : AutomorphicTensorProduct.UnitaryCuspSmallCentres → BaseChangeAndInduction.Glob → InertiaDiamondAtConjugatePrime := fun hS hG => InertiaDiamondElements.core (inertiaDiamondOfGlobalisation_holds hS hG)

end DeRhamReciprocity.F.IwahoriDiamondInterpolation
end
section

namespace DeRhamReciprocity.F.IwahoriLevelAssembly
open AutomorphicTensorProduct.TensorProductFromCohomology

theorem iwahoriDiamondInterpolationLaw_of (h : IwahoriDiamondInterpolation.RankTwoDiamondInterpolation) : IwahoriDiamondInterpolation.IwahoriDiamondInterpolationLaw :=
  IwahoriDiamondInterpolation.iwahoriDiamondOfRankTwo_holds h IwahoriDiamondInterpolation.decompositionFixesRootsOfUnity_holds (IwahoriDiamondInterpolation.iwahoriLevelConjugatePlaces_of global_property_holds)

theorem iwahoriUnipotentBigImage_of (h : IwahoriDiamondInterpolation.RankTwoDiamondInterpolation) : CurveTowerCMGalois.IwahoriUnipotentBigImage :=
  IwahoriBaseChangeGram.iwahoriUnipotentBigImage_holds attachedRepInput_holds kUp kFl frattini_avoidFieldKeepsJointImage_holds IwahoriDiamondInterpolation.traceGramDetVanishes_holds IwahoriBaseChangeGram.existsTraceGramWitness_holds
    (IwahoriDiamondInterpolation.iwahoriPrincipalSeriesGram_of (iwahoriDiamondInterpolationLaw_of h) IwahoriDiamondInterpolation.traceGramDetVanishes_holds)

end DeRhamReciprocity.F.IwahoriLevelAssembly

end
section

namespace DeRhamReciprocity.F.IwahoriLevelFromLocal
open AutomorphicTensorProduct.TensorProductFromCohomology

theorem rankTwoDiamondInterpolation_of_loc (h : IwahoriDiamondInterpolation.InertiaDiamondAtConjugatePrime) : IwahoriDiamondInterpolation.RankTwoDiamondInterpolation :=
  IwahoriDiamondInterpolation.rankTwoDiamondInterpolation_of
    (W.unitaryDatumOneExists_of gal0E UnitaryTraceFormula.Top.in1 UnitaryTraceFormula.seed' UnitaryTraceFormula.Top.up UnitaryTraceFormula.Top.down UnitaryTraceFormula.Top.upIrr UnitaryTraceFormula.Top.galDall)
    (IwahoriDiamondInterpolation.DiamondVariableCongruence.diamondCongruencePairs_holds W.absNear_holds _root_.TameTaylorWilesSystems.TaylorWilesLevels.splitDense _root_.TameTaylorWilesSystems.T.formsFreeBaseChange_holds) IwahoriDiamondInterpolation.denseExtensionWithVariables_holds₂
    (W.loct_holds W.four_holds) (W.locp_holds W.four_holds) AutomorphyLifting.E.T.out0_holds kFl kLo attachedRepInput_holds
    (_root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.principalSeriesOfType_of_segG_glob unitaryCuspSmallCentres_holds global_property_holds) _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.congruenceSubgroupTorsionFree_holds global_property_holds h gal0E IwahoriDiamondInterpolation.nearTr_holds

theorem iwahoriUnipotentBigImage_of_loc (h : IwahoriDiamondInterpolation.InertiaDiamondAtConjugatePrime) : CurveTowerCMGalois.IwahoriUnipotentBigImage := IwahoriLevelAssembly.iwahoriUnipotentBigImage_of (rankTwoDiamondInterpolation_of_loc h)

end DeRhamReciprocity.F.IwahoriLevelFromLocal

end
section

namespace DeRhamReciprocity.F.IwahoriLevelConclusion
open AutomorphicTensorProduct.TensorProductFromCohomology

theorem iwahoriUnipotentBigImage_holds : CurveTowerCMGalois.IwahoriUnipotentBigImage := IwahoriLevelFromLocal.iwahoriUnipotentBigImage_of_loc (IwahoriDiamondInterpolation.inertiaDiamondAtConjugatePrime_holds unitaryCuspSmallCentres_holds global_property_holds)

end DeRhamReciprocity.F.IwahoriLevelConclusion

end
