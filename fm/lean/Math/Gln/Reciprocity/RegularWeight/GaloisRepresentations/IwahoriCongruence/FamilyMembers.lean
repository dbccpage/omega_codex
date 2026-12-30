import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.OperatorsCommute
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.TwistInvariance
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FrobeniusElements
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.IwahoriFamilyMembers
open EichlerShimuraIwahori.IwahoriPolynomialFrobeniusNilpotent EichlerShimuraIwahori.FrobeniusTraceCongruence₂
open EichlerShimuraIwahori.FrobeniusTraceCongruence (split_ne)

variable {k : Fld} [NumberField k] {p : ℕ} [Fact p.Prime] {n : ℕ}

def FrobeniusNilpotentInertiaUnipotent (k : Fld) (P : Ideal Zb) (q N : ℕ) (σ : Rep N (Ol p)) (b : ℕ → Ol p) : Prop :=
  (∀ φ, IsFrob k P φ → IsNilpotent (aeval (σ φ⁻¹).val ((iwahoriHeckePolynomial (Ol p) N q).map (MvPolynomial.eval b)))) ∧
  ∀ s ∈ Ine P ⊓ Gal k, IsNilpotent (aeval (σ s).val ((X - 1 : Polynomial (MvPolynomial ℕ (Ol p))).map (MvPolynomial.eval b)))

theorem aeval_one (A : Matrix (Fin n) (Fin n) (Ol p)) (b : ℕ → Ol p) :
    aeval A ((X - 1 : Polynomial (MvPolynomial ℕ (Ol p))).map (MvPolynomial.eval b)) = A - 1 := by
  simp

theorem iwahoriCongruence_iff_nilpotent_unipotent (ι : Ql p ≃+* ℂ) (P : Ideal Zb) (w : Pl k) {N : ℕ} (α : Fin N → ℂ) (hα : ∀ i, α i ≠ 0)
    (σ : Rep N (Ol p)) (b : ℕ → Ol p) (hb : ∀ i ≤ N, ι (b i) = refinementEigenvalue w α (fundamentalCoweight N i)) :
    IwN ι k P σ (NormalizedHeckePolynomial N w (ms α)) ↔ FrobeniusNilpotentInertiaUnipotent k P (Ideal.absNorm w.asIdeal) N σ b := by
  unfold IwN FrobeniusNilpotentInertiaUnipotent
  refine and_congr (forall₂_congr fun φ _ => nilp_frob ι w α hα b hb _) (forall₂_congr fun s _ => ?_)
  rw [aeval_one, ← nilp_map, map_sub, map_one]
  rfl

theorem member [IsCMField k] (I : SpectralInputs) (hU : Up) (hG : WeakGaloisRepresentationsOfCuspForms) (ι : Ql p ≃+* ℂ) (hB : IsLargeCMField k (n + 1)) {E₀ : Fld}
    {l : AlgebraicWeight₂ (A0 k n)} (D : DefiniteUnitaryForms₂ l) {S₁ : Finset (Pl k)} (hSp : ∀ x ∈ ovP k p, x ∈ S₁) {w w₀ : Pl k} (v : UnitarySimilitudeShimura.Over k w)
    (hcw : cP w ≠ w) (h0c : cP w₀ ≠ w₀) (hE : IwahoriRelationSupercuspidal ι E₀ l.a v w₀) {Y' : Submodule ℂ D.M.Y}
    {lam' : Pl k → Multiset ℂ} {α' : Fin (n + 1) → ℂ} {u' : ℕ → Ol p} (i1 : IsIrreducibleSubrepresentation D.M Y') (i2 : IsSphericalAtInertPlaces D.q D.M Y')
    (sc : ∃ ρ, IsSplitLocalComponent D.q D.M Y' w₀ ρ ∧ AutomorphicRepresentationsGL.SC ρ) (off : D.Off Y' (S₁ : Set (Pl k)) lam')
    (hloc : ∃ ρ', IsSplitLocalComponent D.q D.M Y' w ρ' ∧ HasIwahoriEigenvector ρ' α') (hu : ∀ i ≤ n + 1, ι (u' i) = refinementEigenvalue w α' (fundamentalCoweight (n + 1) i)) :
    ∃ σ : Rep (n + 1) (Ol p), IsRep (Gal k) σ ∧ FrobeniusNilpotentInertiaUnipotent k v.P (Ideal.absNorm w.asIdeal) (n + 1) σ (trunc n u') ∧
      ∀ (u : Pl k) (v' : UnitarySimilitudeShimura.Over k u), u ∉ S₁ → UnitarySimilitudeShimura.SplitE E₀ u → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P σ (NormalizedHeckePolynomial (n + 1) u (lam' u)) := by
  obtain ⟨ρ₀, a₀, s₀⟩ := sc
  obtain ⟨Pi, hc', hs, hl⟩ := (hU k n hB l D Y' i1 i2).2 ⟨w₀, ρ₀, h0c, a₀, s₀⟩
  have rc : Pi.IsRegularAlgebraicConjSelfDual := ⟨⟨_, hc'.2.2⟩, hc'.2.1⟩
  obtain ⟨σ, h1, h2, -, h4⟩ := hG k p ι (n + 1) Pi (Nat.succ_pos n) rc
  have sat : ∀ u, u ∉ S₁ → cP u ≠ u → (Pi.loc u).Sph ∧ AutomorphicTensorProduct.sat (Pi.loc u) = lam' u := fun u hu hc' => by
    obtain ⟨ρ, a, b, e⟩ := off u (fun q => hu (Finset.mem_coe.1 q)) hc'
    obtain ⟨s', e'⟩ := AttachedGaloisRepresentation.sat_eq I a.1 (AttachedGaloisRepresentation.uniq I D i1 hc' a (hl u hc')) b
    exact ⟨s', e'.trans e⟩
  have sc0 : AutomorphicRepresentationsGL.SC (Pi.loc w₀) := AttachedGaloisRepresentation.sc_tr s₀ (AttachedGaloisRepresentation.uniq I D i1 h0c a₀ (hl w₀ h0c)) (hl w₀ h0c).1
  obtain ⟨ρ', lρ', iρ'⟩ := hloc
  have iw : HasIwahoriEigenvector (Pi.loc w) α' := EichlerShimuraIwahori.IwahoriEigenvalueRecursion.hasIwahoriEigenvector_of_iso (AttachedGaloisRepresentation.uniq I D i1 hcw lρ' (hl w hcw)) iρ'
  have ats : AtS ι E₀ (ovP k p ∪ {u | ¬ (Pi.loc u).Sph}) (fun u => AutomorphicTensorProduct.sat (Pi.loc u)) σ := by
    refine ⟨h1, h2, fun u v' hu _ => h4 u v' (fun q => hu (.inl q)) (by_contra fun q => hu (.inr q))⟩
  have es := hE Pi σ α' hc' hs sc0 iw ats
  have hb : ∀ i ≤ n + 1, ι (trunc n u' i) = refinementEigenvalue w α' (fundamentalCoweight (n + 1) i) := fun i hi => by
    rw [trunc, if_pos (by omega)]
    exact hu i hi
  refine ⟨σ, h1, (iwahoriCongruence_iff_nilpotent_unipotent ι v.P w α' iρ'.1 σ _ hb).1 es, fun u v' hu hsu => ?_⟩
  obtain ⟨s', e⟩ := sat u hu (split_ne hsu)
  rw [← e]
  exact h4 u v' (fun q => hu (hSp u q)) s'

end EichlerShimuraIwahori.IwahoriFamilyMembers
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori

theorem limP : TracePolynomialIdentityLimit := AdicLimitPolynomial.limP

theorem iwahoriCongruenceImplication_holds : IwahoriCongruenceImplication := by
  intro I hU hG hFs hLim k _ _ p _ ι E₀ n l l' D D' Y S lam r w v w₀ ρ α hb hB hsp irr sph fS off ats hw hcw h0 lw sw
    hE
  have cc : ∀ x : Pl k, cP (cP x) = x := AutomorphyLiftingStatement.cPl_cPl
  have unr : UnitaryLift.Unr k := hB.1.1
  set B0 : Set (Pl k) := S ∪ ovP k p ∪ {w} with hB0'
  have fB0 : B0.Finite := (fS.union (AttachedGaloisRepresentation.finite_placesOver₄ (k := k) (p := p))).union (Set.finite_singleton w)
  have fA := fB0.union (fB0.image (conjPlace k))
  let S₁ : Finset (Pl k) := fA.toFinset
  have mS : ∀ x, x ∈ S₁ ↔ x ∈ B0 ∪ conjPlace k '' B0 := fun x => by simp only [S₁, Set.Finite.mem_toFinset]
  have cS : ∀ x ∈ S₁, cP x ∈ S₁ := fun x q₀ => by
    rcases (mS x).1 q₀ with q | ⟨y, q, rfl⟩
    · exact (mS _).2 (.inr ⟨x, q, rfl⟩)
    · refine (mS _).2 (.inl ?_)
      rw [show cP (conjPlace k y) = y from cc y]
      exact q
  have sub0 : ∀ x ∈ B0, x ∈ S₁ := fun x q => (mS x).2 (.inl q)
  have hSp : ∀ x ∈ ovP k p, x ∈ S₁ := fun x q => sub0 x (.inl (.inr q))
  have hS : ∀ x ∈ S, x ∈ S₁ := fun x q => sub0 x (.inl (.inl q))
  have hwS : w ∈ S₁ := sub0 w (.inr rfl)
  have off₁ : D.Off Y (S₁ : Set (Pl k)) lam := fun x hx hc => off x (fun q => hx (Finset.mem_coe.2 (hS x q))) hc
  obtain ⟨a, u, ha, hu, hm⟩ := hFs k p ι n l l' D D' Y S₁ lam w₀ w ρ α unr (fun x hx => ⟨hsp x hx, hSp x hx⟩) h0
    cS hwS hw hcw irr sph off₁ lw sw
  have hrS : ∀ (x : Pl k) (v' : UnitarySimilitudeShimura.Over k x), x ∉ S₁ → UnitarySimilitudeShimura.SplitE E₀ x → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P r (NormalizedHeckePolynomial (n + 1) x (lam x)) :=
    fun x v' hx hsx => ats.2.2 x v' (fun q => hx (hS x q)) hsx
  have L := hLim p (n + 1) k r (FrobeniusTraceCongruence₂.trunc n u) ats.1 (IwahoriFamilyMembers.FrobeniusNilpotentInertiaUnipotent k v.P (Ideal.absNorm w.asIdeal) (n + 1))
    fun m => by
    obtain ⟨J, fJ, Y', lam', b, α', u', h1, h2⟩ := hm m
    have hj := fun j => IwahoriFamilyMembers.member I hU hG ι hB D' hSp v hcw (hsp w₀ h0) hE (h1 j).1 (h1 j).2.1 (h1 j).2.2.1
      (h1 j).2.2.2.1 (h1 j).2.2.2.2.2.1 (h1 j).2.2.2.2.2.2
    choose σ q1 q2 q3 using hj
    exact ⟨J, fJ, σ, fun j => FrobeniusTraceCongruence₂.trunc n (u' j), FrobeniusTraceCongruence.SplitInverseFrobeniusElements k E₀ (S₁ : Set (Pl k)), FrobeniusTraceCongruence.splitInverseFrobeniusElements_subset,
      FrobeniusTraceCongruence.splitInverseFrobeniusElements_dense hb S₁.finite_toSet, fun j => ⟨q1 j, q2 j⟩,
      fun Q hQ => FrobeniusTraceCongruence₂.cong ι ha hrS (fun j => (h1 j).2.2.2.2.1) q3 h2 Q hQ⟩
  have hb' : ∀ i ≤ n + 1, ι (FrobeniusTraceCongruence₂.trunc n u i) = refinementEigenvalue w α (fundamentalCoweight (n + 1) i) := fun i hi => by
    rw [FrobeniusTraceCongruence₂.trunc, if_pos (by omega)]
    exact hu i hi
  rw [IwahoriFamilyMembers.iwahoriCongruence_iff_nilpotent_unipotent ι v.P w α sw.1 r _ hb']
  exact ⟨fun φ hφ => L.2 φ⁻¹ (inv_mem hφ.1) _ fun σ b _ hM => hM.1 φ hφ,
    fun s hs => L.2 s (Subgroup.mem_inf.1 hs).2 _ fun σ b _ hM => hM.2 s hs⟩

end EichlerShimuraIwahori
end
end
