import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.AdjointUnipotent
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.SymmetricPowerStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.SymmetricPowerTensor
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.AlgebraicCharacters.Statements
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.BiquadraticExtension
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.N
namespace TwistingCharacterTensor
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

variable {p : ℕ} [Fact p.Prime]

theorem chi_mul {M : Fld} {μ : RegularReciprocity.HTw p} {χ : G → (Ql p)ˣ} {k : RegularReciprocity.St.Kind}
    (h : RegularReciprocity.Geo k M μ (RegularReciprocity.chRep χ)) : ∀ a ∈ Gal M, ∀ b ∈ Gal M, χ (a * b) = χ a * χ b := by
  intro a ha b hb
  have h1 := h.rep.1 a ha b hb
  have h2 := congrArg (fun X : GL (Fin 1) (Ql p) => X.val 0 0) h1
  simp [RegularReciprocity.chRep, Matrix.mul_apply] at h2
  exact Units.ext h2

def psi (χ : G → (Ql p)ˣ) (c : G) (g : G) : (Ql p)ˣ := χ g * χ (c * g * c)

theorem tens_psi (M : Fld) (χ : G → (Ql p)ˣ) (c : G) (hc : c * c = 1) :
    RegularReciprocity.IsTens (Gal M) (RegularReciprocity.chRep χ) (RegularReciprocity.conjugateRep c (RegularReciprocity.chRep χ)) (RegularReciprocity.chRep (psi χ c) : DworkFamily.St.Rep p (1 * 1)) := by
  intro g _
  have hi : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  ext i j
  fin_cases i; fin_cases j
  simp [RegularReciprocity.chRep, RegularReciprocity.conjugateRep, psi, hi, Matrix.reindex_apply, Matrix.kroneckerMap_apply]

theorem exists_deRham_weights_psi (hod : RegularReciprocity.Hodge) (M : Fld) (hM : RegularReciprocity.IsFiniteOverRat M) (μ : RegularReciprocity.HTw p) (χ : G → (Ql p)ˣ) (c : G)
    (hc : c * c = 1) (hmv : RegularReciprocity.Moves c M M) (h : RegularReciprocity.Geo .dR M μ (RegularReciprocity.chRep χ)) :
    ∃ ν : RegularReciprocity.HTw p, RegularReciprocity.Geo .dR M ν (RegularReciprocity.chRep (psi χ c)) := by
  have h1 := hod.conj p 1 .dR M M c μ (RegularReciprocity.chRep χ) hM hM hmv h
  exact ⟨_, hod.tens p 1 1 .dR M _ _ _ _ _ hM (tens_psi M χ c hc) h h1⟩

end TwistingCharacterTensor
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.N
namespace TwistingCharacterExtension
open TwistingCharacterTensor
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

variable {p : ℕ} [Fact p.Prime]

def extendedCharacter (M : Fld) (χ : G → (Ql p)ˣ) (c : G) (g : G) : (Ql p)ˣ :=
  if g ∈ Gal M then psi χ c g else psi χ c (c * g)

theorem auxiliary_fact₂ {c : G} (hc : c * c = 1) (x : G) : c * (c * x) = x := by rw [← mul_assoc, hc, one_mul]

section alg
variable {M : Fld} {χ : G → (Ql p)ˣ} {c : G}
  (hχ : ∀ a ∈ Gal M, ∀ b ∈ Gal M, χ (a * b) = χ a * χ b) (hc : c * c = 1)
  (hmv : ∀ g, g ∈ Gal M → c * g * c ∈ Gal M)
include hχ hc hmv


theorem psi_mul : ∀ a ∈ Gal M, ∀ b ∈ Gal M, psi χ c (a * b) = psi χ c a * psi χ c b := by
  intro a ha b hb
  have e : c * (a * b) * c = (c * a * c) * (c * b * c) := by
    simp only [mul_assoc, auxiliary_fact₂ hc]
  simp only [psi]
  rw [e, hχ a ha b hb, hχ _ (hmv a ha) _ (hmv b hb)]
  simp only [mul_comm, mul_left_comm]

theorem psi_cc : ∀ a ∈ Gal M, psi χ c (c * a * c) = psi χ c a := by
  intro a _
  have e : c * (c * a * c) * c = a := by simp only [mul_assoc, auxiliary_fact₂ hc, hc, mul_one]
  simp only [psi]; rw [e, mul_comm]

theorem extendedCharacter_mul (H : Subgroup G) (hor : ∀ g ∈ H, g ∈ Gal M ∨ c * g ∈ Gal M) :
    ∀ a ∈ H, ∀ b ∈ H, extendedCharacter M χ c (a * b) = extendedCharacter M χ c a * extendedCharacter M χ c b := by
  have hcc := auxiliary_fact₂ hc
  have hpm := psi_mul hχ hc hmv
  have hpc := psi_cc hχ hc hmv
  intro a ha b hb
  by_cases ha' : a ∈ Gal M <;> by_cases hb' : b ∈ Gal M
  · simp [extendedCharacter, ha', hb', (Gal M).mul_mem ha' hb', hpm a ha' b hb']
  · have hcb := (hor b hb).resolve_left hb'
    have hab : a * b ∉ Gal M := fun h => hb' (by simpa using (Gal M).mul_mem ((Gal M).inv_mem ha') h)
    have e : c * (a * b) = (c * a * c) * (c * b) := by simp only [mul_assoc, hcc]
    simp only [extendedCharacter, ha', hb', hab, if_false, if_true]
    rw [e, hpm _ (hmv a ha') _ hcb, hpc a ha']
  · have hca := (hor a ha).resolve_left ha'
    have hab : a * b ∉ Gal M := fun h => ha' (by simpa using (Gal M).mul_mem h ((Gal M).inv_mem hb'))
    simp only [extendedCharacter, ha', hb', hab, if_false, if_true]
    rw [← mul_assoc, hpm _ hca _ hb']
  · have hca := (hor a ha).resolve_left ha'
    have hcb := (hor b hb).resolve_left hb'
    have e : a * b = (c * (c * a) * c) * (c * b) := by simp only [mul_assoc, hcc]
    have hab : a * b ∈ Gal M := by rw [e]; exact (Gal M).mul_mem (hmv _ hca) hcb
    simp only [extendedCharacter, ha', hb', hab, if_false, if_true]
    rw [e, hpm _ (hmv _ hca) _ hcb, hpc _ hca]

end alg

end TwistingCharacterExtension
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.N
namespace TwistingCharacterContinuity
open TwistingCharacterTensor TwistingCharacterExtension
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

variable {p : ℕ} [Fact p.Prime]

theorem continuousOn_extendedCharacter {M : Fld} {χ : G → (Ql p)ˣ} {c : G} (hcM : c ∉ Gal M) (hop : IsOpen (Gal M : Set G))
    (H : Set G) (hor : ∀ g ∈ H, g ∈ Gal M ∨ c * g ∈ Gal M)
    (hψ : ContinuousOn (fun g => (RegularReciprocity.chRep (psi χ c) g).val) (Gal M)) :
    ContinuousOn (fun g => (RegularReciprocity.chRep (extendedCharacter M χ c) g).val) H := by
  intro g hg
  apply ContinuousAt.continuousWithinAt
  by_cases hgM : g ∈ Gal M
  · refine (hψ.congr fun x hx => ?_).continuousAt (hop.mem_nhds hgM)
    simp [RegularReciprocity.chRep, extendedCharacter, show x ∈ Gal M from hx]
  · have hS : IsOpen ((c * ·) ⁻¹' (Gal M : Set G)) := hop.preimage (continuous_const_mul c)
    have h2 : ContinuousOn (fun x => (RegularReciprocity.chRep (psi χ c) (c * x)).val) ((c * ·) ⁻¹' (Gal M : Set G)) :=
      hψ.comp (continuous_const_mul c).continuousOn (fun x hx => hx)
    refine (h2.congr fun x hx => ?_).continuousAt (hS.mem_nhds ((hor g hg).resolve_left hgM))
    have hx' : x ∉ Gal M := fun h => hcM (by simpa using (Gal M).mul_mem (show c * x ∈ Gal M from hx) ((Gal M).inv_mem h))
    simp [RegularReciprocity.chRep, extendedCharacter, hx']

end TwistingCharacterContinuity
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.N
namespace CharacterComplexConjugation
open TwistingCharacterTensor TwistingCharacterExtension TwistingCharacterContinuity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

variable {p : ℕ} [Fact p.Prime]

theorem chi_one {M : Fld} {χ : G → (Ql p)ˣ} (hχ : ∀ a ∈ Gal M, ∀ b ∈ Gal M, χ (a * b) = χ a * χ b) :
    χ 1 = 1 := by
  have h := hχ 1 (Gal M).one_mem 1 (Gal M).one_mem
  rw [one_mul] at h
  exact (mul_eq_left.mp h.symm)

theorem chi_cc {M : Fld} {χ : G → (Ql p)ˣ} (hχ : ∀ a ∈ Gal M, ∀ b ∈ Gal M, χ (a * b) = χ a * χ b)
    {c c' : G} (hc : c * c = 1) (hc' : c' * c' = 1) (h1 : c' * c ∈ Gal M) (h2 : c * c' ∈ Gal M)
    (hmv : ∀ g, g ∈ Gal M → c * g * c ∈ Gal M) (g : G) (hg : g ∈ Gal M) :
    χ (c' * g * c') = χ (c * g * c) := by
  have e : c' * g * c' = (c' * c) * ((c * g * c) * (c * c')) := by simp only [mul_assoc, auxiliary_fact₂ hc]
  have hcg := hmv g hg
  rw [e, hχ _ h1 _ ((Gal M).mul_mem hcg h2), hχ _ hcg _ h2]
  have e2 : χ (c' * c) * χ (c * c') = 1 := by
    rw [← hχ _ h1 _ h2]
    simp only [mul_assoc, auxiliary_fact₂ hc, hc', chi_one hχ]
  calc χ (c' * c) * (χ (c * g * c) * χ (c * c')) = (χ (c' * c) * χ (c * c')) * χ (c * g * c) := by
        simp only [mul_comm, mul_left_comm]
    _ = χ (c * g * c) := by rw [e2, one_mul]

theorem core (bas : RegularReciprocity.Basic) (hod : RegularReciprocity.Hodge) (brg : DeRhamReciprocity.F.BrG) (M : Fld) [NumberField M] (hfd : Fd M)
    (μ : RegularReciprocity.HTw p) (χ : G → (Ql p)ˣ) (h : RegularReciprocity.Geo .dR M μ (RegularReciprocity.chRep χ)) :
    ∃ (a : ℤ) (N : Fld), FiniteDimensional ℚ N ∧ M ≤ N ∧
      ∀ c, RegularReciprocity.St.IsComplexConjugationElement c → ∀ g ∈ Gal N, (χ g : Ql p) * χ (c * g * c) = eps p g ^ a := by
  have hM : RegularReciprocity.IsFiniteOverRat M := inferInstance
  have hNC := ((brg p 1 M hM).2.2.1 hfd).1
  have hk := bas.cm.2.2.2.2 M hM
  have hNice := (hk.2.2.1.mp hNC).1
  obtain ⟨c0, hc0⟩ := bas.cm.1
  have hsq := (bas.cm.2.1 c0 hc0).1
  have hi : c0⁻¹ = c0 := inv_eq_of_mul_eq_one_right hsq
  have hnot := (hk.2.2.1.mp hNC).2 c0 hc0
  have hpair := hk.1.mp hNice
  obtain ⟨⟨k0, hk0R, hk0M, hk0G⟩, hmc⟩ := hk.2.2.2 hNice
  obtain ⟨hmv, hor⟩ := hmc c0 hc0
  have hmv' : ∀ g, g ∈ Gal M → c0 * g * c0 ∈ Gal M := fun g hg => by
    have := (hmv g).mp hg; rwa [hi] at this
  have hχ := chi_mul h
  obtain ⟨ν, hν⟩ := exists_deRham_weights_psi hod M hM μ χ c0 hsq hmv h
  have hiso : RegularReciprocity.St.Iso M (RegularReciprocity.chRep (psi χ c0)) (RegularReciprocity.chRep (extendedCharacter M χ c0)) :=
    ⟨1, fun g hg => by simp [RegularReciprocity.chRep, extendedCharacter, if_pos (show g ∈ Gal M from hg)]⟩
  have hX := hod.iso p 1 .dR M ν _ _ hM hiso hν
  have hop := (bas.gal.2.1 M hM).1
  have hrep : DworkFamily.St.IsRep k0 (RegularReciprocity.chRep (extendedCharacter M χ c0)) := by
    rw [DworkFamily.St.IsRep, hk0G]
    refine ⟨fun a ha b hb => ?_, continuousOn_extendedCharacter hnot hop _ hor hν.rep.2⟩
    simp only [RegularReciprocity.chRep]
    rw [extendedCharacter_mul hχ hsq hmv' _ hor a ha b hb, map_mul]
  have hd := hod.desc p 1 .dR k0 M ν _ hM hk0M hrep hX
  obtain ⟨a, N, hN, hk0N, hNe⟩ := hod.charR p k0 ν _ hk0R hd
  have hg1 := bas.gal.1 N M
  refine ⟨a, N ⊔ M, hg1.2.2.1 hN hM, le_sup_right, fun c hc g hg => ?_⟩
  have hg' : g ∈ DworkFamily.St.Gal N ⊓ DworkFamily.St.Gal M := hg1.2.1 ▸ hg
  have e := hNe g hg'.1
  simp only [extendedCharacter, if_pos (show g ∈ Gal M from hg'.2), psi, Units.val_mul] at e
  have hcs := (bas.cm.2.1 c hc).1
  rw [chi_cc hχ hsq hcs (hpair c c0 hc hc0) (hpair c0 c hc0 hc) hmv' g hg'.2]
  exact e

end CharacterComplexConjugation
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N.AttachedFormTransport
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

theorem isRep_unramified_matches_of_attached (hL : RegularReciprocity.W0.Laws) (hG : BrG) (hA : AutomorphicNotionsComparison) {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld)
    [NumberField K] (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (π : Cusp K (Fin n)) (hn : 0 < n) (hK : Fd K)
    (h : IsAttachedToUnitaryCuspForm False K ι e μ r π) : IsRep (Gal K) r ∧ AutomorphyLifting.UnrAe K r ∧
      RegularReciprocity.World.FrobeniusSatakeMatch (W := RegularReciprocity.W0) ι {RegularReciprocity.ofUnitaryCuspForm π hn h.uni} e (gen r) ∧
      RegularReciprocity.World.WtI (W := RegularReciprocity.W0) ι {RegularReciprocity.ofUnitaryCuspForm π hn h.uni} e μ ∧
      ∀ P, Sph π P → RegularReciprocity.World.isobaricSpherical (W := RegularReciprocity.W0) {RegularReciprocity.ofUnitaryCuspForm π hn h.uni} P := by
  have hb := (hA hL p n ι K (AutomorphyTransferEquivalence.nice_of hG p K hK)).2 π hn h.uni
  obtain ⟨h1, h2, h3⟩ := (hb.2.2.2.2 e r).1 h.att
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · intro j
    rw [AutomorphyTransferEquivalence.infinityType_singleton, ← hb.2.2.1]
    exact h.inf j
  · intro P hP s hs
    rw [Multiset.mem_singleton] at hs
    subst hs
    exact (hb.2.1 P).1 hP

theorem exists_attached_of_matches_irreducible (hW : AutomorphicTransferInputs₂) (hG : BrG) (hA : AutomorphicNotionsComparison) (hGM : RegularReciprocity.W0.GaloisRepOfForms False) {p n : ℕ} [Fact p.Prime]
    (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K]
    (e : ℤ) (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (A : RegularReciprocity.W0.I K) (hn : 0 < n) (hK : Fd K)
    (hwt : RegularReciprocity.World.WtI ι A e μ) (hreg : DworkFamily.IsRegularHodgeTate n μ) (hrep : IsRep (Gal K) r) (hun : AutomorphyLifting.UnrAe K r)
    (hirr : Irr (Gal K) (gen r)) (hmt : RegularReciprocity.World.FrobeniusSatakeMatch ι A e (gen r)) :
    ∃ π : Cusp K (Fin n), IsAttachedToUnitaryCuspForm False K ι e μ r π ∧ ∀ P, RegularReciprocity.World.isobaricSpherical A P → Sph π P := by
  have hN := AutomorphyTransferEquivalence.nice_of hG p K hK
  have hg := (hG p n K inferInstance).1 r
  have hrep' := hg.1.1 hrep
  have hun' := hg.2.1.1 hun
  have hirr' := hg.2.2.1.1 hirr
  have halg := AutomorphyTransferEquivalence.alg_of_wt hwt
  have hrg := AutomorphyTransferEquivalence.reg_of_wt hwt fun j => (hreg j).1
  have hm := (hW.calc'.m K hN p ι n A e (gen r) hrep' hun').2 hmt
  obtain ⟨s, rfl⟩ := (hW.cusp p ι False hGM K A e hN halg hrg (fun hf => hf.elim)).2 n (gen r) hn
    hrep' hun' hirr' hmt
  have hrk : RegularReciprocity.W0.rk s = n := by rw [← AutomorphyTransferEquivalence.rank_single]; exact hm.1
  obtain ⟨π, hn', u, rfl⟩ := (hA hW.laws p n ι K hN).1 s hrk
  have hb := (hA hW.laws p n ι K hN).2 π hn' u
  refine ⟨π, ⟨u, fun hf => hf.elim, (hb.2.2.2.2 e r).2 ⟨hrep, hun, hmt⟩, hreg, ?_⟩, ?_⟩
  · intro j
    rw [hb.2.2.1, ← AutomorphyTransferEquivalence.infinityType_singleton]
    exact hwt j
  · intro P hP
    exact (hb.2.1 P).2 (hP _ (Multiset.mem_singleton_self _))

end DeRhamReciprocity.N.AttachedFormTransport
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N.UnpolarisedBaseChangeTensor
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open DeRhamReciprocity.N.AttachedFormTransport

theorem bcN (hW : AutomorphicTransferInputs₂) (hG : BrG) (hA : AutomorphicNotionsComparison) (hGM : RegularReciprocity.W0.GaloisRepOfForms False) (p : ℕ) [Fact p.Prime]
    (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (hK : Fd K) (n : ℕ) (L : Fld) [NumberField L] (e : ℤ) (μ : HodgeTateWeightFamily p)
    (r : Rep n (Ol p)) (π : Cusp K (Fin n)) (hn : 0 < n) (hL : Fd L) (hKL : K ≤ L)
    (h : IsAttachedToUnitaryCuspForm False K ι e μ r π) (hirr : Irr (Gal L) (gen r)) :
    ∃ π' : Cusp L (Fin n), IsAttachedToUnitaryCuspForm False L ι e μ r π' ∧ ∀ P : Ideal Zb, P.IsMaximal → Sph π P → Sph π' P := by
  obtain ⟨hrep, hun, hmt, hwt, hsph⟩ := isRep_unramified_matches_of_attached hW.laws hG hA ι K e μ r π hn hK h
  have hNK := AutomorphyTransferEquivalence.nice_of hG p K hK
  have hNL := AutomorphyTransferEquivalence.nice_of hG p L hL
  obtain ⟨A', hbc⟩ := hW.laws.bc K L hNK hNL hKL {RegularReciprocity.ofUnitaryCuspForm π hn h.uni}
  have hgK := (hG p n K inferInstance).1 r
  have hgL := (hG p n L inferInstance).1 r
  have hrepK' := hgK.1.1 hrep
  have hunK' := hgK.2.1.1 hun
  have hm := (hW.calc'.m K hNK p ι n _ e (gen r) hrepK' hunK').2 hmt
  have hmt' := (hm.2.2.2.1 L A' hNL hKL).1 hbc
  have hres := (hW.basic.ops p n K (gen r) inferInstance hrepK').2.2.2.2.2 L inferInstance hKL
  have hrepL := hgL.1.2 hres.1
  have hunL := hgL.2.1.2 (hres.2.2.2.1 hunK')
  have hwt' : RegularReciprocity.World.WtI ι A' e μ := fun j =>
    (hW.laws.baseChangeInput K L hNK hNL hKL _ A' hbc _).trans (hwt j)
  obtain ⟨π', h', hs⟩ := exists_attached_of_matches_irreducible hW hG hA hGM ι L e μ r A' hn hL hwt' h.reg hrepL hunL hirr hmt'
  exact ⟨π', h', fun P hP hsp => hs P (hW.laws.bcx K L hNK hNL hKL _ A' hbc P hP (hsph P hsp)).1⟩

theorem exists_automorphic_tensor_unpolarised (hW : AutomorphicTransferInputs₂) (hG : BrG) (hA : AutomorphicNotionsComparison) (hGM : RegularReciprocity.W0.GaloisRepOfForms False) (p : ℕ) [Fact p.Prime]
    (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (hK : Fd K) (n m : ℕ) (e e' : ℤ) (μ μ' : HodgeTateWeightFamily p)
    (r : Rep n (Ol p)) (r' : Rep m (Ol p)) (π : Cusp K (Fin n)) (π' : Cusp K (Fin m)) (hn : 0 < n) (hm : 0 < m)
    (h : IsAttachedToUnitaryCuspForm False K ι e μ r π) (h' : IsAttachedToUnitaryCuspForm False K ι e' μ' r' π') (hnd : ∀ j, (multisetSumset (μ j) (μ' j)).Nodup)
    (hirr : Irr (Gal K) (gen (tn r r'))) : ∃ Ψ : Cusp K (Fin (n * m)),
      IsAttachedToUnitaryCuspForm False K ι (e + e') (fun j => multisetSumset (μ j) (μ' j)) (tn r r') Ψ ∧
      ∀ P : Ideal Zb, P.IsMaximal → Sph π P → Sph π' P → Sph Ψ P := by
  obtain ⟨hrep, hun, hmt, hwt, hsph⟩ := isRep_unramified_matches_of_attached hW.laws hG hA ι K e μ r π hn hK h
  obtain ⟨hrep2, hun2, hmt2, hwt2, hsph2⟩ := isRep_unramified_matches_of_attached hW.laws hG hA ι K e' μ' r' π' hm hK h'
  have hN := AutomorphyTransferEquivalence.nice_of hG p K hK
  have htempered := (((hW.calc'.a K hN).1 _).2.2.2.2.2.1 e (AutomorphyTransferEquivalence.alg_of_wt hwt)).1
  obtain ⟨T, hT⟩ := hW.laws.ten K hN _ {RegularReciprocity.ofUnitaryCuspForm π' hm h'.uni} htempered
  have hg1 := (hG p n K inferInstance).1 r
  have hg2 := (hG p m K inferInstance).1 r'
  have hgT := (hG p (n * m) K inferInstance).1 (tn r r')
  have hts := hg1.2.2.2.2.2.2.2.2.2 m r'
  have hrep' := hg1.1.1 hrep
  have hun' := hg1.2.1.1 hun
  have hm1 := (hW.calc'.m K hN p ι n _ e (gen r) hrep' hun').2 hmt
  have hmtT := (hm1.2.2.2.2.1 m _ T e' (gen r') _ (hg2.1.1 hrep2) (hg2.2.1.1 hun2) hmt2 hts).1 hT
  have hops := ((hW.basic.ops p n K (gen r) inferInstance hrep').1 m (gen r') (hg2.1.1 hrep2)).2 _ hts
  have hrepT := hgT.1.2 hops.1
  have hunT := hgT.2.1.2 (hops.2.2 hun' (hg2.2.1.1 hun2))
  have hwtT : RegularReciprocity.World.WtI ι T (e + e') (fun j => multisetSumset (μ j) (μ' j)) := fun j =>
    (hW.laws.tensorInfinityType₂ K hN _ _ T hT _).trans (by rw [hwt j, hwt2 j]; exact TraceAndWeightSums.sumMultiset_map_half_sub _ _ _ _)
  have hreg : DworkFamily.IsRegularHodgeTate (n * m) (fun j => multisetSumset (μ j) (μ' j)) := fun j =>
    ⟨hnd j, by rw [TraceAndWeightSums.card_sumMultiset, (h.reg j).2, (h'.reg j).2]⟩
  obtain ⟨Ψ, hΨ, hs⟩ := exists_attached_of_matches_irreducible hW hG hA hGM ι K (e + e') _ (tn r r') T (Nat.mul_pos hn hm) hK hwtT hreg hrepT
    hunT hirr hmtT
  exact ⟨Ψ, hΨ, fun P hP h1 h2 => hs P (hW.laws.tensorExactSpherical₂ K hN _ _ T htempered hT P hP (hsph P h1) (hsph2 P h2)).1⟩

end DeRhamReciprocity.N.UnpolarisedBaseChangeTensor
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N.UnpolarisedInduction
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open DeRhamReciprocity.F.InductionSingleComponent

theorem exists_attached_induced (hW : AutomorphicTransferInputs₂) (hG : BrG) (hA : AutomorphicNotionsComparison) (hGM : RegularReciprocity.W0.GaloisRepOfForms False) (p : ℕ) [Fact p.Prime]
    (ι : Ql p ≃+* ℂ) (L : Fld) [NumberField L] (hL : Fd L) (N d : ℕ) (M : Fld) [NumberField M] (I : Type) [Fintype I]
    (σ : I → G) (e : Fin N ≃ I × Fin d) (w : ℤ) (ν : HodgeTateWeightFamily p) (Z : Rep d (Ol p)) (B : Rep N (Ol p))
    (π : Cusp M (Fin d)) (hd : 0 < d) (hM : Fd M) (hLM : GalOver L M) (hR : IsCosetRepresentativeSystem L M σ) (hI : IsInducedInBasis L M σ e Z B)
    (hBr : IsRep (Gal L) B) (hAut : IsAttachedToUnitaryCuspForm False M ι w ν Z π) (hnd : ∀ j, (inducedWeights σ ν j).Nodup)
    (hirr : Irr (Gal L) (gen B)) : ∃ Ψ : Cusp L (Fin N), IsAttachedToUnitaryCuspForm False L ι w (inducedWeights σ ν) B Ψ ∧
      ∀ P : Ideal Zb, P.IsMaximal → (∀ g ∈ Gal L, Ine (g • P) ⊓ Gal L ≤ Gal M ∧ Sph π (g • P)) → Sph Ψ P := by
  have nL := nice_of hG p L hL
  have nM := nice_of hG p M hM
  have hle := le_of hG p L M hLM
  have u := hAut.uni
  obtain ⟨-, hBM⟩ := hA hW.laws p d ι M nM
  obtain ⟨-, hsph, hinf, -, hatt⟩ := hBM π hd u
  obtain ⟨hZr, hZu, hZm⟩ := (hatt w Z).1 hAut.att
  obtain ⟨hTotalCycleRep, hZunr, -, -, -, -, -, -, -, -⟩ := (hG p d M inferInstance).1 Z
  obtain ⟨hBrep, hBunr, hBirr, -, -, -, -, -, -, -⟩ := (hG p N L inferInstance).1 B
  have hBu : AutomorphyLifting.UnrAe L B := InducedUnramified₂.inducedUnramifiedAlmostEverywhere_holds p N d L M I σ e Z B hL hM hLM hR hI hZr hZu
  obtain ⟨A, hAI⟩ := hW.laws.ai L M nL nM hle {RegularReciprocity.ofUnitaryCuspForm π hd u}
  have hInd : RegularReciprocity.IsInd L M σ (gen Z) (gen B) := (hG p N L inferInstance).2.2.2.2 M I d σ e Z B hle hR hI hZr.1
  obtain ⟨-, hMtZ⟩ := hW.calc'.m M nM p ι d {RegularReciprocity.ofUnitaryCuspForm π hd u} w (gen Z) (hTotalCycleRep.1 hZr) (hZunr.1 hZu)
  obtain ⟨-, -, -, -, -, -, -, -, hAIc, -⟩ := hMtZ hZm
  have hMtB : RegularReciprocity.World.FrobeniusSatakeMatch ι A w (gen B) := (hAIc L I σ N (gen B) A nL hle (hBrep.1 hBr) hInd).1 hAI
  have hinfA : ∀ j : Qb →+* Ql p, RegularReciprocity.World.isobaricInfinityType A (ι.toRingHom.comp j) =
      (inducedWeights σ ν j).map fun a : ℤ => (w : ℂ) / 2 - a := by
    intro j
    rw [hW.laws.inductionInfinityType₂ L M nL nM hle {RegularReciprocity.ofUnitaryCuspForm π hd u} A hAI I σ hR]
    have h1 : ∀ i, RegularReciprocity.World.isobaricInfinityType ({RegularReciprocity.ofUnitaryCuspForm π hd u} : RegularReciprocity.W0.I M) ((ι.toRingHom.comp j).comp (σ i : Qb →+* Qb)) =
        (ν (j.comp (σ i : Qb →+* Qb))).map fun a : ℤ => (w : ℂ) / 2 - a := by
      intro i
      rw [isobaric_infinityType_singleton, ← hinf, RingHom.comp_assoc]
      exact hAut.inf _
    rw [Finset.sum_congr rfl fun i _ => h1 i, inducedWeights]
    exact (map_sum (Multiset.mapAddMonoidHom fun a : ℤ => (w : ℂ) / 2 - a) _ _).symm
  have hinfA' : ∀ φ : Qb →+* ℂ, RegularReciprocity.World.isobaricInfinityType A φ =
      (inducedWeights σ ν (ι.symm.toRingHom.comp φ)).map fun a : ℤ => (w : ℂ) / 2 - a := by
    intro φ
    conv_lhs => rw [← comp_symm ι φ]
    exact hinfA _
  have hAlg : RegularReciprocity.World.Alg A w := by
    intro j z hz
    rw [hinfA'] at hz
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hz
    exact ⟨a, rfl⟩
  have hReg : RegularReciprocity.World.Reg A := by
    intro φ
    rw [hinfA']
    refine (hnd _).map ?_
    intro a b h
    exact_mod_cast sub_right_injective h
  obtain ⟨i0, -, -⟩ := hR.2 1 (one_mem _)
  have hN : 0 < N := Nat.pos_of_ne_zero fun h0 => by subst h0; exact (e.symm (i0, ⟨0, hd⟩)).elim0
  obtain ⟨-, hMtB'⟩ := hW.calc'.m L nL p ι N A w (gen B) (hBrep.1 hBr) (hBunr.1 hBu)
  obtain ⟨hrk, -⟩ := hMtB' hMtB
  obtain ⟨-, hcu⟩ := hW.cusp p ι False hGM L A w nL hAlg hReg fun hf => hf.elim
  obtain ⟨t, rfl⟩ := hcu N (gen B) hN (hBrep.1 hBr) (hBunr.1 hBu) (hBirr.1 hirr) hMtB
  have hrkt : RegularReciprocity.W0.rk t = N := by simpa [RegularReciprocity.World.rank] using hrk
  obtain ⟨hsurj, hBL⟩ := hA hW.laws p N ι L nL
  obtain ⟨Ψ, hn, u', rfl⟩ := hsurj t hrkt
  obtain ⟨-, hsphL, hinfL, -, hattL⟩ := hBL Ψ hn u'
  have hcard : N = Fintype.card I * d := by simpa [Fintype.card_prod] using Fintype.card_congr e
  refine ⟨Ψ, ⟨u', fun hf => hf.elim, (hattL w B).2 ⟨hBr, hBu, hMtB⟩, ?_, ?_⟩, ?_⟩
  · intro j
    refine ⟨hnd j, ?_⟩
    rw [inducedWeights, Multiset.card_sum]
    simp [(hAut.reg _).2, hcard]
  · intro j
    rw [hinfL, ← isobaric_infinityType_singleton]
    exact hinfA j
  · intro P hP h
    rw [hsphL, ← isobaric_spherical_singleton]
    exact hW.laws.aix L M nL nM hle {RegularReciprocity.ofUnitaryCuspForm π hd u} _ hAI P hP fun g hg =>
      ⟨(h g hg).1, (isobaric_spherical_singleton _ _).2 ((hsph _).1 (h g hg).2)⟩

end DeRhamReciprocity.N.UnpolarisedInduction
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N.UnpolarisedSymmetricPower
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open DeRhamReciprocity.F.InductionSingleComponent DeRhamReciprocity.F.SymmetricPowerMatrixWeights

theorem symN (hW : AutomorphicTransferInputs₂) (hG : BrG) (hA : AutomorphicNotionsComparison) (hC : InductionSymmetricPowerStatements.SymPowerCharpoly) (hS : SymIn) (hGM : RegularReciprocity.W0.GaloisRepOfForms False)
    (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (hK : Fd K) (k : ℕ) (w : ℤ)
    (a b : (Qb →+* Ql p) → ℤ) (Y : Rep 2 (Ol p)) (S : Rep (k + 1) (Ol p)) (π : Cusp K (Fin 2))
    (hAut : IsAttachedToUnitaryCuspForm False K ι w (fun j => {a j, b j}) Y π) (hSym : IsSym k (Gal K) Y S) (hSr : IsRep (Gal K) S)
    (hirr : Irr (Gal K) (gen S)) : ∃ Ψ : Cusp K (Fin (k + 1)), IsAttachedToUnitaryCuspForm False K ι (k * w) (fun j => symPowerWeights k (a j) (b j)) S Ψ ∧
      ∀ P : Ideal Zb, P.IsMaximal → Sph π P → Sph Ψ P := by

  have nK := nice_of hG p K hK
  obtain ⟨⟨_, hcm⟩, -⟩ := (hG p 0 K inferInstance).2.2.1 hK
  have h2 : (0 : ℕ) < 2 := by norm_num
  have u := hAut.uni
  obtain ⟨-, hB2⟩ := hA hW.laws p 2 ι K nK
  obtain ⟨hrk2, hsph, hinf, -, hatt⟩ := hB2 π h2 u
  obtain ⟨hYr, hYu, hYm⟩ := (hatt w Y).1 hAut.att
  obtain ⟨φ, hφc, hφs, hφi⟩ := hW.laws.up K 2 (RegularReciprocity.ofUnitaryCuspForm π h2 u) (Or.inr hcm) hrk2
  obtain ⟨S', -, hSU, hSs, hSi⟩ := hS K (adm_cm K) ⟨2, h2, φ, hφc⟩ rfl k
  choose g hgr hgs hgi using fun i =>
    hW.laws.down K (S'.f i).n (S'.f i).φ (Or.inr hcm) (S'.f i).pos (S'.f i).cusp
  obtain ⟨-, hae, hcard, -, -⟩ := hW.laws.bas K nK (RegularReciprocity.ofUnitaryCuspForm π h2 u)
  have key : ∀ P, P.IsMaximal → RegularReciprocity.W0.sph (RegularReciprocity.ofUnitaryCuspForm π h2 u) P → ∀ α β, RegularReciprocity.W0.sat (RegularReciprocity.ofUnitaryCuspForm π h2 u) P = {α, β} →
      RegularReciprocity.World.isobaricSpherical (∑ i, ({g i} : RegularReciprocity.W0.I K)) P ∧ RegularReciprocity.World.satI (∑ i, ({g i} : RegularReciprocity.W0.I K)) P = symPowerSatake k α β := by
    intro P hP hsP α β hab
    obtain ⟨v, hv⟩ := place K P hP
    have h1 := hφs P v hP hv hsP
    rw [hab] at h1
    obtain ⟨bb, hbb, hsum⟩ := hSs v α β h1
    have hgP := fun i => hgs i P v (bb i) hP hv (hbb i)
    refine ⟨isobaric_spherical_sum g _ P fun i _ => (hgP i).1, ?_⟩
    rw [isobaric_satake_sum, symPowerSatake, hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hgP i).2, hSU i]
    simp
  have hMt : RegularReciprocity.World.FrobeniusSatakeMatch ι (∑ i, ({g i} : RegularReciprocity.W0.I K)) (k * w) (gen S) := by
    obtain ⟨B1, hB1⟩ := hYm
    obtain ⟨B2, hB2⟩ := hae
    refine ⟨B1 ∪ B2, fun P hP hoff f hf => ?_⟩
    have hsP := hB2 P hP (off_right hoff)
    obtain ⟨α, β, hab⟩ := Multiset.card_eq_two.1 ((hcard P hP hsP).1.trans hrk2)
    have hY := hB1 P hP (off_left hoff) f hf
    simp only [RegularReciprocity.World.satI, Multiset.singleton_bind, hab, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C] at hY
    have hfK : f⁻¹ ∈ Gal K := inv_mem hf.1
    have hSv : (gen S f⁻¹).val = symMat k (gen Y f⁻¹).val := by
      change RingHom.mapMatrix (algebraMap (Ol p) (Ql p)) (S f⁻¹).val =
        symMat k (RingHom.mapMatrix (algebraMap (Ol p) (Ql p)) (Y f⁻¹).val)
      rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hSym _ hfK, symMat_map]
    rw [hSv, hC _ k _ _ _ hY, (key P hP hsP α β hab).2, Polynomial.map_multiset_prod, symPowerSatake, Multiset.map_map,
      Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun j hj => ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.1 (Multiset.mem_range.1 hj)
    set c : ℂ := (Real.sqrt (DworkFamily.St.qN K P) : ℂ)
    have hc : (c ^ w) ^ k = (c ^ w) ^ (k - j) * (c ^ w) ^ j := by rw [← pow_add, Nat.sub_add_cancel hj']
    have e1 : c ^ ((k : ℤ) * w) * (α ^ (k - j) * β ^ j) = (c ^ w * α) ^ (k - j) * (c ^ w * β) ^ j := by
      rw [mul_comm (k : ℤ) w, zpow_mul, zpow_natCast, hc]
      ring
    simp only [Function.comp_apply]
    rw [e1]
    simp [Polynomial.map_sub, map_mul, map_pow]
  have hSu : AutomorphyLifting.UnrAe K S := by
    obtain ⟨B0, hB0⟩ := hYu
    refine ⟨B0, fun P hP hoff x hx => Units.ext ?_⟩
    rw [hSym x (Subgroup.mem_inf.1 hx).2, hB0 P hP hoff x hx, Units.val_one, symMat_one, Units.val_one]
  have hinfA : ∀ j : Qb →+* Ql p, RegularReciprocity.World.isobaricInfinityType (∑ i, ({g i} : RegularReciprocity.W0.I K)) (ι.toRingHom.comp j) =
      (symPowerWeights k (a j) (b j)).map fun m : ℤ => (((k : ℤ) * w : ℤ) : ℂ) / 2 - m := by
    intro j
    have h1 := hφi (ι.toRingHom.comp j)
    rw [← hinf, hAut.inf j] at h1
    have h1' : RamanujanSelberg.HasInfinitesimalCharacter ((ι.toRingHom.comp j).comp (algebraMap K Qb)) φ {(w : ℂ) / 2 - a j, (w : ℂ) / 2 - b j} := by
      simpa using h1
    obtain ⟨bb, hbb, hsum⟩ := hSi _ _ _ h1'
    rw [isobaric_infinityType_sum, Finset.sum_congr rfl fun i _ => hgi i _ (bb i) (hbb i)]
    have e2 : ∑ i, bb i = ∑ i, (bb i).map fun z => z + (S'.x i : ℂ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hSU i]
      simp
    rw [e2, ← hsum, symPowerWeights, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    simp only [Function.comp_apply]
    push_cast
    ring
  have hinfA' : ∀ φ' : Qb →+* ℂ, RegularReciprocity.World.isobaricInfinityType (∑ i, ({g i} : RegularReciprocity.W0.I K)) φ' =
      (symPowerWeights k (a (ι.symm.toRingHom.comp φ')) (b (ι.symm.toRingHom.comp φ'))).map
        fun m : ℤ => (((k : ℤ) * w : ℤ) : ℂ) / 2 - m := by
    intro φ'
    conv_lhs => rw [← comp_symm ι φ']
    exact hinfA _
  have hne : ∀ j, a j ≠ b j := fun j => by simpa using (hAut.reg j).1
  have hAlg : RegularReciprocity.World.Alg (∑ i, ({g i} : RegularReciprocity.W0.I K)) (k * w) := by
    intro j z hz
    rw [hinfA'] at hz
    obtain ⟨m, -, rfl⟩ := Multiset.mem_map.1 hz
    exact ⟨m, rfl⟩
  have hReg : RegularReciprocity.World.Reg (∑ i, ({g i} : RegularReciprocity.W0.I K)) := by
    intro φ'
    rw [hinfA']
    refine (symPowerWeights_nodup k (hne _)).map ?_
    intro m m' h
    exact_mod_cast sub_right_injective h
  obtain ⟨hSrep, hSunr, hSirr, -, -, -, -, -, -, -⟩ := (hG p (k + 1) K inferInstance).1 S
  obtain ⟨-, hcu⟩ := hW.cusp p ι False hGM K _ (k * w) nK hAlg hReg fun hf => hf.elim
  obtain ⟨-, hMtS'⟩ := hW.calc'.m K nK p ι (k + 1) _ (k * w) (gen S) (hSrep.1 hSr) (hSunr.1 hSu)
  obtain ⟨hrk, -⟩ := hMtS' hMt
  obtain ⟨t, ht⟩ := hcu (k + 1) (gen S) (Nat.succ_pos k) (hSrep.1 hSr) (hSunr.1 hSu) (hSirr.1 hirr) hMt
  have hrkt : RegularReciprocity.W0.rk t = k + 1 := by rw [ht] at hrk; simpa [RegularReciprocity.World.rank] using hrk
  obtain ⟨hsurj, hBL⟩ := hA hW.laws p (k + 1) ι K nK
  obtain ⟨Ψ, hn, u', rfl⟩ := hsurj t hrkt
  obtain ⟨-, hsphL, hinfL, -, hattL⟩ := hBL Ψ hn u'
  refine ⟨Ψ, ⟨u', fun hf => hf.elim, (hattL _ S).2 ⟨hSr, hSu, by rw [← ht]; exact hMt⟩, ?_, ?_⟩, ?_⟩
  · exact fun j => ⟨symPowerWeights_nodup k (hne j), by simp [symPowerWeights]⟩
  · intro j
    rw [hinfL, ← isobaric_infinityType_singleton, ← ht]
    exact hinfA j
  · intro P hP hπP
    have hsP := (hsph P).1 hπP
    obtain ⟨α, β, hab⟩ := Multiset.card_eq_two.1 ((hcard P hP hsP).1.trans hrk2)
    rw [hsphL, ← isobaric_spherical_singleton, ← ht]
    exact (key P hP hsP α β hab).1

end DeRhamReciprocity.N.UnpolarisedSymmetricPower
end
end
