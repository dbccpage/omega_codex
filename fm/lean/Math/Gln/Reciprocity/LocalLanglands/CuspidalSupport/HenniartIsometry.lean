import Gln.Reciprocity.LocalLanglands.Compatibility.Propositions

open NumberField Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace LocalLanglandsTheory
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction LocalLanglandsCorrespondence SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob twI dualI cf oneI isobaricSupport localComponentClass ψv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
namespace Iso

section
variable {x : Pt} {n n' : ℕ} {θ θ' : GQ → ℂ}
theorem ic_dual (A : GaloisWeilCharacterProperties) (h : IC x n θ) : IC x n (dv θ) := ((A x n 0 θ 0).1 h).2.2.1
theorem characterCondition_mul (A : GaloisWeilCharacterProperties) (h : IC x n θ) (h' : IC x n' θ') : IC x (n * n') (θ * θ') := (((A x n n' θ θ').1 h).2.2.2.2.1 h').2.1
theorem m1_add (A : GaloisWeilCharacterProperties) (h : IC x n θ) (h' : IC x n' θ') : m1 x (θ + θ') = m1 x θ + m1 x θ' := (((A x n n' θ θ').1 h).2.2.2.2.1 h').2.2
theorem mul_chQ_one₂ (A : GaloisWeilCharacterProperties) (h : IC x n θ) : θ * chQ x 1 = θ := ((A x n 0 θ 0).1 h).2.2.2.2.2.2.2
theorem ic_chQ₂ (A : GaloisWeilCharacterProperties) {μ : Chr x} (c : Continuous μ) : IC x 1 (chQ x μ) :=
  ((A x 1 0 (chQ x μ) 0).2.1 ((A x 0 0 0 0).2.2.2.2.1 μ 1 c).1).2.1
theorem chQ_mul_of_continuous (A : GaloisWeilCharacterProperties) {μ : Chr x} (ν : Chr x) (c : Continuous μ) : chQ x (μ * ν) = chQ x μ * chQ x ν := ((A x 0 0 0 0).2.2.2.2.1 μ ν c).2.1
theorem dual_chQ (A : GaloisWeilCharacterProperties) {μ : Chr x} (c : Continuous μ) : dv (chQ x μ) = chQ x μ⁻¹ := ((A x 0 0 0 0).2.2.2.2.1 μ 1 c).2.2
theorem dualCharacter_mul : dv (θ * θ') = dv θ * dv θ' := rfl
theorem dualCharacter_add : dv (θ + θ') = dv θ + dv θ' := rfl

theorem map_tw (μ ν : Chr x) (S : Multiset (Cl x)) : (S.map (tw ν)).map (tw μ) = S.map (tw (μ * ν)) := by
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun a _ => tw_tw μ ν a
theorem map_twist_one (S : Multiset (Cl x)) : S.map (tw 1) = S :=
  (Multiset.map_congr rfl fun a _ => tw_one a).trans (Multiset.map_id' S)
theorem ip_map_tw_mul (S T : Multiset (Cl x)) (ξ ν : Chr x) : ip S (T.map (tw (ξ * ν))) = ip (S.map (tw ν⁻¹)) (T.map (tw ξ)) := by
  rw [← classScalarProduct_map_twist (S := S.map (tw ν⁻¹)) ν, map_tw, map_tw, mul_inv_cancel ν, map_twist_one, mul_comm ν ξ]
theorem FF_trivial_eq_count (S : Multiset (Cl x)) (s : ℂ) : FF S {BaseChangeAndInduction.ch 1} s = S.count (BaseChangeAndInduction.ch (nu x s)⁻¹) := by
  have e : ({BaseChangeAndInduction.ch 1} : Multiset (Cl x)).map mirrorClass = ({BaseChangeAndInduction.ch (nu x s)⁻¹} : Multiset (Cl x)).map (tw (nu x s)) := by
    rw [Multiset.map_singleton, Multiset.map_singleton, classDual_character, twist_charClass, mul_inv_cancel (nu x s), show (1 : Chr x)⁻¹ = 1 from inv_one]
  rw [FF, e, classScalarProduct_map_twist, classScalarProduct_comm, scalarProduct_singleton_left]
theorem mul_dual_mul_chQ_mul_nu (A : GaloisWeilCharacterProperties) (α β : GQ → ℂ) {ξ : Chr x} (c : Continuous ξ) (z : ℂ) :
    α * dv (β * chQ x (ξ * nu x z)) = α * dv (β * chQ x ξ) * chQ x (nu x (-z)) := by
  rw [chQ_mul_of_continuous A _ c, ← mul_assoc β, dualCharacter_mul, dual_chQ A (nu_cont z), nu_neg, mul_assoc α]
end

variable {k : Fld} [NumberField k]
theorem cuspidalSupport_one (v : AutomorphicTensorProduct.Pl k) : isobaricSupport (oneI k) v = {BaseChangeAndInduction.ch 1} := by
  have l1 : lch (Hecke.one k) v = 1 := MonoidHom.ext fun y => (Hecke.loc_apply (Hecke.one k) v y).trans rfl
  have e : localComponentClass (Hecke.one k).cusp v = BaseChangeAndInduction.ch (lch (Hecke.one k) v) := BaseChangeAndInduction.CuspFormLocalComponents₂.loc_uniq _ v ((Hecke.one k).isLoc v)
  have e' : isobaricSupport (oneI k) v = supp (localComponentClass (Hecke.one k).cusp v) := by
    simp only [isobaricSupport, oneI, Multiset.singleton_bind]
  rw [e', e, l1]
  exact Cu.supp (cuspidal_charClass continuous_const)
theorem unitary_hecke_one₄ : UH (Hecke.one k) := fun _ => norm_one
theorem cuspCondition₂ (c : St_chars) (K : CompatibilityPrerequisites) {A : Isob k} (u : AutomorphicTensorProduct.Unit A) (v : AutomorphicTensorProduct.Pl k) : AllCuspidal (isobaricSupport A v) :=
  (((c K).1 k _ A unitary_hecke_one₄ u).2.2.2.2.2 v).2.2.1
theorem nn_eq (c : St_chars) (K : CompatibilityPrerequisites) {A B Z : Isob k} (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) (uZ : AutomorphicTensorProduct.Unit Z) (h : AutomorphicTensorProduct.IsWeakTensorProduct₂ A (dualI B) Z)
    (v : AutomorphicTensorProduct.Pl k) (s : ℂ) : NN Z v s = ip ((isobaricSupport A v).map (tw (nu _ s))) (isobaricSupport B v) := by
  have b := (c K).1 k _ B unitary_hecke_one₄ uB
  obtain ⟨a, ha⟩ := K.inn.weakProductFinitePlacesNonunitary₂ k A (dualI B) Z uA b.2.2.1 h
  have key := K.inn.chSupp (ptV k v) (ψv v) (isobaricSupport Z v) (isobaricSupport A v) (isobaricSupport (dualI B) v) (a v) (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v) (cuspCondition₂ c K uZ v) (cuspCondition₂ c K uA v)
    (cuspCondition₂ c K b.2.2.1 v) (ha v).1 (fun χ kχ => by
      have := (ha v).2 χ kχ
      unfold AutomorphicTensorProduct.isobaricTwistedLocalGamma at this
      rwa [cuspidalSupport_one] at this) (nu _ s) (nu_cont s)
  rw [NN, FF_trivial_eq_count, key, rankinSelbergPoleOrder_zero, (b.2.2.2.2.2 v).2.1, Multiset.map_map mirrorClass mirrorClass,
    Multiset.map_congr (f := mirrorClass ∘ mirrorClass) (g := fun a => a) rfl fun a _ => LocalHarmonicAnalysis.ClassTwistDual.mirrorClass_mirrorClass a, Multiset.map_id']

variable (P : Ideal (𝓞 Qb)) (hP : P.IsMaximal)
theorem nu_eq (z : ℂ) : nu (PolarisedDeformation.pt k P hP) z = nu (ptV k (PolarisedDeformation.pt k P hP).v) z :=
  MonoidHom.ext fun a => Units.ext ((AutomorphicRepresentationsGL.Lc.om_eq_norm_cpow (x := PolarisedDeformation.pt k P hP) z a).trans (AutomorphicRepresentationsGL.Lc.om_eq_norm_cpow (x := ptV k (PolarisedDeformation.pt k P hP).v) z a).symm)
theorem sP_eq_cuspidalSupport (A : Isob k) : sP A P hP = (isobaricSupport A (PolarisedDeformation.pt k P hP).v : Multiset (Cl (ptV k (PolarisedDeformation.pt k P hP).v))) := rfl
theorem ip_eq_at_pt (S T : Multiset (Cl (PolarisedDeformation.pt k P hP))) : ip (x := PolarisedDeformation.pt k P hP) S T = ip (x := ptV k (PolarisedDeformation.pt k P hP).v) S T := rfl
theorem tw_eq' (μ : Chr (PolarisedDeformation.pt k P hP)) : tw (x := PolarisedDeformation.pt k P hP) μ = tw (x := ptV k (PolarisedDeformation.pt k P hP).v) μ := rfl
theorem nn_pt (c : St_chars) (K : CompatibilityPrerequisites) {A B Z : Isob k} (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) (uZ : AutomorphicTensorProduct.Unit Z) (h : AutomorphicTensorProduct.IsWeakTensorProduct₂ A (dualI B) Z)
    (s : ℂ) : NN Z (PolarisedDeformation.pt k P hP).v s = ip ((sP A P hP).map (tw (nu _ s))) (sP B P hP) := by
  rw [nu_eq, ip_eq_at_pt, tw_eq']
  exact nn_eq c K uA uB uZ h _ s
theorem sP_twI_eq_map_tw (c : St_chars) (K : CompatibilityPrerequisites) {B : Isob k} (uB : AutomorphicTensorProduct.Unit B) {η : Hecke k} (u : UH η) :
    sP (twI η B) P hP = (sP B P hP).map (tw (x := PolarisedDeformation.pt k P hP) (η.loc (PolarisedDeformation.pt k P hP).v)) :=
  (((c K).1 k η B u uB).2.2.2.2.2 (PolarisedDeformation.pt k P hP).v).1
theorem hq_eq (η : Hecke k) : hq η P = chQ (PolarisedDeformation.pt k P hP) (η.loc (PolarisedDeformation.pt k P hP).v) := dif_pos hP
theorem ex_hecke (c : St_chars) (K : CompatibilityPrerequisites) (v : AutomorphicTensorProduct.Pl k) (ξ : Chr (ptV k v)) (h : Continuous ξ) (h' : IsOfFinOrder ξ) :
    ∃ η : Hecke k, UH η ∧ lch η v = ξ := by
  have e : Function.update (fun w : AutomorphicTensorProduct.Pl k => (1 : Chr (ptV k w))) v ξ v = ξ := Function.update_self ..
  obtain ⟨η, u, -, l⟩ := (c K).2.2.1 k {v} (Function.update (fun w : AutomorphicTensorProduct.Pl k => (1 : Chr (ptV k w))) v ξ) fun w hw => by
    rw [Finset.mem_singleton] at hw
    subst hw
    rw [e]
    exact ⟨h, h'⟩
  exact ⟨η, u, (l v (Finset.mem_singleton_self v)).trans e⟩
end Iso

open LocalLanglandsTheory.Iso in
theorem henniartIsometry_holds : HenniartIsometry := by
  intro _ c K F L h2 h3 k _ A B i ω uA uB kω
  obtain ⟨ξ, z, kξ, fξ, rfl⟩ := ((c K).2.2.2 (F.pt k i)).1 ω kω
  obtain ⟨η, u, e⟩ := ex_hecke c K (F.pt k i).v ξ kξ fξ
  have e' : η.loc (F.pt k i).v = ξ := e
  obtain ⟨u1, uB', -, t, -⟩ := (c K).1 k η B u uB
  have uD := ((c K).1 k η _ u uB').2.2.1
  obtain ⟨⟨Z, uZ, hZ⟩, m⟩ := (L k).ten A (dualI (twI η B)) uA uD
  have a1 : F.Θ k (twI η B) i = F.Θ k B i * chQ (F.pt k i) ξ := by
    rw [((L k).ten B (isobaricOfHecke η) uB u1).2 _ i uB' t, (h3 k).1 η i u, hq_eq _ (F.max i)]
    exact congrArg (fun μ => F.Θ k B i * chQ (F.pt k i) μ) e'
  have a2 : sP (twI η B) (F.P i) (F.max i) = (sP B (F.P i) (F.max i)).map (tw ξ) :=
    (sP_twI_eq_map_tw _ _ c K uB u).trans (congrArg (fun μ => (sP B (F.P i) (F.max i)).map (tw (x := F.pt k i) μ)) e')
  have a3 := h2 k Z i (-z) uZ
  rw [m Z i uZ hZ, (L k).dual _ i uB', a1] at a3
  rw [mul_dual_mul_chQ_mul_nu K.galA _ _ kξ, ip_map_tw_mul, ← nu_neg, ← a2]
  exact (nn_pt _ _ c K uA uB' uZ hZ (-z)).symm.trans a3

end LocalLanglandsTheory
