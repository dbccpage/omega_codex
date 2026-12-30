import Gln.Reciprocity.LocalLanglands.CuspidalSupport.HenniartIsometry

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
namespace CuspidalSupportCharacter₂
open LocalLanglandsTheory.Iso
open AutomorphicComparison (Rp GLv)

section
variable {x : Pt} {ψ : AddChar x.K Circle} {𝓑 : Set (SupportCharacterPair x)} {S : Multiset (Cl x)} {n : ℕ} {θ : GQ → ℂ}
theorem ip_map_tw_eq_m1 (A : GaloisWeilCharacterProperties) (I : LocalLanglandsCorrespondence.Iso) (Pr : Pre ψ 𝓑) (h : IC x n θ)
    (hb : ∀ p ∈ 𝓑, ∀ ω : Chr x, Continuous ω → ip S (p.1.map (tw ω)) = m1 x (θ * dv (p.2 * chQ x ω))) {p : SupportCharacterPair x} (s : Sp 𝓑 p) :
    ∀ ω : Chr x, Continuous ω → ip S (p.1.map (tw ω)) = m1 x (θ * dv (p.2 * chQ x ω)) := by
  have ok : ∀ {p : SupportCharacterPair x}, Sp 𝓑 p → Ok p := fun s => (I x ψ 𝓑 Pr _ s).1
  have split : ∀ (q r : SupportCharacterPair x), Ok q → Ok r → ∀ ω : Chr x, Continuous ω →
      m1 x (θ * dv ((q + r).2 * chQ x ω)) = m1 x (θ * dv (q.2 * chQ x ω)) + m1 x (θ * dv (r.2 * chQ x ω)) := fun q r o o' ω c => by
    rw [← m1_add A (characterCondition_mul A h (ic_dual A (characterCondition_mul A o.2 (ic_chQ₂ A c)))) (characterCondition_mul A h (ic_dual A (characterCondition_mul A o'.2 (ic_chQ₂ A c)))), Prod.snd_add, add_mul, dualCharacter_add,
      mul_add]
  induction s with
  | base p m => exact hb p m
  | zero =>
    intro ω _
    have e : θ * dv ((0 : SupportCharacterPair x).2 * chQ x ω) = 0 := funext fun g => by simp [dv]
    rw [e, (A x 0 0 0 0).2.2.2.1]
    simp
  | add p q sp sq ihp ihq =>
    intro ω c
    rw [split p q (ok sp) (ok sq) ω c, Prod.fst_add, Multiset.map_add, classScalarProduct_add_right, ihp ω c, ihq ω c]
  | tw p ν kν _ ih =>
    intro ω c
    show ip S ((p.1.map (tw ν)).map (tw ω)) = m1 x (θ * dv (p.2 * chQ x ν * chQ x ω))
    rw [map_tw, mul_assoc p.2, ← chQ_mul_of_continuous A ω kν, mul_comm ω ν]
    exact ih _ (kν.mul c)
  | canc p q _ sq o ihpq ihq =>
    intro ω c
    have a := ihpq ω c
    rw [split p q o (ok sq) ω c, Prod.fst_add, Multiset.map_add, classScalarProduct_add_right, ihq ω c] at a
    exact Nat.add_right_cancel a
theorem ex_supp (A : GaloisWeilCharacterProperties) (C : IrreducibleCharSingleClass) (Pr : Pre ψ 𝓑) (Sn : Span 𝓑) (h : IC x n θ) : ∃ L, Sp 𝓑 (L, θ) := by
  obtain ⟨M, hM, rfl, -⟩ := ((A x n 0 θ 0).1 h).2.2.2.1
  clear h
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, by rw [Multiset.map_zero, Multiset.sum_zero]; exact Sp.zero⟩
  | cons e M ih =>
    obtain ⟨L, l⟩ := ih fun e' m => hM e' (Multiset.mem_cons_of_mem m)
    obtain ⟨a, sa, -⟩ := (C x ψ 𝓑 Pr Sn).1 _ _ (hM e (Multiset.mem_cons_self e M))
    refine ⟨{a} + L, ?_⟩
    rw [Multiset.map_cons, Multiset.sum_cons]
    exact Sp.add _ _ sa l
theorem sp_of_inner_eq (A : GaloisWeilCharacterProperties) (I : LocalLanglandsCorrespondence.Iso) (C : IrreducibleCharSingleClass) (Pr : Pre ψ 𝓑) (Sn : Span 𝓑) (h : IC x n θ)
    (hb : ∀ p ∈ 𝓑, ∀ ω : Chr x, Continuous ω → ip S (p.1.map (tw ω)) = m1 x (θ * dv (p.2 * chQ x ω)))
    (hs : ip S (S.map (tw 1)) = m1 x (θ * dv (θ * chQ x 1))) : Sp 𝓑 (S, θ) := by
  obtain ⟨L, l⟩ := ex_supp A C Pr Sn h
  have a : ip S (L.map (tw 1)) = m1 x (θ * dv (θ * chQ x 1)) := ip_map_tw_eq_m1 A I Pr h hb l 1 continuous_const
  have b : ip L L = m1 x (θ * dv θ) := ((I x ψ 𝓑 Pr _ l).2.2 _ l).2
  rw [map_twist_one, mul_chQ_one₂ A h] at a hs
  rw [eq_of_classScalarProduct_eq (hs.trans a.symm) (a.trans b.symm)]
  exact l
theorem unr_cont (χ : Chr x) (h : ∀ u : x.Kˣ, Valued.v (u : x.K) = 1 → χ u = 1) : Continuous χ :=
  continuous_of_continuousAt_one χ ((continuousAt_const (y := (1 : ℂˣ))).congr
    (Filter.mem_of_superset ((WeilDeligneTheory.E.F.isOpen_localUnits x.v).mem_nhds (one_mem _)) fun u hu => (h u (WeilDeligneTheory.E.F.mem_localUnits_iff_valued.1 hu)).symm))
end

variable {k : Fld} [NumberField k]
theorem glob (g : SimpleTraceFormula.SupercuspidalGlobalises) (v : AutomorphicTensorProduct.Pl k) (a : Cl (ptV k v)) (ha : Cu a) :
    ∃ (π : CF k) (χ : Chr (ptV k v)), π.f.Unitary ∧ Continuous χ ∧ (isobaricSupport {π} v).map (tw χ) = {a} := by
  have ha' := ha
  obtain ⟨m, σ, sc, rfl⟩ := ha'
  let ρ : ∀ w : AutomorphicTensorProduct.Pl k, Rp (GLv (Fin m) w) := Function.update (fun w => Classical.arbitrary _) v σ
  have ρv : ρ v = σ := Function.update_self ..
  have hm : 0 < m := sc.1
  obtain ⟨π, -, un, ut, -⟩ := g k m 1 {v} ρ hm one_pos ⟨v, by simp⟩ (fun w hw => by
    rw [Finset.mem_singleton] at hw; subst hw; rw [ρv]; exact sc)
  obtain ⟨χ, hχ, iso⟩ := ut v (by simp)
  rw [ρv] at iso
  have c : Continuous (χ : Chr (ptV k v)) := unr_cont (x := ptV k v) χ hχ
  have e : localComponentClass π v = tw (x := ptV k v) χ (cl σ) := by
    rw [BaseChangeAndInduction.tw_cl]
    exact LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso iso
  refine ⟨cf π hm, (χ : Chr (ptV k v))⁻¹, un, c.inv, ?_⟩
  have e' : isobaricSupport {cf π hm} v = supp (localComponentClass π v) := by simp only [isobaricSupport, Multiset.singleton_bind]
  rw [e', e, (ha.tw c).supp, Multiset.map_singleton]
  exact congrArg _ (tw_inv (x := ptV k v) χ _)

variable (P : Ideal (𝓞 Qb)) (hP : P.IsMaximal)
theorem glob_pt (g : SimpleTraceFormula.SupercuspidalGlobalises) (a : Cl (PolarisedDeformation.pt k P hP)) (ha : Cu a) :
    ∃ (π : CF k) (χ : Chr (PolarisedDeformation.pt k P hP)), π.f.Unitary ∧ Continuous χ ∧ (sP {π} P hP).map (tw χ) = {a} :=
  glob g (PolarisedDeformation.pt k P hP).v a ha
theorem chP_eq_sum_cuspidalSupport (K : CompatibilityPrerequisites) (A : Isob k) : chP (PolarisedDeformation.pt k P hP) (finiteParameter (PolarisedDeformation.pt k P hP) A) = ((sP A P hP).map (wc (PolarisedDeformation.pt k P hP))).sum := by
  unfold sP finiteParameter
  rw [Multiset.map_bind, Multiset.sum_bind, chP, Multiset.map_bind, Multiset.sum_bind]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun π _ => ?_)
  have g := K.inn.glob k _ π.f (PolarisedDeformation.pt k P hP).v π.2
  exact (K.recS K.supercuspidalCorrespondence₅ (PolarisedDeformation.pt k P hP)).1 _ (π.f.loc (PolarisedDeformation.pt k P hP).v) (ψv (k := k) (PolarisedDeformation.pt k P hP).v) π.2 g.2.2.1 g.1 g.2.1
end CuspidalSupportCharacter₂

open LocalLanglandsTheory.CuspidalSupportCharacter₂ in
theorem cuspidalSupportCharacter_holds : CuspidalSupportCharacter := by
  intro _ K Sn F L h3 h4 k _ A i uA
  have Pr := K.preG k (F.P i) (F.max i)
  have mem : ∀ Y : Isob k, AutomorphicTensorProduct.Unit Y → Sp (LocalLanglandsCorrespondence.Fam k (F.P i) (F.max i)) (sP Y (F.P i) (F.max i), F.Θ k Y i) := fun Y uY => by
    refine sp_of_inner_eq K.galA K.iso K.corE Pr (Sn k _ _) ((L k).ic Y i uY) ?_ (h4 k Y Y i 1 uY uY continuous_const)
    rintro _ ⟨B, G, R, rfl⟩ ω c
    have := h4 k Y B i ω uY R.1 c
    rw [(h3 k).2.2 B G R i] at this
    exact this
  have tot : Tot (LocalLanglandsCorrespondence.Fam k (F.P i) (F.max i)) := fun a ha => by
    obtain ⟨π, χ, u, c, e⟩ := glob_pt _ _ K.glob a ha
    have := Sp.tw _ χ c (mem {π} fun π' m => Multiset.mem_singleton.1 m ▸ u)
    unfold twP at this
    rw [e] at this
    exact ⟨_, this⟩
  exact (K.recI K.supercuspidalCorrespondence₅ _ _ _ Pr (Sn k _ _) tot _ (mem A uA)).2.trans (chP_eq_sum_cuspidalSupport _ _ K A).symm

end LocalLanglandsTheory
