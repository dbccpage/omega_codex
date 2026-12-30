import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Purity
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.LocalGlobalCompatibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Crystallinity
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.ResidualFields
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.Statement
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineRings.LiftingStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false

noncomputable section
namespace FramedDeformation.CrystallineLiftingExtension
variable {p n : ℕ} [Fact p.Prime]

theorem ext_j {K : Fld} (ι : Ql p ≃+* ℂ) (τ : K →+* ℂ) :
    ∃ j : Qb →+* Ql p, PolarisedDeformation.rsC K (ι.toRingHom.comp j) = τ := by
  obtain ⟨φ, hφ⟩ := AutomorphicRepresentationsGL.exists_ext K τ
  refine ⟨ι.symm.toRingHom.comp φ, ?_⟩
  rw [← hφ]
  ext x
  simp [PolarisedDeformation.rsC]

theorem ra (hn : 1 < n) {K : Fld} [NumberField K] (ι : Ql p ≃+* ℂ) {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)}
    {π : Cusp K (Fin n)} (A : DeRhamReciprocity.Aut K ι (AutomorphyLifting.E.hf n) μ r π) : π.IsRegularAlgebraic := by
  apply AutomorphyLifting.E.IsobaricFrobeniusEigenvalues.regularAlgebraic_of_inf_eq_map_nodup π
  · intro τ
    obtain ⟨j, e⟩ := ext_j ι τ
    rw [← e, A.inf j, Multiset.card_map, (A.reg j).2]
  · intro τ
    obtain ⟨j, e⟩ := ext_j ι τ
    refine ⟨(μ j).map fun a => (n : ℤ) - 1 - a,
      (A.reg j).1.map fun a b h => by omega, ?_⟩
    rw [← e, A.inf j, Multiset.map_map]
    congr 1
    funext a
    simp only [Function.comp, AutomorphyLifting.E.hf]
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
    ring

end FramedDeformation.CrystallineLiftingExtension
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false

noncomputable section
namespace FramedDeformation.WeightSetMembership
variable {p : ℕ} [Fact p.Prime]

theorem mem_mu {m : ℕ} {K : Fld} [NumberField K] (ι : Ql p ≃+* ℂ) {μ : HodgeTateWeightFamily p} {r : Rep (m + 1) (Ol p)}
    {π : Cusp K (Fin (m + 1))} (A : DeRhamReciprocity.Aut K ι (AutomorphyLifting.E.hf (m + 1)) μ r π) {a : (K →+* ℂ) → Fin (m + 1) → ℤ}
    (wa : π.Wt a) (j : Qb →+* Ql p) (i : Fin (m + 1)) :
    ∃ y ∈ μ j, y = a (PolarisedDeformation.rsC K (ι.toRingHom.comp j)) i + m - i := by
  have h : (-((a (PolarisedDeformation.rsC K (ι.toRingHom.comp j)) i : ℂ) + AutomorphicRepresentationsGL.rhoB (m + 1) i)) ∈
      π.inf (PolarisedDeformation.rsC K (ι.toRingHom.comp j)) := by
    rw [(wa _).2]
    exact Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, rfl⟩
  rw [A.inf j, Multiset.mem_map] at h
  obtain ⟨y, hy, hye⟩ := h
  refine ⟨y, hy, ?_⟩
  have : (y : ℂ) = ((a (PolarisedDeformation.rsC K (ι.toRingHom.comp j)) i + m - i : ℤ) : ℂ) := by
    simp only [AutomorphicRepresentationsGL.rhoB, AutomorphyLifting.E.hf] at hye
    push_cast at hye ⊢
    linear_combination (-1 : ℂ) * hye
  exact_mod_cast this

end FramedDeformation.WeightSetMembership

namespace FramedDeformation
open FramedDeformation.WeightSetMembership
theorem crBox_of (h4 : CrystallineBox.CrystallineAnyWeight) : DeRhamReciprocity.CrystallineOverP₂ := by
  intro p n _ ι K _ μ r π hn fd A irr P hP hl hS
  obtain ⟨a, wa⟩ := FramedDeformation.CrystallineLiftingExtension.ra hn ι A
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨-, cm, hcj⟩ := A.conjSelfDual₂
  obtain ⟨rep, B, hB⟩ := A.att
  let v : UnitarySimilitudeShimura.Over K (PolarisedDeformation.pt K P hP).v := ⟨P, hP, rfl⟩
  have hw : (PolarisedDeformation.pt K P hP).v ∈ UnitaryTraceFormula.ovP K p := (UnitarySimilitudeShimura.Cg.nat_over v p).2 hl
  obtain ⟨_, hs⟩ := hS
  obtain ⟨c, M, hM, hMw⟩ := h4 K p ι m π a r (by omega) ⟨⟨a, wa⟩, hcj⟩ wa rep (Crystallinity.ResidualFieldFrobenius.semis irr)
    (AutomorphyLifting.E.CrystallinityTowerBaseChange.ae_frob ι B hB) _ v hw hs
  refine ⟨c, M, hM, fun j hj x hx => ?_⟩
  obtain ⟨w1, w2⟩ := hMw j hj x hx
  obtain ⟨y1, hy1, e1⟩ := mem_mu ι A wa j (Fin.last m)
  obtain ⟨y0, hy0, e0⟩ := mem_mu ι A wa j 0
  have ee : PolarisedDeformation.rsC K (ι.toRingHom.comp j) = ι.toRingHom.comp (j.comp (algebraMap K Qb)) := rfl
  rw [ee] at e1 e0
  simp only [Fin.val_last, Fin.val_zero] at e1 e0
  exact ⟨⟨y1, hy1, by rw [e1]; push_cast; linarith [w1]⟩, ⟨y0, hy0, by rw [e0]; push_cast; linarith [w2]⟩⟩
end FramedDeformation

end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false

noncomputable section
namespace FramedDeformation.IrreducibleOfSpan

theorem box (h : CrystallineBox.CrystallineAnyWeight) {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] (ι : Ql l ≃+* ℂ)
    {wt : (K →+* ℂ) → Fin n → ℤ} {lo hi : ℤ} (hb : ∀ τ i, lo ≤ wt τ i ∧ wt τ i + n ≤ hi)
    {π : Cusp K (Fin n)} {R : Rep n (Ol l)} (h1 : 1 < n) (cs : PolarisedDeformation.IsUnitaryConjSelfDual π) (w : π.Wt wt)
    (att : AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf n) R) (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R))
    {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) (hS : PolarisedDeformation.Sph π P) :
    AutomorphyLifting.X.IsCrystallineWeightsIn n lo hi K P R := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨-, cm, hcj⟩ := cs
  obtain ⟨rep, B, hB⟩ := att
  have hm : 0 < m := by omega
  let v : UnitarySimilitudeShimura.Over K (PolarisedDeformation.pt K P hP).v := ⟨P, hP, rfl⟩
  have hw : (PolarisedDeformation.pt K P hP).v ∈ UnitaryTraceFormula.ovP K l := (UnitarySimilitudeShimura.Cg.nat_over v l).2 hl
  obtain ⟨_, hs⟩ := hS
  obtain ⟨c, M, hM, hMw⟩ := h K l ι m π wt R hm ⟨⟨wt, w⟩, hcj⟩ w rep ss
    (AutomorphyLifting.E.CrystallinityTowerBaseChange.ae_frob ι B hB) _ v hw hs
  refine ⟨c, M, hM, fun j hj x hx => ?_⟩
  obtain ⟨w1, w2⟩ := hMw j hj x hx
  have h3 := (hb (ι.toRingHom.comp (j.comp (algebraMap K Qb))) (Fin.last m)).1
  have h4 := (hb (ι.toRingHom.comp (j.comp (algebraMap K Qb))) 0).2
  push_cast at h4 ⊢
  constructor <;> omega

theorem irr_of_span {l m : ℕ} [Fact l.Prime] {H : Subgroup G} {r : Rep m (Ql l)} {S : Set G}
    (hS : S ⊆ H) (h : Submodule.span (Ql l) ((fun g => (r g).val) '' S) = ⊤) : Irr H r := by
  intro V hV
  by_cases hb : V = ⊥
  · exact Or.inl hb
  right
  have key : ∀ X ∈ Submodule.span (Ql l) ((fun g => (r g).val) '' S), ∀ v ∈ V, X *ᵥ v ∈ V := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      exact fun v hv => hV g (hS hg) v hv
    | zero => intro v _; simp
    | add x y _ _ hx hy => intro v hv; rw [Matrix.add_mulVec]; exact V.add_mem (hx v hv) (hy v hv)
    | smul a x _ hx => intro v hv; rw [Matrix.smul_mulVec]; exact V.smul_mem a (hx v hv)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra c
    push Not at c
    exact hv0 (funext c)
  rw [eq_top_iff]
  intro u _
  have e : (Matrix.vecMulVec u (Pi.single i (v i)⁻¹)) *ᵥ v = u := by
    ext a
    simp [Matrix.mulVec, Matrix.vecMulVec, dotProduct, Pi.single_apply, hi]
  rw [← e]
  exact key _ (h ▸ Submodule.mem_top) v hv

theorem semis_of_span {l m : ℕ} [Fact l.Prime] {H : Subgroup G} {r : Rep m (Ql l)} {S : Set G}
    (hS : S ⊆ H) (h : Submodule.span (Ql l) ((fun g => (r g).val) '' S) = ⊤) : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H r :=
  Crystallinity.ResidualFieldFrobenius.semis (irr_of_span hS h)

end FramedDeformation.IrreducibleOfSpan
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false

noncomputable section
namespace FramedDeformation
open FramedDeformation.IsBracketStable

theorem crystalline_lifting_of_tower (h0 : T.PolarisedLiftingPotCrystalline) (hF : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage) (hA : AutomorphyLifting.E.At) (hU : PolarisedDeformation.K.Up) (hFl : PolarisedDeformation.K.Fl)
    (t1 : IsBracketStable.T.AllowedTowerExists) (t2 : IsBracketStable.T.PolarizedGaloisHypotheses) (t3 : IsBracketStable.T.BaseChangeToTowerField) (t4 : IsBracketStable.T.LiftingConclusionOverTower) :
    DeRhamReciprocity.AutomorphyLiftingStatement₂ DeRhamReciprocity.potCrystallineLocalTheory True False := by
  intro p n _ ι K Y _ μ R R' π' hn fd mu av rep unr aut sph pol cg span off rel geo
  have H : Hyp p n ι K Y μ R R' π' := ⟨hn, fd, mu, av, rep, unr, aut, sph trivial, pol, cg, span, off, rel,
    geo.imp fun ν h => ⟨h.1, h.2.1⟩⟩
  obtain ⟨L, _, ext, tw, bf, kp⟩ := t1 hF hFl p n ι K Y μ R R' π' H
  have p0 := t2 p n ι K Y L μ R R' π' H (TowerRegularityDescent.le_of_fieldTower tw) bf.fd.1.fd kp
  have irr : Irr (Gal L) (gen R') :=
    IrreducibleOfSpan.irr_of_span (fun h hh => (Subgroup.mem_inf.1 hh.1).1) p0.big'
  obtain ⟨π'', A, sphL⟩ := t3 hA hU p n ι K Y L μ R R' π' H tw bf.fd irr
  obtain ⟨wt, hwt⟩ := CrystallineLiftingExtension.ra hn ι A
  have wm : ∀ j : Qb →+* Ql p, (Finset.univ.val.map fun i : Fin n =>
      -((wt (rsC L (ι.toRingHom.comp j)) i : ℂ) + AutomorphicRepresentationsGL.rhoB n i)) =
      (μ j).map fun a : ℤ => ((AutomorphyLifting.E.hf n : ℤ) : ℂ) / 2 - (a : ℂ) := fun j => by
    rw [← (hwt _).2, A.inf j]
  have sd : Seed False L ι wt π'' R' :=
    ⟨hn, bf, A.conjSelfDual₂, hwt, A.att, fun P hP hl => by simpa [Lvl] using sphL P hP hl⟩
  have relA : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → RelAt P R R' := fun P hP hl => by
    obtain ⟨j, hj⟩ := (PadicHodge.trans p).ex P hP hl
    exact ⟨j, hj, rel P j hP hl hj⟩
  obtain ⟨cc, -⟩ := h0 p n L ι wt π'' R R' sd p0 relA
  obtain ⟨L', i', π, a, b, c⟩ := t4 hA hU hFl p n ι K Y L μ R wt hn fd av ext tw aut.reg p0.rep wm cc
  exact ⟨L', i', π, a, b, fun _ => c⟩

end FramedDeformation

end
end
section

namespace FramedDeformation

theorem crystalline_lifting_of (h0 : T.PolarisedLiftingPotCrystalline) (hF : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage) (hA : AutomorphyLifting.E.At) (hU : PolarisedDeformation.K.Up) (hFl : PolarisedDeformation.K.Fl) :
    DeRhamReciprocity.AutomorphyLiftingStatement₂ DeRhamReciprocity.potCrystallineLocalTheory True False :=
  crystalline_lifting_of_tower h0 hF hA hU hFl IsBracketStable.brTower_holds polarizedGaloisHypotheses_holds IsBracketStable.brBase_holds IsBracketStable.brEnd_holds

end FramedDeformation

end
