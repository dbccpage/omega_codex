import Gln.Reciprocity.RegularWeight.Statements.WeightChange.OneParameterDatum

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

open ChangeOfWeight ChangeOfWeight.T
noncomputable section
namespace SemistableCompatibility.ParahoricLifting.T
def SwapPathChain : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ}
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Dn : ℕ → Set G) {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp]
  (F : FixedWeightSetting E m q k D U A'.R Δ Tp) (r δ Ks : ℕ) (X : Fin (Ks + 1) → WeightStepData F r)
  (Sw : Fin (Ks + 1) → (Tp → Ql l) → (Tp → Ql l) → Prop) (c₀ : G)
  (hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L) (a : (ℕ → G) → OE E) (ε₀ : ℝ) (a₀ a₁ : OPt F.A₀)
  (Js Je : Ideal D.R₀.R) (cs ce d : ℕ) (gs ge : F.𝒜.𝔇.Tr l) (zs : F.𝒜.𝔇.Tr l →+* Ql l) (ξs ξR : OPt F.Z.R)
  (Swe : (Tp → Ql l) → (Tp → Ql l) → Prop) (uR : Tp → Ql l),
  (F.upd ((X 0).Vp 0) Js cs d gs).Ok ex Q Dn δ c₀ a ε₀ →
  (F.upd ((X 0).Vp 0) Js cs d gs).At ex Q Dn c₀ hc a ε₀ zs ξs a₀ →
  Chain F.ϖ cs F.N Js d (F.jΛ.comp (F.xΛ.comp F.Z.f)) (ξs.comp F.Z.f, a₀) (((X 0).dg 0).comp (X 0).ιR, a₀) →
  Good F.𝒜.𝒦 ((X 0).Vp 0) (RingHom.ker zs) δ → (X 0).c ≤ cs - F.b →
  (∀ (ξ : OPt F.Z.R) (z : F.𝒜.𝔇.Tr l →+* Ql l), ξ.comp F.Z.f = ((X 0).dg 0).comp (X 0).ιR → F.Near a₀ (X 0).c ξ →
    F.HeckeGaloisLinkedPlain Dn z (OPt.pt ξ) → Good F.𝒜.𝒦 ((X 0).Vp 0) (RingHom.ker z) δ →
    Relation.ReflTransGen (Sw 0) (fun t => z (F.𝒜.𝔇.utT l t)) fun t => (((X 0).dg 0 ((X 0).bR t) : OE E) : Ql l)) →
  (∀ s, ((X s).W ex Q Dn a₀).Hyp δ c₀ hc a ε₀ ∧ (X s).PlainStepCompatibility a₀ δ ∧ F.MovesPreserveGood ((X s).Vp 0) (Sw s) δ) →
  (∀ s : Fin Ks, ((X s.castSucc).dg 1).comp (X s.castSucc).ιR = ((X s.succ).dg 0).comp (X s.succ).ιR ∧
    (X s.castSucc).Vp 1 = (X s.succ).Vp 0 ∧ (X s.succ).c ≤ (X s.castSucc).c - F.b ∧
    Relation.ReflTransGen (Sw s.succ) (fun t => (((X s.castSucc).dg 1 ((X s.castSucc).bR t) : OE E) : Ql l))
      fun t => (((X s.succ).dg 0 ((X s.succ).bR t) : OE E) : Ql l)) →
  F.MovesPreserveGood ((X (Fin.last Ks)).Vp 1) Swe δ →
  Relation.ReflTransGen Swe (fun t => (((X (Fin.last Ks)).dg 1 ((X (Fin.last Ks)).bR t) : OE E) : Ql l)) uR →
  (F.upd ((X (Fin.last Ks)).Vp 1) Je ce d ge).Ok ex Q Dn δ c₀ a ε₀ → ce ≤ (X (Fin.last Ks)).c - F.b →
  (∀ (ξ : OPt F.Z.R) (z : F.𝒜.𝔇.Tr l →+* Ql l),
    ξ.comp F.Z.f = ((X (Fin.last Ks)).dg 1).comp (X (Fin.last Ks)).ιR → F.Near a₀ ce ξ → F.HeckeGaloisLinkedPlain Dn z (OPt.pt ξ) →
    (∀ t, z (F.𝒜.𝔇.utT l t) = uR t) →
    F.𝒜.𝒦.Sup (RingHom.ker z) ((X (Fin.last Ks)).Vp 1) →
    (F.upd ((X (Fin.last Ks)).Vp 1) Je ce d ge).At ex Q Dn c₀ hc a ε₀ z ξ a₀) →
  F.Near a₁ ce ξR →
  Chain F.ϖ ce F.N Je d (F.jΛ.comp (F.xΛ.comp F.Z.f))
    (((X (Fin.last Ks)).dg 1).comp (X (Fin.last Ks)).ιR, a₀) (ξR.comp F.Z.f, a₁) →
  ∃ (P : Ideal (F.𝒜.𝔇.Tr l)) (_ : P.IsPrime) (zR : F.𝒜.𝔇.Tr l →+* Ql l),
    F.𝒜.𝒦.Sup P ((X (Fin.last Ks)).Vp 1) ∧ ge ∉ P ∧ P ≤ RingHom.ker zR ∧ F.HeckeGaloisLinkedPlain Dn zR (OPt.pt ξR)
end SemistableCompatibility.ParahoricLifting.T
