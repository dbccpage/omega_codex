import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.StalkCriterion
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Specialization
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.StrictlyHenselianDomains
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.ExtensionByZero
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.DimensionOne
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.FieldExtensionLimit
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.EtaleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.LocalPurity
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ExtensionByZeroFrames
variable {Λ : Type} [CommRing Λ]

theorem extensionFrame_comp {G Γ G' W : SmallScheme₂} {jΓ : Γ ⟶ G} {JG : D Λ G} (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG) {g' : G' ⟶ G}
    {J' : D Λ G'} {ψ : DerivedArrowOver g' 0 J' JG} (hψ : ψ.IsCartesianOfDegree) (a : W ⟶ Γ) (a' : W ⟶ G') (h : a' ≫ g' = a ≫ jΓ) :
    (frS eG ψ a a' h).comp ψ (a ≫ jΓ) 0 h = (DerivedArrowOver.u a).comp eG (a ≫ jΓ) 0 :=
  Classical.epsilon_spec (p := fun r : DerivedArrowOver a' 0 (done Λ W) J' => r.comp ψ (a ≫ jΓ) 0 h = (DerivedArrowOver.u a).comp eG (a ≫ jΓ) 0)
    ((hψ.bij a' (a ≫ jΓ) h 0 0 (add_zero 0) _).2 _)

theorem extensionFrame_unique {G Γ G' W : SmallScheme₂} {jΓ : Γ ⟶ G} {JG : D Λ G} (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG) {g' : G' ⟶ G}
    {J' : D Λ G'} {ψ : DerivedArrowOver g' 0 J' JG} (hψ : ψ.IsCartesianOfDegree) (a : W ⟶ Γ) (a' : W ⟶ G') (h : a' ≫ g' = a ≫ jΓ)
    (r : DerivedArrowOver a' 0 (done Λ W) J') (hr : r.comp ψ (a ≫ jΓ) 0 h = (DerivedArrowOver.u a).comp eG (a ≫ jΓ) 0) :
    r = frS eG ψ a a' h :=
  (hψ.bij a' (a ≫ jΓ) h 0 0 (add_zero 0) _).1 (hr.trans (extensionFrame_comp eG hψ a a' h).symm)

theorem extensionFrame_act_congr {G Γ G' W : SmallScheme₂} {jΓ : Γ ⟶ G} {JG : D Λ G} (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG) {g' : G' ⟶ G}
    {J' : D Λ G'} (ψ : DerivedArrowOver g' 0 J' JG) (a : W ⟶ Γ) {a' a'' : W ⟶ G'} (e : a' = a'') (h : a' ≫ g' = a ≫ jΓ)
    (h' : a'' ≫ g' = a ≫ jΓ) (v : EtaleHypercohomology J' 0) :
    (frS eG ψ a a' h).act v 0 = (frS eG ψ a a'' h').act v 0 := by
  subst e; rfl

theorem extensionFrame_act_act {G Γ G1 G2 W : SmallScheme₂} {jΓ : Γ ⟶ G} {JG : D Λ G} (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG) {g1 : G1 ⟶ G}
    {g2 : G2 ⟶ G} {J1 : D Λ G1} {J2 : D Λ G2} {ψ1 : DerivedArrowOver g1 0 J1 JG} {ψ2 : DerivedArrowOver g2 0 J2 JG} (hψ1 : ψ1.IsCartesianOfDegree)
    (hψ2 : ψ2.IsCartesianOfDegree) {e : G2 ⟶ G1} (he : e ≫ g1 = g2) (ι : DerivedArrowOver e 0 J2 J1) (hι : ι.comp ψ1 g2 0 he = ψ2)
    (a : W ⟶ Γ) (a2 : W ⟶ G2) (h2 : a2 ≫ g2 = a ≫ jΓ) (h1 : (a2 ≫ e) ≫ g1 = a ≫ jΓ) (v : EtaleHypercohomology J1 0) :
    (frS eG ψ2 a a2 h2).act (ι.act v 0) 0 = (frS eG ψ1 a (a2 ≫ e) h1).act v 0 := by
  rw [DerivedArrowOver.act_act (ef := a2 ≫ e) (a := 0) (b := 0) (d := 0) _ ι v rfl (by omega) (by omega) (by omega)]
  congr 1
  apply extensionFrame_unique eG hψ1
  rw [DerivedArrowOver.comp_assoc (fg := g2) (b := 0) _ ι ψ1 rfl he h1 (by omega) (by omega) (by omega), hι]
  exact extensionFrame_comp eG hψ2 a a2 h2

theorem sec_unique {G X G1 T : SmallScheme₂} {p : G ⟶ X} {g1 : G1 ⟶ G} {p1 : G1 ⟶ T} {x : T ⟶ X}
    (sq : IsPullback g1 p1 p x) {W : SmallScheme₂} (a a' : W ⟶ G1) (h1 : a ≫ p1 = a' ≫ p1) (h2 : a ≫ g1 = a' ≫ g1) :
    a = a' := sq.hom_ext h2 h1

theorem isWeight_of_one_baseChange {X G Γ : SmallScheme₂} {p : G ⟶ X} {jΓ : Γ ⟶ G} {JG : D Λ G} {eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG}
    {P Kx : D Λ X} {φ : DerivedArrowOver p 0 JG P} {u : DerivedArrowOver (𝟙 X) 0 Kx P} {Ω : Type} [Field Ω] {x : Sp Ω ⟶ X}
    {ε : DerivedArrowOver x 0 (done Λ (Sp Ω)) Kx} {m : (Sp Ω ⟶ Γ) → Λ} {G1 : SmallScheme₂} {g1 : G1 ⟶ G} {p1 : G1 ⟶ Sp Ω}
    {J1 : D Λ G1} {P1 : D Λ (Sp Ω)} {φ1 : DerivedArrowOver p1 0 J1 P1} {ψ1 : DerivedArrowOver g1 0 J1 JG} {χ1 : DerivedArrowOver x 0 P1 P}
    (hb1 : IsBC φ1 φ ψ1 χ1) {τ1 : DerivedArrowOver (𝟙 _) 0 (done Λ (Sp Ω)) P1} (hτ1 : τ1.comp χ1 x 0 = ε.comp u x 0)
    (H1 : ∀ w : EtaleHypercohomology P1 0, τ1.act w 0 = ∑ᶠ a : {a : Sp Ω ⟶ Γ // ∃ a' : Sp Ω ⟶ G1, a' ≫ p1 = 𝟙 _ ∧ a' ≫ g1 = a ≫ jΓ},
      m a.1 • (frS eG ψ1 a.1 (Classical.choose a.2) (Classical.choose_spec a.2).2).act (φ1.act w 0) 0) :
    IsStalkWeight jΓ eG φ u x ε m := by
  intro G2 g2 p2 J2 P2 φ2 ψ2 χ2 hb2 τ2 hτ2 w2
  let e := hb2.sq.isoIsPullback _ _ hb1.sq
  have he1 : e.hom ≫ g1 = g2 := IsPullback.isoIsPullback_hom_fst _ _ _ _
  have he2 : e.hom ≫ p1 = p2 := IsPullback.isoIsPullback_hom_snd _ _ _ _
  obtain ⟨θ, hθ⟩ := (hb1.c₂.bij (𝟙 _) x (Category.id_comp x) 0 0 (add_zero 0) P2).2 χ2
  have θcart : θ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by simp only at hθ; rw [hθ]; exact hb2.c₂) hb1.c₂
  have θacyc : θ.Acyc := ((DerivedArrowOver.isPush_iff_isCartesianOfDegree θ).2 θcart).acyc
  have hB : τ2.comp θ (𝟙 _) 0 = τ1 := by
    apply (hb1.c₂.bij (𝟙 _) x (Category.id_comp x) 0 0 (add_zero 0) _).1
    dsimp only at hθ ⊢
    rw [DerivedArrowOver.comp_assoc (fg := x) (b := 0) τ2 θ χ1 (Category.id_comp _) (Category.id_comp x) (Category.id_comp x)
      (by omega) (by omega) (by omega), hθ, hτ2, hτ1]
  obtain ⟨ι, hι⟩ := (hb1.c₁.bij e.hom g2 he1 0 0 (add_zero 0) J2).2 ψ2
  have hA : φ2.comp θ p2 0 = ι.comp φ1 p2 0 he2 := by
    apply (hb1.c₂.bij p2 (g2 ≫ p) hb2.sq.w.symm 0 0 (add_zero 0) _).1
    dsimp only at hθ hι ⊢
    rw [DerivedArrowOver.comp_assoc (fg := x) (b := 0) φ2 θ χ1 (Category.comp_id p2) (Category.id_comp x) hb2.sq.w.symm
      (by omega) (by omega) (by omega), hθ, hb2.w,
      DerivedArrowOver.comp_assoc (fg := g1 ≫ p) (b := 0) ι φ1 χ1 he2 hb1.sq.w.symm hb2.sq.w.symm (by omega) (by omega)
        (by omega), hb1.w,
      ← DerivedArrowOver.comp_assoc (ef := g2) (a := 0) ι ψ1 φ he1 rfl rfl (by omega) (by omega) (by omega), hι]
  obtain ⟨w1, rfl⟩ := (θacyc 0 0 (zero_add 0)).2 w2
  rw [DerivedArrowOver.act_act (ef := 𝟙 _) (a := 0) (b := 0) (d := 0) τ2 θ w1 (Category.id_comp _) (by omega) (by omega)
    (by omega), hB, H1]
  have hφ : φ2.act (θ.act w1 0) 0 = ι.act (φ1.act w1 0) 0 := by
    rw [DerivedArrowOver.act_act (ef := p2) (a := 0) (b := 0) (d := 0) φ2 θ w1 (Category.comp_id p2) (by omega) (by omega)
      (by omega), hA, ← DerivedArrowOver.act_act (ef := p2) (a := 0) (b := 0) (d := 0) ι φ1 w1 he2 (by omega) (by omega)
      (by omega)]
  simp_rw [hφ]
  have hiff : ∀ a : Sp Ω ⟶ Γ, (∃ a' : Sp Ω ⟶ G2, a' ≫ p2 = 𝟙 _ ∧ a' ≫ g2 = a ≫ jΓ) ↔
      ∃ a' : Sp Ω ⟶ G1, a' ≫ p1 = 𝟙 _ ∧ a' ≫ g1 = a ≫ jΓ := fun a =>
    ⟨fun ⟨a', h1, h2⟩ => ⟨a' ≫ e.hom, by rw [Category.assoc, he2, h1], by rw [Category.assoc, he1, h2]⟩,
     fun ⟨a', h1, h2⟩ => ⟨a' ≫ e.inv, by rw [Category.assoc, ← he2, e.inv_hom_id_assoc, h1],
       by rw [Category.assoc, ← he1, e.inv_hom_id_assoc, h2]⟩⟩
  let E : {a : Sp Ω ⟶ Γ // ∃ a' : Sp Ω ⟶ G2, a' ≫ p2 = 𝟙 _ ∧ a' ≫ g2 = a ≫ jΓ} ≃
      {a : Sp Ω ⟶ Γ // ∃ a' : Sp Ω ⟶ G1, a' ≫ p1 = 𝟙 _ ∧ a' ≫ g1 = a ≫ jΓ} := Equiv.subtypeEquivRight hiff
  rw [← finsum_comp_equiv E]
  refine finsum_congr fun a => ?_
  congr 1
  rw [extensionFrame_act_act eG hb1.c₁ hb2.c₁ he1 ι hι a.1 _ _ (by rw [Category.assoc, he1]; exact (Classical.choose_spec a.2).2)]
  apply extensionFrame_act_congr
  apply sec_unique hb1.sq
  · rw [Category.assoc, he2, (Classical.choose_spec a.2).1, (Classical.choose_spec (E a).2).1]
  · rw [Category.assoc, he1, (Classical.choose_spec a.2).2, (Classical.choose_spec (E a).2).2]
    rfl

def FinLift : Prop := ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K] ⦃Z : SmallScheme₂⦄ (f : Z ⟶ Sp O)
  [IsProper f] (S : Set Z), IsClopen S →
  {a : Sp (ResidueField O) ⟶ Z | a ≫ f = specMapOfRingHom₂ (residue O) ∧ a (closedPoint _) ∈ S}.Finite → ∀ b : Sp K ⟶ Z,
  b ≫ f = specMapOfRingHom₂ (algebraMap O K) → b (closedPoint K) ∈ S →
  ∃! z : Sp O ⟶ Z, z ≫ f = 𝟙 _ ∧ specMapOfRingHom₂ (algebraMap O K) ≫ z = b

end ExtensionByZeroFrames
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ExtensionByZeroFramePullback
variable {Λ : Type} [CommRing Λ]

theorem hom_eq_zero_of_isZero_pullback {X Y : SmallScheme₂} {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} (h : IsZero ((derivedEtalePullback Λ f).obj L))
    (φ : DerivedArrowOver f n K L) : φ = 0 := h.eq_of_src _ _

theorem extensionFrame_eq_unit_comp {G Γ G1 W : SmallScheme₂} {jΓ : Γ ⟶ G} {JG : D Λ G} (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG)
    {κ : DerivedArrowOver (𝟙 G) 0 (done Λ G) JG} (hκ : IsKap jΓ (Category.comp_id _) (DerivedArrowOver.id (done Λ G)) eG κ)
    {g1 : G1 ⟶ G} {J1 : D Λ G1} {ψ1 : DerivedArrowOver g1 0 J1 JG} (hψ1 : ψ1.IsCartesianOfDegree) {κ1 : DerivedArrowOver (𝟙 G1) 0 (done Λ G1) J1}
    (hκ1 : κ1.comp ψ1 g1 0 = (DerivedArrowOver.u g1).comp κ g1 0) (a : W ⟶ Γ) (a' : W ⟶ G1) (h : a' ≫ g1 = a ≫ jΓ) :
    frS eG ψ1 a a' h = (DerivedArrowOver.u a').comp κ1 a' 0 := by
  symm
  apply ExtensionByZeroFrames.extensionFrame_unique eG hψ1
  rw [DerivedArrowOver.comp_assoc (fg := g1) (b := 0) (DerivedArrowOver.u a') κ1 ψ1 (Category.comp_id a') (Category.id_comp g1) h (by omega)
      (by omega) (by omega), hκ1,
    ← DerivedArrowOver.comp_assoc (ef := a' ≫ g1) (a := 0) (DerivedArrowOver.u a') (DerivedArrowOver.u g1) κ rfl (Category.comp_id g1)
      (by rw [Category.comp_id, h]) (by omega) (by omega) (by omega), DerivedArrowOver.cst_comp]
  have key : ∀ (q : W ⟶ G) (hq : q = a ≫ jΓ) (h1 : q ≫ 𝟙 G = a ≫ jΓ),
      (DerivedArrowOver.u q).comp κ (a ≫ jΓ) 0 h1 = (DerivedArrowOver.u a).comp eG (a ≫ jΓ) 0 := by
    rintro q rfl h1
    rw [← hκ, DerivedArrowOver.comp_id, ← DerivedArrowOver.comp_assoc (ef := a ≫ jΓ) (a := 0) (DerivedArrowOver.u a) (DerivedArrowOver.u jΓ) κ rfl (Category.comp_id jΓ)
      (Category.comp_id _) (by omega) (by omega) (by omega), DerivedArrowOver.cst_comp]
  exact key _ h _

theorem extensionFrame_act {G Γ G1 W : SmallScheme₂} {jΓ : Γ ⟶ G} {JG : D Λ G} (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG)
    {κ : DerivedArrowOver (𝟙 G) 0 (done Λ G) JG} (hκ : IsKap jΓ (Category.comp_id _) (DerivedArrowOver.id (done Λ G)) eG κ)
    {g1 : G1 ⟶ G} {J1 : D Λ G1} {ψ1 : DerivedArrowOver g1 0 J1 JG} (hψ1 : ψ1.IsCartesianOfDegree) {κ1 : DerivedArrowOver (𝟙 G1) 0 (done Λ G1) J1}
    (hκ1 : κ1.comp ψ1 g1 0 = (DerivedArrowOver.u g1).comp κ g1 0) (a : W ⟶ Γ) (a' : W ⟶ G1) (h : a' ≫ g1 = a ≫ jΓ)
    (v : EtaleHypercohomology J1 0) : (frS eG ψ1 a a' h).act v 0 = (DerivedArrowOver.u a').act (κ1.act v 0) 0 := by
  rw [extensionFrame_eq_unit_comp eG hκ hψ1 hκ1 a a' h, DerivedArrowOver.act_act (ef := a') (a := 0) (b := 0) (d := 0) (DerivedArrowOver.u a') κ1 v
    (Category.comp_id a') (by omega) (by omega) (by omega)]

theorem kap_van {G Γ G1 : SmallScheme₂} {jΓ : Γ ⟶ G} {JG : D Λ G} (hv : VanOn JG (Set.range jΓ)ᶜ)
    {g1 : G1 ⟶ G} {J1 : D Λ G1} {ψ1 : DerivedArrowOver g1 0 J1 JG} (hψ1 : ψ1.IsCartesianOfDegree) (κ1 : DerivedArrowOver (𝟙 G1) 0 (done Λ G1) J1)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (q : Sp Ω ⟶ G1) (hq : g1 (q (closedPoint Ω)) ∉ Set.range jΓ) :
    (DerivedArrowOver.u q).comp κ1 q 0 = 0 := by
  apply hom_eq_zero_of_isZero_pullback
  have h0 : IsZero ((derivedEtalePullback Λ (q ≫ g1)).obj JG) := hv ⟨Ω, q ≫ g1⟩ hq
  have hc : ((DerivedArrowOver.cartesianArrow q J1).comp ψ1 (q ≫ g1) 0 rfl (add_zero 0)).IsCartesianOfDegree :=
    (DerivedArrowOver.cart_isCartesianOfDegree q J1).comp hψ1 rfl (add_zero 0)
  have hi : IsIso ((DerivedArrowOver.cartesianArrow q J1).comp ψ1 (q ≫ g1) 0 rfl (add_zero 0)).hom := hc
  have h1 : IsZero (((derivedEtalePullback Λ q).obj J1)⟦(0 : ℤ)⟧) :=
    h0.of_iso (asIso ((DerivedArrowOver.cartesianArrow q J1).comp ψ1 (q ≫ g1) 0 rfl (add_zero 0)).hom).symm
  exact h1.of_iso ((shiftFunctorZero _ ℤ).app _).symm

variable (Λ) in
def WeightSpecialization : Prop := ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K] ⦃Z Γz : SmallScheme₂⦄ (f : Z ⟶ Sp O)
  [IsProper f] (jz : Γz ⟶ Z) [IsOpenImmersion jz] ⦃Jz : D Λ Z⦄ (ez : DerivedArrowOver jz 0 (done Λ Γz) Jz), ez.IsExt0 →
  ∀ (κz : DerivedArrowOver (𝟙 Z) 0 (done Λ Z) Jz), IsKap jz (Category.comp_id _) (DerivedArrowOver.id _) ez κz →
  ∀ ⦃P : D Λ (Sp O)⦄ (φz : DerivedArrowOver f 0 Jz P), φz.IsPush → ∀ (τ : DerivedArrowOver (𝟙 _) 0 (done Λ (Sp O)) P) (mK : (Sp K ⟶ Γz) → Λ),
  {a : Sp (ResidueField O) ⟶ Γz | a ≫ jz ≫ f = specMapOfRingHom₂ (residue O)}.Finite →
  {b : Sp K ⟶ Γz | b ≫ jz ≫ f = specMapOfRingHom₂ (algebraMap O K)}.Finite →
  IsStalkWeight jz ez φz τ (specMapOfRingHom₂ (algebraMap O K)) (DerivedArrowOver.u _) mK →
  IsStalkWeight jz ez φz τ (specMapOfRingHom₂ (residue O)) (DerivedArrowOver.u _) fun a =>
    ∑ᶠ z : {z : Sp O ⟶ Γz // z ≫ jz ≫ f = 𝟙 _ ∧ specMapOfRingHom₂ (residue O) ≫ z = a}, mK (specMapOfRingHom₂ (algebraMap O K) ≫ z.1)

end ExtensionByZeroFramePullback
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace FrameWeightBaseChange
variable {Λ : Type} [CommRing Λ]

theorem isBaseChange_trans {X X' T G G' G2 : SmallScheme₂} {p : G ⟶ X} {p' : G' ⟶ X'} {g : X' ⟶ X} {gG : G' ⟶ G}
    {JG : D Λ G} {J' : D Λ G'} {P : D Λ X} {P' : D Λ X'} {φ : DerivedArrowOver p 0 JG P} {φ' : DerivedArrowOver p' 0 J' P'}
    {ψ : DerivedArrowOver gG 0 J' JG} {χ : DerivedArrowOver g 0 P' P} (hb : IsBC φ' φ ψ χ) {x : T ⟶ X'} {g2 : G2 ⟶ G'} {p2 : G2 ⟶ T}
    {J2 : D Λ G2} {P2 : D Λ T} {φ2 : DerivedArrowOver p2 0 J2 P2} {ψ2 : DerivedArrowOver g2 0 J2 J'} {χ2 : DerivedArrowOver x 0 P2 P'}
    (hb2 : IsBC φ2 φ' ψ2 χ2) : IsBC φ2 φ (ψ2.comp ψ (g2 ≫ gG) 0) (χ2.comp χ (x ≫ g) 0) where
  sq := hb2.sq.paste_horiz hb.sq
  c₁ := hb2.c₁.comp hb.c₁ rfl (by omega)
  c₂ := hb2.c₂.comp hb.c₂ rfl (by omega)
  w := by
    rw [← DerivedArrowOver.comp_assoc (ef := g2 ≫ p') (a := 0) φ2 χ2 χ hb2.sq.w.symm rfl
      (by rw [Category.assoc, Category.assoc, hb.sq.w]) (by omega) (by omega) (by omega), hb2.w,
      DerivedArrowOver.comp_assoc (fg := gG ≫ p) (b := 0) _ φ' χ rfl hb.sq.w.symm (by rw [Category.assoc, Category.assoc, hb.sq.w])
        (by omega) (by omega) (by omega), hb.w,
      ← DerivedArrowOver.comp_assoc (ef := g2 ≫ gG) (a := 0) _ _ φ rfl rfl rfl (by omega) (by omega) (by omega)]

theorem extensionFrame_trans {G G' G2 Γ Γ' W : SmallScheme₂} {gG : G' ⟶ G} {jΓ : Γ ⟶ G} {jΓ' : Γ' ⟶ G'} {gΓ : Γ' ⟶ Γ}
    (hsq : gΓ ≫ jΓ = jΓ' ≫ gG) {JG : D Λ G} (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG) {J' : D Λ G'}
    {e' : DerivedArrowOver jΓ' 0 (done Λ Γ') J'} {ψ : DerivedArrowOver gG 0 J' JG} (hψ : ψ.IsCartesianOfDegree)
    (he : e'.comp ψ (jΓ' ≫ gG) 0 = (DerivedArrowOver.u gΓ).comp eG (jΓ' ≫ gG) 0 hsq)
    {g2 : G2 ⟶ G'} {J2 : D Λ G2} {ψ2 : DerivedArrowOver g2 0 J2 J'} (hψ2 : ψ2.IsCartesianOfDegree) (a' : W ⟶ Γ') (a2 : W ⟶ G2)
    (h' : a2 ≫ g2 = a' ≫ jΓ') (h : a2 ≫ g2 ≫ gG = (a' ≫ gΓ) ≫ jΓ) :
    frS eG (ψ2.comp ψ (g2 ≫ gG) 0) (a' ≫ gΓ) a2 h = frS e' ψ2 a' a2 h' := by
  symm
  apply ExtensionByZeroFrames.extensionFrame_unique eG (hψ2.comp hψ rfl (by omega))
  have h3 : (a' ≫ jΓ') ≫ gG = (a' ≫ gΓ) ≫ jΓ := by rw [Category.assoc, ← hsq, Category.assoc]
  rw [← DerivedArrowOver.comp_assoc (ef := a' ≫ jΓ') (a := 0) _ ψ2 ψ h' rfl h3 (by omega) (by omega) (by omega),
    ExtensionByZeroFrames.extensionFrame_comp e' hψ2 a' a2 h',
    DerivedArrowOver.comp_assoc (fg := jΓ' ≫ gG) (b := 0) (DerivedArrowOver.u a') e' ψ rfl rfl h3 (by omega) (by omega) (by omega), he,
    ← DerivedArrowOver.comp_assoc (ef := a' ≫ gΓ) (a := 0) (DerivedArrowOver.u a') (DerivedArrowOver.u gΓ) eG rfl hsq rfl (by omega) (by omega) (by omega),
    DerivedArrowOver.cst_comp]

theorem extensionFrame_act_congr_point {G Γ G' W : SmallScheme₂} {jΓ : Γ ⟶ G} {JG : D Λ G} (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG) {g' : G' ⟶ G}
    {J' : D Λ G'} (ψ : DerivedArrowOver g' 0 J' JG) (a b : W ⟶ Γ) (hab : a = b) {a' a'' : W ⟶ G'} (e : a' = a'')
    (h : a' ≫ g' = a ≫ jΓ) (h' : a'' ≫ g' = b ≫ jΓ) (v : EtaleHypercohomology J' 0) :
    (frS eG ψ a a' h).act v 0 = (frS eG ψ b a'' h').act v 0 := by
  subst hab e; rfl

theorem sec_eq {X' G G' G2 T : SmallScheme₂} {gG : G' ⟶ G} {p' : G' ⟶ X'} {p : G ⟶ X} {g : X' ⟶ X}
    (sqG : IsPullback gG p' p g) {x : T ⟶ X'} {g2 : G2 ⟶ G'} {p2 : G2 ⟶ T} (sq2 : IsPullback g2 p2 p' x)
    {W : SmallScheme₂} (s t : W ⟶ G2) (hst : s ≫ p2 = t ≫ p2) (h : s ≫ g2 ≫ gG = t ≫ g2 ≫ gG) : s = t := by
  apply sq2.hom_ext _ hst
  apply sqG.hom_ext
  · simpa only [Category.assoc] using h
  · rw [Category.assoc, Category.assoc, sq2.w, ← Category.assoc, ← Category.assoc, hst]

theorem sum_extensionFrame_baseChange {X X' G G' G2 Γ Γ' : SmallScheme₂} {p : G ⟶ X} {p' : G' ⟶ X'} {g : X' ⟶ X} {gG : G' ⟶ G}
    (sqG : IsPullback gG p' p g) {jΓ : Γ ⟶ G} {jΓ' : Γ' ⟶ G'} {gΓ : Γ' ⟶ Γ} (sqΓ : IsPullback gΓ jΓ' jΓ gG)
    {JG : D Λ G} (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG) {J' : D Λ G'} {e' : DerivedArrowOver jΓ' 0 (done Λ Γ') J'}
    {ψ : DerivedArrowOver gG 0 J' JG} (hψ : ψ.IsCartesianOfDegree) (he : e'.comp ψ (jΓ' ≫ gG) 0 = (DerivedArrowOver.u gΓ).comp eG (jΓ' ≫ gG) 0 sqΓ.w)
    {Ω : Type} [Field Ω] {x : Sp Ω ⟶ X'} {g2 : G2 ⟶ G'} {p2 : G2 ⟶ Sp Ω} (sq2 : IsPullback g2 p2 p' x)
    {J2 : D Λ G2} {ψ2 : DerivedArrowOver g2 0 J2 J'} (hψ2 : ψ2.IsCartesianOfDegree) (m : (Sp Ω ⟶ Γ) → Λ) (v : EtaleHypercohomology J2 0) :
    (∑ᶠ a : {a : Sp Ω ⟶ Γ // ∃ a2 : Sp Ω ⟶ G2, a2 ≫ p2 = 𝟙 _ ∧ a2 ≫ (g2 ≫ gG) = a ≫ jΓ},
      m a.1 • (frS eG (ψ2.comp ψ (g2 ≫ gG) 0) a.1 (Classical.choose a.2) (Classical.choose_spec a.2).2).act v 0) =
    ∑ᶠ a : {a : Sp Ω ⟶ Γ' // ∃ a2 : Sp Ω ⟶ G2, a2 ≫ p2 = 𝟙 _ ∧ a2 ≫ g2 = a ≫ jΓ'},
      m (a.1 ≫ gΓ) • (frS e' ψ2 a.1 (Classical.choose a.2) (Classical.choose_spec a.2).2).act v 0 := by
  have hF : ∀ a : {a : Sp Ω ⟶ Γ' // ∃ a2 : Sp Ω ⟶ G2, a2 ≫ p2 = 𝟙 _ ∧ a2 ≫ g2 = a ≫ jΓ'},
      Classical.choose a.2 ≫ g2 ≫ gG = (a.1 ≫ gΓ) ≫ jΓ := fun a => by
    rw [← Category.assoc, (Classical.choose_spec a.2).2, Category.assoc, Category.assoc, sqΓ.w]
  let F : {a : Sp Ω ⟶ Γ' // ∃ a2 : Sp Ω ⟶ G2, a2 ≫ p2 = 𝟙 _ ∧ a2 ≫ g2 = a ≫ jΓ'} →
      {a : Sp Ω ⟶ Γ // ∃ a2 : Sp Ω ⟶ G2, a2 ≫ p2 = 𝟙 _ ∧ a2 ≫ (g2 ≫ gG) = a ≫ jΓ} :=
    fun a => ⟨a.1 ≫ gΓ, Classical.choose a.2, (Classical.choose_spec a.2).1, hF a⟩
  have hbij : Function.Bijective F := by
    constructor
    · intro a b hab
      have h1 : a.1 ≫ gΓ = b.1 ≫ gΓ := congrArg Subtype.val hab
      have h2 : Classical.choose a.2 = Classical.choose b.2 := sec_eq sqG sq2 _ _
        (by rw [(Classical.choose_spec a.2).1, (Classical.choose_spec b.2).1]) (by rw [hF a, hF b, h1])
      apply Subtype.ext
      apply sqΓ.hom_ext h1
      rw [← (Classical.choose_spec a.2).2, ← (Classical.choose_spec b.2).2, h2]
    · rintro ⟨a, s, hs1, hs2⟩
      refine ⟨⟨sqΓ.lift a (s ≫ g2) (by rw [Category.assoc]; exact hs2.symm),
        s, hs1, (sqΓ.lift_snd _ _ _).symm⟩, Subtype.ext (sqΓ.lift_fst _ _ _)⟩
  rw [← finsum_comp_equiv (Equiv.ofBijective F hbij)]
  refine finsum_congr fun a => ?_
  refine congrArg₂ (· • ·) rfl ?_
  have h3 : Classical.choose ((Equiv.ofBijective F hbij) a).2 = Classical.choose a.2 := sec_eq sqG sq2 _ _
    (by rw [(Classical.choose_spec ((Equiv.ofBijective F hbij) a).2).1, (Classical.choose_spec a.2).1])
    (by rw [(Classical.choose_spec ((Equiv.ofBijective F hbij) a).2).2, hF a]; rfl)
  rw [extensionFrame_act_congr_point eG _ ((Equiv.ofBijective F hbij) a).1 (a.1 ≫ gΓ) rfl h3 _ (hF a),
    extensionFrame_trans sqΓ.w eG hψ he hψ2 a.1 _ (Classical.choose_spec a.2).2]

theorem isWeight_baseChange_iff {X X' G G' Γ Γ' : SmallScheme₂} {p : G ⟶ X} {p' : G' ⟶ X'} {g : X' ⟶ X} {gG : G' ⟶ G}
    {jΓ : Γ ⟶ G} {jΓ' : Γ' ⟶ G'} {gΓ : Γ' ⟶ Γ} (sqΓ : IsPullback gΓ jΓ' jΓ gG)
    {JG : D Λ G} (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG) {J' : D Λ G'} {e' : DerivedArrowOver jΓ' 0 (done Λ Γ') J'}
    {P Kx : D Λ X} {φ : DerivedArrowOver p 0 JG P} {u : DerivedArrowOver (𝟙 X) 0 Kx P}
    {P' Kx' : D Λ X'} {φ' : DerivedArrowOver p' 0 J' P'} {ψ : DerivedArrowOver gG 0 J' JG} {χ : DerivedArrowOver g 0 P' P} (hb : IsBC φ' φ ψ χ)
    (he : e'.comp ψ (jΓ' ≫ gG) 0 = (DerivedArrowOver.u gΓ).comp eG (jΓ' ≫ gG) 0 sqΓ.w)
    {u' : DerivedArrowOver (𝟙 X') 0 Kx' P'} {β : DerivedArrowOver g 0 Kx' Kx} (hu : u'.comp χ g 0 = β.comp u g 0)
    {Ω : Type} [Field Ω] (x : Sp Ω ⟶ X') (ε' : DerivedArrowOver x 0 (done Λ (Sp Ω)) Kx') (m : (Sp Ω ⟶ Γ) → Λ) :
    IsStalkWeight jΓ eG φ u (x ≫ g) (ε'.comp β (x ≫ g) 0) m ↔ IsStalkWeight jΓ' e' φ' u' x ε' (fun a => m (a ≫ gΓ)) := by
  have hτc : ∀ {P2 : D Λ (Sp Ω)} (χ2 : DerivedArrowOver x 0 P2 P') (τ2 : DerivedArrowOver (𝟙 _) 0 (done Λ (Sp Ω)) P2),
      τ2.comp χ2 x 0 = ε'.comp u' x 0 →
      τ2.comp (χ2.comp χ (x ≫ g) 0) (x ≫ g) 0 = (ε'.comp β (x ≫ g) 0).comp u (x ≫ g) 0 := by
    intro P2 χ2 τ2 h
    rw [← DerivedArrowOver.comp_assoc (ef := x) (a := 0) τ2 χ2 χ (Category.id_comp x) rfl rfl (by omega) (by omega)
        (by omega), h,
      DerivedArrowOver.comp_assoc (fg := g) (b := 0) ε' u' χ (Category.comp_id x) (Category.id_comp g) rfl (by omega) (by omega)
        (by omega), hu,
      ← DerivedArrowOver.comp_assoc (ef := x ≫ g) (a := 0) ε' β u rfl (Category.comp_id g) (Category.comp_id _) (by omega)
        (by omega) (by omega)]
  constructor
  · intro H G2 g2 p2 J2 P2 φ2 ψ2 χ2 hb2 τ2 hτ2 w
    rw [H φ2 (ψ2.comp ψ (g2 ≫ gG) 0) (χ2.comp χ (x ≫ g) 0) (isBaseChange_trans hb hb2) τ2 (hτc χ2 τ2 hτ2) w]
    exact sum_extensionFrame_baseChange hb.sq sqΓ eG hb.c₁ he hb2.sq hb2.c₁ m _
  · intro H
    obtain ⟨φ2, hb2⟩ := exists_isBC (IsPullback.of_hasPullback p' x) φ' (DerivedArrowOver.cartesianArrow (pullback.fst p' x) J')
      (DerivedArrowOver.cartesianArrow x P') (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    obtain ⟨τ2, hτ2⟩ := (hb2.c₂.bij (𝟙 _) x (Category.id_comp x) 0 0 (add_zero 0) (done Λ (Sp Ω))).2
      (ε'.comp u' x 0)
    refine ExtensionByZeroFrames.isWeight_of_one_baseChange (isBaseChange_trans hb hb2) (hτc _ τ2 hτ2) fun w => ?_
    rw [sum_extensionFrame_baseChange hb.sq sqΓ eG hb.c₁ he hb2.sq hb2.c₁ m _]
    exact H φ2 _ _ hb2 τ2 hτ2 w

end FrameWeightBaseChange
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace GenericWeightMatching
open IntegralModel₂

def GenFin : Prop := ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K] (A' A : IntegralModel₂ O K)
  (γ : WeightedCorrespondence A' A) (xK : Sp K ⟶ A.G), {z : Sp K ⟶ γ.C.G | z ≫ γ.d₂ = xK}.Finite

def WtMatch (Λ : Type) [CommRing Λ] : Prop := ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K]
  (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A) (Γ : γ.C.M.Opens) (y : A.Pt),
  {z : Sp K ⟶ γ.C.G | z ≫ γ.d₂ = y.gen}.Finite → Function.Injective (Pt.gen : γ.C.Pt → _) →
  ∀ ⦃Z Γz : SmallScheme₂⦄ (gZ : Z ⟶ γ.C.M) (f : Z ⟶ Sp O), IsPullback gZ f γ.c₂ y.1 →
  ∀ (gΓ : Γz ⟶ Γ.toScheme) (jz : Γz ⟶ Z), IsPullback gΓ jz Γ.ι gZ →
  ∀ (a : Sp (ResidueField O) ⟶ Γz) (h : (a ≫ gΓ) ≫ Γ.ι ≫ γ.C.f = specMapOfRingHom₂ (residue O)),
  (∑ᶠ z : {z : Sp O ⟶ Γz // z ≫ jz ≫ f = 𝟙 _ ∧ specMapOfRingHom₂ (residue O) ≫ z = a},
    ((∑ᶠ e : {e : Sp K ⟶ γ.E // ∃ zz : Sp K ⟶ γ.C.G, e ≫ γ.e = zz ∧
      zz ≫ γ.C.g = ((specMapOfRingHom₂ (algebraMap O K) ≫ z.1) ≫ gΓ) ≫ Γ.ι}, γ.w (e.1 (closedPoint K)) : ℤ) : Λ)) =
  ((∑ᶠ z : {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y ∧ z.red = γ.qt Γ (a ≫ gΓ) h}, γ.wt z.1 : ℤ) : Λ)

end GenericWeightMatching
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ExtensionByZeroBaseChange
open IntegralModel₂
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem eta_spec (A : IntegralModel₂ O K) (hp : (A.φΨ Λ).IsPush) : (A.φΨ Λ).comp (A.eta Λ) A.g 0 = DerivedArrowOver.u A.g :=
  Classical.epsilon_spec (p := fun η : DerivedArrowOver (𝟙 A.M) 0 (A.Ψ Λ) (done Λ A.M) => (A.φΨ Λ).comp η A.g 0 = DerivedArrowOver.u A.g)
    ((hp.bij (𝟙 A.M) A.g (Category.comp_id _) 0 0 (add_zero 0) (done Λ A.M)).2 _)

theorem isCartesian_unit_at_point {X V T : SmallScheme₂} {Ψ : D Λ X} (η : DerivedArrowOver (𝟙 X) 0 Ψ (done Λ X)) (v : V ⟶ X)
    (hc : ((DerivedArrowOver.cartesianArrow v Ψ).comp η v 0).IsCartesianOfDegree) (t : T ⟶ X) (tV : T ⟶ V) (ht : tV ≫ v = t) :
    ((DerivedArrowOver.cartesianArrow t Ψ).comp η t 0).IsCartesianOfDegree := by
  rw [← DerivedArrowOver.tr_comp_cart_eq_cart Ψ tV v t ht, DerivedArrowOver.comp_assoc (fg := v) (b := 0) _ _ η ht (Category.comp_id v)
    (Category.comp_id t) (by omega) (by omega) (by omega)]
  exact (DerivedArrowOver.tr_isCartesianOfDegree Ψ tV v t ht).comp hc _ _

theorem frame_bij {X T : SmallScheme₂} {Ψ : D Λ X} (η : DerivedArrowOver (𝟙 X) 0 Ψ (done Λ X)) (t : T ⟶ X)
    (hc : ((DerivedArrowOver.cartesianArrow t Ψ).comp η t 0).IsCartesianOfDegree) :
    Function.Bijective fun α : DerivedArrowOver t 0 (done Λ T) Ψ => α.comp η t 0 := by
  have h1 := (DerivedArrowOver.cart_isCartesianOfDegree t Ψ).bij (𝟙 T) t (Category.id_comp t) 0 0 (add_zero 0) (done Λ T)
  have h2 := hc.bij (𝟙 T) t (Category.id_comp t) 0 0 (add_zero 0) (done Λ T)
  have e : (fun α : DerivedArrowOver t 0 (done Λ T) Ψ => α.comp η t 0) ∘
      (fun α₀ : DerivedArrowOver (𝟙 T) 0 (done Λ T) ((derivedEtalePullback Λ t).obj Ψ) => α₀.comp (DerivedArrowOver.cartesianArrow t Ψ) t 0) =
      fun α₀ => α₀.comp ((DerivedArrowOver.cartesianArrow t Ψ).comp η t 0) t 0 := by
    funext α₀
    exact DerivedArrowOver.comp_assoc (fg := t) (b := 0) α₀ (DerivedArrowOver.cartesianArrow t Ψ) η (Category.id_comp t) (Category.comp_id t)
      (Category.comp_id t) (by omega) (by omega) (by omega)
  rw [← Function.Bijective.of_comp_iff _ h1, e]
  exact h2

theorem van_pull {X Y : SmallScheme₂} {g : Y ⟶ X} {J : D Λ X} {J' : D Λ Y} {ψ : DerivedArrowOver g 0 J' J} (hψ : ψ.IsCartesianOfDegree)
    (q : GPt Y) (h : IsZero ((derivedEtalePullback Λ (q.x ≫ g)).obj J)) : IsZero ((derivedEtalePullback Λ q.x).obj J') := by
  have hc : ((DerivedArrowOver.cartesianArrow q.x J').comp ψ (q.x ≫ g) 0 rfl (add_zero 0)).IsCartesianOfDegree :=
    (DerivedArrowOver.cart_isCartesianOfDegree q.x J').comp hψ rfl (add_zero 0)
  have hi : IsIso ((DerivedArrowOver.cartesianArrow q.x J').comp ψ (q.x ≫ g) 0 rfl (add_zero 0)).hom := hc
  have h1 : IsZero (((derivedEtalePullback Λ q.x).obj J')⟦(0 : ℤ)⟧) :=
    h.of_iso (asIso ((DerivedArrowOver.cartesianArrow q.x J').comp ψ (q.x ≫ g) 0 rfl (add_zero 0)).hom).symm
  exact h1.of_iso ((shiftFunctorZero _ ℤ).app _).symm

theorem extensionByZero_baseChange₂ {C Z Γ : SmallScheme₂} (jΓ : Γ ⟶ C) [IsOpenImmersion jΓ] (gZ : Z ⟶ C) {JC : D Λ C}
    {eC : DerivedArrowOver jΓ 0 (done Λ Γ) JC} (heC : eC.IsExt0)
    {κC : DerivedArrowOver (𝟙 C) 0 (done Λ C) JC} (hκC : IsKap jΓ (Category.comp_id _) (DerivedArrowOver.id (done Λ C)) eC κC) :
    ∃ (ez : DerivedArrowOver (pullback.snd jΓ gZ) 0 (done Λ (pullback jΓ gZ)) ((derivedEtalePullback Λ gZ).obj JC))
      (κz : DerivedArrowOver (𝟙 Z) 0 (done Λ Z) ((derivedEtalePullback Λ gZ).obj JC)),
      ez.comp (DerivedArrowOver.cartesianArrow gZ JC) (pullback.snd jΓ gZ ≫ gZ) 0 =
        (DerivedArrowOver.u (pullback.fst jΓ gZ)).comp eC (pullback.snd jΓ gZ ≫ gZ) 0 pullback.condition ∧ ez.IsExt0 ∧
      κz.comp (DerivedArrowOver.cartesianArrow gZ JC) gZ 0 = (DerivedArrowOver.u gZ).comp κC gZ 0 ∧
      IsKap (pullback.snd jΓ gZ) (Category.comp_id _) (DerivedArrowOver.id (done Λ Z)) ez κz := by
  have sq := IsPullback.of_hasPullback jΓ gZ
  set jz := pullback.snd jΓ gZ
  set gΓ := pullback.fst jΓ gZ
  have hψ := DerivedArrowOver.cart_isCartesianOfDegree (Λ := Λ) gZ JC
  obtain ⟨ez, hez⟩ := (hψ.bij jz (jz ≫ gZ) rfl 0 0 (add_zero 0) (done Λ _)).2
    ((DerivedArrowOver.u gΓ).comp eC (jz ≫ gZ) 0 sq.w)
  obtain ⟨κz, hκz⟩ := (hψ.bij (𝟙 Z) gZ (Category.id_comp gZ) 0 0 (add_zero 0) (done Λ Z)).2
    ((DerivedArrowOver.u gZ).comp κC gZ 0)
  dsimp only at hez hκz
  refine ⟨ez, κz, hez, ⟨?_, ?_⟩, hκz, ?_⟩
  · refine DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := jz ≫ gZ) (k := 0) rfl (add_zero 0) ?_ hψ
    rw [hez]
    exact (DerivedArrowOver.cst_isCartesianOfDegree _).comp heC.1 sq.w (add_zero 0)
  · intro q hq
    apply van_pull hψ q
    apply heC.2 ⟨q.Ω, q.x ≫ gZ⟩
    intro hmem
    apply hq
    rw [IsOpenImmersion.range_pullbackSnd]
    obtain ⟨a, ha⟩ := hmem
    exact ⟨a, ha⟩
  · apply (hψ.bij jz (jz ≫ gZ) rfl 0 0 (add_zero 0) (done Λ _)).1
    dsimp only
    rw [hez, DerivedArrowOver.comp_id, DerivedArrowOver.comp_assoc (fg := gZ) (b := 0) (DerivedArrowOver.u jz) κz (DerivedArrowOver.cartesianArrow gZ JC) (Category.comp_id jz)
      (Category.id_comp gZ) rfl (by omega) (by omega) (by omega), hκz,
      ← DerivedArrowOver.comp_assoc (ef := jz ≫ gZ) (a := 0) (DerivedArrowOver.u jz) (DerivedArrowOver.u gZ) κC rfl (Category.comp_id gZ)
      (Category.comp_id _) (by omega) (by omega) (by omega), DerivedArrowOver.cst_comp, ← hκC, DerivedArrowOver.comp_id,
      ← DerivedArrowOver.comp_assoc (ef := gΓ ≫ jΓ) (a := 0) (DerivedArrowOver.u gΓ) (DerivedArrowOver.u jΓ) κC rfl (Category.comp_id jΓ)
      (by rw [Category.comp_id, sq.w]) (by omega) (by omega) (by omega), DerivedArrowOver.cst_comp]
    have key : ∀ (r : pullback jΓ gZ ⟶ C) (hr : r = jz ≫ gZ) (h1 : r ≫ 𝟙 C = jz ≫ gZ),
        (DerivedArrowOver.u (jz ≫ gZ)).comp κC (jz ≫ gZ) 0 = (DerivedArrowOver.u r).comp κC (jz ≫ gZ) 0 h1 := by
      rintro r rfl h1; rfl
    exact key _ sq.w _

end ExtensionByZeroBaseChange
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace FibreRationalPoint
open IntegralModel₂
variable {Λ : Type} [CommRing Λ] {l : ℕ}

theorem pt (hSp : ExtensionByZeroFramePullback.WeightSpecialization Λ) (hGl : GenericFibreWeightsAgree Λ l) (hMt : GenericWeightMatching.WtMatch Λ) (hGF : GenericWeightMatching.GenFin)
    (hM : ModelProperties Λ l) (hD : OpDef Λ l) (O K : Type) [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
    (hl : IsUnit (l : O)) (hL : LiftP O K) (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A) (V : A.M.Opens) [Smooth (V.ι ≫ A.f)]
    (Γ : γ.C.M.Opens) (hPB : A'.HasProperBaseChange Λ) (hΓV : Γ ≤ γ.c₂ ⁻¹ᵁ V) ⦃JC : D Λ γ.C.M⦄
    (eC : DerivedArrowOver Γ.ι 0 (done Λ Γ.toScheme) JC) (heC : eC.IsExt0) (κC : DerivedArrowOver (𝟙 γ.C.M) 0 (done Λ γ.C.M) JC)
    (hκC : IsKap Γ.ι (Category.comp_id _) (DerivedArrowOver.id (done Λ γ.C.M)) eC κC) (y : A.Pt) (hy : y.red.pt ∈ V)
    (hfin : {z : γ.C.SpecialFibrePoints₂ | z.pt ∈ Γ ∧ z.map γ.c₂ γ.o₂ = y.red}.Finite) :
    IsStalkWeight Γ.ι eC (derivedPushArrow γ.c₂ JC) ((γ.uC Λ).comp (chosenDerivedPushMap γ.c₂ κC) (𝟙 _) 0) y.red.1
      (A.frm Λ y.red.1) fun a => haveI := Classical.propDecidable (a ≫ Γ.ι ≫ γ.C.f = specMapOfRingHom₂ (residue O));
        if h : a ≫ Γ.ι ≫ γ.C.f = specMapOfRingHom₂ (residue O) then
        ((∑ᶠ z : {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y ∧ z.red = γ.qt Γ a h}, γ.wt z.1 : ℤ) : Λ) else 0 := by
  obtain ⟨hA, -, -, -, hsm⟩ := hM O K hl hL
  obtain ⟨hPBC, -, -, -, -⟩ := hD O K hl hL A' A γ hPB
  have : IsQuasiCompactSeparated (Sp O) := ⟨inferInstance, inferInstance⟩
  have sqZ := IsPullback.of_hasPullback γ.c₂ y.1
  obtain ⟨ez, κz, hez, heZ, hκz, hκZ⟩ := ExtensionByZeroBaseChange.extensionByZero_baseChange₂ Γ.ι (pullback.fst γ.c₂ y.1) heC hκC
  have sqΓ := IsPullback.of_hasPullback Γ.ι (pullback.fst γ.c₂ y.1)
  have hbddJ : Bdd JC := ext0_bdd heC (bounded_single₂ _)
  have hφ : (derivedPushArrow γ.c₂ JC).IsPush := derivedPushArrow_push γ.c₂ hbddJ
  obtain ⟨φz, hb⟩ := exists_isBC sqZ (derivedPushArrow γ.c₂ JC) (DerivedArrowOver.cartesianArrow (pullback.fst γ.c₂ y.1) JC)
    (DerivedArrowOver.cartesianArrow y.1 (chosenDerivedPush γ.c₂ JC)) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hφz : φz.IsPush := hPBC γ.c₂ (𝟙 _) (𝟙 _) (IsPullback.of_horiz_isIso ⟨by simp⟩) y.1 φz (derivedPushArrow γ.c₂ JC) _ _ hb
    hbddJ hφ
  have hpush : (A.φΨ Λ).IsPush := (hA A).2.2.2.1
  have hη := ExtensionByZeroBaseChange.eta_spec A hpush
  have hcV := hsm A V.ι (A.eta Λ) hη
  have hU := ((hA A).2.2.2.2.2.2.2.1 V y).1 hy
  have hin : ∀ q : Sp O, y.1 q ∈ V := fun q => hU (show q ∈ (⊤ : (Sp O).Opens) from trivial)
  have hrange : Set.range y.1.base ⊆ Set.range V.ι.base := by
    rintro _ ⟨q, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hin q
  have hyV : IsOpenImmersion.lift V.ι y.1 hrange ≫ V.ι = y.1 := IsOpenImmersion.lift_fac _ _ _
  have hct : ∀ {T : SmallScheme₂} (x' : T ⟶ Sp O),
      ((DerivedArrowOver.cartesianArrow (x' ≫ y.1) (A.Ψ Λ)).comp (A.eta Λ) (x' ≫ y.1) 0).IsCartesianOfDegree := fun x' =>
    ExtensionByZeroBaseChange.isCartesian_unit_at_point _ V.ι hcV _ (x' ≫ IsOpenImmersion.lift V.ι y.1 hrange) (by rw [Category.assoc, hyV])
  have hc1 : ((DerivedArrowOver.cartesianArrow y.1 (A.Ψ Λ)).comp (A.eta Λ) y.1 0).IsCartesianOfDegree := ExtensionByZeroBaseChange.isCartesian_unit_at_point _ V.ι hcV _ _ hyV
  obtain ⟨εy, hεy⟩ := (ExtensionByZeroBaseChange.frame_bij (A.eta Λ) y.1 hc1).2 (DerivedArrowOver.u y.1)
  dsimp only at hεy
  have frm_eq : ∀ {Ω : Type} [Field Ω] (x' : Sp Ω ⟶ Sp O),
      A.frm Λ (x' ≫ y.1) = (DerivedArrowOver.u x').comp εy (x' ≫ y.1) 0 := by
    intro Ω _ x'
    have hspec : ((DerivedArrowOver.u x').comp εy (x' ≫ y.1) 0).comp (A.eta Λ) (x' ≫ y.1) 0 = DerivedArrowOver.u (x' ≫ y.1) := by
      rw [DerivedArrowOver.comp_assoc (fg := y.1) (b := 0) (DerivedArrowOver.u x') εy (A.eta Λ) rfl (Category.comp_id _) (Category.comp_id _)
        (by omega) (by omega) (by omega), hεy, DerivedArrowOver.cst_comp]
    have hfrm : (A.frm Λ (x' ≫ y.1)).comp (A.eta Λ) (x' ≫ y.1) 0 = DerivedArrowOver.u (x' ≫ y.1) :=
      Classical.epsilon_spec (p := fun e : DerivedArrowOver (x' ≫ y.1) 0 (done Λ (Sp Ω)) (A.Ψ Λ) =>
        e.comp (A.eta Λ) (x' ≫ y.1) 0 = DerivedArrowOver.u (x' ≫ y.1)) ⟨_, hspec⟩
    exact (ExtensionByZeroBaseChange.frame_bij (A.eta Λ) _ (hct x')).1 (hfrm.trans hspec.symm)
  obtain ⟨τ, hτ⟩ := (hb.c₂.bij (𝟙 _) y.1 (Category.id_comp _) 0 0 (add_zero 0) (done Λ (Sp O))).2
    (εy.comp ((γ.uC Λ).comp (chosenDerivedPushMap γ.c₂ κC) (𝟙 _) 0) y.1 0)
  dsimp only at hτ
  have hgen1 : y.gen ≫ A.fG = 𝟙 _ := A.sq.lift_snd _ _ _
  have hgen2 : y.gen ≫ A.g = specMapOfRingHom₂ (algebraMap O K) ≫ y.1 := A.sq.lift_fst _ _ _
  have HG := hGl O K hl hL A' A γ V Γ hPB hΓV eC heC κC hκC y.gen hgen1
    (by rw [hgen2]; exact hin _)
  rw [hgen2, frm_eq] at HG
  have HGz := (FrameWeightBaseChange.isWeight_baseChange_iff sqΓ eC hb hez hτ (specMapOfRingHom₂ (algebraMap O K)) (DerivedArrowOver.u _) _).1 HG
  have hmor : ∀ {W : SmallScheme₂} (a : W ⟶ pullback Γ.ι (pullback.fst γ.c₂ y.1)),
      (a ≫ pullback.fst Γ.ι (pullback.fst γ.c₂ y.1)) ≫ Γ.ι ≫ γ.C.f =
        a ≫ pullback.snd Γ.ι (pullback.fst γ.c₂ y.1) ≫ pullback.snd γ.c₂ y.1 := by
    intro W a
    rw [← γ.o₂]
    simp only [Category.assoc]
    rw [pullback.condition_assoc, pullback.condition_assoc, y.2, Category.comp_id]
  have hfinS : {a : Sp (ResidueField O) ⟶ pullback Γ.ι (pullback.fst γ.c₂ y.1) |
      a ≫ pullback.snd Γ.ι (pullback.fst γ.c₂ y.1) ≫ pullback.snd γ.c₂ y.1 = specMapOfRingHom₂ (residue O)}.Finite := by
    have hmemΓ : ∀ p : Γ.toScheme, Γ.ι p ∈ Γ := fun p => by
      exact (Scheme.Opens.range_ι Γ).subset ⟨p, rfl⟩
    refine Set.Finite.of_finite_image (f := fun a => (a ≫ pullback.fst Γ.ι (pullback.fst γ.c₂ y.1)) ≫ Γ.ι)
      ((hfin.image Subtype.val).subset ?_) ?_
    · rintro _ ⟨a, ha, rfl⟩
      refine ⟨⟨(a ≫ pullback.fst Γ.ι (pullback.fst γ.c₂ y.1)) ≫ Γ.ι, by rw [Category.assoc, hmor]; exact ha⟩, ⟨?_, ?_⟩, rfl⟩
      · exact hmemΓ _
      · apply Subtype.ext
        show ((a ≫ pullback.fst Γ.ι (pullback.fst γ.c₂ y.1)) ≫ Γ.ι) ≫ γ.c₂ = specMapOfRingHom₂ (residue O) ≫ y.1
        rw [← show a ≫ pullback.snd Γ.ι (pullback.fst γ.c₂ y.1) ≫ pullback.snd γ.c₂ y.1 = specMapOfRingHom₂ (residue O) from ha]
        simp only [Category.assoc]
        rw [pullback.condition_assoc, pullback.condition]
    · intro a ha b hb hab
      have hab' : a ≫ pullback.fst Γ.ι (pullback.fst γ.c₂ y.1) = b ≫ pullback.fst Γ.ι (pullback.fst γ.c₂ y.1) :=
        (cancel_mono Γ.ι).1 (by simpa only [Category.assoc] using hab)
      apply pullback.hom_ext hab'
      apply pullback.hom_ext
      · simp only [Category.assoc]
        rw [← pullback.condition, ← Category.assoc, hab', Category.assoc]
      · simp only [Category.assoc]
        exact (show a ≫ _ ≫ _ = _ from ha).trans (show b ≫ _ ≫ _ = _ from hb).symm
  have hfinG : {b : Sp K ⟶ pullback Γ.ι (pullback.fst γ.c₂ y.1) |
      b ≫ pullback.snd Γ.ι (pullback.fst γ.c₂ y.1) ≫ pullback.snd γ.c₂ y.1 = specMapOfRingHom₂ (algebraMap O K)}.Finite := by
    have := (inferInstance : Trait O K).op
    have hdf : γ.d₂ ≫ A.fG = γ.C.fG := by
      rw [← cancel_mono (specMapOfRingHom₂ (algebraMap O K)), Category.assoc, ← A.sq.w, ← Category.assoc, γ.w₂,
        Category.assoc, γ.o₂, γ.C.sq.w]
    refine Set.Finite.of_finite_image (f := fun b => (b ≫ pullback.fst Γ.ι (pullback.fst γ.c₂ y.1)) ≫ Γ.ι)
      (((hGF O K A' A γ y.gen).image fun z => z ≫ γ.C.g).subset ?_) ?_
    · rintro _ ⟨b, hb, rfl⟩
      have hw : ((b ≫ pullback.fst Γ.ι (pullback.fst γ.c₂ y.1)) ≫ Γ.ι) ≫ γ.C.f = 𝟙 _ ≫ specMapOfRingHom₂ (algebraMap O K) := by
        rw [Category.assoc, hmor, Category.id_comp]; exact hb
      refine ⟨γ.C.sq.lift _ (𝟙 _) hw, ?_, γ.C.sq.lift_fst _ _ _⟩
      show γ.C.sq.lift _ (𝟙 _) hw ≫ γ.d₂ = y.gen
      apply A.sq.hom_ext
      · rw [Category.assoc, γ.w₂, ← Category.assoc, γ.C.sq.lift_fst, hgen2]
        rw [← show b ≫ pullback.snd Γ.ι (pullback.fst γ.c₂ y.1) ≫ pullback.snd γ.c₂ y.1 =
          specMapOfRingHom₂ (algebraMap O K) from hb]
        simp only [Category.assoc]
        rw [pullback.condition_assoc, pullback.condition]
      · rw [Category.assoc, hdf, γ.C.sq.lift_snd, hgen1]
    · intro a ha b hb hab
      have hab' : a ≫ pullback.fst Γ.ι (pullback.fst γ.c₂ y.1) = b ≫ pullback.fst Γ.ι (pullback.fst γ.c₂ y.1) :=
        (cancel_mono Γ.ι).1 (by simpa only [Category.assoc] using hab)
      apply pullback.hom_ext hab'
      apply pullback.hom_ext
      · simp only [Category.assoc]
        rw [← pullback.condition, ← Category.assoc, hab', Category.assoc]
      · simp only [Category.assoc]
        exact (show a ≫ _ ≫ _ = _ from ha).trans (show b ≫ _ ≫ _ = _ from hb).symm
  have HS := hSp O K (pullback.snd γ.c₂ y.1) (pullback.snd Γ.ι (pullback.fst γ.c₂ y.1)) ez heZ κz hκZ φz hφz τ _
    hfinS hfinG HGz
  change IsStalkWeight _ _ _ _ (specMapOfRingHom₂ (residue O) ≫ y.1) (A.frm Λ (specMapOfRingHom₂ (residue O) ≫ y.1)) _
  rw [frm_eq]
  refine (FrameWeightBaseChange.isWeight_baseChange_iff sqΓ eC hb hez hτ (specMapOfRingHom₂ (residue O)) (DerivedArrowOver.u _) _).2 ?_
  convert HS using 1
  funext a
  by_cases h : (a ≫ pullback.fst Γ.ι (pullback.fst γ.c₂ y.1)) ≫ Γ.ι ≫ γ.C.f = specMapOfRingHom₂ (residue O)
  · rw [dif_pos h]
    exact (hMt O K A' A γ Γ y (hGF O K A' A γ y.gen) (hA γ.C).2.2.2.2.2.2.1 _ _ sqZ _ _ sqΓ a h).symm
  · rw [dif_neg h]
    have : IsEmpty {z : Sp O ⟶ pullback Γ.ι (pullback.fst γ.c₂ y.1) // z ≫ pullback.snd Γ.ι (pullback.fst γ.c₂ y.1) ≫
        pullback.snd γ.c₂ y.1 = 𝟙 (Sp O) ∧ specMapOfRingHom₂ (residue O) ≫ z = a} := ⟨fun z => h (by
      rw [hmor, ← z.2.2, Category.assoc, z.2.1, Category.comp_id])⟩
    exact (finsum_of_isEmpty _).symm

end FibreRationalPoint

theorem weightStatement_of_separable_inputs {Λ : Type} [CommRing Λ] {l : ℕ} (hSp : ExtensionByZeroFramePullback.WeightSpecialization Λ) (hGl : GenericFibreWeightsAgree Λ l) (hMt : GenericWeightMatching.WtMatch Λ)
    (hGF : GenericWeightMatching.GenFin) (hM : ModelProperties Λ l) (hD : OpDef Λ l) : WtL Λ l := by
  intro O K _ _ _ _ _ hl hL A' A γ V _ Γ hPB hΓV JC eC heC κC hκC y hy hfin
  exact FibreRationalPoint.pt hSp hGl hMt hGF hM hD O K hl hL A' A γ V Γ hPB hΓV eC heC κC hκC y hy hfin
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace FrameEvaluation
variable {Λ : Type} [CommRing Λ]

theorem u_act {X Y : SmallScheme₂} (f : X ⟶ Y) (c : EtaleHypercohomology (done Λ Y) 0) (x : X) :
    lcEquiv X (ModuleCat.of Λ Λ) ((DerivedArrowOver.u f).act c 0) x = lcEquiv Y (ModuleCat.of Λ Λ) c (f x) :=
  lcEquiv_act f _ c x

theorem extensionFrame_value {G' Γz Z : SmallScheme₂} {jz : Γz ⟶ Z} {Jz : D Λ Z} (ez : DerivedArrowOver jz 0 (done Λ Γz) Jz)
    {κz : DerivedArrowOver (𝟙 Z) 0 (done Λ Z) Jz} (hκ : IsKap jz (Category.comp_id _) (DerivedArrowOver.id (done Λ Z)) ez κz)
    {g' : G' ⟶ Z} {J' : D Λ G'} {ψ : DerivedArrowOver g' 0 J' Jz} (hψ : ψ.IsCartesianOfDegree) {Ω : Type} [Field Ω]
    (a : Sp Ω ⟶ Γz) (a' : Sp Ω ⟶ G') (h : a' ≫ g' = a ≫ jz) (s : EtaleHypercohomology Jz 0) (q : Sp Ω) :
    lcEquiv _ (ModuleCat.of Λ Λ) ((frS ez ψ a a' h).act (ψ.act s 0) 0) q =
      lcEquiv _ (ModuleCat.of Λ Λ) (κz.act s 0) (jz (a q)) := by
  obtain ⟨κ1, hκ1⟩ := (hψ.bij (𝟙 G') g' (Category.id_comp g') 0 0 (add_zero 0) (done Λ G')).2
    ((DerivedArrowOver.u g').comp κz g' 0)
  simp only at hκ1
  rw [ExtensionByZeroFramePullback.extensionFrame_act ez hκ hψ hκ1 a a' h,
    DerivedArrowOver.act_act (ef := g') (a := 0) (b := 0) (d := 0) κ1 ψ s (Category.id_comp g') (by omega) (by omega)
      (by omega), hκ1,
    ← DerivedArrowOver.act_act (ef := g') (a := 0) (b := 0) (d := 0) (DerivedArrowOver.u g') κz s (Category.comp_id g') (by omega)
      (by omega) (by omega), u_act, u_act, ← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]

theorem mem_range_of_value_ne_zero {Γz Z : SmallScheme₂} {jz : Γz ⟶ Z} {Jz : D Λ Z} (hv : VanOn Jz (Set.range jz)ᶜ)
    (κz : DerivedArrowOver (𝟙 Z) 0 (done Λ Z) Jz) (s : EtaleHypercohomology Jz 0) (p : Z)
    (hp : lcEquiv Z (ModuleCat.of Λ Λ) (κz.act s 0) p ≠ 0) : p ∈ Set.range jz := by
  by_contra hc
  obtain ⟨y, hy, -⟩ := exists_small p
  have hq : (𝟙 Z) (y.x (closedPoint y.Ω)) ∉ Set.range jz := by
    have e : (𝟙 Z) (y.x (closedPoint y.Ω)) = p := by rw [← hy]; rfl
    rw [e]; exact hc
  have h0 := ExtensionByZeroFramePullback.kap_van hv (DerivedArrowOver.id_isCartesianOfDegree Jz) κz y.x hq
  apply hp
  have e2 := u_act y.x (κz.act s 0) (closedPoint y.Ω)
  have e3 : y.x (closedPoint y.Ω) = p := hy
  rw [e3] at e2
  rw [← e2,
    DerivedArrowOver.act_act (ef := y.x) (a := 0) (b := 0) (d := 0) (DerivedArrowOver.u y.x) κz s (Category.comp_id _) (by omega)
      (by omega) (by omega), h0, act_zero', map_zero]
  rfl

theorem isBaseChange_act_comm {X' S' S X : SmallScheme₂} {p : X ⟶ S} {p' : X' ⟶ S'} {g' : X' ⟶ X} {g : S' ⟶ S} {K : D Λ X}
    {L : D Λ S} {K' : D Λ X'} {L' : D Λ S'} {φ' : DerivedArrowOver p' 0 K' L'} {φ : DerivedArrowOver p 0 K L} {ψ : DerivedArrowOver g' 0 K' K}
    {χ : DerivedArrowOver g 0 L' L} (hb : IsBC φ' φ ψ χ) (w : EtaleHypercohomology L 0) : φ'.act (χ.act w 0) 0 = ψ.act (φ.act w 0) 0 := by
  rw [DerivedArrowOver.act_act (ef := g' ≫ p) (a := 0) (b := 0) (d := 0) φ' χ w hb.sq.w.symm (by omega) (by omega)
      (by omega), hb.w,
    ← DerivedArrowOver.act_act (ef := g' ≫ p) (a := 0) (b := 0) (d := 0) ψ φ w rfl (by omega) (by omega) (by omega)]

theorem tau_act {S Y : SmallScheme₂} {x : Y ⟶ S} {P : D Λ S} {P' : D Λ Y} {χ : DerivedArrowOver x 0 P' P}
    {τ : DerivedArrowOver (𝟙 S) 0 (done Λ S) P} {τ' : DerivedArrowOver (𝟙 Y) 0 (done Λ Y) P'} (hτ : τ'.comp χ x 0 = (DerivedArrowOver.u x).comp τ x 0)
    (w : EtaleHypercohomology P 0) : τ'.act (χ.act w 0) 0 = (DerivedArrowOver.u x).act (τ.act w 0) 0 := by
  rw [DerivedArrowOver.act_act (ef := x) (a := 0) (b := 0) (d := 0) τ' χ w (Category.id_comp x) (by omega) (by omega)
      (by omega), hτ,
    ← DerivedArrowOver.act_act (ef := x) (a := 0) (b := 0) (d := 0) (DerivedArrowOver.u x) τ w (Category.comp_id x) (by omega)
      (by omega) (by omega)]

theorem idx_iff {Γz Z S G' Y : SmallScheme₂} {jz : Γz ⟶ Z} {f : Z ⟶ S} {g' : G' ⟶ Z} {p' : G' ⟶ Y} {x : Y ⟶ S}
    (sq : IsPullback g' p' f x) (a : Y ⟶ Γz) :
    (∃ a' : Y ⟶ G', a' ≫ p' = 𝟙 _ ∧ a' ≫ g' = a ≫ jz) ↔ a ≫ jz ≫ f = x := by
  constructor
  · rintro ⟨a', h1, h2⟩
    rw [← Category.assoc, ← h2, Category.assoc, sq.w, ← Category.assoc, h1, Category.id_comp]
  · intro h
    refine ⟨sq.lift (a ≫ jz) (𝟙 _) (by rw [Category.assoc, h, Category.id_comp]), sq.lift_snd _ _ _,
      sq.lift_fst _ _ _⟩

theorem ev_finsum {X : SmallScheme₂} {ι : Type*} [Finite ι] (c : ι → EtaleHypercohomology (done Λ X) 0) (p : X) :
    lcEquiv X (ModuleCat.of Λ Λ) (∑ᶠ i, c i) p = ∑ᶠ i, lcEquiv X (ModuleCat.of Λ Λ) (c i) p := by
  have := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
  exact map_sum (LocallyConstant.evalₗ Λ p) _ _

theorem ev_smul {X : SmallScheme₂} (r : Λ) (c : EtaleHypercohomology (done Λ X) 0) (p : X) :
    lcEquiv X (ModuleCat.of Λ Λ) (r • c) p = r * lcEquiv X (ModuleCat.of Λ Λ) c p := by
  rw [map_smul, LocallyConstant.smul_apply, smul_eq_mul]

end FrameEvaluation
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace FrameSumValue
variable {Λ : Type} [CommRing Λ]

theorem fs_congr {α : Type*} {p q : α → Prop} (h : ∀ a, p a ↔ q a) (g : α → Λ) :
    ∑ᶠ a : {a // p a}, g a.1 = ∑ᶠ a : {a // q a}, g a.1 :=
  finsum_comp_equiv (f := fun b : {a // q a} => g b.1) (Equiv.subtypeEquivRight h)

theorem sum_val {S Z Γz G' : SmallScheme₂} {f : Z ⟶ S} {jz : Γz ⟶ Z} {Jz : D Λ Z} (ez : DerivedArrowOver jz 0 (done Λ Γz) Jz)
    {κz : DerivedArrowOver (𝟙 Z) 0 (done Λ Z) Jz} (hκ : IsKap jz (Category.comp_id _) (DerivedArrowOver.id (done Λ Z)) ez κz)
    {P : D Λ S} {φz : DerivedArrowOver f 0 Jz P} {Ω : Type} [Field Ω] {x : Sp Ω ⟶ S} {g' : G' ⟶ Z} {p' : G' ⟶ Sp Ω}
    {J' : D Λ G'} {P' : D Λ (Sp Ω)} {φ' : DerivedArrowOver p' 0 J' P'} {ψ : DerivedArrowOver g' 0 J' Jz} {χ : DerivedArrowOver x 0 P' P}
    (hb : IsBC φ' φz ψ χ) (hfin : {a : Sp Ω ⟶ Γz | a ≫ jz ≫ f = x}.Finite) (m : (Sp Ω ⟶ Γz) → Λ)
    (w0 : EtaleHypercohomology P 0) (q : Sp Ω) :
    lcEquiv (Sp Ω) (ModuleCat.of Λ Λ) (∑ᶠ a : {a : Sp Ω ⟶ Γz // ∃ a' : Sp Ω ⟶ G', a' ≫ p' = 𝟙 _ ∧
        a' ≫ g' = a ≫ jz}, m a.1 • (frS ez ψ a.1 (Classical.choose a.2) (Classical.choose_spec a.2).2).act
        (φ'.act (χ.act w0 0) 0) 0) q =
      ∑ᶠ a : {a : Sp Ω ⟶ Γz // a ≫ jz ≫ f = x},
        m a.1 * lcEquiv Z (ModuleCat.of Λ Λ) (κz.act (φz.act w0 0) 0) (jz (a.1 q)) := by
  have e := fun a => FrameEvaluation.idx_iff (jz := jz) hb.sq a
  have : Finite {a : Sp Ω ⟶ Γz // a ≫ jz ≫ f = x} := hfin.to_subtype
  have : Finite {a : Sp Ω ⟶ Γz // ∃ a' : Sp Ω ⟶ G', a' ≫ p' = 𝟙 _ ∧ a' ≫ g' = a ≫ jz} :=
    Finite.of_equiv _ (Equiv.subtypeEquivRight e).symm
  rw [FrameEvaluation.ev_finsum, ← fs_congr e (fun a => m a * lcEquiv Z (ModuleCat.of Λ Λ) (κz.act (φz.act w0 0) 0) (jz (a q)))]
  apply finsum_congr
  intro a
  rw [FrameEvaluation.ev_smul, FrameEvaluation.isBaseChange_act_comm hb, FrameEvaluation.extensionFrame_value ez hκ hb.c₁]

end FrameSumValue
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PointLiftExistence
variable {Λ : Type} [CommRing Λ]

theorem lift_ex (hFL : ExtensionByZeroFrames.FinLift) {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {Z Γz : SmallScheme₂}
    (f : Z ⟶ Sp O) [IsProper f] (jz : Γz ⟶ Z) [IsOpenImmersion jz] (F : LocallyConstant Z Λ)
    (hF : ∀ p, F p ≠ 0 → p ∈ Set.range jz)
    (hA : {a : Sp (ResidueField O) ⟶ Γz | a ≫ jz ≫ f = specMapOfRingHom₂ (residue O)}.Finite) (qK : Sp K) :
    (∀ b ∈ {b : Sp K ⟶ Γz | b ≫ jz ≫ f = specMapOfRingHom₂ (algebraMap O K)}, F (jz (b qK)) ≠ 0 →
      ∃ z : Sp O ⟶ Γz, z ≫ jz ≫ f = 𝟙 _ ∧ specMapOfRingHom₂ (algebraMap O K) ≫ z = b) ∧
    (∀ z z' : Sp O ⟶ Γz, z ≫ jz ≫ f = 𝟙 _ → z' ≫ jz ≫ f = 𝟙 _ →
      F (jz ((specMapOfRingHom₂ (algebraMap O K) ≫ z) qK)) ≠ 0 →
      specMapOfRingHom₂ (algebraMap O K) ≫ z = specMapOfRingHom₂ (algebraMap O K) ≫ z' → z = z') := by
  let S : Set Z := {p | F p ≠ 0}
  have hS : IsClopen S := (F.isLocallyConstant.isClopen_fiber 0).compl
  have hfin : {a : Sp (ResidueField O) ⟶ Z | a ≫ f = specMapOfRingHom₂ (residue O) ∧ a (closedPoint _) ∈ S}.Finite := by
    apply (hA.image (· ≫ jz)).subset
    rintro a ⟨ha1, ha2⟩
    obtain ⟨m, hm⟩ := factor_of_pt_c3 a jz (hF _ ha2)
    exact ⟨m, by simp only [Set.mem_ofPred_eq]; rw [← Category.assoc, hm, ha1], hm⟩
  have hpt : ∀ b : Sp K ⟶ Γz, F (jz (b qK)) ≠ 0 → (b ≫ jz) (closedPoint K) ∈ S := by
    intro b hb
    have e : (closedPoint K : Sp K) = qK := Subsingleton.elim _ _
    show F ((b ≫ jz) (closedPoint K)) ≠ 0
    rw [e, Scheme.Hom.comp_apply]; exact hb
  have hbf : ∀ b : Sp K ⟶ Γz, b ≫ jz ≫ f = specMapOfRingHom₂ (algebraMap O K) → (b ≫ jz) ≫ f = specMapOfRingHom₂ (algebraMap O K) := by
    intro b hb; rw [Category.assoc, hb]
  constructor
  · intro b hb hne
    obtain ⟨z0, ⟨hz0f, hz0b⟩, -⟩ := hFL O K f S hS hfin (b ≫ jz) (hbf b hb) (hpt b hne)
    have hr : Set.range z0 ⊆ Set.range jz := by
      rintro _ ⟨p, rfl⟩
      apply hF
      rw [locallyConstant_comp_isLocalRing_apply_eq F z0 p (specMapOfRingHom₂ (algebraMap O K) qK), ← Scheme.Hom.comp_apply, hz0b,
        Scheme.Hom.comp_apply]
      exact hne
    refine ⟨IsOpenImmersion.lift jz z0 hr, ?_, ?_⟩
    · rw [← Category.assoc, IsOpenImmersion.lift_fac, hz0f]
    · rw [← cancel_mono jz, Category.assoc, IsOpenImmersion.lift_fac, hz0b]
  · intro z z' hz hz' hne e
    have hb : (specMapOfRingHom₂ (algebraMap O K) ≫ z) ≫ jz ≫ f = specMapOfRingHom₂ (algebraMap O K) := by
      rw [Category.assoc, hz, Category.comp_id]
    have hu := hFL O K f S hS hfin ((specMapOfRingHom₂ (algebraMap O K) ≫ z) ≫ jz) (hbf _ hb) (hpt _ hne)
    rw [← cancel_mono jz]
    apply hu.unique
    · exact ⟨by rw [Category.assoc, hz], by rw [Category.assoc]⟩
    · exact ⟨by rw [Category.assoc, hz'], by rw [← Category.assoc, e]⟩

end PointLiftExistence
variable {Λ : Type} [CommRing Λ]

theorem specialFibreWeights_of_finLift (hFL : ExtensionByZeroFrames.FinLift) : ExtensionByZeroFramePullback.WeightSpecialization Λ := by
  intro O K _ _ _ _ Z Γz f _ jz _ Jz ez hez κz hκ P φz hφz τ mK hA hB hK G' g' p' J' P' φ' ψ χ hb τ' hτ' w
  have hJ : Bdd Jz := hez.bdd_c3 (bounded_single₂ _)
  have hP : Bdd P := hφz.bdd hJ
  obtain ⟨w0, hw0⟩ := ((acycMap_spm_residue (Λ := Λ) O).acyc hb.c₂ hP 0 0 (zero_add 0)).2 w
  simp only at hw0
  subst hw0
  have sqK := IsPullback.of_hasPullback f (specMapOfRingHom₂ (algebraMap O K))
  obtain ⟨φK, hbK⟩ := exists_isBC sqK φz (DerivedArrowOver.cartesianArrow (pullback.fst f (specMapOfRingHom₂ (algebraMap O K))) Jz)
    (DerivedArrowOver.cartesianArrow (specMapOfRingHom₂ (algebraMap O K)) P) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨τK, hτK⟩ := (hbK.c₂.bij (𝟙 _) (specMapOfRingHom₂ (algebraMap O K)) (Category.id_comp _) 0 0 (add_zero 0)
    (done Λ (Sp K))).2 ((DerivedArrowOver.u (specMapOfRingHom₂ (algebraMap O K))).comp τ (specMapOfRingHom₂ (algebraMap O K)) 0)
  simp only at hτK
  have HK := hK φK _ _ hbK τK hτK ((DerivedArrowOver.cartesianArrow (specMapOfRingHom₂ (algebraMap O K)) P).act w0 0)
  have hsupp := FrameEvaluation.mem_range_of_value_ne_zero hez.2 κz (φz.act w0 0)
  have qK : Sp K := closedPoint K
  have qs : Sp (ResidueField O) := closedPoint _
  obtain ⟨hsurj, hinj⟩ := PointLiftExistence.lift_ex hFL f jz _ hsupp hA qK
  have hS := FrameEvaluation.tau_act hτ' w0
  have hG := FrameEvaluation.tau_act hτK w0
  apply cohomology_zero_ext_of_isLocalRing qs
  rw [hS, FrameEvaluation.u_act, locallyConstant_spec_isLocalRing_apply_eq _ _ (specMapOfRingHom₂ (algebraMap O K) qK), ← FrameEvaluation.u_act, ← hG, HK,
    FrameSumValue.sum_val ez hκ hb hA (fun a => ∑ᶠ z : {z : Sp O ⟶ Γz // z ≫ jz ≫ f = 𝟙 _ ∧ specMapOfRingHom₂ (residue O) ≫ z = a},
      mK (specMapOfRingHom₂ (algebraMap O K) ≫ z.1)), FrameSumValue.sum_val ez hκ hbK hB]
  refine (SumOverLifts.sum_lifts (fun z : Sp O ⟶ Γz => z ≫ jz ≫ f = 𝟙 _) (fun z => specMapOfRingHom₂ (residue O) ≫ z)
    (fun z => specMapOfRingHom₂ (algebraMap O K) ≫ z) hA hB (fun a => lcEquiv Z (ModuleCat.of Λ Λ) (κz.act (φz.act w0 0) 0)
      (jz (a qs)))
    (fun b => lcEquiv Z (ModuleCat.of Λ Λ) (κz.act (φz.act w0 0) 0) (jz (b qK))) mK ?_ ?_ ?_ ?_ ?_).symm
  · intro z _
    simp only
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply z jz,
      ← Scheme.Hom.comp_apply z jz]
    exact locallyConstant_comp_isLocalRing_apply_eq _ (z ≫ jz) _ _
  · intro z hz
    show (specMapOfRingHom₂ (residue O) ≫ z) ≫ jz ≫ f = specMapOfRingHom₂ (residue O)
    rw [Category.assoc, hz, Category.comp_id]
  · intro z hz
    show (specMapOfRingHom₂ (algebraMap O K) ≫ z) ≫ jz ≫ f = specMapOfRingHom₂ (algebraMap O K)
    rw [Category.assoc, hz, Category.comp_id]
  · exact hinj
  · exact hsurj

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace FibreFinitenessCriterion

theorem open_eq_top {O : Type} [CommRing O] [IsLocalRing O] (V : (Sp O).Opens) (hV : closedPoint O ∈ V) :
    V = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  exact (IsLocalRing.specializes_closedPoint x).mem_open V.2 hV

set_option backward.isDefEq.respectTransparency.types false in
theorem finite_of_restrict {O : Type} [CommRing O] [IsLocalRing O] {C : SmallScheme₂} (c : C ⟶ Sp O) (V : (Sp O).Opens)
    (hV : closedPoint O ∈ V) (h : IsFinite (c ∣_ V)) : IsFinite c := by
  have hV' := open_eq_top V hV
  exact IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsFinite) (fun _ : Unit => V) (by simp [hV']) fun _ => h

theorem dominant_gen {O K : Type} [CommRing O] [Field K] [Algebra O K] [hO : Trait O K] :
    IsDominant (specMapOfRingHom₂ (algebraMap O K)) := by
  have := hO.dom
  have := hO.op
  refine ⟨?_⟩
  exact (specMapOfRingHom₂ (algebraMap O K)).isOpenEmbedding.isOpen_range.dense ⟨_, Set.mem_range_self (closedPoint K)⟩

theorem image_sub {K : Type} [Field K] {Z : SmallScheme₂} (b : Sp K ⟶ Z) [QuasiCompact b] (S : Set Z) (hS : IsClosed S)
    (hb : b (closedPoint K) ∈ S) (x : b.image) : b.imageι x ∈ S := by
  have h1 : b.imageι x ∈ Set.range b.imageι := Set.mem_range_self x
  have h2 : Set.range b.imageι = b.ker.support := Scheme.IdealSheafData.range_subschemeι _
  rw [h2, Scheme.Hom.support_ker] at h1
  refine closure_minimal ?_ hS h1
  rintro _ ⟨y, rfl⟩
  rwa [Subsingleton.elim y (closedPoint K)]

theorem residue_point_eq_closedPoint {O : Type} [CommRing O] [IsLocalRing O] (x : Sp (ResidueField O)) :
    specMapOfRingHom₂ (residue O) x = closedPoint O := by
  rw [Subsingleton.elim x (closedPoint (ResidueField O))]
  exact IsLocalRing.comap_closedPoint (residue O)

set_option backward.isDefEq.respectTransparency.types false in
theorem fib_fin {O : Type} [CommRing O] [IsLocalRing O] [IsAlgClosed (ResidueField O)] {I : SmallScheme₂} (c : I ⟶ Sp O)
    [LocallyOfFiniteType c] [QuasiCompact c]
    (h : {a : Sp (ResidueField O) ⟶ I | a ≫ c = specMapOfRingHom₂ (residue O)}.Finite) : (c ⁻¹' {closedPoint O}).Finite := by
  let g := specMapOfRingHom₂ (residue O)
  let F : SmallScheme₂ := pullback c g
  have : JacobsonSpace F := LocallyOfFiniteType.jacobsonSpace (pullback.snd c g)
  have : CompactSpace F := QuasiCompact.compactSpace_of_compactSpace (pullback.snd c g)
  let e := (pointEquivClosedPoint (pullback.snd c g)).symm
  have hinj : Function.Injective fun p : {p : Sp (ResidueField O) ⟶ F // p ≫ pullback.snd c g = 𝟙 _} =>
      (⟨p.1 ≫ pullback.fst c g, by rw [Set.mem_ofPred_eq, Category.assoc, pullback.condition, ← Category.assoc,
        p.2, Category.id_comp]⟩ : {a : Sp (ResidueField O) ⟶ I | a ≫ c = g}) := by
    rintro ⟨p, hp⟩ ⟨p', hp'⟩ hpp
    have hpp : p ≫ pullback.fst c g = p' ≫ pullback.fst c g := congrArg Subtype.val hpp
    exact Subtype.ext (pullback.hom_ext hpp (hp.trans hp'.symm))
  have : Finite {a : Sp (ResidueField O) ⟶ I | a ≫ c = g} := h.to_subtype
  have : Finite (closedPoints F) := Finite.of_injective _ (hinj.comp e.injective)
  have := JacobsonSpace.discreteTopology (Set.toFinite (closedPoints F))
  have : Finite F := finite_of_compact_of_discrete
  refine (Set.finite_range (pullback.fst c g)).subset fun x hx => ?_
  rw [Scheme.Pullback.range_fst]
  refine ⟨closedPoint (ResidueField O), ?_⟩
  rw [residue_point_eq_closedPoint]
  exact hx.symm

end FibreFinitenessCriterion

set_option backward.isDefEq.respectTransparency.types false in
theorem finLift : ExtensionByZeroFrames.FinLift := by
  intro O K _ _ _ hO Z f _ S hS hfin b hb hbS
  have := hO.dom
  have : QuasiCompact (b ≫ f) := by rw [hb]; infer_instance
  have : QuasiCompact b := QuasiCompact.of_comp b f
  let c : b.image ⟶ Sp O := b.imageι ≫ f
  have := hO.cl'
  have exists_place_above₆ : (c ⁻¹' {closedPoint O}).Finite := by
    refine FibreFinitenessCriterion.fib_fin c ?_
    have hi : Function.Injective fun a : Sp (ResidueField O) ⟶ b.image => a ≫ b.imageι := fun a a' h =>
      (cancel_mono b.imageι).1 h
    refine (hfin.preimage hi.injOn).subset fun a ha => ⟨?_, ?_⟩
    · show (a ≫ b.imageι) ≫ f = _
      rw [Category.assoc]; exact ha
    · exact FibreFinitenessCriterion.image_sub b S hS.isClosed hbS _
  obtain ⟨V, hV, hVf⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton c (closedPoint O) exists_place_above₆
  have : IsFinite c := FibreFinitenessCriterion.finite_of_restrict c V hV hVf
  have hc : b.toImage ≫ c = specMapOfRingHom₂ (algebraMap O K) := by
    simp only [c, Scheme.Hom.toImage_imageι_assoc, hb]
  obtain ⟨⟨y, hy⟩, hy'⟩ := (bijective_section_to_generic_point (K := K) c).2 ⟨b.toImage, hc⟩
  have hy'' : specMapOfRingHom₂ (algebraMap O K) ≫ y = b.toImage := congrArg Subtype.val hy'
  have := FibreFinitenessCriterion.dominant_gen (O := O) (K := K)
  refine ⟨y ≫ b.imageι, ⟨?_, ?_⟩, ?_⟩
  · rw [Category.assoc]; exact hy
  · rw [← Category.assoc, hy'', Scheme.Hom.toImage_imageι]
  · rintro z' ⟨hz1, hz2⟩
    refine ext_of_isDominant_of_isSeparated f ?_ (specMapOfRingHom₂ (algebraMap O K)) ?_
    · rw [hz1, Category.assoc]; exact hy.symm
    · rw [hz2, ← Category.assoc, hy'', Scheme.Hom.toImage_imageι]

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace PointIndicatorClass
variable {Λ : Type} [CommRing Λ]

theorem u_act_id {X Y : SmallScheme₂} (a : Y ⟶ X) : (DerivedArrowOver.u a).act (DerivedArrowOver.id (done Λ X)) 0 = DerivedArrowOver.id _ :=
  ((DerivedArrowOver.cst_isCartesianOfDegree (f := a) _).bij (𝟙 _) a (by simp) 0 0 rfl _).1 (by
    dsimp only; rw [DerivedArrowOver.act_comp_u _ _ (zero_add 0), DerivedArrowOver.comp_id, DerivedArrowOver.id_comp])

theorem range_fieldPoint {Ω : Type} [Field Ω] {Z : SmallScheme₂} (a : Sp Ω ⟶ Z) :
    Set.range a = {a (IsLocalRing.closedPoint Ω)} := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    rw [Subsingleton.elim y (IsLocalRing.closedPoint Ω)]
    rfl
  · rintro rfl
    exact ⟨_, rfl⟩

theorem exists_indicator_class_of_clopen {G Γ G1 : SmallScheme₂} {jΓ : Γ ⟶ G} [IsOpenImmersion jΓ] {JG : D Λ G} (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG)
    (heG : eG.IsCartesianOfDegree) {g1 : G1 ⟶ G} {J1 : D Λ G1} {ψ1 : DerivedArrowOver g1 0 J1 JG} (hψ1 : ψ1.IsCartesianOfDegree) (V : G1.Opens)
    (hV : IsClosed (V : Set G1)) (k : V.toScheme ⟶ Γ) (hk : k ≫ jΓ = V.ι ≫ g1) :
    ∃ v : EtaleHypercohomology J1 0, (∀ {Ω : Type} [Field Ω] [IsAlgClosed Ω] (a : Sp Ω ⟶ Γ) (a1 : Sp Ω ⟶ G1)
      (h : a1 ≫ g1 = a ≫ jΓ), a1 (IsLocalRing.closedPoint Ω) ∈ V → (frS eG ψ1 a a1 h).act v 0 = DerivedArrowOver.id _) ∧
      (∀ {Ω : Type} [Field Ω] [IsAlgClosed Ω] (a : Sp Ω ⟶ Γ) (a1 : Sp Ω ⟶ G1)
      (h : a1 ≫ g1 = a ≫ jΓ), a1 (IsLocalRing.closedPoint Ω) ∉ V → (frS eG ψ1 a a1 h).act v 0 = 0) := by
  obtain ⟨E, e0, he0, -, -⟩ := exists_isExt0 V.ι (done Λ V.toScheme)
  have : IsClosedImmersion V.ι := IsClosedImmersion.of_isPreimmersion _ (by simpa using hV)
  have hp : e0.IsPush := he0.1.isPush_closed he0.2
  obtain ⟨w0, hw0⟩ := (hp.acyc 0 0 (by simp)).2 (DerivedArrowOver.id (done Λ V.toScheme))
  have hw0' : e0.act w0 0 = DerivedArrowOver.id _ := hw0
  obtain ⟨β, hβ⟩ := (hψ1.bij V.ι (k ≫ jΓ) hk.symm 0 0 (by simp) (done Λ V.toScheme)).2
    ((DerivedArrowOver.u k).comp eG (k ≫ jΓ) 0)
  have hβ' : β.comp ψ1 (k ≫ jΓ) 0 hk.symm = (DerivedArrowOver.u k).comp eG (k ≫ jΓ) 0 := hβ
  have hβc : β.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := k ≫ jΓ) (k := 0) hk.symm (by simp)
    (by rw [hβ']; exact (DerivedArrowOver.cst_isCartesianOfDegree _).comp heG rfl (by simp)) hψ1
  have sq : IsPullback V.ι (𝟙 V.toScheme) (𝟙 G1) V.ι := IsPullback.of_vert_isIso ⟨by simp⟩
  obtain ⟨a, ha, -⟩ := he0.bij sq β hβc 0 (DerivedArrowOver.id (done Λ V.toScheme))
  refine ⟨a.act w0 0, ?_, ?_⟩
  · intro Ω _ _ a' a1 h hm
    rw [DerivedArrowOver.act_act (ef := a1) (a := 0) (b := 0) (d := 0) _ a w0 (Category.comp_id _) (by omega) (by omega)
      (by omega)]
    have hr : Set.range a1 ⊆ Set.range V.ι := by
      rw [range_fieldPoint, Scheme.Opens.range_ι]; simpa using hm
    set s := IsOpenImmersion.lift V.ι a1 hr with hsdef
    have hs : s ≫ V.ι = a1 := IsOpenImmersion.lift_fac _ _ _
    have has : a' = s ≫ k := by
      rw [← cancel_mono jΓ, ← h, Category.assoc, hk, ← Category.assoc, hs]
    subst has
    have hfr : frS eG ψ1 (s ≫ k) a1 h = (DerivedArrowOver.u s).comp β a1 0 hs := by
      symm
      apply ExtensionByZeroFrames.extensionFrame_unique eG hψ1
      rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.u s) β ψ1 (ef := a1) (fg := k ≫ jΓ) (efg := (s ≫ k) ≫ jΓ) (a := 0) (b := 0) (c := 0)
          hs hk.symm h (by omega) (by omega) (by omega), hβ',
        ← DerivedArrowOver.comp_assoc (DerivedArrowOver.u s) (DerivedArrowOver.u k) eG (ef := s ≫ k) (fg := k ≫ jΓ) (efg := (s ≫ k) ≫ jΓ)
          (a := 0) (b := 0) (c := 0) rfl rfl (Category.assoc _ _ _) (by omega) (by omega) (by omega),
        DerivedArrowOver.cst_comp]
    rw [hfr, DerivedArrowOver.comp_assoc (DerivedArrowOver.u s) β a (ef := a1) (fg := V.ι ≫ 𝟙 G1) (efg := a1) (a := 0) (b := 0) (c := 0)
        hs rfl (Category.comp_id _) (by omega) (by omega) (by omega), ha,
      ← DerivedArrowOver.act_act (ef := a1) (a := 0) (b := 0) (d := 0) (DerivedArrowOver.u s) _ w0 (by rw [Category.comp_id]; exact hs)
        (by omega) (by omega) (by omega),
      ← DerivedArrowOver.act_act (ef := V.ι ≫ 𝟙 G1) (a := 0) (b := 0) (d := 0) (DerivedArrowOver.id _) e0 w0 (by simp) (by omega)
        (by omega) (by omega), hw0', DerivedArrowOver.act_id_map _ _ (by omega), DerivedArrowOver.id_comp, u_act_id]
  · intro Ω _ _ a' a1 h hm
    rw [DerivedArrowOver.act_act (ef := a1) (a := 0) (b := 0) (d := 0) _ a w0 (Category.comp_id _) (by omega) (by omega)
      (by omega)]
    have hz : IsZero ((derivedEtalePullback Λ a1).obj E) := he0.2 ⟨Ω, a1⟩ (by
      rw [Scheme.Opens.range_ι]; exact hm)
    rw [hz.eq_of_src ((frS eG ψ1 a' a1 h).comp a a1 0) 0]
    exact DerivedArrowOver.zero_act _ _

end PointIndicatorClass
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace AffinePushBaseChange
variable {Λ : Type} [CommRing Λ]

theorem quasiSeparated_of_isAffine (Y : SmallScheme₂) [IsAffine Y] : IsQuasiCompactSeparated Y := ⟨inferInstance, inferInstance⟩

theorem exists_push_baseChange {X G : SmallScheme₂} {p : G ⟶ X} (hp : UniversalPushforwardBaseChange Λ p) {JG : D Λ G} (hJ : Bdd JG) {P : D Λ X}
    {φ : DerivedArrowOver p 0 JG P} (hφ : φ.IsPush) {Ω : Type} [Field Ω] (x : Sp Ω ⟶ X) :
    ∃ (G1 : SmallScheme₂) (g1 : G1 ⟶ G) (p1 : G1 ⟶ Sp Ω) (J1 : D Λ G1) (P1 : D Λ (Sp Ω)) (φ1 : DerivedArrowOver p1 0 J1 P1)
      (ψ1 : DerivedArrowOver g1 0 J1 JG) (χ1 : DerivedArrowOver x 0 P1 P), IsBC φ1 φ ψ1 χ1 ∧ φ1.IsPush := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (x (closedPoint Ω))) isOpen_univ
  let V : X.Opens := U
  have hxV : x (closedPoint Ω) ∈ V := hxU
  have : IsAffine V.toScheme := hU
  have : IsQuasiCompactSeparated V.toScheme := quasiSeparated_of_isAffine _
  have : IsQuasiCompactSeparated (Sp Ω) := quasiSeparated_of_isAffine _
  have hr : Set.range x ⊆ Set.range V.ι := by
    rw [PointIndicatorClass.range_fieldPoint, Scheme.Opens.range_ι]
    simpa using hxV
  let xU := IsOpenImmersion.lift V.ι x hr
  have hxU' : xU ≫ V.ι = x := IsOpenImmersion.lift_fac _ _ _
  have sq1 := IsPullback.of_hasPullback p V.ι
  obtain ⟨φU, hbU⟩ := exists_isBC sq1 φ (DerivedArrowOver.cartesianArrow (pullback.fst p V.ι) JG) (DerivedArrowOver.cartesianArrow V.ι P) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hφU : φU.IsPush := baseChangeAlong_etale p V.ι φU φ _ _ hbU hJ hφ
  have hJU : Bdd ((derivedEtalePullback Λ (pullback.fst p V.ι)).obj JG) := (DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd hJ
  have hbc : BCAlong Λ (pullback.snd p V.ι) xU := (hp.bc sq1).baseChangeAlong_of_properBaseChange xU
  have sq2 := IsPullback.of_hasPullback (pullback.snd p V.ι) xU
  obtain ⟨φ1, hb1⟩ := exists_isBC sq2 φU (DerivedArrowOver.cartesianArrow (pullback.fst (pullback.snd p V.ι) xU) _)
    (DerivedArrowOver.cartesianArrow xU ((derivedEtalePullback Λ V.ι).obj P)) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hφ1 : φ1.IsPush := hbc φ1 φU _ _ hb1 hJU hφU
  have H := hb1.trans4i hbU
  have key : ∀ (y : Sp Ω ⟶ X) (hy : xU ≫ V.ι = y), ∃ (G1 : SmallScheme₂) (g1 : G1 ⟶ G) (p1 : G1 ⟶ Sp Ω) (J1 : D Λ G1)
      (P1 : D Λ (Sp Ω)) (φ1 : DerivedArrowOver p1 0 J1 P1) (ψ1 : DerivedArrowOver g1 0 J1 JG) (χ1 : DerivedArrowOver y 0 P1 P),
      IsBC φ1 φ ψ1 χ1 ∧ φ1.IsPush := by
    intro y hy
    subst hy
    exact ⟨_, _, _, _, _, φ1, _, _, H, hφ1⟩
  exact key x hxU'

end AffinePushBaseChange
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace ZeroExtensionFrameBaseChange
variable {Λ : Type} [CommRing Λ]

theorem extensionFrame_baseChange {G Γ G' Γ' G2 W : SmallScheme₂} {jΓ : Γ ⟶ G} {jΓ' : Γ' ⟶ G'} {g' : G' ⟶ G} {h : Γ' ⟶ Γ}
    (hw : h ≫ jΓ = jΓ' ≫ g') {JG : D Λ G} {JG' : D Λ G'} {J2 : D Λ G2} (eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG)
    (eG' : DerivedArrowOver jΓ' 0 (done Λ Γ') JG') (ψ : DerivedArrowOver g' 0 JG' JG)
    (hc : eG'.comp ψ (jΓ' ≫ g') 0 = (DerivedArrowOver.u h).comp eG (jΓ' ≫ g') 0 hw) {g2 : G2 ⟶ G'} (ψ2 : DerivedArrowOver g2 0 J2 JG')
    (hψ : ψ.IsCartesianOfDegree) (hψ2 : ψ2.IsCartesianOfDegree) (b : W ⟶ Γ') (b2 : W ⟶ G2) (hb : b2 ≫ g2 = b ≫ jΓ')
    (hb' : b2 ≫ g2 ≫ g' = (b ≫ h) ≫ jΓ) :
    frS eG' ψ2 b b2 hb = frS eG (ψ2.comp ψ (g2 ≫ g') 0) (b ≫ h) b2 hb' := by
  have e3 : (b ≫ jΓ') ≫ g' = (b ≫ h) ≫ jΓ := by rw [Category.assoc, Category.assoc, hw]
  apply ExtensionByZeroFrames.extensionFrame_unique eG (hψ2.comp hψ rfl (by omega))
  rw [← DerivedArrowOver.comp_assoc (frS eG' ψ2 b b2 hb) ψ2 ψ (ef := b ≫ jΓ') (fg := g2 ≫ g') (efg := (b ≫ h) ≫ jΓ)
      (a := 0) (b := 0) (c := 0) hb rfl e3 (by omega) (by omega) (by omega),
    ExtensionByZeroFrames.extensionFrame_comp eG' hψ2 b b2 hb,
    DerivedArrowOver.comp_assoc (DerivedArrowOver.u b) eG' ψ (ef := b ≫ jΓ') (fg := jΓ' ≫ g') (efg := (b ≫ h) ≫ jΓ)
      (a := 0) (b := 0) (c := 0) rfl rfl e3 (by omega) (by omega) (by omega), hc,
    ← DerivedArrowOver.comp_assoc (DerivedArrowOver.u b) (DerivedArrowOver.u h) eG (ef := b ≫ h) (fg := jΓ' ≫ g') (efg := (b ≫ h) ≫ jΓ)
      (a := 0) (b := 0) (c := 0) rfl hw rfl (by omega) (by omega) (by omega), DerivedArrowOver.cst_comp]

end ZeroExtensionFrameBaseChange

open ZeroExtensionFrameBaseChange in
theorem weightBaseChange_holds (Λ : Type) [CommRing Λ] : WeightUniquenessBaseChange.WeightBaseChange Λ := by
  intro X X' G G' Γ Γ' p p' g g' sq jΓ jΓ' h _ _ sqΓ JG JG' eG eG' ψ heG heG' hc P K P' K' φ φ' χ hbc u u' κ hu
    Ω _ x' ε' m hW G2 g2 p2 J2 P2 φ2 ψ2 χ2 hb2 τ2 hτ2 w
  have hb := hb2.trans4i hbc
  have hτ : τ2.comp (χ2.comp χ (x' ≫ g) 0) (x' ≫ g) 0 = (ε'.comp κ (x' ≫ g) 0).comp u (x' ≫ g) 0 := by
    rw [← DerivedArrowOver.comp_assoc τ2 χ2 χ (ef := x') (fg := x' ≫ g) (efg := x' ≫ g) (a := 0) (b := 0) (c := 0)
        (Category.id_comp _) rfl rfl (by omega) (by omega) (by omega), hτ2,
      DerivedArrowOver.comp_assoc ε' u' χ (ef := x') (fg := g) (efg := x' ≫ g) (a := 0) (b := 0) (c := 0)
        (Category.comp_id _) (Category.id_comp _) rfl (by omega) (by omega) (by omega), hu,
      ← DerivedArrowOver.comp_assoc ε' κ u (ef := x' ≫ g) (fg := g) (efg := x' ≫ g) (a := 0) (b := 0) (c := 0)
        rfl (Category.comp_id _) (Category.comp_id _) (by omega) (by omega) (by omega)]
  rw [hW φ2 (ψ2.comp ψ (g2 ≫ g') 0) (χ2.comp χ (x' ≫ g) 0) hb τ2 hτ w]
  have hsec : ∀ {a2 b2 : Sp Ω ⟶ G2}, a2 ≫ p2 = 𝟙 _ → b2 ≫ p2 = 𝟙 _ → a2 ≫ g2 ≫ g' = b2 ≫ g2 ≫ g' → a2 = b2 :=
    fun h1 h2 h3 => hb.sq.hom_ext h3 (h1.trans h2.symm)
  let f : {b : Sp Ω ⟶ Γ' // ∃ b2 : Sp Ω ⟶ G2, b2 ≫ p2 = 𝟙 _ ∧ b2 ≫ g2 = b ≫ jΓ'} →
      {a : Sp Ω ⟶ Γ // ∃ a2 : Sp Ω ⟶ G2, a2 ≫ p2 = 𝟙 _ ∧ a2 ≫ g2 ≫ g' = a ≫ jΓ} := fun b =>
    ⟨b.1 ≫ h, b.2.choose, b.2.choose_spec.1, by
      rw [← Category.assoc, b.2.choose_spec.2, Category.assoc, Category.assoc, sqΓ.w]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro b b' e
      have e1 : b.1 ≫ h = b'.1 ≫ h := congrArg Subtype.val e
      have e2 : b.2.choose = b'.2.choose := hsec b.2.choose_spec.1 b'.2.choose_spec.1 (by
        rw [← Category.assoc, b.2.choose_spec.2, ← Category.assoc, b'.2.choose_spec.2, Category.assoc,
          Category.assoc, ← sqΓ.w, ← Category.assoc, e1, Category.assoc])
      apply Subtype.ext
      apply sqΓ.hom_ext e1
      rw [← b.2.choose_spec.2, ← b'.2.choose_spec.2, e2]
    · intro a
      obtain ⟨a2, h1, h2⟩ := a.2
      have hl : a.1 ≫ jΓ = (a2 ≫ g2) ≫ g' := by rw [Category.assoc, h2]
      refine ⟨⟨sqΓ.lift a.1 (a2 ≫ g2) hl, a2, h1, (sqΓ.lift_snd _ _ _).symm⟩, Subtype.ext ?_⟩
      exact sqΓ.lift_fst _ _ _
  rw [← finsum_comp_equiv (Equiv.ofBijective f hf)]
  have key : ∀ (b : Sp Ω ⟶ Γ') (b2 : Sp Ω ⟶ G2) (hb : b2 ≫ g2 = b ≫ jΓ') (a2 : Sp Ω ⟶ G2)
      (ha1 : a2 ≫ p2 = 𝟙 _) (hb1 : b2 ≫ p2 = 𝟙 _) (ha : a2 ≫ g2 ≫ g' = (b ≫ h) ≫ jΓ) (v : EtaleHypercohomology J2 0),
      (frS eG (ψ2.comp ψ (g2 ≫ g') 0) (b ≫ h) a2 ha).act v 0 = (frS eG' ψ2 b b2 hb).act v 0 := by
    intro b b2 hb a2 ha1 hb1 ha v
    have e : a2 = b2 := hsec ha1 hb1 (by
      rw [ha, ← Category.assoc b2, hb]; simp only [Category.assoc, sqΓ.w])
    subst e
    rw [extensionFrame_baseChange sqΓ.w eG eG' ψ hc ψ2 hbc.c₁ hb2.c₁ b a2 hb ha]
  refine finsum_congr fun b => ?_
  exact congrArg (fun t => m (b.1 ≫ h) • t) (key b.1 b.2.choose b.2.choose_spec.2 (f b).2.choose
    (f b).2.choose_spec.1 b.2.choose_spec.1 (f b).2.choose_spec.2 _)

end NearbyCycles
end
end
