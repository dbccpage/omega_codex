import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ExtAsArrows
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ArrowCalculus
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.WeightsAndTraces
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.FiniteSchemes
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ProjectiveLine
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.ExtendedKummerOperator
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.ArrowLemmas
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ClopenPoints
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ShriekVanishing
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace SheafMapVanishing
variable {Λ : Type} [CommRing Λ] {Ω : Type} [Field Ω] [IsAlgClosed Ω]

theorem sh_map_zero (F : Sh Λ (Sp Ω)) (a : F ⟶ one Λ (Sp Ω))
    (h : ∀ c : one Λ (Sp Ω) ⟶ F, c ≫ a = 0) : a = 0 := by
  have := cst_isEquivalence (Λ := Λ) (Ω := Ω)
  let E := cst Λ (Sp Ω)
  let M := E.objPreimage F
  let i : E.obj M ≅ F := E.objObjPreimageIso F
  let a₀ : M ⟶ ModuleCat.of Λ Λ := E.preimage (i.hom ≫ a)
  have ha₀ : E.map a₀ = i.hom ≫ a := E.map_preimage _
  have h0 : a₀ = 0 := by
    ext m
    let b₀ : ModuleCat.of Λ Λ ⟶ M := ModuleCat.ofHom (LinearMap.toSpanSingleton Λ M m)
    have hb : E.map (b₀ ≫ a₀) = 0 := by
      rw [E.map_comp, ha₀, ← Category.assoc]
      exact h _
    have hb' : b₀ ≫ a₀ = 0 := E.map_injective (by rw [hb, E.map_zero])
    have := congrArg (fun q : ModuleCat.of Λ Λ ⟶ ModuleCat.of Λ Λ => q.hom (1 : Λ)) hb'
    have hb1 : b₀.hom (1 : Λ) = m := by
      change (LinearMap.toSpanSingleton Λ M m) 1 = m
      rw [LinearMap.toSpanSingleton_apply, one_smul]
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, hb1] at this
    simpa using this
  have : i.hom ≫ a = 0 := by rw [← ha₀, h0, E.map_zero]
  simpa using (cancel_epi i.hom).1 (this.trans (comp_zero).symm)

end SheafMapVanishing
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace SheafMapGlobalSections
variable {Λ : Type} [CommRing Λ]

theorem push_sheaf {C X : SmallScheme₂} {c : C ⟶ X} [IsIntegralHom c] {P : D Λ X} {φ : DerivedArrowOver c 0 (done Λ C) P}
    (hφ : φ.IsPush) : P.IsGE 0 ∧ P.IsLE 0 := by
  obtain ⟨L, φ₀, h₀, hge, hle⟩ := exists_push_integral c (done Λ C)
  obtain ⟨e, he, -⟩ := push_unique hφ h₀
  have : L.IsGE 0 := hge 0 inferInstance
  have : L.IsLE 0 := hle 0 inferInstance
  exact ⟨EtaleCohomologyTheory.IsCartesianOfDegree.isGE he 0 0 (add_zero 0), EtaleCohomologyTheory.IsCartesianOfDegree.isLE he 0 0 (add_zero 0)⟩

theorem ofSh_zero' {X Y : SmallScheme₂} {f : X ⟶ Y} {F : Sh Λ X} {G : Sh Λ Y} :
    DerivedArrowOver.ofSh (0 : (pb Λ f).obj G ⟶ F) = 0 := by
  have := DerivedArrowOver.ofSh_smul (f := f) (0 : Λ) (0 : (pb Λ f).obj G ⟶ F)
  simpa using this

theorem eq_zero_of_act {Ω : Type} [Field Ω] [IsAlgClosed Ω] {P : D Λ (Sp Ω)} [P.IsGE 0] [P.IsLE 0]
    (τ : DerivedArrowOver (𝟙 (Sp Ω)) 0 (done Λ (Sp Ω)) P) (h : ∀ w : EtaleHypercohomology P 0, τ.act w 0 = 0) : τ = 0 := by
  obtain ⟨F, e, he⟩ := exists_single_isCartesianOfDegree P 0
  obtain ⟨a, ha⟩ := DerivedArrowOver.ofSh_bij.2 (τ.comp e (𝟙 _) 0)
  have key : ∀ b : (pb Λ (𝟙 (Sp Ω))).obj (one Λ (Sp Ω)) ⟶ F, (pb Λ (𝟙 (Sp Ω))).map b ≫ a = 0 := by
    intro b
    have h1 := h (e.comp (DerivedArrowOver.ofSh b) (𝟙 _) 0)
    rw [DerivedArrowOver.act_id_map τ _ (add_zero 0)] at h1
    rw [← DerivedArrowOver.comp_assoc τ e (DerivedArrowOver.ofSh b) (ef := 𝟙 _) (fg := 𝟙 _) (efg := 𝟙 _) (a := 0) (b := 0) (c := 0)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), ← ha,
      DerivedArrowOver.ofSh_comp a b (Category.id_comp _), ← ofSh_zero'] at h1
    have h2 := DerivedArrowOver.ofSh_bij.1 h1
    rw [← Category.assoc] at h2
    exact (cancel_epi _).1 (h2.trans (comp_zero).symm)
  have hn : ∀ b : (pb Λ (𝟙 (Sp Ω))).obj (one Λ (Sp Ω)) ⟶ F, (pb Λ (𝟙 (Sp Ω))).map b =
      (etalePullbackIdIso Λ (Sp Ω)).hom.app ((pb Λ (𝟙 (Sp Ω))).obj (one Λ (Sp Ω))) ≫ b ≫ (etalePullbackIdIso Λ (Sp Ω)).inv.app F := by
    intro b
    exact (NatIso.naturality_2 (etalePullbackIdIso Λ (Sp Ω)) b).symm
  have ha0 : a = 0 := by
    apply SheafMapVanishing.sh_map_zero
    intro c
    have hk := key ((etalePullbackIdIso Λ (Sp Ω)).hom.app (one Λ (Sp Ω)) ≫ c ≫ (etalePullbackIdIso Λ (Sp Ω)).hom.app F)
    rw [hn] at hk
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc] at hk
    rw [← Category.assoc, ← Category.assoc] at hk
    exact (cancel_epi _).1 (hk.trans (comp_zero).symm)
  rw [ha0, ofSh_zero'] at ha
  have hb := (he.bij (𝟙 _) (𝟙 _) (Category.id_comp _) 0 0 (add_zero 0) (done Λ (Sp Ω))).1
  apply hb
  change τ.comp e (𝟙 _) 0 = (0 : DerivedArrowOver (𝟙 (Sp Ω)) 0 (done Λ (Sp Ω)) P).comp e (𝟙 _) 0
  rw [← ha, DerivedArrowOver.zero_comp]

end SheafMapGlobalSections
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace StalkMapVanishing
variable {Λ : Type} [CommRing Λ]

theorem stalk_zero {C X : SmallScheme₂} {c : C ⟶ X} [IsFinite c] {P : D Λ X} {φ : DerivedArrowOver c 0 (done Λ C) P}
    (hφ : φ.IsPush) (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ X)
    (m : (Sp Ω ⟶ C) → Λ) (hw : IsWt φ τ x m) (hm : ∀ z, z ≫ c = x → m z = 0) :
    (DerivedArrowOver.u x).comp τ x 0 = 0 := by
  obtain ⟨X1, g1, c1, hc1, P1, φ1, χ1, hb, hφ1⟩ := exists_finite_isBC_isPush hφ x
  obtain ⟨τ1, hτ1⟩ := hb.wtTau τ
  have hP := SheafMapGlobalSections.push_sheaf hφ1
  have := hP.1
  have := hP.2
  have h0 : τ1 = 0 := by
    apply SheafMapGlobalSections.eq_zero_of_act
    intro w
    rw [hw φ1 χ1 hb τ1 hτ1 0 w]
    apply finsum_eq_zero_of_forall_eq_zero
    intro a
    have : m (a.1 ≫ g1) = 0 := by
      apply hm
      rw [Category.assoc, hb.sq.w, ← Category.assoc, a.2, Category.id_comp]
    rw [this, zero_smul]
  rw [← hτ1, h0, DerivedArrowOver.zero_comp]

end StalkMapVanishing
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace TriangleBijectivePushforward
variable {Λ : Type} [CommRing Λ] {Y : SmallScheme₂}
theorem push_van_zero {U : SmallScheme₂} (j : U ⟶ Y) [IsOpenImmersion j] {K' : D Λ U} {R M : D Λ Y} {φ : DerivedArrowOver j 0 K' R}
    (hφ : φ.IsPush) (hM : VanOn M (Set.range j)) (q : ℤ) (x : DerivedArrowOver (𝟙 Y) q R M) : x = 0 := by
  refine (hφ.bij (𝟙 Y) j (Category.comp_id j) q q (zero_add q) M).1 ?_
  dsimp only
  rw [DerivedArrowOver.comp_zero]
  exact DerivedArrowOver.eq_zero_of_van _ (T' := Set.univ) (T := Set.range j) isClosed_univ
    (fun x hx => (hx trivial).elim) hM (fun y _ => ⟨y, rfl⟩)
theorem tri_bij {K R C M : D Λ Y} (T : Tri K R C) (hR : ∀ q (x : DerivedArrowOver (𝟙 Y) q R M), x = 0) (q k : ℤ)
    (hk : 1 + q = k) : Function.Bijective fun y : DerivedArrowOver (𝟙 Y) q C M => T.c.comp y (𝟙 Y) k := by
  constructor
  · intro y y' h
    have h0 : T.c.comp (y - y') (𝟙 Y) k = 0 := by
      have := (T.c.gam_L (𝟙 Y) M (𝟙 Y) q k).map_sub y y'
      simp only [DerivedArrowOver.gam_L, LinearMap.coe_mk, AddHom.coe_mk] at this
      rw [this]; exact sub_eq_zero.2 h
    obtain ⟨z, hz⟩ := T.ex₃ q k hk M (y - y') h0
    rw [hR _ z, DerivedArrowOver.comp_zero] at hz
    exact sub_eq_zero.1 hz.symm
  · intro x
    exact T.ex₁ q k hk M x (hR _ _)
end TriangleBijectivePushforward
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace CartesianArrowBijective
open TriangleBijectivePushforward
variable {Λ : Type} [CommRing Λ] {Y U : SmallScheme₂} (j : U ⟶ Y) [IsOpenImmersion j]
theorem factor {K R C P : D Λ Y} (T : Tri K R C) {K' : D Λ U} {φ : DerivedArrowOver j 0 K' R} (hφ : φ.IsPush)
    (hP : VanOn P (Set.range j)) (β : DerivedArrowOver (𝟙 Y) 2 K P) : ∃! γ : DerivedArrowOver (𝟙 Y) 1 C P, T.c.comp γ (𝟙 Y) 2 = β :=
  (tri_bij T (push_van_zero j hφ hP) 1 2 rfl).existsUnique β
theorem bijective_comp_of_cartesian_factor {K R C P : D Λ Y} (T : Tri K R C) {K' : D Λ U} {φ : DerivedArrowOver j 0 K' R} (hφ : φ.IsPush)
    {β : DerivedArrowOver (𝟙 Y) 2 K P} {γ : DerivedArrowOver (𝟙 Y) 1 C P} (hγ : γ.IsCartesianOfDegree) (hβ : T.c.comp γ (𝟙 Y) 2 = β)
    (M : D Λ Y) (hM : VanOn M (Set.range j)) (m : ℤ) :
    Function.Bijective fun c : DerivedArrowOver (𝟙 Y) m P M => β.comp c (𝟙 Y) (2 + m) := by
  have e : (fun c : DerivedArrowOver (𝟙 Y) m P M => β.comp c (𝟙 Y) (2 + m)) =
      (fun y : DerivedArrowOver (𝟙 Y) (1 + m) C M => T.c.comp y (𝟙 Y) (2 + m)) ∘
        (fun c : DerivedArrowOver (𝟙 Y) m P M => γ.comp c (𝟙 Y) (1 + m)) := by
    funext c
    subst hβ
    exact DerivedArrowOver.gam_asc T.c γ c (𝟙 Y) (1 + m)
  rw [e]
  exact (tri_bij T (push_van_zero j hφ hM) (1 + m) (2 + m) (by omega)).comp (hγ.gam_bij (𝟙 Y) m (1 + m) rfl M)
theorem isCartesianOfDegree_of_inv {K K' : D Λ Y} {n n' : ℤ} (hn : n + n' = 0) (α : DerivedArrowOver (𝟙 Y) n K K') (β : DerivedArrowOver (𝟙 Y) n' K' K)
    (h1 : α.comp β (𝟙 Y) 0 = DerivedArrowOver.id K) (h2 : β.comp α (𝟙 Y) 0 = DerivedArrowOver.id K') : α.IsCartesianOfDegree := by
  refine DerivedArrowOver.isCartesianOfDegree_of_bij α fun m k hk J => ?_
  rw [Function.bijective_iff_has_inverse]
  refine ⟨fun γ => γ.comp β (𝟙 Y) m (by simp) (by omega), fun γ => ?_, fun γ => ?_⟩
  · dsimp only
    rw [DerivedArrowOver.comp_assoc (ef := 𝟙 Y) (fg := 𝟙 Y) (efg := 𝟙 Y) (a := k) (b := 0) (c := m) γ α β (by simp) (by simp)
      (by simp) hk hn (by omega), h1, DerivedArrowOver.comp_id]
  · dsimp only
    rw [DerivedArrowOver.comp_assoc (ef := 𝟙 Y) (fg := 𝟙 Y) (efg := 𝟙 Y) (a := m) (b := 0) (c := k) γ β α (by simp) (by simp)
      (by simp) (by omega) (by omega) (by omega), h2, DerivedArrowOver.comp_id]
theorem isCartesian_of_bijective_comp {K R C P : D Λ Y} (T : Tri K R C) {K' : D Λ U} {φ : DerivedArrowOver j 0 K' R} (hφ : φ.IsPush)
    (hCb : Bdd C) (hC : VanOn C (Set.range j)) (hPb : Bdd P) (hP : VanOn P (Set.range j))
    {β : DerivedArrowOver (𝟙 Y) 2 K P} {γ : DerivedArrowOver (𝟙 Y) 1 C P} (hβ : T.c.comp γ (𝟙 Y) 2 = β)
    (H : ∀ M : D Λ Y, Bdd M → VanOn M (Set.range j) → ∀ m : ℤ,
      Function.Bijective fun c : DerivedArrowOver (𝟙 Y) m P M => β.comp c (𝟙 Y) (2 + m)) : γ.IsCartesianOfDegree := by
  have hg : ∀ M : D Λ Y, Bdd M → VanOn M (Set.range j) → ∀ m k : ℤ, ∀ hk : 1 + m = k,
      Function.Bijective fun c : DerivedArrowOver (𝟙 Y) m P M => γ.comp c (𝟙 Y) k (by simp) hk := by
    intro M hb hM m k hk
    have e : (fun c : DerivedArrowOver (𝟙 Y) m P M => β.comp c (𝟙 Y) (2 + m)) =
        (fun y : DerivedArrowOver (𝟙 Y) k C M => T.c.comp y (𝟙 Y) (2 + m)) ∘
          (fun c : DerivedArrowOver (𝟙 Y) m P M => γ.comp c (𝟙 Y) k) := by
      funext c
      subst hβ
      exact DerivedArrowOver.gam_asc T.c γ c (𝟙 Y) k
    have h := H M hb hM m
    rw [e] at h
    exact (Function.Bijective.of_comp_iff' (tri_bij T (push_van_zero j hφ hM) k (2 + m) (by omega)) _).1 h
  obtain ⟨δ, hδ⟩ := (hg C hCb hC (-1) 0 (by norm_num)).2 (DerivedArrowOver.id C)
  dsimp only at hδ
  have h2 : δ.comp γ (𝟙 Y) 0 = DerivedArrowOver.id P := by
    refine (hg P hPb hP 0 1 rfl).1 ?_
    dsimp only
    rw [DerivedArrowOver.comp_id, ← DerivedArrowOver.comp_assoc (ef := 𝟙 Y) (fg := 𝟙 Y) (efg := 𝟙 Y) (a := 0) (b := 0) (c := 1) γ δ γ
      (by simp) (by simp) (by simp) (by omega) (by omega) (by omega), hδ, DerivedArrowOver.id_comp]
  exact isCartesianOfDegree_of_inv (n' := -1) (by norm_num) γ δ hδ h2
end CartesianArrowBijective
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace HomPurity
variable {Λ : Type} [CommRing Λ] {Y : SmallScheme₂}
variable (Λ) in
def HomPurity₂ (n : ℕ) [Tor Λ n] {ζ : Γ(Y, ⊤)} (hζ : Prim n ζ) (t : Γ(Y, ⊤)) : Prop :=
  ∀ ⦃P : D Λ Y⦄ (ρ : DerivedArrowOver (𝟙 Y) 0 P (done Λ Y)) (hρ : IsRes (SectionZeroSet t) ρ) (M : D Λ Y), Bdd M → VanOn M (SectionZeroSet t)ᶜ →
    ∀ m : ℤ, Function.Bijective fun c : DerivedArrowOver (𝟙 Y) m P M => (kummerGysinArrow n hζ t hρ).comp c (𝟙 Y) (2 + m)
theorem fn_id' (s : Γ(Y, ⊤)) : s = fn (𝟙 Y) s := by simp [fn]
theorem hp_of_one {n : ℕ} [Tor Λ n] {ζ : Γ(Y, ⊤)} (hζ : Prim n ζ) (t : Γ(Y, ⊤)) {P₁ : D Λ Y}
    {ρ₁ : DerivedArrowOver (𝟙 Y) 0 P₁ (done Λ Y)} (h₁ : IsRes (SectionZeroSet t) ρ₁)
    (H : ∀ (M : D Λ Y), Bdd M → VanOn M (SectionZeroSet t)ᶜ →
      ∀ m : ℤ, Function.Bijective fun c : DerivedArrowOver (𝟙 Y) m P₁ M => (kummerGysinArrow n hζ t h₁).comp c (𝟙 Y) (2 + m)) :
    HomPurity₂ Λ n hζ t := by
  intro P₂ ρ₂ h₂ M hM hv m
  have hT : IsClosed (SectionZeroSet t) := isClosed_sectionZeroSet t
  obtain ⟨ψ, hψ, -⟩ := IsRes.lift (m := 0) (DerivedArrowOver.id (done Λ Y)) h₂ h₁ hT (fun y hy => hy)
  have cψ : ψ.IsCartesianOfDegree := IsRes.lift_isCartesianOfDegree _ (show IsRes ((𝟙 Y : Y ⟶ Y) ⁻¹' SectionZeroSet t) ρ₂ from h₂) h₁ (DerivedArrowOver.id_isCartesianOfDegree _) hψ
  have hb : (kummerGysinArrow n hζ t h₂).comp ψ (𝟙 Y) 2 = (DerivedArrowOver.id _).comp (kummerGysinArrow n hζ t h₁) (𝟙 Y) 2 :=
    bet_naturality hζ (DerivedArrowOver.id (done Λ Y)) ψ hψ hζ (fn_id' ζ) (fn_id' t) h₂ h₁
  rw [DerivedArrowOver.id_comp] at hb
  have e : (fun c : DerivedArrowOver (𝟙 Y) m P₁ M => (kummerGysinArrow n hζ t h₁).comp c (𝟙 Y) (2 + m)) =
      (fun c : DerivedArrowOver (𝟙 Y) m P₂ M => (kummerGysinArrow n hζ t h₂).comp c (𝟙 Y) (2 + m)) ∘
        (fun c : DerivedArrowOver (𝟙 Y) m P₁ M => ψ.comp c (𝟙 Y) m) := by
    funext c
    simp only [Function.comp]
    rw [← hb]
    exact DerivedArrowOver.gam_asc _ ψ c (𝟙 Y) m
  have h := H M hM hv m
  rw [e] at h
  exact (Function.Bijective.of_comp_iff _ (cψ.gam_bij (𝟙 Y) m m (zero_add m) M)).1 h
end HomPurity
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace PurityDatum
open CartesianArrowBijective HomPurity
variable {Λ : Type} [CommRing Λ] {Y : SmallScheme₂}
variable (Λ) in
structure Dat (t : Γ(Y, ⊤)) where
  U : SmallScheme₂
  j : U ⟶ Y
  [oi : IsOpenImmersion j]
  rj : Set.range j = (SectionZeroSet t)ᶜ
  R : D Λ Y
  φ : DerivedArrowOver j 0 (done Λ U) R
  hφ : φ.IsPush
  C : D Λ Y
  T : Tri (done Λ Y) R C
  vC : VanOn C (Set.range j)
  bC : Bdd C
theorem dat_nonempty (t : Γ(Y, ⊤)) : Nonempty (Dat Λ t) := by
  let U : Y.Opens := Y.basicOpen t
  have rj : Set.range U.ι = (SectionZeroSet t)ᶜ := by rw [Scheme.Opens.range_ι, compl_compl]
  obtain ⟨R, φ, hR, hφ⟩ := DerivedArrowOver.exists_push U.ι (done Λ U) 0
  obtain ⟨α, hα⟩ := (hφ 0 0 (add_zero 0) (done Λ Y)).2 (DerivedArrowOver.u U.ι)
  obtain ⟨C, T, hT⟩ := Tri.exists_cone α
  have vC : VanOn C (Set.range U.ι) := h1_van U.ι T hφ hα hT
  exact ⟨⟨U, U.ι, rj, R, φ, hφ, C, T, vC, T.bdd₃ (bounded_single₂ _) ⟨0, hR⟩⟩⟩
theorem isCartesianOfDegree_iff_homPurity {n : ℕ} [Tor Λ n] {ζ : Γ(Y, ⊤)} (hζ : Prim n ζ) {t : Γ(Y, ⊤)} (Dd : Dat Λ t) {P : D Λ Y}
    {ρ : DerivedArrowOver (𝟙 Y) 0 P (done Λ Y)} (hρ : IsRes (SectionZeroSet t) ρ) {γ : DerivedArrowOver (𝟙 Y) 1 Dd.C P}
    (hγ : Dd.T.c.comp γ (𝟙 Y) 2 = kummerGysinArrow n hζ t hρ) : γ.IsCartesianOfDegree ↔ HomPurity₂ Λ n hζ t := by
  have := Dd.oi
  have hP : VanOn P (Set.range Dd.j) := by rw [Dd.rj]; exact hρ.1
  constructor
  · intro h
    refine hp_of_one hζ t hρ fun M _ hM m => ?_
    exact bijective_comp_of_cartesian_factor Dd.j Dd.T Dd.hφ h hγ M (by rw [Dd.rj]; exact hM) m
  · intro H
    have := hρ.isGE 0
    refine isCartesian_of_bijective_comp Dd.j Dd.T Dd.hφ Dd.bC Dd.vC ⟨0, this⟩ hP hγ fun M hb hM m => ?_
    exact H ρ hρ M hb (by rw [← Dd.rj]; exact hM) m
end PurityDatum
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace PurityPullbackRelation
open TriangleBijectivePushforward CartesianArrowBijective HomPurity PurityDatum
variable {Λ : Type} [CommRing Λ] {Y Y' : SmallScheme₂}
theorem pull_rel {n : ℕ} [Tor Λ n] {ζ : Γ(Y, ⊤)} (hζ : Prim n ζ) (g : Y' ⟶ Y) {t : Γ(Y, ⊤)} (Dd : Dat Λ t)
    (Dd' : Dat Λ (fn g t)) (ψ₃ : DerivedArrowOver g 0 Dd'.C Dd.C) (hA : Dd'.T.c.comp ψ₃ g 1 = (DerivedArrowOver.u g).comp Dd.T.c g 1)
    {P : D Λ Y} {P' : D Λ Y'} {ρ : DerivedArrowOver (𝟙 Y) 0 P (done Λ Y)} {ρ' : DerivedArrowOver (𝟙 Y') 0 P' (done Λ Y')}
    (hρ : IsRes (SectionZeroSet t) ρ) (hρ' : IsRes (SectionZeroSet (fn g t)) ρ') (ψP : DerivedArrowOver g 0 P' P) (cψ : ψP.IsCartesianOfDegree)
    (hw : ψP.comp ρ g 0 = ρ'.comp (DerivedArrowOver.u g) g 0) {γ : DerivedArrowOver (𝟙 Y) 1 Dd.C P} {γ' : DerivedArrowOver (𝟙 Y') 1 Dd'.C P'}
    (hγ : Dd.T.c.comp γ (𝟙 Y) 2 = kummerGysinArrow n hζ t hρ) (hγ' : Dd'.T.c.comp γ' (𝟙 Y') 2 = kummerGysinArrow n (hζ.fn g) (fn g t) hρ') :
    ψ₃.comp γ g 1 = γ'.comp ψP g 1 := by
  have := Dd'.oi
  obtain ⟨y, hy⟩ := (cψ.bij (𝟙 Y') g (Category.id_comp g) 1 1 (add_zero 1) Dd'.C).2 (ψ₃.comp γ g 1)
  dsimp only at hy
  rw [← hy]
  congr 1
  have hP' : VanOn P' (Set.range Dd'.j) := by rw [Dd'.rj]; exact hρ'.1
  refine (tri_bij Dd'.T (push_van_zero Dd'.j Dd'.hφ hP') 1 2 rfl).1 ?_
  dsimp only
  rw [hγ']
  refine (cψ.bij (𝟙 Y') g (Category.id_comp g) 2 2 (add_zero 2) (done Λ Y')).1 ?_
  dsimp only
  have hb : (kummerGysinArrow n (hζ.fn g) (fn g t) hρ').comp ψP g 2 = (DerivedArrowOver.u g).comp (kummerGysinArrow n hζ t hρ) g 2 :=
    bet_naturality hζ (DerivedArrowOver.u g) ψP hw (hζ.fn g) rfl rfl hρ' hρ
  rw [hb, DerivedArrowOver.gam_asc Dd'.T.c y ψP g 1, hy, DerivedArrowOver.comp_assoc_symm_of_eq Dd'.T.c ψ₃ γ g 1, hA, ← hγ, DerivedArrowOver.gam_asc (DerivedArrowOver.u g) Dd.T.c γ (𝟙 Y) 2]
end PurityPullbackRelation
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace PurityDatumPullback
open PurityDatum
variable {Λ : Type} [CommRing Λ] {Y Y' : SmallScheme₂}
theorem sectionZeroSet_pre (g : Y' ⟶ Y) (t : Γ(Y, ⊤)) : g ⁻¹' SectionZeroSet t = SectionZeroSet (fn g t) := by
  rw [SectionZeroSet, Set.preimage_compl, ← TopologicalSpace.Opens.map_coe, Scheme.preimage_basicOpen_top]
theorem dat_pull (g : Y' ⟶ Y) [Etale g] {t : Γ(Y, ⊤)} (Dd : Dat Λ t) :
    ∃ (Dd' : Dat Λ (fn g t)) (ψ₃ : DerivedArrowOver g 0 Dd'.C Dd.C), ψ₃.IsCartesianOfDegree ∧
      Dd'.T.c.comp ψ₃ g 1 = (DerivedArrowOver.u g).comp Dd.T.c g 1 := by
  have := Dd.oi
  have sq : IsPullback (pullback.fst Dd.j g) (pullback.snd Dd.j g) Dd.j g := IsPullback.of_hasPullback Dd.j g
  have hr : Set.range (pullback.snd Dd.j g) = g ⁻¹' Set.range Dd.j := Scheme.Pullback.range_snd Dd.j g
  have rj' : Set.range (pullback.snd Dd.j g) = (SectionZeroSet (fn g t))ᶜ := by
    rw [hr, Dd.rj, Set.preimage_compl, sectionZeroSet_pre]
  have cR := DerivedArrowOver.cart_isCartesianOfDegree g Dd.R
  obtain ⟨φ', hφ'⟩ := (cR.bij (pullback.snd Dd.j g) (pullback.fst Dd.j g ≫ Dd.j) sq.w.symm 0 0 (add_zero 0)
    (done Λ (pullback Dd.j g))).2 ((DerivedArrowOver.u (pullback.fst Dd.j g)).comp Dd.φ (pullback.fst Dd.j g ≫ Dd.j) 0)
  have pφ' : φ'.IsPush := baseChangeAlong_etale Dd.j g φ' Dd.φ (DerivedArrowOver.u (pullback.fst Dd.j g)) (DerivedArrowOver.cartesianArrow g Dd.R)
    ⟨sq, DerivedArrowOver.cst_isCartesianOfDegree _, cR, hφ'⟩ (bounded_single₂ _) Dd.hφ
  have cC := DerivedArrowOver.cart_isCartesianOfDegree g Dd.C
  obtain ⟨T', hT'⟩ := Dd.T.exists_pull g (DerivedArrowOver.u g) (DerivedArrowOver.cartesianArrow g Dd.R) (DerivedArrowOver.cartesianArrow g Dd.C) (DerivedArrowOver.cst_isCartesianOfDegree _) cR cC
  have vC' : VanOn ((derivedEtalePullback Λ g).obj Dd.C) (Set.range (pullback.snd Dd.j g)) := by
    rw [hr]; exact VanOn.pull cC Dd.vC
  exact ⟨⟨pullback Dd.j g, pullback.snd Dd.j g, rj', _, φ', pφ', _, T', vC', cC.bdd Dd.bC⟩,
    DerivedArrowOver.cartesianArrow g Dd.C, cC, hT'.c⟩
end PurityDatumPullback
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace HomPurityPullback
open CartesianArrowBijective HomPurity PurityDatum PurityPullbackRelation PurityDatumPullback
variable {Λ : Type} [CommRing Λ] {Y Y' : SmallScheme₂}
theorem res_ex (t : Γ(Y, ⊤)) : ∃ (P : D Λ Y) (ρ : DerivedArrowOver (𝟙 Y) 0 P (done Λ Y)), IsRes (SectionZeroSet t) ρ := by
  obtain ⟨J, P, R, -, hr, -⟩ := exists_res_tri (isClosed_sectionZeroSet t) (done Λ Y)
  exact ⟨P, R.b, hr⟩
theorem res_pull (g : Y' ⟶ Y) {t : Γ(Y, ⊤)} {P : D Λ Y} {ρ : DerivedArrowOver (𝟙 Y) 0 P (done Λ Y)} (hρ : IsRes (SectionZeroSet t) ρ) :
    ∃ (ρ' : DerivedArrowOver (𝟙 Y') 0 ((derivedEtalePullback Λ g).obj P) (done Λ Y')), IsRes (SectionZeroSet (fn g t)) ρ' ∧
      (DerivedArrowOver.cartesianArrow g P).comp ρ g 0 = ρ'.comp (DerivedArrowOver.u g) g 0 := by
  obtain ⟨ρ', hρ'⟩ := ((DerivedArrowOver.cst_isCartesianOfDegree (f := g) _).bij (𝟙 Y') g (Category.id_comp g) 0 0 (add_zero 0)
    ((derivedEtalePullback Λ g).obj P)).2 ((DerivedArrowOver.cartesianArrow g P).comp ρ g 0)
  dsimp only at hρ'
  have h := IsRes.isRes_preimage_of_isCartesianOfDegree (DerivedArrowOver.u g) hρ (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree g P) hρ'.symm
  rw [sectionZeroSet_pre] at h
  exact ⟨ρ', h, hρ'.symm⟩
variable {n : ℕ} [Tor Λ n] {ζ : Γ(Y, ⊤)} (hζ : Prim n ζ)
theorem setup (g : Y' ⟶ Y) [Etale g] (t : Γ(Y, ⊤)) :
    ∃ (Dd : Dat Λ t) (P : D Λ Y) (ρ : DerivedArrowOver (𝟙 Y) 0 P (done Λ Y)) (hρ : IsRes (SectionZeroSet t) ρ) (γ : DerivedArrowOver (𝟙 Y) 1 Dd.C P)
      (Dd' : Dat Λ (fn g t)) (P' : D Λ Y') (ρ' : DerivedArrowOver (𝟙 Y') 0 P' (done Λ Y')) (hρ' : IsRes (SectionZeroSet (fn g t)) ρ')
      (γ' : DerivedArrowOver (𝟙 Y') 1 Dd'.C P') (ψ₃ : DerivedArrowOver g 0 Dd'.C Dd.C) (ψP : DerivedArrowOver g 0 P' P),
      Dd.T.c.comp γ (𝟙 Y) 2 = kummerGysinArrow n hζ t hρ ∧ Dd'.T.c.comp γ' (𝟙 Y') 2 = kummerGysinArrow n (hζ.fn g) (fn g t) hρ' ∧
      ψ₃.IsCartesianOfDegree ∧ ψP.IsCartesianOfDegree ∧ ψ₃.comp γ g 1 = γ'.comp ψP g 1 := by
  obtain ⟨Dd⟩ := dat_nonempty (Λ := Λ) t
  obtain ⟨P, ρ, hρ⟩ := res_ex (Λ := Λ) t
  have := Dd.oi
  have hP : VanOn P (Set.range Dd.j) := by rw [Dd.rj]; exact hρ.1
  obtain ⟨γ, hγ, -⟩ := factor Dd.j Dd.T Dd.hφ hP (kummerGysinArrow n hζ t hρ)
  obtain ⟨Dd', ψ₃, c₃, hA⟩ := dat_pull g Dd
  obtain ⟨ρ', hρ', hw⟩ := res_pull g hρ
  have := Dd'.oi
  have hP' : VanOn ((derivedEtalePullback Λ g).obj P) (Set.range Dd'.j) := by rw [Dd'.rj]; exact hρ'.1
  obtain ⟨γ', hγ', -⟩ := factor Dd'.j Dd'.T Dd'.hφ hP' (kummerGysinArrow n (hζ.fn g) (fn g t) hρ')
  exact ⟨Dd, P, ρ, hρ, γ, Dd', _, ρ', hρ', γ', ψ₃, DerivedArrowOver.cartesianArrow g P, hγ, hγ', c₃, DerivedArrowOver.cart_isCartesianOfDegree g P,
    pull_rel hζ g Dd Dd' ψ₃ hA hρ hρ' (DerivedArrowOver.cartesianArrow g P) (DerivedArrowOver.cart_isCartesianOfDegree g P) hw hγ hγ'⟩
theorem hp_pull (g : Y' ⟶ Y) [Etale g] {t : Γ(Y, ⊤)} (h : HomPurity₂ Λ n hζ t) : HomPurity₂ Λ n (hζ.fn g) (fn g t) := by
  obtain ⟨Dd, P, ρ, hρ, γ, Dd', P', ρ', hρ', γ', ψ₃, ψP, hγ, hγ', c₃, cP, hr⟩ := setup (Λ := Λ) hζ g t
  have cγ : γ.IsCartesianOfDegree := (isCartesianOfDegree_iff_homPurity hζ Dd hρ hγ).2 h
  refine (isCartesianOfDegree_iff_homPurity (hζ.fn g) Dd' hρ' hγ').1 ?_
  have : (γ'.comp ψP g 1).IsCartesianOfDegree := hr ▸ c₃.comp cγ _ _
  exact DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ this cP
end HomPurityPullback
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace HomPurityLocal
open CartesianArrowBijective HomPurity PurityDatum PurityPullbackRelation PurityDatumPullback HomPurityPullback
variable {Λ : Type} [CommRing Λ] {W Y Y' : SmallScheme₂}
theorem isCartesianOfDegree_comp_swap {e : W ⟶ Y} {A B : D Λ W} {C₀ P₀ : D Λ Y} (γ : DerivedArrowOver (𝟙 Y) 1 C₀ P₀) (a : DerivedArrowOver e 0 A C₀)
    (b : DerivedArrowOver e 0 B C₀) (hb : b.IsCartesianOfDegree) (ha : a.IsCartesianOfDegree) (h : (a.comp γ e 1).IsCartesianOfDegree) : (b.comp γ e 1).IsCartesianOfDegree := by
  obtain ⟨α, hα, cα⟩ := hb.gam_fac (𝟙 W) 0 a
  rw [← hα, DerivedArrowOver.gam_asc α b γ e 1] at h
  exact DerivedArrowOver.pd1_isCartesianOfDegree_of_comp_left (cα ha) _ _ h
variable {n : ℕ} [Tor Λ n] {ζ : Γ(Y, ⊤)} (hζ : Prim n ζ)
theorem setup_of (g : Y' ⟶ Y) [Etale g] {t : Γ(Y, ⊤)} (Dd : Dat Λ t) {P : D Λ Y} {ρ : DerivedArrowOver (𝟙 Y) 0 P (done Λ Y)}
    (hρ : IsRes (SectionZeroSet t) ρ) {γ : DerivedArrowOver (𝟙 Y) 1 Dd.C P} (hγ : Dd.T.c.comp γ (𝟙 Y) 2 = kummerGysinArrow n hζ t hρ) :
    ∃ (Dd' : Dat Λ (fn g t)) (P' : D Λ Y') (ρ' : DerivedArrowOver (𝟙 Y') 0 P' (done Λ Y')) (hρ' : IsRes (SectionZeroSet (fn g t)) ρ')
      (γ' : DerivedArrowOver (𝟙 Y') 1 Dd'.C P') (ψ₃ : DerivedArrowOver g 0 Dd'.C Dd.C) (ψP : DerivedArrowOver g 0 P' P),
      Dd'.T.c.comp γ' (𝟙 Y') 2 = kummerGysinArrow n (hζ.fn g) (fn g t) hρ' ∧
      ψ₃.IsCartesianOfDegree ∧ ψP.IsCartesianOfDegree ∧ ψ₃.comp γ g 1 = γ'.comp ψP g 1 := by
  obtain ⟨Dd', ψ₃, c₃, hA⟩ := dat_pull g Dd
  obtain ⟨ρ', hρ', hw⟩ := res_pull g hρ
  have := Dd'.oi
  have hP' : VanOn ((derivedEtalePullback Λ g).obj P) (Set.range Dd'.j) := by rw [Dd'.rj]; exact hρ'.1
  obtain ⟨γ', hγ', -⟩ := factor Dd'.j Dd'.T Dd'.hφ hP' (kummerGysinArrow n (hζ.fn g) (fn g t) hρ')
  exact ⟨Dd', _, ρ', hρ', γ', ψ₃, DerivedArrowOver.cartesianArrow g P, hγ', c₃, DerivedArrowOver.cart_isCartesianOfDegree g P,
    pull_rel hζ g Dd Dd' ψ₃ hA hρ hρ' (DerivedArrowOver.cartesianArrow g P) (DerivedArrowOver.cart_isCartesianOfDegree g P) hw hγ hγ'⟩
theorem geometricPoint_apply_eq_pt (x : GPt Y) (w : Sp x.Ω) : x.x w = x.pt := by
  rw [Subsingleton.elim w (IsLocalRing.closedPoint x.Ω)]; rfl
theorem hp_local {t : Γ(Y, ⊤)} (H : ∀ x : GPt Y, x.Small → x.pt ∈ SectionZeroSet t → ∃ (V : SmallScheme₂) (v : V ⟶ Y)
    (_ : IsOpenImmersion v) (y : Sp x.Ω ⟶ V), y ≫ v = x.x ∧ HomPurity₂ Λ n (hζ.fn v) (fn v t)) : HomPurity₂ Λ n hζ t := by
  obtain ⟨Dd⟩ := dat_nonempty (Λ := Λ) t
  obtain ⟨P, ρ, hρ⟩ := res_ex (Λ := Λ) t
  have := Dd.oi
  have hP : VanOn P (Set.range Dd.j) := by rw [Dd.rj]; exact hρ.1
  obtain ⟨γ, hγ, -⟩ := factor Dd.j Dd.T Dd.hφ hP (kummerGysinArrow n hζ t hρ)
  refine (isCartesianOfDegree_iff_homPurity hζ Dd hρ hγ).1 (DerivedArrowOver.isCartesianOfDegree_of_small γ fun x hx => ?_)
  by_cases hz : x.pt ∈ SectionZeroSet t
  · obtain ⟨V, v, _, y, hy, hV⟩ := H x hx hz
    obtain ⟨Dd', P', ρ', hρ', γ', ψ₃, ψP, hγ', c₃, cP, hr⟩ := setup_of hζ v Dd hρ hγ
    have cγ' : γ'.IsCartesianOfDegree := (isCartesianOfDegree_iff_homPurity (hζ.fn v) Dd' hρ' hγ').2 hV
    have c1 : (ψ₃.comp γ v 1).IsCartesianOfDegree := hr ▸ cγ'.comp cP _ _
    have c2 : ((DerivedArrowOver.cartesianArrow y Dd'.C).comp ψ₃ x.x 0 hy).IsCartesianOfDegree := (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp c₃ _ _
    refine isCartesianOfDegree_comp_swap γ _ (DerivedArrowOver.cartesianArrow x.x Dd.C) (DerivedArrowOver.cart_isCartesianOfDegree _ _) c2 ?_
    rw [DerivedArrowOver.gam_asc (DerivedArrowOver.cartesianArrow y Dd'.C) ψ₃ γ v 1]
    exact (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp c1 _ _
  · have h1 : IsZero ((derivedEtalePullback Λ x.x).obj P) := hρ.1.res_isZero x.x fun w => by rw [geometricPoint_apply_eq_pt]; exact hz
    have h2 : IsZero ((derivedEtalePullback Λ x.x).obj Dd.C) := Dd.vC.res_isZero x.x fun w => by
      rw [geometricPoint_apply_eq_pt, Dd.rj]; exact hz
    exact isIso_of_source_target_iso_zero _ h1.isoZero ((shiftFunctor _ (1 : ℤ)).map_isZero h2).isoZero
end HomPurityLocal
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
def HyperplaneHomPurity (Λ : Type) [CommRing Λ] (l : ℕ) : Prop := ∀ (k : ℕ) [Coef Λ l k] (κ : Type) [Field κ] [IsAlgClosed κ],
  (l : κ) ≠ 0 → ∀ (n : ℕ) ⦃A : SmallScheme₂⦄ (a : A ⟶ Sp κ) (s : Fin (n + 1) → Γ(A, ⊤)), IsAff a s →
  ∀ {ζ : Γ(A, ⊤)} (hζ : Prim (l ^ k) ζ), HomPurity.HomPurity₂ Λ (l ^ k) hζ (s 0)
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace ProjectiveLineChartChange
theorem fn_cmp {X Y Z : SmallScheme₂} (a : X ⟶ Y) (b : Y ⟶ Z) (u : Γ(Z, ⊤)) : fn (a ≫ b) u = fn a (fn b u) := by
  simp [fn]; rfl
theorem pullback_section_id {X : SmallScheme₂} (u : Γ(X, ⊤)) : fn (𝟙 X) u = u := by simp [fn]
theorem const_root {κ : Type} [Field κ] {n : ℕ} {A : SmallScheme₂} {a : A ⟶ Sp κ} {s : Fin n → Γ(A, ⊤)} (h : IsAff a s)
    {ζ : Γ(A, ⊤)} {N : ℕ} (hN : ζ ^ N = 1) (hN0 : N ≠ 0) : ∃ c : Γ(Sp κ, ⊤), fn a c = ζ := by
  obtain ⟨e, he, -⟩ := h.uniq_g1 (isAff_spec κ (Fin n))
  set r := (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) κ))).hom (fn e.inv ζ) with hr
  have hrN : r ^ N = 1 := by rw [hr, ← map_pow, ← map_pow, hN, map_one, map_one]
  obtain ⟨c, -, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 (IsUnit.of_pow_eq_one hrN hN0)
  refine ⟨(Scheme.ΓSpecIso (CommRingCat.of κ)).inv c, ?_⟩
  have e1 : fn (specMapOfRingHom₂ (algebraMap κ (MvPolynomial (Fin n) κ))) ((Scheme.ΓSpecIso (CommRingCat.of κ)).inv c) =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) κ))).inv (MvPolynomial.C c) := by
    rw [fn, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    rfl
  have e2 : (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) κ))).inv r = fn e.inv ζ := by
    rw [hr]; exact (Scheme.ΓSpecIso _).hom_inv_id_apply _
  rw [← he, fn_cmp, e1, ← hc, e2, ← fn_cmp, e.hom_inv_id, pullback_section_id]
def projectiveLineChangeChart {S A : SmallScheme₂} (Q : P1 S) (e : A ≅ Q.A) (t : Γ(A, ⊤)) (ht : fn e.hom Q.t = t) : P1 S where
  P := Q.P
  p := Q.p
  A := A
  j := e.hom ≫ Q.j
  t := t
  A' := Q.A'
  j' := Q.j'
  t' := Q.t'
  a1 := Q.a1.ofIso_g1 e.symm (by simp) fun _ => by rw [Iso.symm_hom, ← ht, ← fn_cmp, e.inv_hom_id, pullback_section_id]
  a1' := Q.a1'
  cov := fun x => by rw [gal_range_iso]; exact Q.cov x
  ov := fun x => by
    show Q.j (e.hom x) ∈ _ ↔ _
    rw [Q.ov, ← ht, ← Scheme.preimage_basicOpen_top]
    rfl
  ov' := fun x => by rw [gal_range_iso]; exact Q.ov' x
  inv := fun T a a' h => by
    have := Q.inv T (a ≫ e.hom) a' (by rw [Category.assoc]; exact h)
    rwa [fn_cmp, ht] at this
end ProjectiveLineChartChange
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace SectionFullyFaithful
variable {Λ : Type} [CommRing Λ] {S : SmallScheme₂}
theorem sec_sq (Q : P1 S) {σ : S ⟶ Q.A} {P M : D Λ Q.A} (y : ShriekPushforward Q P) (z : ShriekPushforward Q M) {m : ℤ}
    {c : DerivedArrowOver (𝟙 Q.A) m P M} {w : DerivedArrowOver (𝟙 S) m y.L z.L} (h : y.Map z c w) {α : DerivedArrowOver (𝟙 S) m ((derivedEtalePullback Λ σ).obj P) ((derivedEtalePullback Λ σ).obj M)}
    (hα : toSchemeWithComplexHom α ≫ toSchemeWithComplexHom (DerivedArrowOver.cartesianArrow σ M) = toSchemeWithComplexHom (DerivedArrowOver.cartesianArrow σ P) ≫ toSchemeWithComplexHom c) :
    toSchemeWithComplexHom (DerivedArrowOver.cartesianArrow σ P) ≫ toSchemeWithComplexHom y.e ≫ toSchemeWithComplexHom y.φ ≫ toSchemeWithComplexHom w = toSchemeWithComplexHom α ≫ toSchemeWithComplexHom (DerivedArrowOver.cartesianArrow σ M) ≫ toSchemeWithComplexHom z.e ≫ toSchemeWithComplexHom z.φ := by
  obtain ⟨v', h1, h2⟩ := (ShriekPushforward.map_iff y z c w).1 h
  rw [h2, ← Category.assoc (toSchemeWithComplexHom y.e), h1, Category.assoc, ← Category.assoc (toSchemeWithComplexHom (DerivedArrowOver.cartesianArrow σ P)), ← hα,
    Category.assoc]
theorem existsUnique_map_supported_on_section (Q : P1 S) {σ : S ⟶ Q.A} (hσ : σ ≫ Q.j ≫ Q.p = 𝟙 S) {P M : D Λ Q.A}
    (hP : VanOn P (Set.range σ)ᶜ) (hM : VanOn M (Set.range σ)ᶜ) (y : ShriekPushforward Q P) (z : ShriekPushforward Q M) {m : ℤ}
    (w : DerivedArrowOver (𝟙 S) m y.L z.L) : ∃! c : DerivedArrowOver (𝟙 Q.A) m P M, y.Map z c w := by
  have : IsClosedImmersion ((σ ≫ Q.j) ≫ Q.p) := by rw [Category.assoc, hσ]; infer_instance
  have : IsClosedImmersion (σ ≫ Q.j) := IsClosedImmersion.of_comp (σ ≫ Q.j) Q.p
  have : IsClosedImmersion σ := IsClosedImmersion.of_comp σ Q.j
  have cP := DerivedArrowOver.cart_isCartesianOfDegree σ P
  have cM := DerivedArrowOver.cart_isCartesianOfDegree σ M
  have pP := cP.isPush_closed hP
  have pM := cM.isPush_closed hM
  have iP := isCartesianOfDegree_shriek_of_section Q hσ pP y
  have iM := isCartesianOfDegree_shriek_of_section Q hσ pM z
  set IP := ((DerivedArrowOver.cartesianArrow σ P).comp y.e (σ ≫ Q.j) 0).comp y.φ (𝟙 S) 0 (by rw [Category.assoc, hσ]) with hIP
  set IM := ((DerivedArrowOver.cartesianArrow σ M).comp z.e (σ ≫ Q.j) 0).comp z.φ (𝟙 S) 0 (by rw [Category.assoc, hσ]) with hIM
  have fP : toSchemeWithComplexHom IP = toSchemeWithComplexHom (DerivedArrowOver.cartesianArrow σ P) ≫ toSchemeWithComplexHom y.e ≫ toSchemeWithComplexHom y.φ := by rw [hIP, toSchemeWithComplexHom_comp, toSchemeWithComplexHom_comp, Category.assoc]
  have fM : toSchemeWithComplexHom IM = toSchemeWithComplexHom (DerivedArrowOver.cartesianArrow σ M) ≫ toSchemeWithComplexHom z.e ≫ toSchemeWithComplexHom z.φ := by rw [hIM, toSchemeWithComplexHom_comp, toSchemeWithComplexHom_comp, Category.assoc]
  have key : ∀ {c : DerivedArrowOver (𝟙 Q.A) m P M} {w' : DerivedArrowOver (𝟙 S) m y.L z.L}, y.Map z c w' →
      ∀ {α : DerivedArrowOver (𝟙 S) m ((derivedEtalePullback Λ σ).obj P) ((derivedEtalePullback Λ σ).obj M)},
      toSchemeWithComplexHom α ≫ toSchemeWithComplexHom (DerivedArrowOver.cartesianArrow σ M) = toSchemeWithComplexHom (DerivedArrowOver.cartesianArrow σ P) ≫ toSchemeWithComplexHom c → toSchemeWithComplexHom IP ≫ toSchemeWithComplexHom w' = toSchemeWithComplexHom α ≫ toSchemeWithComplexHom IM := by
    intro c w' h α hα
    rw [fP, fM]
    simp only [Category.assoc]
    exact sec_sq Q y z h hα
  obtain ⟨α, hα⟩ := iM.exists_comp_toSchemeWithComplexHom_eq (𝟙 S) m (IP.comp w (𝟙 S) m) (Category.id_comp _) (add_zero m)
  replace hα : toSchemeWithComplexHom α ≫ toSchemeWithComplexHom IM = toSchemeWithComplexHom IP ≫ toSchemeWithComplexHom w := hα.trans (toSchemeWithComplexHom_comp _ _ _ _)
  obtain ⟨c, hc⟩ := pP.exists_toSchemeWithComplexHom_comp_eq (𝟙 Q.A) m (α.comp (DerivedArrowOver.cartesianArrow σ M) σ m (Category.id_comp σ) (add_zero m))
    (Category.comp_id σ) (zero_add m)
  rw [toSchemeWithComplexHom_comp] at hc
  obtain ⟨w', hw'⟩ := y.exists_map z c
  refine ⟨c, ?_, fun c' hc' => ?_⟩
  · obtain rfl : w' = w := iP.isPush_of_isIso_of_isCartesianOfDegree.shiftedHom_cancel ((key hw' hc.symm).trans hα)
    exact hw'
  · obtain ⟨α', hα'⟩ := cM.exists_comp_toSchemeWithComplexHom_eq (𝟙 S) m ((DerivedArrowOver.cartesianArrow σ P).comp c' σ m (Category.comp_id σ) (zero_add m))
      (Category.id_comp σ) (add_zero m)
    rw [toSchemeWithComplexHom_comp] at hα'
    obtain rfl : α' = α := iM.shiftedHom_cancel ((key hc' hα').symm.trans hα.symm)
    exact pP.shiftedHom_cancel (hα'.symm.trans hc.symm)
end SectionFullyFaithful
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace HomPurityChart
open SectionFullyFaithful
variable {Λ : Type} [CommRing Λ] {S : SmallScheme₂} {l k : ℕ}
theorem exists_section_sectionZeroSet_eq_range (Q : P1 S) : ∃ σ : S ⟶ Q.A, σ ≫ Q.j ≫ Q.p = 𝟙 S ∧ SectionZeroSet Q.t = Set.range σ := by
  obtain ⟨σ, hσ, -, hZ⟩ := exists_section_sectionZeroSet_eq_range₂ Q.a1 0
  refine ⟨σ, hσ, ?_⟩
  have h0 : fn (Q.j ≫ Q.p) (0 : Γ(S, ⊤)) = 0 := (Q.j ≫ Q.p).appTop.hom.map_zero
  rw [← hZ, h0, sub_zero]
theorem hp_chart [Coef Λ l k] [IsQuasiCompactSeparated S] (Q : P1 S) {ζ : Γ(S, ⊤)} (hζ : Prim (l ^ k) ζ) :
    HomPurity.HomPurity₂ Λ (l ^ k) (hζ.fn (Q.j ≫ Q.p)) Q.t := by
  intro P ρ hρ M hM hv m
  obtain ⟨σ, hσ, hZ⟩ := exists_section_sectionZeroSet_eq_range Q
  have bP : Bdd P := ⟨0, hρ.isGE 0⟩
  have hP : VanOn P (Set.range σ)ᶜ := hZ ▸ hρ.1
  have hM' : VanOn M (Set.range σ)ᶜ := hZ ▸ hv
  obtain ⟨x⟩ := nonempty_shriekPushforward_of_bdd Q (bounded_single₂ _ : Bdd (done Λ Q.A))
  obtain ⟨y⟩ := nonempty_shriekPushforward_of_bdd Q bP
  obtain ⟨z⟩ := nonempty_shriekPushforward_of_bdd Q hM
  obtain ⟨w, hw⟩ := x.exists_map y (kummerGysinArrow (l ^ k) (hζ.fn (Q.j ≫ Q.p)) Q.t hρ)
  have cw : w.IsCartesianOfDegree := isCartesianOfDegree_map_kummerGysinArrow Q hζ 0 (bounded_single₂ _ : Bdd (done Λ S)) (DerivedArrowOver.cst_isCartesianOfDegree (f := Q.j ≫ Q.p) _)
    (by rw [show fn (Q.j ≫ Q.p) (0 : Γ(S, ⊤)) = 0 from (Q.j ≫ Q.p).appTop.hom.map_zero, sub_zero]) hρ x y w hw
  have pw := cw.isPush_of_isIso_of_isCartesianOfDegree
  constructor
  · intro c c' h
    obtain ⟨w1, h1⟩ := y.exists_map z c
    obtain ⟨w1', h1'⟩ := y.exists_map z c'
    obtain ⟨w3, h3⟩ := x.exists_map z ((kummerGysinArrow (l ^ k) (hζ.fn (Q.j ≫ Q.p)) Q.t hρ).comp c (𝟙 Q.A) (2 + m))
    have e1 : toSchemeWithComplexHom w ≫ toSchemeWithComplexHom w1 = toSchemeWithComplexHom w3 := ShriekPushforward.map_tri rfl hw h1 h3 (toSchemeWithComplexHom_comp _ _ _ _).symm
    simp only at h
    rw [h] at h3
    have e2 : toSchemeWithComplexHom w ≫ toSchemeWithComplexHom w1' = toSchemeWithComplexHom w3 := ShriekPushforward.map_tri rfl hw h1' h3 (toSchemeWithComplexHom_comp _ _ _ _).symm
    obtain rfl : w1 = w1' := pw.shiftedHom_cancel (e1.trans e2.symm)
    exact (existsUnique_map_supported_on_section Q hσ hP hM' y z w1).unique h1 h1'
  · intro d
    obtain ⟨w3, h3⟩ := x.exists_map z d
    obtain ⟨w1, hw1⟩ := pw.exists_toSchemeWithComplexHom_comp_eq (𝟙 S) m w3 (Category.id_comp _) rfl
    obtain ⟨c, hc, -⟩ := existsUnique_map_supported_on_section Q hσ hP hM' y z w1
    refine ⟨c, ?_⟩
    obtain ⟨w3', h3'⟩ := x.exists_map z ((kummerGysinArrow (l ^ k) (hζ.fn (Q.j ≫ Q.p)) Q.t hρ).comp c (𝟙 Q.A) (2 + m))
    have e : toSchemeWithComplexHom w ≫ toSchemeWithComplexHom w1 = toSchemeWithComplexHom w3' := ShriekPushforward.map_tri rfl hw hc h3' (toSchemeWithComplexHom_comp _ _ _ _).symm
    obtain rfl : w3' = w3 := toSchemeWithComplexHom_inj (e.symm.trans hw1)
    exact (existsUnique_map_shriekPushforward Q hζ (bounded_single₂ _ : Bdd (done Λ S)) (DerivedArrowOver.cst_isCartesianOfDegree (f := Q.j ≫ Q.p) _) hM x z _).unique h3' h3
end HomPurityChart
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace HomPurityCongruence
open ProjectiveLineChartChange
theorem hp_congr {Λ : Type} [CommRing Λ] {Y : SmallScheme₂} {N : ℕ} [Tor Λ N] {ζ₁ ζ₂ : Γ(Y, ⊤)} (e : ζ₁ = ζ₂)
    (h₁ : Prim N ζ₁) (h₂ : Prim N ζ₂) (t : Γ(Y, ⊤)) : HomPurity.HomPurity₂ Λ N h₁ t → HomPurity.HomPurity₂ Λ N h₂ t := by
  subst e; exact id
end HomPurityCongruence
open ProjectiveLineChartChange HomPurityCongruence in
theorem hyperplaneHomPurity_holds (Λ : Type) [CommRing Λ] (l : ℕ) : HyperplaneHomPurity Λ l := by
  intro k _ κ _ _ _ n A a s hs ζ hζ
  have hN : l ^ k ≠ 0 := Tor.ne (Λ := Λ)
  let R := MvPolynomial (Fin n) κ
  have hb := isAff_spec κ (Fin n)
  have : IsQuasiCompactSeparated (Sp R) := ⟨inferInstance, inferInstance⟩
  obtain ⟨Q⟩ := P1.nonempty (Sp R)
  obtain ⟨e, he, hes⟩ := hs.uniq_g1 (hb.succ' Q.a1)
  have ht : fn e.hom Q.t = s 0 := by simpa using hes 0
  obtain ⟨c, rfl⟩ := const_root hs hζ.1 hN
  obtain ⟨p, ⟨hp, -⟩, -⟩ := hs (Sp κ) (𝟙 _) fun _ => 0
  have hc : Prim (l ^ k) c := by
    have := hζ.fn p
    rwa [← fn_cmp, hp, pullback_section_id] at this
  have H := HomPurityChart.hp_chart (Λ := Λ) (projectiveLineChangeChart Q e (s 0) ht) (hc.fn (specMapOfRingHom₂ (algebraMap κ R)))
  refine hp_congr ?_ _ hζ (s 0) H
  rw [← fn_cmp, ← he]
  simp only [projectiveLineChangeChart, Category.assoc]
end NearbyCycles
end
end
