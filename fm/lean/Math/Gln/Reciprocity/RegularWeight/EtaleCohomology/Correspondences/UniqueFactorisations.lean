import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.StrictlyHenselianDomains
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.PushPullCalculus
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.ExtensionByZero
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.LocalPurity
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.ExtendedKummerOperator
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.TraitValuationRing
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.NearbyCycles
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.ThomClassTransfer
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.InverseRelation
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace SupportedUniversalFactorization
variable {Λ : Type} [CommRing Λ] {X U : SmallScheme₂}

def UnivAll (T : Set X) {W N : D Λ X} (ι : DerivedArrowOver (𝟙 X) 0 W N) : Prop :=
  ∀ ⦃M : D Λ X⦄, VanOn M T → ∀ k : ℤ, Function.Bijective fun m : DerivedArrowOver (𝟙 X) k N M => ι.comp m (𝟙 X) k (by simp) (by simp)

theorem vanOn_extensionByZero (j : U ⟶ X) [IsOpenImmersion j] {M : D Λ U} {L : D Λ X} {φ : DerivedArrowOver j 0 M L} (hφ : φ.IsExt0)
    {T : Set X} {TU : Set U} (hT : ∀ u, j.base u ∈ T → u ∈ TU) (hM : VanOn M TU) : VanOn L T := by
  intro x hx
  by_cases hr : x.pt ∈ Set.range j
  · obtain ⟨u, hu⟩ := hr
    obtain ⟨y, hy, -⟩ := exists_small u
    have h1 : IsZero ((derivedEtalePullback Λ y.x).obj M) := hM y (by rw [hy]; exact hT u (by rw [hu]; exact hx))
    have hc : ((DerivedArrowOver.cartesianArrow y.x M).comp φ (y.x ≫ j) 0 rfl (by simp)).IsCartesianOfDegree :=
      (DerivedArrowOver.cart_isCartesianOfDegree y.x M).comp hφ.1 rfl (by simp)
    have h2 : IsZero ((derivedEtalePullback Λ (y.x ≫ j)).obj L) := (CartesianArrowShift.isZero_pullback_iff_of_cartesian hc).2 h1
    exact isZero_of_pt_eq L (y.map j) x (by rw [← hu, ← hy]; rfl) h2
  · exact hφ.2 x hr

theorem univAll_res (j : U ⟶ X) [IsOpenImmersion j] {T : Set X} {TU : Set U} (hT : ∀ u, j.base u ∈ T → u ∈ TU)
    {W N : D Λ X} {ι : DerivedArrowOver (𝟙 X) 0 W N} (h : UnivAll T ι) : UnivAll TU (pullbackArrow₃ j ι) := by
  intro M hM k
  obtain ⟨L, φ, hφ, -, -⟩ := exists_isExt0 j M
  have hL : VanOn L T := vanOn_extensionByZero j hφ hT hM
  have sq : IsPullback j (𝟙 U) (𝟙 X) j := IsPullback.id_vert j
  have side : ∀ K : D Λ X, Function.Bijective
      (fun a : DerivedArrowOver (𝟙 X) k K L => (DerivedArrowOver.cartesianArrow j K).comp a (j ≫ 𝟙 X) k rfl (by simp)) ∧
      Function.Bijective (fun b : DerivedArrowOver (𝟙 U) k ((derivedEtalePullback Λ j).obj K) M => b.comp φ (j ≫ 𝟙 X) k (by simp) (by simp)) := by
    intro K
    have hB := hφ.1.bij (𝟙 U) (j ≫ 𝟙 X) (by simp) k k (by simp) ((derivedEtalePullback Λ j).obj K)
    refine ⟨⟨fun a₁ a₂ he => ?_, fun t => ?_⟩, hB⟩
    · obtain ⟨b, hb⟩ := hB.2 ((DerivedArrowOver.cartesianArrow j K).comp a₁ (j ≫ 𝟙 X) k rfl (by simp))
      exact (hφ.bij sq (DerivedArrowOver.cartesianArrow j K) (DerivedArrowOver.cart_isCartesianOfDegree j K) k b).unique hb.symm (he.symm.trans hb.symm)
    · obtain ⟨b, hb⟩ := hB.2 t
      obtain ⟨a, ha, -⟩ := hφ.bij sq (DerivedArrowOver.cartesianArrow j K) (DerivedArrowOver.cart_isCartesianOfDegree j K) k b
      exact ⟨a, ha.trans hb⟩
  obtain ⟨CN, BN⟩ := side N
  obtain ⟨CW, BW⟩ := side W
  let G : DerivedArrowOver (j ≫ 𝟙 X) k ((derivedEtalePullback Λ j).obj N) L → DerivedArrowOver (j ≫ 𝟙 X) k ((derivedEtalePullback Λ j).obj W) L :=
    fun t => (pullbackArrow₃ j ι).comp t (j ≫ 𝟙 X) k (by simp) (by simp)
  have hX := h hL k
  have e1 : G ∘ (fun a : DerivedArrowOver (𝟙 X) k N L => (DerivedArrowOver.cartesianArrow j N).comp a (j ≫ 𝟙 X) k rfl (by simp)) =
      (fun a : DerivedArrowOver (𝟙 X) k W L => (DerivedArrowOver.cartesianArrow j W).comp a (j ≫ 𝟙 X) k rfl (by simp)) ∘
      (fun m : DerivedArrowOver (𝟙 X) k N L => ι.comp m (𝟙 X) k (by simp) (by simp)) := by
    funext a
    simp only [Function.comp_apply, G]
    rw [← DerivedArrowOver.comp_assoc (ef := j) (fg := j ≫ 𝟙 X) (efg := j ≫ 𝟙 X) (a := 0) (b := k) (c := k) (pullbackArrow₃ j ι) (DerivedArrowOver.cartesianArrow j N) a
      (by simp) rfl (by simp) (by simp) (by simp) (by simp),
      ← DerivedArrowOver.comp_assoc (ef := j) (fg := 𝟙 X) (efg := j ≫ 𝟙 X) (a := 0) (b := k) (c := k) (DerivedArrowOver.cartesianArrow j W) ι a
      rfl (by simp) (by simp) (by simp) (by simp) (by simp), PushPullArrowCalculus.pullbackMap_comp_cart]
  have hG : Function.Bijective G := by
    have := CW.comp hX
    rw [← e1] at this
    exact (Function.Bijective.of_comp_iff G CN).1 this
  have e2 : G ∘ (fun b : DerivedArrowOver (𝟙 U) k ((derivedEtalePullback Λ j).obj N) M => b.comp φ (j ≫ 𝟙 X) k (by simp) (by simp)) =
      (fun b : DerivedArrowOver (𝟙 U) k ((derivedEtalePullback Λ j).obj W) M => b.comp φ (j ≫ 𝟙 X) k (by simp) (by simp)) ∘
      (fun m : DerivedArrowOver (𝟙 U) k ((derivedEtalePullback Λ j).obj N) M => (pullbackArrow₃ j ι).comp m (𝟙 U) k (by simp) (by simp)) := by
    funext b
    simp only [Function.comp_apply, G]
    rw [DerivedArrowOver.comp_assoc (ef := 𝟙 U) (fg := j ≫ 𝟙 X) (efg := j ≫ 𝟙 X) (a := k) (b := k) (c := k) (pullbackArrow₃ j ι) b φ
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
  have := hG.comp BN
  rw [e2] at this
  exact (Function.Bijective.of_comp_iff' BW _).1 this

end SupportedUniversalFactorization
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)

def LocalPurity : Prop := ∀ (k : ℕ) [Coef Λ l k], ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (n : ℕ) (s : TruncationPiece A.M) (Z : Set A.M)
  [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)], A.HasProperBaseChange Λ → IsClosed Z → Z ⊆ A.sp → DivLoc A s.Y Z → s.F ⊆ A.sp →
  A.spᶜ ⊆ s.Y → s.t = spP A → ∀ z : s.Y.toScheme, s.Y.ι.base z ∈ Z →
  ∃ (V : s.Y.toScheme.Opens) (P : D Λ V.toScheme)
    (q : DerivedArrowOver (𝟙 V.toScheme) 2 ((derivedEtalePullback Λ V.ι).obj ((derivedEtalePullback Λ s.Y.ι).obj (s.ob (A.Ψ Λ)))) P),
    z ∈ V ∧ P.IsGE 0 ∧ P.IsLE 0 ∧ VanOn P (V.ι.base ⁻¹' (s.Y.ι.base ⁻¹' Z))ᶜ ∧
    ∀ ⦃M : D Λ V.toScheme⦄ (a b : ℤ), M.IsGE a → M.IsLE b → VanOn M (V.ι.base ⁻¹' (s.Y.ι.base ⁻¹' Z))ᶜ →
      ∀ (m k : ℤ) (hk : 2 + m = k),
      Function.Bijective fun c : DerivedArrowOver (𝟙 V.toScheme) m P M => q.comp c (𝟙 _) k (by simp) hk

namespace VanishingPullback
variable {Λ}
variable {X U : SmallScheme₂}

theorem vanOn_pull (f : U ⟶ X) {K : D Λ X} {T : Set X} (h : VanOn K T) : VanOn ((derivedEtalePullback Λ f).obj K) (f.base ⁻¹' T) := by
  intro x hx
  have hc : ((DerivedArrowOver.cartesianArrow x.x ((derivedEtalePullback Λ f).obj K)).comp (DerivedArrowOver.cartesianArrow f K) (x.x ≫ f) 0 rfl (by simp)).IsCartesianOfDegree :=
    (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) rfl (by simp)
  exact (CartesianArrowShift.isZero_pullback_iff_of_cartesian hc).1 (h (x.map f) hx)

end VanishingPullback
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace SupportedYoneda
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

theorem yoneda {T : Set X} {W N P : D Λ X} {ι : DerivedArrowOver (𝟙 X) 0 W N} {q : DerivedArrowOver (𝟙 X) 2 W P} (hN : SupportedUniversalFactorization.UnivAll T ι)
    (hNb : Bdd N) (hNv : VanOn N T) (hPv : VanOn P T) [P.IsGE 0] [P.IsLE 0]
    (hP : ∀ ⦃M : D Λ X⦄ (a b : ℤ), M.IsGE a → M.IsLE b → VanOn M T → ∀ (m k : ℤ) (hk : 2 + m = k),
      Function.Bijective fun c : DerivedArrowOver (𝟙 X) m P M => q.comp c (𝟙 _) k (by simp) hk) :
    N.IsGE 2 ∧ N.IsLE 2 := by
  obtain ⟨P', σ, hσ⟩ := CartesianArrowShift.exists_shift P 2
  have : P'.IsGE 2 := EtaleCohomologyTheory.IsCartesianOfDegree.isGE hσ 0 2 (by norm_num)
  have : P'.IsLE 2 := EtaleCohomologyTheory.IsCartesianOfDegree.isLE hσ 0 2 (by norm_num)
  have hP'v : VanOn P' T := (CartesianArrowShift.vanOn_iff_of_cartesian hσ T).1 hPv
  have hb := fun J => hσ.bij (𝟙 X) (𝟙 X) (by simp) (-2) 0 (by norm_num) J
  have hb0 := fun J => hσ.bij (𝟙 X) (𝟙 X) (by simp) 0 2 (by norm_num) J
  obtain ⟨q', hq'⟩ := (hb0 W).2 q
  obtain ⟨σ', hσ'⟩ := (hb P).2 (DerivedArrowOver.id P)
  dsimp only at hq' hσ'
  have hσσ : σ.comp σ' (𝟙 X) 0 (by simp) (by norm_num) = DerivedArrowOver.id P' := by
    apply (hb0 P').1
    dsimp only
    rw [DerivedArrowOver.comp_assoc (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := 0) (b := 0) (c := 2) σ σ' σ (by simp) (by simp)
      (by simp) (by norm_num) (by norm_num) (by norm_num), hσ', DerivedArrowOver.comp_id, DerivedArrowOver.id_comp]
  obtain ⟨c, hc⟩ := (hN hP'v 0).2 q'
  dsimp only at hc
  have B : ∀ ⦃M : D Λ X⦄ (a b : ℤ), M.IsGE a → M.IsLE b → VanOn M T → ∀ j : ℤ,
      Function.Bijective fun x : DerivedArrowOver (𝟙 X) j P' M => c.comp x (𝟙 X) j (by simp) (by simp) := by
    intro M a b ha hb' hM j
    have hι := hN hM j
    have hq := hP a b ha hb' hM (-2 + j) j (by ring)
    have hs : Function.Bijective fun x : DerivedArrowOver (𝟙 X) j P' M => σ'.comp x (𝟙 X) (-2 + j) (by simp) rfl := by
      rw [Function.bijective_iff_has_inverse]
      refine ⟨fun y => σ.comp y (𝟙 X) j (by simp) (by ring), fun x => ?_, fun y => ?_⟩
      · dsimp only
        rw [← DerivedArrowOver.comp_assoc (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := 0) (b := -2 + j) (c := j) σ σ' x (by simp)
          (by simp) (by simp) (by norm_num) rfl (by ring), hσσ, DerivedArrowOver.id_comp]
      · dsimp only
        rw [← DerivedArrowOver.comp_assoc (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := 0) (b := j) (c := -2 + j) σ' σ y (by simp)
          (by simp) (by simp) (by norm_num) (by ring) (by ring), hσ', DerivedArrowOver.id_comp]
    have e : ((fun u : DerivedArrowOver (𝟙 X) j N M => ι.comp u (𝟙 X) j (by simp) (by simp)) ∘
        fun x : DerivedArrowOver (𝟙 X) j P' M => c.comp x (𝟙 X) j (by simp) (by simp)) =
        (fun y : DerivedArrowOver (𝟙 X) (-2 + j) P M => q.comp y (𝟙 X) j (by simp) (by ring)) ∘
        fun x : DerivedArrowOver (𝟙 X) j P' M => σ'.comp x (𝟙 X) (-2 + j) (by simp) rfl := by
      funext x
      simp only [Function.comp_apply]
      rw [← DerivedArrowOver.comp_assoc (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := 0) (b := j) (c := j) ι c x (by simp)
          (by simp) (by simp) (by simp) (by simp) (by simp), hc, ← hq',
        DerivedArrowOver.comp_assoc (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := 2) (b := j) (c := j) q' σ
          (σ'.comp x (𝟙 X) (-2 + j) (by simp) rfl) (by simp) (by simp) (by simp) (by norm_num) (by ring) (by ring),
        ← DerivedArrowOver.comp_assoc (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := 0) (b := -2 + j) (c := j) σ σ' x (by simp)
          (by simp) (by simp) (by norm_num) rfl (by ring), hσσ, DerivedArrowOver.id_comp]
    have := hq.comp hs
    rw [← e] at this
    exact (Function.Bijective.of_comp_iff' hι _).1 this
  obtain ⟨E, R, hR⟩ := Tri.exists_cone c
  have hEb : Bdd E := R.bdd₃ ⟨2, inferInstance⟩ hNb
  have hEv : VanOn E T := by
    intro x hx
    obtain ⟨R', -⟩ := Tri.exists_pull (T' := R) x.x (DerivedArrowOver.cartesianArrow x.x P') (DerivedArrowOver.cartesianArrow x.x N) (DerivedArrowOver.cartesianArrow x.x E)
      (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    have h1 : R'.b.IsCartesianOfDegree := R'.isCartesianOfDegree_b_iff.2 (hP'v x hx)
    exact (CartesianArrowShift.isZero_pullback_iff_of_cartesian h1).1 ((derivedEtalePullback Λ (𝟙 _)).map_isZero (hNv x hx))
  have hz : IsZero E := by
    refine TruncationVanishing.isZero_of_test hEb hEv fun M a b ha hb' hM z => ?_
    have hw : R.c.comp z (𝟙 X) 1 (by simp) (by simp) = 0 := by
      apply (B a b ha hb' hM 1).1
      dsimp only
      rw [← hR, ← DerivedArrowOver.comp_assoc (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := 1) (b := 1) (c := 1) R.a R.c z (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp), R.a_c, DerivedArrowOver.zero_comp, DerivedArrowOver.comp_zero]
    obtain ⟨y, hy⟩ := R.ex₃ 0 1 (by norm_num) M z hw
    obtain ⟨y', hy'⟩ := (B a b ha hb' hM 0).2 y
    dsimp only at hy'
    rw [← hy, ← hy', ← hR, ← DerivedArrowOver.comp_assoc (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := 0) (b := 0) (c := 0) R.b R.a y'
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), R.b_a, DerivedArrowOver.zero_comp]
  have hc' : R.a.IsCartesianOfDegree := R.isCartesianOfDegree_a_iff.2 hz
  rw [hR] at hc'
  exact ⟨EtaleCohomologyTheory.IsCartesianOfDegree.isGE hc' 2 2 (by norm_num), EtaleCohomologyTheory.IsCartesianOfDegree.isLE hc' 2 2 (by norm_num)⟩

end SupportedYoneda
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {l : ℕ}

namespace FactorizationStalkBounds
variable {Y : SmallScheme₂}

theorem factor (V : Y.Opens) (x : GPt Y) (hx : x.pt ∈ V) : ∃ x' : Sp x.Ω ⟶ V.toScheme, x' ≫ V.ι = x.x := by
  have H : Set.range x.x.base ⊆ Set.range V.ι.base := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    have : p = closedPoint x.Ω := Subsingleton.elim _ _
    rw [this]; exact hx
  exact ⟨IsOpenImmersion.lift V.ι x.x H, IsOpenImmersion.lift_fac _ _ _⟩

theorem stalk_bounds (V : Y.Opens) (x : GPt Y) (hx : x.pt ∈ V) (K : D Λ Y) (a : ℤ)
    [((derivedEtalePullback Λ V.ι).obj K).IsGE a] [((derivedEtalePullback Λ V.ι).obj K).IsLE a] :
    ((derivedEtalePullback Λ x.x).obj K).IsGE a ∧ ((derivedEtalePullback Λ x.x).obj K).IsLE a := by
  obtain ⟨x', hx'⟩ := factor V x hx
  obtain ⟨α, hα⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree V.ι K).bij x' x.x hx' 0 0 rfl ((derivedEtalePullback Λ x.x).obj K)).2 (DerivedArrowOver.cartesianArrow x.x K)
  have hαc : α.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hα ▸ DerivedArrowOver.cart_isCartesianOfDegree x.x K) (DerivedArrowOver.cart_isCartesianOfDegree V.ι K)
  exact ⟨EtaleCohomologyTheory.IsCartesianOfDegree.isGE hαc a a (add_zero a), EtaleCohomologyTheory.IsCartesianOfDegree.isLE hαc a a (add_zero a)⟩

end FactorizationStalkBounds

theorem purN_of_localPurity (hL : LocalPurity Λ l) : ConcentratedInDegreeTwo Λ l := by
  intro k _ O K _ _ _ _ _ hl hlp A γ n s Z _ hY N ι hU
  obtain ⟨hNb, hNv, hu⟩ := hU
  have hX : SupportedUniversalFactorization.UnivAll (Z ∩ (s.Y : Set A.M))ᶜ ι := fun M hM k => CartesianArrowShift.univ_all hu hM k
  have hmem : ∀ u : s.Y.toScheme, s.Y.ι.base u ∈ s.Y := fun u => by
    have h := Scheme.Opens.range_ι s.Y
    have h' : s.Y.ι.base u ∈ Set.range s.Y.ι.base := ⟨u, rfl⟩
    rw [h] at h'; exact h'
  have hYu := SupportedUniversalFactorization.univAll_res s.Y.ι (T := (Z ∩ (s.Y : Set A.M))ᶜ) (TU := (s.Y.ι.base ⁻¹' Z)ᶜ) (fun u h1 h2 => h1 ⟨h2, hmem u⟩) hX
  obtain ⟨a, ha⟩ := hNb
  have hYv : VanOn ((derivedEtalePullback Λ s.Y.ι).obj N) (s.Y.ι.base ⁻¹' Z)ᶜ := fun x hx =>
    VanishingPullback.vanOn_pull s.Y.ι hNv x fun h => hx h.1
  have key : ∀ x : GPt s.Y.toScheme,
      ((derivedEtalePullback Λ x.x).obj ((derivedEtalePullback Λ s.Y.ι).obj N)).IsGE 2 ∧ ((derivedEtalePullback Λ x.x).obj ((derivedEtalePullback Λ s.Y.ι).obj N)).IsLE 2 := by
    intro x
    by_cases hz : s.Y.ι.base x.pt ∈ Z
    · obtain ⟨V, P, q, hzV, hP0, hP0', hPv, hPu⟩ :=
        hL k O K hl hlp A n s Z hY.pb hY.cl hY.zs hY.dv hY.fs hY.ys hY.ts x.pt hz
      have hVu := SupportedUniversalFactorization.univAll_res V.ι (T := (s.Y.ι.base ⁻¹' Z)ᶜ) (TU := (V.ι.base ⁻¹' (s.Y.ι.base ⁻¹' Z))ᶜ) (fun u h1 h2 => h1 h2) hYu
      have hVv : VanOn ((derivedEtalePullback Λ V.ι).obj ((derivedEtalePullback Λ s.Y.ι).obj N)) (V.ι.base ⁻¹' (s.Y.ι.base ⁻¹' Z))ᶜ :=
        VanishingPullback.vanOn_pull V.ι hYv
      have hVb : Bdd ((derivedEtalePullback Λ V.ι).obj ((derivedEtalePullback Λ s.Y.ι).obj N)) := ⟨a, inferInstance⟩
      have := hP0
      have := hP0'
      obtain ⟨h1, h2⟩ := SupportedYoneda.yoneda hVu hVb hVv hPv hPu
      exact FactorizationStalkBounds.stalk_bounds V x hzV _ 2
    · have hz0 : IsZero ((derivedEtalePullback Λ x.x).obj ((derivedEtalePullback Λ s.Y.ι).obj N)) := hYv x hz
      exact ⟨(DerivedCategory.TStructure.t).isGE_of_isZero hz0 2,
        (DerivedCategory.TStructure.t).isLE_of_isZero hz0 2⟩
  exact ⟨isGE_of_small _ 2 fun x _ => (key x).1, isLE_of_small _ 2 fun x _ => (key x).2⟩

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace CartesianIndependencePush
variable {Λ : Type} [CommRing Λ]

theorem isCartesianOfDegree_comp_indep {X Y : SmallScheme₂} {g : X ⟶ Y} {K₁ K₂ : D Λ X} {L M : D Λ Y} {α₁ : DerivedArrowOver g 0 K₁ L} {α₂ : DerivedArrowOver g 0 K₂ L}
    (h₁ : α₁.IsCartesianOfDegree) (h₂ : α₂.IsCartesianOfDegree) (θ : DerivedArrowOver (𝟙 Y) 0 L M) (h : (α₁.comp θ g 0 (by simp) (by simp)).IsCartesianOfDegree) :
    (α₂.comp θ g 0 (by simp) (by simp)).IsCartesianOfDegree := by
  obtain ⟨γ, hγ⟩ := (h₁.bij (𝟙 X) g (by simp) 0 0 rfl K₂).2 α₂
  dsimp only at hγ
  have hγc : γ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hγ ▸ h₂) h₁
  rw [← hγ, DerivedArrowOver.comp_assoc (ef := g) (fg := g) (efg := g) (a := 0) (b := 0) (c := 0) γ α₁ θ (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp)]
  exact hγc.comp h (by simp) (by simp)

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem w_push (hP : PieceCalculus Λ) (A : IntegralModel₂ O K) (s : TruncationPiece A.M) (hts : s.t = spP A) (hΨ : Bdd (A.Ψ Λ))
    (V : s.Y.toScheme.Opens) {Vs : SmallScheme₂} (i : Vs ⟶ V.toScheme) [IsClosedImmersion i]
    (hri : Set.range i.base = (V.ι ≫ s.Y.ι).base ⁻¹' A.sp) (η : DerivedArrowOver (𝟙 A.M) 0 (A.Ψ Λ) (done Λ A.M))
    (hη : ((DerivedArrowOver.cartesianArrow (V.ι ≫ s.Y.ι) (A.Ψ Λ)).comp η (V.ι ≫ s.Y.ι) 0 (by simp) (by simp)).IsCartesianOfDegree) :
    ∃ φW : DerivedArrowOver i 0 (done Λ Vs) ((derivedEtalePullback Λ V.ι).obj ((derivedEtalePullback Λ s.Y.ι).obj (s.ob (A.Ψ Λ)))), φW.IsPush := by
  let v := V.ι ≫ s.Y.ι
  let f := i ≫ v
  let L := lc (Λ := Λ) s.t (A.Ψ Λ)
  have hT : s.t.T = A.sp := by rw [hts]; rfl
  have hT' : s.t.T' = ∅ := by rw [hts]; rfl
  have hιc : L.ι.IsCartesianOfDegree := DerivedArrowOver.isCartesianOfDegree_of_small _ fun x _ => L.hι.2 x (by rw [hT']; simp)
  obtain ⟨c4, hc4⟩ := TruncationVanishing.exists_cartesian_inverse hιc
  have hres : (s.res (A.Ψ Λ)).IsCartesianOfDegree := hP.res s hΨ
  obtain ⟨e', he'⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree s.Y.ι (s.ob (A.Ψ Λ))).bij (𝟙 _) s.Y.ι (by simp) 0 0 rfl
    (s.inn (A.Ψ Λ))).2 (s.res (A.Ψ Λ))
  dsimp only at he'
  have he'c : e'.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (he' ▸ hres) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨e'', he''⟩ := TruncationVanishing.exists_cartesian_inverse he'c
  let ξ : DerivedArrowOver v 0 ((derivedEtalePullback Λ V.ι).obj ((derivedEtalePullback Λ s.Y.ι).obj (s.ob (A.Ψ Λ)))) L.P :=
    ((((DerivedArrowOver.cartesianArrow V.ι ((derivedEtalePullback Λ s.Y.ι).obj (s.ob (A.Ψ Λ)))).comp e'' V.ι 0 (by simp) (by simp)).comp
      (DerivedArrowOver.cartesianArrow s.Y.ι L.J) v 0 rfl (by simp)).comp c4 v 0 (by simp [v]) (by simp))
  have hξ : ξ.IsCartesianOfDegree := (((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp he'' (by simp) (by simp)).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) rfl
    (by simp)).comp hc4 (by simp [v]) (by simp)
  let θ : DerivedArrowOver (𝟙 A.M) 0 L.P (done Λ A.M) := L.ρ.comp η (𝟙 A.M) 0 (by simp) (by simp)
  have hpt : ∀ y : GPt Vs, ((DerivedArrowOver.cartesianArrow (y.x ≫ f) L.P).comp θ (y.x ≫ f) 0 (by simp) (by simp)).IsCartesianOfDegree := by
    intro y
    have hsp : (y.map f).pt ∈ s.t.T := by
      rw [hT]
      have h1 : i.base y.pt ∈ Set.range i.base := ⟨y.pt, rfl⟩
      rw [hri] at h1
      exact h1
    have hρ' : ((DerivedArrowOver.cartesianArrow (y.x ≫ f) L.P).comp L.ρ (y.x ≫ f) 0 (by simp) (by simp)).IsCartesianOfDegree := L.hρ.2 (y.map f) hsp
    have hα₁ : (((DerivedArrowOver.cartesianArrow (y.x ≫ i) ((derivedEtalePullback Λ v).obj (A.Ψ Λ))).comp (DerivedArrowOver.cartesianArrow v (A.Ψ Λ)) (y.x ≫ f) 0
        (by simp [f, v]) (by simp)).comp η (y.x ≫ f) 0 (by simp) (by simp)).IsCartesianOfDegree := by
      rw [DerivedArrowOver.comp_assoc (ef := y.x ≫ f) (fg := v) (efg := y.x ≫ f) (a := 0) (b := 0) (c := 0) _ _ η
        (by simp [f, v]) (by simp) (by simp) (by simp) (by simp) (by simp)]
      exact (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp hη (by simp [f, v]) (by simp)
    have h2 := isCartesianOfDegree_comp_indep ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) (by simp [f, v]) (by simp)) hρ' η hα₁
    rw [DerivedArrowOver.comp_assoc (ef := y.x ≫ f) (fg := 𝟙 A.M) (efg := y.x ≫ f) (a := 0) (b := 0) (c := 0) _ L.ρ η
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)] at h2
    exact h2
  have hΘ : ((DerivedArrowOver.cartesianArrow f L.P).comp θ f 0 (by simp) (by simp)).IsCartesianOfDegree := by
    refine DerivedArrowOver.isCartesianOfDegree_of_small _ fun y _ => ?_
    have h3 := isCartesianOfDegree_comp_indep (α₁ := DerivedArrowOver.cartesianArrow (y.x ≫ f) L.P)
      (α₂ := (DerivedArrowOver.cartesianArrow y.x ((derivedEtalePullback Λ f).obj L.P)).comp (DerivedArrowOver.cartesianArrow f L.P) (y.x ≫ f) 0 rfl (by simp))
      (DerivedArrowOver.cart_isCartesianOfDegree _ _) ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) rfl (by simp)) θ (hpt y)
    rw [DerivedArrowOver.comp_assoc (ef := y.x ≫ f) (fg := f) (efg := y.x ≫ f) (a := 0) (b := 0) (c := 0) _ _ θ rfl (by simp)
      (by simp) (by simp) (by simp) (by simp)] at h3
    exact h3
  have hθs : (pullbackArrow₃ f θ).IsCartesianOfDegree := by
    have h4 := hΘ
    rw [← PushPullArrowCalculus.pullbackMap_comp_cart] at h4
    exact DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ h4 (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨u', hu'⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree f (done Λ A.M)).bij (𝟙 Vs) f (by simp) 0 0 rfl (done Λ Vs)).2 (DerivedArrowOver.u f)
  dsimp only at hu'
  have hu'c : u'.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [hu']; exact DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨α', hα'⟩ := (hθs.bij (𝟙 Vs) (𝟙 Vs) (by simp) 0 0 rfl (done Λ Vs)).2 u'
  dsimp only at hα'
  have hα'c : α'.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hα' ▸ hu'c) hθs
  have hαc : (α'.comp (DerivedArrowOver.cartesianArrow f L.P) f 0 (by simp) (by simp)).IsCartesianOfDegree :=
    hα'c.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) (by simp) (by simp)
  obtain ⟨φW, hφW⟩ := (hξ.bij i f rfl 0 0 rfl (done Λ Vs)).2 (α'.comp (DerivedArrowOver.cartesianArrow f L.P) f 0 (by simp) (by simp))
  dsimp only at hφW
  have hφWc : φW.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hφW ▸ hαc) hξ
  refine ⟨φW, hφWc.isPush_closed ?_⟩
  intro x hx
  have hx' : x.pt ∉ Set.range i.base := hx
  rw [hri] at hx'
  have hc : ((DerivedArrowOver.cartesianArrow x.x _).comp ξ (x.x ≫ v) 0 rfl (by simp)).IsCartesianOfDegree := (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp hξ rfl (by simp)
  refine (CartesianArrowShift.isZero_pullback_iff_of_cartesian hc).1 ?_
  exact L.hρ.1 (x.map v) (by rw [hT]; exact hx')

end CartesianIndependencePush
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {l : ℕ}

theorem localPurity_of (hV : SmoothDivisorPurity Λ l) (hM : ModelProperties Λ l) (hP : PieceCalculus Λ) (hS : SpecialFibreLocalEquation l) : LocalPurity Λ l := by
  intro k _ O K _ _ _ _ _ hl hlp A n s Z _ hPB hZc hZs hdv hFs hYs hts z hz
  obtain ⟨V, Vs, _, g, _, i, _, t, hzV, -, hri, hdt, hzt⟩ := hS O K hl hlp A n s.Y Z hZc hZs hdv z hz
  obtain ⟨h1, -, -, -, hsm⟩ := hM O K hl hlp
  obtain ⟨-, -, hΨge, hφΨ, -⟩ := h1 A
  obtain ⟨η, hη⟩ := (hφΨ.bij (𝟙 A.M) A.g (by simp) 0 0 rfl (done Λ A.M)).2 (DerivedArrowOver.u A.g)
  dsimp only at hη
  have : Smooth (s.Y.ι ≫ A.f) := SmoothOfRelativeDimension.smooth (n := n) (s.Y.ι ≫ A.f)
  have : Smooth ((V.ι ≫ s.Y.ι) ≫ A.f) := by rw [Category.assoc]; infer_instance
  have hηc := hsm A (V.ι ≫ s.Y.ι) η hη
  obtain ⟨φW, hφW⟩ := CartesianIndependencePush.w_push hP A s hts ⟨0, hΨge⟩ V i hri η hηc
  have : IsAlgClosed (ResidueField O) := Trait.cl' (K := K)
  have hlκ : ((l : ℕ) : ResidueField O) ≠ 0 := by
    have := (hl.map (residue O)).ne_zero
    rwa [map_natCast] at this
  obtain ⟨ζ₀, hζ₀⟩ := exists_prim_pow_of_isAlgClosed (k := k) hlκ
  have hζ := hζ₀.map ((Scheme.ΓSpecIso (CommRingCat.of (ResidueField O))).inv ≫ g.appTop).hom
  obtain ⟨_, Ps, R, -, hR, hge, hle⟩ := exists_res_tri (Vs.basicOpen t).isOpen.isClosed_compl (done Λ Vs)
  have : Ps.IsGE 0 := (hge 0 inferInstance).2
  have : Ps.IsLE 0 := (hle 0 inferInstance).2
  have hSs : i.base ⁻¹' (V.ι.base ⁻¹' (s.Y.ι.base ⁻¹' Z)) = SectionZeroSet t := hzt
  obtain ⟨P, q, hP0, hP0', hPv, hPu⟩ := SupportedArrowBijection.comp_bijective_of_supported i hφW (kummerGysinArrow (l ^ k) hζ t hR) hSs hR.1
    (fun M a b ha hb hMv m k' hk => by subst hk; exact hV k (ResidueField O) hlκ n g t hdt hζ R.b hR M a b ha hb hMv m)
  exact ⟨V, P, q, hzV, hP0, hP0', hPv, hPu⟩

theorem concentratedInDegreeTwo_of_purity (hV : SmoothDivisorPurity Λ l) (hM : ModelProperties Λ l) (hP : PieceCalculus Λ) (hS : SpecialFibreLocalEquation l) : ConcentratedInDegreeTwo Λ l :=
  purN_of_localPurity (localPurity_of hV hM hP hS)

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (l : ℕ)

def TrOpen : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (n : ℕ) (Y : A.M.Opens)
  [SmoothOfRelativeDimension n (Y.ι ≫ A.f)] (W : A.M.Opens) (h : Γ(A.M, W)) (x₀ : A.SpecialFibrePoints₂), x₀.pt ∈ Y → x₀.pt ∈ W →
  x₀.pt ∉ A.M.basicOpen h →
  (∃ (ξ : Sp (DualNumber (ResidueField O)) ⟶ A.M) (hξ : ⊤ ≤ ξ ⁻¹ᵁ W),
    ξ ≫ A.f = specMapOfRingHom₂ ((algebraMap _ _).comp (residue O)) ∧
    specMapOfRingHom₂ (TrivSqZeroExt.fstHom (ResidueField O) _ _).toRingHom ≫ ξ = x₀.1 ∧ ξ.appLE W ⊤ hξ h ≠ 0) →
  ∃ W' : A.M.Opens, x₀.pt ∈ W' ∧ W' ≤ W ∧ ∀ x : A.SpecialFibrePoints₂, x.pt ∈ Y → x.pt ∈ W' → x.pt ∉ A.M.basicOpen h →
    ∃ (ξ : Sp (DualNumber (ResidueField O)) ⟶ A.M) (hξ : ⊤ ≤ ξ ⁻¹ᵁ W),
      ξ ≫ A.f = specMapOfRingHom₂ ((algebraMap _ _).comp (residue O)) ∧
      specMapOfRingHom₂ (TrivSqZeroExt.fstHom (ResidueField O) _ _).toRingHom ≫ ξ = x.1 ∧ ξ.appLE W ⊤ hξ h ≠ 0

namespace ZeroLocusMembership
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem mem_iff_not_mem_basicOpen (A : IntegralModel₂ O K)
    (hex : ∀ T : Set A.M, IsLocallyClosed T → T ⊆ A.sp → T.Nonempty → ∃ y : A.Pt, y.red.pt ∈ T)
    {Z : Set A.M} (hZ : IsClosed Z) {W : A.M.Opens} {h : Γ(A.M, W)}
    (hiff : ∀ x' : A.SpecialFibrePoints₂, x'.pt ∈ W → (x'.pt ∈ Z ↔ x'.pt ∉ A.M.basicOpen h)) {U : Set A.M} (hU : IsOpen U)
    (hUW : U ⊆ W) {q : A.M} (hq : q ∈ U) (hsp : q ∈ A.sp) : q ∈ Z ↔ q ∉ A.M.basicOpen h := by
  have hb : IsOpen (A.M.basicOpen h : Set A.M) := (A.M.basicOpen h).isOpen
  constructor
  · intro hz hb'
    obtain ⟨y, hy⟩ := hex ((U ∩ A.M.basicOpen h) ∩ (A.sp ∩ Z))
      ((hU.inter hb).isLocallyClosed.inter (A.isClosed_sp₂.inter hZ).isLocallyClosed) (fun _ h => h.2.1)
      ⟨q, ⟨hq, hb'⟩, hsp, hz⟩
    exact ((hiff y.red (hUW hy.1.1)).1 hy.2.2) hy.1.2
  · intro hnb
    by_contra hz
    obtain ⟨y, hy⟩ := hex ((U ∩ Zᶜ) ∩ (A.sp ∩ (A.M.basicOpen h : Set A.M)ᶜ))
      ((hU.inter hZ.isOpen_compl).isLocallyClosed.inter (A.isClosed_sp₂.inter hb.isClosed_compl).isLocallyClosed)
      (fun _ h => h.2.1) ⟨q, ⟨hq, hz⟩, hsp, hnb⟩
    exact hy.1.2 ((hiff y.red (hUW hy.1.1)).2 hy.2.2)

end ZeroLocusMembership

variable {Λ : Type} [CommRing Λ] {l}

theorem specialFibreLocalEquation_of (hM : ModelProperties Λ l) (hT : TrOpen l) : SpecialFibreLocalEquation l := by
  intro O K _ _ _ _ _ hl hlp A n Y Z _ hZc hZs hdv z hz
  have hm : maximalIdeal O ≠ ⊥ := fun h => notField hlp (IsLocalRing.isField_iff_maximalIdeal_eq.2 h)
  obtain ⟨h1, -⟩ := hM O K hl hlp
  obtain ⟨-, -, -, -, -, -, -, -, hex⟩ := h1 A
  have hpY : Y.ι.base z ∈ (Y : Set A.M) := by
    have h' : Y.ι.base z ∈ Set.range Y.ι.base := ⟨z, rfl⟩
    rwa [Scheme.Opens.range_ι] at h'
  have hcl : closure {Y.ι.base z} ⊆ Z := closure_minimal (Set.singleton_subset_iff.2 hz) hZc
  obtain ⟨y, hy⟩ := hex (closure {Y.ι.base z} ∩ Y) (isClosed_closure.isLocallyClosed.inter Y.isOpen.isLocallyClosed)
    (fun q hq => hZs (hcl hq.1)) ⟨Y.ι.base z, subset_closure rfl, hpY⟩
  have hx₀Z : y.red.pt ∈ Z := hcl hy.1
  obtain ⟨W, h, hxW, hiff, htan⟩ := hdv y.red hy.2 hx₀Z
  have hx₀b : y.red.pt ∉ A.M.basicOpen h := (hiff y.red hxW).1 hx₀Z
  obtain ⟨W', hxW', hW'W, htr⟩ := hT O K hl hlp A n Y W h y.red hy.2 hxW hx₀b htan
  have hpW' : Y.ι.base z ∈ W' := (specializes_iff_mem_closure.2 hy.1).mem_open W'.isOpen hxW'
  obtain ⟨_, ⟨(V : Y.toScheme.Opens), hVa, rfl⟩, hzV, hVW⟩ := Y.toScheme.isBasis_affineOpens.exists_subset_of_mem_open
    (show z ∈ ((Y.ι ⁻¹ᵁ W' : Y.toScheme.Opens) : Set Y.toScheme) from hpW') (Y.ι ⁻¹ᵁ W').2
  have : IsAffine V := hVa
  have : SmoothOfRelativeDimension n ((V.ι ≫ Y.ι) ≫ A.f) := by
    have h3 := smoothOfRelativeDimension_comp (f := V.ι) (Y.ι ≫ A.f) (n := 0) (m := n)
    rw [zero_add] at h3
    rw [Category.assoc]; exact h3
  have : IsClosedImmersion (specMapOfRingHom₂ (residue O)) :=
    IsClosedImmersion.spec_of_surjective _ (residue_surjective (R := O))
  have hvW : ∀ u : V.toScheme, (V.ι ≫ Y.ι).base u ∈ W := by
    intro u
    have h2 : V.ι.base u ∈ Set.range V.ι.base := ⟨u, rfl⟩
    rw [Scheme.Opens.range_ι] at h2
    exact hW'W (hVW h2)
  have hvW' : ∀ u : V.toScheme, (V.ι ≫ Y.ι).base u ∈ W' := by
    intro u
    have h2 : V.ι.base u ∈ Set.range V.ι.base := ⟨u, rfl⟩
    rw [Scheme.Opens.range_ι] at h2
    exact hVW h2
  haveI : SmoothOfRelativeDimension n (pullback.snd ((V.ι ≫ Y.ι) ≫ A.f) (specMapOfRingHom₂ (residue O))) :=
    haveI := smoothOfRelativeDimension_isStableUnderBaseChange (n := n)
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension n) (IsPullback.of_hasPullback _ _) inferInstance
  have : IsAffine (pullback ((V.ι ≫ Y.ι) ≫ A.f) (specMapOfRingHom₂ (residue O))) :=
    isAffine_of_isAffineHom (pullback.fst ((V.ι ≫ Y.ι) ≫ A.f) (specMapOfRingHom₂ (residue O)))
  have hle : ⊤ ≤ (pullback.fst ((V.ι ≫ Y.ι) ≫ A.f) (specMapOfRingHom₂ (residue O)) ≫ V.ι ≫ Y.ι) ⁻¹ᵁ W := by
    intro p' _
    have h4 := hvW ((pullback.fst ((V.ι ≫ Y.ι) ≫ A.f) (specMapOfRingHom₂ (residue O))).base p')
    simpa [Scheme.Hom.comp_apply] using h4
  have hrng : Set.range (pullback.fst ((V.ι ≫ Y.ι) ≫ A.f) (specMapOfRingHom₂ (residue O))).base = (V.ι ≫ Y.ι).base ⁻¹' A.sp := by
    rw [Scheme.Pullback.range_fst]
    ext p
    simp only [Set.mem_preimage]
    constructor
    · intro h hg
      exact AffineOpenSpecialFibre.not_mem_range_closedPoint_of_generic A hm ((V.ι ≫ Y.ι) p) hg (by rwa [Scheme.Hom.comp_apply] at h)
    · intro h
      have hc : (V.ι ≫ Y.ι) p ∈ Set.range A.g ∪ Set.range (pullback.fst A.f (specMapOfRingHom₂ (residue O))) := by
        rw [ModelNoetherianSpace.cover A]; exact Set.mem_univ _
      rcases hc with hc | ⟨w, hw⟩
      · exact (h hc).elim
      · refine ⟨pullback.snd A.f (specMapOfRingHom₂ (residue O)) w, ?_⟩
        rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply, hw]
        simp only [Scheme.Hom.comp_apply]
  have hsq : pullback.fst ((V.ι ≫ Y.ι) ≫ A.f) (specMapOfRingHom₂ (residue O)) ≫ V.ι ≫ Y.ι ≫ A.f =
      pullback.snd ((V.ι ≫ Y.ι) ≫ A.f) (specMapOfRingHom₂ (residue O)) ≫ specMapOfRingHom₂ (residue O) := by
    rw [← pullback.condition]; simp only [Category.assoc]
  have hopen : IsOpen (Set.range (V.ι ≫ Y.ι).base) := (V.ι ≫ Y.ι).isOpenEmbedding.isOpen_range
  have hUW : Set.range (V.ι ≫ Y.ι).base ⊆ W := by rintro _ ⟨u, rfl⟩; exact hvW u
  have hz1 : ∀ p' : ((pullback ((V.ι ≫ Y.ι) ≫ A.f) (specMapOfRingHom₂ (residue O)) : SmallScheme₂) : Type),
      (V.ι ≫ Y.ι).base ((pullback.fst ((V.ι ≫ Y.ι) ≫ A.f) (specMapOfRingHom₂ (residue O))).base p') ∈ Z ↔
        (V.ι ≫ Y.ι).base ((pullback.fst ((V.ι ≫ Y.ι) ≫ A.f) (specMapOfRingHom₂ (residue O))).base p') ∉ A.M.basicOpen h := by
    intro p'
    have hsp : (pullback.fst ((V.ι ≫ Y.ι) ≫ A.f) (specMapOfRingHom₂ (residue O))).base p' ∈ (V.ι ≫ Y.ι).base ⁻¹' A.sp := by
      rw [← hrng]; exact ⟨p', rfl⟩
    exact ZeroLocusMembership.mem_iff_not_mem_basicOpen A hex hZc hiff hopen hUW ⟨_, rfl⟩ hsp
  refine ⟨V, pullback ((V.ι ≫ Y.ι) ≫ A.f) (specMapOfRingHom₂ (residue O)), ⟨inferInstance, inferInstance⟩, pullback.snd _ _,
    inferInstance, pullback.fst _ _, inferInstance, (pullback.fst _ _ ≫ V.ι ≫ Y.ι).appLE W ⊤ hle h, hzV, hsq, hrng,
    ?_, ?_⟩
  · intro x hxg hxb
    have hxq : (x ≫ pullback.fst ((V.ι ≫ Y.ι) ≫ A.f) (specMapOfRingHom₂ (residue O)) ≫ V.ι ≫ Y.ι) ≫ A.f = specMapOfRingHom₂ (residue O) := by
      simp only [Category.assoc]; rw [hsq, ← Category.assoc, hxg, Category.id_comp]
    let xq : A.SpecialFibrePoints₂ := ⟨x ≫ pullback.fst ((V.ι ≫ Y.ι) ≫ A.f) (specMapOfRingHom₂ (residue O)) ≫ V.ι ≫ Y.ι, hxq⟩
    have hxpt : xq.pt = (V.ι ≫ Y.ι).base ((pullback.fst ((V.ι ≫ Y.ι) ≫ A.f) (specMapOfRingHom₂ (residue O))).base
        (x.base (closedPoint (ResidueField O)))) := rfl
    have hxY : xq.pt ∈ Y := by
      rw [hxpt]
      have h2 : Y.ι.base (V.ι.base ((pullback.fst ((V.ι ≫ Y.ι) ≫ A.f) (specMapOfRingHom₂ (residue O))).base
          (x.base (closedPoint (ResidueField O))))) ∈ Set.range Y.ι.base := ⟨_, rfl⟩
      rw [Scheme.Opens.range_ι] at h2
      exact h2
    have hxW' : xq.pt ∈ W' := by rw [hxpt]; exact hvW' _
    have hxb' : xq.pt ∉ A.M.basicOpen h := by
      rw [hxpt]; intro h5; apply hxb
      show x.base (closedPoint (ResidueField O)) ∈ (pullback ((V.ι ≫ Y.ι) ≫ A.f) (specMapOfRingHom₂ (residue O))).basicOpen
        ((pullback.fst ((V.ι ≫ Y.ι) ≫ A.f) (specMapOfRingHom₂ (residue O)) ≫ V.ι ≫ Y.ι).appLE W ⊤ hle h)
      rw [Scheme.basicOpen_appLE]; exact ⟨trivial, h5⟩
    obtain ⟨ξA, hξW, hξf, hξx, hξh⟩ := htr xq hxY hxW' hxb'
    have hsurj : Function.Surjective
        (TrivSqZeroExt.fstHom (ResidueField O) (ResidueField O) (ResidueField O)).toRingHom :=
      fun a => ⟨TrivSqZeroExt.inl a, rfl⟩
    have : IsClosedImmersion (specMapOfRingHom₂ (TrivSqZeroExt.fstHom (ResidueField O) (ResidueField O) (ResidueField O)).toRingHom) :=
      IsClosedImmersion.spec_of_surjective _ hsurj
    have hP0 : (specMapOfRingHom₂ (TrivSqZeroExt.fstHom (ResidueField O) (ResidueField O) (ResidueField O)).toRingHom).base
        (closedPoint (ResidueField O)) = closedPoint (DualNumber (ResidueField O)) := by
      have hc := (specMapOfRingHom₂ (TrivSqZeroExt.fstHom (ResidueField O) (ResidueField O)
        (ResidueField O)).toRingHom).isClosedEmbedding.isClosedMap _
        (IsLocalRing.isClosed_singleton_closedPoint (ResidueField O))
      obtain ⟨a, ha, hfa⟩ := (IsLocalRing.specializes_closedPoint ((specMapOfRingHom₂ (TrivSqZeroExt.fstHom (ResidueField O)
        (ResidueField O) (ResidueField O)).toRingHom).base (closedPoint (ResidueField O)))).mem_closed hc
        (Set.mem_image_of_mem _ (Set.mem_singleton (closedPoint (ResidueField O))))
      rw [show a = closedPoint (ResidueField O) from ha] at hfa
      exact hfa
    have hH : Set.range ξA.base ⊆ Set.range (V.ι ≫ Y.ι).base := by
      rintro _ ⟨P, rfl⟩
      have h6 : ξA.base (closedPoint (DualNumber (ResidueField O))) ∈ Set.range (V.ι ≫ Y.ι).base := by
        rw [← hP0]
        have h7 : ξA ((specMapOfRingHom₂ (TrivSqZeroExt.fstHom (ResidueField O) (ResidueField O) (ResidueField O)).toRingHom)
            (closedPoint (ResidueField O))) = (V.ι ≫ Y.ι) ((pullback.fst ((V.ι ≫ Y.ι) ≫ A.f) (specMapOfRingHom₂ (residue O)))
            (x (closedPoint (ResidueField O)))) := by
          have h8 := congrArg (fun φ : Sp (ResidueField O) ⟶ A.M => φ (closedPoint (ResidueField O))) hξx
          simp only [xq, Scheme.Hom.comp_apply] at h8 ⊢
          exact h8
        exact ⟨_, h7.symm⟩
      exact ((IsLocalRing.specializes_closedPoint P).map ξA.base.hom.continuous).mem_open hopen h6
    let ξV := IsOpenImmersion.lift (V.ι ≫ Y.ι) ξA hH
    have hξV : ξV ≫ V.ι ≫ Y.ι = ξA := IsOpenImmersion.lift_fac _ _ _
    have hw : ξV ≫ (V.ι ≫ Y.ι) ≫ A.f =
        specMapOfRingHom₂ (algebraMap (ResidueField O) (DualNumber (ResidueField O))) ≫ specMapOfRingHom₂ (residue O) := by
      rw [show ξV ≫ (V.ι ≫ Y.ι) ≫ A.f = (ξV ≫ V.ι ≫ Y.ι) ≫ A.f by simp only [Category.assoc], hξV, hξf,
        specMapOfRingHom₂, specMapOfRingHom₂, specMapOfRingHom₂, ← Spec.map_comp]
      rfl
    let ξ := pullback.lift ξV (specMapOfRingHom₂ (algebraMap (ResidueField O) (DualNumber (ResidueField O)))) hw
    have hξF : ξ ≫ pullback.fst ((V.ι ≫ Y.ι) ≫ A.f) (specMapOfRingHom₂ (residue O)) ≫ V.ι ≫ Y.ι = ξA := by
      rw [← Category.assoc, pullback.lift_fst, hξV]
    refine ⟨ξ, pullback.lift_snd _ _ _, ?_, ?_⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← cancel_mono (V.ι ≫ Y.ι), Category.assoc, hξV, hξx]
        simp only [xq, Category.assoc]
      · have e9 : CommRingCat.ofHom (algebraMap (ResidueField O) (DualNumber (ResidueField O))) ≫
            CommRingCat.ofHom (TrivSqZeroExt.fstHom (ResidueField O) (ResidueField O) (ResidueField O)).toRingHom =
              𝟙 _ := by
          ext a; rfl
        rw [Category.assoc, pullback.lift_snd, hxg, specMapOfRingHom₂, specMapOfRingHom₂, ← Spec.map_comp, e9, Spec.map_id]
    · intro h8
      apply hξh
      have hle' : ξ ⁻¹ᵁ ⊤ ≤ (ξ ≫ pullback.fst ((V.ι ≫ Y.ι) ≫ A.f) (specMapOfRingHom₂ (residue O)) ≫ V.ι ≫ Y.ι) ⁻¹ᵁ W :=
        fun p' _ => hle (show ξ.base p' ∈ (⊤ : (pullback ((V.ι ≫ Y.ι) ≫ A.f) (specMapOfRingHom₂ (residue O))).Opens) from trivial)
      have e7 : fn ξ ((pullback.fst ((V.ι ≫ Y.ι) ≫ A.f) (specMapOfRingHom₂ (residue O)) ≫ V.ι ≫ Y.ι).appLE W ⊤ hle h) =
          (ξ ≫ pullback.fst ((V.ι ≫ Y.ι) ≫ A.f) (specMapOfRingHom₂ (residue O)) ≫ V.ι ≫ Y.ι).appLE W (ξ ⁻¹ᵁ ⊤) hle' h := by
        show ξ.app ⊤ _ = _
        rw [Scheme.Hom.app_eq_appLE, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
      have e8 : ∀ (φ : Sp (DualNumber (ResidueField O)) ⟶ A.M) (e : ξ ⁻¹ᵁ ⊤ ≤ φ ⁻¹ᵁ W), φ = ξA →
          φ.appLE W (ξ ⁻¹ᵁ ⊤) e h = ξA.appLE W ⊤ hξW h := by
        rintro φ e rfl; rfl
      rw [← e8 _ hle' hξF, ← e7]
      exact h8
  · ext p'
    rw [Set.mem_preimage, Set.mem_preimage, hz1 p']
    show _ ↔ p' ∉ (pullback ((V.ι ≫ Y.ι) ≫ A.f) (specMapOfRingHom₂ (residue O))).basicOpen
      ((pullback.fst ((V.ι ≫ Y.ι) ≫ A.f) (specMapOfRingHom₂ (residue O)) ≫ V.ι ≫ Y.ι).appLE W ⊤ hle h)
    rw [Scheme.basicOpen_appLE]
    exact not_congr ⟨fun h5 => ⟨trivial, h5⟩, fun h5 => h5.2⟩

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
variable {Λ : Type} [CommRing Λ] {l : ℕ}

theorem purN_of_smooth_purity_and_trOpen (hV : SmoothDivisorPurity Λ l) (hM : ModelProperties Λ l) (hP : PieceCalculus Λ) (hT : TrOpen l) : ConcentratedInDegreeTwo Λ l :=
  concentratedInDegreeTwo_of_purity hV hM hP (specialFibreLocalEquation_of hM hT)

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace RestrictionVanishingCriterion
variable {Λ : Type} [CommRing Λ]

theorem zero_of_src {X Y : SmallScheme₂} {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} (hL : IsZero ((derivedEtalePullback Λ f).obj L))
    (φ : DerivedArrowOver f 0 K L) : φ = 0 := by
  apply DerivedArrowOver.derivedArrowOver_ext
  rw [DerivedArrowOver.derivedArrowOver_zero_hom]
  exact hL.eq_of_src _ _

theorem key_id {T Xs Y : SmallScheme₂} (y : T ⟶ Xs) (i : Xs ⟶ Y) {N G : D Λ Y} (a : DerivedArrowOver (𝟙 Y) 0 N G) :
    ((DerivedArrowOver.cartesianArrow y ((derivedEtalePullback Λ i).obj N)).comp (DerivedArrowOver.cartesianArrow i N) (y ≫ i) 0).comp a (y ≫ i) 0 =
      ((DerivedArrowOver.cartesianArrow y ((derivedEtalePullback Λ i).obj N)).comp (pullbackArrow₃ i a) y 0).comp (DerivedArrowOver.cartesianArrow i G) (y ≫ i) 0 := by
  rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow y ((derivedEtalePullback Λ i).obj N)) (DerivedArrowOver.cartesianArrow i N) a rfl (Category.comp_id i) (Category.comp_id _)
    (add_zero 0) (add_zero 0) (add_zero 0), ← PushPullArrowCalculus.pullbackMap_comp_cart i a,
    ← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow y ((derivedEtalePullback Λ i).obj N)) (pullbackArrow₃ i a) (DerivedArrowOver.cartesianArrow i G) (Category.comp_id y) (Category.id_comp i) rfl
    (add_zero 0) (add_zero 0) (add_zero 0)]

theorem res_iff {T Xs Y : SmallScheme₂} (y : T ⟶ Xs) (i : Xs ⟶ Y) {N G : D Λ Y} (a : DerivedArrowOver (𝟙 Y) 0 N G) :
    (DerivedArrowOver.cartesianArrow (y ≫ i) N).comp a (y ≫ i) 0 = 0 ↔ (DerivedArrowOver.cartesianArrow y ((derivedEtalePullback Λ i).obj N)).comp (pullbackArrow₃ i a) y 0 = 0 := by
  have hc : ((DerivedArrowOver.cartesianArrow y ((derivedEtalePullback Λ i).obj N)).comp (DerivedArrowOver.cartesianArrow i N) (y ≫ i) 0).IsCartesianOfDegree :=
    DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _
  obtain ⟨γ, -, hγ⟩ := DegreeBoundOfVanishing.exists_cartesian_factorisation (DerivedArrowOver.cart_isCartesianOfDegree (y ≫ i) N) hc
  obtain ⟨γ', -, hγ'⟩ := DegreeBoundOfVanishing.exists_cartesian_factorisation hc (DerivedArrowOver.cart_isCartesianOfDegree (y ≫ i) N)
  constructor
  · intro h
    have h1 : ((DerivedArrowOver.cartesianArrow y ((derivedEtalePullback Λ i).obj N)).comp (DerivedArrowOver.cartesianArrow i N) (y ≫ i) 0).comp a (y ≫ i) 0 = 0 := by
      rw [← hγ', DerivedArrowOver.comp_assoc γ' (DerivedArrowOver.cartesianArrow (y ≫ i) N) a (Category.id_comp _) (Category.comp_id _)
        (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0), h, DerivedArrowOver.comp_zero]
    rw [key_id] at h1
    apply ((DerivedArrowOver.cart_isCartesianOfDegree i G).bij y (y ≫ i) rfl 0 0 (add_zero 0) _).1
    simp only
    rw [h1, DerivedArrowOver.zero_comp]
  · intro h
    rw [← hγ, DerivedArrowOver.comp_assoc γ _ a (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (add_zero 0)
      (add_zero 0) (add_zero 0), key_id, h, DerivedArrowOver.zero_comp, DerivedArrowOver.comp_zero]

end RestrictionVanishingCriterion
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace DegreeTwoVanishing
variable {Λ : Type} [CommRing Λ]

theorem eq_zero_deg2 {k : Type} [Field k] [IsAlgClosed k] {Xs : SmallScheme₂} (g : Xs ⟶ Sp k) [LocallyOfFiniteType g]
    {G F : D Λ Xs} [G.IsGE 2] [G.IsLE 2] [F.IsGE 2] [F.IsLE 2] (b : DerivedArrowOver (𝟙 Xs) 0 F G)
    (h : ∀ x : Sp k ⟶ Xs, x ≫ g = 𝟙 _ → (DerivedArrowOver.cartesianArrow x F).comp b x 0 = 0) : b = 0 := by
  obtain ⟨Fs, eF, hF⟩ := exists_single_isCartesianOfDegree F 2
  obtain ⟨Gs, eG, hG⟩ := exists_single_isCartesianOfDegree G 2
  obtain ⟨δ, hδ⟩ := (hF.bij (𝟙 Xs) (𝟙 Xs) (Category.id_comp _) (-2) 0 (by norm_num) ((singleTerm₂ Λ Xs).obj Fs)).2
    (DerivedArrowOver.id _)
  simp only at hδ
  have hδ2 : eF.comp δ (𝟙 Xs) 0 = DerivedArrowOver.id F := by
    apply (hF.bij (𝟙 Xs) (𝟙 Xs) (Category.id_comp _) 0 2 (by norm_num) F).1
    simp only
    rw [DerivedArrowOver.comp_assoc eF δ eF (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
      (by norm_num : (2 + -2 : ℤ) = 0) (by norm_num : (-2 + 2 : ℤ) = 0) (by norm_num : (0 + 2 : ℤ) = 2), hδ, DerivedArrowOver.comp_id, DerivedArrowOver.id_comp]
  set c : DerivedArrowOver (𝟙 Xs) 0 ((singleTerm₂ Λ Xs).obj Fs) ((singleTerm₂ Λ Xs).obj Gs) := δ.comp (b.comp eG (𝟙 Xs) 2) (𝟙 Xs) 0 with hc_def
  have hc : c = 0 := by
    refine ArrowVanishingAtPoints.eq_zero_of_closed g c fun x hx => ?_
    obtain ⟨α, hα⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree x F).bij (𝟙 _) x (Category.id_comp x) (-2) (-2) (by norm_num)
      ((derivedEtalePullback Λ x).obj ((singleTerm₂ Λ Xs).obj Fs))).2 ((DerivedArrowOver.cartesianArrow x ((singleTerm₂ Λ Xs).obj Fs)).comp δ x (-2))
    simp only at hα
    rw [hc_def, ← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow x ((singleTerm₂ Λ Xs).obj Fs)) δ (b.comp eG (𝟙 Xs) 2) (Category.comp_id x)
      (Category.id_comp _) (Category.comp_id x) (by norm_num : (0 + -2 : ℤ) = -2) (by norm_num : (-2 + 2 : ℤ) = 0) (by norm_num : (-2 + 2 : ℤ) = 0), ← hα,
      DerivedArrowOver.comp_assoc α (DerivedArrowOver.cartesianArrow x F) (b.comp eG (𝟙 Xs) 2) (Category.id_comp x) (Category.comp_id x)
      (Category.id_comp x) (by norm_num : (-2 + 0 : ℤ) = -2) (by norm_num : (0 + 2 : ℤ) = 2) (by norm_num : (-2 + 2 : ℤ) = 0),
      ← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow x F) b eG (Category.comp_id x) (Category.id_comp _) (Category.comp_id x)
      (by norm_num : (0 + 0 : ℤ) = 0) (by norm_num : (0 + 2 : ℤ) = 2) (by norm_num : (0 + 2 : ℤ) = 2), h x hx, DerivedArrowOver.zero_comp, DerivedArrowOver.comp_zero]
  have hbe : b.comp eG (𝟙 Xs) 2 = 0 := by
    have e1 : eF.comp c (𝟙 Xs) 2 = b.comp eG (𝟙 Xs) 2 := by
      rw [hc_def, ← DerivedArrowOver.comp_assoc eF δ (b.comp eG (𝟙 Xs) 2) (Category.id_comp _) (Category.id_comp _)
        (Category.id_comp _) (by norm_num : (2 + -2 : ℤ) = 0) (by norm_num : (-2 + 2 : ℤ) = 0) (by norm_num : (0 + 2 : ℤ) = 2), hδ2, DerivedArrowOver.id_comp]
    rw [← e1, hc, DerivedArrowOver.comp_zero]
  apply (hG.bij (𝟙 Xs) (𝟙 Xs) (Category.id_comp _) 0 2 (by norm_num) F).1
  simp only
  rw [hbe, DerivedArrowOver.zero_comp]

theorem red_pts {κ : Type} [Field κ] [IsAlgClosed κ] {Y Xs : SmallScheme₂} (i : Xs ⟶ Y) (fs : Xs ⟶ Sp κ)
    [LocallyOfFiniteType fs] (Z : Set Y) {N G : D Λ Y} [N.IsGE 2] [N.IsLE 2] [G.IsGE 2] [G.IsLE 2]
    (hG : VanOn G Zᶜ) (a : DerivedArrowOver (𝟙 Y) 0 N G)
    (hc : ∀ y : Sp κ ⟶ Xs, y ≫ fs = 𝟙 _ → i (y (IsLocalRing.closedPoint κ)) ∈ Z →
      (DerivedArrowOver.cartesianArrow (y ≫ i) N).comp a (y ≫ i) 0 = 0)
    {T : SmallScheme₂} (x : T ⟶ Xs) : (DerivedArrowOver.cartesianArrow (x ≫ i) N).comp a (x ≫ i) 0 = 0 := by
  have hb : pullbackArrow₃ i a = 0 := by
    refine eq_zero_deg2 fs (pullbackArrow₃ i a) fun y hy => ?_
    apply (RestrictionVanishingCriterion.res_iff y i a).1
    by_cases hz : i (y (IsLocalRing.closedPoint κ)) ∈ Z
    · exact hc y hy hz
    · apply RestrictionVanishingCriterion.zero_of_src
      exact hG ⟨κ, y ≫ i⟩ (by simpa [GPt.pt, Function.comp] using hz)
  exact (RestrictionVanishingCriterion.res_iff x i a).2 (by rw [hb, DerivedArrowOver.comp_zero])

end DegreeTwoVanishing
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace SpecMapFactorization
open IntegralModel₂
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem mem_spm_asIdeal_iff {T Ω : Type} [CommRing T] [Field Ω] (φ : T →+* Ω) (p : Sp Ω) (t : T) :
    t ∈ (specMapOfRingHom₂ φ p).asIdeal ↔ φ t = 0 := by
  rw [Spec.map_apply]
  show φ t ∈ p.asIdeal ↔ _
  rw [Subsingleton.elim p (⊥ : PrimeSpectrum Ω)]
  exact Ideal.mem_bot

theorem fac_res (A : IntegralModel₂ O K) {Ω : Type} [Field Ω] (x : Sp Ω ⟶ A.M) (hx : x (closedPoint Ω) ∈ A.sp) :
    ∃ r : Sp Ω ⟶ Sp (ResidueField O), r ≫ specMapOfRingHom₂ (residue O) = x ≫ A.f := by
  have := Trait.fr (O := O) (K := K)
  set φ : O →+* Ω := (Spec.preimage (x ≫ A.f)).hom with hφ
  have e : specMapOfRingHom₂ φ = x ≫ A.f := by
    rw [hφ]
    show Spec.map (CommRingCat.ofHom (Spec.preimage (x ≫ A.f)).hom) = _
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  have hp : A.f (x (closedPoint Ω)) = specMapOfRingHom₂ φ (closedPoint Ω) := by
    rw [e]; rfl
  have hm : ∀ t ∈ maximalIdeal O, φ t = 0 := by
    intro t ht
    rw [← mem_spm_asIdeal_iff φ (closedPoint Ω) t, ← hp]
    rcases Trait.two (O := O) (K := K) _ (A.f (x (closedPoint Ω))).2 with h | h
    · exfalso
      apply hx
      apply ModelNoetherianSpace.range_g A _ ⟨⊥, Ideal.isPrime_bot⟩
      apply PrimeSpectrum.ext
      rw [h]
      change ⊥ = Ideal.comap (algebraMap O K) ⊥
      rw [Ideal.comap_bot_of_injective _ (IsFractionRing.injective O K)]
    · rw [h]; exact ht
  let ψ : ResidueField O →+* Ω := Ideal.Quotient.lift (maximalIdeal O) φ hm
  refine ⟨specMapOfRingHom₂ ψ, ?_⟩
  rw [← e]
  show Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1

end SpecMapFactorization
variable (Λ : Type) [CommRing Λ] (l : ℕ)

theorem stalkA (hN : ConcentratedInDegreeTwo Λ l) (hG : SheafG Λ l) (hC : SpecialFibreStalkCondition Λ l) : ∀ (k : ℕ) [Coef Λ l k], StalkA Λ l := by
  intro k _ O K _ _ _ _ _ hl hL A γ n s Z _ hY N ι hU a ha x hx
  obtain ⟨hN1, hN2⟩ := hN k O K hl hL A γ n s Z hY ι hU
  obtain ⟨hG1, hG2, hG3⟩ := hG O K hl hL A γ n s Z hY ι hU
  have := Trait.cl' (O := O) (K := K)
  have : LocallyOfFiniteType (pullback.snd (s.Y.ι ≫ A.f) (specMapOfRingHom₂ (residue O))) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) (IsPullback.of_hasPullback _ _) inferInstance
  have hsp : (x.x ≫ s.Y.ι) (closedPoint x.Ω) ∈ A.sp := hY.zs hx
  obtain ⟨r, hr⟩ := SpecMapFactorization.fac_res A (x.x ≫ s.Y.ι) hsp
  let y : Sp x.Ω ⟶ pullback (s.Y.ι ≫ A.f) (specMapOfRingHom₂ (residue O)) :=
    pullback.lift x.x r (by rw [hr, Category.assoc])
  have hyx : y ≫ pullback.fst _ _ = x.x := pullback.lift_fst _ _ _
  have key := DegreeTwoVanishing.red_pts (pullback.fst (s.Y.ι ≫ A.f) (specMapOfRingHom₂ (residue O)))
    (pullback.snd (s.Y.ι ≫ A.f) (specMapOfRingHom₂ (residue O))) (s.Y.ι.base ⁻¹' Z) hG3 a (fun y' hy' hz => by
      refine hC k O K hl hL A γ n s Z hY ι hU a ha (y' ≫ pullback.fst _ _) ?_ ?_
      · rw [Category.assoc, pullback.condition, ← Category.assoc, hy', Category.id_comp]
      · exact hz) y
  rw [hyx] at key
  exact key

theorem stalkA_of {k : ℕ} [Coef Λ l k] (hN : ConcentratedInDegreeTwo Λ l) (hG : SheafG Λ l) (hC : SpecialFibreStalkCondition Λ l) : StalkA Λ l :=
  stalkA Λ l hN hG hC k

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PullbackArrowVanishing
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ]
theorem pbm_eq_zero_iff {X Y : SmallScheme₂} (f : X ⟶ Y) {K M : D Λ Y} (ψ : DerivedArrowOver (𝟙 Y) 0 K M) :
    pullbackArrow₃ f ψ = 0 ↔ (DerivedArrowOver.cartesianArrow f K).comp ψ f 0 = 0 := by
  constructor
  · intro h
    rw [← PushPullArrowCalculus.pullbackMap_comp_cart, h, DerivedArrowOver.zero_comp]
  · intro h
    apply ((DerivedArrowOver.cart_isCartesianOfDegree f M).bij (𝟙 X) f (Category.id_comp f) 0 0 rfl _).1
    show (pullbackArrow₃ f ψ).comp (DerivedArrowOver.cartesianArrow f M) f 0 = (0 : DerivedArrowOver (𝟙 X) 0 _ _).comp (DerivedArrowOver.cartesianArrow f M) f 0
    rw [PushPullArrowCalculus.pullbackMap_comp_cart, h, DerivedArrowOver.zero_comp]
theorem cart_comp_eq_zero_of_factor {X' X Y : SmallScheme₂} (x' : X' ⟶ X) (v : X ⟶ Y) (x : X' ⟶ Y) (hx : x' ≫ v = x) {K M : D Λ Y}
    (ψ : DerivedArrowOver (𝟙 Y) 0 K M) (h : (DerivedArrowOver.cartesianArrow v K).comp ψ v 0 = 0) : (DerivedArrowOver.cartesianArrow x K).comp ψ x 0 = 0 := by
  obtain ⟨σ, hσ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree v K).bij x' x hx 0 0 rfl ((derivedEtalePullback Λ x).obj K)).2 (DerivedArrowOver.cartesianArrow x K)
  have hσ' : σ.comp (DerivedArrowOver.cartesianArrow v K) x 0 hx = DerivedArrowOver.cartesianArrow x K := hσ
  rw [← hσ', TransportAtComposition.asc σ (DerivedArrowOver.cartesianArrow v K) ψ hx (Category.comp_id v) (Category.comp_id x), h, DerivedArrowOver.comp_zero]
theorem zero_of_closed {X Z : SmallScheme₂} (i : Z ⟶ X) [IsClosedImmersion i] {W M : D Λ X} (hW : VanOn W (Set.range i)ᶜ)
    (ψ : DerivedArrowOver (𝟙 X) 0 W M) (h : (DerivedArrowOver.cartesianArrow i W).comp ψ i 0 = 0) : ψ = 0 := by
  have hp := DerivedArrowOver.IsCartesianOfDegree.isPush_closed (DerivedArrowOver.cart_isCartesianOfDegree i W) hW
  apply (hp.bij (𝟙 X) i (Category.comp_id i) 0 0 rfl M).1
  show (DerivedArrowOver.cartesianArrow i W).comp ψ i 0 = (DerivedArrowOver.cartesianArrow i W).comp 0 i 0
  rw [h, DerivedArrowOver.comp_zero]
end PullbackArrowVanishing
end NearbyCycles
end
end
