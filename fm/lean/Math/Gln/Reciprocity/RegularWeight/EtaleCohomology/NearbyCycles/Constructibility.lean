import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.ProjectiveSpaceCharts
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.DualityCalculus
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.QuasiFiniteGenericSplitting
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.PairingPullback
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.ComparisonArrowLimits
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.IntegralPushforwardStalks
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ArrowCategory
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ClopenPoints
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace QuasiCompactFactorisation

theorem fac_qc {X S : SmallScheme₂} [IsQuasiCompactSeparated X] (γ : S ⟶ X) (h : Fac γ) : QuasiCompact γ := by
  obtain ⟨W, V, a, b, c, rfl, ha1, ha2, ha3, hb, hV, hc⟩ := h
  have : IsAffineHom b := hb.isAffineHom
  have : QuasiCompact c := quasiCompact_of_compactSpace c
  infer_instance

end QuasiCompactFactorisation
open ConstructibleOfFiniteCohomology in
theorem glC_holds (Λ : Type) [Field Λ] (l : ℕ) [Coef Λ l 1] : GlC Λ l := by
  intro κ _ _ hl X f N hg hp ι _ P γ hfac hcov E hEb hE hEf hMz
  obtain ⟨M₀, hM⟩ := hMz
  have := GoodSchemeFinitenessProperties.qcqs_of_good hg
  have := GoodSchemeFinitenessProperties.locallyOfFiniteType_of_good hg
  have hCD := EtaleDuality.cd Λ
  have hB := basic Λ
  have hC := cover Λ
  have hS := closedPointSupportedSheaves_holds Λ
  have fin : ∀ K : D Λ X, IsConstructibleComplex K → ∀ n, Finite (EtaleHypercohomology K n) := fun K hK n => EtaleDuality.fin Λ l κ hl f hp K hK n
  have qc : ∀ i, QuasiCompact (γ i) := fun i => QuasiCompactFactorisation.fac_qc (γ i) (hfac i)
  obtain ⟨a, ha⟩ := hEb
  have hst := step hCD hB hC hS f fin P γ qc hcov a hE hEf
  have hall : ∀ d : ℕ, ∀ n, n < a + d → Cons (hs E n) := by
    intro d
    induction d with
    | zero => exact fun n hn => cons_zero hCD (DerivedCategory.isZero_of_isGE E a n (by simpa using hn))
    | succ d ih =>
      intro n hn
      by_cases h : n < a + d
      · exact ih n h
      · exact hst n fun k hk => ih k (by push_cast at hn; omega)
  have hall' : ∀ n, Cons (hs E n) := fun n => hall (n + 1 - a).toNat n (by omega)
  have hb' : ∀ i, ∃ b, ((derivedEtalePullback Λ (γ i)).obj E).IsLE b := fun i => by
    obtain ⟨⟨_, b, -, h⟩, -⟩ := hE i
    exact ⟨b, h⟩
  choose bi hbi using hb'
  obtain ⟨c, hc⟩ := Finite.exists_le bi
  obtain ⟨K₁, K, R, h₁, h₃, h₁g, -⟩ := exists_trunc E c
  have := h₁g _ ha
  have cK : IsConstructibleComplex K₁ := isConstructibleComplex_of_triangle_isLE hCD hB R c a fun i _ => hall' i
  have vK : VanOn K {x | ¬ IsClosed ({x} : Set X)} := van_cov P γ hcov K fun i => by
    have := qc i
    obtain ⟨R₁, -⟩ := Tri.exists_pull R (γ i) (DerivedArrowOver.cartesianArrow (γ i) K₁) (DerivedArrowOver.cartesianArrow (γ i) E) (DerivedArrowOver.cartesianArrow (γ i) K) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
      (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    have := hbi i
    have : ((derivedEtalePullback Λ (γ i)).obj E).IsLE c := DerivedCategory.TStructure.t.isLE_of_le _ (bi i) c (hc i)
    have : ((derivedEtalePullback Λ (γ i)).obj K).IsLE c := (DerivedCategory.isLE_iff _ c).2 fun j hj => by
      obtain ⟨e⟩ := hs_right R₁ j (DerivedCategory.isZero_of_isLE _ c _ (by omega)) (DerivedCategory.isZero_of_isLE _ c _ (by omega))
      exact (DerivedCategory.isZero_of_isLE _ c _ hj).of_iso e.symm
    exact isZero_of_ge_le (c + 1) c (by omega)
  have hK₁ : ∀ n, 2 * (N : ℤ) + c < n → Subsingleton (EtaleHypercohomology K₁ n) := fun n hn =>
    subsingleton_HH_of_sheaf_vanishing (2 * (N : ℤ)) (fun F m hm => hg.cd hl F m hm) K₁ ⟨_, ‹_›⟩ c n hn
  let M := max M₀ (max (2 * (N : ℤ) + c) c)
  have hKz : ∀ m, M < m → IsZero (hs K m) := fun m hm => by
    have hm₁ : M₀ < m := lt_of_le_of_lt (le_max_left _ _) hm
    have hm₂ : 2 * (N : ℤ) + c < m := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hm
    have := hM m hm₁
    have := hK₁ (m + 1) (by omega)
    refine isZero_cohomologySheaf_of_skyscraper hS f K ⟨_, h₃⟩ vK m ⟨fun u v => ?_⟩
    have e : ∀ u : EtaleHypercohomology K m, u = 0 := fun u => by
      obtain ⟨y, rfl⟩ := R.ex₃ m (m + 1) (by omega) _ u (Subsingleton.elim _ _)
      rw [Subsingleton.elim y 0, DerivedArrowOver.comp_zero]
    rw [e u, e v]
  have le_preimage_slice_box : E.IsLE M := (DerivedCategory.isLE_iff _ M).2 fun i hi => by
    have hi' : c < i := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hi
    obtain ⟨e⟩ := hs_right R i (DerivedCategory.isZero_of_isLE K₁ c _ hi') (DerivedCategory.isZero_of_isLE K₁ c _ (by omega))
    exact (hKz i hi).of_iso e
  exact ⟨⟨_, _, ha, le_preimage_slice_box⟩, hall'⟩
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
open ConstructibleOfFiniteCohomology in
theorem glD_holds (Λ : Type) [Field Λ] (l : ℕ) [Coef Λ l 1] : GlD Λ l := by
  intro T κ _ _ hl X f N hg hp ι _ P γ hfac hcov ω E B π u hu hE hB hπ' hinj hcard
  have := GoodSchemeFinitenessProperties.qcqs_of_good hg
  have := GoodSchemeFinitenessProperties.locallyOfFiniteType_of_good hg
  have := GoodSchemeFinitenessProperties.isLocallyNoetherian_of_good hg
  have hΛ : Finite Λ := ProjectiveSpaceDualityPieces.finite_of_coef l 1
  have h1 := fm1 T
  have h2 := fm2 T h1
  have hCD := EtaleDuality.cd Λ
  have hS := closedPointSupportedSheaves_holds Λ
  have hPE := stProEt T h1 (limHom Λ)
  have fin : ∀ K : D Λ X, IsConstructibleComplex K → ∀ n, Finite (EtaleHypercohomology K n) := fun K hK n => EtaleDuality.fin Λ l κ hl f hp K hK n
  have hdp : ∀ i, QuasiCompact (γ i) ∧ T.PullbackPreservesDuals (γ i) := fun i => GoodSchemeFinitenessProperties.fac_dp h2 hCD hPE (γ i) (hfac i)
  have bω : Bdd ω := hu.bdd (bounded_single₂ _)
  obtain ⟨v, hv, -⟩ := ProjectiveSpaceDualityPieces.exists_inv hu
  obtain ⟨t₀, ht₀, -⟩ := poincare (Λ := Λ) hl N
  obtain ⟨t, ht⟩ := ProjectiveSpaceDualityPieces.perf_shift (e := 2 * N) hv (ht₀ f hg) (by omega)
  obtain ⟨E₂, π₂, hd₂⟩ := T.ex ω B bω
  obtain ⟨ev, hev, -⟩ := h1.adj_ex π₂ π (DerivedArrowOver.id B) hd₂
  refine (h1.adjoint_isCartesian π₂ π _ ev hev (DerivedArrowOver.id_isCartesianOfDegree _) hd₂).2 ?_
  obtain ⟨C, R, rfl⟩ := Tri.exists_cone ev
  refine R.isCartesianOfDegree_a_iff.2 ?_
  have cc : ∀ {Y : SmallScheme₂} (g : Y ⟶ X) (K : D Λ X), (DerivedArrowOver.cartesianArrow g K).IsCartesianOfDegree := fun g K => DerivedArrowOver.cart_isCartesianOfDegree _ _
  have hz : ∀ i, IsZero ((derivedEtalePullback Λ (γ i)).obj C) := by
    intro i
    have := (hdp i).1
    obtain ⟨π', hπ'', -⟩ := h1.overExists π (DerivedArrowOver.cartesianArrow (γ i) ω) (DerivedArrowOver.cartesianArrow (γ i) E) (DerivedArrowOver.cartesianArrow (γ i) B) (cc _ _) (cc _ _)
    obtain ⟨ρ', hρ', -⟩ := h1.overExists π₂ (DerivedArrowOver.cartesianArrow (γ i) ω) (DerivedArrowOver.cartesianArrow (γ i) E₂) (DerivedArrowOver.cartesianArrow (γ i) B) (cc _ _) (cc _ _)
    have d1 : T.IsDual π' := hπ' i π' hπ''
    have d2 : T.IsDual ρ' := (hdp i).2 ρ' π₂ _ _ _ (cc _ _) (cc _ _) (cc _ _) hρ' bω hB hd₂
    obtain ⟨R', hA⟩ := Tri.exists_pull R (γ i) (DerivedArrowOver.cartesianArrow (γ i) E) (DerivedArrowOver.cartesianArrow (γ i) E₂) (DerivedArrowOver.cartesianArrow (γ i) C) (cc _ _) (cc _ _)
      (cc _ _)
    have adj : T.Adj ρ' π' (DerivedArrowOver.id _) R'.a :=
      h1.over_adj ρ' π' π₂ π (DerivedArrowOver.cartesianArrow (γ i) ω) (DerivedArrowOver.cartesianArrow (γ i) E₂) (DerivedArrowOver.cartesianArrow (γ i) B) (DerivedArrowOver.cartesianArrow (γ i) E)
        (DerivedArrowOver.cartesianArrow (γ i) B) _ _ _ _ hρ' hπ'' (cc _ _) (cc _ _) hev (by simp) hA.a
    exact R'.isCartesianOfDegree_a_iff.1 ((h1.adjoint_isCartesian _ _ _ _ adj (DerivedArrowOver.id_isCartesianOfDegree _) d2).1 d1)
  have hv : VanOn C {x | ¬ IsClosed ({x} : Set X)} := van_cov P γ hcov C hz
  have hB' := hB
  obtain ⟨⟨a₀, b₀, ha₀, hb₀⟩, -⟩ := hB'
  obtain ⟨w₀, hw₀⟩ := bω
  have hE₂g : E₂.IsGE (w₀ - b₀) := h1.ge π₂ _ _ hd₂ hw₀ hb₀
  have fB : ∀ n, Finite (EtaleHypercohomology B n) := fin B hB
  have fE₂ : ∀ m, Finite (EtaleHypercohomology E₂ m) := fun m => by
    have := fB (2 * N - m)
    have := fin_hom (B := B) ht a₀ b₀ (2 * N - m) m (by omega)
    exact Finite.of_injective _ (h1.toHom_bij π₂ m hd₂).1
  have hbij : ∀ n, Function.Bijective fun x : EtaleHypercohomology E n => R.a.act x n := by
    intro n
    have := fB (2 * N - n)
    have := fE₂ n
    have := fin E hE n
    have c1 := PairingPullbackLimit.card_cohomology_eq_of_isDual T h1 t ht π₂ hd₂ ⟨a₀, b₀, ha₀, hb₀⟩ n (2 * N - n) (by omega)
    have inj : Function.Injective fun x : EtaleHypercohomology E n => R.a.act x n := by
      refine (injective_iff_map_eq_zero (R.a.actLinearMap n n (by omega))).2 fun x hx => ?_
      have hx' : R.a.act x n = 0 := hx
      have k := h1.toHom_adj π₂ π (DerivedArrowOver.id B) R.a hev n x
      rw [hx', map_zero, DerivedArrowOver.comp_id] at k
      exact hinj n x k.symm
    exact inj.bijective_of_nat_card_le (by rw [c1, hcard n])
  exact isZero_of_skyscraper_acyclic hS f C (Tri.bdd₃ R (by obtain ⟨⟨a, b, h, -⟩, -⟩ := hE; exact ⟨a, h⟩) ⟨_, hE₂g⟩) hv (PairingPullbackLimit.subsingleton_cohomology_cone_of_bijective R hbij)
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace EtaleTraceDegreeUnit
variable {Λ : Type} [Field Λ]

theorem exists_inverse_of_isCartesian_id {X : SmallScheme₂} {K L : D Λ X} {d : DerivedArrowOver (𝟙 X) 0 K L} (hd : d.IsCartesianOfDegree) :
    ∃ d' : DerivedArrowOver (𝟙 X) 0 L K, d'.ce ≫ d.ce = 𝟙 _ ∧ d.ce ≫ d'.ce = 𝟙 _ := by
  obtain ⟨d', h⟩ := hd.ex (𝟙 X) 0 (DerivedArrowOver.id L) (Category.id_comp _)
  rw [DerivedArrowOver.ce_id_eq_id] at h
  refine ⟨d', h, ?_⟩
  have e : d.comp d' (𝟙 X) 0 = DerivedArrowOver.id K := by
    refine hd.cancel ?_
    rw [DerivedArrowOver.comp_ce, DerivedArrowOver.ce_id_eq_id, Category.assoc, h, Category.comp_id, Category.id_comp]
  have e' := congrArg DerivedArrowOver.ce e
  rwa [DerivedArrowOver.comp_ce, DerivedArrowOver.ce_id_eq_id] at e'

theorem etale_of_primeToEllEtale {l : ℕ} {G' G : SmallScheme₂} {ν : G' ⟶ G} (hν : EtP l ν Set.univ) : Etale ν := by
  have := HasRingHomProperty.instIsZariskiLocalAtTarget @Etale
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @Etale) (fun _ : Unit => (⊤ : G.Opens)) (by simp)]
  intro _
  exact (hν.2 ⊤ (by simp)).1

theorem deg_unit {l : ℕ} [Coef Λ l 1] {G' G : SmallScheme₂} {ν : G' ⟶ G} (hν : EtP l ν Set.univ) (y : GPt G) :
    IsUnit ((Nat.card {z : Sp y.Ω ⟶ G' // z ≫ ν = y.x} : ℕ) : Λ) :=
  PrimeToEllEtaleDegree.isUnit_natCast_of_not_dvd₅ ((hν.2 ⊤ (by simp)).2 y (by simp))

theorem trace {l : ℕ} [Coef Λ l 1] (T : DerivedTensorData Λ) {G' G : SmallScheme₂} (ν : G' ⟶ G) (hν : EtP l ν Set.univ)
    {B' : D Λ G'} {B : D Λ G} (a : DerivedArrowOver ν 0 B' B) (ha : a.IsCartesianOfDegree) :
    ∃ (Q : D Λ G) (ψ : DerivedArrowOver ν 0 B' Q) (t : DerivedArrowOver (𝟙 G) 0 B Q) (η : DerivedArrowOver (𝟙 G) 0 Q B),
      ψ.IsPush ∧ ψ.ce ≫ η.ce = a.ce ∧ t.ce ≫ η.ce = 𝟙 _ := by
  have : IsFinite ν := hν.1
  have : Etale ν := etale_of_primeToEllEtale hν
  obtain ⟨P, φ, hφ, -, -⟩ := exists_push_integral ν (done Λ G')
  obtain ⟨ε, hε⟩ := hφ.ex (𝟙 G) 0 (DerivedArrowOver.u ν) (Category.comp_id ν)
  have hε' : φ.comp ε ν 0 = DerivedArrowOver.u ν := DerivedArrowOver.eq_of_ce_eq (by rw [DerivedArrowOver.comp_ce, hε])
  obtain ⟨τ, hτ, -⟩ := exists_isTr ν hφ
  have hd := TraceDegreeCartesian.isCartesianOfDegree_of_isUnit_card_fiber hτ ε hε' (deg_unit hν)
  obtain ⟨d', hd', -⟩ := exists_inverse_of_isCartesian_id hd
  rw [DerivedArrowOver.comp_ce] at hd'
  obtain ⟨iu, hiu, hiu'⟩ := exists_inverse_of_isCartesian_id (T.unitor_isCartesian B)
  have pu : (T.un B').IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (T.unitor_isCartesian B')
  refine ⟨T.ten B P, (T.un B').comp (T.tn a φ) ν 0,
    (T.un B).comp (T.tn (DerivedArrowOver.id B) (d'.comp τ (𝟙 G) 0)) (𝟙 G) 0,
    (T.tn (DerivedArrowOver.id B) ε).comp iu (𝟙 G) 0, DerivedArrowOver.IsPush.comp pu (T.fin ν a φ ha hφ) (Category.id_comp ν) (zero_add 0), ?_, ?_⟩
  · have e1 : (T.tn a φ).ce ≫ (T.tn (DerivedArrowOver.id B) ε).ce = (T.tn a (DerivedArrowOver.u ν)).ce := by
      have := congrArg DerivedArrowOver.ce (T.tensorArrow_comp (Category.comp_id ν) (add_zero 0) a φ (DerivedArrowOver.id B) ε)
      rw [DerivedArrowOver.comp_ce, DerivedArrowOver.comp_id, hε'] at this
      exact this.symm
    have e2 : (T.un B').ce ≫ (T.tn a (DerivedArrowOver.u ν)).ce = a.ce ≫ (T.un B).ce := by
      have := congrArg DerivedArrowOver.ce (T.unitMapNaturality a)
      rwa [DerivedArrowOver.comp_ce, DerivedArrowOver.comp_ce] at this
    simp only [DerivedArrowOver.comp_ce, Category.assoc]
    rw [reassoc_of% e1, reassoc_of% e2, hiu', Category.comp_id]
  · have e1 : (T.tn (DerivedArrowOver.id B) (d'.comp τ (𝟙 G) 0)).ce ≫ (T.tn (DerivedArrowOver.id B) ε).ce = 𝟙 _ := by
      have := congrArg DerivedArrowOver.ce (T.tensorArrow_comp (Category.comp_id (𝟙 G)) (add_zero 0) (DerivedArrowOver.id B) (d'.comp τ (𝟙 G) 0)
        (DerivedArrowOver.id B) ε)
      have e3 : (d'.comp τ (𝟙 G) 0).comp ε (𝟙 G) 0 = DerivedArrowOver.id _ := DerivedArrowOver.eq_of_ce_eq (by
        rw [DerivedArrowOver.comp_ce, DerivedArrowOver.comp_ce, Category.assoc, hd', DerivedArrowOver.ce_id_eq_id])
      rw [DerivedArrowOver.comp_ce, DerivedArrowOver.comp_id, e3, T.tensorArrow_id, DerivedArrowOver.ce_id_eq_id] at this
      exact this.symm
    simp only [DerivedArrowOver.comp_ce, Category.assoc]
    rw [reassoc_of% e1, hiu']

end EtaleTraceDegreeUnit
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace TraceRetraction
variable {Λ : Type} [Field Λ]

theorem ret {l : ℕ} [Coef Λ l 1] (T : DerivedTensorData Λ) {G' G W S : SmallScheme₂} (ν : G' ⟶ G) (g : G ⟶ W) (s : S ⟶ W)
    (hν : EtP l ν Set.univ) {B' : D Λ G'} {B : D Λ G} (a : DerivedArrowOver ν 0 B' B) (x' : NearbyCyclesData (ν ≫ g) s B') (x : NearbyCyclesData g s B)
    (κ : DerivedArrowOver (𝟙 S) 0 x'.B₀ x.B₀) (ha : a.IsCartesianOfDegree) (hc : NearbyCyclesData.Can Λ x' x a κ) :
    ∃ r : DerivedArrowOver (𝟙 S) 0 x.B₀ x'.B₀, r.comp κ (𝟙 S) 0 = DerivedArrowOver.id _ := by
  obtain ⟨κ₁, h1, h2⟩ := hc
  obtain ⟨Q, ψ, t, η, hψ, hψη, htη⟩ := EtaleTraceDegreeUnit.trace T ν hν a ha
  obtain ⟨ψ₁, hψ₁⟩ := hψ.ex g 0 x'.φ rfl
  obtain ⟨ρ, hρ⟩ := x.hφ.ex (𝟙 W) 0 (t.comp ψ₁ g 0) (Category.comp_id g)
  have e1 : ψ₁.comp κ₁ g 0 = η.comp x.φ g 0 := by
    refine hψ.cancel ?_
    have := congrArg DerivedArrowOver.ce h1
    simp only [DerivedArrowOver.comp_ce] at this ⊢
    rw [reassoc_of% hψ₁, this, ← Category.assoc, hψη]
  have e2 : ρ.comp κ₁ (𝟙 W) 0 = DerivedArrowOver.id _ := by
    refine x.hφ.cancel ?_
    have := congrArg DerivedArrowOver.ce e1
    simp only [DerivedArrowOver.comp_ce] at this hρ ⊢
    rw [reassoc_of% hρ, this, ← Category.assoc, htη, Category.id_comp, DerivedArrowOver.ce_id_eq_id, Category.comp_id]
  obtain ⟨r, hr⟩ := x'.hχ.ex (𝟙 S) 0 (x.χ.comp ρ s 0) (Category.id_comp s)
  refine ⟨r, x.hχ.cancel ?_⟩
  have := congrArg DerivedArrowOver.ce h2
  have e3 := congrArg DerivedArrowOver.ce e2
  simp only [DerivedArrowOver.comp_ce, DerivedArrowOver.ce_id_eq_id] at this hr e3 ⊢
  rw [Category.assoc, this, reassoc_of% hr, e3, Category.comp_id, Category.id_comp]

end TraceRetraction
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace TensorCompatibleRetraction
variable {Λ : Type} [Field Λ]

theorem tensor_comp_tensor₂ (T : DerivedTensorData Λ) {X Y Z : SmallScheme₂} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z} (h : f ≫ g = fg) {n m k : ℤ}
    (hk : n + m = k) {K K' : D Λ X} {L L' : D Λ Y} {M M' : D Λ Z} (a : DerivedArrowOver f n K L) (b : DerivedArrowOver f 0 K' L')
    (c : DerivedArrowOver g m L M) (d : DerivedArrowOver g 0 L' M') :
    (T.tn a b).ce ≫ (T.tn c d).ce = (T.tn (a.comp c fg k h hk) (b.comp d fg 0 h (add_zero 0))).ce := by
  rw [T.tensorArrow_comp h hk, DerivedArrowOver.comp_ce]

theorem retr (T : DerivedTensorData Λ) {S : SmallScheme₂} {ω E B ω' E' B' : D Λ S} (π : DerivedArrowOver (𝟙 S) 0 ω (T.ten E B))
    (π' : DerivedArrowOver (𝟙 S) 0 ω' (T.ten E' B')) (κ : DerivedArrowOver (𝟙 S) 0 ω' ω) (hκ : κ.IsCartesianOfDegree) (iE : DerivedArrowOver (𝟙 S) 0 E' E)
    (rE : DerivedArrowOver (𝟙 S) 0 E E') (iB : DerivedArrowOver (𝟙 S) 0 B' B) (rB : DerivedArrowOver (𝟙 S) 0 B B') (hE : rE.ce ≫ iE.ce = 𝟙 _)
    (hB : rB.ce ≫ iB.ce = 𝟙 _)
    (p1 : π'.ce ≫ (T.tn iE (DerivedArrowOver.id B')).ce = κ.ce ≫ π.ce ≫ (T.tn (DerivedArrowOver.id E) rB).ce)
    (p2 : π'.ce ≫ (T.tn (DerivedArrowOver.id E') iB).ce = κ.ce ≫ π.ce ≫ (T.tn rE (DerivedArrowOver.id B)).ce)
    (hd : T.IsDual π') : T.IsDual π := by
  obtain ⟨κ', hκ', -⟩ := EtaleTraceDegreeUnit.exists_inverse_of_isCartesian_id hκ
  intro M n
  have q1 : ∀ a : DerivedArrowOver (𝟙 S) n E M, (π'.comp (T.tn (iE.comp a (𝟙 S) n) (DerivedArrowOver.id B')) (𝟙 S) n).ce =
      κ.ce ≫ (π.comp (T.tn a (DerivedArrowOver.id B)) (𝟙 S) n).ce ≫ (T.tn (DerivedArrowOver.id M) rB).ce := fun a => by
    have e1 := tensor_comp_tensor₂ T (Category.comp_id (𝟙 S)) (zero_add n) iE (DerivedArrowOver.id B') a (DerivedArrowOver.id B')
    have e2 := tensor_comp_tensor₂ T (Category.comp_id (𝟙 S)) (zero_add n) (DerivedArrowOver.id E) rB a (DerivedArrowOver.id B')
    have e3 := tensor_comp_tensor₂ T (Category.comp_id (𝟙 S)) (add_zero n) a (DerivedArrowOver.id B) (DerivedArrowOver.id M) rB
    rw [DerivedArrowOver.id_comp] at e1
    rw [DerivedArrowOver.id_comp, DerivedArrowOver.comp_id] at e2
    rw [DerivedArrowOver.comp_id, DerivedArrowOver.id_comp] at e3
    rw [DerivedArrowOver.comp_ce, ← e1, reassoc_of% p1, DerivedArrowOver.comp_ce, e2, ← e3]
    simp only [Category.assoc]
  have q2 : ∀ a' : DerivedArrowOver (𝟙 S) n E' M, κ.ce ≫ (π.comp (T.tn (rE.comp a' (𝟙 S) n) (DerivedArrowOver.id B)) (𝟙 S) n).ce =
      (π'.comp (T.tn a' (DerivedArrowOver.id B')) (𝟙 S) n).ce ≫ (T.tn (DerivedArrowOver.id M) iB).ce := fun a' => by
    have e1 := tensor_comp_tensor₂ T (Category.comp_id (𝟙 S)) (zero_add n) rE (DerivedArrowOver.id B) a' (DerivedArrowOver.id B)
    have e2 := tensor_comp_tensor₂ T (Category.comp_id (𝟙 S)) (zero_add n) (DerivedArrowOver.id E') iB a' (DerivedArrowOver.id B)
    have e3 := tensor_comp_tensor₂ T (Category.comp_id (𝟙 S)) (add_zero n) a' (DerivedArrowOver.id B') (DerivedArrowOver.id M) iB
    rw [DerivedArrowOver.id_comp] at e1
    rw [DerivedArrowOver.id_comp, DerivedArrowOver.comp_id] at e2
    rw [DerivedArrowOver.comp_id, DerivedArrowOver.id_comp] at e3
    rw [DerivedArrowOver.comp_ce, ← e1]
    try simp only [Category.assoc]
    rw [← reassoc_of% p2, e2, DerivedArrowOver.comp_ce, Category.assoc, e3]
  constructor
  · intro a₁ a₂ hh
    have hh' : (π.comp (T.tn a₁ (DerivedArrowOver.id B)) (𝟙 S) n).ce = (π.comp (T.tn a₂ (DerivedArrowOver.id B)) (𝟙 S) n).ce := by
      rw [show π.comp (T.tn a₁ (DerivedArrowOver.id B)) (𝟙 S) n = π.comp (T.tn a₂ (DerivedArrowOver.id B)) (𝟙 S) n from hh]
    have e : iE.comp a₁ (𝟙 S) n = iE.comp a₂ (𝟙 S) n := by
      refine (hd M n).1 (DerivedArrowOver.eq_of_ce_eq ?_)
      rw [q1, q1, hh']
    have e' := congrArg DerivedArrowOver.ce e
    rw [DerivedArrowOver.comp_ce, DerivedArrowOver.comp_ce] at e'
    have : rE.ce ≫ iE.ce ≫ a₁.ce = rE.ce ≫ iE.ce ≫ a₂.ce := by rw [e']
    rw [reassoc_of% hE, reassoc_of% hE] at this
    exact DerivedArrowOver.eq_of_ce_eq this
  · intro c
    obtain ⟨a', ha'⟩ := (hd M n).2 (κ.comp (c.comp (T.tn (DerivedArrowOver.id M) rB) (𝟙 S) n) (𝟙 S) n)
    refine ⟨rE.comp a' (𝟙 S) n, DerivedArrowOver.eq_of_ce_eq ?_⟩
    have e := q2 a'
    have ha'' := congrArg DerivedArrowOver.ce ha'
    rw [ha''] at e
    simp only [DerivedArrowOver.comp_ce, Category.assoc] at e
    have e4 : (T.tn (DerivedArrowOver.id M) rB).ce ≫ (T.tn (DerivedArrowOver.id M) iB).ce = 𝟙 _ := by
      have := tensor_comp_tensor₂ T (Category.comp_id (𝟙 S)) (add_zero 0) (DerivedArrowOver.id M) rB (DerivedArrowOver.id M) iB
      have e5 : rB.comp iB (𝟙 S) 0 = DerivedArrowOver.id B := DerivedArrowOver.eq_of_ce_eq (by rw [DerivedArrowOver.comp_ce, hB, DerivedArrowOver.ce_id_eq_id])
      rw [DerivedArrowOver.id_comp, e5, T.tensorArrow_id, DerivedArrowOver.ce_id_eq_id] at this
      exact this
    rw [e4, Category.comp_id c.ce] at e
    have : κ'.ce ≫ κ.ce ≫ π.ce ≫ (T.tn (rE.comp a' (𝟙 S) n) (DerivedArrowOver.id B)).ce = κ'.ce ≫ κ.ce ≫ c.ce := by
      rw [e]
    rw [reassoc_of% hκ', reassoc_of% hκ'] at this
    rw [DerivedArrowOver.comp_ce]
    exact this

end TensorCompatibleRetraction
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace TensorSquareUnits
variable {Λ : Type} [Field Λ]

theorem tensor_comp_eq_of_comp_eq (T : DerivedTensorData Λ) {X Y Y' Z : SmallScheme₂} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z} {fg : X ⟶ Z}
    (h : f ≫ g = fg) (h' : f' ≫ g' = fg) {K K' : D Λ X} {L L' : D Λ Y} {N N' : D Λ Y'} {M M' : D Λ Z}
    (a : DerivedArrowOver f 0 K L) (b : DerivedArrowOver f 0 K' L') (c : DerivedArrowOver g 0 L M) (d : DerivedArrowOver g 0 L' M')
    (a' : DerivedArrowOver f' 0 K N) (b' : DerivedArrowOver f' 0 K' N') (c' : DerivedArrowOver g' 0 N M) (d' : DerivedArrowOver g' 0 N' M')
    (e1 : a.ce ≫ c.ce = a'.ce ≫ c'.ce) (e2 : b.ce ≫ d.ce = b'.ce ≫ d'.ce) :
    (T.tn a b).ce ≫ (T.tn c d).ce = (T.tn a' b').ce ≫ (T.tn c' d').ce := by
  rw [TensorCompatibleRetraction.tensor_comp_tensor₂ T h (add_zero 0), TensorCompatibleRetraction.tensor_comp_tensor₂ T h' (add_zero 0)]
  have x1 : a.comp c fg 0 h (add_zero 0) = a'.comp c' fg 0 h' (add_zero 0) :=
    DerivedArrowOver.eq_of_ce_eq (by rw [DerivedArrowOver.comp_ce, DerivedArrowOver.comp_ce, e1])
  have x2 : b.comp d fg 0 h (add_zero 0) = b'.comp d' fg 0 h' (add_zero 0) :=
    DerivedArrowOver.eq_of_ce_eq (by rw [DerivedArrowOver.comp_ce, DerivedArrowOver.comp_ce, e2])
  rw [x1, x2]

theorem ce_comp_tn_of_ov (T : DerivedTensorData Λ) {X Y : SmallScheme₂} {g : X ⟶ Y} {ω' E' B' : D Λ X} {ω E B : D Λ Y}
    {π' : DerivedArrowOver (𝟙 X) 0 ω' (T.ten E' B')} {π : DerivedArrowOver (𝟙 Y) 0 ω (T.ten E B)} {w : DerivedArrowOver g 0 ω' ω} {e : DerivedArrowOver g 0 E' E}
    {b : DerivedArrowOver g 0 B' B} (h : T.PairingLiesOver π' π w e b) : π'.ce ≫ (T.tn e b).ce = w.ce ≫ π.ce := by
  have := congrArg DerivedArrowOver.ce h
  rwa [DerivedArrowOver.comp_ce, DerivedArrowOver.comp_ce] at this

theorem side {G' G W S : SmallScheme₂} {ν : G' ⟶ G} {g : G ⟶ W} {s : S ⟶ W} {K' : D Λ G'} {K : D Λ G}
    (k : DerivedArrowOver ν 0 K' K) (x' : NearbyCyclesData (ν ≫ g) s K') (x : NearbyCyclesData g s K) {Q : D Λ G} (ψ : DerivedArrowOver ν 0 K' Q)
    (t : DerivedArrowOver (𝟙 G) 0 K Q) (η : DerivedArrowOver (𝟙 G) 0 Q K) (hψ : ψ.IsPush) (hψη : ψ.ce ≫ η.ce = k.ce)
    (htη : t.ce ≫ η.ce = 𝟙 _) (ι₁ : DerivedArrowOver (𝟙 W) 0 x'.B₁ x.B₁) (h1 : x'.φ.ce ≫ ι₁.ce = k.ce ≫ x.φ.ce)
    (ι₀ : DerivedArrowOver (𝟙 S) 0 x'.B₀ x.B₀) (h2 : ι₀.ce ≫ x.χ.ce = x'.χ.ce ≫ ι₁.ce) :
    ∃ (ψ₁ : DerivedArrowOver g 0 Q x'.B₁) (ρ : DerivedArrowOver (𝟙 W) 0 x.B₁ x'.B₁) (r₀ : DerivedArrowOver (𝟙 S) 0 x.B₀ x'.B₀),
      ψ.ce ≫ ψ₁.ce = x'.φ.ce ∧ x.φ.ce ≫ ρ.ce = t.ce ≫ ψ₁.ce ∧ ψ₁.ce ≫ ι₁.ce = η.ce ≫ x.φ.ce ∧
      ρ.ce ≫ ι₁.ce = 𝟙 _ ∧ r₀.ce ≫ x'.χ.ce = x.χ.ce ≫ ρ.ce ∧ r₀.ce ≫ ι₀.ce = 𝟙 _ := by
  obtain ⟨ψ₁, hψ₁⟩ := hψ.ex g 0 x'.φ rfl
  obtain ⟨ρ, hρ⟩ := x.hφ.ex (𝟙 W) 0 (t.comp ψ₁ g 0) (Category.comp_id g)
  rw [DerivedArrowOver.comp_ce] at hρ
  have e1 : ψ₁.comp ι₁ g 0 = η.comp x.φ g 0 := by
    refine hψ.cancel ?_
    simp only [DerivedArrowOver.comp_ce]
    rw [reassoc_of% hψ₁, h1, ← Category.assoc, hψη]
  have e1' := congrArg DerivedArrowOver.ce e1
  rw [DerivedArrowOver.comp_ce, DerivedArrowOver.comp_ce] at e1'
  have e2 : ρ.comp ι₁ (𝟙 W) 0 = DerivedArrowOver.id _ := by
    refine x.hφ.cancel ?_
    simp only [DerivedArrowOver.comp_ce]
    rw [reassoc_of% hρ, e1', ← Category.assoc, htη, Category.id_comp, DerivedArrowOver.ce_id_eq_id, Category.comp_id]
  have e2' := congrArg DerivedArrowOver.ce e2
  rw [DerivedArrowOver.comp_ce, DerivedArrowOver.ce_id_eq_id] at e2'
  obtain ⟨r, hr⟩ := x'.hχ.ex (𝟙 S) 0 (x.χ.comp ρ s 0) (Category.id_comp s)
  rw [DerivedArrowOver.comp_ce] at hr
  refine ⟨ψ₁, ρ, r, hψ₁, hρ, e1', e2', hr, ?_⟩
  have e3 : r.comp ι₀ (𝟙 S) 0 = DerivedArrowOver.id _ := by
    refine x.hχ.cancel ?_
    simp only [DerivedArrowOver.comp_ce, DerivedArrowOver.ce_id_eq_id]
    rw [Category.assoc, h2, reassoc_of% hr, e2', Category.comp_id, Category.id_comp]
  have e3' := congrArg DerivedArrowOver.ce e3
  rwa [DerivedArrowOver.comp_ce, DerivedArrowOver.ce_id_eq_id] at e3'

theorem units {G' G W S : SmallScheme₂} {ν : G' ⟶ G} {g : G ⟶ W} {s : S ⟶ W} {K' : D Λ G'} {K : D Λ G}
    (k : DerivedArrowOver ν 0 K' K) (x' : NearbyCyclesData (ν ≫ g) s K') (x : NearbyCyclesData g s K) :
    ∃ (ι₁ : DerivedArrowOver (𝟙 W) 0 x'.B₁ x.B₁) (ι₀ : DerivedArrowOver (𝟙 S) 0 x'.B₀ x.B₀),
      x'.φ.ce ≫ ι₁.ce = k.ce ≫ x.φ.ce ∧ ι₀.ce ≫ x.χ.ce = x'.χ.ce ≫ ι₁.ce := by
  obtain ⟨ι₁, h1⟩ := x'.hφ.ex (𝟙 W) 0 (k.comp x.φ (ν ≫ g) 0) (Category.comp_id _)
  obtain ⟨ι₀, h2⟩ := x.hχ.ex (𝟙 S) 0 (x'.χ.comp ι₁ s 0) (Category.id_comp s)
  rw [DerivedArrowOver.comp_ce] at h1 h2
  exact ⟨ι₁, ι₀, h1, h2⟩

end TensorSquareUnits
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace TensorFactorisationDuality
open TensorSquareUnits
variable {Λ : Type} [Field Λ]

theorem tn_ce_comp_tn_ce (T : DerivedTensorData Λ) {X Y Z : SmallScheme₂} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z} (h : f ≫ g = fg)
    {K K' : D Λ X} {L L' : D Λ Y} {M M' : D Λ Z} {a : DerivedArrowOver f 0 K L} {b : DerivedArrowOver f 0 K' L'} {c : DerivedArrowOver g 0 L M}
    {d : DerivedArrowOver g 0 L' M'} {a' : DerivedArrowOver fg 0 K M} {b' : DerivedArrowOver fg 0 K' M'} (e1 : a.ce ≫ c.ce = a'.ce)
    (e2 : b.ce ≫ d.ce = b'.ce) : (T.tn a b).ce ≫ (T.tn c d).ce = (T.tn a' b').ce := by
  rw [TensorCompatibleRetraction.tensor_comp_tensor₂ T h (add_zero 0)]
  have x1 : a.comp c fg 0 h (add_zero 0) = a' := DerivedArrowOver.eq_of_ce_eq (by rw [DerivedArrowOver.comp_ce, e1])
  have x2 : b.comp d fg 0 h (add_zero 0) = b' := DerivedArrowOver.eq_of_ce_eq (by rw [DerivedArrowOver.comp_ce, e2])
  rw [x1, x2]

theorem dual_of (T : DerivedTensorData Λ) {G' G W S : SmallScheme₂} (ν : G' ⟶ G) (g : G ⟶ W) (s : S ⟶ W) {ω E B : D Λ G}
    {ω' E' B' : D Λ G'} (π : DerivedArrowOver (𝟙 G) 0 ω (T.ten E B)) (π' : DerivedArrowOver (𝟙 G') 0 ω' (T.ten E' B'))
    (w : DerivedArrowOver ν 0 ω' ω) (e : DerivedArrowOver ν 0 E' E) (b : DerivedArrowOver ν 0 B' B) (x' : NP T (ν ≫ g) s π') (x : NP T g s π)
    (κ : DerivedArrowOver (𝟙 S) 0 x'.o.B₀ x.o.B₀) (hc : NearbyCyclesData.Can Λ x'.o x.o w κ) (hκ : κ.IsCartesianOfDegree) (hd : T.IsDual x'.π₀)
    {Qω QE QB : D Λ G} (ψω : DerivedArrowOver ν 0 ω' Qω) (ψE : DerivedArrowOver ν 0 E' QE) (ψB : DerivedArrowOver ν 0 B' QB)
    (tω : DerivedArrowOver (𝟙 G) 0 ω Qω) (tE : DerivedArrowOver (𝟙 G) 0 E QE) (tB : DerivedArrowOver (𝟙 G) 0 B QB)
    (ηω : DerivedArrowOver (𝟙 G) 0 Qω ω) (ηE : DerivedArrowOver (𝟙 G) 0 QE E) (ηB : DerivedArrowOver (𝟙 G) 0 QB B)
    (pω : ψω.IsPush) (pE : ψE.IsPush) (pB : ψB.IsPush)
    (uω : ψω.ce ≫ ηω.ce = w.ce) (uE : ψE.ce ≫ ηE.ce = e.ce) (uB : ψB.ce ≫ ηB.ce = b.ce)
    (vω : tω.ce ≫ ηω.ce = 𝟙 _) (vE : tE.ce ≫ ηE.ce = 𝟙 _) (vB : tB.ce ≫ ηB.ce = 𝟙 _)
    (Pp : DerivedArrowOver (𝟙 G) 0 Qω (T.ten QE QB)) (hPp : ψω.ce ≫ Pp.ce = π'.ce ≫ (T.tn ψE ψB).ce)
    (pf1 : tω.ce ≫ Pp.ce ≫ (T.tn ηE (DerivedArrowOver.id QB)).ce = π.ce ≫ (T.tn (DerivedArrowOver.id E) tB).ce)
    (pf2 : tω.ce ≫ Pp.ce ≫ (T.tn (DerivedArrowOver.id QE) ηB).ce = π.ce ≫ (T.tn tE (DerivedArrowOver.id B)).ce) :
    T.IsDual x.π₀ := by
  obtain ⟨κ₁, c1, c2⟩ := hc
  have c1' := congrArg DerivedArrowOver.ce c1
  have c2' := congrArg DerivedArrowOver.ce c2
  rw [DerivedArrowOver.comp_ce, DerivedArrowOver.comp_ce] at c1' c2'
  obtain ⟨ι₁E, ι₀E, hE1, hE2⟩ := units e x'.e x.e
  obtain ⟨ι₁B, ι₀B, hB1, hB2⟩ := units b x'.b x.b
  obtain ⟨ψ₁ω, ρω, rω, aω1, aω2, -, -, aω5, aω6⟩ := side w x'.o x.o ψω tω ηω pω uω vω κ₁ c1' κ c2'
  obtain ⟨ψ₁E, ρE, rE, aE1, aE2, aE3, -, aE5, aE6⟩ := side e x'.e x.e ψE tE ηE pE uE vE ι₁E hE1 ι₀E hE2
  obtain ⟨ψ₁B, ρB, rB, aB1, aB2, aB3, -, aB5, aB6⟩ := side b x'.b x.b ψB tB ηB pB uB vB ι₁B hB1 ι₀B hB2
  have o1 := ce_comp_tn_of_ov T x.ov₁
  have o0 := ce_comp_tn_of_ov T x.ov₀
  have o1' := ce_comp_tn_of_ov T x'.ov₁
  have o0' := ce_comp_tn_of_ov T x'.ov₀
  have hA : ψ₁ω.ce ≫ x'.π₁.ce = Pp.ce ≫ (T.tn ψ₁E ψ₁B).ce := by
    have : ψ₁ω.comp x'.π₁ g 0 = Pp.comp (T.tn ψ₁E ψ₁B) g 0 := by
      refine pω.cancel ?_
      simp only [DerivedArrowOver.comp_ce]
      rw [reassoc_of% aω1, ← o1', reassoc_of% hPp, tn_ce_comp_tn_ce T rfl aE1 aB1]
    have := congrArg DerivedArrowOver.ce this
    rwa [DerivedArrowOver.comp_ce, DerivedArrowOver.comp_ce] at this
  have w1 : ρω.ce ≫ x'.π₁.ce ≫ (T.tn ι₁E (DerivedArrowOver.id x'.b.B₁)).ce = x.π₁.ce ≫ (T.tn (DerivedArrowOver.id x.e.B₁) ρB).ce := by
    have : (ρω.comp x'.π₁ (𝟙 W) 0).comp (T.tn ι₁E (DerivedArrowOver.id x'.b.B₁)) (𝟙 W) 0 =
        x.π₁.comp (T.tn (DerivedArrowOver.id x.e.B₁) ρB) (𝟙 W) 0 := by
      refine x.o.hφ.cancel ?_
      simp only [DerivedArrowOver.comp_ce, Category.assoc]
      rw [reassoc_of% aω2, reassoc_of% hA,
        tensor_comp_eq_of_comp_eq T (Category.comp_id g) (Category.id_comp g) ψ₁E ψ₁B ι₁E (DerivedArrowOver.id _) ηE (DerivedArrowOver.id _) x.e.φ ψ₁B aE3
          (by rw [DerivedArrowOver.ce_id_eq_id, DerivedArrowOver.ce_id_eq_id, Category.comp_id, Category.id_comp]),
        reassoc_of% pf1,
        tensor_comp_eq_of_comp_eq T (Category.id_comp g) (Category.comp_id g) (DerivedArrowOver.id E) tB x.e.φ ψ₁B x.e.φ x.b.φ (DerivedArrowOver.id _) ρB
          (by rw [DerivedArrowOver.ce_id_eq_id, DerivedArrowOver.ce_id_eq_id, Category.comp_id, Category.id_comp]) aB2.symm,
        reassoc_of% o1]
    have := congrArg DerivedArrowOver.ce this
    simpa only [DerivedArrowOver.comp_ce, Category.assoc] using this
  have w2 : ρω.ce ≫ x'.π₁.ce ≫ (T.tn (DerivedArrowOver.id x'.e.B₁) ι₁B).ce = x.π₁.ce ≫ (T.tn ρE (DerivedArrowOver.id x.b.B₁)).ce := by
    have : (ρω.comp x'.π₁ (𝟙 W) 0).comp (T.tn (DerivedArrowOver.id x'.e.B₁) ι₁B) (𝟙 W) 0 =
        x.π₁.comp (T.tn ρE (DerivedArrowOver.id x.b.B₁)) (𝟙 W) 0 := by
      refine x.o.hφ.cancel ?_
      simp only [DerivedArrowOver.comp_ce, Category.assoc]
      rw [reassoc_of% aω2, reassoc_of% hA,
        tensor_comp_eq_of_comp_eq T (Category.comp_id g) (Category.id_comp g) ψ₁E ψ₁B (DerivedArrowOver.id _) ι₁B (DerivedArrowOver.id _) ηB ψ₁E x.b.φ
          (by rw [DerivedArrowOver.ce_id_eq_id, DerivedArrowOver.ce_id_eq_id, Category.comp_id, Category.id_comp]) aB3,
        reassoc_of% pf2,
        tensor_comp_eq_of_comp_eq T (Category.id_comp g) (Category.comp_id g) tE (DerivedArrowOver.id B) ψ₁E x.b.φ x.e.φ x.b.φ ρE (DerivedArrowOver.id _)
          aE2.symm (by rw [DerivedArrowOver.ce_id_eq_id, DerivedArrowOver.ce_id_eq_id, Category.comp_id, Category.id_comp]),
        reassoc_of% o1]
    have := congrArg DerivedArrowOver.ce this
    simpa only [DerivedArrowOver.comp_ce, Category.assoc] using this
  have kr : κ.ce ≫ rω.ce = 𝟙 _ := by
    obtain ⟨κ', -, h2⟩ := EtaleTraceDegreeUnit.exists_inverse_of_isCartesian_id hκ
    have : rω.ce = κ'.ce := by
      calc rω.ce = rω.ce ≫ κ.ce ≫ κ'.ce := by rw [h2, Category.comp_id]
        _ = κ'.ce := by rw [reassoc_of% aω6]
    rw [this, h2]
  have s1 : rω.ce ≫ x'.π₀.ce ≫ (T.tn ι₀E (DerivedArrowOver.id x'.b.B₀)).ce = x.π₀.ce ≫ (T.tn (DerivedArrowOver.id x.e.B₀) rB).ce := by
    have : (rω.comp x'.π₀ (𝟙 S) 0).comp (T.tn ι₀E (DerivedArrowOver.id x'.b.B₀)) (𝟙 S) 0 =
        x.π₀.comp (T.tn (DerivedArrowOver.id x.e.B₀) rB) (𝟙 S) 0 := by
      refine (T.tensor_isCartesian x.e.χ x'.b.χ x.e.hχ x'.b.hχ).cancel ?_
      simp only [DerivedArrowOver.comp_ce, Category.assoc]
      rw [tensor_comp_eq_of_comp_eq T (Category.id_comp s) (Category.comp_id s) ι₀E (DerivedArrowOver.id _) x.e.χ x'.b.χ x'.e.χ x'.b.χ ι₁E (DerivedArrowOver.id _)
          hE2 (by rw [DerivedArrowOver.ce_id_eq_id, DerivedArrowOver.ce_id_eq_id, Category.comp_id, Category.id_comp]),
        reassoc_of% o0', reassoc_of% aω5, w1,
        tensor_comp_eq_of_comp_eq T (Category.id_comp s) (Category.comp_id s) (DerivedArrowOver.id _) rB x.e.χ x'.b.χ x.e.χ x.b.χ (DerivedArrowOver.id _) ρB
          (by rw [DerivedArrowOver.ce_id_eq_id, DerivedArrowOver.ce_id_eq_id, Category.comp_id, Category.id_comp]) aB5,
        reassoc_of% o0]
    have := congrArg DerivedArrowOver.ce this
    simpa only [DerivedArrowOver.comp_ce, Category.assoc] using this
  have s2 : rω.ce ≫ x'.π₀.ce ≫ (T.tn (DerivedArrowOver.id x'.e.B₀) ι₀B).ce = x.π₀.ce ≫ (T.tn rE (DerivedArrowOver.id x.b.B₀)).ce := by
    have : (rω.comp x'.π₀ (𝟙 S) 0).comp (T.tn (DerivedArrowOver.id x'.e.B₀) ι₀B) (𝟙 S) 0 =
        x.π₀.comp (T.tn rE (DerivedArrowOver.id x.b.B₀)) (𝟙 S) 0 := by
      refine (T.tensor_isCartesian x'.e.χ x.b.χ x'.e.hχ x.b.hχ).cancel ?_
      simp only [DerivedArrowOver.comp_ce, Category.assoc]
      rw [tensor_comp_eq_of_comp_eq T (Category.id_comp s) (Category.comp_id s) (DerivedArrowOver.id _) ι₀B x'.e.χ x.b.χ x'.e.χ x'.b.χ (DerivedArrowOver.id _) ι₁B
          (by rw [DerivedArrowOver.ce_id_eq_id, DerivedArrowOver.ce_id_eq_id, Category.comp_id, Category.id_comp]) hB2,
        reassoc_of% o0', reassoc_of% aω5, w2,
        tensor_comp_eq_of_comp_eq T (Category.id_comp s) (Category.comp_id s) rE (DerivedArrowOver.id _) x'.e.χ x.b.χ x.e.χ x.b.χ ρE (DerivedArrowOver.id _)
          aE5 (by rw [DerivedArrowOver.ce_id_eq_id, DerivedArrowOver.ce_id_eq_id, Category.comp_id, Category.id_comp]),
        reassoc_of% o0]
    have := congrArg DerivedArrowOver.ce this
    simpa only [DerivedArrowOver.comp_ce, Category.assoc] using this
  refine TensorCompatibleRetraction.retr T x.π₀ x'.π₀ κ hκ ι₀E rE ι₀B rB aE6 aB6 ?_ ?_ hd
  · rw [← s1, reassoc_of% kr]
  · rw [← s2, reassoc_of% kr]

end TensorFactorisationDuality
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace DualityUnitCandidate
open TensorFactorisationDuality TensorSquareUnits
variable {Λ : Type} [Field Λ]

theorem via_eq {G' G : SmallScheme₂} {ν : G' ⟶ G} {B K : D Λ G'} {Q : D Λ G} (ε : B ⟶ (derivedEtalePullback Λ ν).obj Q) (β : DerivedArrowOver ν 0 K Q)
    (ρ : DerivedArrowOver (𝟙 G') 0 K ((derivedEtalePullback Λ ν).obj Q)) (h : ρ.ce ≫ (DerivedArrowOver.cartesianArrow ν Q).ce = β.ce) :
    DerivedArrowOver.viaEta ε β = ρ.comp (DerivedArrowOver.ofD₀ ε) (𝟙 G') 0 := by
  have : β = ρ.comp (DerivedArrowOver.cartesianArrow ν Q) ν 0 (Category.id_comp ν) := DerivedArrowOver.eq_of_ce_eq (by rw [DerivedArrowOver.comp_ce, h])
  rw [this, viaEta_comp_cart]

variable (T : DerivedTensorData Λ) {G' G : SmallScheme₂} (ν : G' ⟶ G) {E' B' : D Λ G'} {E Q : D Λ G} (e : DerivedArrowOver ν 0 E' E)
  (ψ : DerivedArrowOver ν 0 B' Q) (ε : B' ⟶ (derivedEtalePullback Λ ν).obj Q)

theorem cand (he : e.IsCartesianOfDegree) (oε : OffDiag (𝟙 G') ε ψ) : ∃ ε₂ : T.ten E' B' ⟶ (derivedEtalePullback Λ ν).obj (T.ten E Q),
    (∀ {B'' : D Λ G'} (β : DerivedArrowOver ν 0 B'' Q), DerivedArrowOver.viaEta ε₂ (T.tn e β) = T.tn (DerivedArrowOver.id E') (DerivedArrowOver.viaEta ε β)) ∧
    OffDiag (𝟙 G') ε₂ (T.tn e ψ) := by
  obtain ⟨ê, hê⟩ := (DerivedArrowOver.cart_isCartesianOfDegree ν E).ex (𝟙 G') 0 e (Category.id_comp ν)
  have cê : ê.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.isCartesianOfDegree_of_ce_comp he (DerivedArrowOver.cart_isCartesianOfDegree ν E) hê
  obtain ⟨ê', hê', hê''⟩ := EtaleTraceDegreeUnit.exists_inverse_of_isCartesian_id cê
  have c₂ := T.tensor_isCartesian (DerivedArrowOver.cartesianArrow ν E) (DerivedArrowOver.cartesianArrow ν Q) (DerivedArrowOver.cart_isCartesianOfDegree ν E) (DerivedArrowOver.cart_isCartesianOfDegree ν Q)
  obtain ⟨θ, hθ⟩ := c₂.ex (𝟙 G') 0 (DerivedArrowOver.cartesianArrow ν (T.ten E Q)) (Category.id_comp ν)
  obtain ⟨ε₂, hε₂⟩ := tr_ofD₀_surj (θ.comp (T.tn ê' (DerivedArrowOver.ofD₀ ε)) (𝟙 G') 0)
  refine ⟨ε₂, fun {B''} β => ?_, ?_⟩
  swap
  · intro T' a b w hx
    have H2 := tr_offExpr ε₂ w ((DerivedArrowOver.cartesianArrow b (T.ten E' B')).comp (T.tn e ψ) (b ≫ ν) 0)
    have HZ := mk_derivedPullbackCompIso_comp_cart w ((DerivedArrowOver.cartesianArrow b (T.ten E' B')).comp (T.tn e ψ) (b ≫ ν) 0)
    set Z := (DerivedArrowOver.mk ((derivedPullbackCompIso Λ a ν (b ≫ ν) w).hom.app (T.ten E Q) ≫
      ((DerivedArrowOver.cartesianArrow b (T.ten E' B')).comp (T.tn e ψ) (b ≫ ν) 0).hom) : DerivedArrowOver a 0 _ ((derivedEtalePullback Λ ν).obj (T.ten E Q))) with hZ
    have HZ' := congrArg DerivedArrowOver.ce HZ
    rw [DerivedArrowOver.comp_ce, DerivedArrowOver.comp_ce] at HZ'
    obtain ⟨zE, hzE⟩ := (DerivedArrowOver.cart_isCartesianOfDegree ν E).ex a 0 ((DerivedArrowOver.cartesianArrow b E').comp e (b ≫ ν) 0) w
    obtain ⟨zB, hzB⟩ := (DerivedArrowOver.cart_isCartesianOfDegree ν Q).ex a 0 ((DerivedArrowOver.cartesianArrow b B').comp ψ (b ≫ ν) 0) w
    rw [DerivedArrowOver.comp_ce] at hzE hzB
    have zB0 : zB.comp (DerivedArrowOver.ofD₀ ε) a 0 = 0 := by
      refine comp_unit_eq_zero_of_offDiagonal oε w rfl (fun t => by simpa only [Category.comp_id] using hx t) (DerivedArrowOver.cartesianArrow b B') zB ?_
      exact DerivedArrowOver.eq_of_ce_eq (by rw [DerivedArrowOver.comp_ce, DerivedArrowOver.comp_ce, hzB])
    obtain ⟨γ, hγ⟩ := (T.tensor_isCartesian (DerivedArrowOver.cartesianArrow b E') (DerivedArrowOver.cartesianArrow b B') (DerivedArrowOver.cart_isCartesianOfDegree b E') (DerivedArrowOver.cart_isCartesianOfDegree b B')).ex
      (𝟙 T') 0 (DerivedArrowOver.cartesianArrow b (T.ten E' B')) (Category.id_comp b)
    have e2 : Z.comp θ a 0 = γ.comp (T.tn zE zB) a 0 := by
      refine c₂.cancel ?_
      rw [DerivedArrowOver.comp_ce, DerivedArrowOver.comp_ce, Category.assoc, Category.assoc, hθ, HZ', tn_ce_comp_tn_ce T w hzE hzB,
        ← tn_ce_comp_tn_ce T rfl (a := DerivedArrowOver.cartesianArrow b E') (b := DerivedArrowOver.cartesianArrow b B') (c := e) (d := ψ) rfl rfl, reassoc_of% hγ]
    have e3 : Z.comp (DerivedArrowOver.ofD₀ ε₂) a 0 = γ.comp (T.tn (zE.comp ê' a 0) (zB.comp (DerivedArrowOver.ofD₀ ε) a 0)) a 0 := by
      have e2' := congrArg DerivedArrowOver.ce e2
      rw [DerivedArrowOver.comp_ce, DerivedArrowOver.comp_ce] at e2'
      refine DerivedArrowOver.eq_of_ce_eq ?_
      rw [DerivedArrowOver.comp_ce, DerivedArrowOver.comp_ce, hε₂, DerivedArrowOver.comp_ce, ← Category.assoc, e2', Category.assoc,
        TensorCompatibleRetraction.tensor_comp_tensor₂ T (Category.comp_id a) (add_zero 0)]
    rw [zB0, map_zero, DerivedArrowOver.comp_zero] at e3
    have : DerivedArrowOver.mk ((derivedEtalePullback Λ a).map ε₂ ≫ (derivedPullbackCompIso Λ a ν (b ≫ ν) w).hom.app (T.ten E Q) ≫
        ((DerivedArrowOver.cartesianArrow b (T.ten E' B')).comp (T.tn e ψ) (b ≫ ν) 0).hom) = 0 := by rw [H2, e3]
    exact this
  obtain ⟨ρ, hρ⟩ := (DerivedArrowOver.cart_isCartesianOfDegree ν Q).ex (𝟙 G') 0 β (Category.id_comp ν)
  obtain ⟨ρ₂, hρ₂⟩ := (DerivedArrowOver.cart_isCartesianOfDegree ν (T.ten E Q)).ex (𝟙 G') 0 (T.tn e β) (Category.id_comp ν)
  rw [via_eq ε β ρ hρ, via_eq ε₂ (T.tn e β) ρ₂ hρ₂, hε₂]
  have e1 : ρ₂.comp θ (𝟙 G') 0 = T.tn ê ρ := by
    refine c₂.cancel ?_
    rw [DerivedArrowOver.comp_ce, Category.assoc, hθ, hρ₂, tn_ce_comp_tn_ce T (Category.id_comp ν) hê hρ]
  have e1' := congrArg DerivedArrowOver.ce e1
  rw [DerivedArrowOver.comp_ce] at e1'
  refine DerivedArrowOver.eq_of_ce_eq ?_
  rw [DerivedArrowOver.comp_ce, DerivedArrowOver.comp_ce, ← Category.assoc, e1', tn_ce_comp_tn_ce T (Category.id_comp (𝟙 G'))
    (a' := DerivedArrowOver.id E') (b' := ρ.comp (DerivedArrowOver.ofD₀ ε) (𝟙 G') 0) (by rw [hê'', DerivedArrowOver.ce_id_eq_id]) (by rw [DerivedArrowOver.comp_ce])]

end DualityUnitCandidate
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace TensorUnitInjectivity
open TensorFactorisationDuality TensorSquareUnits
variable {Λ : Type} [Field Λ]

theorem tu (T : DerivedTensorData Λ) {G' G : SmallScheme₂} (ν : G' ⟶ G) [IsFinite ν] [Etale ν] {E' B' : D Λ G'} {E Q : D Λ G}
    (e : DerivedArrowOver ν 0 E' E) (he : e.IsCartesianOfDegree) (ψ : DerivedArrowOver ν 0 B' Q) (hψ : ψ.IsPush) (ε : B' ⟶ (derivedEtalePullback Λ ν).obj Q)
    (dε : DerivedArrowOver.viaEta ε ψ = DerivedArrowOver.id B') (oε : OffDiag (𝟙 G') ε ψ) (hB : Bdd (T.ten E' B'))
    (ε₂ : T.ten E' B' ⟶ (derivedEtalePullback Λ ν).obj (T.ten E Q)) (d₂ : DerivedArrowOver.viaEta ε₂ (T.tn e ψ) = DerivedArrowOver.id _)
    (o₂ : OffDiag (𝟙 G') ε₂ (T.tn e ψ)) {B'' : D Λ G'} (β : DerivedArrowOver ν 0 B'' Q) :
    DerivedArrowOver.viaEta ε₂ (T.tn e β) = T.tn (DerivedArrowOver.id E') (DerivedArrowOver.viaEta ε β) := by
  obtain ⟨ε₃, h3, o3⟩ := DualityUnitCandidate.cand T ν e ψ ε he oε
  have d3 : DerivedArrowOver.viaEta ε₃ (T.tn e ψ) = DerivedArrowOver.id _ := by rw [h3, dε, T.tensorArrow_id]
  have := tr_eta_unique hB (T.fin ν e ψ he hψ) d₂ d3 o₂ o3
  subst this
  exact h3 β

theorem inj {G' G : SmallScheme₂} {ν : G' ⟶ G} {K' : D Λ G'} {L M : D Λ G} (η : K' ⟶ (derivedEtalePullback Λ ν).obj L) (hη : IsEtaleShriek η)
    {α α' : DerivedArrowOver (𝟙 G) 0 M L}
    (h : DerivedArrowOver.viaEta η ((DerivedArrowOver.cartesianArrow ν M).comp α ν 0) = DerivedArrowOver.viaEta η ((DerivedArrowOver.cartesianArrow ν M).comp α' ν 0)) : α = α' := by
  obtain ⟨a, rfl⟩ := (DerivedArrowOver.ofDEquiv M L 0).surjective α
  obtain ⟨a', rfl⟩ := (DerivedArrowOver.ofDEquiv M L 0).surjective α'
  congr 1
  refine (hη 0 M).1 ?_
  have ea : (DerivedArrowOver.ofDEquiv M L 0) a = DerivedArrowOver.ofD a := rfl
  have ea' : (DerivedArrowOver.ofDEquiv M L 0) a' = DerivedArrowOver.ofD a' := rfl
  rw [ea, ea'] at h
  unfold DerivedArrowOver.viaEta at h
  rw [DerivedArrowOver.comp_ofD_hom, DerivedArrowOver.comp_ofD_hom] at h
  have h' := ofD_injective₂ h
  have c0 : (DerivedArrowOver.cartesianArrow ν M).hom = ShiftedHom.mk₀ 0 rfl (𝟙 _) := rfl
  rw [c0, ShiftedHom.comp_mk₀_id, ShiftedHom.comp_mk₀_id] at h'
  exact h'

end TensorUnitInjectivity
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace BoundedTensorCounit
open TensorFactorisationDuality TensorSquareUnits
variable {Λ : Type} [Field Λ]

theorem boundedBelow_tensor (T : DerivedTensorData Λ) {X : SmallScheme₂} {K L : D Λ X} (hK : Bdd K) (hL : Bdd L) : Bdd (T.ten K L) := by
  obtain ⟨a, ha⟩ := hK
  obtain ⟨b, hb⟩ := hL
  exact ⟨a + b, T.ge K L a b ha hb⟩

theorem counit (T : DerivedTensorData Λ) {G' G : SmallScheme₂} (ν : G' ⟶ G) [IsFinite ν] [Etale ν] {P : D Λ G}
    (φ : DerivedArrowOver ν 0 (done Λ G') P) (hφ : φ.IsPush) (εP : done Λ G' ⟶ (derivedEtalePullback Λ ν).obj P)
    (dP : DerivedArrowOver.viaEta εP φ = DerivedArrowOver.id _) (oP : OffDiag (𝟙 G') εP φ) (τ : DerivedArrowOver (𝟙 G) 0 (done Λ G) P)
    (hτ : DerivedArrowOver.viaEta εP ((DerivedArrowOver.u ν).comp τ ν 0) = DerivedArrowOver.id _) (hΛ : Bdd (done Λ G'))
    {K' : D Λ G'} {K : D Λ G} (k : DerivedArrowOver ν 0 K' K) (hk : k.IsCartesianOfDegree) (hK : Bdd K')
    (εK : K' ⟶ (derivedEtalePullback Λ ν).obj (T.ten K P)) (dK : DerivedArrowOver.viaEta εK ((T.un K').comp (T.tn k φ) ν 0) = DerivedArrowOver.id _)
    (oK : OffDiag (𝟙 G') εK ((T.un K').comp (T.tn k φ) ν 0)) :
    DerivedArrowOver.viaEta εK (k.comp ((T.un K).comp (T.tn (DerivedArrowOver.id K) τ) (𝟙 G) 0) ν 0) = DerivedArrowOver.id K' := by
  have pK : ((T.un K').comp (T.tn k φ) ν 0).IsPush :=
    DerivedArrowOver.IsPush.comp ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (T.unitor_isCartesian K')) (T.fin ν k φ hk hφ) (Category.id_comp ν) (zero_add 0)
  have hB1 : Bdd (T.ten K' (done Λ G')) := boundedBelow_tensor T hK hΛ
  obtain ⟨ε₁, -, d₁, o₁⟩ := isEtaleShriek_finite_etale0 (T.fin ν k φ hk hφ) hB1
  have N := tr_eta_nat (j := 𝟙 G') (Category.id_comp ν) hK (e₁ := DerivedArrowOver.id _) (e₂ := DerivedArrowOver.id K') (DerivedArrowOver.id_isCartesianOfDegree K') pK
    (η₁ := ε₁) (η₂ := εK) (by rw [DerivedArrowOver.id_comp]; exact d₁) (by rw [DerivedArrowOver.id_comp]; exact dK) o₁ oK
    (T.un K') (T.un K') (DerivedArrowOver.id _) (by rw [DerivedArrowOver.id_comp, DerivedArrowOver.comp_id]) (by rw [DerivedArrowOver.comp_id])
    (k.comp ((T.un K).comp (T.tn (DerivedArrowOver.id K) τ) (𝟙 G) 0) ν 0) (m := 0) (n := 0)
  have e1 : k.comp ((T.un K).comp (T.tn (DerivedArrowOver.id K) τ) (𝟙 G) 0) ν 0 =
      (T.un K').comp (T.tn k ((DerivedArrowOver.u ν).comp τ ν 0)) ν 0 := by
    refine DerivedArrowOver.eq_of_ce_eq ?_
    have := congrArg DerivedArrowOver.ce (T.unitMapNaturality k)
    rw [DerivedArrowOver.comp_ce, DerivedArrowOver.comp_ce] at this
    rw [DerivedArrowOver.comp_ce, DerivedArrowOver.comp_ce, DerivedArrowOver.comp_ce, ← Category.assoc, ← this, Category.assoc,
      TensorCompatibleRetraction.tensor_comp_tensor₂ T (Category.comp_id ν) (add_zero 0), DerivedArrowOver.comp_id]
  have e2 : DerivedArrowOver.viaEta ε₁ ((T.un K').comp (T.tn k ((DerivedArrowOver.u ν).comp τ ν 0)) ν 0) = T.un K' := by
    rw [tr_viaEta_comp ε₁ (T.un K') _ (zero_add 0),
      TensorUnitInjectivity.tu T ν k hk φ hφ εP dP oP hB1 ε₁ d₁ o₁, hτ, T.tensorArrow_id, DerivedArrowOver.comp_id]
  change DerivedArrowOver.viaEta ε₁ ((k.comp ((T.un K).comp (T.tn (DerivedArrowOver.id K) τ) (𝟙 G) 0) ν 0).comp (DerivedArrowOver.id _) ν 0) =
    (DerivedArrowOver.viaEta εK (k.comp ((T.un K).comp (T.tn (DerivedArrowOver.id K) τ) (𝟙 G) 0) ν 0)).comp (T.un K') (𝟙 G') 0 at N
  rw [DerivedArrowOver.comp_id, e1, e2] at N
  have N' := congrArg DerivedArrowOver.ce N
  rw [DerivedArrowOver.comp_ce] at N'
  refine (T.unitor_isCartesian K').cancel ?_
  rw [e1, ← N', DerivedArrowOver.ce_id_eq_id, Category.id_comp]

end BoundedTensorCounit
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace TraceProjectionFormulaFirst
open TensorFactorisationDuality TensorSquareUnits
variable {Λ : Type} [Field Λ]

theorem pf1 (T : DerivedTensorData Λ) {G' G : SmallScheme₂} (ν : G' ⟶ G) [IsFinite ν] [Etale ν] {ω E B : D Λ G} {ω' E' B' : D Λ G'}
    (π : DerivedArrowOver (𝟙 G) 0 ω (T.ten E B)) (π' : DerivedArrowOver (𝟙 G') 0 ω' (T.ten E' B')) (w : DerivedArrowOver ν 0 ω' ω) (e : DerivedArrowOver ν 0 E' E)
    (b : DerivedArrowOver ν 0 B' B) (hw : w.IsCartesianOfDegree) (he : e.IsCartesianOfDegree) (hov : T.PairingLiesOver π' π w e b) {Qω QE QB : D Λ G}
    (ψω : DerivedArrowOver ν 0 ω' Qω) (pω : ψω.IsPush) (εω : ω' ⟶ (derivedEtalePullback Λ ν).obj Qω) (dω : DerivedArrowOver.viaEta εω ψω = DerivedArrowOver.id _)
    (oω : OffDiag (𝟙 G') εω ψω) (tω : DerivedArrowOver (𝟙 G) 0 ω Qω) (cω : DerivedArrowOver.viaEta εω (w.comp tω ν 0) = DerivedArrowOver.id _)
    (ψB : DerivedArrowOver ν 0 B' QB) (pB : ψB.IsPush) (εB : B' ⟶ (derivedEtalePullback Λ ν).obj QB) (dB : DerivedArrowOver.viaEta εB ψB = DerivedArrowOver.id _)
    (oB : OffDiag (𝟙 G') εB ψB) (tB : DerivedArrowOver (𝟙 G) 0 B QB) (cB : DerivedArrowOver.viaEta εB (b.comp tB ν 0) = DerivedArrowOver.id _)
    (ψE : DerivedArrowOver ν 0 E' QE) (uE : DerivedArrowOver (𝟙 G) 0 QE E) (huE : ψE.ce ≫ uE.ce = e.ce)
    (Pp : DerivedArrowOver (𝟙 G) 0 Qω (T.ten QE QB)) (hPp : ψω.ce ≫ Pp.ce = π'.ce ≫ (T.tn ψE ψB).ce)
    (hB2 : Bdd (T.ten E' B')) (hω' : Bdd ω') :
    tω.ce ≫ Pp.ce ≫ (T.tn uE (DerivedArrowOver.id QB)).ce = π.ce ≫ (T.tn (DerivedArrowOver.id E) tB).ce := by
  obtain ⟨ε₂, i₂, d₂, o₂⟩ := isEtaleShriek_finite_etale0 (T.fin ν e ψB he pB) hB2
  set χ := Pp.comp (T.tn uE (DerivedArrowOver.id QB)) (𝟙 G) 0 with hχd
  have hχ : ψω.comp χ ν 0 = π'.comp (T.tn e ψB) ν 0 := by
    refine DerivedArrowOver.eq_of_ce_eq ?_
    rw [DerivedArrowOver.comp_ce, DerivedArrowOver.comp_ce, reassoc_of% hPp,
      tn_ce_comp_tn_ce T (Category.comp_id ν) huE (by rw [DerivedArrowOver.ce_id_eq_id, Category.comp_id]), DerivedArrowOver.comp_ce]
  obtain ⟨ŵ, hŵ⟩ := (DerivedArrowOver.cart_isCartesianOfDegree ν ω).ex (𝟙 G') 0 w (Category.id_comp ν)
  have cŵ : ŵ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.isCartesianOfDegree_of_ce_comp hw (DerivedArrowOver.cart_isCartesianOfDegree ν ω) hŵ
  obtain ⟨ŵ', hŵ', -⟩ := EtaleTraceDegreeUnit.exists_inverse_of_isCartesian_id cŵ
  have key : ∀ α : DerivedArrowOver (𝟙 G) 0 ω (T.ten E QB), DerivedArrowOver.viaEta ε₂ (w.comp α ν 0) =
      ŵ.comp (DerivedArrowOver.viaEta ε₂ ((DerivedArrowOver.cartesianArrow ν ω).comp α ν 0)) (𝟙 G') 0 := fun α => by
    have : w.comp α ν 0 = ŵ.comp ((DerivedArrowOver.cartesianArrow ν ω).comp α ν 0) ν 0 :=
      DerivedArrowOver.eq_of_ce_eq (by rw [DerivedArrowOver.comp_ce, DerivedArrowOver.comp_ce, DerivedArrowOver.comp_ce, ← Category.assoc, hŵ])
    rw [this, tr_viaEta_comp ε₂ ŵ _ (zero_add 0)]
  suffices H : tω.comp χ (𝟙 G) 0 = π.comp (T.tn (DerivedArrowOver.id E) tB) (𝟙 G) 0 by
    have := congrArg DerivedArrowOver.ce H
    rw [hχd] at this
    simpa only [DerivedArrowOver.comp_ce] using this
  refine TensorUnitInjectivity.inj ε₂ i₂ ?_
  have L : DerivedArrowOver.viaEta ε₂ (w.comp (tω.comp χ (𝟙 G) 0) ν 0) = π' := by
    have N := tr_eta_nat (j := 𝟙 G') (Category.id_comp ν) hω' (e₁ := DerivedArrowOver.id _) (e₂ := DerivedArrowOver.id ω') (DerivedArrowOver.id_isCartesianOfDegree ω') pω
      (η₁ := ε₂) (η₂ := εω) (by rw [DerivedArrowOver.id_comp]; exact d₂) (by rw [DerivedArrowOver.id_comp]; exact dω) o₂ oω
      π' π' χ (by rw [DerivedArrowOver.id_comp, DerivedArrowOver.comp_id]) hχ (w.comp tω ν 0) (m := 0) (n := 0)
    change DerivedArrowOver.viaEta ε₂ ((w.comp tω ν 0).comp χ ν 0) = (DerivedArrowOver.viaEta εω (w.comp tω ν 0)).comp π' (𝟙 G') 0 at N
    rw [cω, DerivedArrowOver.id_comp] at N
    rw [← N]
    congr 1
    exact DerivedArrowOver.eq_of_ce_eq (by simp only [DerivedArrowOver.comp_ce, Category.assoc])
  have R : DerivedArrowOver.viaEta ε₂ (w.comp (π.comp (T.tn (DerivedArrowOver.id E) tB) (𝟙 G) 0) ν 0) = π' := by
    have e1 : w.comp (π.comp (T.tn (DerivedArrowOver.id E) tB) (𝟙 G) 0) ν 0 = π'.comp (T.tn e (b.comp tB ν 0)) ν 0 := by
      have hov' := ce_comp_tn_of_ov T hov
      refine DerivedArrowOver.eq_of_ce_eq ?_
      rw [DerivedArrowOver.comp_ce, DerivedArrowOver.comp_ce, DerivedArrowOver.comp_ce, ← Category.assoc, ← hov', Category.assoc,
        TensorCompatibleRetraction.tensor_comp_tensor₂ T (Category.comp_id ν) (add_zero 0), DerivedArrowOver.comp_id]
    rw [e1, tr_viaEta_comp ε₂ π' _ (zero_add 0), TensorUnitInjectivity.tu T ν e he ψB pB εB dB oB hB2 ε₂ d₂ o₂, cB, T.tensorArrow_id,
      DerivedArrowOver.comp_id]
  have := L.trans R.symm
  rw [key, key] at this
  have this' := congrArg DerivedArrowOver.ce this
  rw [DerivedArrowOver.comp_ce, DerivedArrowOver.comp_ce] at this'
  have : ŵ'.ce ≫ ŵ.ce ≫ (DerivedArrowOver.viaEta ε₂ ((DerivedArrowOver.cartesianArrow ν ω).comp (tω.comp χ (𝟙 G) 0) ν 0)).ce =
      ŵ'.ce ≫ ŵ.ce ≫ (DerivedArrowOver.viaEta ε₂ ((DerivedArrowOver.cartesianArrow ν ω).comp (π.comp (T.tn (DerivedArrowOver.id E) tB) (𝟙 G) 0) ν 0)).ce := by
    rw [this']
  rw [reassoc_of% hŵ', reassoc_of% hŵ'] at this
  exact DerivedArrowOver.eq_of_ce_eq this

end TraceProjectionFormulaFirst
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace TraceProjectionFormulaSecond
open TensorFactorisationDuality TensorSquareUnits
variable {Λ : Type} [Field Λ]

theorem sw_ce_naturality (T : DerivedTensorData Λ) {X : SmallScheme₂} {K K' L L' : D Λ X} (a : DerivedArrowOver (𝟙 X) 0 K L) (b : DerivedArrowOver (𝟙 X) 0 K' L') :
    (T.sw K K').ce ≫ (T.tn b a).ce = (T.tn a b).ce ≫ (T.sw L L').ce := by
  have := congrArg DerivedArrowOver.ce (T.tensorSwapNaturality a b)
  rwa [DerivedArrowOver.comp_ce, DerivedArrowOver.comp_ce] at this

theorem sw_ce_comp_sw_ce (T : DerivedTensorData Λ) {X : SmallScheme₂} (K K' : D Λ X) : (T.sw K K').ce ≫ (T.sw K' K).ce = 𝟙 _ := by
  have := congrArg DerivedArrowOver.ce (T.tensorSwapTensorSwap K K')
  rwa [DerivedArrowOver.comp_ce, DerivedArrowOver.ce_id_eq_id] at this

theorem pf2 (T : DerivedTensorData Λ) {G' G : SmallScheme₂} (ν : G' ⟶ G) [IsFinite ν] [Etale ν] {ω E B : D Λ G} {ω' E' B' : D Λ G'}
    (π : DerivedArrowOver (𝟙 G) 0 ω (T.ten E B)) (π' : DerivedArrowOver (𝟙 G') 0 ω' (T.ten E' B')) (w : DerivedArrowOver ν 0 ω' ω) (e : DerivedArrowOver ν 0 E' E)
    (b : DerivedArrowOver ν 0 B' B) (hw : w.IsCartesianOfDegree) (hb : b.IsCartesianOfDegree) (hov : T.PairingLiesOver π' π w e b) {Qω QE QB : D Λ G}
    (ψω : DerivedArrowOver ν 0 ω' Qω) (pω : ψω.IsPush) (εω : ω' ⟶ (derivedEtalePullback Λ ν).obj Qω) (dω : DerivedArrowOver.viaEta εω ψω = DerivedArrowOver.id _)
    (oω : OffDiag (𝟙 G') εω ψω) (tω : DerivedArrowOver (𝟙 G) 0 ω Qω) (cω : DerivedArrowOver.viaEta εω (w.comp tω ν 0) = DerivedArrowOver.id _)
    (ψE : DerivedArrowOver ν 0 E' QE) (pE : ψE.IsPush) (εE : E' ⟶ (derivedEtalePullback Λ ν).obj QE) (dE : DerivedArrowOver.viaEta εE ψE = DerivedArrowOver.id _)
    (oE : OffDiag (𝟙 G') εE ψE) (tE : DerivedArrowOver (𝟙 G) 0 E QE) (cE : DerivedArrowOver.viaEta εE (e.comp tE ν 0) = DerivedArrowOver.id _)
    (ψB : DerivedArrowOver ν 0 B' QB) (uB : DerivedArrowOver (𝟙 G) 0 QB B) (huB : ψB.ce ≫ uB.ce = b.ce)
    (Pp : DerivedArrowOver (𝟙 G) 0 Qω (T.ten QE QB)) (hPp : ψω.ce ≫ Pp.ce = π'.ce ≫ (T.tn ψE ψB).ce)
    (hB2 : Bdd (T.ten B' E')) (hω' : Bdd ω') :
    tω.ce ≫ Pp.ce ≫ (T.tn (DerivedArrowOver.id QE) uB).ce = π.ce ≫ (T.tn tE (DerivedArrowOver.id B)).ce := by
  have hov' : T.PairingLiesOver (T.flip π') (T.flip π) w b e := ((fm1 T).over_flip π' π w e b).1 hov
  have hPf : ψω.ce ≫ (Pp.comp (T.sw QE QB) (𝟙 G) 0).ce = (T.flip π').ce ≫ (T.tn ψB ψE).ce := by
    unfold TD₀.flip
    have := congrArg DerivedArrowOver.ce (T.tensorSwapNaturality ψE ψB)
    rw [DerivedArrowOver.comp_ce, DerivedArrowOver.comp_ce] at this
    rw [DerivedArrowOver.comp_ce, DerivedArrowOver.comp_ce, reassoc_of% hPp, Category.assoc, this]
  have H := TraceProjectionFormulaFirst.pf1 T ν (T.flip π) (T.flip π') w b e hw hb hov' ψω pω εω dω oω tω cω ψE pE εE dE oE tE cE
    ψB uB huB (Pp.comp (T.sw QE QB) (𝟙 G) 0) hPf hB2 hω'
  unfold TD₀.flip at H
  rw [DerivedArrowOver.comp_ce, DerivedArrowOver.comp_ce, Category.assoc, Category.assoc, sw_ce_naturality T (DerivedArrowOver.id QE) uB, sw_ce_naturality T tE (DerivedArrowOver.id B)] at H
  have H' : (tω.ce ≫ Pp.ce ≫ (T.tn (DerivedArrowOver.id QE) uB).ce) ≫ (T.sw QE B).ce ≫ (T.sw B QE).ce =
      (π.ce ≫ (T.tn tE (DerivedArrowOver.id B)).ce) ≫ (T.sw QE B).ce ≫ (T.sw B QE).ce := by
    simp only [Category.assoc]
    rw [reassoc_of% H]
  rwa [sw_ce_comp_sw_ce, Category.comp_id, Category.comp_id] at H'

end TraceProjectionFormulaSecond
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace DualityFromProjectionFormulas
open TensorFactorisationDuality TensorSquareUnits
variable {Λ : Type} [Field Λ]

theorem id_ce_comp_id_ce {X : SmallScheme₂} {K : D Λ X} : (DerivedArrowOver.id K).ce ≫ (DerivedArrowOver.id K).ce = (DerivedArrowOver.id K).ce := by
  rw [DerivedArrowOver.ce_id_eq_id, Category.comp_id]

theorem dual_of_isCartesian_comps (T : DerivedTensorData Λ) {G' G W S : SmallScheme₂} (ν : G' ⟶ G) (g : G ⟶ W) (s : S ⟶ W) {ω E B : D Λ G}
    {ω' E' B' : D Λ G'} (π : DerivedArrowOver (𝟙 G) 0 ω (T.ten E B)) (π' : DerivedArrowOver (𝟙 G') 0 ω' (T.ten E' B'))
    (w : DerivedArrowOver ν 0 ω' ω) (e : DerivedArrowOver ν 0 E' E) (b : DerivedArrowOver ν 0 B' B) (hov : T.PairingLiesOver π' π w e b) (x' : NP T (ν ≫ g) s π')
    (x : NP T g s π) (κ : DerivedArrowOver (𝟙 S) 0 x'.o.B₀ x.o.B₀) (hc : NearbyCyclesData.Can Λ x'.o x.o w κ) (hκ : κ.IsCartesianOfDegree)
    (hd : T.IsDual x'.π₀) {Qω QE QB : D Λ G} (ψω : DerivedArrowOver ν 0 ω' Qω) (ψE : DerivedArrowOver ν 0 E' QE) (ψB : DerivedArrowOver ν 0 B' QB)
    (tω : DerivedArrowOver (𝟙 G) 0 ω Qω) (tE : DerivedArrowOver (𝟙 G) 0 E QE) (tB : DerivedArrowOver (𝟙 G) 0 B QB)
    (ηω : DerivedArrowOver (𝟙 G) 0 Qω ω) (ηE : DerivedArrowOver (𝟙 G) 0 QE E) (ηB : DerivedArrowOver (𝟙 G) 0 QB B)
    (pω : ψω.IsPush) (pE : ψE.IsPush) (pB : ψB.IsPush)
    (uω : ψω.ce ≫ ηω.ce = w.ce) (uE : ψE.ce ≫ ηE.ce = e.ce) (uB : ψB.ce ≫ ηB.ce = b.ce)
    (vω : (tω.comp ηω (𝟙 G) 0).IsCartesianOfDegree) (vE : (tE.comp ηE (𝟙 G) 0).IsCartesianOfDegree) (vB : (tB.comp ηB (𝟙 G) 0).IsCartesianOfDegree)
    (Pp : DerivedArrowOver (𝟙 G) 0 Qω (T.ten QE QB)) (hPp : ψω.ce ≫ Pp.ce = π'.ce ≫ (T.tn ψE ψB).ce)
    (pf1 : tω.ce ≫ Pp.ce ≫ (T.tn ηE (DerivedArrowOver.id QB)).ce = π.ce ≫ (T.tn (DerivedArrowOver.id E) tB).ce)
    (pf2 : tω.ce ≫ Pp.ce ≫ (T.tn (DerivedArrowOver.id QE) ηB).ce = π.ce ≫ (T.tn tE (DerivedArrowOver.id B)).ce) :
    T.IsDual x.π₀ := by
  obtain ⟨dω, hω1, hω2⟩ := EtaleTraceDegreeUnit.exists_inverse_of_isCartesian_id vω
  obtain ⟨dE, hE1, hE2⟩ := EtaleTraceDegreeUnit.exists_inverse_of_isCartesian_id vE
  obtain ⟨dB, hB1, hB2⟩ := EtaleTraceDegreeUnit.exists_inverse_of_isCartesian_id vB
  rw [DerivedArrowOver.comp_ce] at hω1 hω2 hE1 hE2 hB1 hB2
  have hov' := ce_comp_tn_of_ov T hov
  have X : Pp.ce ≫ (T.tn ηE ηB).ce = ηω.ce ≫ π.ce := by
    have : Pp.comp (T.tn ηE ηB) (𝟙 G) 0 = ηω.comp π (𝟙 G) 0 := by
      refine pω.cancel ?_
      rw [DerivedArrowOver.comp_ce, DerivedArrowOver.comp_ce, reassoc_of% hPp, tn_ce_comp_tn_ce T (Category.comp_id ν) uE uB, hov', reassoc_of% uω]
    have := congrArg DerivedArrowOver.ce this
    rwa [DerivedArrowOver.comp_ce, DerivedArrowOver.comp_ce] at this
  have RB : π.ce ≫ (T.tn (DerivedArrowOver.id E) (tB.comp ηB (𝟙 G) 0)).ce = (tω.comp ηω (𝟙 G) 0).ce ≫ π.ce := by
    rw [← tn_ce_comp_tn_ce T (Category.comp_id (𝟙 G)) id_ce_comp_id_ce (DerivedArrowOver.comp_ce _ _ _ _).symm, ← reassoc_of% pf1,
      tn_ce_comp_tn_ce T (Category.comp_id (𝟙 G)) (by rw [DerivedArrowOver.ce_id_eq_id, Category.comp_id]) (by rw [DerivedArrowOver.ce_id_eq_id, Category.id_comp])
        (a' := ηE) (b' := ηB), X, DerivedArrowOver.comp_ce, Category.assoc]
  have RE : π.ce ≫ (T.tn (tE.comp ηE (𝟙 G) 0) (DerivedArrowOver.id B)).ce = (tω.comp ηω (𝟙 G) 0).ce ≫ π.ce := by
    rw [← tn_ce_comp_tn_ce T (Category.comp_id (𝟙 G)) (DerivedArrowOver.comp_ce _ _ _ _).symm id_ce_comp_id_ce, ← reassoc_of% pf2,
      tn_ce_comp_tn_ce T (Category.comp_id (𝟙 G)) (by rw [DerivedArrowOver.ce_id_eq_id, Category.id_comp]) (by rw [DerivedArrowOver.ce_id_eq_id, Category.comp_id])
        (a' := ηE) (b' := ηB), X, DerivedArrowOver.comp_ce, Category.assoc]
  have iB : (T.tn (DerivedArrowOver.id E) (tB.comp ηB (𝟙 G) 0)).ce ≫ (T.tn (DerivedArrowOver.id E) dB).ce = 𝟙 _ := by
    rw [tn_ce_comp_tn_ce T (Category.comp_id (𝟙 G)) id_ce_comp_id_ce (b' := DerivedArrowOver.id B) (by rw [DerivedArrowOver.comp_ce, hB2, DerivedArrowOver.ce_id_eq_id]), T.tensorArrow_id, DerivedArrowOver.ce_id_eq_id]
  have iE : (T.tn (tE.comp ηE (𝟙 G) 0) (DerivedArrowOver.id B)).ce ≫ (T.tn dE (DerivedArrowOver.id B)).ce = 𝟙 _ := by
    rw [tn_ce_comp_tn_ce T (Category.comp_id (𝟙 G)) (a' := DerivedArrowOver.id E) (by rw [DerivedArrowOver.comp_ce, hE2, DerivedArrowOver.ce_id_eq_id]) id_ce_comp_id_ce, T.tensorArrow_id, DerivedArrowOver.ce_id_eq_id]
  have SB : dω.ce ≫ π.ce = π.ce ≫ (T.tn (DerivedArrowOver.id E) dB).ce := by
    calc dω.ce ≫ π.ce = dω.ce ≫ π.ce ≫ (T.tn (DerivedArrowOver.id E) (tB.comp ηB (𝟙 G) 0)).ce ≫ (T.tn (DerivedArrowOver.id E) dB).ce := by
          rw [iB, Category.comp_id]
      _ = π.ce ≫ (T.tn (DerivedArrowOver.id E) dB).ce := by rw [reassoc_of% RB, DerivedArrowOver.comp_ce, Category.assoc, reassoc_of% hω1]
  have SE : dω.ce ≫ π.ce = π.ce ≫ (T.tn dE (DerivedArrowOver.id B)).ce := by
    calc dω.ce ≫ π.ce = dω.ce ≫ π.ce ≫ (T.tn (tE.comp ηE (𝟙 G) 0) (DerivedArrowOver.id B)).ce ≫ (T.tn dE (DerivedArrowOver.id B)).ce := by
          rw [iE, Category.comp_id]
      _ = π.ce ≫ (T.tn dE (DerivedArrowOver.id B)).ce := by rw [reassoc_of% RE, DerivedArrowOver.comp_ce, Category.assoc, reassoc_of% hω1]
  refine dual_of T ν g s π π' w e b x' x κ hc hκ hd ψω ψE ψB (dω.comp tω (𝟙 G) 0) (dE.comp tE (𝟙 G) 0)
    (dB.comp tB (𝟙 G) 0) ηω ηE ηB pω pE pB uω uE uB ?_ ?_ ?_ Pp hPp ?_ ?_
  · rw [DerivedArrowOver.comp_ce, Category.assoc, hω1]
  · rw [DerivedArrowOver.comp_ce, Category.assoc, hE1]
  · rw [DerivedArrowOver.comp_ce, Category.assoc, hB1]
  · rw [DerivedArrowOver.comp_ce, Category.assoc, pf1, reassoc_of% SB,
      tn_ce_comp_tn_ce T (Category.comp_id (𝟙 G)) id_ce_comp_id_ce (b' := dB.comp tB (𝟙 G) 0) (by rw [DerivedArrowOver.comp_ce])]
  · rw [DerivedArrowOver.comp_ce, Category.assoc, pf2, reassoc_of% SE,
      tn_ce_comp_tn_ce T (Category.comp_id (𝟙 G)) (a' := dE.comp tE (𝟙 G) 0) (by rw [DerivedArrowOver.comp_ce]) id_ce_comp_id_ce]

end DualityFromProjectionFormulas
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace FiniteEtaleUnitTraceData
open TensorFactorisationDuality TensorSquareUnits
variable {Λ : Type} [Field Λ]

theorem cplx (T : DerivedTensorData Λ) {G' G : SmallScheme₂} (ν : G' ⟶ G) [IsFinite ν] [Etale ν] {P : D Λ G}
    (φ : DerivedArrowOver ν 0 (done Λ G') P) (hφ : φ.IsPush) (εP : done Λ G' ⟶ (derivedEtalePullback Λ ν).obj P)
    (dP : DerivedArrowOver.viaEta εP φ = DerivedArrowOver.id _) (oP : OffDiag (𝟙 G') εP φ) (τ : DerivedArrowOver (𝟙 G) 0 (done Λ G) P)
    (hτ : DerivedArrowOver.viaEta εP ((DerivedArrowOver.u ν).comp τ ν 0) = DerivedArrowOver.id _) (hΛ : Bdd (done Λ G'))
    (ε : DerivedArrowOver (𝟙 G) 0 P (done Λ G)) (hε : φ.comp ε ν 0 = DerivedArrowOver.u ν) (hd : (τ.comp ε (𝟙 G) 0).IsCartesianOfDegree)
    {K' : D Λ G'} {K : D Λ G} (k : DerivedArrowOver ν 0 K' K) (hk : k.IsCartesianOfDegree) (hK : Bdd K') :
    ∃ (u : DerivedArrowOver (𝟙 G) 0 (T.ten K P) K) (εK : K' ⟶ (derivedEtalePullback Λ ν).obj (T.ten K P)),
      ((T.un K').comp (T.tn k φ) ν 0).IsPush ∧ DerivedArrowOver.viaEta εK ((T.un K').comp (T.tn k φ) ν 0) = DerivedArrowOver.id _ ∧
      OffDiag (𝟙 G') εK ((T.un K').comp (T.tn k φ) ν 0) ∧
      DerivedArrowOver.viaEta εK (k.comp ((T.un K).comp (T.tn (DerivedArrowOver.id K) τ) (𝟙 G) 0) ν 0) = DerivedArrowOver.id K' ∧
      ((T.un K').comp (T.tn k φ) ν 0).ce ≫ u.ce = k.ce ∧
      (((T.un K).comp (T.tn (DerivedArrowOver.id K) τ) (𝟙 G) 0).comp u (𝟙 G) 0).IsCartesianOfDegree := by
  have pK : ((T.un K').comp (T.tn k φ) ν 0).IsPush :=
    DerivedArrowOver.IsPush.comp ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (T.unitor_isCartesian K')) (T.fin ν k φ hk hφ) (Category.id_comp ν) (zero_add 0)
  obtain ⟨εK, -, dK, oK⟩ := isEtaleShriek_finite_etale0 pK hK
  obtain ⟨iu, hiu, hiu'⟩ := EtaleTraceDegreeUnit.exists_inverse_of_isCartesian_id (T.unitor_isCartesian K)
  have ciu : iu.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.isCartesianOfDegree_of_ce_comp (DerivedArrowOver.id_isCartesianOfDegree _) (T.unitor_isCartesian K) (by rw [hiu, DerivedArrowOver.ce_id_eq_id])
  refine ⟨(T.tn (DerivedArrowOver.id K) ε).comp iu (𝟙 G) 0, εK, pK, dK, oK,
    BoundedTensorCounit.counit T ν φ hφ εP dP oP τ hτ hΛ k hk hK εK dK oK, ?_, ?_⟩
  · have e1 : (T.tn k φ).ce ≫ (T.tn (DerivedArrowOver.id K) ε).ce = (T.tn k (DerivedArrowOver.u ν)).ce := by
      rw [TensorCompatibleRetraction.tensor_comp_tensor₂ T (Category.comp_id ν) (add_zero 0), DerivedArrowOver.comp_id, hε]
    have e2 : (T.un K').ce ≫ (T.tn k (DerivedArrowOver.u ν)).ce = k.ce ≫ (T.un K).ce := by
      have := congrArg DerivedArrowOver.ce (T.unitMapNaturality k)
      rwa [DerivedArrowOver.comp_ce, DerivedArrowOver.comp_ce] at this
    simp only [DerivedArrowOver.comp_ce, Category.assoc]
    rw [reassoc_of% e1, reassoc_of% e2, hiu', Category.comp_id]
  · have c1 := T.tensor_isCartesian (DerivedArrowOver.id K) (τ.comp ε (𝟙 G) 0) (DerivedArrowOver.id_isCartesianOfDegree K) hd
    have c2 : ((T.tn (DerivedArrowOver.id K) (τ.comp ε (𝟙 G) 0)).comp iu (𝟙 G) 0).IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.comp c1 ciu _ _
    refine DerivedArrowOver.IsCartesianOfDegree.of_ce_comp_eq (T.unitor_isCartesian K) c2 ?_
    simp only [DerivedArrowOver.comp_ce, Category.assoc]
    rw [reassoc_of% (TensorCompatibleRetraction.tensor_comp_tensor₂ T (Category.comp_id (𝟙 G)) (add_zero 0) (DerivedArrowOver.id K) τ (DerivedArrowOver.id K) ε), DerivedArrowOver.comp_id]

end FiniteEtaleUnitTraceData

theorem primeToEllCoveringRetraction (Λ : Type) [Field Λ] (l : ℕ) [Coef Λ l 1] : PrimeToEllCoveringRetraction₂ Λ l := by
  intro T G' G W S ν g s hν
  refine ⟨fun B' B a x' x κ ha _ hc => TraceRetraction.ret T ν g s hν a x' x κ ha hc, ?_⟩
  intro ω E B ω' E' B' π π' w e b x' x κ hw he hb hω hE hB hov hc hκ hd
  have : IsFinite ν := hν.1
  have : Etale ν := EtaleTraceDegreeUnit.etale_of_primeToEllEtale hν
  obtain ⟨P, φ, hφ, -, -⟩ := exists_push_integral ν (done Λ G')
  have hΛ : Bdd (done Λ G') := bounded_single₂ _
  obtain ⟨εP, -, dP, oP⟩ := isEtaleShriek_finite_etale0 hφ hΛ
  obtain ⟨ε, hε⟩ := hφ.ex (𝟙 G) 0 (DerivedArrowOver.u ν) (Category.comp_id ν)
  have hε' : φ.comp ε ν 0 = DerivedArrowOver.u ν := DerivedArrowOver.eq_of_ce_eq (by rw [DerivedArrowOver.comp_ce, hε])
  obtain ⟨τ, hτ, -⟩ := exists_isTr ν hφ
  have hτ' := viaEta_eq_id_of_isTr dP oP τ hτ
  have hdg := TraceDegreeCartesian.isCartesianOfDegree_of_isUnit_card_fiber hτ ε hε' (EtaleTraceDegreeUnit.deg_unit hν)
  have hω' : Bdd ω' := hw.bdd hω
  have hE0 : Bdd E := by obtain ⟨a, -, ha, -⟩ := hE; exact ⟨a, ha⟩
  have hB0 : Bdd B := by obtain ⟨a, -, ha, -⟩ := hB; exact ⟨a, ha⟩
  have hE' : Bdd E' := he.bdd hE0
  have hB' : Bdd B' := hb.bdd hB0
  obtain ⟨uω, εω, pω, dω, oω, cω, huω, vω⟩ := FiniteEtaleUnitTraceData.cplx T ν φ hφ εP dP oP τ hτ' hΛ ε hε' hdg w hw hω'
  obtain ⟨uE, εE, pE, dE, oE, cE, huE, vE⟩ := FiniteEtaleUnitTraceData.cplx T ν φ hφ εP dP oP τ hτ' hΛ ε hε' hdg e he hE'
  obtain ⟨uB, εB, pB, dB, oB, cB, huB, vB⟩ := FiniteEtaleUnitTraceData.cplx T ν φ hφ εP dP oP τ hτ' hΛ ε hε' hdg b hb hB'
  obtain ⟨Pp, hPp⟩ := pω.ex (𝟙 G) 0 (π'.comp (T.tn ((T.un E').comp (T.tn e φ) ν 0) ((T.un B').comp (T.tn b φ) ν 0)) ν 0)
    (Category.comp_id ν)
  rw [DerivedArrowOver.comp_ce] at hPp
  have pf1 := TraceProjectionFormulaFirst.pf1 T ν π π' w e b hw he hov _ pω εω dω oω _ cω _ pB εB dB oB _ cB _ uE huE Pp hPp
    (BoundedTensorCounit.boundedBelow_tensor T hE' hB') hω'
  have pf2 := TraceProjectionFormulaSecond.pf2 T ν π π' w e b hw hb hov _ pω εω dω oω _ cω _ pE εE dE oE _ cE _ uB huB Pp hPp
    (BoundedTensorCounit.boundedBelow_tensor T hB' hE') hω'
  exact DualityFromProjectionFormulas.dual_of_isCartesian_comps T ν g s π π' w e b hov x' x κ hc hκ hd _ _ _ _ _ _ uω uE uB pω pE pB huω huE huB
    vω vE vB Pp hPp pf1 pf2

end NearbyCycles
end
end
