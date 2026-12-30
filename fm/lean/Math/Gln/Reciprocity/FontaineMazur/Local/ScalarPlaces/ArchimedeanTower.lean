import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.Main
import Gln.Reciprocity.FontaineMazur.Local.Kernel.Main
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.Archimedean
import Gln.Reciprocity.FontaineMazur.Local.Towers.TowerOfCurves

open Filter MeasureTheory

namespace FontaineMazurTheory.Local

open Cover Kernel

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ}
  {K₀ : Type} [Group K₀] [SheetGroup K₀] {law : FrobeniusLaw K₀} {Q : Form K₀}

theorem NewPlaces.eventually_above_univ (V : Cover.Places P law) : ∀ᶠ p in atTop, V.above p .univ = P p := by
  filter_upwards [Nat.cofinite_eq_atTop ▸ law.bad.eventually_cofinite_notMem] with p good
  by_cases prime : p.Prime
  · exact V.above_univ ⟨prime, good⟩
  · rw [P.eq_zero prime, Cover.Places.above, V.chart_of_not_good fun h => prime h.1]

theorem NewPlaces.carriesInfinity [Subsingleton K₀] [G.SplitPlaces] {V : Cover.Places P law} (h : G.HasCurve V Q)
    (all : ∀ κ, IsKernel G V Q κ → ∀ f, Off f → IsTest f → size (κ f) = Q f 1) {K : Type} [Group K] [TowerGroup K]
    (T : Tower K Ω G) (primes : T.primes = P) : T.CarriesInfinity := fun D test nonneg high => by
  subst primes
  obtain ⟨κ, k⟩ := exists_isKernel h
  obtain ⟨V', Q', c⟩ := T.galoisCover ⟨⊤, Subgroup.normal_top⟩
  have zero : ∀ᶠ u in nhds 0, D u = 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => lt_irrefl (0 : ℝ) (high h)
  have tf : IsTestDivisor (base D : Pt K₀ → ℝ) := ⟨isTest_base test, fun _ => nonneg _⟩
  have off := Value.off_of_eventually tf.isBump ((Pt.continuous_u.tendsto (1 : Pt K₀)).eventually (p := (D · = 0)) zero)
  have eq := c.isKernel.comap k 1 continuous_const (Function.surjective_to_subsingleton _) (by
    filter_upwards [eventually_above_univ V, eventually_above_univ V'] with p h h' A _
    rcases A.eq_empty_or_nonempty with rfl | ne
    · simp [Cover.Places.above, ← Pi.zero_def, Chart.map_zero]
    · rw [ne.eq_univ, Set.preimage_univ, h, h']) off
  have high : IsOff fun φ : Pt K => D φ.u := ⟨fun _ => nonneg _, test.continuous.comp TowerGroup.continuous_u,
    .intro ((test.hasCompactSupport.prod isCompact_univ).image TowerGroup.isometryProd.symm.continuous) fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx ⟨(x.u, x.sheet), ⟨h, trivial⟩, rfl⟩,
    notMem_tsupport_iff_eventuallyEq.2 ((TowerGroup.continuous_u.tendsto (1 : Pt K)).eventually (p := (D · = 0)) zero)⟩
  exact ((T.chart.size_eq (T.integrable_kernel high)).symm.trans
    ((congrArg size eq).trans ((all κ k _ off tf.1).trans (Q.map_base test 1)))).ge

theorem HasLevelCurves.exists_extension_carriesInfinity {V : FontaineMazurTheory.Places Λ} {emb : Ω →+* AlgebraicClosure ℚ} (h : HasLevelCurves G V emb) :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ') (_ : G.Extension G' φ), G'.SplitPlaces ∧
      ∀ {K : Type} [Group K] [TowerGroup K] (T : Tower K Ω G'), T.places = V.map φ → T.CarriesInfinity := by
  let N : Level Ω := ⟨⊤, Subgroup.normal_top⟩
  have : Subsingleton Gal(N.Fixed/ℚ) := subsingleton_of_forall_eq 1 (N.res_surjective.forall.2 fun _ => N.res_eq_one.2 trivial)
  obtain ⟨Q, curve⟩ := h N
  obtain ⟨Λ', G', φ, e, split, all⟩ := NewPlaces.exists_extension fun _ : Unit => curve
  exact ⟨Λ', G', φ, e, split, fun T eq => NewPlaces.carriesInfinity (curve.extension e) (all ()) T (by rw [← T.places_primes, eq]; rfl)⟩

end FontaineMazurTheory.Local
