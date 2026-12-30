import Gln.GaussianModel.AbcAndZeta.Zeta.FixedPrime.DigitExchange

noncomputable section Disc

open ParabolicBundle RankModule ValuedModule CatZeroCone EuclideanCone RealFiltration PlaceModule
  MetricLattice Filter Topology Subbundle BundleFiltration
open scoped ENNReal NNReal RealInnerProductSpace

theorem FontaineMazurTheory.Gaussian.gain_inv_smul {X : Type*} [CatZeroCone X] {ε : ℝ≥0} (hε : ε ≠ 0) (y Ξ x : X) :
    ⟪y, ε⁻¹ • Ξ ∔ x⟫ - ⟪y, ε⁻¹ • Ξ⟫ = (ε : ℝ)⁻¹ * (⟪y, Ξ ∔ ε • x⟫ - ⟪y, Ξ⟫) := by
  have eq : ε⁻¹ • Ξ ∔ x = ε⁻¹ • (Ξ ∔ ε • x) := by rw [smul_coneAdd, inv_smul_smul₀ hε]
  rw [eq, EuclideanCone.inner_smul_right, EuclideanCone.inner_smul_right, mul_sub, NNReal.coe_inv]

variable {O K k : Type} [CommRing O] [Field K] [Algebra O K] [Field k] {M : RankModule K}
  {σ : O →+* k} [Infinite K] [Infinite k]

namespace PlaceModule.IntegralStructure

variable {R : Type} [CommRing R] [Algebra O R] {P : PlaceModule R} (L : P.IntegralStructure O M)
  {ε : ℝ≥0} {s t : O} (η z : M.Filtration)

variable (ε s) in
def smallDisc : FiltrationPairing (Subbundle M) 1 :=
  jetPairing (L.reduction ·) (fun n => ε⁻¹ • P.adicFiltration O Unit n) s

variable (hε : ε ≠ 0)
include hε

theorem smallDisc_congr {ord : O → ℤ} [P.IsValuedBy ord] (congr : (ε : ℝ) ≤ ord (s - t)) :
    L.smallDisc ε t = L.smallDisc ε s := by
  have raises (n : ℕ+) (a : ℝ) : ((ε⁻¹ • P.adicFiltration O Unit n).step a).map ((s - t) • 1) ≤
      (ε⁻¹ • P.adicFiltration O Unit n).step (a + 1) := by
    rw [step_smul (inv_ne_zero hε), step_smul (inv_ne_zero hε), NNReal.coe_inv, div_inv_eq_mul,
      div_inv_eq_mul, add_mul, one_mul]
    exact map_step_adicFiltration_le _ (fun _ => congr) _
  unfold smallDisc jetPairing
  simp only [jetFiltration_eq_of_map_step_le _ (raises _)]

variable (s)

theorem smallDisc_const : (L.smallDisc ε s).pair (η.map (const M)) (z.map (const M)) =
    (ε : ℝ)⁻¹ * L.pairing.pair η (ε • z) := by
  rw [smallDisc, jetPairing_const]
  refine tendsto_nhds_unique ((FiltrationPairing.tendsto_ofTower ..).congr fun n => ?_)
    ((FiltrationPairing.tendsto_ofTower ..).const_mul _)
  rw [FontaineMazurTheory.Gaussian.gain_inv_smul hε, RealFiltration.map_smul]

local notation "J" => jetFiltration (M := M) (algebraMap O K s : K)

omit [Infinite K] in
theorem adic_coneAdd_jetFiltration (e n : ℕ) [NeZero n] :
    ε⁻¹ • P.adicFiltration O (Fin e) n ∔ (J e z).map (L.reductionValuationHom n) =
      jetFiltration s e (ε⁻¹ • P.adicFiltration O Unit n ∔ z.map (L.reductionValuationHom n)) := by
  have power : ε⁻¹ • P.adicFiltration O (Fin e) n =
      Filtration.pow (ε⁻¹ • P.adicFiltration O Unit n) (Fin e) := by
    rw [adicFiltration_eq_pow]
    refine RealFiltration.ext fun a => ?_
    rw [step_smul (inv_ne_zero hε)]
    change Sub.box _ = Sub.box _
    simp only [step_smul (inv_ne_zero hε)]
  calc _ = jetFiltration s e (z.map (L.reductionValuationHom n)) ∔
          Filtration.pow (ε⁻¹ • P.adicFiltration O Unit n) _ := by
        rw [coneAdd_comm, power]
        exact congrArg (· ∔ _) ((L.reduction _).map_jetFiltration s e z)
    _ = _ := by rw [← jetFiltration_coneAdd, coneAdd_comm]

variable {ℓ : k →+* _} {above : ℓ.comp σ = algebraMap O _} {r} (hr : r = L.reductionAlong 1 above)
include hr

theorem smallDisc_indicator {x : Subbundle M} (hx : x ∈ finiteDegree M) :
    localDegree (algebraMap O K s : K) z (indicator x) + (r.subbundleHom x).quotientDegree ≤
      (L.smallDisc ε s).degreeChange (z.map (const M)) x + x.quotientDegree := by
  let y (e : ℕ+) := indicator (x.sections e)
  let y' (e : ℕ+) := (y e).map (L.reductionValuationHom e)
  let gain (e : ℕ+) (w) :=
    ⟪y' e, ε⁻¹ • P.adicFiltration O (Fin e) e ∔ (J e w).map (L.reductionValuationHom e)⟫ -
      ⟪y' e, ε⁻¹ • P.adicFiltration O (Fin e) e⟫
  have lower (e : ℕ+) : ⟪y e, J e z⟫ ≤ gain e z := calc
    _ ≤ ⟪y' e, (J e z).map (L.reductionValuationHom e)⟫ :=
        (isNormPreservingContraction_map _).inner_le_inner_map ..
    _ ≤ gain e z := le_sub_iff_add_le'.2 (inner_add_inner_le ..)
  have upper (e : ℕ+) : gain e 0 ≤ ∑ j ∈ .range e, dim ((r.subbundleHom x).sections j) := by
    let v := jetFiltration (M := (P.ballInterval 1).rankModule ℓ) (σ s) e 0
    have reduced : (J e 0).map (r.toMetricLatticeHom _) = v := by
      simpa [Reduction.mapFiltration, RealFiltration.map_zero] using r.map_jetFiltration s e 0
    have nonneg : v.step 0 = ⊤ := by simp [v, step_jetFiltration, step_zero, ← Sub.pow.eq_def]
    calc gain e 0 ≤ ⟪indicator (r.toMetricLatticeHom _ (x.sections e)), v⟫ := by
          simp only [gain]
          rw [FontaineMazurTheory.Gaussian.gain_inv_smul hε, inv_mul_le_iff₀ (by positivity),
            ← EuclideanCone.inner_smul_right, ← reduced, ← RealFiltration.map_indicator,
            ← RealFiltration.map_smul, ← RealFiltration.map_smul]
          exact hr ▸ L.inner_truncatedReesLattice_sub_le _ _ _ above
      _ ≤ ⟪indicator ((r.subbundleHom x).sections e), v⟫ := by
          simpa using!
            mul_sub_le_inner_indicator_sub (r.app_le_sections x e) (le_top.trans nonneg.ge)
      _ = _ := (isSaturatedAt_sections _ _).inner_jetFiltration_zero e
  have level (e : ℕ+) : ⟪y e, J e z⟫ - ⟪y e, J e 0⟫ - (gain e z - gain e 0) ≤
      ∑ j ∈ .range e, (x.sectionDeficit j - (r.subbundleHom x).sectionDeficit j) := by
    have order : ⟪y e, J e 0⟫ = ∑ j ∈ .range e, dim (x.sections j) :=
      (x.isSaturatedAt_sections _).inner_jetFiltration_zero e
    simp only [sectionDeficit, MetricLatticeHom.val_map, Finset.sum_sub_distrib]
    linarith [lower e, upper e]
  have deficit : Tendsto x.sectionDeficit atTop (𝓝 x.quotientDegree) := tendsto_sectionDeficit hx
  have point : Tendsto (fun e : ℕ+ => (e : ℝ)⁻¹ * (⟪y e, J e z⟫ - ⟪y e, J e 0⟫)) (hyperfilter ℕ+)
      (𝓝 (localDegree (algebraMap O K s : K) z (indicator x))) := by
    let ι := (Hom.id M.toValuedModule).toReduction
    have local_eq : localDegree (algebraMap O K s : K) z (indicator x) =
        (jetPairing (fun _ => ι) 0 (algebraMap O K s : K)).degreeChange (z.map (const M)) x := rfl
    rw [local_eq]
    refine (tendsto_jetPairing_indicator z (fun _ => ι) 0 _ le_rfl deficit).congr fun e => ?_
    simp [ι, y]
    rfl
  have disc : Tendsto (fun e : ℕ+ => (e : ℝ)⁻¹ * (gain e z - gain e 0)) (hyperfilter ℕ+)
      (𝓝 ((L.smallDisc ε s).degreeChange (z.map (const M)) x)) := by
    have gain_eq (e : ℕ+) : gain e z - gain e 0 =
        ⟪y' e, jetFiltration s e
            (ε⁻¹ • P.adicFiltration O Unit e ∔ (L.reduction e).mapFiltration z)⟫ -
          ⟪y' e, jetFiltration s e (ε⁻¹ • P.adicFiltration O Unit e)⟫ := by
      simp only [gain, L.adic_coneAdd_jetFiltration s _ hε]
      simp [RealFiltration.map_zero]
      rfl
    simp only [gain_eq, y', y, RealFiltration.map_indicator]
    exact tendsto_jetPairing_indicator z (L.reduction ·) _ s le_rfl deficit
  have degrees : Tendsto (fun e : ℕ => (e : ℝ)⁻¹ *
      ∑ j ∈ .range e, (x.sectionDeficit j - (r.subbundleHom x).sectionDeficit j)) atTop
      (𝓝 (x.quotientDegree - (r.subbundleHom x).quotientDegree)) :=
    (deficit.sub (tendsto_sectionDeficit (r.subbundleHom_mem hx))).cesaro
  rw [add_comm _ x.quotientDegree, ← sub_le_sub_iff]
  refine le_of_tendsto_of_tendsto' (point.sub disc) (degrees.comp PNat.tendsto_hyperfilter_atTop)
    fun e => ?_
  grw [← mul_sub, level, Function.comp_apply]

theorem smallDisc_filtration {ξ : BundleFiltration M} (hξ : ξ.HasFiniteDegreeSteps) :
    ξ.localDegree (algebraMap O K s : K) z + degree (ξ.map r.subbundleHom) ≤
      (L.smallDisc ε s).pair ξ (z.map (const M)) + ξ.degree := by
  let point (x) := localDegree (algebraMap O K s : K) z (indicator x)
  let disc := (L.smallDisc ε s).degreeChange (z.map (const M))
  let reduced (x) := (r.subbundleHom x).quotientDegree
  have bot : point ⊥ + reduced ⊥ = disc ⊥ + quotientDegree (M := M) ⊥ := by
    simp [-OrderHom.toFun_eq_coe, point, disc, reduced, MetricLatticeHom.map_bot]
  have top : point ⊤ + reduced ⊤ = disc ⊤ + quotientDegree (M := M) ⊤ := by
    simp [-OrderHom.toFun_eq_coe, point, disc, reduced, MetricLatticeHom.map_top, mean_map]
  calc _ = lovasz point ξ + lovasz reduced ξ := by
        rw [localDegree_eq_lovasz _ z hξ.isFinite, degree, lovasz_map]
    _ = lovasz (point + reduced) ξ := (hξ.isFinite.lovasz_add ..).symm
    _ ≤ lovasz (disc + quotientDegree) ξ := hξ.isFinite.lovasz_mono bot top fun a =>
        L.smallDisc_indicator s z hε hr (hξ.stepsIn a)
    _ = lovasz disc ξ + ξ.degree := hξ.isFinite.lovasz_add ..
    _ = _ := by rw [(L.smallDisc ε s).eq_lovasz hξ.isFinite]; rfl

end PlaceModule.IntegralStructure

end Disc

noncomputable section Limit

open ParabolicBundle LimitBundleFiltration CatZeroCone EuclideanCone EuclideanCone.Ultralimit
  NumberField Filter FastGrowingBounds FiltrationCone MetricLatticeHom
open scoped NNReal RealInnerProductSpace Topology

variable {F : Type} [Field F] [NumberField F] {G : FiltrationCone F}
  (P : ResiduePoint (𝓞 F)) {ε : ℝ≥0} (hε : ε ≠ 0) {ω : LimitBundleFiltration G} {s t : 𝓞 F} {y : G}

namespace ResiduePoint

variable (G) in
def scaledPairing : LocalPairing G P where
  toBusemannPairing := (limitLatticePairing P.ideal).scale ε (c := (ε : ℝ)⁻¹) (by positivity)
    (by simp [hε])
  pair_le_inner_red y x := by
    change (ε : ℝ)⁻¹ * (limitLatticePairing P.ideal).pair y (ε • x) ≤ _
    rw [inv_mul_le_iff₀ (by positivity), ← EuclideanCone.inner_smul_right, ← P.red_smul]
    exact (localPairing P).pair_le_inner_red y (ε • x)

theorem scaledPairing_pair (y x : G) : (P.scaledPairing G hε).pair y x =
    (ε : ℝ)⁻¹ * (limitLatticePairing P.ideal).pair y (ε • x) := rfl

def smallDisc (ε : ℝ≥0) (s : 𝓞 F) : BusemannPairing (LimitBundleFiltration G) 1 :=
  ((G.lattices P.ideal).smallDisc ε s).atScales _ dyadicScale_pos

include hε

theorem smallDisc_congr (congr : (ε : ℝ) ≤ P.ideal.ord ((s - t : 𝓞 F) : F)) :
    P.smallDisc (G := G) ε t = P.smallDisc ε s := by
  rw [smallDisc, (G.lattices P.ideal).smallDisc_congr hε
    (ord := fun a : 𝓞 F => P.ideal.ord (a : F)) congr, smallDisc]

theorem smallDisc_const (η : G) :
    (P.smallDisc ε s).pair (const η) (const y) = (P.scaledPairing G hε).pair η y := by
  obtain ⟨w, hw⟩ := exists_represents η
  obtain ⟨x, hx⟩ := exists_represents y
  let L := G.lattices P.ideal
  have term (k) : (ε : ℝ)⁻¹ * L.pairing.pair (w k) (dyadicScale k • ε • x k) = (L.smallDisc ε s).pair
      ((w k).map (Subbundle.const _)) (dyadicScale k • (x k).map (Subbundle.const _)) := by
    rw [← RealFiltration.map_smul, L.smallDisc_const _ _ _ hε, smul_comm]
  exact tendsto_nhds_unique ((L.smallDisc ε s).tendsto_atScales dyadicScale_pos
      (represents_mapUltralimit _ hw) (represents_mapUltralimit _ hx))
    (((L.pairing.tendsto_atScales dyadicScale_pos hw (hx.smul ε)).const_mul (ε : ℝ)⁻¹).congr
      fun k => by rw [← term, mul_div_assoc])

theorem smallDisc_degreeLE {d : ℝ} (h : ω.DegreeLE d) : (P.redBundleFiltration ω).DegreeLE
    (d - (localParabolicDegree (s : F) y ω - (P.smallDisc ε s).pair ω (const y))) := by
  obtain ⟨ζ, D, hζ, limit, bound⟩ := h
  obtain ⟨x, hx⟩ := exists_represents y
  let z (k) := dyadicScale k • x k
  let reduced (k) : BundleFiltration (G.fibre P).M := (ζ k).map (G.reductionAt P).subbundleHom
  let pair (k) := ((G.lattices P.ideal).smallDisc ε s).pair (ζ k) ((z k).map (Subbundle.const _))
  have pairs : Tendsto (fun k => pair k / dyadicScale k) (hyperfilter ℕ)
      (𝓝 ((P.smallDisc ε s).pair ω (const y))) := by
    simpa only [pair, z, RealFiltration.map_smul] using!
      BusemannPairing.tendsto_atScales _ dyadicScale_pos hζ (represents_mapUltralimit _ hx)
  have rigid (k) : (ζ k).localDegree (s : F) (z k) + (reduced k).degree ≤ pair k + (ζ k).degree :=
    (G.lattices P.ideal).smallDisc_filtration _ _ hε rfl (bound k).1
  have stage (k) : (reduced k).degree / dyadicScale k ≤
      D k - ((ζ k).localDegree (s : F) (z k) / dyadicScale k - pair k / dyadicScale k) := by
    have bounded : (ζ k).degree / dyadicScale k ≤ D k := (bound k).2
    linear_combination rigid k / (dyadicScale k : ℝ) + bounded
  exact ⟨reduced, _, represents_mapUltralimit _ hζ,
    limit.sub ((tendsto_localDegree_div_scale _ hx hζ).sub pairs),
    fun k => ⟨(G.reductionAt P).hasFiniteDegreeSteps_map_subbundleHom (bound k).1, stage k⟩⟩

theorem pair_fibre_eq_smallDisc {𝒞 : InterpolationProblem G}
    (good : 𝒞.degree ≤ (P.redBundleFiltration 𝒞.solution).degree) (exact : 𝒞.HasFullContact 1)
    (s : 𝓞 F) (η : G) :
    (P.scaledPairing G hε).pair η (𝒞.fibre s) = (P.smallDisc ε s).pair (const η) 𝒞.solution := by
  set x := 𝒞.fibre s
  let B := P.smallDisc (G := G) ε s
  have tested : 𝒞.solution.DegreeLE
      (localParabolicDegree (s : F) x 𝒞.solution - (𝒞.norm ^ 2 - 𝒞.degree)) := by
    simpa using! exact.degreeLE_solution (fun _ : Unit => exact.isCondition s)
      (Function.injective_of_subsingleton _)
  have reduced : (P.redBundleFiltration 𝒞.solution).degree ≤
      B.pair 𝒞.solution (const x) - (𝒞.norm ^ 2 - 𝒞.degree) :=
    (P.smallDisc_degreeLE hε tested).degree_le.trans_eq (by rw [sub_right_comm, sub_sub_cancel])
  have same := calc B.defect 𝒞.solution (const x)
    _ ≤ 1 * ((𝒞.norm ^ 2 + 𝒞.norm ^ 2) / 2) - B.pair 𝒞.solution (const x) := by
        grw [BusemannPairing.defect, norm_const, exact.isMean_solution.norm_le, 𝒞.norm_fibre_le]
        all_goals exact EuclideanCone.norm_nonneg _
    _ ≤ 0 := by linarith
  rw [← P.smallDisc_const hε (s := s), B.pair_eq_of_defect_nonpos _ same]

end ResiduePoint

end Limit
