import Gln.Reciprocity.FontaineMazur.Gaussian.DigitPointCongruences

noncomputable section Disc

open ParabolicBundle RankModule ValuedModule CatZeroCone EuclideanCone RealFiltration PlaceModule
  MetricLattice Filter Topology Subbundle BundleFiltration
open scoped ENNReal NNReal RealInnerProductSpace

theorem Witt.jet_affine {O : Type} [CommRing O] {M : RankModule O} (s : OnePoint O) (e : ℕ)
    (z z' : M.Filtration) {a b : ℝ≥0} (sum : a + b = 1) :
    jetFiltration s e (a • z ∔ b • z') = a • jetFiltration s e z ∔ b • jetFiltration s e z' := by
  have shift (j : ℝ) : a • z.translate j ∔ b • z'.translate j = (a • z ∔ b • z').translate j := by
    rw [smul_translate, smul_translate, translate_coneAdd_translate, ← add_mul, ← NNReal.coe_add,
      sum, NNReal.coe_one, one_mul]
  simp only [jetFiltration, ← RealFiltration.map_smul,
    ← map_coneAdd (expansionHom s e) _ _ (Sub.comap_inf _), Filtration.smul_box,
    ← Filtration.pi_coneAdd, shift]

variable {O K k : Type} [CommRing O] [Field K] [Algebra O K] [Field k] {M : RankModule K}
  {σ : O →+* k} [Infinite K] [Infinite k]

namespace PlaceModule.IntegralStructure

variable {R : Type} [CommRing R] [Algebra O R] {P : PlaceModule R} (L : P.IntegralStructure O M)
  {ε θ : ℝ≥0} {s t : O} (z : M.Filtration) (hε : ε ≠ 0) (hθ : θ ≠ 0) (le : θ ≤ 1)
  {ord : O → ℤ} [P.IsValuedBy ord] (congr : s - t ≠ 0 → ((θ * ε : ℝ≥0) : ℝ) ≤ ord (s - t))

local notation "J" s:max => jetFiltration (M := M) (algebraMap O K s : K)

include hε hθ le congr

omit [Infinite K] in
theorem two_discs (e : ℕ+) :
    ε⁻¹ • P.adicFiltration O (Fin e) e ∔ ((J s) e (θ • z)).map (L.reductionValuationHom e) =
      θ • ((θ * ε)⁻¹ • P.adicFiltration O (Fin e) e ∔ ((J t) e z).map (L.reductionValuationHom e)) ∔
        (1 - θ) • ((J s) e 0).map (L.reductionValuationHom e) := by
  have ne := mul_ne_zero hθ hε
  have raises (a : ℝ) : (((θ * ε)⁻¹ • P.adicFiltration O Unit e).step a).map ((s - t) • 1) ≤
      ((θ * ε)⁻¹ • P.adicFiltration O Unit e).step (a + 1) := by
    rw [step_smul (inv_ne_zero ne), step_smul (inv_ne_zero ne), NNReal.coe_inv, div_inv_eq_mul,
      div_inv_eq_mul, add_mul, one_mul]
    exact map_step_adicFiltration_le _ congr _
  have order : ((J s) e 0).map (L.reductionValuationHom e) =
      jetFiltration s e ((0 : M.Filtration).map (L.reductionValuationHom e)) :=
    (L.reduction _).map_jetFiltration s e 0
  rw [L.adic_coneAdd_jetFiltration s _ hε, L.adic_coneAdd_jetFiltration t _ ne,
    jetFiltration_coneAdd (t : OnePoint O), jetFiltration_eq_of_map_step_le _ raises,
    ← jetFiltration_coneAdd, order, ← Witt.jet_affine _ _ _ _ (add_tsub_cancel_of_le le)]
  congr 1
  rw [RealFiltration.map_zero, smul_coneAdd, smul_smul, mul_inv, mul_inv_cancel_left₀ hθ,
    RealFiltration.map_smul]
  simp

variable {ℓ : k →+* _} {above : ℓ.comp σ = algebraMap O _} {r} (hr : r = L.reductionAlong 1 above)
include hr

theorem schwarz_indicator {x : Subbundle M} (hx : x ∈ finiteDegree M) :
    θ * localDegree (algebraMap O K t : K) z (indicator x) + (r.subbundleHom x).quotientDegree ≤
      (L.smallDisc ε s).degreeChange ((θ • z).map (const M)) x + x.quotientDegree := by
  let y (e : ℕ+) := indicator (x.sections e)
  let y' (e : ℕ+) := (y e).map (L.reductionValuationHom e)
  let gain (e : ℕ+) (w) :=
    ⟪y' e, ε⁻¹ • P.adicFiltration O (Fin e) e ∔ ((J s) e w).map (L.reductionValuationHom e)⟫ -
      ⟪y' e, ε⁻¹ • P.adicFiltration O (Fin e) e⟫
  have lower (e : ℕ+) : θ * ⟪y e, (J t) e z⟫ + (1 - θ) * ⟪y e, (J s) e 0⟫ ≤ gain e (θ • z) := by
    have up (w) : ⟪y e, w⟫ ≤ ⟪y' e, RealFiltration.map (L.reductionValuationHom e) w⟫ :=
      (isNormPreservingContraction_map _).inner_le_inner_map ..
    simp only [gain]
    rw [L.two_discs z hε hθ le congr, smul_coneAdd, smul_smul, mul_inv, mul_inv_cancel_left₀ hθ]
    grw [← inner_add_inner_le, ← inner_add_inner_le]
    simp only [EuclideanCone.inner_smul_right]
    grw [← up, ← up]
    rw [NNReal.coe_sub le, NNReal.coe_one]
    linarith
  have upper (e : ℕ+) : gain e 0 ≤ ∑ j ∈ .range e, dim ((r.subbundleHom x).sections j) := by
    let v := jetFiltration (M := (P.ballInterval 1).rankModule ℓ) (σ s) e 0
    have reduced : ((J s) e 0).map (r.toMetricLatticeHom _) = v := by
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
  have level (e : ℕ+) :
      θ * (⟪y e, (J t) e z⟫ - ⟪y e, (J t) e 0⟫) - (gain e (θ • z) - gain e 0) ≤
      ∑ j ∈ .range e, (x.sectionDeficit j - (r.subbundleHom x).sectionDeficit j) := by
    have order (u : O) : ⟪y e, (J u) e 0⟫ = ∑ j ∈ .range e, dim (x.sections j) :=
      (x.isSaturatedAt_sections _).inner_jetFiltration_zero e
    have := lower e
    simp only [sectionDeficit, MetricLatticeHom.val_map, Finset.sum_sub_distrib, order] at this ⊢
    linarith [upper e]
  have deficit : Tendsto x.sectionDeficit atTop (𝓝 x.quotientDegree) := tendsto_sectionDeficit hx
  have point : Tendsto (fun e : ℕ+ => (e : ℝ)⁻¹ * (⟪y e, (J t) e z⟫ - ⟪y e, (J t) e 0⟫))
      (hyperfilter ℕ+) (𝓝 (localDegree (algebraMap O K t : K) z (indicator x))) := by
    let ι := (Hom.id M.toValuedModule).toReduction
    have local_eq : localDegree (algebraMap O K t : K) z (indicator x) =
        (jetPairing (fun _ => ι) 0 (algebraMap O K t : K)).degreeChange (z.map (const M)) x := rfl
    rw [local_eq]
    refine (tendsto_jetPairing_indicator z (fun _ => ι) 0 _ le_rfl deficit).congr fun e => ?_
    simp [ι, y]
    rfl
  have disc (z) : Tendsto (fun e : ℕ+ => (e : ℝ)⁻¹ * (gain e z - gain e 0)) (hyperfilter ℕ+)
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
  refine le_of_tendsto_of_tendsto' ((point.const_mul _).sub (disc _))
    (degrees.comp PNat.tendsto_hyperfilter_atTop) fun e => ?_
  grw [mul_left_comm, ← mul_sub, level, Function.comp_apply]

theorem schwarz_filtration {ξ : BundleFiltration M} (hξ : ξ.HasFiniteDegreeSteps) :
    θ * ξ.localDegree (algebraMap O K t : K) z + degree (ξ.map r.subbundleHom) ≤
      (L.smallDisc ε s).pair ξ ((θ • z).map (const M)) + ξ.degree := by
  let point (x) := θ * localDegree (algebraMap O K t : K) z (indicator x)
  let disc := (L.smallDisc ε s).degreeChange ((θ • z).map (const M))
  let reduced (x) := (r.subbundleHom x).quotientDegree
  have bot : point ⊥ + reduced ⊥ = disc ⊥ + quotientDegree (M := M) ⊥ := by
    simp [-OrderHom.toFun_eq_coe, point, disc, reduced, MetricLatticeHom.map_bot]
  have top : point ⊤ + reduced ⊤ = disc ⊤ + quotientDegree (M := M) ⊤ := by
    simp [-OrderHom.toFun_eq_coe, point, disc, reduced, MetricLatticeHom.map_top, mean_map, mean_smul]
  calc _ = lovasz point ξ + lovasz reduced ξ := by
        rw [localDegree_eq_lovasz _ z hξ.isFinite, degree, lovasz_map, ← lovasz_const_mul]
    _ = lovasz (point + reduced) ξ := (hξ.isFinite.lovasz_add ..).symm
    _ ≤ lovasz (disc + quotientDegree) ξ := hξ.isFinite.lovasz_mono bot top fun a =>
        L.schwarz_indicator z hε hθ le congr hr (hξ.stepsIn a)
    _ = lovasz disc ξ + ξ.degree := hξ.isFinite.lovasz_add ..
    _ = _ := by rw [(L.smallDisc ε s).eq_lovasz hξ.isFinite]; rfl

end PlaceModule.IntegralStructure

end Disc

noncomputable section

open ParabolicBundle LimitBundleFiltration CatZeroCone EuclideanCone EuclideanCone.Ultralimit
  NumberField Filter FastGrowingBounds FiltrationCone MetricLatticeHom
open scoped NNReal RealInnerProductSpace Topology

namespace FontaineMazurTheory.Witt

variable {F : Type} [Field F] [NumberField F] {G : FiltrationCone F}
  (P : ResiduePoint (𝓞 F)) {ε θ k : ℝ≥0} {Ω : LimitBundleFiltration G} {s t : 𝓞 F} {x y : G} {d : ℝ}

theorem schwarz_degreeLE (hε : ε ≠ 0) (hθ : θ ≠ 0) (le : θ ≤ 1)
    (congr : s - t ≠ 0 → ((θ * ε : ℝ≥0) : ℝ) ≤ P.ideal.ord ((s - t : 𝓞 F) : F))
    (h : Ω.DegreeLE d) (y : G) : (P.redBundleFiltration Ω).DegreeLE
    (d - (θ * localParabolicDegree (t : F) y Ω - (P.smallDisc ε s).pair Ω (const (θ • y)))) := by
  obtain ⟨ζ, D, hζ, limit, bound⟩ := h
  obtain ⟨x, hx⟩ := exists_represents y
  let z (k) := dyadicScale k • x k
  let reduced (k) : BundleFiltration (G.fibre P).M := (ζ k).map (G.reductionAt P).subbundleHom
  let pair (k) := ((G.lattices P.ideal).smallDisc ε s).pair (ζ k) ((θ • z k).map (Subbundle.const _))
  have pairs : Tendsto (fun k => pair k / dyadicScale k) (hyperfilter ℕ)
      (𝓝 ((P.smallDisc ε s).pair Ω (const (θ • y)))) := by
    simpa only [pair, z, smul_comm θ, RealFiltration.map_smul] using!
      BusemannPairing.tendsto_atScales ((G.lattices P.ideal).smallDisc ε s).toBusemannPairing
        dyadicScale_pos hζ (represents_mapUltralimit (Subbundle.const _) (hx.smul θ))
  have rigid (k) : θ * (ζ k).localDegree (t : F) (z k) + (reduced k).degree ≤ pair k + (ζ k).degree :=
    (G.lattices P.ideal).schwarz_filtration _ hε hθ le
      (ord := fun a : 𝓞 F => P.ideal.ord (a : F)) congr rfl (bound k).1
  have stage (k) : (reduced k).degree / dyadicScale k ≤
      D k - (θ * ((ζ k).localDegree (t : F) (z k) / dyadicScale k) - pair k / dyadicScale k) := by
    have bounded : (ζ k).degree / dyadicScale k ≤ D k := (bound k).2
    linear_combination rigid k / (dyadicScale k : ℝ) + bounded
  exact ⟨reduced, _, represents_mapUltralimit _ hζ,
    limit.sub (((tendsto_localDegree_div_scale _ hx hζ).const_mul _).sub pairs),
    fun k => ⟨(G.reductionAt P).hasFiniteDegreeSteps_map_subbundleHom (bound k).1, stage k⟩⟩

def GoodCurve (Ω : LimitBundleFiltration G) : Prop := Ω.DegreeLE (P.redBundleFiltration Ω).degree

end FontaineMazurTheory.Witt
