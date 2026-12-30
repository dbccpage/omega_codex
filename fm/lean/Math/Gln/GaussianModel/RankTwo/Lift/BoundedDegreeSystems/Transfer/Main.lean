import Gln.GaussianModel.RankTwo.Heights.Frames.LatticesInBases
import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Transfer.BaseRemoval
import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Transfer.StandardProducts
import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Transfer.ValueIndependence

noncomputable section
namespace RankTwoForms.Heights.Legs
open GaussianFoundations GaussianFoundations.Galois Maass Lift Points Set Filter Topology Fine Space

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {𝒰 : Set (Set Lattices.Lat)} {H e : ℝ}

theorem _root_.RankTwoForms.Heights.Space.Spanned.mono {K : Lin} [Tensor K] {P : Type} {N : Space K P} {w γ κ μ ε ε'} (h : N.Spanned w γ κ μ ε) (n : N.Valid)
    (k : 0 ≤ κ) (l : ε ≤ ε') : N.Spanned w γ κ μ ε' := have := n.rank_pos; h.imp fun _ ⟨o, x, s⟩ => ⟨o, x.trans (by gcongr), s.trans (by gcongr)⟩

variable (𝓛) in
theorem moderate_spanned : Moderate fun ε ν => ∀ ⦃u t z O κ X M N⦄ ⦃a : Fin 2 → ℝ⦄, u ∈ legBox 𝓛.lo 𝓛.hi → IsUpperBaseAt S j t z O κ → X ∈ t → z ≤ ν → (∀ i, a i ∈ Icc ε ε⁻¹) →
    Degrees S j (fun i => a i + 8 * ν) X → 𝓛.IsLattice u (O * X) M → M.BalancedAt 𝓛.Q.w 1 (ε⁻¹ ^ 3 * ν) (a 0 * a 1 * κ) → 𝓛.Holds u (O * X) N →
    N.Spanned 𝓛.Q.w 𝓛.γ (κ / u.1.exp) (a 1 * (u.1.exp * a 0)) ε := by
  obtain ⟨c, c1, ex⟩ := 𝓛.exists_exp_le
  have T := moderate_tiny (99 + c)
  refine (T.trans (T.trans T)).mono ?_
  rintro ε ν ε0 ε1 ν0 - ⟨ξ, -, ξε, t₁, e, νe, eξ, t₂, t₃⟩ u t z O κ X M N a m late x zν la d l bal n
  have ξ0 := t₁.pos; have e0 := t₂.pos; have κ0 := late.pos; have := late.degree_pos; have r := n.valid.rank_pos
  have := ε0.trans_le (la 0).1; have := ε0.trans_le (la 1).1
  have k (i) : a i + 8 * ν + z ≤ (1 + e / 3) * a i := by nlinarith [t₃.bound 27 0 2, (la i).1]
  obtain ⟨Λ, Λ0, h₁, h₂⟩ := (late.fits (ξ := ξ) (e := e) x d (by grw [k, k]; nlinarith [mul_pos (mul_pos ‹0 < a 0› ‹0 < a 1›) e0]) l Huge.w_mem
    (bal.mono le_rfl (by grw [inv_anti₀ e0 (eξ.trans ξε)]; linarith [t₃.bound 1 3 1])) (by linarith) (by linarith [t₂.bound 36 0 2]) (by linarith)).hull
  obtain ⟨R, -, o, h⟩ := n.exists_relations Λ
  have s (v) (i : v ∈ 𝓛.means) : v.share N.kernel R ≤ ξ * N.rank :=
    le_of_mul_le_mul_left (by linarith [h v i, exc_nonneg N.source R, mul_le_mul_of_nonneg_right h₂ r.le]) Λ0
  refine ⟨R, o, ?_, by grw [s _ Huge.w_mem, s _ Huge.γ_mem, ← add_mul]; gcongr; linarith [t₁.bound 2 0 1]⟩
  have : u.1.exp * (a 0 * a 1) * ξ ≤ ε := by grw [(ex u m).1, (la 0).2, (la 1).2]; linarith [t₁.bound c 2 1]
  grw [← this, le_of_add_le_of_nonneg_left (h _ Huge.w_mem) (mul_nonneg Λ0.le (Weight.share_nonneg ..)), h₁]
  apply le_of_eq; field_simp

theorem HasExact.frequently (h : 𝓛.HasExact) (f : 𝒰.Finite) (m : ∀ U ∈ 𝒰, MeasurableSet U) :
    ∃ᶠ x in Fine.filter, ∃ᶠ p in bases S j x.1⁻¹, ∀ u ∈ legBox 𝓛.lo 𝓛.hi, ∃ M, 𝓛.IsFine 𝒰 x u p M :=
  (frequently_curry_iff _).2 <| Eventually.frequently <| (eventually_ge_atTop 1).mono fun H o => (frequently_curry_iff _).2 <|
    (h H o H⁻¹ (by positivity) H⁻¹ (by positivity) 𝒰 f m).mono fun _ h => h.mono fun _ h => (h.and_eventually (Heights.eventually_isUpperBaseAt ∅)).mono
      fun _ ⟨h, l⟩ u i => (h u i).imp fun _ h => ⟨h.1, l.pos, h.2⟩

theorem HasExact.exists_exponents (h : 𝓛.HasExact) (f : 𝒰.Finite) (m : ∀ U ∈ 𝒰, MeasurableSet U) (o : 1 ≤ H) (p : 0 < e) :
    ∃ R ≥ H, ∃ Z, Degrees S j (fun _ => R) Z ∧ ∀ u ∈ legBox 𝓛.lo 𝓛.hi, ∀ U ∈ preimage 𝓛.Q.plane '' 𝒰, ∀ θ ∈ Icc 0 H,
      ∃ D, 𝓛.Holds u Z D ∧ D.HasExponent 𝓛.Q.w (U.indicator fun _ => θ) e := by
  obtain ⟨A, l, l'⟩ : ∃ A ≥ H, 6 * H ^ 2 / A ≤ e / 2 := ⟨max H (12 * H ^ 2 / e), le_max_left .., by grw [← le_max_right]; field_simp; norm_num⟩
  obtain ⟨c, c1, ex⟩ := 𝓛.exists_exp_le
  obtain ⟨A, le, le'⟩ : ∃ B ≥ A, ∀ u ∈ legBox 𝓛.lo 𝓛.hi, A ≤ u.1.exp * B := ⟨c * A, by nlinarith, fun u i => by nlinarith [(ex u i).2]⟩
  have A0 : 0 < A := by linarith
  obtain ⟨x, h, x0, x1, pl, models⟩ := ((h.frequently f m).and_eventually <| eventually_pos.and <| (Fine.eventually_ge 1).and <|
    (eventually_plain one_pos A).and <| 𝓛.eventually_models 𝒰 A0 (lt_min one_pos (half_pos p)) A H 1).exists
  obtain ⟨q, h, late⟩ := (h.and_eventually (Heights.eventually_isUpperBaseAt ∅)).exists
  refine ⟨1 + (A + 1), by linarith, _, (late.degrees.mul (pl (fun _ => A) fun _ => ⟨A0.le, le_rfl⟩).degrees).mono fun _ => by grw [inv_le_one_of_one_le₀ x1],
    fun u i U k θ t => ?_⟩
  obtain ⟨M, g⟩ := h u i
  obtain ⟨N, n, s⟩ := g.exists_mul_plain (exactly x fun _ => A)
  obtain ⟨D, d, s, r⟩ := n.valid.hasExponent (e := e) ((models u i g (near_exactly x0 fun _ => A0.le) le_rfl (by simp) A (by simp)).hulls N n.valid s) k t o
    le_rfl l le (le' u i) (min_le_left ..) (by grw [min_le_right, l', add_halves])
  exact ⟨D, ⟨d, s ▸ n.lattice⟩, r⟩

theorem HasSpectators.adds (h : 𝓛.HasSpectators) (F : 𝓛.HasFrames) (X : 𝓛.HasExact) (f : 𝒰.Finite) (m : ∀ U ∈ 𝒰, MeasurableSet U) (o : 1 ≤ H) (e0 : 0 < e) :
    ∀ᶠ z in 𝓝[>] 0, ∀ y > 0, ∀ᶠ x in Fine.filter, ∀ ⦃X⦄, Degrees S j (fun _ => H) X → ∀ᶠ p in 𝓛.late y z z, ∀ᶠ q in bases S j x.1⁻¹, 𝓛.Likely e fun u =>
      ∀ ⦃O Y M : Space _ _⦄, O.Valid → 𝓛.Reduces u p.1 O.toSample₂ → 𝓛.Holds u X Y → 𝓛.IsFine 𝒰 x u q M → Disjoint Y.sites O.sites →
        (Y * O).Adds M 𝓛.Q.w 𝓛.γ (preimage 𝓛.Q.plane '' 𝒰) (p.2 / u.1.exp) (q.2 / u.1.exp) H e := by
  obtain ⟨c, c1, ex⟩ := 𝓛.exists_exp_le
  obtain ⟨ε, ε0, rfl⟩ : ∃ ε > 0, (4 + c) * ε = e := ⟨e / (4 + c), by positivity, by field_simp⟩
  have cε : 0 < c * ε := by positivity
  obtain ⟨R, l, Z, dZ, exps⟩ := X.exists_exponents f m o ε0
  obtain ⟨σ, h, σ0⟩ := ((h R (by linarith) ε ε0).and eventually_mem_nhdsWithin).exists
  obtain ⟨ζ, h, ζ0, ζε⟩ := (h.and (Ioc_mem_nhdsGT ε0)).exists
  obtain ⟨δ, h, δ0, δζ⟩ := (h.and (Ioc_mem_nhdsGT ζ0)).exists
  filter_upwards [F.isBaseOn σ0 ζ0, Ioc_mem_nhdsGT ζ0] with z F ⟨_, zζ⟩ y y0
  obtain ⟨s, ps, F⟩ := F y y0 δ δ0
  filter_upwards [eventually_plain δ0 σ, 𝓛.eventually_isBaseOn 𝒰 σ0 ζ0, tendsto_inv.eventually (Ioc_mem_nhdsGT ζ0)] with x pl base ⟨_, xζ⟩ X dX
  classical
  filter_upwards [F, 𝓛.sizeFilter_le_bases (Heights.eventually_isUpperBaseAt ∅), (𝓛.sizeFilter_le_bases.trans (bases_mono zζ)) <| h s _ {X, Z} ps
    ((pl _ fun _ => ⟨le_of_lt σ0, le_rfl⟩).mono δζ) (by simpa using ⟨dX.mono fun _ => l, dZ⟩)] with p F late h
  refine (Eventually.filter_mono (bases_mono xζ) h).mono fun q h => ((F.and h).of_le (by linarith)).mem.mono ?_
  rintro u ⟨i, F, h⟩ O Y M v r y g d T cT sT dT J w
  obtain ⟨Γ, le, off, rank, D⟩ := h O M (F O v r) (base u i g) T cT (subset_union_right.trans sT) dT Bool (fun _ => Y) J
    (fun _ => ⟨⟨X, by simp, y⟩, subset_sdiff.2 ⟨subset_union_left.trans sT, d⟩⟩)
    fun k => ⟨⟨(ValuedField.twist_le_twist l le_rfl).trans (w k).1.1, (w k).1.2⟩, (w k).2⟩
  have key {k v m} (t : 𝓛.Tests u {X, Z} v m ε) (b : ∀ z, m z ∈ Icc 0 H) : (Y * O).Descends M Γ v m (J k) ((4 + c) * ε) ((4 + c) * ε * (p.2 / u.1.exp)) := by
    refine fun τ τ0 => (D k v m ε t (fun z => ⟨(b z).1, (b z).2.trans l⟩) τ τ0).imp fun I ⟨a, b, c', s, n⟩ => ⟨a, b, c', by linarith, n.trans ?_⟩
    have := (y.valid.mul ‹_› d).rank_pos; have := rk_nonneg Γ; have := IsUpperBaseAt.pos late
    gcongr _ * (_ + ?_ * _); rw [← mul_div_assoc, le_div_iff₀ u.1.exp_pos]; grw [(ex u i).1]; nlinarith
  exact ⟨Γ, le, off, by simp only [div_mul_eq_mul_div, rank], fun k θ t => ⟨key (.inl ⟨rfl, ⟨θ, rfl⟩, ε0.le⟩) fun _ => t,
    fun U w => key (.inr ⟨rfl, Z, by simp, exps u i U w θ t⟩) (indicator_mem t U)⟩⟩

theorem hasModels (F : 𝓛.HasFrames) (F' : 𝓛.HasBaseFrames) (M : 𝓛.HasMultipliers) (Sp : 𝓛.HasSpectators) (P : 𝓛.SeesPoints) (X : 𝓛.HasExact) :
    𝓛.HasModels := by
  obtain ⟨c, c1, ex⟩ := 𝓛.exists_exp_le
  have T := moderate_tiny (99 + 2 * c)
  refine (T.trans <| T.trans <| M.matched.trans <| T.trans <| 𝓛.moderate_spanned.trans <| (M.fine F' P).trans <| F.seeded.trans T).mono ?_
  rintro η ζ η0 η1 ζ0 - ⟨h, -, hη, t₁, t, -, th, t₂, ξ, -, ξt, link, ε, -, εξ, t₃, ν, ζν, νε, spanned, τ, ζτ, τν, fine, ρ, ζρ, ρτ, seeded, t₄⟩ r lr 𝒰₀ f m A lA
  replace f := f.insert univ; replace m := forall_mem_insert.2 ⟨MeasurableSet.univ, m⟩
  have h0 := t₁.pos; have t0 := t₂.pos; have ε0 := t₃.pos; have ξ0 := ε0.trans_le εξ; have ν0 := ζ0.trans_le ζν; have τ0 := ζ0.trans_le ζτ
  have ρ0 := ζ0.trans_le ζρ
  have i1 : 1 ≤ η⁻¹ := (one_le_inv₀ η0).2 (by linarith)
  have cH : 2 * c * η⁻¹ ≤ h⁻¹ := by rw [← one_div h, le_div_iff₀ h0]; simpa using t₁.bound (2 * c) 1 0
  have b₁ := t₂.bound 99 7 1; have b₂ := t₃.bound 9 0 3; have b₃ := t₄.bound 2 0 2; have b₄ := t₃.bound 1 1 1; have b₅ := t₂.bound 99 0 1
  have b₆ := t₃.bound 9 0 1; have b₇ := t₄.bound 2 0 1
  have Hε := inv_anti₀ ε0 (by linarith : ε ≤ h); have Hν := Hε.trans (inv_anti₀ ν0 νε)
  grw [← inv_anti₀ ξ0 (ξt.trans th)] at b₄; generalize h⁻¹ = H at *
  simp only [pow_zero, pow_one, mul_one, one_mul] at b₁ b₂ b₃ b₄ b₅ b₆ b₇; grw [ξt] at b₂
  have iH : 2 * η⁻¹ ≤ H := by nlinarith only [cH, c1, i1]
  have cH' : c ≤ H := by nlinarith only [cH, c1, i1]
  have H1 : 1 ≤ H := by linarith
  have t3 : t ^ 3 ≤ t := pow_le_of_le_one t0.le (by linarith) (by simp)
  have L := Real.log_nonneg (le_trans ((one_le_inv₀ ζ0).2 (by linarith)) lr)
  have wide {x ε : ℝ} (h : x ∈ Icc η η⁻¹) (_ : H ≤ ε⁻¹) (_ : ε ≤ η) : x ∈ Icc ε ε⁻¹ := ⟨by linarith [h.1], by linarith [h.2]⟩
  filter_upwards [link H H1, Sp.adds F X f m H1 (pow_pos t0 3), Ioc_mem_nhdsGT ζ0, seeded H (by positivity) r (le_trans (inv_anti₀ ζ0 ζρ) lr) (ρ / (1 + r.log))
    (by positivity) (by grw [← H1]; field_simp; simp)] with z link adds ⟨z0, zζ⟩ seeded y y0
  filter_upwards [link, seeded y y0, fine (insert univ 𝒰₀) A (wide lA Hν (by linarith)), eventually_mem_nhdsWithin] with δ link seeded fine δ0
  obtain ⟨x, exact, ⟨_, xν⟩, block, adds, W, dW, fine⟩ := ((X.frequently f m).and_eventually <|
    (tendsto_inv.eventually (Ioc_mem_nhdsGT ν0)).and <| (eventually_isBlock δ0 (η0.le.trans lA.1)).and <| (adds y y0).and fine).exists
  refine ⟨_, block, fun a s D la ps ⟨d, d0, n, l, seed⟩ dD => ?_⟩
  have a0 (i) : a i ∈ Icc 0 H := ⟨η0.le.trans (la i).1, by linarith [(la i).2]⟩
  replace seeded := seeded a s (fun i => ⟨by grw [τν, νε]; linarith [(la i).1], (a0 i).2⟩) (ps.mono (by rw [← mul_div_assoc]; gcongr; linarith))
    ⟨d, d0, n, (div_le_self ρ0.le (by linarith)).trans (by linarith), seed⟩
  replace ps := ps.mono (div_le_self ζ0.le (by linarith))
  have dX := ((dD.mul dW).mul ps.degrees).mono (b := fun i => a i + 3 * ν) fun _ => by linarith
  filter_upwards [seeded, adds (dX.mono fun i => by linarith [(la i).2]), 𝓛.sizeFilter_le_bases (Heights.eventually_isUpperBaseAt {D * prod S j s}),
    𝓛.sizeFilter_le_bases (link (ps.mono (by linarith)) (ps.mono (by linarith)) (dD.mono fun _ => by linarith) ((dD.mul dW).mono fun _ => by linarith)
      (Degrees.one.mono (b := fun _ => 0) fun _ => le_rfl) a0 (zero_le_one.trans H1))] with p seeded adds (late : IsUpperBaseAt ..) link
  obtain ⟨q, exact, adds, highIterateCombination_smul, fine⟩ := (exact.and_eventually <| adds.and <| (Heights.eventually_isUpperBaseAt {p.1 * (D * prod S j W * prod S j s)}).and <|
    fine (fun i => wide (la i) Hν (by linarith)) (ps.mono ζτ) ((late.degrees.mul dD).mono fun _ => by linarith)).exists
  refine ((((seeded.and adds).and link).and fine).of_le (by linarith)).mem.mono ?_
  rintro u ⟨i, ⟨⟨seeded, adds⟩, link⟩, fine⟩ N n red
  obtain ⟨M, g⟩ := exact u i
  obtain ⟨D', d', -, rD⟩ := 𝓛.exists_holds u dD.over countable_empty
  obtain ⟨Y', y', eY'⟩ := d'.exists_mul_plain W
  obtain ⟨Y₁, y₁, e₁⟩ := y'.exists_mul_plain s
  obtain ⟨Y, vY, dY, -, eY⟩ := Space.exists_off (congrFun y₁.valid.rank_toSample) y₁.valid.rank_pos g.valid.countable
  have hY : 𝓛.Holds u _ Y := ⟨vY, eY ▸ y₁.lattice⟩
  obtain ⟨O, o, dO, rO⟩ := 𝓛.exists_holds u late.over (g.valid.countable.union (vY.countable.union d'.valid.countable))
  simp only [disjoint_union_left] at dO; obtain ⟨d₁, d₂, d₃⟩ := dO
  obtain ⟨N₀, n₀, e₀⟩ := (o.mul d' d₃.symm).exists_mul_plain s
  obtain ⟨max, hulls, matched⟩ := fine g (o.mul d' d₃.symm)
  have yo := hY.mul o d₂; have d₄ := dY.symm.union_left d₁.symm; have yom := yo.mul g.toHolds d₄
  have E₁ : (Y * O).toSample₂ = O.toSample₂ * (Y'.toSample₂ * 𝓛.plain u s) := by rw [Space.toSample_mul vY o.valid d₂, eY, e₁, mul_comm]
  have E₂ : M.toSample₂ * 𝓛.plain u W * ((O * D').toSample₂ * 𝓛.plain u s) = (Y * O * M).toSample₂ := by
    rw [Space.toSample_mul yo.valid g.valid d₄, E₁, eY', Space.toSample_mul o.valid d'.valid d₃.symm]; ac_rfl
  rw [E₂] at hulls matched; rw [← e₀] at max; rw [Space.toSample_mul o.valid d'.valid d₃.symm] at e₀
  have := late.pos; have := g.pos; have := (a0 0).1; have := (a0 1).1
  have b0 : u.1.exp * a 0 ∈ Icc 0 H := ⟨by positivity, by grw [(ex u i).1, (la 0).2]; linarith⟩
  have A0 : A ∈ Icc 0 H := ⟨η0.le.trans lA.1, by linarith [lA.2]⟩
  have lε (i) := wide (la i) Hε (by linarith)
  have bal := (seeded _ (rO.mul (𝓛.reduces_plain u s))).mono (θ' := 1) (by grw [τν, νε]; linarith) τν
  obtain ⟨hulls, matched⟩ := (adds o.valid rO hY g d₂).descend yo.valid g.valid d₄ (by positivity) (by positivity) H1 ⟨t0, by linarith⟩ (a0 1) b0
    ⟨univ, mem_insert .., rfl⟩
    (by
      rw [E₁, mul_comm Y'.toSample₂, ← mul_assoc]
      convert y'.lattice.balancedAt (bal.mono H1 (by linarith : ν ≤ t ^ 3)) using 1; field_simp)
    (by
      rw [mul_comm _ q.1, mul_comm _ p.1] at yom
      refine Spanned.mono (spanned i highIterateCombination_smul (Finset.mem_singleton_self _) xν lε ((late.degrees.mul dX).mono fun _ => by linarith) yom.lattice
        (hulls.balancedAt yom.valid g.pos ⟨one_pos, H1.trans Hν⟩ (a0 · |>.1) ?_) yom) yom.valid (by positivity) (by linarith)
      have : ε ≤ u.1.exp := le_of_mul_le_mul_right (by nlinarith only [(ex u i).2, cH', ε0, (by linarith : H * ε ≤ 1)]) (one_pos.trans_le c1)
      grw [← this, ← (lε 0).1, ← (lε 1).1]; apply le_of_eq; field_simp)
    (hulls.mono Hν (by linarith)) (matched.mono Hν (by linarith)) A0
  have b := bal.mono H1 (νε.trans εξ)
  have pw (n) (_ : n ≤ 7) : H ^ n * t ≤ H ^ 7 * t := by gcongr
  have := pw 0 (by simp); have := pw 6 (by simp); have : H ^ 1 * t ≤ H ^ 4 * t := by gcongr; simp
  rw [E₁] at hulls matched
  obtain ⟨hulls, matched⟩ := (link ((mul_one p.1).symm ▸ o) d' y' (by simpa using b) (by simpa using b)).numbers (e := 2 * H ^ 4 * t) hulls matched
    (by positivity) (by linarith) (by rw [← mul_div_assoc, le_div_iff₀ u.1.exp_pos]; grw [(ex u i).1, (by linarith : c ≤ 2 * H)]; linarith)
    (by positivity) H1 (a0 1).2 b0.2 A0
  rw [← mul_assoc, ← e₀] at hulls matched
  have sub := image_mono (f := preimage 𝓛.Q.plane) (subset_insert univ 𝒰₀)
  refine ⟨.congr ⟨hulls.mono (by linarith) (by linarith) sub, max.mono (by linarith) (by linarith) sub, matched.mono (by linarith) (by linarith)⟩
    n₀.valid n (e₀ ▸ (rO.mul rD).mul (𝓛.reduces_plain u s)) red, ?_⟩
  rw [mul_assoc] at red
  exact (spanned i late (Finset.mem_singleton_self _) (zζ.trans ζν) lε ((dD.mul ps.degrees).mono fun _ => by linarith)
    (M := O.toSample₂ * 𝓛.plain u s * D'.toSample₂) (by rw [mul_comm D, ← mul_assoc]; exact ((rO.mul (𝓛.reduces_plain u s)).mul rD).isLattice)
    (d'.lattice.balancedAt (bal.mono le_rfl (le_mul_of_one_le_left ν0.le (one_le_pow₀ (H1.trans Hε))))) ⟨n, red.isLattice⟩).mono n
    (by positivity) (by linarith)

end RankTwoForms.Heights.Legs
