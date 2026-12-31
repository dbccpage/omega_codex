import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Distributions.Defs
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Distributions.Interpolation
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Values.Exchange

set_option linter.unusedSectionVars false
namespace SteinbergRankThree.Separation.Exhaust
open GaussianFoundations Maass Maass.Adic Coordinates Filter Topology Matrix MeasureTheory Set

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {σ : Scale} {K : Lin} [Tensor K] [Complete K]
  {𝒜 : Adic σ F K} {z : Fin 3 → F} {U c : Set Addr} {B t w : ℝ} {x : Unit → K.M}

variable (𝒜) in
theorem eventually_fresh {S : Set Site} (h : S.Countable) : ∀ᶠ T in jetDualFilter 𝒜, Disjoint S T.chart.sites :=
  mem_iInf_of_mem S <| mem_iInf_of_mem h <| mem_iInf_of_mem ∅ <| mem_iInf_of_mem isCompact_empty <| mem_iInf_of_mem 0 fun _ m => m.1

variable (𝒜) in
theorem eventually_thick (h : IsCompact U) (t : ℝ) : ∀ᶠ T in jetDualFilter 𝒜, ∀ u ∈ U, t ≤ T.thick u :=
  mem_iInf_of_mem ∅ <| mem_iInf_of_mem countable_empty <| mem_iInf_of_mem U <| mem_iInf_of_mem h <| mem_iInf_of_mem t fun _ m => m.2

theorem nonempty_jets {A : Addr → ℝ} (p : 0 < A 0) (m) (i : σ) : Nonempty (jetsOf m (σ.N i) A) :=
  ⟨(0, 0), by simp [jetsOf, p, σ.N_pos]⟩

theorem exists_jetDual {S : Set Site} (s : S.Countable) (h : IsCompact U) (t : ℝ) : ∃ T : JetDual 𝒜, Disjoint S T.chart.sites ∧ ∀ u ∈ U, t ≤ T.thick u := by
  obtain ⟨f, one, -, supp, -⟩ := exists_continuous_one_zero_of_isCompact (h.insert 0) isClosed_empty (disjoint_empty _)
  have a := (IsThickness.of_support f.continuous supp).const_mul (c := max t 1) (by positivity)
  have p : 0 < max t 1 * f 0 := by simp [one (mem_insert ..)]
  have (i : σ) := (a.finite_jets (stdLevel σ i) (σ.N i)).fintype
  obtain ⟨R, d, full⟩ := 𝒜.exists_chart (ι := fun i => jetsOf (stdLevel σ i) (σ.N i) fun u => max t 1 * f u)
    (by simpa using a.poly_ncard_jets (isLevel_stdLevel σ).poly) (.of_forall fun i => nonempty_jets p _ i) s
  exact ⟨⟨_, a, p, R, full⟩, d, fun u m => by simp [one (mem_insert_of_mem _ m)]⟩

instance : (jetDualFilter 𝒜).NeBot := by
  let J := {p : Set Site × Set Addr × ℝ // p.1.Countable ∧ IsCompact p.2.1}
  have : Nonempty J := ⟨(∅, ∅, 0), by simp⟩
  have : IsDirectedOrder J := ⟨fun a b => ⟨⟨a.1 ⊔ b.1, a.2.1.union b.2.1, a.2.2.union b.2.2⟩, le_sup_left (a := a.1), le_sup_right (b := b.1)⟩⟩
  choose T h using fun p : J => exists_jetDual (𝒜 := 𝒜) p.2.1 p.2.2 p.1.2.2
  refine Tendsto.neBot (f := T) (x := atTop) ?_
  simp only [jetDualFilter, tendsto_iInf, tendsto_principal]
  exact fun S s U u t => (eventually_ge_atTop (⟨(S, U, t), s, u⟩ : J)).mono fun p l =>
    ⟨(h p).1.mono_left l.1, fun v m => l.2.2.trans ((h p).2 v (l.2.1 m))⟩

section
variable (T : JetDual 𝒜) (g : Addrˣ)

theorem bounded_proj (c t) : Bounded (T.projMat g c t) := .of_le_one fun i p q => by
  rw [JetDual.projMat, diagonal_apply]; split_ifs <;> simp

theorem proj_transpose (c t i) : (T.projMat g c t i)ᵀ = T.projMat g c t i := diagonal_transpose _

theorem proj_eq_self (m : x ∈ (T.proj g c t).range) : T.proj g c t x = x := by
  obtain ⟨y, -, rfl⟩ := Lin.Map.mem_image.1 m
  rw [JetDual.proj, 𝒜.op_op _ (bounded_proj ..) (bounded_proj ..)]
  congr 2; ext1 i
  rw [JetDual.projMat, diagonal_mul_diagonal]; congr; ext; split_ifs <;> simp

variable (z) in
noncomputable abbrev rows (w : ℝ) (i : σ) : Matrix (T.Jet i) (Idx (stdLevel σ) w i) F :=
  jetRows z 0 (stdLevel σ) w (fun i => jetsOf (stdLevel σ i) (σ.N i) T.thick) i

theorem bounded_rows (hz : LinearIndependent ℚ_[ℓ] z) (w) : Bounded (rows z T w) :=
  bounded_jetRows hz (isLevel_stdLevel σ).poly fun _ _ m => m.1

open Classical in
theorem proj_rows (c t i y p) : ((T.projMat g c t i * rows z T w i) *ᵥ y) p =
    if addr p.1.1 * g ∈ c ∧ (p.1.2.degree : ℝ) < t * σ.N i then (shifted (site z (matL p.1.1)) (poly z i y)).coeff p.1.2 else 0 := by
  rw [← mulVec_mulVec, JetDual.projMat, mulVec_diagonal, jetRows_mulVec]; simp

theorem tendsto_share {d : σ → ℕ} {r : ℝ} (h : Tendsto (fun i => d i / (unitDeg (stdLevel σ) i : ℝ) ^ 3) σ.𝒰 (𝓝 r)) :
    Tendsto (fun i => (d i / Fintype.card (T.Jet i) : ℝ)) σ.𝒰 (𝓝 (r / mass T.thick)) := by
  refine (h.div (T.isThickness.tendsto_ncard_jets (isLevel_stdLevel σ)) (mass_pos T.isThickness T.pos).ne').congr fun i => ?_
  have := σ.N_pos i; have := (Fact.out : ℓ.Prime).pos
  rw [Pi.div_apply, div_div_div_cancel_right₀ (by unfold unitDeg; positivity)]; simp

theorem mass_le_rk {β : Addr → ℝ} (b : IsThickness β) (h : ∀ u, 0 < β u → u * g ∈ c ∧ β u ≤ t ∧ t ≤ T.thick u) :
    mass β / mass T.thick ≤ rk (T.proj g c t).range := by
  classical
  let s (i : σ) : Finset (T.Jet i) := {p | addr p.1.1 * g ∈ c ∧ (p.1.2.degree : ℝ) < t * σ.N i}
  have e : T.projMat g c t = fun i => coords F (s i) := by ext1 i; simp [JetDual.projMat, Adic.coords, s]
  rw [JetDual.proj, e]
  refine le_of_tendsto_of_tendsto' (tendsto_share T (b.tendsto_ncard_jets (isLevel_stdLevel σ))) (𝒜.tendsto_coords T.chart s) fun i => ?_
  rw [show rk (𝒜.top T.chart) = 1 by simp [T.full], one_mul]
  gcongr
  rw [← Finset.card_map (.subtype _), ← ncard_coe_finset]
  refine ncard_le_ncard (fun p ⟨m, d⟩ => ?_) (Finset.finite_toSet _)
  obtain ⟨a, l, k⟩ := h _ (pos_of_mul_pos_left (d.trans_le' (by positivity)) (by positivity))
  grw [l] at d
  exact Finset.mem_map_of_mem (.subtype _) (a := ⟨p, m, by grw [← k]; exact d⟩) (Finset.mem_filter.2 ⟨Finset.mem_univ _, a, d⟩)

end

theorem eventually_volume (g : Addrˣ) (o : IsOpen c) (p : 0 < t) :
    ∀ᶠ T in jetDualFilter 𝒜, (mass T.thick)⁻¹ * volume.real c * t ^ 3 / (12 * modulus g ^ 3 / density) ≤ rk (T.proj g c t).range := by
  obtain e | n := eq_or_ne (volume.real c) 0
  · simp [e]
  obtain ⟨n, fin⟩ := ENNReal.toReal_ne_zero.1 n
  obtain ⟨U, sub, cU, big⟩ := o.exists_lt_isCompact (ENNReal.half_lt_self n fin)
  obtain ⟨f, one, zero, supp, range⟩ := exists_continuous_one_zero_of_isCompact cU o.isClosed_compl (disjoint_compl_right_iff_subset.2 sub)
  have a := IsThickness.of_support f.continuous supp
  have := density_pos; have := modulus_pos g
  have l : density * (volume.real c / 12) ≤ mass f := by
    have half : volume.real c / 2 ≤ volume.real U := by simpa [Measure.real] using ENNReal.toReal_mono cU.measure_ne_top big.le
    have k := setIntegral_le_integral (s := U) a.integrable_cube (.of_forall fun _ => by positivity)
    rw [setIntegral_congr_fun cU.measurableSet (g := fun _ => 1 / 6) fun u m => by simp [one m], setIntegral_const, smul_eq_mul] at k
    unfold mass; gcongr; linarith
  filter_upwards [eventually_thick 𝒜 (supp.isCompact.image (continuous_mul_const g⁻¹.1)) t] with T h
  have := mass_pos T.isThickness T.pos
  grw [← mass_le_rk T g ((a.comp_mul g).const_mul p.le), mass_const_mul _ p.le, mass_comp_mul, ← l]
  · exact le_of_eq (by field_simp)
  · intro u pos
    have n := right_ne_zero_of_mul pos.ne'
    exact ⟨not_not.1 fun m => n (zero m), mul_le_of_le_one_right p.le (range _).2, h u ⟨_, subset_tsupport _ n, by simp⟩⟩

variable (σ K) in
theorem exists_inject (h : IsCompact U) (B : ℝ) : ∃ C, ∀ {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F]
    {𝒜 : Adic σ F K} (T : JetDual 𝒜) {z : Fin 3 → F}, LinearIndependent ℚ_[ℓ] z → HasBoundedDistortion z B → ∀ (g : Addrˣ) (c : Set Addr),
      (∀ u ∈ c, ∀ v ∈ c, (u - v) * g⁻¹.1 ∈ U) → ∀ t > 0, (T.proj g c t).range ⊓ T.null z (C * t) = ⊥ := by
  classical
  obtain ⟨C, -, k⟩ := exists_jets (stdLevel σ) h B
  refine ⟨C, fun {F} _ _ _ 𝒜 T z ind hz g c near t p => eq_bot_iff.2 fun x m => ?_⟩
  have (i : σ) := nonempty_jets T.pos (stdLevel σ i) i
  obtain ⟨f, k⟩ := skolem.1 <| (k hz t p {a | addr a * g ∈ c} fun a x b y => by simpa [sub_mul] using near _ x _ y).mono fun i k =>
    Classical.skolem.1 fun q : T.Jet i => k (fun r => if r = q.1 then 1 else 0) fun _ => by split_ifs <;> simp
  let L (i : σ) : Matrix _ (T.Jet i) F := .of fun u q => polyInverse z (stdLevel σ) (C * t) i (f i q) u
  have bL : Bounded L := Values.bounded_of_columns fun q =>
    hz.moderate_polyInverse (isLevel_stdLevel σ).poly (f := fun i => f i (q i)) (tame_iff.2 ⟨_, k.mono fun i k => (k _).2.1⟩) _
  have e : ∀ᶠ i in σ.𝒰, (L i)ᵀ * (rows z T (C * t) i)ᵀ * T.projMat g c t i = T.projMat g c t i := k.mono fun i k => by
    rw [← proj_transpose, ← transpose_mul, ← transpose_mul, ← Matrix.mul_assoc]
    congr 1; ext r q
    refine (proj_rows T g c t i (polyInverse z _ _ i (f i q)) r).trans ?_
    rw [hz.poly_polyInverse (k q).1, JetDual.projMat, diagonal_apply]
    by_cases h : addr r.1.1 * g ∈ c ∧ (r.1.2.degree : ℝ) < t * σ.N i
    · simp [h, (k q).2.2 _ h.1 r.2.1 _ h.2, Subtype.ext_iff]
    · simp [h]
  have b := bL.transpose.mul (bounded_rows T ind _).transpose
  have zero : x ∈ 𝒜.ker T.chart (Kills fun i => (L i)ᵀ * (rows z T (C * t) i)ᵀ) :=
    𝒜.ker_mono _ (fun y _ n => by simpa [Kills] using bL.transpose.null n) m.2
  rw [𝒜.ker_kills _ b] at zero
  have fix := proj_eq_self T g m.1
  rw [JetDual.proj] at fix
  rw [← fix, ← 𝒜.op_congr _ e, ← 𝒜.op_op _ b (bounded_proj ..), fix]
  exact Lin.Map.mem_preimage.1 zero.2

theorem eventually_onto (ind : LinearIndependent ℚ_[ℓ] z) (hz : HasBoundedDistortion z B) (g : Addrˣ) (o : IsOpen c) (n : c.Nonempty) (p : 0 < w) :
    ∀ᶠ T in jetDualFilter 𝒜, ∃ t, exc (T.proj g c t).range (T.null z w) = (mass T.thick)⁻¹ * w ^ 3 := by
  have lev := isLevel_stdLevel σ
  obtain ⟨u, m⟩ := n
  obtain ⟨U, nhd, sub, cU⟩ := local_compact_nhds ((o.preimage (continuous_mul_const g.1)).mem_nhds (x := u * g⁻¹.1) (by simpa))
  obtain ⟨C, cC, net⟩ := exists_compact_matL ((continuous_add_const (u * g⁻¹.1)).tendsto' 0 _ (zero_add _) nhd)
  obtain ⟨r, small⟩ := (cC.image (f := fun (a : M3 ℚ_[ℓ]) (j : Fin 3) => (a j : Row)) (by fun_prop)).isBounded.exists_norm_le
  obtain ⟨t, big⟩ := exists_gt (81 * (B ^ 2 * r) ^ 3 * w)
  filter_upwards [eventually_thick 𝒜 cU t] with T thick
  obtain ⟨L, bL, e⟩ := exists_leftInverse (a := fun i => T.projMat g c t i * rows z T w i) fun y _ k => by
    refine (hz.faint_poly lev.poly).1 (hz.faint_of_vanishes lev.poly big (ofDegree_poly z y)
      (((tendsto_pow_atTop_atTop_of_one_lt RowVol.one_lt).comp lev.tendsto).eventually_ge_atTop r) (ζ := 0) (A := U.indicator fun _ => t) (fun b => ?_)
      (vanishes_iff.2 fun C => (k C).mono fun i k a m n d => ?_))
    · obtain ⟨a, x, y⟩ := net (-(u * g⁻¹.1)) (-b)
      refine ⟨a, by rw [indicator_of_mem (by simpa using x)], fun j => le_trans ?_ ((norm_le_pi_norm _ j).trans (small _ ⟨_, y, rfl⟩))⟩
      rw [norm_sub_rev, sub_eq_add_neg]; rfl
    · have x : addr a ∈ U := mem_of_indicator_ne_zero (left_ne_zero_of_mul (d.trans_le' (Nat.cast_nonneg _)).ne')
      rw [indicator_of_mem x] at d
      have := k ⟨(a, n), m, by grw [← thick _ x]; exact d⟩
      beta_reduce at this
      rw [proj_rows, ite_eq_left ⟨sub x, d⟩] at this
      simpa using this
  have bE := (bounded_proj T g c t).mul bL.transpose
  have bJ := (bounded_rows T ind w).transpose
  have e : ∀ᶠ i in σ.𝒰, (rows z T w i)ᵀ * (T.projMat g c t i * (L i)ᵀ) = 1 := e.mono fun i e => by
    simpa [proj_transpose, Matrix.mul_assoc] using congr($eᵀ)
  have top : (T.proj g c t).range ⊔ T.null z w = ⊤ := eq_top_iff.2 fun x _ => by
    have all : x ∈ 𝒜.top T.chart := by simp [T.full]
    refine Lin.Sub.mem_sup.2 ⟨𝒜.op T.chart (fun i => T.projMat g c t i * (L i)ᵀ * (rows z T w i)ᵀ) x, ?_, _, ?_, add_sub_cancel ..⟩
    · simp_rw [Matrix.mul_assoc]
      exact Lin.Map.mem_image.2 ⟨_, trivial, 𝒜.op_op _ (bounded_proj ..) (bL.transpose.mul bJ) x⟩
    · nth_rw 1 [← 𝒜.op_one _ all, ← Lin.Map.sub_apply, ← 𝒜.op_sub _ .one (bE.mul bJ)]
      refine 𝒜.op_mem_ker _ (Bounded.one.sub (bE.mul bJ)) (isCond_kills bJ) (P := fun _ => True) (fun y _ _ => Null.zero.congr (e.mono fun i e => ?_))
        (by rwa [𝒜.ker_eq_top _ fun _ _ => trivial])
      rw [mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc, e]; simp
  have (i : σ) := nonempty_jets T.pos (stdLevel σ i) i
  refine ⟨t, ?_⟩
  rw [exc, top, JetDual.null, 𝒜.rk_ker _ (isCond_kills bJ), T.full,
    Values.share_of_section bE e (tendsto_share T (by simpa only [Nat.cast_pow] using (hasSize_idx lev.poly p.le).tendsto))]
  simp [inv_mul_eq_div]

end SteinbergRankThree.Separation.Exhaust
