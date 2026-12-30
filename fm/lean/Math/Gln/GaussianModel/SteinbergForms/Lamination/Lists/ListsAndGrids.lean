import Gln.GaussianModel.SteinbergForms.Lamination.Lists.LowerBounds
import Gln.GaussianModel.SteinbergForms.Lamination.Cells.Frames
import Gln.GaussianModel.SteinbergRankThree.Lamination.FrameRank.Tilings

noncomputable section
namespace SteinbergForms.Lam.Lists
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam Function Filter Topology Finset MeasureTheory
open SteinbergRankThree (AdicField)
open SteinbergRankThree.Lam.Lists (Tiling exists_tiling)
open Cell (cube)
open scoped Pointwise

variable [Datum] {σ : Scale} {ι κ : Type} [Fintype ι] [Fintype κ] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {S : Finset Hs₂}

theorem Interpolates.le_excess_frames {T : ι → Frame K 𝔾 Point} {A} (h : Interpolates σ S (fun b e => (T b).width e / rate) A) (m : ∀ b, T b ∈ frames K)
    (d : Pairwise fun a b => Disjoint (T a).sites (T b).sites) {ψ : κ → ι → Gd → Finset Width} (s : ∀ k b, IsStepFunctionCorners (G := 𝔾) (ψ k b))
    (l : ∀ k b u, ∀ t ∈ ψ k b u, t ≤ A b) (packed : Packed ψ) (φ : κ → ι → Cell 𝔾) (e : ∀ k b u, ∀ t ∈ ψ k b u, (u, t) ∈ φ k b) {X}
    (x : ∀ k, ∀ p ∈ S, X ≤ ⨆ b, (T b).K (point p) (φ k b)) : #S * ∑ k, ∏ b, ((T b).unit * staircaseArea (G := 𝔾) (ψ k b)) ≤ exc (⨅ b, (T b).space) X := by
  classical
  choose F g r using m
  obtain rfl := funext r
  simp only [Frame.translate_width, Framing.frame_width, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ rate_pos.ne'] at h
  refine le_trans (le_of_eq ?_) (h.le_excess_prod_frames F d (ψ := fun k b u => ψ k b ((g b)⁻¹ * u)) (fun k b => (s k b).comp (.mulLeft (g b)⁻¹)) (fun _ _ _ => l _ _ _)
    (fun k k' u δ v a b => packed k k' _ δ v a (by simpa only [mul_assoc] using b))
    fun k p m => (x k p m).trans (iSup_mono fun b => Label.Source.sub_mono _ (cellKer_anti fun x h => (Cell.mem_translate (G := 𝔾)).2 (e k b _ x.2 h))))
  simp only [staircaseArea, fun k b => integral_mul_left_eq_self (μ := volume) (fun u => mass 𝔾 (ψ k b u)) (g b)⁻¹]; rfl

theorem eq_one_of_sparse {V} (s : Sparse 2 V) {u c δ} (a : u * c ∈ V) (b : u * toTranslationGroup δ * c ∈ V) (v : δ ∈ vertexGroup) : δ = 1 := by_contra fun n => by
  obtain ⟨z, m⟩ := exists_vertices
  obtain ⟨j, l⟩ := s u c b (by simpa using a) n z
  rw [map_one, Pi.one_apply, one_smul] at l
  exact one_lt_two.not_ge (l.trans_eq ((spread_eq_one_of_mem (mem_region_pi.1 m j)).2 (mem_region_pi.1 ((mem_vertexGroup m).1 v) j)))

variable (K) in
theorem _root_.SteinbergForms.Lam.eventually_grids : ∀ᶠ V in (𝓝 (1 : 𝔾)).smallSets, ∀ {ψ : Cell 𝔾}, ψ.supp ⊆ V → ∃ δ > 0, ∃ w : ℝ, ∀ t : Width, t.Pos →
    ∀ T ∈ frames K, w • t ≤ T.width → ∃ n : ℕ, δ * 𝔾.vol (T.width / t) ≤ n ∧
      ∀ ε > 0, ∃ x : Fin n → Point, T.unit * (n * (t • ψ).area) ≤ exc T.space (univ.inf fun j => T.K (x j) (t • ψ)) + ε := by
  obtain ⟨M, -, H⟩ := exists_takesJets σ packs_chi
  obtain ⟨r, pr, H⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 (H _ (half_lt_self chi_pos))
  filter_upwards [eventually_sparse 2] with V sparse ψ small
  obtain ⟨p, l⟩ := exists_gt ‖ψ.peak‖
  have := (norm_nonneg _).trans_lt l; have := chi_pos; have := rate_pos
  refine ⟨∏ _ : Fin 2, m.factorial * (chi / 2) / (p * rate) ^ m, by positivity, p * rate / r + 1, fun t pt T mem wide => ?_⟩
  choose Z c H using fun e => @H (p * rate * t e / T.width e) ⟨by have := pt e; have := T.width_pos e; positivity, by
    rw [div_lt_comm₀ (T.width_pos e) pr, mul_div_right_comm]; exact (mul_lt_mul_of_pos_right (lt_add_one _) (pt e)).trans_le (wide e)⟩
  replace H := Interpolates.pi (w := fun _ e => T.width e / rate) (a := fun _ => (t • ψ).peak) fun e =>
    H e () (k := 0) (by simp) (by simp) (by simp) (fun _ => by simpa using div_pos (T.width_pos e) rate_pos) <| by
      have := T.width_pos e
      rw [Cell.peak_scale pt]; exact (mul_lt_mul_of_pos_left ((Width.le_norm _ e).trans_lt l) (pt e)).trans_eq (by simp; field_simp)
  refine ⟨#(Fintype.piFinset Z), ?_, fun _ e => ⟨fun j => point ((Fintype.piFinset Z).equivFin.symm j), le_add_of_le_of_nonneg ?_ e.le⟩⟩
  · rw [Fintype.card_piFinset, Nat.cast_prod, DimGroup.vol, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun e _ => ?_) fun e _ => ?_ <;> have := pt e <;> have := T.width_pos e <;> rw [Pi.div_apply]
    · positivity
    · grw [c e]; simp only [div_pow, mul_pow]; exact le_of_eq (by field_simp)
  refine le_of_tendsto (x := 𝓝[>] 0) (tendsto_nhdsWithin_of_tendsto_nhds (((t • ψ).tendsto_area_lower.const_mul _).const_mul _))
    (eventually_nhdsWithin_of_forall fun δ d => ?_)
  obtain ⟨s, h, i, -, a, -⟩ := exists_stair ((t • ψ).inside_lower d)
  have v {u} : (s u).Nonempty → u * 1 ∈ V := fun ⟨c, k⟩ => (mul_one u).symm ▸ small (ψ.supp_scale_subset t (Cell.mem_supp (i u c k)))
  have := H.le_excess_frames (T := fun _ => T) (κ := Unit) (fun _ => mem) Subsingleton.pairwise (fun _ _ => h) (fun _ _ u c k => Cell.le_peak (i u c k))
    (fun _ _ u δ k a b => ⟨rfl, funext fun j => eq_one_of_sparse sparse (v (a j)) (v (b j)) (k j)⟩) _ (fun _ _ => i)
    (X := univ.inf fun j => T.K (point ((Fintype.piFinset Z).equivFin.symm j)) (t • ψ))
    fun _ p k => inf_le_of_le (mem_univ ((Fintype.piFinset Z).equivFin ⟨p, k⟩)) (by simp)
  rw [iInf_const, Fintype.sum_unique, Fintype.prod_unique, mul_left_comm] at this
  exact le_trans (by have := T.unit_pos; gcongr) this

variable [Complete K]

theorem le_excess_jets_of_tiling {Y U : Set Gd} {ε : ℝ} (P : Tiling (G := 𝔾) Y⁻¹ U ε) (y : IsDomain Y) {𝓢 : Frames K 𝔾 Point} (f : 𝓢.frames ⊆ frames K)
    (sparse : Sparse 2 𝓢.nhd) {T L} {α A B : ι → Cell 𝔾} (star : 𝓢.IsStar T L α) {τ υ : Width} (pτ : τ.Pos) (lt : ∀ e, τ e < υ e) (inside : ∀ i, (A i).Inside (B i))
    (le : ∀ i, B i ≤ α i) (graphs : ∀ k i, InGraphs (α i) (υ • cube (P.ρ k)) (B i))
    (h : Interpolates σ S (fun b e => (Option.elim b T L).width e / rate) fun b => b.elim τ fun i => (B i).peak) :
    T.unit * (#S * 𝔾.vol τ * ∑ k, volume.real (P.C k)) * ∏ i, ((L i).unit * (A i).area) ≤ exc (T.space ⊓ univ.inf fun i => (L i).space)
      (⨅ k : Fin P.n × S, (univ.sup fun i => T.D (L i) (α i)) ⊔ T.K (P.x k.1 • point k.2) (υ • cube (P.ρ k.1))) := by
  choose s stair mem _ area _ using fun i => exists_stair (inside i)
  let ψ (k) (b : Option ι) : Gd → Finset Width := b.elim (plateau (G := 𝔾) (P.C k) τ) fun i u => s i (u * (P.x k)⁻¹)
  rw [show (T.space ⊓ univ.inf fun i => (L i).space) = ⨅ b, (Option.elim b T L).space by simp [iInf_option, inf_univ_eq_iInf]]
  refine le_trans ?_ (h.le_excess_frames (ψ := ψ) ?_ ?_ (fun k b => ?_) (fun k b u t i => ?_) (fun k k' u l v a b => ?_)
    (fun k b => (b.elim (υ • cube (P.ρ k)) B).about (P.x k)) (fun k b u t i => ?_) fun k p m => iInf_le_of_le (k, ⟨p, m⟩) ?_)
  · have e (i) (x : Gd) : staircaseArea (G := 𝔾) (fun u => s i (u * x)) = staircaseArea (s i) := integral_mul_right_eq_self (fun u => mass 𝔾 (s i u)) x
    have := T.unit_pos; have := 𝔾.vol_pos pτ
    refine (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => mul_nonneg (L i).unit_pos.le (A i).area_nonneg)
      fun i _ => mul_le_mul_of_nonneg_left (area i) (L i).unit_pos.le) (by positivity)).trans_eq ?_
    simp only [Fintype.prod_option, ψ, Option.elim, e, ← sum_mul, ← mul_sum, staircaseArea_plateau (G := 𝔾) (P.compact _).measurableSet pτ.le]
    ring
  · rintro (_ | i); exacts [f star.mem, f (star.fits i).mem]
  · rintro (_ | i) (_ | j) n; exacts [(n rfl).elim, star.root j, (star.root i).symm, star.leaves (mt (congrArg _) n)]
  · cases b; exacts [.plateau (G := 𝔾) (P.compact k).measurableSet (P.compact k) .rfl τ, (stair _).comp (.mulRight (P.x k)⁻¹)]
  · cases b; exacts [(mem_plateau.1 i).2.le, Cell.le_peak (mem _ _ _ i)]
  · have A := plateau_nonempty.1 (a none); have B := plateau_nonempty.1 (b none)
    have e : l none = 1 := inv_eq_one.1 (y.packs (P.subset k A) (inv_mem (v none)) (by simpa using P.subset k' B))
    obtain rfl : k = k' := P.disjoint.eq (Set.not_disjoint_iff.2 ⟨_, A, by simpa [e] using B⟩)
    have s {i u} : (s i u).Nonempty → u ∈ 𝓢.nhd := fun ⟨t, h⟩ => (star.fits i).small (Cell.mem_supp (le i (mem i u t h)))
    exact ⟨rfl, funext (Option.rec e fun i => eq_one_of_sparse sparse (s (a i)) (s (b i)) (v i))⟩
  · refine Cell.mem_about.2 ?_
    cases b
    · obtain ⟨c, rfl⟩ := mem_plateau.1 i
      exact (Cell.mem_scale_cube (pτ.mono fun e => (lt e).le)).2 ⟨pτ, fun e => by rw [P.eq_one k u c, mul_one]; exact lt e⟩
    · exact mem _ _ _ i
  · have e := (T.K_smul (P.x k) (point p) (υ • cube (P.ρ k))).le
    exact sup_le (Finset.sup_le fun i _ => inf_le_right.trans (iInf₂_le_of_le (P.x k • point p) _ (iInf₂_le_of_le _ (graphs k i)
      (sup_le (le_iSup_of_le none (inf_le_left.trans e)) (le_iSup_of_le (some i) (inf_le_right.trans ((L i).K_smul ..).le)))))) (le_iSup_of_le none e)

variable (K) in
theorem _root_.SteinbergForms.Lam.eventually_lists : ∀ᶠ V in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, V ∈ 𝓝 1 →
    ∀ {ι : Type} [Fintype ι] (w₀ : Width) (w : ι → Width) (α : ι → Cell 𝔾), w₀.Pos → (∀ i, (w i).Pos) → ∀ ε > 0, ∃ (n : ℕ) (β : Fin n → Cell 𝔾),
      (∀ j, (β j).supp ⊆ V ∧ ∀ i, (β j).peak i ≤ ε) ∧ ∑ j, (β j).area ≤ 𝔾.vol (w₀ + ∑ i, (w i + b • (α i).peak)) + ε ∧
        ∀ t : Width, t.Pos → ∀ T L, Frames.IsStar ⟨frames K, b, V⟩ T L (t • α ·) → T.width = t * w₀ → (∀ i, (L i).width = t * w i) → ∃ x : Fin n → Point,
          T.unit * 𝔾.vol t * (𝔾.vol (w₀ + ∑ i, (w i - b • (α i).peak)) - ε) * ∏ i, ((L i).unit * (t • α i).area) ≤
            exc (T.space ⊓ univ.inf fun i => (L i).space) (univ.inf fun j => (univ.sup fun i => T.D (L i) (t • α i)) ⊔ T.K (x j) (t • β j)) := by
  classical
  obtain ⟨⟨M, pM, H⟩, Y, y⟩ := And.intro (exists_interpolates σ) exists_isDomain
  have pr := rate_pos
  filter_upwards [eventually_sparse 2] with V sparse
  filter_upwards [eventually_ge_atTop (4 * M * rate)] with b big nV ι _ w₀ w α p₀ pw ε pε
  have pb : 0 < b := big.trans_lt' (by positivity)
  have peak (i) : 0 ≤ b • (α i).peak := smul_nonneg pb.le (α i).peak_nonneg
  set W := w₀ + ∑ i, (w i - b • (α i).peak)
  by_cases good : (∀ i, α i ≠ 0) ∧ ∀ i, b • (α i).peak ≤ w i
  swap
  · refine ⟨0, 0, by simp, add_nonneg (𝔾.vol_nonneg (add_nonneg p₀.le (sum_nonneg fun i _ => add_nonneg (pw i).le (peak i)))) pε.le,
      fun t pt T L star e e' => ⟨Fin.elim0, ?_⟩⟩
    obtain ⟨i, z⟩ : ∃ i, α i = 0 := by_contra fun n => good ⟨not_exists.1 n, fun i j => by
      simpa [e', Cell.peak_scale pt, mul_left_comm b, pt j] using (star.fits i).wide j⟩
    rw [prod_eq_zero (mem_univ i) (by simp [z]), mul_zero]; exact exc_nonneg ..
  have pW : W.Pos := p₀.add (sum_nonneg fun i _ => sub_nonneg.2 (good.2 i))
  have lim (c : ℝ) : Tendsto (fun δ => (m.factorial * (chi - δ)) ^ 2 * 𝔾.vol (rate⁻¹ • W) * (vertexVolume + c * δ)) (𝓝[>] 0) (𝓝 (𝔾.vol W)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by
      rw [sub_zero, mul_zero, add_zero, mul_right_comm, ← vol_rate, smul_inv_smul₀ pr.ne']))
  have one : Tendsto (fun δ : ℝ => (1 + δ) ^ (2 * m)) (𝓝[>] 0) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  obtain ⟨δ, ⟨⟨pδ, lδ⟩, upper⟩, lower⟩ := ((Eventually.and (Ioo_mem_nhdsGT chi_pos)
    ((one.mul (lim 1)).eventually_lt_const ((one_mul _).trans_lt (lt_add_of_pos_right _ pε)))).and
    (((lim (-1)).mul (tendsto_finsetProd univ fun i _ => tendsto_nhdsWithin_of_tendsto_nhds (α i).tendsto_area_lower)).eventually_const_lt
      (mul_lt_mul_of_pos_right (sub_lt_self _ pε) (prod_pos fun i _ => Cell.area_pos.2 (good.1 i))))).exists
  choose d pd inside using fun i => ((α i).inside_lower pδ).exists_between
  obtain ⟨U, nU, θ, pθ, thin⟩ := Cell.eventually_thin.1 ((Cell.thin_support nV).and (eventually_all.2 fun i => (α i).thin_inGraphs (pd i)))
  obtain ⟨U, nU, closed, sub⟩ := exists_mem_nhds_isClosed_subset nU
  obtain ⟨r, pr', small⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 <| eventually_nhdsWithin_of_eventually_nhds <| eventually_all.2 fun e =>
    (Continuous.tendsto' (f := fun η : ℝ => ((1 + δ) • η • rate⁻¹ • W) e) (by fun_prop) 0 0 (by simp)).eventually <| (eventually_le_nhds pθ).and <|
      (eventually_le_nhds pε).and <| eventually_all.2 fun i => eventually_le_nhds (Cell.peak_pos.2 (good.1 i) e)
  obtain ⟨η, pη, S, card, H⟩ := H (chi - δ) ⟨by linarith, by linarith⟩ r pr'
  specialize small pη
  rw [← card, mul_assoc (#S : ℝ), ← 𝔾.vol_smul] at upper lower
  have pτ := (pW.smul (inv_pos.2 pr)).smul pη.1
  generalize eτ : η • rate⁻¹ • W = τ at pτ small upper lower
  have lt (e) : τ e < ((1 + δ) • τ) e := lt_mul_of_one_lt_left (pτ e) (by linarith)
  have pυ := pτ.mono fun e => (lt e).le
  obtain ⟨P⟩ := exists_tiling (G := 𝔾) y.measurable.inv (inv_closure Y ▸ y.bounded.inv) nU pδ
  have vol : volume.real Y⁻¹ = vertexVolume := by rw [← y.volume_eq]; exact congrArg ENNReal.toReal (Measure.measure_inv volume Y)
  let β (k) : Cell 𝔾 := ((1 + δ) • τ) • cube (P.ρ k)
  have le (k) : (β k).peak ≤ (1 + δ) • τ := Cell.peak_le pυ.le fun u a h e =>
    (((Cell.mem_scale_cube pυ).1 h).2 e).le.trans (mul_le_of_le_one_right (pυ e).le (P.le_one k u))
  replace thin (k) : (β k).supp ⊆ V ∧ ∀ i, InGraphs (α i) (β k) ((α i).lower (d i)) := by
    obtain z | n := eq_or_ne (β k) 0
    · rw [z]; exact ⟨by simp, fun _ _ _ _ _ => nofun⟩
    · exact thin _ n ((Cell.supp_scale_subset ..).trans ((Cell.supp_cube_subset _).trans ((closure_minimal (P.small k) closed).trans sub)))
        fun e => (le k e).trans (small e).1
  let e := (Fintype.equivFin (Fin P.n × S)).symm
  have := 𝔾.vol_pos pτ
  refine ⟨_, fun j => β (e j).1, fun j => ⟨(thin _).1, fun e => (le _ e).trans (small e).2.1⟩, ?_, fun t pt T L star wT wL =>
    ⟨fun j => P.x (e j).1 • point (e j).2, ?_⟩⟩
  · have a (k) : (cube (G := 𝔾) (P.ρ k)).area ≤ (P.ρ k).area := (Cell.area_cube _).trans_le <|
      integral_mono_of_nonneg (.of_forall fun u => pow_nonneg ((P.ρ k).nonneg u) _) (P.ρ k).integrable_sq <|
        .of_forall fun u => pow_le_pow_of_le_one ((P.ρ k).nonneg u) (P.le_one k u) (Nat.le_mul_of_pos_right _ 𝔾.m_pos)
    calc _ = (1 + δ) ^ (2 * m) * (#S * 𝔾.vol τ * ∑ k, (cube (G := 𝔾) (P.ρ k)).area) := by
          rw [e.sum_comp fun k => (β k.1).area]
          simp only [Fintype.sum_prod_type, β, Cell.area_scale pυ, 𝔾.vol_smul, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, ← mul_sum]; ring
      _ ≤ 𝔾.vol W + ε := by grw [sum_le_sum fun k _ => a k, P.sum_le, vol]; simpa only [one_mul] using upper.le
      _ ≤ _ := add_le_add_left (𝔾.vol_mono pW.le (add_le_add_right (sum_le_sum fun i _ => (sub_le_self _ (peak i)).trans (le_add_of_nonneg_right (peak i))) _)) _
  have cost {x y : ℝ} (a : 0 ≤ x) (p : 0 < y) (l : b * x ≤ y) : M * (2 * x) < y / rate := (lt_div_iff₀ pr).2 (by
    linarith only [mul_le_mul_of_nonneg_right big a, l, p])
  have := le_excess_jets_of_tiling P y le_rfl sparse star (pt.mul pτ) (υ := t * (1 + δ) • τ) (fun e => mul_lt_mul_of_pos_left (lt e) (pt e)) (fun i => (inside i).scale pt)
    (fun i => Cell.scale_mono t (Cell.lower_le_self ..)) (fun k i => Cell.scale_scale pt _ (cube (G := 𝔾) (P.ρ k)) ▸ ((thin k).2 i).scale t) <|
    H none (k := fun c e => 2 * c.elim (∑ i, (t • α i).peak e) fun i => (t • α i).peak e) (Option.rec (pt.mul pτ).le fun _ => Cell.peak_nonneg _)
      (Option.rec (by simp) fun i _ e => (add_le_add (Cell.peak_mono (Cell.scale_mono t (Cell.lower_le_self ..)) e) (by
        rw [Cell.peak_scale pt]; exact mul_le_mul_of_nonneg_left ((lt e).le.trans ((small e).2.2 i)) (pt e).le)).trans (two_mul ((t • α i).peak e)).ge)
      (fun e => by simp [Finset.compl_eq_univ_sdiff, Fintype.sum_option, mul_sum])
      (Option.rec (fun e => cost (sum_nonneg fun _ _ => Cell.peak_nonneg ..) (T.width_pos e) (by simpa using star.wide e))
        fun i e => cost (Cell.peak_nonneg ..) ((L i).width_pos e) ((star.fits i).wide e)) fun e => by
        have := pt e; have := pη.1
        have : W e ≤ w₀ e + ∑ i, w i e - 4 * M * rate * ∑ i, (α i).peak e := by
          simp only [W, Pi.add_apply, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum]
          linarith only [mul_le_mul_of_nonneg_right big (sum_nonneg fun i (_ : i ∈ univ) => (α i).peak_nonneg e)]
        simp only [Fintype.sum_option, Option.elim, wT, wL, Cell.peak_scale pt, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum, ← sum_div, ← eτ]
        grw [this]; apply le_of_eq; field_simp; ring
  rw [← e.iInf_comp, ← inf_univ_eq_iInf] at this
  simp only [β, Cell.scale_scale pt]
  refine le_trans ?_ this
  have := T.unit_pos; have := 𝔾.vol_pos pt; have := prod_pos fun i (_ : i ∈ univ) => mul_pos (L i).unit_pos this
  calc _ = T.unit * 𝔾.vol t * (∏ i, ((L i).unit * 𝔾.vol t)) * ((𝔾.vol W - ε) * ∏ i, (α i).area) := by simp only [Cell.area_scale pt, prod_mul_distrib]; ring
    _ ≤ T.unit * 𝔾.vol t * (∏ i, ((L i).unit * 𝔾.vol t)) * (#S * 𝔾.vol τ * (∑ k, volume.real (P.C k)) * ∏ i, ((α i).lower δ).area) := by
      refine mul_le_mul_of_nonneg_left (lower.le.trans (mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => Cell.area_nonneg _))) (by positivity)
      gcongr; linarith only [P.le_sum, vol]
    _ = _ := by simp only [Cell.area_scale pt, prod_mul_distrib, 𝔾.vol_mul]; ring

end SteinbergForms.Lam.Lists
