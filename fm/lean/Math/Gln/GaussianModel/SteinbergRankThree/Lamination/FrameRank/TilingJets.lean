import Gln.GaussianModel.SteinbergRankThree.Lamination.FrameRank.LowerBounds
import Gln.GaussianModel.SteinbergRankThree.Lamination.FrameRank.Tilings
import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Frame
import Gln.GaussianModel.SteinbergRankThree.Surface.Frames.Kernels
import Gln.GaussianModel.SteinbergRankThree.Surface.Profile.ThinProfiles

noncomputable section

namespace SteinbergRankThree.Lam.Lists

open GaussianFoundations Maass RankTwoForms Half Function Filter Topology Finset MeasureTheory
open scoped Pointwise

variable [Datum] {σ : Scale} {ι κ : Type} [Fintype ι] [Fintype κ] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {S : Finset Hs}

theorem Interpolates.le_excess_frames {T : ι → Frame K 𝔾 Point} {A} (h : Interpolates σ S (fun b => (T b).width / rate) A) (m : ∀ b, T b ∈ frames K)
    (d : Pairwise fun a b => Disjoint (T a).sites (T b).sites) {ψ : κ → ι → Gt → ℝ} (s : ∀ k b, IsSimple (ψ k b)) (l : ∀ k b u, ψ k b u ≤ A b)
    (packed : Packed ψ) (φ : κ → ι → Profile 𝔾) (e : ∀ k b u, ψ k b u ≤ φ k b u) {X} (x : ∀ k, ∀ p ∈ S, X ≤ ⨆ b, (T b).K (point p) (φ k b)) :
    #S * ∑ k, ∏ b, ((T b).unit * ∫ u, ψ k b u ^ 2) ≤ exc (⨅ b, (T b).space) X := by
  classical
  choose F g r using m
  obtain rfl := funext r
  simp only [Frame.translate_width, Framing.frame_width, mul_div_cancel_left₀ _ rate_pos.ne'] at h
  refine le_trans (le_of_eq ?_) (h.le_excess_frame_product F d (fun k b => (s k b).mul_left (g b)⁻¹) (fun _ _ _ => l ..)
    (fun k k' u δ v a b => packed k k' _ δ v a (by simpa only [mul_assoc] using b))
    fun k p m => (x k p m).trans (iSup_mono fun b => Label.Source.sub_mono _ (Cuts.cellKer_anti fun _ => e ..)))
  simp only [fun k b => integral_mul_left_eq_self (μ := volume) (ψ k b · ^ 2) (g b)⁻¹]; rfl

variable [Complete K]

scoped instance : LocallyFree 𝔾 𝔾 := ⟨.of_forall fun _ _ => mul_eq_right.1⟩

theorem Tiling.le_excess_tiling {Y U : Set Gt} {ε τ δ t : ℝ} (P : Tiling (G := 𝔾) Y⁻¹ U ε) (y : IsDomain Y) {𝓢 : Frames K 𝔾 Point} (f : 𝓢.frames ⊆ frames K)
    (sparse : Sparse 2 𝓢.nhd) {T L} {α : ι → Profile 𝔾} (star : 𝓢.IsStar T L (t • α ·)) (pt : 0 < t) (pτ : 0 ≤ τ) (pδ : 0 < δ) (τδ : τ ≤ δ / 2)
    (τα : ∀ i, τ ≤ (α i).peak) (graphs : ∀ k i, InGraphs (α i) (τ • P.ρ k) ((α i).lower (δ / 2)))
    (h : Interpolates σ S (fun b => (Option.elim b T L).width / rate) fun b => t * b.elim τ fun i => (α i).peak - τ) :
    T.unit * t ^ 2 * (#S * τ ^ 2 * (∑ k, volume.real (P.C k)) * ∏ i, ∫ u, inner δ (α i) u ^ 2) * ∏ i, ((L i).unit * t ^ 2) ≤
      exc (T.space ⊓ univ.inf fun i => (L i).space)
        (⨅ k : Fin P.n × S, (univ.sup fun i => T.D (L i) (t • α i)) ⊔ T.K (P.x k.1 • point k.2) (t • τ • P.ρ k.1)) := by
  let ψ (k) (b : Option ι) : Gt → ℝ := b.elim ((P.C k).indicator fun _ => τ) fun i u => inner δ (α i) (u * (P.x k)⁻¹)
  rw [show (T.space ⊓ univ.inf fun i => (L i).space) = ⨅ b, (Option.elim b T L).space by simp [iInf_option, inf_univ_eq_iInf]]
  refine le_trans (le_of_eq ?_) (h.le_excess_frames (ψ := fun k b => t • ψ k b) ?_ ?_ (fun k b => .smul ?_ pt.le)
    (fun k b u => mul_le_mul_of_nonneg_left ?_ pt.le) (fun k k' u l v a b => ?_)
    (fun k b => (t • b.elim (τ • P.ρ k) fun i => (α i).lower (δ / 2)).about (P.x k)) (fun k b u => ?_) fun k p m => iInf_le_of_le (k, ⟨p, m⟩) ?_)
  · simp only [Fintype.prod_option, Pi.smul_apply, smul_eq_mul, mul_pow, integral_const_mul, ψ, Option.elim, ← sum_mul, ← mul_sum, prod_mul_distrib,
      integral_indicator_sq (P.compact _).measurableSet, fun i => integral_mul_right_eq_self (μ := volume) (inner δ (α i) · ^ 2)]
    ring
  · rintro (_ | i); exacts [f star.mem, f (star.fits i).mem]
  · rintro (_ | i) (_ | j) n; exacts [(n rfl).elim, star.root j, (star.root i).symm, star.leaves (mt (congrArg _) n)]
  · cases b; exacts [.const pτ (P.compact k).measurableSet (P.compact k).closure, (isSimple_inner pδ _).mul_right _]
  · obtain _ | i := b
    · exact Set.indicator_le_self' (fun _ _ => pτ) u
    · exact (inner_le pδ ..).trans (max_le (sub_le_sub (Divisor.le_peak ..) (le_max_of_le_left τδ)) (sub_nonneg.2 (τα i)))
  · replace a (c) := right_ne_zero_of_mul (a c); replace b (c) := right_ne_zero_of_mul (b c)
    have m {k u} (h : ψ k none u ≠ 0) : u ∈ P.C k := Set.mem_of_indicator_ne_zero (f := fun _ => τ) h
    have A := m (a none); have B := m (b none)
    have e : l none = 1 := inv_eq_one.1 (y.packs (P.subset k A) (inv_mem (v none)) (by simpa using P.subset k' B))
    refine ⟨P.disjoint.eq (Set.not_disjoint_iff.2 ⟨_, A, by simpa [e] using B⟩), funext (Option.rec e fun i => by_contra fun n => ?_)⟩
    have s {u} (h : inner δ (α i) u ≠ 0) : u ∈ 𝓢.nhd := (star.fits i).small (subset_tsupport _ (mul_ne_zero (by positivity) (support_inner _ _ h)))
    obtain ⟨z, m⟩ := exists_vertex
    have := (sparse (u i) (P.x k)⁻¹ (s (P.disjoint.eq (Set.not_disjoint_iff.2 ⟨_, A, by simpa [e] using B⟩) ▸ b i)) (by simpa using s (a i)) n z).trans
      (spread_le_height ..)
    grw [mem_region_iff_height.1 ((mem_vertexGroup m).1 (v _)), mem_region_iff_height.1 ((mem_vertexGroup (δ := (1 : Option ι → Dˣ) i) m).1 (one_mem _))] at this
    norm_num at this
  · rw [Divisor.about_group_apply, Divisor.smul_apply, max_eq_left pt.le]
    refine mul_le_mul_of_nonneg_left ?_ pt.le
    obtain _ | i := b
    · dsimp only [ψ, Option.elim]; exact Set.indicator_apply_le' (fun m => by simp [P.eq_one k u m]) fun _ => Divisor.nonneg ..
    · exact inner_le pδ ..
  · have e := (T.K_smul (P.x k) (point p) (t • τ • P.ρ k)).le
    exact sup_le (Finset.sup_le fun i _ => (T.D_le_box _ (P.x k • point p) ((graphs k i).smul t)).trans (sup_le (le_iSup_of_le none (inf_le_left.trans e))
      (le_iSup_of_le (some i) (inf_le_right.trans ((L i).K_smul ..).le)))) (le_iSup_of_le none e)

variable (K) in
theorem _root_.SteinbergRankThree.Lam.eventually_lists : ∀ᶠ V in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, V ∈ 𝓝 1 →
    ∀ {ι : Type} [Fintype ι] (w₀ : ℝ) (w : ι → ℝ) (α : ι → Profile 𝔾), ∀ ε > 0, ∃ (n : ℕ) (β : Fin n → Profile 𝔾),
      (∀ j, tsupport (β j) ⊆ V ∧ ∀ u, β j u ≤ ε) ∧ ∑ j, (β j).area ≤ (w₀ + ∑ i, (w i + b * (α i).peak)) ^ 2 + ε ∧
        ∀ t > 0, ∀ T L, Frames.IsStar ⟨frames K, b, V⟩ T L (t • α ·) → T.width = t * w₀ → (∀ i, (L i).width = t * w i) → ∃ x : Fin n → Point,
          T.unit * t ^ 2 * ((w₀ + ∑ i, (w i - b * (α i).peak)) ^ 2 - ε) * ∏ i, ((L i).unit * (t • α i).area) ≤
            exc (T.space ⊓ univ.inf fun i => (L i).space) (univ.inf fun j => (univ.sup fun i => T.D (L i) (t • α i)) ⊔ T.K (x j) (t • β j)) := by
  classical
  obtain ⟨⟨M, pM, H⟩, Y, y⟩ := And.intro (exists_interpolates σ) exists_isDomain
  have pr := rate_pos
  filter_upwards [eventually_sparse 2] with V sparse
  filter_upwards [eventually_ge_atTop (2 * M * rate)] with b big nV ι _ w₀ w α ε pε
  have pb : 0 < b := big.trans_lt' (by positivity)
  set W := w₀ + ∑ i, (w i - b * (α i).peak)
  by_cases good : (∀ i, α i ≠ 0) ∧ 0 < w₀ ∧ ∀ i, b * (α i).peak ≤ w i
  swap
  · refine ⟨0, 0, by simp, by simp; positivity, fun t pt T L star e e' => ⟨Fin.elim0, ?_⟩⟩
    obtain ⟨i, z⟩ : ∃ i, α i = 0 := by_contra fun n => good ⟨not_exists.1 n, pos_of_mul_pos_right (e ▸ T.width_pos) pt.le, fun i => by
      simpa [e', pt.le, mul_left_comm b, pt] using (star.fits i).wide⟩
    rw [prod_eq_zero (mem_univ i) (by simp [z]), mul_zero]; exact exc_nonneg ..
  have pW : 0 < W := add_pos_of_pos_of_nonneg good.2.1 (sum_nonneg fun i _ => sub_nonneg.2 (good.2.2 i))
  have lim (c : ℝ) : Tendsto (fun δ => 2 * (chi - δ) * (W / rate) ^ 2 * (vertexVolume + c * δ)) (𝓝[>] 0) (𝓝 (W ^ 2)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by field_simp; rw [rate_sq]; ring))
  obtain ⟨δ, ⟨⟨pδ, lδ⟩, upper⟩, lower⟩ := ((Eventually.and (Ioo_mem_nhdsGT chi_pos) ((lim 1).eventually_lt_const (lt_add_of_pos_right _ pε))).and
    (((lim (-1)).mul (tendsto_finsetProd univ fun i _ => tendsto_inner (α i))).eventually_const_lt
      (mul_lt_mul_of_pos_right (sub_lt_self _ pε) (prod_pos fun i _ => Divisor.area_pos.2 (good.1 i))))).exists
  obtain ⟨U, nU, θ, pθ, thin⟩ := eventually_thin.1 ((thin_support nV).and (eventually_all.2 fun i => thin_inGraphs (α i) (half_pos pδ)))
  obtain ⟨r, pr', small⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 <| eventually_nhdsWithin_of_eventually_nhds <| (eventually_le_nhds pθ).and <|
    (eventually_le_nhds pε).and <| (eventually_le_nhds (half_pos pδ)).and <| eventually_all.2 fun i => eventually_le_nhds (Divisor.peak_pos.2 (good.1 i))
  obtain ⟨η, ⟨pη, lη⟩, S, card, H⟩ := H (chi - δ) ⟨by linarith, by linarith⟩ (r / (W / rate)) (by positivity)
  let τ := η * (W / rate)
  have pτ : 0 < τ := by positivity
  obtain ⟨τθ, τε, τδ, τα⟩ := @small τ ⟨pτ, (lt_div_iff₀ (by positivity)).1 lη⟩
  obtain ⟨P⟩ := exists_tiling (G := 𝔾) y.measurable.inv (inv_closure Y ▸ y.bounded.inv) nU pδ
  have vol : volume.real Y⁻¹ = vertexVolume := by rw [← y.volume_eq]; exact congrArg ENNReal.toReal (Measure.measure_inv volume Y)
  have le (k u) : (τ • P.ρ k) u ≤ τ := by simpa [pτ.le, pτ] using P.le_one k u
  replace thin (k) : tsupport (τ • P.ρ k : Profile 𝔾) ⊆ V ∧ ∀ i, InGraphs (α i) (τ • P.ρ k) ((α i).lower (δ / 2)) := by
    obtain z | n := eq_or_ne (τ • P.ρ k) 0
    · simp [z, InGraphs, tsupport, Function.support]
    · exact thin _ n (fun u m => P.small k (right_ne_zero_of_mul m)) fun u => (le k u).trans τθ
  rw [← card, mul_assoc (#S : ℝ), ← mul_pow] at upper lower
  let e := (Fintype.equivFin (Fin P.n × S)).symm
  refine ⟨_, fun j => τ • P.ρ (e j).1, fun j => ⟨(thin _).1, fun u => (le _ u).trans τε⟩, ?_, fun t pt T L star wT wL =>
    ⟨fun j => P.x (e j).1 • point (e j).2, ?_⟩⟩
  · calc _ = #S * τ ^ 2 * ∑ k, (P.ρ k).area := by
          rw [e.sum_comp fun k => (τ • P.ρ k.1).area]; simp [Fintype.sum_prod_type, pτ.le, mul_sum, mul_assoc]
      _ ≤ W ^ 2 + ε := by grw [P.sum_le, vol]; simpa only [one_mul] using upper.le
      _ ≤ _ := by unfold W; gcongr with i; linarith [mul_nonneg pb.le (α i).peak_nonneg]
  have cost {x y : ℝ} (a : 0 ≤ x) (p : 0 < y) (l : b * x ≤ y) : M * x < y / rate := (lt_div_iff₀ pr).2 (by nlinarith)
  have := P.le_excess_tiling y le_rfl sparse star pt pτ.le pδ τδ τα (thin · |>.2) <|
    H none (k := fun c => c.elim (∑ i, (t • α i).peak) fun i => (t • α i).peak)
      (fun c => mul_nonneg pt.le (c.rec pτ.le fun i => sub_nonneg.2 (τα i))) (by simp [Option.forall, pt.le, mul_sub])
      (by simp [Finset.compl_eq_univ_sdiff, Fintype.sum_option])
      (Option.rec (cost (sum_nonneg (by simp only [Divisor.peak_nonneg, implies_true])) T.width_pos star.wide)
        fun i => cost (Divisor.peak_nonneg _) (L i).width_pos (star.fits i).wide) <| by
        have : W ≤ w₀ + ∑ i, w i - 2 * M * rate * ∑ i, (α i).peak := by
          simp only [W, sum_sub_distrib, ← mul_sum]; nlinarith [sum_nonneg fun i (_ : i ∈ univ) => (α i).peak_nonneg]
        simp only [Fintype.sum_option, Option.elim, wT, wL, Divisor.peak_smul, max_eq_left pt.le, sum_sub_distrib, ← mul_sum, ← sum_div, τ]
        grw [this]; apply le_of_eq; field_simp; ring
  rw [← e.iInf_comp, ← inf_univ_eq_iInf] at this
  refine le_trans ?_ this
  have := T.unit_pos; have := fun i => (L i).unit_pos
  calc _ = T.unit * t ^ 2 * ((W ^ 2 - ε) * ∏ i, (α i).area) * ∏ i, ((L i).unit * t ^ 2) := by
        simp only [Divisor.area_smul, max_eq_left pt.le, prod_mul_distrib]; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (lower.le.trans ?_) (by positivity)) (prod_nonneg fun i _ => by have := this i; positivity)
      gcongr; linarith [P.le_sum]

end SteinbergRankThree.Lam.Lists
