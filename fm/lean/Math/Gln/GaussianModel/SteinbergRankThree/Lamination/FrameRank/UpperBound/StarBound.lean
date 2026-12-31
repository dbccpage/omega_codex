import Gln.GaussianModel.SteinbergRankThree.Lamination.FrameRank.UpperBound.StarKernel
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Frame
import Gln.GaussianModel.SteinbergRankThree.Surface.Frames.Kernels

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass RankTwoForms Half Filter Topology Finset Upper

theorem Upper.exists_untranslate {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] (T T' : Frame Ω G P) (g h : G) (α : Profile G) :
    ∃ ψ, T.D T' ψ = (T.translate g).D (T'.translate h) α ∧ ψ.area = α.area ∧ ∀ u, ψ u = α (h⁻¹ * u * g) :=
  ⟨_, (Frame.D_translate ..).symm, by simp [mul_assoc]⟩

variable [Datum] {σ : Scale} (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K]

theorem Upper.exists_excess_star_le : ∃ C : ℕ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : DisjointFramings K ι) (o : ι) (ψ : ι → Profile 𝔾) (p : ι → ℝ),
    (∀ b ≠ o, Sparse graphSpread (Function.support (ψ b)) ∧ (∀ u, ψ b u ≤ p b) ∧ C * p b < (T b).w) → C * ∑ b ∈ univ.erase o, p b < (T o).w →
      ∀ {δ μ r : ℝ}, 0 < δ → 0 < μ → 0 ≤ r → (∀ t : ι → ℝ, (∀ b ≠ o, 0 < t b) → (∀ b ≠ o, t b ≤ p b + δ) → Spanning σ (fun b => (T b).w) o t μ r) →
        exc T.source.space (⨆ b ≠ o, (T o).frame.D (T b).frame (ψ b)) ≤
          (∏ b, (T b).label.cellUnit) * (2 * r * vertexVolume) * ∏ b ∈ univ.erase o, (ψ b).area := by
  refine (exists_starKer_le K).imp fun C k ι _ _ T o ψ p h l δ μ r pδ pμ pr span => ?_
  have := vertexVolume_pos
  have a (c : ℝ) : Tendsto (c + ·) (𝓝[>] 0) (𝓝 c) := tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const_add _).tendsto' _ _ (add_zero _))
  have t (b) : Tendsto (fun ε => (1 + ε) * (p b + ε)) (𝓝[>] 0) (𝓝 (p b)) := by simpa using (a 1).mul (a (p b))
  have i (b) : Tendsto (fun ε => ∫ u, ((1 + ε) * above ε (ψ b) u) ^ 2) (𝓝[>] 0) (𝓝 (ψ b).area) := by
    simpa [mul_pow, MeasureTheory.integral_const_mul] using ((a 1).pow 2).mul (tendsto_above (ψ b))
  have s := tendsto_finsetSum (univ.erase o) fun b _ => t b
  refine ge_of_tendsto ((tendsto_finsetProd _ fun b _ => i b).const_mul _) ?_
  filter_upwards [self_mem_nhdsWithin, (s.const_mul _).eventually_lt_const l,
    eventually_all.2 fun b => eventually_imp_distrib_left.2 fun n => ((t b).const_mul _).eventually_lt_const (h b n).2.2,
    eventually_all.2 fun b => (t b).eventually_le_const (lt_add_of_pos_right _ pδ)] with ε e l w q
  replace e : 0 < ε := e
  have u (b) (n : b ≠ o) (u) : (1 + ε) * above ε (ψ b) u ≤ (1 + ε) * (p b + ε) := by gcongr; linarith [above_lt_add e (ψ b) u, (h b n).2.1 u]
  have m (b) := (isSimple_above e (ψ b)).smul (ε := 1 + ε) (by positivity)
  refine (k ι T o _ _ (fun b n => ⟨⟨m b, (h b n).1.mono le_rfl fun _ z => support_above (right_ne_zero_of_mul z)⟩, u b n, w b n⟩) l _ (mul_pos e e) ψ
    fun b u p => ?_).trans <| ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (mul_nonneg (prod_nonneg fun b _ => (T b).label.cellUnit_pos.le) (by positivity)) (by positivity))
      ((dim_star_of_spanning T.label (.pi fun b => keeps_metric (T b).w) m u pμ pr fun t a l => span t a fun b n => (l b n).trans (q b)).trans_eq ?_)
  · have : ε ≤ above ε (ψ b) u := le_mul_of_one_le_right e.le (Nat.one_le_cast.2 (Nat.ceil_pos.2 (div_pos p e)))
    simp only [Pi.smul_apply, smul_eq_mul]; nlinarith [le_above e (ψ b) u]
  rw [show T.label.unit = ∏ b, (T b).label.unit from rfl]; congr 1
  simp only [Cuts.cellUnit, prod_mul_distrib, MeasureTheory.integral_div, prod_div_distrib, prod_const, ← card_univ, ← card_erase_add_one (mem_univ o),
    Pi.smul_apply, smul_eq_mul]
  ring

theorem Upper.eventually_le_of_spanning : ∀ᶠ V in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T L) (α : ι → Profile 𝔾),
    (Frames.mk (frames K) b V).IsStar T L α → ∀ {δ μ r : ℝ}, 0 < δ → 0 < μ → 0 ≤ r → (∀ w t : Option ι → ℝ, (∀ b, 0 < w b) →
      ∑ b, w b = (T.width + ∑ i, (L i).width) / rate → (∀ b ≠ none, 0 < t b) → (∀ i, t (some i) ≤ (α i).peak + δ) → Spanning σ w none t μ r) →
        exc (T.space ⊓ univ.inf fun i => (L i).space) (univ.sup fun i => T.D (L i) (α i)) ≤
          T.unit * (2 * r * vertexVolume) * ∏ i, ((L i).unit * (α i).area) := by
  classical
  obtain ⟨C, k⟩ := exists_excess_star_le K
  filter_upwards [eventually_sparse graphSpread] with V v
  filter_upwards [eventually_ge_atTop (2 * rate * C)] with b c ι _ _ T L α s δ μ r₀ pδ pμ pr span
  obtain ⟨F, g, rfl⟩ := s.mem
  choose F' g' e using fun i => (s.fits i).mem
  obtain rfl := funext e
  have r := rate_pos
  have w {p : ℝ} {F : Framing K} (q : 0 ≤ p) (l : b * p ≤ rate * F.w) : C * p < F.w :=
    lt_of_mul_lt_mul_left (by nlinarith [mul_pos r F.pos]) r.le
  have u : univ.erase (none : Option ι) = univ.map .some := by ext (_ | _) <;> simp
  let T : DisjointFramings K (Option ι) := ⟨(·.elim F F'), by
    rintro (_ | i) (_ | j) n; exacts [(n rfl).elim, s.root j, (s.root i).symm, s.leaves (by simpa using n)]⟩
  choose ψ d a e using fun i => exists_untranslate F.frame (F' i).frame g (g' i) (α i)
  specialize k _ T none (·.elim 0 ψ) (·.elim 0 fun i => (α i).peak) (by
    rintro (_ | i) n
    · exact (n rfl).elim
    exact ⟨(v.translate (g' i)⁻¹ g).mono le_rfl fun u m => (s.fits i).small (subset_tsupport _ ((e i u).symm.trans_ne m)),
      fun u => (e i u).trans_le ((α i).le_peak _), w (α i).peak_nonneg (s.fits i).wide⟩)
    (by rw [u, sum_map]; exact w (sum_nonneg fun i _ => (α i).peak_nonneg) s.wide) pδ pμ pr fun t a l =>
      span _ t (fun b => (T b).pos) (by simp [T, Fintype.sum_option, ← mul_sum, ← mul_add, r.ne']) a fun i => l (some i) nofun
  refine (excess_mono₃ ?_ (iSup₂_le ?_)).trans (k.trans ?_)
  · rw [T.space_eq]; exact le_iInf (Option.rec inf_le_left fun i => inf_le_right.trans (inf_le (mem_univ i)))
  · rintro (_ | i) n; exacts [(n rfl).elim, le_sup_of_le (mem_univ i) (d i).le]
  simp only [u, sum_map, Finset.prod_map, Fintype.prod_option, Fintype.sum_option, Function.Embedding.some_apply, Option.elim, T, a,
    Frame.translate_unit, Frame.translate_width, Framing.frame_unit, Framing.frame_width]
  rw [mul_right_comm F.label.cellUnit, mul_assoc (_ * _), ← prod_mul_distrib]

theorem eventually_star_le : ∀ᶠ V in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, ∀ (ι : Type) [Fintype ι] (T L) (α : ι → Profile 𝔾),
    (Frames.mk (frames K) b V).IsStar T L α → exc (T.space ⊓ univ.inf fun i => (L i).space) (univ.sup fun i => T.D (L i) (α i)) ≤
      T.unit * (T.width + ∑ i, ((L i).width + b * (α i).peak)) ^ 2 * ∏ i, ((L i).unit * (α i).area) := by
  classical
  filter_upwards [eventually_le_of_spanning K] with V k
  filter_upwards [k, eventually_ge_atTop (rate * cost)] with b k c ι _ T L α s
  have p : 0 ≤ ∑ i, (α i).peak := sum_nonneg (by simp)
  have := rate_pos; have := chi_pos; have := T.unit_pos; have := T.width_pos; have := sum_nonneg (s := univ) fun i _ => (L i).width_pos.le
  trans T.unit * (T.width + ∑ i, (L i).width + rate * cost * ∑ i, (α i).peak) ^ 2 * ∏ i, ((L i).unit * (α i).area)
  · refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' ?_ _ _ ?_))
      (eventually_nhdsWithin_of_forall fun ε (e : 0 < ε) => k ι T L α s (μ := ∑ i, (α i).peak + Fintype.card ι * ε + ε)
        (r := (chi + ε) * ((T.width + ∑ i, (L i).width) / rate + cost * (∑ i, (α i).peak + Fintype.card ι * ε + ε)) ^ 2 + ε) e (by positivity) (by positivity)
        fun w t a x q l => x ▸ cost_spanning_star_sq_bound a q (lt_add_of_le_of_pos ?_ e) e)
    · fun_prop
    · field_simp; rw [rate_sq]; ring
    · simpa [Fintype.sum_option, sum_add_distrib] using sum_le_sum (s := univ) fun i _ => l i
  rw [sum_add_distrib, ← mul_sum, ← add_assoc]; gcongr
  exact prod_nonneg fun i _ => mul_nonneg (L i).unit_pos.le (α i).area_nonneg

end SteinbergRankThree.Lam
