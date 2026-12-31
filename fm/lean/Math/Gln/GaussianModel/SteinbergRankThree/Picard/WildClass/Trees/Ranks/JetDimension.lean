import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Ranks.FundamentalDomain
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Main

noncomputable section

namespace SteinbergRankThree.Lam.Rooted

open GaussianFoundations Maass RankTwoForms Half Filter Topology MeasureTheory Function MulOpposite Finset
open Upper (Small small_app eventually_small eq_zero_of_small isFn_pull pull_pull)
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type} [Fintype ι] [DecidableEq ι] (F : Rooted ι)
  (L : Label K (ι → Hs) (ι → Γ) (ι → G)) {j : Cocycle σ (ι → Hs) (ι → Γ)} {w t p : ι → ℝ} {ψ : ι → Gt → ℝ} {ε μ : ℝ}

@[irreducible] def cost : ℕ := exists_span.choose

theorem tendsto_card (q : ∀ b ≠ F.root, 0 < t b) :
    Tendsto (fun i : σ => (∏ b ∈ F.edges, (Fintype.card (Jet Hs (expo (t b) i)) : ℝ)) * σ.N i ^ 2 / σ.N i ^ Fintype.card (Var (ι → Hs))) σ.𝒰
      (𝓝 (∏ b ∈ F.edges, t b ^ 2 / 2)) := by
  have (b : ι) (m : b ∈ F.edges) : Tendsto (fun i : σ => (Fintype.card (Jet Hs (expo (t b) i)) / σ.N i ^ 2 : ℝ)) σ.𝒰 (𝓝 (t b ^ 2 / 2)) := by
    have n := q b (F.mem_edges.1 m)
    simpa using tendsto_card_jet (σ := σ) (P := Hs) (tendsto_exponent_div n.le) n
  refine (tendsto_finsetProd _ this).congr fun i => ?_
  have n := σ.N_pos i
  rw [show Fintype.card (Var (ι → Hs)) = ∑ _ : ι, 2 from Fintype.card_sigma, ← prod_pow_eq_pow_sum, ← prod_erase_mul univ _ (mem_univ F.root),
    mul_div_mul_right _ _ (by positivity), prod_div_distrib, edges]

theorem exists_test (δ : ι → Dˣ) (p : ∀ b, 0 < w b) (q : ∀ b ≠ F.root, 0 < t b) (l : ∑ b ∈ F.edges, t b < μ) (e : 0 < ε) :
    ∃ A, IsOper A ∧ RankLe A (((chi + ε) * (∑ b, w b + cost * μ) ^ 2 + ε) * ∏ b ∈ F.edges, t b ^ 2 / 2) ∧
      ∀ s, L.only .univ s = s → L.app A s = 0 → (∀ η, Small L.toCuts 0 (L.app (F.jets w (δ · * η) t) s)) →
        Small L.toCuts (-(μ / 2)) (L.app (F.jets w δ t) s) := by
  have W : 0 < ∑ b, w b := sum_pos (fun b _ => p b) ⟨F.root, mem_univ _⟩
  have q' (b) (m : b ∈ F.edges) := q b (F.mem_edges.1 m)
  have u : 0 < μ := (sum_nonneg fun b m => (q' b m).le).trans_lt l
  obtain ⟨y, m⟩ := exists_vertex
  obtain ⟨𝕜, k⟩ := (Coef.eventually_has fun _ : ι => y).exists
  obtain ⟨Δ, h⟩ := exists_span.choose_spec
  rw [← cost.eq_1] at h
  obtain ⟨T, h⟩ := ((((tendsto_exponent_atTop (σ := σ) W).eventually (h ε e 𝕜)).and ((scaledExponent_mono l.le).and ((scaledExponent_sum fun b m => (q' b m).le).and
    (scaledExponent_sum (S := univ) fun b _ => (p b).le)))).mono fun i ⟨h, l, e, s⟩ => h ι F _ _ _ s.symm (e.ge.trans l)).choice
  have : Nonempty (Var (ι → Hs)) := ⟨⟨F.root, 0⟩⟩
  obtain ⟨A, a, r, d⟩ := exists_detect (t := T) (r := ((chi + ε) * (∑ b, w b + cost * μ) ^ 2 + ε) * ∏ b ∈ F.edges, t b ^ 2 / 2)
    (mem_region_pi.2 fun _ => m) k (by
      filter_upwards [h, (((((tendsto_exponent_div (σ := σ) W.le).add ((tendsto_exponent_div u.le).const_mul (cost : ℝ))).pow 2).const_mul (chi + ε)).mul
        (F.tendsto_card q)).eventually_le_const (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ e) (prod_pos fun b m => by have := q' b m; positivity))]
        with i h c
      refine ⟨h.1, h.2.1.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right c (by positivity)))⟩
      have := σ.N_pos i; field_simp)
  have J := F.isFn_jets (σ := σ) (𝕜 := 𝕜) w
  refine ⟨_, a.comp (F.isOper_jets w δ t), fun r' l => (r r' l).mono fun 𝕜 h => (h.and (F.isFn_jets (𝕜 := 𝕜) w δ t)).mono
    fun i ⟨⟨B, c, h⟩, k⟩ => ⟨B, c, fun f m => h _ (k f m)⟩, fun s e z b => ?_⟩
  refine small_app (𝕜 := 𝕜) (α := Option Δ) (A := fun k => k.elim (fun i f => A i (F.jets w δ t i f)) fun η => F.jets w (δ · * η.1) t)
    (u := fun k => k.elim (-(2 * μ)) 0) (Option.rec (a.comp (F.isOper_jets ..)) fun _ => F.isOper_jets ..) (F.isOper_jets ..)
    (Option.rec ((d.and (J δ t)).mono fun i h f m => h.1.1.isFn (h.2 f m)) fun _ => J _ _) (J _ _) e
    (Option.rec (by simpa only [Option.elim, z] using .zero) fun η => b η) ?_
  filter_upwards [h, d, size_le_inv_pow_exponent (s := -(2 * μ)) (t := μ) (by linarith) (by linarith),
    inv_pow_exponent_le_size (s := μ) (t := -(2 * μ / 3)) (by linarith), mul_size_le 2 (s := -(2 * μ / 3)) (t := -(μ / 2)) (by linarith)] with i h d u v x f m b z r
  refine (d.2 _ _ (h.2.2 _ (isFn_pull m _ _) fun η k z r => ?_) (fun z r => (b none z r).trans u) z r).trans ((mul_le_mul_right v 2).trans x)
  simpa [pull_pull, jets, comp_def, Pi.mul_def] using b (some ⟨η, k⟩) z r

def ker (w : ι → ℝ) (ψ : ι → Gt → ℝ) : L.Sub := ⨅ (δ) (t) (Z) (_ : F.Inside ψ δ t Z), LinearMap.ker (L.only Z * L.app (F.jets w δ t))

theorem lead_nonneg : 0 ≤ F.lead L ψ := by have := L.unit_pos; have := haarRatio_pos; unfold lead; positivity

theorem dim_jets_le (k : j.Keeps (piWeight fun b => metric (w b))) (q : ∀ b, 0 < w b) (h : F.Bears ψ p) (l : ∑ b ∈ F.edges, p b < μ) (e : 0 < ε) :
    dim ((L.sections j).map (F.ker L w ψ).mkQ) ≤ .ofReal (F.lead L ψ * (((chi + ε) * (∑ b, w b + cost * μ) ^ 2 + ε) / chi)) := by
  obtain ⟨U, d⟩ := exists_isDomain
  obtain ⟨κ, _, δ, Y, x, c, v, i⟩ := h.exists_charts L.isOpen_window L.nonempty d
  have y (k) : F.Inside ψ (δ k) (x k) (Y k) :=
    ⟨c.measurable k, fun g a => v k g a ▸ ⟨(c.union.le (Set.mem_iUnion.2 ⟨k, g, a, rfl⟩)).2, le_rfl⟩⟩
  replace h (b) (m : b ∈ F.edges) := h b (F.mem_edges.1 m)
  choose g a using c.nonempty
  choose A op' r test using fun k => F.exists_test L (δ k) q ((y k).2 _ (a k)).1
    (l.trans_le' (sum_le_sum fun b m => by simp [← v k _ (a k), thick, F.mem_edges.1 m, h b m])) e
  have := L.unit_pos; have := chi_pos
  refine (dim_map_le_dim_map (g := LinearMap.pi fun k => L.only (Y k) * L.app (A k)) fun s m z => ?_).trans <|
    (dim_mono (B := .pi .univ fun k => LinearMap.range (L.only (Y k) * L.app (A k))) (by rintro _ ⟨s, -, rfl⟩ k -; exact ⟨s, rfl⟩)).trans <|
    (dim_pi _).trans_le <| (sum_le_sum fun k _ => L.dim_range_le (c.measurable k) (op' k) (r k)).trans ?_
  swap
  · rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
    refine ENNReal.ofReal_le_ofReal (le_of_eq (.trans ?_ (congr(L.unit * ((chi + ε) * (∑ b, w b + cost * μ) ^ 2 + ε) * $i).trans ?_)))
    · rw [mul_sum]; exact sum_congr rfl fun k _ => by rw [Set.inter_eq_left.2 (c.subset k)]; ring
    · rw [lead, rate_sq]; field_simp
  replace z (k) : L.only (Y k) (L.app (A k) s) = 0 := congrFun z k
  have p := l.trans_le' (sum_nonneg fun b m => ((h b m).1.nonneg 1).trans ((h b m).2 1))
  have all (k s) : L.only .univ (L.only (Y k) s) = L.only (Y k) s := by rw [Cuts.only_only .univ (c.measurable k), Set.univ_inter]
  obtain ⟨u, b⟩ := (eventually_all.2 fun k => eventually_small (all k (L.app (F.jets w (δ k) (x k)) s))).exists
  replace b (n : ℕ) : ∀ k, Small L.toCuts (u - n * (μ / 2)) (L.only (Y k) (L.app (F.jets w (δ k) (x k)) s)) := by
    induction n with
    | zero => simpa using b
    | succ n b =>
      intro a
      have := (test a (L.only (Y a) (op (dilate K (-(u - n * (μ / 2)))) • s)) (all ..) (by rw [← Cuts.only_app _ (op' a), map_smul, map_smul, z, smul_zero])
        fun η => by
          rw [← Cuts.only_app _ (F.isOper_jets ..), map_smul, map_smul]
          exact ((F.small_of_charts k m d c v b ((y a).mul η)).dilate _).mono (by simp)).dilate (u - n * (μ / 2))
      rw [← Cuts.only_app _ (F.isOper_jets ..), map_smul, map_smul, smul_smul, ← op_mul, ← dilate_add, neg_add_cancel, dilate_zero, op_one, one_smul] at this
      exact this.mono (by push_cast; linarith)
  simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  simp only [ker, Submodule.mem_iInf]
  refine fun δ t Z i => eq_zero_of_small (L := L.toCuts) (mem_region_pi.2 fun _ => exists_vertex.choose_spec) fun u' => ?_
  obtain ⟨n, l⟩ := exists_nat_ge ((u - u') / (μ / 2))
  exact (F.small_of_charts k m d c v (b n) i).mono (by linarith [(div_le_iff₀ (half_pos p)).1 l])

end SteinbergRankThree.Lam.Rooted
