import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.Boxes
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.PencilRanks

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms Half Filter Matrix Topology
open Fintype (card)
open scoped Kronecker

variable [Datum] {σ : Scale} {P : Type} [Leaf P] {ι V W : σ → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] {ε C : ℝ}

section
variable {u : ∀ i, Matrix (W i) (V i) Cl} {v : ∀ i, Matrix (V i) (W i) Cl} {x : ∀ i, Matrix (V i) (V i) Cl} {y : ∀ i, Matrix (W i) (W i) Cl}
  (n : ∀ᶠ i in σ.𝒰, Nonempty (W i)) (l : ∀ᶠ i in σ.𝒰, card (V i) ≤ C * card (W i)) (ou : Ordinary u) (ov : Ordinary v) (ox : Ordinary x)
include n l ou ov ox

private theorem rank_le : (ordRank fun i => u i * x i * v i) ≤ C * ordRank x := by
  obtain ⟨r, m, t⟩ := (isCompact_Icc (a := 0) (b := C)).ultrafilter_le_nhds' (σ.𝒰.map fun i => (card (V i) / card (W i) : ℝ)) (by
    refine mem_map.2 ?_
    filter_upwards [n, l] with i n l using ⟨by positivity, (div_le_iff₀ (by positivity)).2 l⟩)
  exact (ordRank_mul_le n t).trans (mul_le_mul m.2 (ordRank_mul_le_right ou) (ordRank_nonneg _) (m.1.trans m.2))

private theorem le_rank [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (W i)] (p : 0 ≤ C) (oy : Ordinary y)
    (e : ∀ᶠ i in σ.𝒰, u i * v i = 1 ∧ u i * x i = y i * u i) (h : 1 - ε < ordRank x) : 1 - C * ε ≤ ordRank y := by
  obtain ⟨b, ob, k⟩ := exists_inverse_of_lt_ordRank ox h
  have n' : ∀ᶠ i in σ.𝒰, Nonempty (V i) := by
    filter_upwards [n, e] with i n e
    by_contra! h
    simpa [Subsingleton.elim (v i) 0] using e.1
  have s : (ordRank fun i => 1 - x i * b i) ≤ ε := ordRank_le_of_rank n' fun s l => k.mono fun i k => by
    have := rank_add_rank_le_card_of_mul_eq_zero (A := b i) (B := 1 - x i * b i) (by simp [mul_sub, ← mul_assoc, k.1])
    rify at this; grw [← l.le]; linarith [k.2]
  have t := ordRank_add_le (a := fun i => u i * (1 - x i * b i) * v i) (b := fun i => y i * (u i * b i * v i))
  rw [ordRank_congr (b := fun _ => 1) (e.mono fun i e => by simp [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, e]), ordRank_one] at t
  grw [rank_le n l ou ov (by fun_prop), s, ordRank_mul_le_left (a := y)] at t
  linarith

end

private theorem exists_analytic {T : P → ∀ i, Matrix (ι i) (ι i) Cl} {η z} (h : IsFnMat T) (o : Ordinary (onJets η z T)) :
    ∃ S, IsAnalytic S ∧ onJets η z S = onJets η z T := by
  obtain ⟨⟨𝕜, f⟩, 𝕜', k⟩ := And.intro h (Jet.exists_has z)
  have k : (𝕜 ⊔ 𝕜').Has z := fun j => le_sup_right (a := 𝕜) (k j)
  have g (i u v) := isFn_polyAt k (v := jetOf ⌊η * σ.N i⌋₊ z (T · i u v)) fun _ => ((f _ _ _).mono le_sup_left).coeff_mem k _
  refine ⟨fun y i u v => polyAt z (jetOf ⌊η * σ.N i⌋₊ z (T · i u v)) y, ⟨⟨_, g⟩, fun ρ => ?_⟩, ?_⟩
  · obtain ⟨⟨B, b⟩, ⟨C, c⟩, ρ', m⟩ := And.intro o.bounded (And.intro (IsOrder.out (o := fun i => ⌊η * σ.N i⌋₊)) (exists_region z))
    obtain ⟨D, p, d⟩ : ∃ D, 0 ≤ D ∧ ∀ y ∈ region P ρ, ∀ j, ‖coord y j - coord z j‖ ≤ Real.exp D :=
      ⟨ℓ ^ ρ + ℓ ^ ρ', by positivity, fun y k j => (norm_sub_le_of_le (r₁ := ℓ ^ ρ) (r₂ := ℓ ^ ρ') (mod_cast k.1 j) (mod_cast m.1 j)).trans
        (by linarith [Real.add_one_le_exp (ℓ ^ ρ + ℓ ^ ρ')])⟩
    refine ⟨B + C * D, ?_⟩
    filter_upwards [b, c] with i b c y m u v
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun e _ => ?_
    rw [norm_mul, add_mul, Real.exp_add]; gcongr
    · have := b (e, u) (⟨0, by simpa using e.2.pos⟩, v)
      rwa [onJets, actOn, of_apply, jetMul_apply (f _ _ _), ite_eq_left (by exact zero_le), tsub_zero] at this
    · simp only [monomialAt, norm_prod, norm_pow]
      grw [d y m, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, ← Real.exp_nat_mul, e.2, c]; push_cast; rw [mul_right_comm]
  · ext i p q; exact congr($(jetMul_congr (g i p.2 q.2) (f i p.2 q.2) (jetOf_polyAt ..)) p.1 q.1)

theorem kronecker_mul_actOn [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] {m : P → ∀ i, Matrix (ι i) (ι i) Cl} {i} {u : Matrix (W i) (V i) Cl}
    {μ : ∀ i, (P → Cl) → Matrix (V i) (V i) Cl} {ν : ∀ i, (P → Cl) → Matrix (W i) (W i) Cl} (h : IsFnMat m)
    (e : ∀ 𝕜 f, IsFn 𝕜 f → u * μ i f = ν i f * u) : u ⊗ₖ (1 : Matrix (ι i) (ι i) Cl) * actOn μ m i = actOn ν m i * u ⊗ₖ (1 : Matrix (ι i) (ι i) Cl) := by
  obtain ⟨𝕜, h⟩ := h
  ext p q
  simpa [mul_apply, actOn, Fintype.sum_prod_type, one_apply] using congr($(e _ _ (h i p.2 q.2)) p.1 q.1)

theorem IsSlowFamily.eventually_box [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] {J : Type} {m : J → P → ∀ i, Matrix (ι i) (ι i) Cl}
    (h : IsSlowFamily m) (an : ∀ j, IsAnalytic (m j)) (n : ∀ᶠ i in σ.𝒰, Nonempty (ι i)) (ρ) (p : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ z ∈ region P ρ, letI μ i := boxMul (σ.N i / q) z
      ∃ T : P → ∀ i, Matrix (ι i) (ι i) Cl, IsAnalytic T ∧ 1 - ε ≤ ordRank (actOn μ T) ∧
        ∀ j, (ordRank fun i => actOn μ T i * actOn μ (m j) i - 1 ⊗ₖ m j z i * actOn μ T i) ≤ ε := by
  set d := card (Var P) + 1 with hd
  obtain ⟨δ, pδ, rfl⟩ : ∃ δ > (0 : ℝ), (2 * d) ^ card (Var P) * δ = ε := ⟨ε / (2 * d) ^ card (Var P), by positivity, mul_div_cancel₀ _ (by positivity)⟩
  have t : Tendsto (fun q : ℕ => (d / q : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat _, (eventually_gt_atTop 0).mono fun q _ => Set.mem_Ioi.2 (by positivity)⟩
  filter_upwards [t.eventually (h ρ _ (half_pos pδ)), eventually_gt_atTop 0] with q h pq z mz
  have := NeZero.of_pos pq
  obtain ⟨S, f, o, r, s⟩ := h z mz
  obtain ⟨T, aT, e⟩ := exists_analytic f o
  let N i := ⌊(d / q : ℝ) * σ.N i⌋₊
  have lN : ∀ᶠ i in σ.𝒰, card (Var P) * (σ.N i / q) < N i ∧ N i ≤ 2 * d * (σ.N i / q) := by
    filter_upwards [(Fact.out : ∀ᶠ i in σ.𝒰, 0 < σ.N i / q)] with i p
    rw [show N i = d * σ.N i / q by simp only [N]; rw [div_mul_eq_mul_div, ← Nat.cast_mul, Nat.floor_div_eq_div]]
    refine ⟨lt_of_lt_of_le (by nlinarith) (Nat.mul_div_le_mul_div_assoc ..), Nat.div_le_of_le_mul ?_⟩
    have : σ.N i ≤ q * (2 * (σ.N i / q)) := (Nat.lt_mul_div_succ _ pq).le.trans (by gcongr; omega)
    nlinarith
  let u i := mulMat (Box.exp (k := σ.N i / q)) (Jet.exp (n := N i)) z (fun _ => 1) ⊗ₖ (1 : Matrix (ι i) (ι i) Cl)
  let v i := mulMat (Jet.exp (n := N i)) (Box.exp (k := σ.N i / q)) z (fun _ => 1) ⊗ₖ (1 : Matrix (ι i) (ι i) Cl)
  have ou : Ordinary u := (Ordinary.of_int ⊥ fun _ => mulMat_one_mem).kronecker .one
  have ov : Ordinary v := (Ordinary.of_int ⊥ fun _ => mulMat_one_mem).kronecker .one
  have n : ∀ᶠ i in σ.𝒰, Nonempty (Box P (σ.N i / q) × ι i) := by
    filter_upwards [n, HasChart.nonempty (V := fun i => Box P (σ.N i / q))] with _ _ _ using inferInstance
  have l : ∀ᶠ i in σ.𝒰, (card (Jet P (N i) × ι i) : ℝ) ≤ (2 * d) ^ card (Var P) * card (Box P (σ.N i / q) × ι i) := lN.mono fun i l => by
    norm_cast; grw [Fintype.card_prod, Fintype.card_prod, card_jet_le, l.2, Box.card_eq, mul_pow, mul_assoc]
  have k : ∀ᶠ i in σ.𝒰, u i * v i = 1 ∧ ∀ m : P → ∀ i, Matrix (ι i) (ι i) Cl, IsFnMat m →
      u i * onJets (d / q) z m i = actOn (fun i => boxMul (σ.N i / q) z) m i * u i := lN.mono fun i l => by
    have w (e : Box P (σ.N i / q)) (x) (h : x ≤ e.exp) := Jet.mem_range (((Finsupp.degree_mono h).trans e.degree_le).trans_lt l.1)
    have o := isFn_one (𝕜 := ⊥) (P := P)
    refine ⟨?_, fun m h => kronecker_mul_actOn (V := fun i => Jet P (N i)) (W := fun i => Box P (σ.N i / q)) h fun _ f h => ?_⟩
    · simp [u, v, ← mul_kronecker_mul, mulMat_mul Jet.exp_injective w o o, mulMat_one Box.exp_injective]
    · rw [jetMul_eq_exp h, boxMul, mulMat_mul Jet.exp_injective w o h, mulMat_mul Box.exp_injective Box.lower h o]; simp
  refine ⟨T, aT, le_rank n l ou ov (aT.ordinary_onJets ..) (by positivity) ((Acts.boxMul z).ordinary aT) (k.mono fun _ k => ⟨k.1, k.2 _ aT.isFn⟩)
    (by rw [e]; linarith), fun j => ?_⟩
  have aE := (aT.mul (an j)).sub (((an j).value z).mul aT)
  have mul {x y : P → ∀ i, Matrix (ι i) (ι i) Cl} : IsFnMat x → IsFnMat y → IsFnMat fun z i => x z i * y z i := fun ⟨a, f⟩ ⟨b, g⟩ =>
    ⟨a ⊔ b, fun _ _ _ => .sum fun _ _ => ((f _ _ _).mono le_sup_left).mul ((g _ _ _).mono le_sup_right)⟩
  have eE {T} (f : IsFnMat T) (i) : onJets (d / q) z (fun y i => T y i * m j y i - m j z i * T y i) i =
      onJets (d / q) z T i * onJets (d / q) z (m j) i - 1 ⊗ₖ m j z i * onJets (d / q) z T i := by
    have c := ((an j).value (Q := P) z).isFn
    rw [onJets, actOn_jets_sub (mul f (an j).isFn) (mul c f), actOn_jets_mul f (an j).isFn, actOn_jets_mul c f, actOn_jets_const]; rfl
  refine (ordRank_congr (k.mono fun i k => ?_)).trans_le ((rank_le n l ou ov (aE.ordinary_onJets (d / q) z)).trans ?_)
  · have c : u i * (1 : Matrix (Jet P (N i)) (Jet P (N i)) Cl) ⊗ₖ m j z i = (1 : Matrix (Box P (σ.N i / q)) (Box P (σ.N i / q)) Cl) ⊗ₖ m j z i * u i := by
      simp [u, ← mul_kronecker_mul]
    rw [eE aT.isFn, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c, k.2 _ aT.isFn, Matrix.mul_assoc _ (u i), Matrix.mul_assoc _ (u i),
      k.2 _ aT.isFn, k.2 _ (an j).isFn]
    simp only [Matrix.sub_mul, Matrix.mul_assoc, k.1, Matrix.mul_one]
  · gcongr
    refine (ordRank_congr (.of_forall fun i => ?_)).trans_le ((s j).trans (half_le_self pδ.le))
    rw [eE aT.isFn, eE f, e]

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {a : Pencil P K}

theorem Pencil.IsSlow.eventually_intertwine (h : a.IsSlow) (ρ) (p : 0 < ε) : ∀ᶠ q : ℕ in atTop, ∀ z ∈ region P ρ, letI μ i := boxMul (σ.N i / q) z
    ∃ T, IsAnalytic T ∧ ∀ (R : Chart fun i => Box P (σ.N i / q)) (o : a.Off R.sites), ordMap K R (fun _ => 1) = 1 →
      letI τ := ordOp K (R.tens a.chart o.chart) (actOn μ T)
      1 - ε ≤ τ.rank ∧ (τ * a.op R μ - a.value z * τ).rank ≤ ε := by
  obtain ⟨δ, pδ, rfl⟩ : ∃ δ > (0 : ℝ), ε = (card a.Index + 1) * δ := ⟨ε / (card a.Index + 1), by positivity, by field_simp⟩
  filter_upwards [h.slow.eventually_box a.analytic (nonempty_of_chart_one a.chart_one) ρ pδ] with q k z m
  obtain ⟨T, aT, r, s⟩ := k z m
  have oT := (Acts.boxMul (o := fun i => σ.N i / q) z).ordinary aT
  refine ⟨T, aT, fun R o e => ⟨?_, ?_⟩⟩
  · rw [rank_ordOp_of_one (chart_one_tens e a.chart_one _) oT]; nlinarith [(card a.Index).cast_nonneg (α := ℝ)]
  rw [op_eq o, value, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Bop.rank_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ δ fun j _ => ?_).trans (by simp; nlinarith))
  have om := (Acts.boxMul (o := fun i => σ.N i / q) z).ordinary (a.analytic j)
  have oz := (a.analytic j).ordinary z
  refine le_trans ?_ ((rank_ordOp_le (K := K) (R.tens a.chart o.chart) _).trans (s j))
  have d : Disjoint ((↑R.sites)ᶜ ∩ (↑a.chart.sites)ᶜ : Set Site) (R.tens a.chart o.chart).sites := by
    rw [← Set.compl_union, Chart.tens_sites, Finset.coe_union]; exact disjoint_compl_left
  rw [ordOp_sub _, ordOp_mul _, ordOp_mul _, ordOp_one_kronecker e, ← mul_assoc, ← (((o.coef j).inter (h.on j)).commute_ordOp _ d _).eq, mul_assoc,
    mul_assoc, ← mul_sub]
  exact Bop.rank_mul_le_right ..

theorem Pencil.IsSlow.eventually_thin (h : a.IsSlow) (ρ) (p : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ z ∈ region P ρ, |(a.rank fun i => boxMul (σ.N i / q) z) - (a.value z).rank| ≤ ε := by
  filter_upwards [h.eventually_intertwine ρ (half_pos p), eventually_gt_atTop 0] with q k pq z m
  have := NeZero.of_pos pq
  obtain ⟨⟨T, -, k⟩, R, o, -, e⟩ := And.intro (k z m) (a.exists_chart (fun i => Box P (σ.N i / q)) Set.countable_empty)
  have l {τ x y : Bop K} (k : 1 - ε / 2 ≤ τ.rank ∧ (τ * x - y * τ).rank ≤ ε / 2) : |x.rank - y.rank| ≤ ε := by
    have := abs_le.1 ((Bop.abs_rank_sub_le ..).trans k.2)
    rw [abs_le]; constructor <;> linarith [τ.le_rank_mul x, y.le_rank_mul τ, τ.rank_mul_le_right x, y.rank_mul_le_left τ]
  rw [← rank_op o e]; exact l (k R o e)

end SteinbergRankThree
