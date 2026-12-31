import Gln.GaussianModel.RationalPoints.Construction.Transport.Chain.DiscriminantPartition

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport
open Filter Finset Matrix SlopeInstability Plane
variable {k : Type} [Field k] [Ground k] [Uncountable k] [CharZero k] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.Equipped k] [c.spectrum.Growth] {e : c.spectrum.N}

namespace Setting
variable (X : Setting k e) (t : Fin 2 → ℤ) {θ ε w s : ℝ}

omit [CharZero k] in
theorem closed : (On X.sites ⊓ X.S.vars.SubsheafClass).Closed := (On.closed _).inf X.S.vars.closed_sh

theorem step_mem (j) : (On X.sites ⊓ X.S.vars.SubsheafClass).fam _ (X.step j) := Eventually.and (X.on j) (X.allFin j).sh

theorem exists_fibres_few (pos : 0 < θ) : ∃ δ : ℕ → ℝ, 0 ≤ δ ∧ ∑ j ∈ range X.chain.n, δ j ≤ 1000 * X.loss t θ ∧ ∀ᶠ p in general _, ∀ j < X.chain.n,
    ∀ twist (d : ℤ), (∀ ω, (onLine ω t twist).deg = d) → (X.fibres p j (j + 1) twist).HasSectionUpperBound t (X.chain.rank j) (d + X.slope j t) (δ j) := by
  refine ⟨fun j => X.err t θ j + 2 * X.chain.rank j, fun j => by dsimp; linarith [X.rank_le_err t (j := j) pos, X.chain.rank_nonneg j], ?_, ?_⟩
  · rw [sum_add_distrib, sum_err, ← mul_sum, sum_rank]; linarith [X.size_le_loss t pos, X.size_nonneg]
  refine (Set.finite_Iio _).eventually_all.2 fun j l => ?_
  filter_upwards [atMost_of_le X.A t (h := fun a => X.chain.rank j * max (a + X.slope j t) 0 + X.err t θ j) (X.step_mono j.le_succ) fun a Q => by
    simpa [rank_eq] using X.counted t pos l (isBasis_sec (.single 0 a)) Q] with p h twist d deg ω ξ F _ z N m i v
  refine (h twist d deg m i v).trans ?_
  have := mul_le_mul_of_nonneg_left (by grind : max (ξ.deg + d + 2 + X.slope j t) 0 ≤ max (ξ.deg + (d + X.slope j t)) 0 + 2) (X.chain.rank_nonneg j)
  push_cast; linarith

theorem atMost (pos : 0 < θ) : ∀ᶠ p in general _, (X.fibres p 0 X.chain.n 1).AtMost t fun a =>
    ∑ j ∈ range X.chain.n, X.chain.rank j * max (a + X.slope j t) 0 + 1000 * X.loss t θ := by
  filter_upwards [atMost_of_le X.A t (h := fun a => ∑ j ∈ range X.chain.n, (X.chain.rank j * max (a + X.slope j t) 0 + X.err t θ j)) (X.step_mono X.chain.n.zero_le) fun a Q => by
    intro w
    let H j := Fam.Γ (X.A *ᵥ t) w (X.step j) ⊓ Fam.cut (X.A *ᵥ t) w Q (X.step 0)
    refine le_trans ?_ (add_le_add (rk_mono (show H 0 ≤ _ from inf_le_left)) le_rfl)
    refine sub_le_iff_le_add'.1 ((sum_range_sub (fun j => rk (H j)) _).ge.trans (sum_le_sum fun j l => ?_))
    simpa [rank_eq, show Fam.cut (X.A *ᵥ t) (secBasis (.single (0 : M k) a)) ∅ (X.step j) = ⊤ from rfl] using
      (X.counted t pos (mem_range.1 l)).rk_le (X.step_mono j.zero_le) (X.step_mono j.le_succ) (isBasis_sec (.single 0 a)) (disjoint_empty_right Q)] with p h ω ξ F _ z N m i v
  refine (h 1 0 (by simp) m i v).trans ((sum_le_sum (g := fun j => X.chain.rank j * max (ξ.deg + X.slope j t) 0 + 1000 * X.err t θ j) fun j _ => ?_).trans_eq
    (by rw [sum_add_distrib, ← mul_sum, sum_err]))
  have := mul_le_mul_of_nonneg_left (by grind : max (ξ.deg + 0 + 2 + X.slope j t) 0 ≤ max (ξ.deg + X.slope j t) 0 + 2) (X.chain.rank_nonneg j)
  push_cast; linarith [X.rank_le_err t (j := j) pos, X.chain.rank_nonneg j]

theorem graded (pos : 0 < θ) (small : 0 < ε) : ∀ᶠ p in general _, Graded (fun j ω => (X.chain j).1.fibre (place X.A p ω)) X.chain.n t X.chain.rank
    (X.slope · t) (1000 * X.loss t θ + ε) (On X.sites ⊓ X.S.vars.SubsheafClass) := by
  filter_upwards [graded_of_counted X.A t X.step_mono (fun j => (X.allFin j).vector _) (fun _ => X.counted t pos) (fun j _ => X.mean_slope t j) X.closed X.step_mem small]
    with p h ω ξ F _ z m i
  refine (h ξ m i).imp fun N h => ⟨h.1, h.2.1, le_trans ?_ h.2.2⟩
  simp only [← rank_eq, ← size_eq, sum_err]; linarith [X.size_le_loss t pos, X.size_nonneg]

theorem exists_many (short : t 0 ^ 2 + t 1 ^ 2 ≤ 2) (x) (pos : 0 < θ) (pos' : 0 < s) (small : 0 < ε) : ∃ δ K : ℕ → ℝ, 0 ≤ δ ∧
    ∑ j ∈ range X.chain.n, δ j ≤ 1000 * X.loss t θ + ε ∧
    ∑ j ∈ range X.chain.n, K j ≤ X.disc (X.dir t) (.inl x) + 1000 * (s * (X.instability (X.dir t) + X.size) + X.instability (.inl x) / s) + ε ∧
    ∀ᶠ p in general _, ∀ j < X.chain.n, (X.piece p j).Many t (X.chain.rank j) (δ j) (adding X.S X.sites x ((X.chern j).1 x)) (K j) := by
  obtain ⟨K, sum, height⟩ := X.exists_heights t x pos' small
  obtain ⟨η, small, share⟩ := exists_pos_mul_lt small (X.chain.n : ℝ)
  refine ⟨fun j => 34 * X.chain.rank j + X.err t θ j + η, K, fun j => by dsimp; linarith [X.rank_le_err t (j := j) pos, X.chain.rank_nonneg j], ?_, ?_,
    (Set.finite_Iio _).eventually_all.2 fun j l => ?_⟩
  · simp only [sum_add_distrib, ← mul_sum, sum_err, sum_rank, sum_const, card_range, nsmul_eq_mul]; linarith [X.size_le_loss t pos, X.size_nonneg]
  · rw [mul_div_assoc] at sum
    linarith [mul_nonneg pos'.le (add_nonneg (X.instability_nonneg (X.dir t)) X.size_nonneg), div_nonneg (X.instability_nonneg (.inl x)) pos'.le]
  let D := adding X.S X.sites x ((X.chern j).1 x)
  have : D.Fin.HasScalars k := ⟨fun a => ⟨Class.scalar _ a, Class.iInf_apply.2 fun _ => Class.scalar _ a⟩⟩
  have fin {ι : Type} [Finite ι] {Y : (Fam (X.S.I → M k) L).Sub ι} (o : (On X.sites : Class L).fam _ Y) (h : X.S.vars.AllFin X.S.probe Y) : D.Fin.fam _ Y := by
    let b := Module.finBasis ℝ (X.S.I → e.ideal)
    filter_upwards [o, h.probe 0, eventually_all.2 fun i => h.probe (b i)] with p o z h
    exact ⟨o, Class.iInf_apply.2 fun v => (Vars.quadratic X.S.probe z.1.1 z.2 (s := Set.range b) (top_unique (b.span_eq.ge.trans (Submodule.span_le.2 Probe.subset_span)))
      (Set.forall_mem_range.2 fun i => (h i).1) v).1⟩
  obtain ⟨B, full, -⟩ := X.exists_full 0
  have all a Q : X.S.vars.AllFin X.S.probe (polar (X.A *ᵥ t) (X.step j) (X.step (j + 1)) a Q) := full.fin ((full.good _).cut (full.good j).all (Fam.isBasis_std a) _ Q)
  simp only [rank_eq]
  refine (X.counted t pos l).many (D := D) X.A t (fun _ => le_rfl) (X.step_mono j.le_succ) ((X.allFin _).vector _) ((X.allFin _).vector _) (X.mean_slope t j)
    (fin (X.on j) (X.allFin j)) (fun a Q => fin (polar_mem (On.closed _) (X.on _) (X.on _) a Q) (all a Q)) (fun f N N' h h' => ?_) ((height j l).mono fun a h Q S p n => ?_)
    (deg_centringLineBundle _ t) ⟨by rify at short; linarith [le_centringDegree_add t (X.slope_mem j)], centringDegree_add_le t (X.slope_mem j)⟩ small
  · have super := Vars.deg_fibre (X.S.vars.Coef.hasMap_ofMatrix f) (Class.iInf_apply.1 h.2 x) (Class.iInf_apply.1 h'.2 x)
    have ranks := congrArg ((X.chern j).1 x * ·) ((excess_scalarMap_eq_excess_scalarComap f N N').trans (excess_eq_rank_sub_rank_inf₂ ..))
    simp only [D, adding_deg, exc, Lin.Map.image_ofMatrix, Lin.Map.preimage_ofMatrix] at super ranks ⊢; linarith
  · filter_upwards [Vars.deg_general ((all a Q).probe x).fin, Vars.deg_general ((all a S).probe x).fin, Fam.fibre_rk (polar (X.A *ᵥ t) (X.step j) (X.step (j + 1)) a Q),
      Fam.fibre_rk (polar (X.A *ᵥ t) (X.step j) (X.step (j + 1)) a S)] with _ e₁ e₂ e₃ e₄
    simp only [D, adding_deg, e₁, e₂, e₃, e₄]; exact h Q S (by linarith) (by linarith)

def cuts : Finset (Fin 2 → ℤ) := {![1, -1], ![0, 1], ![0, -1], ![-1, 0], ![-1, 2]}

theorem exists_surface (pos : 0 < θ) (pos' : 0 < w) (small : 0 < ε) : ∃ δ : ℕ → ℝ, 0 ≤ δ ∧
    ∑ j ∈ range X.chain.n, δ j ≤ X.disc (X.dir ![1, -1]) (X.dir ![0, 1]) / w + 10000 * ∑ t ∈ cuts, (X.loss t θ + (X.instability (X.dir t) + X.size) / w) + ε ∧
    ∀ᶠ p in general _, ∀ j < X.chain.n, (X.piece p j).Surface ![1, -1] ![0, 1] (X.chain.rank j) (δ j) w (On X.sites ⊓ X.S.vars.SubsheafClass) := by
  obtain ⟨η, small, share⟩ := exists_pos_mul_lt (mul_pos small pos') (X.chain.n + 1 : ℝ)
  obtain ⟨K, sum, start⟩ := X.exists_deficits small
  let a j := ∑ t ∈ cuts, X.err t θ j
  let b j := ∑ t ∈ cuts, X.err₂ t j
  have mem (j i) : X.lines j i ∈ cuts := by rcases Twist.sign_eq (X.slope j) with e | e <;> rw [lines, e.1] <;> revert i <;> decide
  have r := X.chain.rank_nonneg
  have two (t j) : X.chain.rank j ≤ X.err₂ t j := by rw [err₂]; linarith [r j, X.spread_nonneg (X.dir t) j]
  have ha (j i) : X.err (X.lines j i) θ j ≤ a j := single_le_sum (fun t _ => (r j).trans (X.rank_le_err t pos)) (mem j i)
  have hb (j i) : X.err₂ (X.lines j i) j ≤ b j := single_le_sum (fun t _ => (r j).trans (two t j)) (mem j i)
  have ra (j) := (X.rank_le_err _ pos).trans (ha j 0)
  refine ⟨fun j => if j < X.chain.n then 10 * a j + (K j + 8 * b j + η) / w else 0, fun j => ?_, ?_, (Set.finite_Iio _).eventually_all.2 fun j (l : j < _) => ?_⟩
  · dsimp only; split
    · obtain ⟨φ, h, tail⟩ := X.exists_counts pos ‹_›
      refine add_nonneg (by linarith [r j, ra j]) (div_nonneg ?_ pos'.le)
      linarith [h.le_deficit tail (abs_nonneg _) (start j ‹_›), hb j 0, hb j 1, X.rank_eq j, two (X.lines j 0) j]
    · rfl
  · rw [sum_ite_of_true fun _ => mem_range.1]
    have h₁ : 0 ≤ ∑ t ∈ cuts, X.loss t θ := sum_nonneg fun t _ => X.size_nonneg.trans (X.size_le_loss t pos)
    have h₂ : 0 ≤ ∑ t ∈ cuts, (X.instability (X.dir t) + X.size) := sum_nonneg fun t _ => add_nonneg (X.instability_nonneg _) X.size_nonneg
    have sa : ∑ j ∈ range X.chain.n, a j = ∑ t ∈ cuts, X.loss t θ := by simp only [a, sum_comm (t := cuts), sum_err]
    have sb : ∑ j ∈ range X.chain.n, b j = 4 * ∑ t ∈ cuts, (X.instability (X.dir t) + X.size) := by simp only [b, sum_comm (t := cuts), sum_err₂, mul_sum]
    rw [sum_add_distrib (s := cuts), ← sum_div]
    generalize ∑ t ∈ cuts, (X.instability (X.dir t) + X.size) = u at *
    simp only [sum_add_distrib, ← sum_div, ← mul_sum, sa, sb, sum_const, card_range, nsmul_eq_mul]
    field_simp; linarith [mul_nonneg h₁ pos'.le]
  · obtain ⟨φ, h, tail⟩ := X.exists_counts pos l
    have low := h.le_deficit tail (abs_nonneg _) (start j l)
    have p : 0 ≤ (K j + 8 * b j + η) / w := div_nonneg (by linarith [hb j 0, hb j 1, X.rank_eq j, two (X.lines j 0) j]) pos'.le
    simp only [l, ite_true, rank_eq]
    refine h.surface tail small (start j l) X.closed (X.step_mem _) (X.step_mem _) (by linarith [ha j 0, ha j 1, ra j, X.rank_eq j]) ?_
    rw [add_mul, div_mul_cancel₀ _ pos'.ne']
    linarith [mul_nonneg ((r j).trans (ra j)) pos'.le, hb j 0, hb j 1, two (X.lines j 0) j, r j]

end Setting
end GaussianFoundations.Points.Construction.Transport
