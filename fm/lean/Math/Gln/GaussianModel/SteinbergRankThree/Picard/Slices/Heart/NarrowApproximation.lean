import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.SubspaceHeight

noncomputable section

namespace SteinbergRankThree.Picard.Slices
open GaussianFoundations CategoryTheory Limits Pretriangulated Filter Topology Set Triangles Real

variable {T α : Type} [Category.{0} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  [IsTriangulated T] {B : T} {X : α → T} {a : α} {σ : Angles (Cls T)} {K : ℝ} {M : ℝ → ℝ → ℝ} {τ : Twice σ K M} {β c r ε : ℝ}

theorem Angles.HasCuts.exists_triangle (H : σ.HasCuts) (Y : T) (θ : ℝ) (p : 0 < ε) :
    ∃ (A Q : T) (f : A ⟶ Y) (g : Y ⟶ Q) (h : _), Triangle.mk f g h ∈ distTriang T ∧ σ.IsCut θ ε (cls A) (cls Y) (cls Q) := by
  obtain ⟨_, _, c⟩ := H.exists_isCut (cls Y) θ p
  obtain ⟨A, f, rfl, rfl⟩ := exists_of_tri c.tri
  obtain ⟨Q, g, h, m⟩ := distinguished_cocone_triangle f
  exact ⟨A, Q, f, g, h, m, (show cone f = cls Q from cone_eq m) ▸ c⟩

namespace Picture

variable (P : Picture τ.ρ X) {U V : P.L.Sub Unit} (H : σ.HasCuts)

theorem ht_submodular (u : U ≤ P.top a) (v : V ≤ P.top a) : P.ht a (U ⊓ V) + P.ht a (U ⊔ V) ≤ P.ht a U + P.ht a V := by
  convert P.ht_fibre (𝟙 _) u v using 3
  · refine SetLike.ext fun x => ?_
    simp only [Lin.Sub.mem_inf, Lin.Map.mem_preimage, and_congr_right_iff]
    exact fun m => by rw [P.map_id (u m)]
  · congr 1; refine SetLike.ext fun x => ?_
    rw [Lin.Map.mem_image]
    exact ⟨fun m => ⟨x, m, P.map_id (u m)⟩, fun ⟨y, m, e⟩ => by rwa [← e, P.map_id (u m)]⟩

theorem ht_le_of_narrow (n : Narrow (P.ht a) (P.top a) U r) (v : V ≤ P.top a) : P.ht a U + (1 - r) * exc V U ≤ P.ht a V + (1 + r) * exc U V := by
  rw [excess_eq_rank_sub_rank_inf₂ U, exc, sup_comm]
  linarith [n.low (inf_le_left (b := V)), n.high le_sup_left (sup_le n.le v), P.ht_submodular n.le v]

include H in
theorem exists_high (m : |β| ≤ 1 / 3) (l : 1 + β + |β| / 10 < c) (f : B ⟶ X a) (p : 0 < ε) : ∃ (B' : T) (g : B' ⟶ X a),
    σ.below β (cone g) ≤ ε ∧ exc (P.im a f) (P.im a g) ≤ ε ∧ P.deg g ≤ P.deg f + c * (rk (P.im a g) - rk (P.im a f)) + ε := by
  have c0 : 0 ≤ c := by grind
  have u := P.unit_pos.le; have m0 := τ.M_nonneg β c
  obtain ⟨η, q, h⟩ := exists_pos_mul_lt p (1 + P.unit * (2 + 4 * c + M β c))
  obtain ⟨B₁, C, i, j, _, s, k⟩ := H.exists_triangle B (π / 2) q
  obtain ⟨Q, w, d, s'⟩ := distinguished_cocone_triangle (i ≫ f)
  obtain ⟨A, Q', x, y, _, t, k'⟩ := H.exists_triangle Q β q
  obtain ⟨B', g, _, t'⟩ := distinguished_cocone_triangle₁ (w ≫ y)
  have z : (i ≫ f) ≫ w = 0 := comp_distTriang_mor_zero₁₂ _ s'
  obtain ⟨n, e⟩ := Triangle.coyoneda_exact₂ _ t' (i ≫ f) (show (i ≫ f) ≫ w ≫ y = 0 by rw [← Category.assoc, z, zero_comp])
  have small : τ.ρ.rk f ≤ τ.ρ.rk (i ≫ f) + 2 * η := by
    have e : τ.ρ.rk i + τ.ρ.rk j = τ.ρ.rk (𝟙 B) := τ.ρ.exact s
    have := τ.ρ.le_target j
    rw [τ.rk_one, Angles.h] at this
    linarith [τ.ρ.sylvester i f, le_of_abs_le (k.right (t := -(π / 2)) (by linarith [pi_pos])), le_of_abs_le (k.right (t := -(π / 2) + π) (by linarith))]
  have shifted : τ.ρ.rk (x ≫ d) ≤ 2 * η := by
    grw [τ.ρ.le_target, τ.rk_one]
    rw [show cls (B₁⟦(1 : ℤ)⟧) = shift (cls B₁) from rfl, σ.h_shift, Angles.h]
    linarith [le_of_abs_le (k.left (t := -(π / 2) + π) (by linarith)), le_of_abs_le (k.left (t := -(π / 2) + π + π) (by linarith [pi_pos])),
      σ.lin_add_pi (θ := -(π / 2) + π) (cls B₁)]
  have step (ρ : Rank T) : ρ.rk g = ρ.rk (i ≫ f) + ρ.rk x - ρ.rk (x ≫ d) := by
    have : ρ.rk g + ρ.rk (w ≫ y) = ρ.rk (i ≫ f) + ρ.rk w := (ρ.exact t').trans (ρ.exact s').symm
    have : ρ.rk (biprod.desc x w) = ρ.rk x + ρ.rk (w ≫ y) := ρ.rk_desc t w
    have : ρ.rk (biprod.desc w x) = ρ.rk w + ρ.rk (x ≫ d) := ρ.rk_desc (rot_of_distTriang _ s') x
    have : ρ.rk (biprod.desc x w) = ρ.rk (biprod.desc w x) := by
      apply le_antisymm <;> exact ρ.le_of_comp (biprod.desc biprod.inr biprod.inl) (by ext <;> simp)
    linarith
  have bounds : 0 ≤ P.unit * η ∧ 0 ≤ P.unit * c * η ∧ 0 ≤ P.unit * M β c * η := by split_ands <;> positivity
  refine ⟨B', g, ?_, ?_, ?_⟩
  · rw [show cone g = cls Q' from cone_eq t']; linarith [k'.below_le]
  · grw [← P.im_le (f := i ≫ f) (g := g) n e.symm, excess_of_ge₂ (P.im_le i rfl), P.rk_im, P.rk_im, small]; linarith
  · simp only [deg, P.rk_im, step]
    linear_combination P.unit * (τ.low x m l + M β c * k'.above_le + c * (small + shifted) + τ.ρ'.comp_le_right i f + τ.ρ'.nonneg (x ≫ d)) +
      h + q + 2 * bounds.1

include H in
theorem exists_low (m : β ∈ Icc 0 (1 / 3)) (c0 : 0 ≤ c) (l : c < 1 + 9 / 10 * β) (f : B ⟶ X a) (p : 0 < ε) (b : σ.below (-β) (cone f) ≤ ε) :
    ∃ (B' : T) (g : B' ⟶ X a), σ.loss β g ≤ 3 * ε ∧ P.im a g ≤ P.im a f ∧
      P.deg g + c * (rk (P.im a f) - rk (P.im a g)) ≤ P.deg f + P.unit * (K + M β c) * ε := by
  have u := P.unit_pos.le; have m0 := τ.M_nonneg β c; have k0 := τ.K_nonneg
  obtain ⟨B', C, i, j, _, s, k⟩ := H.exists_triangle B β p
  refine ⟨B', i ≫ f, ?_, P.im_le i rfl, ?_⟩
  · grw [Angles.loss, σ.below_le (tri_comp i f), show cone i = cls C from cone_eq s]
    linarith [k.above_le, k.below_le, σ.below_mono (cls C) (neg_le_self m.1)]
  · have e (ρ : Rank T) : ρ.rk i + ρ.rk j = ρ.rk (𝟙 B) := ρ.exact s
    have x := τ.high (β := β) (c := c) j (by grind) (by grind)
    have y : σ.below (-(1 / 2)) (cone f) ≤ ε := (σ.below_mono _ (by linarith [m.2])).trans b
    simp only [deg, P.rk_im]
    linear_combination P.unit * (x + M β c * k.below_le + c * (τ.ρ.sylvester i f - e τ.ρ) + e τ.ρ' + τ.ρ'.comp_le_left i f + τ.inj' f + K * y)

include H in
theorem exists_near (n : Narrow (P.ht a) (P.top a) U r) (m : r ∈ Icc 0 (1 / 4)) (p : 0 < ε) :
    ∃ (B : T) (f : B ⟶ X a), dist (P.im a f) U ≤ ε ∧ σ.loss (10 / 9 * (r + 1 / 500)) f ≤ ε := by
  obtain ⟨r0, r1⟩ := m
  set β := 10 / 9 * (r + 1 / 500) with hβ
  obtain ⟨η, rfl⟩ : ∃ η, ε = 10 ^ 8 * η := ⟨ε / 10 ^ 8, by ring⟩
  have q : 0 < η := by linarith
  obtain ⟨δ, d0, d1⟩ := exists_pos_mul_lt q (1 + P.unit * (K + M β (1 + r + 1 / 1000)))
  have pos : 0 ≤ P.unit * (K + M β (1 + r + 1 / 1000)) * δ := by
    have := P.unit_pos; have := τ.K_nonneg; have := τ.M_nonneg β (1 + r + 1 / 1000); positivity
  obtain ⟨B, f, t, h⟩ := P.exists_seq n.le
  obtain ⟨i, d, h⟩ := ((Metric.tendsto_nhds.1 t η q).and (h η q)).exists
  obtain ⟨B₁, g, b, e, k⟩ := P.exists_high H (β := -β) (c := 1 - r - 1 / 1000) (by grind) (by grind) (f i) d0
  obtain ⟨B₂, g', loss, l, k'⟩ := P.exists_low H (c := 1 + r + 1 / 1000) (β := β) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) g d0 b
  refine ⟨B₂, g', ?_, by linarith⟩
  have x := P.ht_le_of_narrow n (P.im_le_top g); have y := P.ht_le_of_narrow n (P.im_le_top g')
  grw [P.ht_im_le] at x y
  generalize P.im a (f i) = V at *; generalize P.im a g = W at *; generalize P.im a g' = W' at *
  rw [dist_eq_excess_add_excess] at d ⊢
  have c0 : 0 ≤ 1 - r - 1 / 1000 := by linarith
  have p₂ : exc U W ≤ 2 * η := by linarith [excess_triangle₄ U V W, exc_nonneg V U]
  have rη := mul_le_mul_of_nonneg_right r1 q.le; have rη' := mul_nonneg r0 q.le
  grw [show rk W - rk V ≤ exc W U + η by linarith [rk_le_rk_add_excess W U, rk_le_rk_add_excess U V, exc_nonneg V U]] at k
  grw [p₂] at x
  have q₂ : exc W U ≤ 6000 * η := by linarith
  grw [← show exc U W' - 2 * η ≤ rk W - rk W' by linarith [excess_triangle₄ U W W', excess_of_ge₂ l]] at k'
  linarith [excess_mono₃ l (le_refl U), mul_nonneg r0 (exc_nonneg W U), mul_nonneg c0 (exc_nonneg W' U), exc_nonneg W' U]

structure Rep (a : α) (β : ℝ) (U : P.L.Sub Unit) (C : ℕ → Cls T) : Prop where
  mem : β ∈ Icc 0 (1 / 3)
  below : σ.below (-(1 / 2)) (cls (X a)) ≤ 0
  out : ∃ (B : ℕ → T) (f : ∀ n, B n ⟶ X a), (∀ n, cls (B n) = C n) ∧ Tendsto (fun n => P.im a (f n)) atTop (𝓝 U) ∧
    Tendsto (fun n => σ.loss β (f n)) atTop (𝓝 0)

include H in
theorem exists_rep (n : Narrow (P.ht a) (P.top a) U r) (m : r ∈ Icc 0 (1 / 4)) (z : σ.below (-(1 / 2)) (cls (X a)) ≤ 0) :
    ∃ C, P.Rep a (10 / 9 * (r + 1 / 500)) U C := by
  choose B f d l using fun i : ℕ => P.exists_near H n m (ε := 1 / (i + 1)) (by positivity)
  have t := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact ⟨_, by grind, z, B, f, fun _ => rfl, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) d t),
    squeeze_zero (fun _ => σ.loss_nonneg ..) l t⟩

variable {P} {C : ℕ → Cls T} (h : P.Rep a β U C)
include h

theorem Rep.le_top : U ≤ P.top a := let ⟨_, _, _, t, _⟩ := h.out; le_of_tendsto' t fun _ => P.im_le_top _

theorem Rep.mono {β'} (l : β ≤ β') (k : β' ≤ 1 / 3) : P.Rep a β' U C :=
  let ⟨B, f, e, t, z⟩ := h.out
  ⟨⟨h.mem.1.trans l, k⟩, h.below, B, f, e, t, squeeze_zero (fun _ => σ.loss_nonneg ..) (fun _ => σ.loss_anti _ l) z⟩

theorem Rep.tendsto_rk : Tendsto (fun n => P.unit * (σ.Z (C n)).re) atTop (𝓝 (rk U)) := by
  obtain ⟨B, f, e, t, z⟩ := h.out
  refine ((continuous_rk.tendsto _).comp t).congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun n => e n ▸ (P.abs_rk_sub_le h.below (β := β) (by linarith [h.mem.2]) (f n)).1) ?_)
  simpa using (z.const_mul _).const_mul _

theorem Rep.tendsto_ht : Tendsto (fun n => P.unit * ((σ.Z (C n)).re + (σ.Z (C n)).im)) atTop (𝓝 (P.ht a U)) := by
  obtain ⟨B, f, e, t, z⟩ := h.out
  refine Tendsto.congr_dist (f₁ := fun n => P.deg (f n)) (tendsto_order.2 ⟨fun s l => ?_, fun s l => ?_⟩) (squeeze_zero (fun _ => dist_nonneg)
    (fun n => e n ▸ (P.abs_rk_sub_le h.below (β := β) (by linarith [h.mem.2]) (f n)).2) (by simpa using (z.const_mul _).const_mul _))
  · exact (P.eventually_lt (fun _ => P.im_le_top _) t l).mono fun n k => k.trans_le (P.ht_im_le _)
  · have c : Continuous fun p : _ × ℝ => P.ht a U + (1 + 1) * exc p.1 U + P.unit * ((M β (1 + 1) + M (-β) (1 - 1)) * p.2) := by fun_prop
    filter_upwards [((c.tendsto _).comp (t.prodMk_nhds z)).eventually_lt_const (u := s) (by simpa)] with n k
    exact lt_of_le_of_lt (by simpa using P.deg_le_ht h.mem (r := 1) (by linarith [h.mem.2]) (f n) h.le_top) k

theorem Rep.narrow (l : 11 / 10 * β < r) : Narrow (P.ht a) (P.top a) U r := by
  have main {V} (v : V ≤ P.top a) : P.ht a U ≤ P.ht a V + (1 + r) * exc U V - (1 - r) * exc V U := le_of_forall_lt_imp_le_of_dense fun s k => by
    obtain ⟨B, f, -, t, z⟩ := h.out
    have c : Continuous fun p : _ × ℝ =>
      P.ht a V + (1 + r) * exc p.1 V - (1 - r) * exc V p.1 + P.unit * ((M β (1 + r) + M (-β) (1 - r)) * p.2) := by fun_prop
    simpa using ge_of_tendsto ((c.tendsto _).comp (t.prodMk_nhds z)) (b := s) <| (P.eventually_lt (fun _ => P.im_le_top _) t k).mono fun n k => by
      dsimp; linarith [P.deg_le_ht h.mem l (f n) v, P.ht_im_le (f n)]
  refine ⟨h.le_top, fun k => ?_, fun k v => ?_⟩
  · simpa [excess_eq_zero₂.2 k, excess_of_ge₂ k] using main (k.trans h.le_top)
  · simpa [excess_eq_zero₂.2 k, excess_of_ge₂ k, le_sub_iff_add_le] using main v

end Picture

end SteinbergRankThree.Picard.Slices
