import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.ChartIndependence

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms Half Filter Matrix Topology
open Fintype (card)
open scoped Kronecker

variable [Datum] {σ : Scale} {P : Type} [Leaf P] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V W : σ → Type} {a : Pencil P K} {R : Chart V}
  {μ μ' : ∀ i, (P → Cl) → Matrix (V i) (V i) Cl} {ν : ∀ i, (P → Cl) → Matrix (W i) (W i) Cl} {ρ : ℕ} {θ θ' C ε r : ℝ}
  {u : ∀ i, Matrix (W i) (V i) Cl} {v : ∀ i, Matrix (V i) (W i) Cl} {φ : Bop K → ℝ}

theorem Acts.fromBlocks {b : ∀ i, (P → Cl) → Matrix (V i) (W i) Cl} {c : ∀ i, (P → Cl) → Matrix (W i) (V i) Cl} (h : Acts μ) (hb : Acts b)
    (hc : Acts c) (k : Acts ν) : Acts fun i f => fromBlocks (μ i f) (b i f) (c i f) (ν i f) where
  map_add i _ _ _ x y := by rw [h.map_add i x y, hb.map_add i x y, hc.map_add i x y, k.map_add i x y, fromBlocks_add]
  map_smul i _ _ x y := by rw [h.map_smul i x y, hb.map_smul i x y, hc.map_smul i x y, k.map_smul i x y, fromBlocks_smul]
  blocks m := ((h.blocks m).fromBlocks (hb.blocks m) (hc.blocks m) (k.blocks m)).of_entries <| by
    rintro i p - e ⟨x | x, x'⟩ ⟨y | y, y'⟩
    exacts [e (.inl (x, x')) (.inl (y, y')), e (.inl (x, x')) (.inr (y, y')), e (.inr (x, x')) (.inl (y, y')), e (.inr (x, x')) (.inr (y, y'))]

macro_rules | `(tactic| acts_step) => `(tactic| with_reducible apply Acts.fromBlocks)

namespace Pencil
variable (a)

theorem rank_nonneg (μ : ∀ i, (P → Cl) → Matrix (V i) (V i) Cl) : 0 ≤ a.rank μ := Real.iSup_nonneg fun _ => Bop.rank_nonneg _
theorem rank_le_one (μ : ∀ i, (P → Cl) → Matrix (V i) (V i) Cl) : a.rank μ ≤ 1 := Real.iSup_le (fun _ => Bop.rank_le_one _) zero_le_one
protected theorem len_nonneg (μ : ∀ i, (P → Cl) → Matrix (V i) (V i) Cl) (θ) : 0 ≤ a.len μ θ := Real.iSup_nonneg fun _ => Bop.len_nonneg ..

variable [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [HasChart V] [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] [HasChart W]

theorem tendsto_len (h : Acts μ := by acts) : Tendsto (fun θ => a.len μ θ / θ) atTop (𝓝 (a.rank μ)) := by
  obtain ⟨R, o, -, e⟩ := a.exists_chart V Set.countable_empty
  simpa only [len_op o e _ h, rank_op o e h] using (a.op R μ).tendsto_len

theorem exists_rank_le (h : Acts μ) (ρ) (p : 0 < ε) : ∃ θ, ∀ μ', Acts μ' → (SmallOn ρ θ fun i f => μ i f - μ' i f) → a.rank μ ≤ a.rank μ' + ε := by
  obtain ⟨R, o, -, e⟩ := a.exists_chart V Set.countable_empty
  obtain ⟨c, -, n⟩ := a.exists_norm_op_le ρ
  obtain ⟨δ, q, l⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((Bop.isClosed_rank_le (a.rank μ - ε)).compl_mem_nhds (x := a.op R μ) (by simpa [rank_op o e h]))
  refine ⟨c - Real.logb ℓ δ, fun μ' k s => ?_⟩
  have n := n R _ _ s
  rw [op_sub h k, sub_sub_cancel, Real.rpow_logb (mod_cast ell_pos) (mod_cast one_lt_ell.ne') q] at n
  exact le_of_lt (by simpa [rank_op o e k, sub_lt_iff_lt_add] using l (mem_closedBall_iff_norm'.2 n))

theorem rank_sum_le {α : Type} (s : Finset α) {μ : α → ∀ i, (P → Cl) → Matrix (V i) (V i) Cl} (h : ∀ x, Acts (μ x)) :
    (a.rank fun i f => ∑ x ∈ s, μ x i f) ≤ ∑ x ∈ s, a.rank (μ x) := by
  obtain ⟨R, o, -, e⟩ := a.exists_chart V Set.countable_empty
  grw [← rank_op o e (.sum h), op_sum s h, Bop.rank_sum_le]; simp [rank_op o e (h _)]

theorem size_kronecker (s : Bop.IsSize φ) (h : Acts μ) :
    ⨆ R, φ (a.op R fun i f => μ i f ⊗ₖ (1 : Matrix (W i) (W i) Cl)) = ⨆ R, φ (a.op R μ) := by
  obtain ⟨R, o, -, e⟩ := a.exists_chart V Set.countable_empty
  obtain ⟨R', o', d, e'⟩ := a.exists_chart W R.sites.countable_toSet
  rw [Finset.disjoint_coe] at d
  have k := size_op s (o.tens o' d) (h.kronecker .one)
  rw [op_kronecker o o' d .one h, ordOp_eq_one.2 e', one_mul, size_op s o h, ordOp_eq_one.2 e, ordOp_eq_one.2 (chart_one_tens e e' d)] at k
  simpa using k.symm

theorem len_kronecker (θ) (h : Acts μ := by acts) : a.len (fun i f => μ i f ⊗ₖ (1 : Matrix (W i) (W i) Cl)) θ = a.len μ θ :=
  a.size_kronecker (Bop.isSize_len θ) h

theorem rank_kronecker (h : Acts μ := by acts) : a.rank (fun i f => μ i f ⊗ₖ (1 : Matrix (W i) (W i) Cl)) = a.rank μ :=
  a.size_kronecker Bop.isSize_rank h

theorem exists_sum_chart (l : ∀ᶠ i in σ.𝒰, card (V i) ≤ C * card (W i)) : ∃ (R : Chart fun i => V i ⊕ W i) (w w' : ℝ), 0 < w' ∧ w ≤ C * w' ∧
    (ordOp K R fun _ => fromBlocks 1 0 0 0).rank = w ∧ (ordOp K R fun _ => fromBlocks 0 0 0 1).rank = w' ∧ ∀ φ, Bop.IsSize φ →
      (∀ μ : ∀ i, (P → Cl) → Matrix (V i) (V i) Cl, Acts μ → φ (a.op R fun i f => fromBlocks (μ i f) 0 0 0) = w * ⨆ R, φ (a.op R μ)) ∧
      ∀ ν : ∀ i, (P → Cl) → Matrix (W i) (W i) Cl, Acts ν → φ (a.op R fun i f => fromBlocks 0 0 0 (ν i f)) = w' * ⨆ R, φ (a.op R ν) := by
  have : HasChart fun i => V i ⊕ W i :=
    ⟨by simpa using (HasChart.poly (V := V)).add (HasChart.poly (V := W)), (HasChart.nonempty (V := V)).mono fun _ h => h.map .inl⟩
  obtain ⟨R, o, -, e⟩ := a.exists_chart (fun i => V i ⊕ W i) Set.countable_empty
  have t {U : σ → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] (j : ∀ i, U i ↪ V i ⊕ W i) :
      Tendsto (fun i => (card (U i) / (card (V i) + card (W i)) : ℝ)) σ.𝒰 (𝓝 (ordOp K (R.comap j) fun _ => 1).rank) := by
    have := (adic K ⊥).tendsto_top_comap R j
    rw [adic_top, adic_top, e] at this; simpa [Bop.rank] using this
  have x i (m : Matrix (V i) (V i) Cl) : Adic.incl Cl (.inl : _ ↪ V i ⊕ W i) * m * (Adic.incl Cl (.inl : _ ↪ V i ⊕ W i))ᵀ = fromBlocks m 0 0 0 := by
    ext (_ | _) (_ | _) <;> simp [Adic.incl, Matrix.mul_apply, Matrix.one_apply]
  have y i (m : Matrix (W i) (W i) Cl) : Adic.incl Cl (.inr : _ ↪ V i ⊕ W i) * m * (Adic.incl Cl (.inr : _ ↪ V i ⊕ W i))ᵀ = fromBlocks 0 0 0 m := by
    ext (_ | _) (_ | _) <;> simp [Adic.incl, Matrix.mul_apply, Matrix.one_apply]
  have k := le_of_tendsto_of_tendsto (t fun _ => .inl) ((t fun _ => .inr).const_mul C) (l.mono fun i l => by simp only [← mul_div_assoc]; gcongr)
  have s := tendsto_nhds_unique_of_eventuallyEq ((t fun _ => .inl).add (t fun _ => .inr)) (tendsto_const_nhds (x := 1))
    ((HasChart.nonempty (V := V)).mono fun i _ => by field_simp)
  refine ⟨R, _, _, (Bop.rank_nonneg _).lt_of_ne' fun z => by rw [z] at k s; linarith, k, ?_, ?_, fun φ s => ⟨fun μ h => ?_, fun μ h => ?_⟩⟩
  · simp only [ordOp_comap R (fun _ => .inl) .one, x]
  · simp only [ordOp_comap R (fun _ => .inr) .one, y]
  · rw [← size_op (R := R.comap fun _ => .inl) s o h, op_comap o _ h]; simp only [x]
  · rw [← size_op (R := R.comap fun _ => .inr) s o h, op_comap o _ h]; simp only [y]

omit [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (W i)] [HasChart V] [HasChart W] in
theorem op_fromBlocks (R : Chart fun i => V i ⊕ W i) (ou : Ordinary u) (ov : Ordinary v) (h : Acts μ) :
    (ordOp K R fun i => fromBlocks 0 0 (u i) 0) * (a.op R fun i f => fromBlocks (μ i f) 0 0 0) * (ordOp K R fun i => fromBlocks 0 (v i) 0 0) =
      a.op R fun i f => fromBlocks 0 0 0 (u i * μ i f * v i) := by
  rw [← op_mul]; simp [fromBlocks_multiply]

theorem rank_mul_le (l : ∀ᶠ i in σ.𝒰, card (V i) ≤ C * card (W i)) (ou : Ordinary u) (ov : Ordinary v) (h : Acts μ := by acts) :
    (a.rank fun i f => u i * μ i f * v i) ≤ C * a.rank μ := by
  obtain ⟨R, w, w', p, l, -, -, k⟩ := a.exists_sum_chart l
  obtain ⟨x, y⟩ := k _ Bop.isSize_rank
  have : w' * (a.rank fun i f => u i * μ i f * v i) ≤ w * a.rank μ := by
    rw [Pencil.rank, Pencil.rank, ← x _ h, ← y _ (by acts), ← a.op_fromBlocks R ou ov h]
    exact (Bop.rank_mul_le_left ..).trans (Bop.rank_mul_le_right ..)
  exact le_of_mul_le_mul_left (by nlinarith [a.rank_nonneg μ]) p

theorem sum_len_le {α : Type} [Fintype α] (w : α → ℕ) (e : α → ∀ i, W i → V i) (l : ∀ᶠ i in σ.𝒰, card (V i) ≤ C * card (W i))
    (z : ∀ x y, x ≠ y → w x ≤ w y → ∀ i f, (μ i f).submatrix (e x i) (e y i) = 0) (θ) (h : Acts μ := by acts) :
    ∑ x, a.len (fun i f => (μ i f).submatrix (e x i) (e x i)) θ ≤ C * a.len μ θ := by
  obtain ⟨R, r, r', p, l, -, -, k⟩ := a.exists_sum_chart l
  obtain ⟨k, k'⟩ := k _ (Bop.isSize_len θ)
  have m x y i f : submatrix (1 : Matrix (V i) (V i) Cl) (e x i) id * μ i f * submatrix (1 : Matrix (V i) (V i) Cl) id (e y i) =
      (μ i f).submatrix (e x i) (e y i) := by
    ext; simp [Matrix.mul_apply, Matrix.one_apply]
  have b x y := a.op_fromBlocks R (Ordinary.one.submatrix (e x) fun _ => id) (Ordinary.one.submatrix (fun _ => id) (e y)) h
  simp only [m] at b
  have s := Bop.sum_len_le .univ w (fun x => norm_ordOp_le_one (C := 1) R (.of_forall ?_)) (fun x => norm_ordOp_le_one (C := 1) R (.of_forall ?_))
    (fun x y n l => (b x y).trans (by simp [z x y n l])) θ
  · simp only [b, k _ h, k' _ (h.submatrix _ _), ← Finset.mul_sum] at s
    have := a.len_nonneg μ θ
    unfold Pencil.len at *
    exact le_of_mul_le_mul_left (by nlinarith) p
  all_goals rintro i (_ | _) (_ | _) <;> simp [Matrix.one_apply, apply_ite (‖·‖ ≤ (1 : ℝ))]

variable {a}

theorem len_div_mono (n : a.IsIntegral ρ) (s : SmallOn ρ 0 μ) (p : 0 < θ) (l : θ ≤ θ') (h : Acts μ := by acts) : a.len μ θ / θ ≤ a.len μ θ' / θ' := by
  obtain ⟨R, o, -, e⟩ := a.exists_chart V Set.countable_empty
  simp only [← len_op o e _ h]
  exact ValuedField.len_div_mono (Bop.norm_le_one_iff.1 (by simpa using norm_op_le n s R)) p l

theorem len_le_rank (n : a.IsIntegral ρ) (s : SmallOn ρ 0 μ) (p : 0 ≤ θ) (h : Acts μ := by acts) : a.len μ θ ≤ θ * a.rank μ := by
  obtain ⟨R, o, -, e⟩ := a.exists_chart V Set.countable_empty
  simpa [len_op o e _ h, rank_op o e h] using Bop.len_le_rank (norm_op_le n s R) p

theorem sub_len_le {c : ℕ} (n : a.IsIntegral ρ) (s : SmallOn ρ 0 μ) (s' : SmallOn ρ 0 ν) (p : 0 ≤ θ) (l : ∀ᶠ i in σ.𝒰, card (V i) ≤ C * card (W i))
    (e : ∀ᶠ i in σ.𝒰, (∀ x y, ‖u i x y‖ ≤ 1) ∧ (∀ x y, ‖v i x y‖ ≤ ℓ ^ (c * σ.N i)) ∧
      ∀ x y, ‖(u i * v i - 1 : Matrix _ _ Cl) x y‖ ≤ (ℓ : ℝ) ^ (-θ * σ.N i))
    (d : SmallOn ρ (c + θ) fun i f => ν i f * u i - u i * μ i f) (ou : Ordinary u) (ov : Ordinary v) (h : Acts μ := by acts)
    (k : Acts ν := by acts) : θ - a.len ν θ ≤ C * (c + θ - a.len μ (c + θ)) := by
  obtain ⟨R, w, w', q, l, x, y, z⟩ := a.exists_sum_chart l
  have := Bop.sub_len_le (e := ordOp K R fun _ => fromBlocks 1 0 0 0) (e' := ordOp K R fun _ => fromBlocks 0 0 0 1)
    (a := a.op R fun i f => fromBlocks (μ i f) 0 0 0) (b := a.op R fun i f => fromBlocks 0 0 0 (ν i f))
    (u := ordOp K R fun i => fromBlocks 0 0 (u i) 0) (v := ordOp K R fun i => fromBlocks 0 (v i) 0 0) (c := c) p
    ⟨norm_ordOp_le_one (C := 1) R (.of_forall fun _ => by simp [Matrix.one_apply, apply_ite (‖·‖ ≤ (1 : ℝ))]),
      norm_ordOp_le_one (C := 1) R (.of_forall fun _ => by simp [Matrix.one_apply, apply_ite (‖·‖ ≤ (1 : ℝ))]),
      (norm_op_le n (s.of_entries (by simp +contextual)) R).trans (by simp), (norm_op_le n (s'.of_entries (by simp +contextual)) R).trans (by simp),
      norm_ordOp_le_one (C := 1) R (e.mono fun _ e => by simp [e.1])⟩
    (norm_ordOp_le R (by positivity) (e.mono fun _ e => by simp [← pow_mul, e.2.1])) ⟨?_, ?_, ?_, ?_, ?_⟩ ?_ ?_
  · rw [x, y, (z _ (Bop.isSize_len _)).1 _ h, (z _ (Bop.isSize_len _)).2 _ k] at this
    have b := len_le_rank (θ := c + θ) n s (by positivity) h
    grw [rank_le_one] at b
    unfold Pencil.len at *
    exact le_of_mul_le_mul_left (by nlinarith) q
  iterate 3 · rw [← ordOp_mul]; simp [fromBlocks_multiply]
  · rw [← op_mul_left]; simp [fromBlocks_multiply]
  · rw [← op_mul_right]; simp [fromBlocks_multiply]
  · rw [← ordOp_mul, ← ordOp_sub]
    refine norm_ordOp_le R (by positivity) (e.mono fun i e => ?_)
    rw [← Real.rpow_mul_natCast (by positivity)]
    simpa [fromBlocks_multiply, Real.rpow_nonneg] using e.2.2
  · rw [← op_mul_left, ← op_mul_right, ← op_sub]
    exact norm_op_le n (d.of_entries (by simp +contextual [fromBlocks_multiply])) R

end Pencil
end SteinbergRankThree
