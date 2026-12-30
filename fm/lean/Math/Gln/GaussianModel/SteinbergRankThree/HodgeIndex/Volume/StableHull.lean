import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.StableHullLimit

namespace SteinbergRankThree.Hodge.Family
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {𝓢} {𝓕 : Family V 𝓢} {X Y Z K : ℕ → Sys Ω} {N A A' C : ℕ → Ω.Sub Unit}
  {Λ Λ' B B' c ε σ θ : ℝ} {α : Type}

theorem isHull_hull (x : 𝓕.Sourced X) : IsHull (𝓕.hull X) :=
  isHull_of_tendsto (g := fun i Λ => 𝓕.term X Λ i)
    (((𝓕.tendsto_fst_ultrafilter.eventually x).and 𝓕.eventually_over_and_pos).mono fun _ h => isHull_term h.1 h.2) (tendsto_term x)

theorem Over.isHull (x : 𝓕.Over X) : IsHull (𝓕.hull X) := isHull_hull x.sourced

theorem hull_nonneg (x : 𝓕.Over X) (l : 0 ≤ Λ) : 0 ≤ 𝓕.hull X Λ := x.isHull.nonneg l
theorem price_hull_le_parameter₄ (x : 𝓕.Over X) (l : 0 ≤ Λ) : 𝓕.hull X Λ ≤ Λ := x.isHull.le l
theorem hull_mono (x : 𝓕.Over X) (l : 0 ≤ Λ) (l' : Λ ≤ Λ') : 𝓕.hull X Λ ≤ 𝓕.hull X Λ' := x.isHull.mono l l'

theorem PositivePartCovers.hull_nonneg {s : Finset α} {c} {X : α → ℕ → Sys Ω} (h : 𝓕.PositivePartCovers s c X) (x : ∀ a ∈ s, 𝓕.Sourced (X a)) (l : 0 ≤ Λ) :
    0 ≤ ∑ a ∈ s, c a * 𝓕.hull (X a) Λ := le_of_forall_pos_le_add fun δ d => by
  obtain ⟨ε, e, lt⟩ := exists_pos_mul_lt d Λ
  refine ge_of_tendsto ((tendsto_finsetSum s fun a m => (tendsto_term (x a m) l).const_mul _).add_const δ) ?_
  filter_upwards [𝓕.tendsto_fst_ultrafilter.eventually (h.2 ε e), 𝓕.eventually_over_and_pos] with ⟨n, p⟩ h ⟨o, z⟩
  have u := mul_pos z (𝓕.sq_unit_pos n)
  simp only [term, ← mul_div_assoc, ← Finset.sum_div, mul_comm p.1] at u ⊢
  generalize p.2 * 𝓕.unit n ^ 2 = κ at u ⊢
  linear_combination (norm := (apply le_of_eq; field)) h p.1 o.top _ (mul_nonneg u.le l) / κ + lt.le

theorem Covers.hull_le (h : 𝓕.Covers X Y) (x : 𝓕.Over X) (y : 𝓕.Over Y) (l : 0 ≤ Λ) : 𝓕.hull Y Λ ≤ 𝓕.hull X Λ := by
  simpa using h.outweighs.hull_nonneg (by simp [x.sourced, y.sourced]) l

theorem hull_le_mul (x : 𝓕.Over X) (y : 𝓕.Over Y) (l : 0 ≤ Λ) : 𝓕.hull X Λ ≤ 𝓕.hull (X * Y) Λ := (covers_mul x y).hull_le (x.mul y) x l

theorem hull_mul_le (x : 𝓕.Over X) (l : 0 ≤ Λ) (e : 0 < ε) :
    ∃ δ > 0, ∀ Z : ℕ → Sys Ω, (∀ᶠ n in 𝓕.𝒰, V.Narrow (Z n) (δ * 𝓕.unit n) δ) → 𝓕.hull (X * Z) Λ ≤ 𝓕.hull X Λ + ε :=
  (eventually_hullAt_mul_le x.sourced l e).imp fun δ ⟨d, h⟩ => ⟨d, fun Z z =>
    (hull_le_hullAt (x.mul (z.mono fun _ z => z.1)).sourced d l).trans (h δ ⟨d, le_rfl⟩ Z z).le⟩

theorem Null.hull_mul (y : 𝓕.Null Y) (x : 𝓕.Over X) (l : 0 ≤ Λ) : 𝓕.hull (X * Y) Λ = 𝓕.hull X Λ :=
  (le_of_forall_pos_le_add fun _ e => let ⟨δ, d, h⟩ := hull_mul_le x l e; h Y (y δ d)).antisymm (hull_le_mul x y.over l)

theorem Null.mul_hull (y : 𝓕.Null Y) (x : 𝓕.Over X) (l : 0 ≤ Λ) : 𝓕.hull (Y * X) Λ = 𝓕.hull X Λ := mul_comm X Y ▸ y.hull_mul x l

theorem hull_mix [Fintype α] {Y : α → ℕ → Sys Ω} {w : ℕ → α → ℝ} {q : α → ℝ} (h : ∀ᶠ n in 𝓕.𝒰, (X n).IsMix V.const (w n) (Y · n))
    (y : ∀ a, 𝓕.Over (Y a)) (t : ∀ a, Tendsto (w · a) 𝓕.𝒰 (𝓝 (q a))) (l : 0 ≤ Λ) : 𝓕.hull X Λ = ∑ a, q a * 𝓕.hull (Y a) Λ := by
  have (τ : ℝ) := (positivePartCovers_mix h y t τ).hull_nonneg (by rintro (_ | a) -; exacts [(Over.mix h y).sourced, (y a).sourced]) l
  exact le_antisymm (by simpa using this (-1)) (by simpa using this 1)

theorem hull_pieces (x : 𝓕.Over fun n => sys (N n) (A n)) (c : ∀ᶠ n in 𝓕.𝒰, V.const (C n) ∧ C n ≤ N n)
    (share : Tendsto (fun n => exc (C n) (A n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 σ)) (l : 0 ≤ Λ) :
    σ * 𝓕.hull (fun n => sys (C n) (A n)) Λ + (1 - σ) * 𝓕.hull (fun n => sys (N n) (A n ⊔ C n)) Λ ≤ 𝓕.hull (fun n => sys (N n) (A n)) Λ := by
  have := (positivePartCovers_pieces x c share).hull_nonneg (fun a _ => by
    fin_cases a
    exacts [x.sourced, sourced_sys.2 (c.mono fun _ h => h.1), sourced_sys.2 (sourced_sys.1 x.sourced)]) l
  simp only [Fin.sum_univ_three, Matrix.cons_val] at this
  linarith

theorem hull_kernel (x : 𝓕.Over fun n => sys (N n) (A n)) (share : Tendsto (fun n => exc (N n) (A' n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 σ))
    (move : Tendsto (fun n => exc (N n ⊓ A' n) (A n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 θ)) (l : 0 ≤ Λ) :
    𝓕.hull (fun n => sys (N n) (A n)) Λ ≤ σ * 𝓕.hull (fun n => sys (N n) (A' n)) Λ + θ * Λ := by
  refine le_of_tendsto_of_tendsto (tendsto_term x.sourced l) (((share.comp 𝓕.tendsto_fst_ultrafilter).mul
    (tendsto_term (sourced_sys.2 (sourced_sys.1 x.sourced)) l)).add ((move.comp 𝓕.tendsto_fst_ultrafilter).mul_const Λ)) ?_
  filter_upwards [𝓕.tendsto_fst_ultrafilter.eventually x, 𝓕.eventually_over_and_pos] with ⟨n, p⟩ x ⟨o, z⟩
  have u := mul_pos z (𝓕.sq_unit_pos n)
  simp only [term, Function.comp, mul_comm p.1, Sys.over_sys] at u x o ⊢
  generalize p.2 * 𝓕.unit n ^ 2 = κ at u ⊢
  have l := mul_nonneg u.le l
  have := o.pos
  have := x.2.2
  have e := Sys.excess_mul_hull_mul x.1 o l
  linear_combination (norm := (apply le_of_eq; field))
    (Sys.mul_le_add_inf x.1 o.source l (A n) (A' n) / p.1.rank + e (A n) - e (A' n)) / (exc (N n) (A n) * κ)

theorem hull_quotient (x : 𝓕.Over fun n => sys (N n) (A n)) (le : ∀ᶠ n in 𝓕.𝒰, A n ≤ A' n)
    (share : Tendsto (fun n => exc (N n) (A' n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 σ)) (l : 0 ≤ Λ) :
    σ * (Λ - 𝓕.hull (fun n => sys (N n) (A' n)) Λ) ≤ Λ - 𝓕.hull (fun n => sys (N n) (A n)) Λ := by
  refine le_of_tendsto_of_tendsto ((share.comp 𝓕.tendsto_fst_ultrafilter).mul ((tendsto_term (sourced_sys.2 (sourced_sys.1 x.sourced)) l).const_sub Λ))
    ((tendsto_term x.sourced l).const_sub Λ) ?_
  filter_upwards [𝓕.tendsto_fst_ultrafilter.eventually (x.and le), 𝓕.eventually_over_and_pos] with ⟨n, p⟩ ⟨x, le⟩ ⟨o, z⟩
  have u := mul_pos z (𝓕.sq_unit_pos n)
  simp only [term, Function.comp, mul_comm p.1, Sys.over_sys] at u x o le ⊢
  generalize p.2 * 𝓕.unit n ^ 2 = κ at u ⊢
  have := x.2.2
  linear_combination (norm := (apply le_of_eq; field)) Sys.deficit_mul_quot x.1 o (mul_nonneg u.le l) le / (exc (N n) (A n) * κ)

theorem hull_piece_le (x : 𝓕.Over fun n => sys (N n) (A n)) (c : ∀ᶠ n in 𝓕.𝒰, V.const (C n) ∧ C n ≤ N n ∧ A n ≤ A' n)
    (share : Tendsto (fun n => exc (C n) (A' n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 σ)) (l : 0 ≤ Λ) :
    σ * 𝓕.hull (fun n => sys (C n) (A' n)) Λ ≤ 𝓕.hull (fun n => sys (N n) (A n)) Λ := by
  refine le_of_tendsto_of_tendsto ((share.comp 𝓕.tendsto_fst_ultrafilter).mul (tendsto_term (sourced_sys.2 (c.mono fun _ h => h.1)) l))
    (tendsto_term x.sourced l) ?_
  filter_upwards [𝓕.tendsto_fst_ultrafilter.eventually (x.and c), 𝓕.eventually_over_and_pos] with ⟨n, p⟩ ⟨x, c⟩ ⟨o, z⟩
  have u := mul_pos z (𝓕.sq_unit_pos n)
  simp only [term, Function.comp, mul_comm p.1, Sys.over_sys] at u x o c ⊢
  generalize p.2 * 𝓕.unit n ^ 2 = κ at u ⊢
  have l := mul_nonneg u.le l
  have := o.pos
  have := x.2.2
  linear_combination (norm := (apply le_of_eq; field)) (Sys.unnormalizedHull_mul_mono (k := V.const) l c.2.1 c.2.2 p.1 / p.1.rank +
    Sys.excess_mul_hull_mul c.1 o l (A' n) - Sys.excess_mul_hull_mul x.1 o l (A n)) / (exc (N n) (A n) * κ)

theorem HasShare.hull_sub_le (h : 𝓕.HasShare K X σ) (x : 𝓕.Over X) (l : 0 ≤ Λ) (l' : Λ ≤ Λ') :
    σ * (𝓕.hull K Λ' - 𝓕.hull K Λ) ≤ 𝓕.hull X Λ' - 𝓕.hull X Λ := by
  refine le_of_tendsto_of_tendsto ((h.share.comp 𝓕.tendsto_fst_ultrafilter).mul ((tendsto_term h.sourced (l.trans l')).sub (tendsto_term h.sourced l)))
    ((tendsto_term x.sourced (l.trans l')).sub (tendsto_term x.sourced l)) ?_
  filter_upwards [𝓕.tendsto_fst_ultrafilter.eventually (x.and h.sub), 𝓕.eventually_over_and_pos] with ⟨n, p⟩ ⟨x, k⟩ ⟨o, z⟩
  have u := mul_pos z (𝓕.sq_unit_pos n)
  simp only [term, Function.comp] at u x o k ⊢
  generalize p.2 * 𝓕.unit n ^ 2 = κ at u ⊢
  have := x.pos
  have := o.pos
  have k := k.mul_left o.source
  have h := k.unnormalisedHull_sub_le (o.mul x).source (mul_nonneg u.le l) (mul_le_mul_of_nonneg_left l' u.le)
  simp only [(o.mul x).raw_eq_rank_mul_hull, ← Sys.rank_mul_hull k.source (mul_nonneg u.le l), ← Sys.rank_mul_hull k.source (mul_nonneg u.le (l.trans l')),
    Sys.rank_mul] at h
  linear_combination (norm := (apply le_of_eq; field)) h / (p.1.rank * (X n).rank * κ)

theorem HasShare.hull_le (h : 𝓕.HasShare K X σ) (x : 𝓕.Over X) (l : 0 ≤ Λ) : σ * 𝓕.hull K Λ ≤ 𝓕.hull X Λ := by
  simpa [x.isHull.zero, (isHull_hull h.sourced).zero] using h.hull_sub_le x le_rfl l

variable (𝓕) in
def FiniteDim (X : ℕ → Sys Ω) : Prop := ∃ B, ∀ Λ ≥ 0, 𝓕.hull X Λ ≤ B

omit [Complete Ω] in
theorem BoundedBy.finiteDim (h : 𝓕.BoundedBy X B) : 𝓕.FiniteDim X := ⟨_, h⟩

omit [Complete Ω] in
theorem dim_le (h : ∀ Λ ≥ 0, 𝓕.hull X Λ ≤ B) : 𝓕.dim X ≤ B := ciSup_le fun m : ℕ => h m m.cast_nonneg

omit [Complete Ω] in
theorem dim_congr (e : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : 𝓕.dim X = 𝓕.dim Y := by rw [dim, dim, hull_congr e]

theorem dim_nonneg (x : 𝓕.Sourced X) : 0 ≤ 𝓕.dim X := Real.iSup_nonneg fun m : ℕ => (isHull_hull x).nonneg m.cast_nonneg

theorem FiniteDim.hull_le (h : 𝓕.FiniteDim X) (x : 𝓕.Sourced X) (l : 0 ≤ Λ) : 𝓕.hull X Λ ≤ 𝓕.dim X :=
  le_ciSup_of_le (f := fun m : ℕ => 𝓕.hull X m) (h.imp fun _ h => Set.forall_mem_range.2 fun m : ℕ => h m m.cast_nonneg) ⌈Λ⌉₊
    ((isHull_hull x).mono l (Nat.le_ceil Λ))

theorem FiniteDim.tendsto (h : 𝓕.FiniteDim X) (x : 𝓕.Sourced X) : Tendsto (𝓕.hull X) atTop (𝓝 (𝓕.dim X)) :=
  tendsto_order.2 ⟨fun _ lt => let ⟨m, lt⟩ := exists_lt_of_lt_ciSup lt
    (eventually_ge_atTop (m : ℝ)).mono fun _ l => lt.trans_le ((isHull_hull x).mono m.cast_nonneg l),
    fun _ lt => (eventually_ge_atTop 0).mono fun _ l => (h.hull_le x l).trans_lt lt⟩

theorem BoundedBy.mono (h : 𝓕.BoundedBy X B) (x : 𝓕.Sourced X) (b : 0 ≤ B) (l : B ≤ B') : 𝓕.BoundedBy X B' :=
  fun Λ z => (h Λ z).trans ((isHull_hull x).mono b l)

theorem BoundedBy.hull_eq (h : 𝓕.BoundedBy X B) (x : 𝓕.Sourced X) (b : 0 ≤ B) (l : B ≤ Λ) : 𝓕.hull X Λ = 𝓕.dim X :=
  (h.finiteDim.hull_le x (b.trans l)).antisymm (dim_le (h.mono x b l))

theorem HasShare.boundedBy (h : 𝓕.HasShare K X σ) (x : 𝓕.Over X) (s : 0 < σ) (b : 0 ≤ B) (m : 𝓕.BoundedBy X B) : 𝓕.BoundedBy K B :=
  fun Λ l => (le_total Λ B).elim ((isHull_hull h.sourced).mono l) fun o => by nlinarith [h.hull_sub_le x b o, m Λ l]

theorem HasShare.finiteDim (h : 𝓕.HasShare K X σ) (x : 𝓕.Over X) (s : 0 < σ) (f : 𝓕.FiniteDim X) : 𝓕.FiniteDim K :=
  ⟨_, fun _ l => (le_div_iff₀' s).2 ((h.hull_le x l).trans (f.hull_le x.sourced l))⟩

theorem Covers.finiteDim (h : 𝓕.Covers X Y) (x : 𝓕.Over X) (y : 𝓕.Over Y) (f : 𝓕.FiniteDim X) : 𝓕.FiniteDim Y :=
  f.imp fun _ f Λ l => (h.hull_le x y l).trans (f Λ l)

theorem Covers.dim_le (h : 𝓕.Covers X Y) (x : 𝓕.Over X) (y : 𝓕.Over Y) (f : 𝓕.FiniteDim X) : 𝓕.dim Y ≤ 𝓕.dim X :=
  Family.dim_le fun _ l => (h.hull_le x y l).trans (f.hull_le x.sourced l)

theorem tendsto_mul_hull (x : 𝓕.Sourced X) (s : 0 ≤ σ) (h : ∀ Λ ≥ 0, σ * 𝓕.hull X Λ ≤ B) : Tendsto (σ * 𝓕.hull X ·) atTop (𝓝 (σ * 𝓕.dim X)) := by
  obtain rfl | s := s.eq_or_lt
  · simp
  exact (FiniteDim.tendsto ⟨_, fun Λ l => (le_div_iff₀' s).2 (h Λ l)⟩ x).const_mul σ

theorem HasShare.tendsto_hull (h : 𝓕.HasShare K X σ) (x : 𝓕.Over X) (f : 𝓕.FiniteDim X) : Tendsto (σ * 𝓕.hull K ·) atTop (𝓝 (σ * 𝓕.dim K)) :=
  tendsto_mul_hull h.sourced h.nonneg fun _ l => (h.hull_le x l).trans (f.hull_le x.sourced l)

theorem HasShare.dim_le (h : 𝓕.HasShare K X σ) (x : 𝓕.Over X) (f : 𝓕.FiniteDim X) : σ * 𝓕.dim K ≤ 𝓕.dim X :=
  le_of_tendsto_of_tendsto (h.tendsto_hull x f) (f.tendsto x.sourced) ((eventually_ge_atTop 0).mono fun _ => h.hull_le x)

theorem dim_pieces (x : 𝓕.Over fun n => sys (N n) (A n)) (c : ∀ᶠ n in 𝓕.𝒰, V.const (C n) ∧ C n ≤ N n)
    (share : Tendsto (fun n => exc (C n) (A n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 σ)) (f : 𝓕.FiniteDim fun n => sys (N n) (A n)) :
    σ * 𝓕.dim (fun n => sys (C n) (A n)) + (1 - σ) * 𝓕.dim (fun n => sys (N n) (A n ⊔ C n)) ≤ 𝓕.dim fun n => sys (N n) (A n) := by
  have h := hasShare_sys c share
  refine le_of_tendsto_of_tendsto ((h.tendsto_hull x f).add (tendsto_mul_hull (sourced_sys.2 (sourced_sys.1 x.sourced)) (sub_nonneg.2 h.le_one)
    fun Λ l => le_trans ?_ (f.hull_le x.sourced l))) (f.tendsto x.sourced) ((eventually_ge_atTop 0).mono fun _ => hull_pieces x c share)
  linarith [hull_pieces x c share l, mul_nonneg h.nonneg ((isHull_hull h.sourced).nonneg l)]

end SteinbergRankThree.Hodge.Family
