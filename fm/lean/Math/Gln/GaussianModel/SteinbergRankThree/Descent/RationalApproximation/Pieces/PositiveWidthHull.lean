import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Pieces.Slopes
import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Pieces.RationalHull
import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Pieces.PieceSections

noncomputable section
namespace SteinbergRankThree.Descent.Pieces
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties RankTwoForms Filter Topology

section
variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {X Y : Sys (Fun k)} {T C : ℕ → Sys (Fun k)} {κ : ℕ → ℝ} {μ Λ L a b : ℝ}

variable (S) in
def wide (X : Sys (Fun k)) (a Λ : ℝ) : ℝ := X.rank * S.V.hull X (fun _ => a) Λ

theorem Sloped.wide_mem (x : Sloped S X μ) (p : 0 < a) (l : 0 ≤ Λ) : wide S X a Λ ∈ Set.Icc 0 (X.rank * Λ) := by
  obtain z | z := X.rank_nonneg.eq_or_lt
  · simp [wide, ← z]
  have h := hull_mem (x.isOver z) (fun _ => p) l
  exact ⟨mul_nonneg z.le h.1, mul_le_mul_of_nonneg_left h.2 z.le⟩

theorem Sloped.eventually_wide_lt (x : Sloped S X μ) (p : 0 < a) (l : 0 ≤ Λ) (h : wide S X a Λ < L) : ∀ᶠ b in 𝓝[>] 0, wide S X (b + a) Λ < L := by
  obtain z | z := X.rank_nonneg.eq_or_lt
  · exact .of_forall fun _ => by simpa [wide, ← z] using h
  simp only [wide, ← lt_div_iff₀' z] at h ⊢
  exact (eventually_hull_le (x.isOver z) (fun _ => p) l (sub_pos.2 h)).mono fun _ h => h.trans_eq (by ring)

theorem _root_.Maass.Varieties.Rational.vol_le_sq {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X}
    (x : 𝓕.Rational X) (h : ∑ i, 𝓕.deg X i ≤ 2 * μ) : 𝓕.vol (𝓕.cls X) ≤ μ ^ 2 := by
  refine (Cycles.vol_cls_le x).trans ?_
  rw [Fin.sum_univ_two] at h
  rw [Fin.prod_univ_two]
  nlinarith [sq_nonneg (𝓕.deg X 0 - 𝓕.deg X 1), 𝓕.deg_nonneg X 0, 𝓕.deg_nonneg X 1]

theorem Sloped.wide_two_mul (x : Sloped S X μ) (z : 0 ≤ μ) (p : 0 < a) (h : (a + μ / 2) ^ 2 < Λ) : wide S X a (2 * Λ) = wide S X a Λ := by
  obtain r | r := X.rank_nonneg.eq_or_lt
  · simp [wide, ← r]
  obtain ⟨δ, d0, d⟩ := Degree.exists_small (fun δ => (δ + a + μ / 2) ^ 2 + 2 * δ) (b := Λ) (by simpa)
  have l : 0 < Λ := (sq_nonneg _).trans_lt h
  have l' : 0 ≤ 2 * Λ := by positivity
  obtain ⟨W, w⟩ := S.V.family.exists_box (a := fun _ => a) fun _ => p.le
  have m := Variety.modest (x.isOver r)
  have o := w.even.over.mul m.over
  rw [wide, wide, ← S.V.hullAt_family, ← S.V.hullAt_family, m.hullAt_eq w (fun _ => p) l.le, m.hullAt_eq w (fun _ => p) l']
  congr 1
  have t := Change.tendsto_hullIn_hull o l.le
  refine le_antisymm (le_of_forall_gt fun c g => ?_) (hull_mono o l.le (by linarith))
  obtain ⟨Z, oz, ε, e0, _, late⟩ := eventually_iff_exists_absorbed_width.1 <|
    (t.add (((t.sub_const (S.V.family.hull (W * fun _ => X) Λ)).div_const δ).mul_const Λ)).eventually_lt_const (u := c) (by simpa)
  obtain ⟨T, eq, ab⟩ := exists_pad (fun _ : Unit => oz) (a := fun _ => min ε δ) fun _ => lt_min e0 d0
  refine lt_of_le_of_lt ?_ (late T (ab ()) (by simp [eq]) (by simp))
  obtain ⟨C, σ, k⟩ := T.exists_minimises .univ o l.le
  have h₁ := k.hullOver_le o l.le l'
  have h₂ := k.deficit_le o l.le
  rw [Pad.unit_univ, hullOver_univ o l'] at h₁
  rw [Pad.unit_univ, hullOver_univ o l.le] at h₂
  obtain rfl | s := (ge_of_tendsto' k.share fun _ => div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _)).eq_or_lt
  · rw [zero_mul] at h₂
    linarith [mul_nonneg (div_nonneg h₂ d0.le) l.le]
  have ⟨c, low⟩ := x.sum_deg_le (C := C) (a := min ε δ + a) r z ((eq ▸ T.box).mul w).even (by positivity) (half_pos s) <| by
    filter_upwards [k.isSub, k.share.eventually_const_le (half_lt_self s), T.over.mul o] with n sub le o
    rw [Pi.mul_apply, mul_assoc]
    exact ⟨sub, (le_div_iff₀ o.pos).1 le⟩
  have few := hull_pow_le c l.le
  rw [volume_eq_vol (.cls _), Fintype.card_fin, pow_one] at few
  grw [c.vol_le_sq (μ := δ + a + μ / 2) (by linarith [min_le_right ε δ])] at few
  replace few : S.V.family.hull C Λ ≤ Λ - δ := le_of_sq_le_sq (by nlinarith) (by nlinarith)
  rw [hullOver_univ c.over l.le] at h₂
  grw [← show σ ≤ _ / δ from (le_div_iff₀ d0).2 (le_trans (by nlinarith) h₂)]
  grw [price_hullOver_le_of_nonneg c.over l'] at h₁
  linarith

variable (S T κ a) in
def Computes (X : Sys (Fun k)) : Prop := ∀ ⦃Λ⦄, 0 ≤ Λ →
  Tendsto (fun n => (T n * X).raw S.V.const (Λ * κ n) / κ n / (T n).rank) (hyperfilter ℕ) (𝓝 (wide S X a Λ))

theorem Computes.tendsto_spill (h : Computes S T κ a X) (l : 0 ≤ Λ) (e : wide S X a (2 * Λ) = wide S X a Λ) :
    Tendsto (fun n => spill (T n * X) S.V.const (Λ * κ n) / (T n).rank) (hyperfilter ℕ) (𝓝 0) := by
  convert ((h (mul_nonneg zero_le_two l)).sub (h l)).div_const Λ using 2
  · rw [spill, mul_assoc]; ring
  · simp [e]

theorem Computes.exists_share (h : Computes S T κ b Y) (s : Spare S.V T κ fun _ => a) (t : S.V.family.Over T) (x : X.Over S.V.const S.V.field)
    (l : 0 ≤ Λ) (c : ∀ᶠ n in hyperfilter ℕ, (C n).IsSub S.V.const (T n * X) ∧ (T n * X).size - (C n).size ≤ (T n * Y).raw S.V.const (2 * (Λ * κ n))) :
    ∃ ρ ≥ 0, Tendsto (fun n => (C n).rank / (T n).rank) (hyperfilter ℕ) (𝓝 ρ) ∧ wide S X a Λ - wide S Y b (2 * Λ) ≤ ρ * S.V.family.hull C Λ := by
  have x0 := x.pos
  obtain ⟨ρ, z, lim⟩ := (isCompact_Icc (a := 0) (b := X.rank)).ultrafilter_le_nhds' ((hyperfilter ℕ).map fun n => (C n).rank / (T n).rank) <|
    (c.and t).mono fun n ⟨c, t⟩ => ⟨div_nonneg (Sys.rank_nonneg _) t.pos.le, (div_le_iff₀' t.pos).2 (by simpa using c.1.rank_le)⟩
  replace lim : Tendsto (fun n => (C n).rank / (T n).rank) (hyperfilter ℕ) (𝓝 ρ) := lim
  refine ⟨ρ, z.1, lim, sub_le_comm.1 (le_of_forall_gt_imp_ge_of_dense fun d g => ?_)⟩
  have key := s.le (K := C) (c := d / X.rank) x l ?_ (by simpa [div_div] using lim.div_const X.rank)
  · grw [wide, key]
    apply le_of_eq; field_simp; ring
  filter_upwards [c, t, (h (mul_nonneg zero_le_two l)).eventually_le_const g] with n c t le
  rw [div_le_iff₀ t.pos, div_le_iff₀ (s.pos n), mul_assoc] at le
  exact ⟨c.1, c.2.trans (le.trans_eq (by rw [Sys.rank_mul]; field_simp))⟩

end

variable {K F : RankTwoForms.Ground} (e : K.Hom F) {a b μ ν Λ : ℝ}

theorem exists_computes {α : Type} [Countable α] (X : α → Sys (Fun F.k)) (p : 0 < a) (q : 0 < b) :
    ∃ T κ, (K.S.V.family.Box T fun _ => b + a) ∧ Spare F.S.V (e.change.toChange.family.sys T) κ (fun _ => a) ∧
      ∀ j {μ}, Sloped F.S (X j) μ → Computes F.S (e.change.toChange.family.sys T) κ (b + a) (X j) := by
  obtain ⟨T, κ, t, s, h⟩ := exists_spare e.change.toChange (fun j : {j // (X j).Over F.S.V.const F.S.V.field} => j.2) (fun _ => p) fun _ => q
  have o := e.change.toChange.family.over t.even.over
  refine ⟨T, κ, t, s, fun j μ x Λ l => Tendsto.congr' (f₁ := fun n => (X j).rank *
    ((e.change.toChange.family.sys T n * X j).hull F.S.V.const (Λ * κ n) / κ n)) (o.mono fun n o => ?_) ?_⟩
  · have := o.pos
    dsimp only
    rw [← Sys.rank_mul_hull (Sys.source_mem_mul (k := F.S.V.const) o.1 x.1) (mul_nonneg l (s.pos n).le), Sys.rank_mul]
    field_simp
  obtain z | z := (X j).rank_nonneg.eq_or_lt
  · simp [wide, ← z]
  exact Tendsto.const_mul _ ((tendsto_hullIn (o.mul (Variety.modest (x.isOver z)).over) s.pos l).trans_eq (congrArg _ (h ⟨j, x.isOver z⟩ Λ l)))

theorem wide_sub_le {N A B : (Fun F.k).Sub Unit} {M} (n : F.S.V.const N) (u : Gentle F.S A μ) (v : Gentle F.S B μ) (le : A ≤ B) (m : Sloped F.S M ν)
    (p : 0 < a) (l : 0 ≤ Λ) : wide F.S (sys N A * M) a Λ - wide F.S (sys N B * M) a Λ ≤ Λ * (exc N A - exc N B) * M.rank := by
  obtain ⟨T, κ, t, s, h⟩ := exists_computes F.id ![sys N A * M, sys N B * M] (half_pos p) (half_pos p)
  rw [add_halves] at h
  refine le_of_tendsto ((h 0 ((sloped_sys.2 ⟨n, u⟩).mul m) l).sub (h 1 ((sloped_sys.2 ⟨n, v⟩).mul m) l)) ?_
  filter_upwards [F.id.change.toChange.family.over t.even.over] with i o
  have k := Sys.mul_le_add_inf n (Sys.source_mem_mul o.1 m.1) (mul_nonneg l (s.pos i).le) A B
  rw [← sub_div, ← sub_div, div_le_iff₀ o.pos, div_le_iff₀ (s.pos i)]
  rw [show exc (N ⊓ B) A = exc N A - exc N B by simp [excess_eq_rank_sub_rank_inf₂, inf_assoc, le], Sys.rank_mul, mul_left_comm (sys N A), mul_left_comm (sys N B)] at k
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

theorem sloped_one : Sloped F.S 1 0 := sloped_sys.2 ⟨Class.top _, Class.bot _, fun Y _ _ _ => by
  simpa only [Surf.Chern.const (Class.bot _), Surf.dot_zero_right, zero_mul, sub_nonpos] using (F.S.nef_rulings zero_le_one).dot_nonneg (Surf.nef_chern Y)⟩

end SteinbergRankThree.Descent.Pieces
