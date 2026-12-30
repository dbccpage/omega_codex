import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Pieces.PositiveWidthHull

noncomputable section
namespace SteinbergRankThree.Descent.Pieces
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties RankTwoForms Filter Topology

variable {K F : RankTwoForms.Ground} (e : K.Hom F)

structure Stage (M : Sys (Fun F.k)) (μ v w Λ ε : ℝ) where
  (X Z : ℕ → Sys (Fun F.k))
  R : ℕ → Sys (Fun K.k)
  σ : ℝ
  pos : 0 < σ
  x : F.S.V.family.Over X
  z : F.S.V.family.Rational Z ∧ ∑ i, F.S.V.family.deg Z i ≤ 2 * μ
  r : K.S.V.family.Rational R ∧ ∑ i, K.S.V.family.deg R i ≤ μ
  hull_x : v ≤ σ * F.S.V.family.hull X Λ
  hull_z : w ≤ F.S.V.family.hull Z Λ
  term : ∀ᶠ n in hyperfilter ℕ, (X n * M).IsSub F.S.V.const (Z n) ∧ σ * (Z n).rank ≤ (X n * M).rank ∧
    ∃ s E, Lies e (X n) (R n) s E ∧ σ * (s * (R n).rank) ≤ (X n).rank ∧ σ * E ≤ ε * (X n).rank

variable {N : (Fun F.k).Sub Unit} {A B : (Fun K.k).Sub Unit} {M : Sys (Fun F.k)} {a μ v w Λ ε s r : ℝ}

variable {e} in
theorem _root_.SteinbergRankThree.Descent.Lies.rank_le {X R} (h : Lies e X R s ε) : X.rank ≤ R.rank := by
  obtain ⟨N, R, A, -, -, -, le, rfl, rfl, -⟩ := h
  simpa using excess_mono₃ le (le_refl (Fun.map e.emb A))

theorem stage_of_piece (n : F.S.V.const N) (gA : Gentle K.S A μ) (gA' : Gentle F.S (Fun.map e.emb A) μ) (fB : K.S.V.field B)
    (gB : Gentle F.S (Fun.map e.emb B) μ) (ab : A ≤ B) (m : Sloped F.S M μ) (m0 : 0 < M.rank) (z : 0 ≤ μ) (a0 : 0 < a) (big : (2 * a + μ) ^ 2 < Λ)
    (v0 : 0 < v) (w0 : 0 < w) (s0 : 0 < s) (sparse : Sparse (K.S.V.field.image (Fun.map e.emb)) N (Fun.map e.emb A) s (ε * r))
    (rank : (wild e N A).rank - (wild e N B).rank < r) (dense : s * (rk B - rk A) < r)
    (hv : wide F.S (wild e N B) a Λ < wide F.S (wild e N A) a Λ - v * r)
    (hw : wide F.S (wild e N B * M) a Λ < wide F.S (wild e N A * M) a Λ - w * (r * M.rank)) : Nonempty (Stage e M (4 * a + μ) v w Λ ε) := by
  have l : 0 < Λ := (sq_nonneg _).trans_lt big
  have r0 : 0 < r := (mul_nonneg s0.le (sub_nonneg.2 (rk_mono ab))).trans_lt dense
  have sA : Sloped F.S (wild e N A) μ := sloped_sys.2 ⟨n, gA'⟩
  have sB : Sloped F.S (wild e N B) μ := sloped_sys.2 ⟨n, gB⟩
  have sT : Sloped F.S (wild e ⊤ B) μ := sloped_sys.2 ⟨Class.top _, gB⟩
  have x0 : 0 < (wild e N A).rank := pos_of_mul_pos_left (by linarith [(sA.wide_mem a0 l.le).2, (sB.wide_mem a0 l.le).1, mul_pos v0 r0]) l.le
  have z0 : 0 < (wild e N A * M).rank := by rw [Sys.rank_mul]; positivity
  have t0 : 0 < (sys ⊤ A).rank := x0.trans_le (by rw [Sys.rank_sys, Sys.rank_sys, ← (Fun.map e.emb).excess_hom_eq ⊤]; exact excess_mono₃ (by simp) le_rfl)
  obtain ⟨b, hv, hw, b0, b1⟩ := ((sB.eventually_wide_lt a0 l.le hv).and (((sB.mul m).eventually_wide_lt a0 l.le hw).and (Ioo_mem_nhdsGT a0))).exists
  have flat {X} (x : Sloped F.S X μ) := x.wide_two_mul z (add_pos b0 a0) (lt_of_le_of_lt (by gcongr <;> linarith) big)
  have flat' := (sB.mul m).wide_two_mul (by positivity) (add_pos b0 a0) (lt_of_le_of_lt (by gcongr <;> linarith) big)
  obtain ⟨T, κ, box, spare, h⟩ := exists_computes e ![wild e N B, wild e N B * M, wild e ⊤ B] a0 b0
  have t := box.even
  have t' := e.change.toChange.family.even t
  obtain ⟨X, Z, R, cut⟩ : ∃ (X Z : ℕ → _) (R : ℕ → _), ∀ᶠ n in hyperfilter ℕ, (e.change.toChange.family.sys T n).rank = (T n).rank ∧ 0 < (T n).rank ∧
      ∃ c : Cut e (Λ * κ n) s (ε * r) N A B (T n) M, c.X = X n ∧ c.Z = Z n ∧ c.R = R n := by
    obtain ⟨f, h⟩ := Filter.skolem.1 <| t.over.mono fun i o => show ∃ p : _ × _ × _, ∃ c : Cut e (Λ * κ i) s (ε * r) N A B (T i) M,
        c.X = p.1 ∧ c.Z = p.2.1 ∧ c.R = p.2.2 from
      have ⟨c⟩ := nonempty_cut e n gA.1.1 fB ab o (m.isOver m0) sparse s0.le (mul_pos l (spare.pos i)); ⟨(_, _, _), c, rfl, rfl, rfl⟩
    exact ⟨_, _, _, (h.and t.over).mono fun i ⟨h, o⟩ => ⟨Sys.rank_map _ K.S.V.le o, o.pos, h⟩⟩
  obtain ⟨ρ, ρ0, tx, hx⟩ := Computes.exists_share (Y := wild e N B) (C := X) (h 0 sB) spare t'.over (sA.isOver x0) l.le
    (cut.mono fun i ⟨_, _, c, eq, _⟩ => eq ▸ ⟨c.x, c.size_x⟩)
  obtain ⟨τ, τ0, tz, hz⟩ := Computes.exists_share (Y := wild e N B * M) (C := Z) (h 1 (sB.mul m)) spare t'.over ((sA.mul m).isOver z0) l.le
    (cut.mono fun i ⟨_, _, c, _, eq, _⟩ => eq ▸ ⟨c.z, c.size_z⟩)
  replace hx : v * r < ρ * F.S.V.family.hull X Λ := by linarith [flat sB]
  replace hz : w * (r * M.rank) < τ * F.S.V.family.hull Z Λ := by linarith
  replace ρ0 : 0 < ρ := lt_of_le_of_ne' ρ0 (left_ne_zero_of_mul (hx.trans' (by positivity)).ne')
  replace τ0 : 0 < τ := lt_of_le_of_ne' τ0 (left_ne_zero_of_mul (hz.trans' (by positivity)).ne')
  have spR := Computes.tendsto_spill (X := wild e ⊤ B) (h 2 sT) l.le (flat sT)
  have spZ := Computes.tendsto_spill (X := wild e N B * M) (h 1 (sB.mul m)) l.le flat'
  have ranks : ∀ᶠ n in hyperfilter ℕ, (Z n).rank ≤ r * M.rank * (T n).rank ∧ s * (R n).rank ≤ r * (T n).rank := by
    filter_upwards [cut, (((spR.const_add ((wild e N A).rank - (wild e N B).rank)).mul_const M.rank).add spZ).eventually_le_const (u := r * M.rank)
      (by simp only [add_zero]; gcongr), ((spR.const_add (rk B - rk A)).const_mul s).eventually_le_const (u := r) (by rwa [add_zero])]
      with i ⟨eq, p, c, _, ez, er⟩ h₁ h₂
    rw [eq, show e.change.toChange.family.sys T i = e.change.toChange.sys (T i) from rfl] at h₁ h₂
    constructor
    · grw [← ez, c.rank_z, ← h₁]
      apply le_of_eq; field_simp
    · grw [← er, c.rank_r]
      exact le_trans (by apply le_of_eq; field_simp) (mul_le_mul_of_nonneg_right h₂ p.le)
  obtain ⟨σ, hx, σ0, σ1⟩ : ∃ σ, v < σ * F.S.V.family.hull X Λ ∧ σ ∈ Set.Ioo 0 (ρ / r) :=
    ((((tendsto_id.mul_const _).eventually_const_lt (by rwa [div_mul_eq_mul_div, lt_div_iff₀ r0])).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT (div_pos ρ0 r0))).exists
  have lo : ∀ᶠ n in hyperfilter ℕ, σ * r * (T n).rank ≤ (X n).rank := by
    filter_upwards [cut, tx.eventually_const_le ((lt_div_iff₀ r0).1 σ1)] with i ⟨eq, p, _⟩ h using (le_div_iff₀ p).1 (eq ▸ h)
  have dz := (sA.mul m).sum_deg_le (C := Z) z0 (by positivity) t' (add_pos b0 a0) (div_pos (half_pos τ0) z0) <| by
    filter_upwards [cut, tz.eventually_const_le (half_lt_self τ0)] with i ⟨eq, p, c, _, ez, _⟩ h
    exact ⟨ez ▸ c.z, ((le_div_iff₀ (eq ▸ p)).1 h).trans_eq' (by rw [Sys.rank_mul _ (_ * M)]; field_simp)⟩
  have dr := (sloped_sys.2 ⟨Class.top _, gA⟩).sum_deg_le (C := R) t0 z t (add_pos b0 a0) (div_pos (mul_pos σ0 r0) t0) <| by
    filter_upwards [cut, lo] with i ⟨_, _, c, ex, _, er⟩ h
    exact ⟨er ▸ c.r, (h.trans (ex ▸ er ▸ c.lies.rank_le)).trans_eq' (by rw [Sys.rank_mul]; field_simp)⟩
  refine ⟨X, Z, R, σ, σ0, ?_, ⟨dz.1, by linarith [dz.2]⟩, ⟨dr.1, by linarith [dr.2]⟩, hx.le, ?_, ?_⟩
  · filter_upwards [cut, lo, t'.over] with i ⟨_, p, c, ex, _⟩ h o using (ex ▸ c.x).over (o.mul (sA.isOver x0)) (h.trans_lt' (by positivity))
  · have le : τ ≤ r * M.rank := le_of_tendsto tz ((cut.and ranks).mono fun i ⟨⟨eq, p, _⟩, h, _⟩ => by rwa [eq, div_le_iff₀ p])
    have := hull_nonneg dz.1.over l.le
    exact le_of_mul_le_mul_right (by nlinarith) (mul_pos r0 m0)
  filter_upwards [cut, lo, ranks] with i ⟨_, p, c, ex, ez, er⟩ lo h
  have e0 : 0 ≤ ε := nonneg_of_mul_nonneg_left (by simpa using sparse _ ⟨A, gA.1.1, rfl⟩ le_rfl) r0
  exact ⟨ex ▸ ez ▸ c.sub, by grw [Sys.rank_mul, h.1, ← lo]; linarith, s, _, ex ▸ er ▸ c.lies, by grw [h.2]; linarith, by grw [← lo]; linarith⟩

end SteinbergRankThree.Descent.Pieces
