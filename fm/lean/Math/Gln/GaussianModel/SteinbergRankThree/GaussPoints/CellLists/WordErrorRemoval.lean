import Gln.GaussianModel.SteinbergRankThree.GaussPoints.CellLists.ZeroEstimate.Basic
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.CellLists.ZeroEstimate.Words
import Mathlib.Analysis.Complex.ExponentialBounds

namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Upper

variable {F : Lin} [Tensor F] {k : SubField F} {B : Fibre k} {σ : Shape F} {ζ : B.Pt} {N A : F.Sub Unit} {s ε : ℝ}

theorem Upper.tendsto_tail (e : 0 < ε) : Tendsto (fun n : ℕ => (1 + ε) ^ n / 2 ^ ⌈2 * ε * n⌉₊) atTop (𝓝 0) := by
  have l : (1 + ε) / 2 ^ (2 * ε) < 1 := by
    rw [div_lt_one (by positivity), Real.rpow_def_of_pos two_pos]
    nlinarith [Real.add_one_le_exp (Real.log 2 * (2 * ε)), Real.log_two_gt_d9]
  refine squeeze_zero (fun _ => by positivity) (fun n => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) l)
  rw [div_pow, ← Real.rpow_mul_natCast two_pos.le, ← Real.rpow_natCast 2]
  gcongr
  exacts [one_le_two, Nat.le_ceil _]

theorem Shape.Kills.packs (h : σ.Kills ζ N A σ.a s (ε * exc N A)) (const : k N) (rank : 0 < exc N A) (e : 0 < ε) (small : ε < 1 / 4) :
    σ.Packs ζ (sys N A) ((1 - 4 * ε) * s) := by
  intro δ d
  obtain ⟨O, o, h⟩ := h
  have pos : 0 < 1 - 4 * ε := by linarith
  have large {x : ℝ} (p : 0 < x) : ∀ᶠ n : ℕ in atTop, 1 ≤ n * x := (tendsto_natCast_atTop_atTop.atTop_mul_const p).eventually_ge_atTop 1
  filter_upwards [(tendsto_tail e).eventually_le_const d, large e, large (pow_pos (mul_pos pos d) 2), eventually_gt_atTop 0] with n tail n₁ n₂ n₀
  obtain ⟨N', A', rep⟩ := (sys N A ^ n).exists_rep
  refine ⟨N', A', rep, O, o, h.mono fun E ⟨Y, l, unit, h⟩ => ?_⟩
  obtain ⟨T, t, oN, oA, oY⟩ : ∃ T : Set Site, T.Countable ∧ On T N ∧ On T A ∧ On T Y := by
    obtain ⟨S, s, n, a⟩ := Sys.exists_sites N A
    obtain ⟨T, t, y, -⟩ := Sys.exists_sites Y Y
    exact ⟨_, s.union t, On.inl n, On.inl a, On.inr y⟩
  obtain ⟨g, c, -⟩ := exists_copies ℕ Set.countable_empty t t (by simp)
  have oK : On T (N ⊓ A) := Class.inf _ oN oA
  have oC := B.c.on const oN
  have ranks (z : B.Pt) : exc (z.j (B.c N)) (z.x (N ⊓ A)) = exc N A := by
    rw [← z.const const, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, inf_eq_right.2 (z.x.mono inf_le_left), z.x.rk_eq, z.x.rk_eq]
  have source : k (all g N n) := Class.finsetInf _ fun _ _ => k.perm_mem _ const
  have le (z : B.Pt) {j} := (map_words z.j).trans_le (words_le (g := g) (n := n) (j := j) (z.j.mono l))
  obtain ⟨r, W, sub, x, y⟩ := exists_copy (Y := words g (B.c N) Y n ⌈2 * ε * n⌉₊) source ((sys_all c oN oA).trans rep.symm)
    (ζ.j.le_iff.1 (by rw [← ζ.const source, point_all c _ oN, ζ.const const]; exact le ζ))
  rw [r, excess_all_any_eq_pow c oN oA]
  refine ⟨W, sub, ?_, fun z m w a b τ p deep => ?_⟩
  · have := chernoff_le_excess_words (n := n) (j := ⌈2 * ε * n⌉₊) c (ζ.j.on oC) (ζ.x.on oK) (ζ.j.on oY) e.le (by linarith)
      (by rw [ranks]; unfold Fibre.Pt.type at unit; linarith)
    rw [ranks] at this
    rw [x, Fibre.Pt.type, point_kernel c _ oN oA, map_words]
    grw [← excess_mono₃ le_rfl (inf_le_right (a := all g (ζ.x N) n)), ← this, tail]
    linarith
  obtain ⟨θ, q, rfl⟩ : ∃ θ > 0, n * (1 - 4 * ε) * θ = τ := ⟨τ / (n * (1 - 4 * ε)), by positivity, by field_simp⟩
  have u : 0 < n * (1 - 4 * ε) := by positivity
  rw [← mul_assoc (n : ℝ), ENNReal.ofReal_mul u.le, ENNReal.ofReal_mul u.le, mul_assoc, ENNReal.mul_le_mul_iff_right (by positivity) (by finiteness)] at deep
  have := excMod_words_le (n := n) (j := ⌈2 * ε * n⌉₊) (q := ε) c w.trivial oC oY q (w.x.on oK) l (w.const const ▸ w.x.mono inf_le_left)
    (by rwa [ranks]) (by rw [ranks]; exact h z m w a b θ q deep) p (by grw [Nat.ceil_lt_add_one (by positivity)]; nlinarith)
  rw [y, point_kernel c _ oN oA, w.const const]
  refine le_of_mul_le_mul_left (this.trans ?_) p
  grw [ranks, (Real.sqrt_le_left (mul_pos p d).le).2 (by nlinarith [mul_le_mul_of_nonneg_left n₂ (by positivity : 0 ≤ n * θ ^ 2), (by positivity : 0 ≤ n * θ ^ 2)])]
  linarith

end SteinbergRankThree.Gauss
