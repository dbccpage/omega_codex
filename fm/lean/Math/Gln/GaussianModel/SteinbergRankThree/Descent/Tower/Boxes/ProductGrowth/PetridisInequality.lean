import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.FrameIndependence
import Gln.GaussianModel.RankTwo.Descent.Frames.Absorption

namespace SteinbergRankThree.Descent.Count
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Maass.Varieties.Stable Filter Topology

section
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {T V M X Y : Sys Ω} {t u w κ σ ζ L Λ : ℝ} (r : k.Rich)
include r

theorem hull_le_of_growth (o : T.Over k ⊤) (v : V.Over k ⊤) (m : M.Over k ⊤) (t0 : 0 < t) (u0 : 0 < u) (w0 : 0 ≤ w) (k0 : 0 < κ) (s0 : 0 ≤ σ) (z0 : 0 ≤ ζ)
    (l0 : 0 < L) (l : 0 ≤ Λ) (slow : (T * V).hull k L + t * σ * u ≤ t * T.hull k u) (few : (T * V).hull k L ≤ ζ * L)
    (tail : (T * M).hull k (w + κ) - (T * M).hull k w ≤ ζ * κ) : σ * ((M * V).hull k Λ - t * w) ≤ ζ * (2 * Λ + t * κ) := by
  have a := o.pos; have b := v.pos; have c := m.pos
  obtain ⟨K, sub, min, -⟩ := Sys.exists_minimiser (o.mul v).source l0.le
  obtain ⟨X, _, x, -, tame, -, h⟩ := Petridis.exists_tame r o v sub (t * V.rank) (t * V.rank)
  rw [(o.mul v).raw_eq_rank_mul_hull, Sys.rank_mul] at min
  have share : σ * T.rank ≤ X.rank := le_of_mul_le_mul_left (a := t * V.rank * u) (by
    linear_combination T.rank * V.rank * slow + h - min + t * V.rank * (x.cost_raw_le_size_sub_add_mul_rank u0.le - o.raw_eq_rank_mul_hull u) + L * K.rank_nonneg) (by positivity)
  have small : K.rank / V.rank ≤ ζ * T.rank := (div_le_iff₀ b).2 <| le_of_mul_le_mul_left (by linear_combination T.rank * V.rank * few - min + sub.size_le) l0
  have xm := x.mul_right m.source
  obtain ⟨Y, y, min, -, tan⟩ := Sys.exists_minimiser xm.source (Λ := w + κ) (by positivity)
  have rise : (X * M).raw k (w + κ) - (X * M).raw k w ≤ T.rank * M.rank * (ζ * κ) := by
    grw [xm.unnormalisedHull_sub_le (o.mul m).source w0 (by linarith), ← tail]; simp [(o.mul m).raw_eq_rank_mul_hull, mul_sub]
  have thin : Y.rank ≤ T.rank * M.rank * ζ := le_of_mul_le_mul_left (by linarith [tan w w0]) k0
  have main := Petridis.Tame.le (t := t) (z := K.rank / V.rank) (by rwa [div_mul_cancel₀ _ b.ne']) r x.source v m y l
  have y0 := Y.rank_nonneg
  grw [Sys.hull_le (Sys.source_mem_mul y.source v.source) l, small, thin] at main
  obtain n | n := le_total ((M * V).hull k Λ - t * w) 0
  · exact (mul_nonpos_of_nonneg_of_nonpos s0 n).trans (by positivity)
  refine le_of_mul_le_mul_left ?_ (mul_pos a c)
  linear_combination main + M.rank * mul_le_mul_of_nonneg_right share n + t * (rise - min + (w + κ) * y0 + Sys.raw_le_mul_rank xm.source w0 + w * Sys.rank_mul X M)

variable (y : Y.Over k ⊤) (s : X.IsSub k Y) (half : Y.rank ≤ 2 * X.rank) (m : M.Over k ⊤) (l : 0 ≤ Λ)
include y s half m l

theorem hull_add_le : (M * X).hull k Λ + M.hull k Λ ≤ 2 * (M * Y).hull k Λ := by
  have mono := Sys.hull_le_mul r m.source (s.over y (by linarith [y.pos])) l
  obtain ⟨C, N, A, c, le, rfl, rfl⟩ := s
  obtain ⟨n, -, p⟩ := Sys.over_sys.1 y
  have split := Sys.hull_mul_add_quot c n m l le A
  have quot : exc N (A ⊔ C) * M.hull k Λ ≤ exc N (A ⊔ C) * (M * sys N (A ⊔ C)).hull k Λ := by
    obtain z | z := (exc_nonneg N (A ⊔ C)).eq_or_lt
    · simp [← z]
    · grw [← Sys.hull_le_mul (F := ⊤) r m.source (Sys.over_sys.2 ⟨n, trivial, z⟩) l]
  simp only [mul_comm _ M, Hulls.exc_sup_eq_sub_of_le le, Sys.rank_sys] at split quot half
  exact le_of_mul_le_mul_left (by nlinarith) p

theorem hull_pow_add_le (j : ℕ) : (M * X ^ j).hull k Λ + M.hull k Λ ≤ 2 * (M * Y ^ (5 * j)).hull k Λ := by
  have x := s.over y (by linarith [y.pos])
  have mono (i) := sub_nonneg.2 (Sys.hull_le_mul r m.source (x.pow i) l)
  have walk (n : ℕ) : ∀ i : ℕ, 2 ^ i * ((M * X ^ j).hull k Λ - (M * X ^ i * Y ^ n).hull k Λ) ≤ 2 ^ j * (3 / 4) ^ n * ((M * X ^ j).hull k Λ - M.hull k Λ) := by
    induction n with
    | zero =>
      intro i
      simp only [pow_zero, mul_one]
      obtain h | h := le_total i j
      · grw [← sub_nonneg.1 (mono i)]; gcongr; exacts [mono j, one_le_two]
      · obtain ⟨i, rfl⟩ := exists_add_of_le h
        grw [pow_add X, ← mul_assoc, ← Sys.hull_le_mul r (m.mul (x.pow j)).source (x.pow i) l, ← mono j]; simp
    | succ n h =>
      intro i
      have step := hull_add_le r y s half ((m.mul (x.pow i)).mul (y.pow n)) l
      rw [mul_right_comm _ _ X, mul_assoc M _ X, mul_assoc _ _ Y, ← pow_succ, ← pow_succ] at step
      linear_combination h i / 2 + h (i + 1) / 4 + 2 ^ i / 2 * step
  obtain rfl | z := eq_or_ne j 0
  · simp [two_mul]
  have small : (2 ^ j * (3 / 4) ^ (5 * j) : ℝ) ≤ 1 / 2 := by
    grw [pow_mul, ← mul_pow, pow_le_of_le_one (by norm_num) (by norm_num) z]; norm_num
  have := (walk (5 * j) 0).trans (mul_le_mul_of_nonneg_right small (mono j))
  simp only [pow_zero, mul_one] at this
  linarith

end

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X Y Z F : ∀ n, Sys (Ω n)} {d y : Fin 2 → ℝ}
  {v c t w Λ : ℝ} (z : 𝓕.Even Z d) (v0 : 0 < v) (full : 𝓕.hull Z v = v) (lt : c < t) (big : ∏ i, (d + y) i < w)
include z v0 full lt big

theorem hull_mul_le (x : 𝓕.Over X) (h : ∀ Λ ≥ 0, 𝓕.hull (Z * X) Λ ≤ c * v) (f : 𝓕.Even F y) (l : 0 ≤ Λ) : 𝓕.hull (F * X) Λ ≤ t * w := by
  have zx := z.over.mul x
  have t0 : 0 < t := (nonneg_of_mul_nonneg_left ((hull_nonneg zx le_rfl).trans (h 0 le_rfl)) v0).trans_lt lt
  have w0 : 0 ≤ w := (Finset.prod_nonneg fun i _ => (z.mul f).nonneg i).trans big.le
  obtain ⟨σ, s0, gap⟩ := exists_pos_mul_lt (sub_pos.2 lt) t
  have lim {X Λ} (x : 𝓕.Over X) (l : 0 ≤ Λ) : Tendsto (fun T : 𝓕.Pad => 𝓕.hullIn (T.sys * X) T.κ Λ) (𝓕.late .univ) (𝓝 (𝓕.hull X Λ)) := by
    simpa [hullOver_univ x l] using tendsto_hullOver .univ x l
  refine sub_nonpos.1 (nonpos_of_mul_nonpos_right (le_of_forall_pos_le_add fun ε e => ?_) s0)
  obtain ⟨ζ, z0, small⟩ := exists_pos_mul_lt e (2 * Λ + t)
  have l0 : 0 < t * v / ζ := by positivity
  have top := h _ l0.le
  obtain ⟨S, slow, few, wide⟩ := ((((lim zx l0.le).add_const (t * σ * v)).eventually_lt ((lim z.over v0.le).const_mul t) (by rw [full]; nlinarith)).and <|
    ((lim zx l0.le).eventually_lt_const (u := t * v) (by nlinarith)).and ((tendsto_prod_width .univ (d + y)).eventually_lt_const big)).exists
  have even := S.even.mul (z.mul f)
  have flat {Λ} (l : w ≤ Λ) := (Incl.refl even.over).hull_eq even.over even (le_trans (by simpa using wide.le) l)
  have w1 : 0 ≤ w + 1 := by positivity
  obtain ⟨T, tail⟩ := (((lim even.over w1).sub (lim even.over w0)).eventually_lt_const (u := ζ) (by rwa [flat le_rfl, flat (by simp), sub_self])).exists
  have a := tendsto_hullIn (S.over.mul zx) S.κ_pos l0.le
  have b {Λ} := tendsto_hullIn (Λ := Λ) (T.over.mul even.over) T.κ_pos
  grw [T.isPad.hull_le (f.over.mul x) l, ← small]
  refine le_of_tendsto (((tendsto_hullIn (T.over.mul (f.over.mul x)) T.κ_pos l).sub_const _).const_mul _) ?_
  filter_upwards [S.over.mul z.over, x, T.over.mul f.over, a.eventually_le_const few, ((b w1).sub (b w0)).eventually_le_const tail,
    (a.add_const _).eventually_lt ((tendsto_hullIn (S.over.mul z.over) S.κ_pos v0.le).const_mul t) slow] with n o x m few tail slow
  have p := S.κ_pos n; have q := T.κ_pos n
  simp only [Pi.mul_apply, ← mul_assoc] at o m few tail slow ⊢
  have := hull_le_of_growth (𝓕.term n).rich o.top x.top m.top t0 (mul_pos v0 p) (mul_nonneg w0 q.le) q s0.le z0.le (mul_pos l0 p) (mul_nonneg l q.le)
    (by rw [div_add' _ _ _ p.ne', ← mul_div_assoc, div_lt_div_iff_of_pos_right p] at slow; linarith)
    (((div_le_iff₀ p).1 few).trans_eq (by field))
    (by rw [← sub_div, div_le_iff₀ q, add_one_mul] at tail; convert tail using 3 <;> ac_rfl)
  rw [div_sub' q.ne', ← mul_div_assoc, div_le_iff₀ q]; linarith

theorem eventually_hullIn_le_sub_prod {m : ℕ} (o : 𝓕.Over Y) (x : 𝓕.Modest (Y ^ (5 * m))) (h : ∀ Λ ≥ 0, 𝓕.hull (Z * Y ^ (5 * m)) Λ ≤ c * v)
    (sub : ∀ᶠ n in 𝓕.𝒰, (X n).IsSub (𝓕.const n) (Y n) ∧ (Y n).rank ≤ 2 * (X n).rank) (f : 𝓕.Box F y) :
    ∀ᶠ P : 𝓕.Pad in 𝓕.late .univ, ∀ Λ, 0 ≤ Λ → 𝓕.hullIn (P.sys * F * X ^ m) P.κ Λ ≤ 2 * (t * w) - ∏ i, y i := by
  obtain ⟨B, b⟩ := 𝓕.exists_box (a := 1) fun _ => zero_le_one
  obtain ⟨W, ow, all⟩ := exists_absorbed_all fun j : ℕ => f.even.over.mul (x.over.mul (b.even.over.pow j))
  filter_upwards [eventually_absorbed_sys_mul _ ow, eventually_absorbed_sys_mul _ f.even.over, (tendsto_prod_width .univ (d + y)).eventually_lt_const big] with P ab pad wide Λ l
  replace pad := P.isPad_mul f pad
  have pf := pad.box.even.over
  have ox := pf.mul ((o.sub (K := X) one_half_pos (sub.mono fun _ s => ⟨s.1, by linarith⟩)).pow m)
  have y0 := Finset.prod_nonneg (s := .univ) fun i _ => f.even.nonneg i
  have l' := add_nonneg l y0
  have lim {X} (x : 𝓕.Over X) := tendsto_hullIn x P.κ_pos l'
  have half := le_of_tendsto_of_tendsto ((lim ox).add (lim pf)) ((lim (pf.mul x.over)).const_mul 2) <| by
    filter_upwards [o, sub, pf] with n o s pf
    have := P.κ_pos n
    rw [← add_div, ← mul_div_assoc]; gcongr
    exact hull_pow_add_le (𝓕.term n).rich o.top s.1 s.2 pf.top (by positivity) m
  rw [pad.hullIn_eq l', pad.hullIn_eq_hull b (x.fits pad b fun j => mul_assoc P.sys .. ▸ all P.isPad ab j) x.over x.size.choose_spec l'] at half
  have low : ∏ i, y i ≤ min (∏ i, (P.width + y) i) (Λ + ∏ i, y i) :=
    le_min (Finset.prod_le_prod₀ (fun i _ => f.even.nonneg i) fun i _ => le_add_of_nonneg_left (P.width_pos i).le) (by simpa)
  linarith [hullIn_mono ox P.κ_pos l (le_add_of_nonneg_right y0),
    hull_mul_le z v0 full lt (by simpa [add_left_comm] using wide) x.over h pad.box.even l' (w := w)]

end SteinbergRankThree.Descent.Count
