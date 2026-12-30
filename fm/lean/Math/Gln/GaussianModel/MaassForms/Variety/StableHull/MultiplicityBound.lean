import Gln.GaussianModel.MaassForms.Variety.StableHull.Limit

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X Y K V Z : ∀ n, Sys (Ω n)} {N A A' B C : ∀ n, (Ω n).Sub Unit} {a b : ι → ℝ} {κ : I → ℝ} {c ε σ θ u Λ Λ' D : ℝ} {i : ι}

namespace Stable

theorem hullIn_eq_of_incl (h : 𝓕.Incl X Y) (x : 𝓕.Over X) (y : 𝓕.Even Y a) (ab : 𝓕.Absorbed Y κ) (p : ∀ n, 0 < κ n) (l : ∏ i, a i < c) (l' : c ≤ Λ) :
    𝓕.hullIn X κ Λ = 𝓕.hullIn X κ c := by
  have c0 := (Finset.prod_nonneg fun i _ => y.nonneg i).trans_lt l
  have f : Yomdin.Flat 𝓕 Y fun n => κ n * c := by
    rw [Yomdin.Flat, hullIn_unit y.over p c0 zero_le_two, hullIn_unit y.over p c0 zero_le_one, one_mul, ab.even p y l.le,
      ab.even (Λ := 2 * c) p y (by linarith), sub_self]
  have f := f.incl y.over (fun n => mul_pos (p n) c0) x h
  rw [Yomdin.Flat, hullIn_unit x p c0 zero_le_two, hullIn_unit x p c0 zero_le_one, one_mul, sub_nonpos, div_le_div_iff_of_pos_right c0] at f
  refine le_antisymm (le_trans ?_ f) (hullIn_mono x p c0.le l')
  obtain k | k := le_total Λ (2 * c)
  exacts [hullIn_mono x p (by linarith) k, (concaveOn_hullIn x p).right_le_of_le_left'' c0.le (c0.le.trans l') (by linarith) k f]

variable [DecidableEq ι] {s : Finset ι}

theorem hullIn_pad (T : 𝓕.Pad) (s) (x : 𝓕.Over X) (l : 0 ≤ Λ) :
    𝓕.hullIn X (T.unit s) Λ = 𝓕.hullIn X T.κ (Λ * ∏ i ∈ sᶜ, T.width i) / ∏ i ∈ sᶜ, T.width i :=
  hullIn_unit x T.κ_pos (Finset.prod_pos fun i _ => T.width_pos i) l

theorem tendsto_prod_width (s : Finset ι) (a : ι → ℝ) :
    Tendsto (fun T : 𝓕.Pad => (∏ i, (T.width + a) i) / ∏ i ∈ sᶜ, T.width i) (𝓕.late s) (𝓝 (∏ i ∈ s, a i)) := by
  have h := (tendsto_finsetProd s fun i m => (tendsto_width_free (𝓕 := 𝓕) m).add_const (a i)).mul (tendsto_finsetProd sᶜ fun i m =>
    ((tendsto_const_nhds (x := a i)).div_atTop (tendsto_width_frozen (Finset.mem_compl.1 m))).const_add 1)
  simp only [zero_add, add_zero, Finset.prod_const_one, mul_one] at h
  refine h.congr fun T => ?_
  simp only [one_add_div (T.width_pos _).ne', Finset.prod_div_distrib, ← mul_div_assoc, Finset.prod_mul_prod_compl, Pi.add_apply]

theorem dimOver_eq (x : 𝓕.Over X) (l : 0 ≤ Λ) (h : ∀ Λ', 0 ≤ Λ' → 𝓕.hullOver s X Λ' ≤ 𝓕.hullOver s X Λ) : 𝓕.hullOver s X Λ = 𝓕.dimOver s X :=
  (le_ciSup_of_le ⟨_, Set.forall_mem_range.2 fun m : ℕ => h m m.cast_nonneg⟩ ⌈Λ⌉₊ (hullOver_mono x l (Nat.le_ceil Λ))).antisymm
    (ciSup_le fun m => h _ m.cast_nonneg)

theorem hullAt_le_hullIn (𝓕 : Varieties Ω ι) (e : 0 < ε) : ∃ δ > 0, ∀ {X T κ a b Λ}, 𝓕.Over X → 𝓕.IsPad T κ a → (∀ i, 0 < b i ∧ b i ≤ δ * a i) →
    0 ≤ Λ → 𝓕.hullAt X b Λ ≤ 𝓕.hullIn (T * X) κ Λ + ε * Λ := by
  refine (exists_corankDominated 𝓕 e).imp fun δ ⟨d, h⟩ => ⟨d, fun {X T κ a b Λ} x t w l => ?_⟩
  obtain ⟨S, v, p, k⟩ := exists_isPad (X := fun j : Bool => cond j X T) (Bool.rec t.box.even.over x) fun i => (w i).1
  rw [← show _ = 𝓕.hullAt X b Λ from (k true).2 Λ l]
  simpa using (h .univ t p .one (by simpa using (k false).1) (fun i _ => ⟨(w i).2, by simpa using (mul_pos d (t.pos i)).le⟩) (by simp)).hullIn_le x l

theorem hullOver_le_hullAt (x : 𝓕.Over X) (p : ∀ i, 0 < a i) (l : 0 ≤ Λ) : 𝓕.hullOver .univ X Λ ≤ 𝓕.hullAt X a Λ := by
  obtain ⟨T, κ, t, h⟩ := exists_isPad (fun _ : Unit => x) p
  simpa [(h ()).2 Λ l] using t.hullOver_le .univ x l

theorem tendsto_hullAt_univ (x : 𝓕.Over X) (l : 0 ≤ Λ) : Tendsto (𝓕.hullAt X · Λ) (𝓝[{a | ∀ i, 0 < a i}] 0) (𝓝 (𝓕.hullOver .univ X Λ)) := by
  refine tendsto_order.2 ⟨fun c h => eventually_nhdsWithin_of_forall fun a p => h.trans_le (hullOver_le_hullAt x p l), fun c h => ?_⟩
  obtain ⟨T, h⟩ := ((tendsto_hullOver .univ x l).eventually_lt_const h).exists
  rw [T.unit_univ] at h
  obtain ⟨ε, e, lt⟩ := exists_pos_mul_lt (sub_pos.2 h) Λ
  obtain ⟨δ, d, k⟩ := hullAt_le_hullIn 𝓕 e
  rw [eventually_nhdsWithin_iff]
  filter_upwards [eventually_all.2 fun i => ((continuous_apply i).tendsto (0 : ι → ℝ)).eventually_le_const (mul_pos d (T.width_pos i))] with a le p
  linear_combination k x T.isPad (fun i => ⟨p i, le i⟩) l + lt

end Stable
open Stable
variable [DecidableEq ι] {s : Finset ι}

theorem Box.hullOver_eq (v : 𝓕.Box V a) (l : 0 ≤ Λ) : 𝓕.hullOver s V Λ = min (∏ i ∈ s, a i) Λ := by
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_hullOver s v.even.over l) ((tendsto_prod_width s a).min tendsto_const_nhds) ?_
  filter_upwards [eventually_absorbed_sys_mul s v.even.over] with T h
  have w := Finset.prod_pos (s := sᶜ) fun i _ => T.width_pos i
  rw [hullIn_pad T s (T.over.mul v.even.over) l, (T.isPad_mul v h).hullIn_eq (by positivity), ← min_div_div_right w.le, mul_div_cancel_right₀ _ w.ne']

theorem Incl.late (h : 𝓕.Incl X Y) (x : 𝓕.Over X) (y : 𝓕.Even Y a) (l : ∏ i ∈ s, a i < Λ) : ∀ᶠ T : 𝓕.Pad in 𝓕.late s, ∀ Λ' ≥ Λ,
    𝓕.hullIn (T.sys * X) (T.unit s) Λ' = 𝓕.hullIn (T.sys * X) (T.unit s) Λ := by
  filter_upwards [eventually_absorbed_sys_mul s y.over, (tendsto_prod_width s a).eventually_lt_const l] with T ab lt Λ' le
  have w := Finset.prod_pos (s := sᶜ) fun i _ => T.width_pos i
  have l := (Finset.prod_nonneg fun i _ => y.nonneg i).trans l.le
  have o := T.over.mul x
  rw [hullIn_pad T s o l, hullIn_pad T s o (l.trans le),
    hullIn_eq_of_incl (h.mul_left T.over) o (T.even.mul y) ab T.κ_pos ((div_lt_iff₀ w).1 lt) (mul_le_mul_of_nonneg_right le w.le)]

end
end Maass.Varieties
