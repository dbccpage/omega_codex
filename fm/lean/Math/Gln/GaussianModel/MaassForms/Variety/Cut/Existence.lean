import Gln.GaussianModel.MaassForms.Variety.Cut.Family
import Gln.GaussianModel.MaassForms.Variety.Cut.PoissonTaylor
import Gln.GaussianModel.MaassForms.Variety.Yomdin.Main

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology Finset Real
open scoped Nat
noncomputable section
set_option linter.unusedSectionVars false

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X V C T : ∀ n, Sys (Ω n)} {j : I → ℕ} {a b : ι → ℝ} {κ : I → ℝ} {τ σ ε Λ Λ' : ℝ}

private theorem flat (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) (l' : Λ < Λ') (h : 𝓕.hullIn X κ Λ' ≤ 𝓕.hullIn X κ Λ) (e : 0 < ε) :
    ∀ᶠ n in 𝓕.𝒰, (X n).hull (𝓕.const n) (Λ' * κ n) ≤ (X n).hull (𝓕.const n) (Λ * κ n) + ε * (Λ' * κ n - Λ * κ n) := by
  filter_upwards [((tendsto_hullIn x p (l.trans l'.le)).sub (tendsto_hullIn x p l)).eventually_le_const
    ((sub_nonpos.2 h).trans_lt (mul_pos e (sub_pos.2 l')))] with n h
  rw [← sub_div, div_le_iff₀ (p n)] at h
  linarith

theorem Timed.exists_cut (t : 𝓕.Timed V j τ) (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) (l' : Λ < Λ')
    (h : 𝓕.hullIn (X * V) κ Λ' ≤ 𝓕.hullIn (X * V) κ Λ) :
    ∃ σ C, 𝓕.IsCut V j σ C X ∧ ∀ c > τ * 𝓕.hullIn (X * V) κ Λ, ∀ᶠ n in 𝓕.𝒰, (X n).size - (C n).size ≤ c * κ n * (X n).rank := by
  obtain ⟨η, -, e, f⟩ := exists_slow_pos fun _ e => (flat (x.mul t.over) p l l' h e).and (x.and t.over)
  obtain ⟨σ, C, cut, q⟩ := x.exists_isCut (f.mono fun n ⟨f, x, v⟩ => Cut.exists_cut (𝓕.term n).rich v.source x.source (j n) (mul_nonneg l (p n).le)
    (mul_lt_mul_of_pos_right l' (p n)) f) (by simpa using t.time.mul e)
  refine ⟨σ, C, cut, fun c lt => ?_⟩
  filter_upwards [q, (t.time.mul (tendsto_hullIn (x.mul t.over) p (l.trans l'.le))).eventually_le_const
    ((mul_le_mul_of_nonneg_left h t.nonneg).trans_lt lt)] with n q r
  rw [← mul_div_assoc, div_le_iff₀ (p n)] at r
  exact q.trans (mul_le_mul_of_nonneg_right r (X n).rank_nonneg)

theorem Timed.taylor (t : 𝓕.Timed V j τ) (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) (l' : Λ < Λ') (m : ℕ) (f : ℕ → ℝ)
    (h : ∀ r < m, 𝓕.hullIn (X * V ^ (r + 1)) κ Λ' ≤ 𝓕.hullIn (X * V ^ (r + 1)) κ Λ)
    (le : ∀ r σ C, 𝓕.IsCut V j σ C (X * V ^ r) → σ * 𝓕.hullIn C κ Λ' ≤ f r) :
    𝓕.hullIn X κ Λ' ≤ exp τ * Λ' - ∑ r ∈ range m, τ ^ r / r ! * (Λ' - f r) := by
  refine Degree.le_of_small (fun δ => exp τ * Λ' - ∑ r ∈ range m, τ ^ r / r ! * (Λ' - (f r + δ))) fun δ d => ?_
  have l0 := l.trans l'.le
  have o (r : ℕ) := x.mul (t.over.pow r)
  obtain ⟨η, η0, e, g⟩ := exists_slow_pos fun _ e => (eventually_all_finset (range m)).2 fun r i => flat (o _) p l l' (h r (mem_range.1 i)) e
  have b (r : ℕ) : ∀ᶠ n in 𝓕.𝒰, ∀ C, Sys.IsCut (𝓕.const n) (V n) (j n) ((j n + m : ℕ) * (V n).rank * η n) C (X n * V n ^ r) →
      C.rank * C.hull (𝓕.const n) (Λ' * κ n) ≤ (f r + δ) * κ n * (X n * V n ^ r).rank := by
    by_contra n
    simp only [← Ultrafilter.eventually_not, not_forall, exists_prop, not_le] at n
    obtain ⟨σ, C, c, q⟩ := (o r).exists_isCut n (by simpa [add_mul] using (t.time.add (t.thin.const_mul (m : ℝ))).mul e)
    have s : Tendsto _ _ (𝓝 (𝓕.hullIn C κ Λ')) := 𝓕.tendsto_lim (a := 0) (b := Λ') <| c.isSub.mono fun n c =>
      have z := mul_nonneg l0 (p n).le
      ⟨div_nonneg (Sys.hull_nonneg z) (p n).le, (div_le_iff₀ (p n)).2 (Sys.hull_le c.source z)⟩
    refine ((le r σ C c).trans_lt (lt_add_of_pos_right _ d)).not_ge (ge_of_tendsto (c.share.mul s) ?_)
    filter_upwards [q, o r] with n q o
    rw [div_mul_div_comm, le_div_iff₀ (mul_pos o.pos (p n)), Pi.mul_apply, Pi.pow_apply]
    linarith
  refine le_of_tendsto_of_tendsto (tendsto_hullIn x p l0) (((Cut.tendsto_pow (j := (j · + m)) t.thin ?time).mul_const Λ').sub
    (tendsto_finsetSum _ fun r _ => (Cut.tendsto_choose t.thin ?time r).mul_const _)) ?_
  · simpa [add_mul] using t.time.add (t.thin.const_mul (m : ℝ))
  filter_upwards [g, x, t.over, (eventually_all_finset (range m)).2 fun r _ => b r] with n g x v b
  have := Cut.taylor (𝓕.term n).rich v.source x (j n) m (mul_nonneg l (p n).le) (mul_lt_mul_of_pos_right l' (p n)) (η0 n).le _
    (fun r i => g r (mem_range.2 i)) fun r i => b r (mem_range.2 i)
  simp only [← sub_mul, ← mul_assoc, ← sum_mul] at this
  rw [div_le_iff₀ (p n)]
  linarith

theorem IsCut.hullIn_le (h : 𝓕.IsCut V j σ C X) (t : 𝓕.Timed V j τ) (s : 0 < σ) (x : 𝓕.Even X b) (v : 𝓕.Even V a) (o : 𝓕.Absorbed X κ)
    (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) : 𝓕.hullIn C κ Λ ≤ ∏ i, (b i - τ * a i) := by
  have c := h.over_left s
  obtain le | le := le_total Λ (∏ i, (b i - τ * a i))
  · exact (Varieties.hullIn_le c p l).trans le
  have z := prod_nonneg (s := univ) fun i _ => (deg_nonneg C i).trans (h.deg_le t s x v i)
  refine le_trans ?_ (Varieties.hullIn_le c p z)
  refine Degree.le_of_small (𝓕.hullIn C κ (∏ i, (b i - τ * a i)) + · * (Λ - ∏ i, (b i - τ * a i))) fun δ d => ?_
  refine (o.sub p x.over (half_pos s) (h.half s)).hullIn_le p c d (fun K k => ?_) le_rfl le z
  obtain ⟨r, le, k⟩ := h.sub k
  have r0 := (mul_pos d s).trans_le le
  exact ⟨k.rational r0 x.rational, k.deg_le t r0 x v⟩

theorem IsPad.le_of_cuts {f : ℕ → ℝ} {S : ℝ} (h : 𝓕.IsPad T κ b) (t : 𝓕.Timed V j τ) (v : 𝓕.Even V a) (o : ∀ r : ℕ, 𝓕.Absorbed (T * V ^ r) κ)
    (s : HasSum (fun r => τ ^ r / r ! * f r) S) (f0 : ∀ r, 0 ≤ f r)
    (le : ∀ (r : ℕ) σ, 0 < σ → 𝓕.HasCut V j σ (T * V ^ r) → (∀ i, 0 ≤ b i + (r - τ) * a i) → σ * ∏ i, (b i + (r - τ) * a i) ≤ f r) : ∏ i, b i ≤ S := by
  have a0 (i) : 0 ≤ a i := v.deg_eq ▸ deg_nonneg V i
  have x := h.box.even
  have e (r : ℕ) : 𝓕.Even (T * V ^ r) fun i => b i + r * a i := by
    induction r with
    | zero => simpa
    | succ r e => convert e.mul v using 1; exacts [by rw [pow_succ, mul_assoc], by ext; simp; ring]
  let L (m : ℕ) := exp (∑ i, b i) * exp (∑ i, a i) ^ m
  have L0 (m) : 0 < L m := by positivity
  have big {r m : ℕ} (l : r ≤ m) : ∏ i, (b i + r * a i) ≤ L m := by
    simp only [L, exp_sum, ← prod_pow, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i _ => by have := h.pos i; have := a0 i; positivity) fun i _ => ?_
    have := a0 i
    grw [l, ← exp_nat_mul, ← exp_add, ← add_one_le_exp]; simp
  refine (ge_of_tendsto' (s.tendsto_sum_nat.add ((Cut.tendsto_tail t.nonneg (one_le_exp (sum_nonneg (s := univ) fun i _ => a0 i))).const_mul
    (2 * exp (∑ i, b i)))) fun m => ?_).trans (by simp)
  have two := lt_two_mul_self (L0 m)
  have q := t.taylor x.over h.unit_pos (L0 m).le two m f
    (fun r i => by rw [(o _).even h.unit_pos (e _) (big i), (o _).even h.unit_pos (e _) ((big i).trans two.le)]) fun r σ C c => by
      obtain rfl | s := c.nonneg.eq_or_lt
      · simpa using f0 r
      grw [c.hullIn_le t s (e r) v (o r) h.unit_pos (by positivity)]
      simpa only [sub_mul, add_sub_assoc] using le r σ s c.hasCut fun i => by linarith [c.deg_le t s (e r) v i, 𝓕.deg_nonneg C i]
  have w := hullIn_mono x.over h.unit_pos (prod_nonneg (s := univ) fun i _ => (h.pos i).le) (le_trans (by simpa using big m.zero_le) two.le)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at q
  linear_combination (norm := (simp only [L]; ring_nf; rfl)) q + w - h.full

theorem IsPad.hasCut_exact [DecidableEq ι] {i : ι} {D : ℝ} (h : 𝓕.IsPad T κ b) (t : 𝓕.Timed V j τ) (v : 𝓕.Even V (Pi.single i D))
    (o : ∀ r : ℕ, 𝓕.Absorbed (T * V ^ r) κ) (l : τ * D < b i) : 𝓕.HasCut V j (exp (-τ)) T := by
  refine t.hasCut_of_lt h.box.even.over fun s s0 lt => by_contra fun n => ?_
  have d : 0 ≤ D := by simpa [v.deg_eq] using 𝓕.deg_nonneg V i
  obtain ⟨P, p, e⟩ : ∃ P > 0, ∀ z, ∏ l, (b l + z * (Pi.single i D : ι → ℝ) l) = (b i + z * D) * P :=
    ⟨∏ l ∈ {i}ᶜ, b l, prod_pos fun l _ => h.pos l, fun z => by
      rw [Fintype.prod_eq_mul_prod_compl i, Pi.single_eq_same]; exact congrArg _ (prod_congr rfl (by simp +contextual))⟩
  have pos (r : ℕ) : 0 < (b i + (r - τ) * D) * P := mul_pos (by linarith [mul_nonneg r.cast_nonneg d]) p
  have q := h.le_of_cuts (f := fun r => (if r = 0 then s else exp (-τ)) * ((b i + (r - τ) * D) * P)) t v o
    ((((Cut.hasSum_poly τ (b i) D 0 0).mul_left (P * exp (-τ))).sub (hasSum_ite_eq 0 ((exp (-τ) - s) * ((b i - τ * D) * P)))).congr_fun
      fun r => by split <;> simp [*] <;> ring) (fun r => by have := pos r; positivity) fun r σ _ c _ => by
      refine (e _).symm ▸ mul_le_mul_of_nonneg_right ?_ (pos r).le
      split
      exacts [le_of_not_ge fun l => n (by simpa [‹r = 0›] using c.mono l), c.share_le t]
  have z := e 0
  have w : exp (-τ) * exp τ = 1 := by simp [← exp_add]
  simp only [zero_mul, add_zero] at z q
  exact absurd q (not_le.2 (by linear_combination mul_pos (sub_pos.2 lt) (mul_pos (sub_pos.2 l) p) + P * b i * w - z))

theorem IsPad.hasCut {x α : ℝ} (h : 𝓕.IsPad T κ fun _ => x) (t : 𝓕.Timed V j τ) (v : 𝓕.Even V a) (o : ∀ r : ℕ, 𝓕.Absorbed (T * V ^ r) κ)
    (l : ∀ i, a i ≤ α) (l' : α ≤ x) : 𝓕.HasCut V j ((1 - cutConst (Fintype.card ι) * τ * (α / x) ^ 2) * exp (-τ)) (T * V ^ ⌊τ⌋₊) := by
  refine t.hasCut_of_lt (h.box.even.over.mul (v.over.pow _)) fun s s0 lt => by_contra fun n => ?_
  obtain ⟨θ, rfl⟩ : ∃ θ, (1 - θ) * exp (-τ) = s := ⟨1 - s / exp (-τ), by simp⟩
  rw [mul_lt_mul_iff_left₀ (exp_pos _), sub_lt_sub_iff_left] at lt
  replace s0 := pos_of_mul_pos_left s0 (exp_nonneg _)
  have t0 := t.nonneg
  have y0 : 0 ≤ ∑ i, a i / x := sum_nonneg fun i _ => div_nonneg (v.deg_eq ▸ deg_nonneg V i) (h.pos i).le
  have y1 : ∑ i, a i / x ≤ Fintype.card ι * (α / x) := (sum_le_sum fun i _ => div_le_div_of_nonneg_right (l i) (h.pos i).le).trans (by simp)
  have y2 : ∑ i, a i / x ≤ Fintype.card ι := (sum_le_sum fun i _ => (div_le_one (h.pos i)).2 ((l i).trans l')).trans (by simp)
  obtain ⟨f, S, s, small, le⟩ := Cut.exists_weights (θ := θ) t0 y0
    (calc _ ≤ 200 * (τ * (Fintype.card ι * (α / x)) ^ 2 * exp (Fintype.card ι)) := by gcongr
      _ < θ := by unfold cutConst at lt; linarith) (by linarith)
  have p : 0 < ∏ _ : ι, x := prod_pos fun i _ => h.pos i
  refine (h.le_of_cuts (f := fun r => exp (-τ) * (∏ _ : ι, x) * f r) t v o ((s.mul_left (exp (-τ) * ∏ _ : ι, x)).congr_fun fun r => by ring)
    (fun r => by grw [← le]; positivity) fun r σ _ c z => ?_).not_gt ?_
  · have u : σ ≤ (if r ≤ τ then 1 - θ else 1) * exp (-τ) := by
      split
      · refine le_of_not_ge fun l => n ?_
        simpa only [mul_assoc, pow_mul_pow_sub _ (Nat.le_floor ‹r ≤ τ›)] using (c.mono l).mul_right (v.over.pow (⌊τ⌋₊ - r))
      · simpa using c.share_le t
    have w : ∏ i, (x + (r - τ) * a i) ≤ (∏ _ : ι, x) * exp ((r - τ) * ∑ i, a i / x) := by
      rw [mul_sum, exp_sum, ← prod_mul_distrib]
      exact prod_le_prod₀ (fun i _ => z i) fun i _ => by have : 0 < x := h.pos i; grw [← add_one_le_exp]; field_simp; linarith
    grw [← le]
    exact (mul_le_mul u w (prod_nonneg fun i _ => z i) (by positivity)).trans_eq (by ring)
  · exact (mul_lt_mul_of_pos_left small (by positivity)).trans_eq (by rw [mul_right_comm, ← exp_add]; simp)

end
end Maass.Varieties
