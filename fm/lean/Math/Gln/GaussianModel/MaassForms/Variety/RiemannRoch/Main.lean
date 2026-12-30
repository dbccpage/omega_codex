import Gln.GaussianModel.MaassForms.Variety.RiemannRoch.Quotient
import Gln.GaussianModel.MaassForms.Variety.RiemannRoch.LineBundles
import Gln.GaussianModel.MaassForms.Variety.RiemannRoch.CutDegree
import Gln.GaussianModel.MaassForms.Variety.Order.Covering

namespace Maass.Varieties.Growth
open GaussianFoundations GaussianFoundations.Galois Filter Topology Real
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X Z P R T V : ∀ n, Sys (Ω n)} {j : I → ℕ} {c q C δ θ τ Λ : ℝ} {ξ : 𝓕.Cl} {a b : ι → ℝ}

theorem exists_cut_near (cut : 𝓕.HasCut V j ((1 - θ) * exp (-τ)) P) (time : 𝓕.Timed V j τ) (z : 𝓕.Over Z) (C0 : 0 < C)
    (size : ∀ᶠ n in 𝓕.𝒰, (Z n).size ≤ C * (Z n).rank) (r : 𝓕.Over R) (near : ∀ᶠ n in 𝓕.𝒰, Near δ (P n) (Z n) (R n)) (θ0 : 0 < θ)
    (θδ : 12 * C * θ ≤ δ) (δ1 : δ ≤ 1 / 2) : ∃ M Y σ, (θ < 1 → 𝓕.Over M) ∧ 𝓕.IsCut V j σ Y R ∧ (1 - 8 * C * θ) * exp (-τ) ≤ σ ∧
      ∀ᶠ n in 𝓕.𝒰, Sys.Incl (𝓕.const n) (6 * δ) (M n * Z n) (Y n) := by
  obtain ⟨s, M, le, cut⟩ := cut
  obtain ⟨η, η0, zero, c⟩ := exists_slow_pos cut.cut
  have ρ := time.tendsto_pow
  have : ∀ᶠ n in 𝓕.𝒰, ∃ Y, Sys.IsCut (𝓕.const n) (V n) (j n) (2 * (η n * C)) Y (R n) ∧
      (1 - 4 * (2 * C * θ)) * (1 - (V n).rank) ^ j n * (R n).rank ≤ Y.rank ∧ Sys.Incl (𝓕.const n) (6 * δ) (M n * Z n) Y := by
    filter_upwards [near, cut.over, z, time.over, c, size, (zero.mul_const C).eventually_lt (ρ.const_mul (2 * C * θ)) (by rw [zero_mul]; positivity),
      (ρ.const_mul (1 - 2 * θ)).eventually_lt cut.share (by linarith [mul_pos θ0 (exp_pos (-τ))]), ρ.eventually_const_lt (exp_pos _)]
      with n near p z v c size a b ρ0
    have := η0 n
    refine near.cut (𝓕.term n).rich p z v c rfl (by positivity) (by rw [mul_assoc]; gcongr) a.le ?_ (by positivity) (by linarith) δ1
    linarith [mul_lt_mul_of_pos_right ((lt_div_iff₀ p.pos).1 b) (size_pos z), mul_le_mul_of_nonneg_left size (mul_pos (mul_pos θ0 ρ0) p.pos).le]
  obtain ⟨Y, y⟩ := skolem.1 this
  have t := 𝓕.tendsto_lim (f := fun n => (Y n).rank / (R n).rank) (a := 0) (b := 1) <| y.mono fun n ⟨⟨_, _, _, _, _, c, a, b⟩, _⟩ => by
    rw [← a, ← b, Sys.rank_sys, Sys.rank_sys]
    exact ⟨div_nonneg (by simp) (by simp), div_le_one_of_le₀ (excess_mono₃ c.le le_rfl) (by simp)⟩
  refine ⟨M, Y, _, fun h => cut.over_left ((mul_pos (sub_pos.2 h) (exp_pos _)).trans_le le), ⟨r, fun ε e => ?_, t⟩,
    le_of_tendsto_of_tendsto (ρ.const_mul _) t ?_, y.mono fun _ h => h.2.2⟩
  · filter_upwards [y, ((zero.mul_const C).const_mul 2).eventually_le_const (u := ε) (by simpa)] with n ⟨⟨J, D, N, A, k, c, e⟩, _⟩ l
    exact ⟨J, D, N, A, k, c.mono (mul_le_mul_of_nonneg_right l (by simp)), e⟩
  · filter_upwards [y, r] with n y r using (le_div_iff₀ r.pos).2 (by linarith [y.2.1])

theorem HasRoots.subtract (p : HasRoots 𝓕 P a) (t : 𝓕.Over T) (z : 𝓕.Over Z) (C1 : 1 ≤ C) (size : ∀ᶠ n in 𝓕.𝒰, (Z n).size ≤ C * (Z n).rank)
    (r : 𝓕.Rational R) (near : ∀ᶠ n in 𝓕.𝒰, Near δ (T n * P n) (Z n) (R n)) (δ0 : 0 < δ) (δ1 : δ ≤ 1 / 2) :
    ∃ M Y, 𝓕.Over M ∧ 𝓕.Rational Y ∧ (∀ᶠ n in 𝓕.𝒰, Sys.Incl (𝓕.const n) (6 * δ) (M n * Z n) (Y n)) ∧ 𝓕.cls Y + 𝓕.cls P ≤ 𝓕.cls R := by
  have step (ε : ℝ) (ε0 : 0 < ε) : ∃ M Y U W, (𝓕.Rational Y ∧ ∀ i, 𝓕.deg Y i ≤ 2 * 𝓕.deg R i + ε) ∧ (𝓕.Rational U ∧ ∀ i, 𝓕.deg U i ≤ 0 + ε) ∧
      𝓕.Over M ∧ 𝓕.Over W ∧ ∀ᶠ n in 𝓕.𝒰, Sys.Incl (𝓕.const n) (6 * δ) (M n * Z n) (Y n) ∧ Sys.Covers (𝓕.const n) ε (R n * U n) (Y n * P n * W n) := by
    obtain ⟨θ, θ0, a, b⟩ := (show ∀ᶠ θ in 𝓝 0, 12 * C * θ < δ ∧ (8 * C + 2) * θ < ε by
      apply Eventually.and <;> exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)).exists_gt
    obtain ⟨S, U, V, W, j, τ, m, s, u, deg, v, w, e, time, lt, long, cut⟩ := p.exists_cut θ0
    obtain ⟨M, Y, σ, o, cut, le, i⟩ := exists_cut_near (cut.mul_right t) time z (by positivity) size (r.mul s).over
      (near.mono fun n h => by convert h.mul (S n) using 1 <;> simp only [Pi.mul_apply]; ac_rfl) θ0 a.le δ1
    have half : exp (-τ) ≤ 2 * σ := by linarith [mul_lt_mul_of_pos_right (a.trans_le δ1) (exp_pos (-τ)), exp_pos (-τ)]
    have σ0 : 0 < σ := by linarith [exp_pos (-τ)]
    refine ⟨M, Y, S * U, W, ⟨cut.rational σ0 (r.mul s), fun i => ?_⟩, ⟨s.mul u, fun i => ?_⟩, o (by nlinarith), w, ?_⟩
    · refine ((deg_cut cut time σ0 (r.mul s) v i).trans (show _ ≤ 2 * 𝓕.deg (R * S) i from (div_le_iff₀ σ0).2 ?_)).trans ?_
      · linarith [mul_le_mul_of_nonneg_right half (deg_nonneg (𝓕 := 𝓕) (R * S) i)]
      · nlinarith [deg_mul r s i, deg i]
    · nlinarith [deg_mul s u i, deg i]
    rw [exp_neg, mul_inv_le_iff₀ (exp_pos _)] at le
    filter_upwards [i, cut.covers (ε := ε) time σ0 lt (by linarith), u.over] with n i c u
    refine ⟨i, fun N o Λ l => ?_⟩
    have e : V n ^ m * U n = P n * W n := congrFun e n
    rw [mul_assoc (Y n), ← e]
    simpa only [Pi.mul_apply, mul_assoc] using c _ (u.top.mul o) Λ l
  choose M Y U W y u m w h using fun j : ℕ => step (1 / (j + 1)) (by positivity)
  have zero {ε : ℝ} (e : 0 < ε) := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const e
  have diagonal {Y : ℕ → _} {a : ι → ℝ} (y : ∀ j, 𝓕.Rational (Y j) ∧ ∀ i, 𝓕.deg (Y j) i ≤ a i + 1 / (j + 1)) :
      ∀ᶠ k in 𝓕.slow, 𝓕.Rational (fun n => Y (k n) n) ∧ ∀ i, 𝓕.deg (fun n => Y (k n) n) i ≤ a i := by
    have := rational_slow_diagonal (𝓕 := 𝓕) (X := Y) (u := fun _ _ => 1) (a := a)
    rw [show (𝓕.scale fun _ => 1) = 𝓕 from 𝓕.scale_one] at this
    exact this fun ε e => (zero e).mono fun j l => ⟨(y j).1, fun i => by linarith [(y j).2 i]⟩
  obtain ⟨k, ⟨y, -⟩, ⟨u, null⟩, h, top⟩ := ((diagonal y).and <| (diagonal u).and <|
    (slow_of_eventually (.of_forall fun j => (m j).and ((w j).and (h j)))).and slow_tendsto).exists
  have c : 𝓕.Covers (R * fun n => U (k n) n) ((fun n => Y (k n) n) * P * fun n => W (k n) n) := fun ε e => by
    filter_upwards [h, top.eventually (zero e)] with n h e N o Λ l
    exact (h.2.2.2 N o Λ l).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right e l))
  have x := y.mul p.even.rational
  refine ⟨fun n => M (k n) n, _, h.mono fun _ h => h.1, y, h.mono fun _ h => h.2.2.1, ?_⟩
  simpa only [cls_mul y p.even.rational, cls_mul r u, cls_eq_zero fun i => (null i).antisymm (deg_nonneg _ i), add_zero]
    using (c.trans (covers_mul x.over (h.mono fun _ h => h.2.1))).cls_le (r.mul u) x

variable [Nonempty ι]

theorem dot_le_growth (d : Fintype.card ι = 2) (nef : Nef ξ) (c0 : 0 < c) (ample : c • 𝓕.rulings ≤ ξ) (z : 𝓕.Over Z)
    (size : ∀ᶠ n in 𝓕.𝒰, (Z n).size ≤ C * (Z n).rank) (price : 𝓕.vol ξ < Λ)
    (h : ∃ᶠ t : ℝ in atTop, ∃ G, CoversLines 𝓕 G ∧ 𝓕.cls G = t • ξ ∧ 𝓕.hull (G * Z) (Λ * t ^ 2) ≤ t ^ 2 * 𝓕.vol ξ + t * q) :
    𝓕.Rational Z ∧ dot ξ (𝓕.cls Z) ≤ q := by
  have v0 : 0 < 𝓕.vol ξ := by
    obtain ⟨F, f⟩ := exists_box 𝓕 (a := fun _ => 1) (by simp)
    have := deg_le_dot d f.even.rational (Classical.arbitrary ι)
    simp only [f.even.deg_eq, f.cls_eq, one_smul] at this
    exact lt_of_lt_of_le (mul_pos (pow_pos c0 _) (vol_eq d 𝓕.rulings ▸ half_pos (one_pos.trans_le this))) (vol_le_vol 𝓕.nef_rulings nef c0.le ample)
  have Λ0 := v0.trans price
  have C1 : 1 ≤ C := let ⟨n, z, s⟩ := (z.and size).exists; (le_mul_iff_one_le_left z.pos).1 ((Z n).rank_le_size.trans s)
  have w : ∀ᶠ n in 𝓕.𝒰, (Z n).rank / (Z n).size ∈ Set.Icc (1 / C) 1 := by
    filter_upwards [z, size] with n z s
    exact ⟨(div_le_div_iff₀ (by positivity) (size_pos z)).2 (by linarith), (div_le_one (size_pos z)).2 (Z n).rank_le_size⟩
  have q0 : 0 ≤ q := by
    obtain ⟨t, ⟨G, g, e, h⟩, t0⟩ := (h.and_eventually (eventually_gt_atTop 0)).exists
    have := ((covers_mul g.1.over z).hull_le (g.1.over.mul z) g.1.over (by positivity)).trans h
    rw [g.hull_eq (by positivity)] at this
    have := (le_min (d ▸ vol_le_vol nef (.cls G) t0.le e.ge) (by nlinarith)).trans this
    exact nonneg_of_mul_nonneg_right (by linarith) t0
  suffices ∀ p > q, 𝓕.Rational Z ∧ dot ξ (𝓕.cls Z) ≤ p from ⟨(this _ (lt_add_one q)).1, le_of_forall_gt_imp_ge_of_dense fun p h => (this p h).2⟩
  refine fun p qp => dot_le_of_near d nef c0 ample z fun ε ε0 => ?_
  have p0 := q0.trans_lt qp
  obtain ⟨β, β1, β0, qβ⟩ := (show ∀ᶠ β in 𝓝 1, 0 < β ∧ q < β ^ 3 * p by
    apply Eventually.and <;> exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp [qp])).exists_lt
  obtain ⟨δ, δ0, δ1, δε, δβ⟩ := ((eventually_le_nhds one_half_pos).and <| (eventually_le_nhds (show 0 < ε / 6 by positivity)).and
    (eventually_le_nhds (sub_pos.2 β1))).exists_gt
  have β2 : 0 < 1 - β ^ 2 := by nlinarith
  obtain ⟨g, g0, hi, lo⟩ := ((eventually_le_nhds (sub_pos.2 price)).and (eventually_le_nhds (show 0 < (1 - β ^ 2) * (β ^ 2 * 𝓕.vol ξ) by positivity))).exists_gt
  obtain ⟨t, ⟨G, line, e, h⟩, t0, big⟩ := (h.and_eventually ((eventually_gt_atTop 0).and (eventually_ge_atTop (β ^ 3 * p / (g * δ))))).exists
  obtain ⟨θ, θ1, βθ, close⟩ := (show ∀ᶠ θ in 𝓝 1, β < θ ∧ t ^ 2 * 𝓕.vol ξ + t * q < (θ * t) ^ 2 * 𝓕.vol ξ + t * (β ^ 3 * p) by
    apply Eventually.and <;> exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp [β1, t0, qβ])).exists_lt
  have θ0 := β0.trans βθ
  obtain ⟨P, line, above, below, covers⟩ := line.line θ1
  rw [e] at above below
  rw [smul_smul] at above
  have v₁ := d ▸ vol_le_vol nef (.cls P) (by positivity) above
  have v₂ : 𝓕.vol (𝓕.cls P) ≤ t ^ 2 * 𝓕.vol ξ := by
    rw [← volume_eq_vol nef, ← volume_eq_vol (.cls P), ← d, ← volume_smul nef t0.le]; exact volume_mono (.cls P) (nef.smul t0.le) below
  have pos : 0 < 𝓕.vol (𝓕.cls P) := lt_of_lt_of_le (by positivity) v₁
  obtain ⟨r, r0, v⟩ : ∃ r > 0, 𝓕.vol (𝓕.cls P) = r ^ 2 := ⟨_, sqrt_pos.2 pos, (sq_sqrt pos.le).symm⟩
  rw [v] at v₁ v₂
  have v₃ : (β * t) ^ 2 * 𝓕.vol ξ ≤ r ^ 2 := le_trans (by gcongr) v₁
  rw [div_le_iff₀ (by positivity)] at big
  obtain ⟨T, R, o, x, near, le⟩ := exists_near (g := g * t ^ 2) (Λ := Λ * t ^ 2) (c := t * (β ^ 3 * p)) (δ := δ) d line.rational z (𝓕.tendsto_lim w)
    (lt_of_lt_of_le (by positivity) (𝓕.lim_mem w).1) r0 v (by simp [line.hull (sq_nonneg r), v]) β0 β1.le (by positivity)
    (by linarith only [v₂, mul_le_mul_of_nonneg_right hi (sq_nonneg t)])
    (by linarith only [mul_le_mul_of_nonneg_left v₃ β2.le, mul_le_mul_of_nonneg_right lo (sq_nonneg t)])
    (by linarith only [covers Z (Λ * t ^ 2) z (by positivity), h, close, v₁]) (by positivity) (by linarith only [δ1])
    (by linarith only [mul_le_mul_of_nonneg_left big t0.le])
  obtain ⟨M, Y, m, y, i, sub⟩ := line.roots.subtract o z C1 size x near δ0 δ1
  replace le : dot (𝓕.cls P) (𝓕.cls Y) ≤ θ * t * p := le_of_add_le_add_right <| (dot_add.ge.trans (dot_mono (.cls P) sub)).trans <| le_of_lt <| by
    rw [show dot (𝓕.cls P) (𝓕.cls P) = 2 * r ^ 2 by linarith only [v, vol_eq d (𝓕.cls P)], ← sub_lt_iff_lt_add]
    have : β ≤ 1 - δ := by linarith only [δβ]
    have := β0.trans_le this
    refine lt_of_mul_lt_mul_left (le.trans_lt ?_) (by positivity)
    calc _ = β * β * (β * t * p) := by ring
      _ ≤ β * (1 - δ) * (β * t * p) := by gcongr
      _ < _ := by gcongr
  exact ⟨M, Y, m, y, i.mono fun _ h => incl_mono h (by linarith only [δε]),
    le_of_mul_le_mul_left (smul_dot.ge.trans ((dot_mono_left (.cls Y) above).trans le)) (by positivity)⟩

theorem inter_le_of_lines (d : Fintype.card ι = 2) (x : 𝓕.Rational X) (v : 𝓕.Box V a) (a0 : ∀ i, 0 < a i)
    (lines : ∀ W b (m : ℕ), 𝓕.Box W b → CoversLines 𝓕 (X ^ m * W)) (z : 𝓕.Over Z) (size : ∀ᶠ n in 𝓕.𝒰, (Z n).size ≤ C * (Z n).rank)
    (price : 𝓕.vol (𝓕.cls (X * V)) < Λ) (h : ∃ᶠ t : ℕ in atTop, 𝓕.hull ((X * V) ^ t * Z) (Λ * t ^ 2) ≤ t ^ 2 * 𝓕.vol (𝓕.cls (X * V)) + t * q) :
    𝓕.Rational Z ∧ 𝓕.inter (𝓕.cls (X * V) * 𝓕.cls Z) ≤ q := by
  obtain ⟨i, min⟩ := Finite.exists_min a
  have box (m : ℕ) : ∃ b, 𝓕.Box (V ^ m) b := by
    induction m with
    | zero => exact ⟨0, by simpa using Box.one⟩
    | succ m h => rw [pow_succ]; exact ⟨_, h.choose_spec.mul v⟩
  refine dot_le_growth d (.cls _) (a0 i) ?_ z size price <| tendsto_natCast_atTop_atTop.frequently <| h.mono fun t h =>
    ⟨_, mul_pow X V t ▸ lines _ _ t (box t).choose_spec, cls_pow (x.mul v.even.rational) t, h⟩
  rw [cls_mul x v.even.rational, v.cls_eq, rulings, Finset.smul_sum]
  exact le_add_of_nonneg_of_le (Nef.cls X).nonneg (Finset.sum_le_sum fun j _ => smul_le_smul_of_nonneg_right (min j) (𝓕.nef_ruling j).nonneg)

theorem HasRoots.inter_le_growth (x : HasRoots 𝓕 X b) (d : Fintype.card ι = 2)
    (full : ∀ W c (m : ℕ) Λ, 𝓕.Box W c → 0 ≤ Λ → 𝓕.hull (X ^ m * W) Λ = min (𝓕.vol (𝓕.cls (X ^ m * W))) Λ)
    (v : 𝓕.Box V a) (a0 : ∀ i, 0 < a i) (z : 𝓕.Over Z) (size : ∀ᶠ n in 𝓕.𝒰, (Z n).size ≤ C * (Z n).rank) (price : 𝓕.vol (𝓕.cls (X * V)) < Λ)
    (h : ∃ᶠ t : ℕ in atTop, 𝓕.hull ((X * V) ^ t * Z) (Λ * t ^ 2) ≤ t ^ 2 * 𝓕.vol (𝓕.cls (X * V)) + t * q) :
    𝓕.Rational Z ∧ 𝓕.inter (𝓕.cls (X * V) * 𝓕.cls Z) ≤ q :=
  inter_le_of_lines d x.even.rational v a0 (fun _ _ m w => (x.pow m).coversLines w fun W c => full W c m) z size price h

end
end Maass.Varieties.Growth
