import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.Powers
import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.TightSystem
import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.Entropy.Symmetries

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Real

theorem exists_log_plateau {C δ : ℝ} (z : 0 ≤ C) (p : 0 < δ) : ∃ D : ℕ, ∀ {f : ℕ → ℝ} {c}, (∀ᶠ m : ℕ in atTop, f m ≤ c + C * log m) →
    ∃ᶠ k in atTop, ∃ m ≤ D * k, f (m + k + k) ≤ f m + δ := by
  obtain ⟨D, large⟩ := exists_nat_gt (8 * C / δ)
  have D0 : 0 < D := Nat.cast_pos.1 (large.trans_le' (by positivity))
  rw [div_lt_iff₀ p] at large
  refine ⟨D, fun {f c} h n => ?_⟩
  obtain ⟨M, h⟩ := eventually_atTop.1 (h.and n)
  obtain ⟨a, key⟩ : ∃ a, ∀ j : ℕ, ∃ m ≥ D * (M + 1), a + j * (δ / 2) ≤ f m - C * log m := by
    refine ⟨f (D * (M + 1)) - C * log (D * (M + 1) : ℕ), fun j => ?_⟩
    induction j with
    | zero => exact ⟨_, le_rfl, by simp⟩
    | succ j ih =>
      obtain ⟨m, l, ih⟩ := ih
      obtain ⟨k, a, b⟩ : ∃ k, m ≤ D * k ∧ D * k ≤ 2 * m := ⟨m / D + 1, (Nat.lt_mul_div_succ m D0).le, by nlinarith [Nat.mul_div_le m D]⟩
      have step := not_le.1 fun e => (h k (by nlinarith)).2 ⟨m, a, e⟩
      have m0 : (0 : ℝ) < m := Nat.cast_pos.2 (by nlinarith)
      have b : (D * k : ℝ) ≤ 2 * m := mod_cast b
      have g := log_le_sub_one_of_pos (show 0 < (m + k + k : ℝ) / m by positivity)
      rw [log_div (by positivity) m0.ne'] at g
      have : C * ((m + k + k : ℝ) / m - 1) ≤ δ / 2 := by
        rw [div_sub_one m0.ne', ← mul_div_assoc, div_le_iff₀ m0]; nlinarith [k.cast_nonneg (α := ℝ)]
      exact ⟨m + k + k, by omega, by push_cast at ih ⊢; nlinarith⟩
  obtain ⟨j, l⟩ := exists_nat_gt ((c - a) / (δ / 2))
  obtain ⟨m, a, b⟩ := key j
  rw [div_lt_iff₀ (half_pos p)] at l
  linarith [(h m (by nlinarith)).1]

namespace Surface.Var
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] {α : Profile G} {X Y : Sys Ω} {ε w d d' : ℝ} {t : Finset Φ} {R : v.Symmetries Φ}

theorem IsFree.mono (h : v.IsFree ε d α X) (l : d ≤ d') : v.IsFree ε d' α X :=
  let ⟨T, m, Z, f, z, i⟩ := h; ⟨T, m, Z, f, z.mono (by linarith), i⟩

variable (v) in
theorem thin_tight [v.Twists] (p : 0 < ε) : ∃ δ > 0, ∀ {ψ : Profile G}, S.nhd ∈ 𝓝ˢ (tsupport ψ) → ψ ≠ 0 → ∀ᶠ β : Profile G in thin G,
    ∀ {s w d} {X Y Z : Sys Ω}, 0 < s → S.bound * (2 * s * ψ.peak) ≤ w → v.Has δ w (s • β) X → Z.Over v.const v.field → v.DegLe (Z * X) d →
      v.jetEnt (s • ψ) (Z * X * X) ≤ v.jetEnt (s • ψ) Z + δ → v.IsJetSys (s • ψ) (Z * X) Y →
        v.Has ε w (s • ψ) Y ∧ v.IsFree ε (d + 2 * w) (s • ψ) Y := by
  obtain ⟨δ, δ0, tight⟩ := v.exists_into_jets (half_pos p)
  obtain ⟨C, c, V, u, adds⟩ := v.exists_jetsAdd
  refine ⟨_, half_pos δ0, fun {ψ} small n => ?_⟩
  have q := Divisor.peak_pos.2 n
  filter_upwards [v.thin_jets_mul_pad small n (half_pos p), tendsto_star_thin.eventually (S.thin_isCell.and (thin_support u)),
    tendsto_peak_thin.eventually_le_const (div_pos q c)] with β free b thin s w d X Y Z s0 wide has z deg ent j
  have x := has.over
  have e := Frames.IsCell.scale ⟨subset_of_mem_nhdsSet small, n⟩ s0
  have star : (s • β).star = s • β.star := by ext; simp
  have e' : S.IsCell (s • β).star := star ▸ b.1.scale s0
  obtain ⟨T, m, rfl, f, i⟩ := has.into δ (half_lt_self δ0)
  have pad := (has_pad m f has.ne_zero).over
  have peak : S.bound * (s * ψ.peak) ≤ T.width := by nlinarith [mul_pos s0 q, S.one_le_bound]
  have fits : S.Fits T (s • ψ) := ⟨f.mem, e.small, by simpa [s0.le]⟩
  constructor
  · obtain ⟨Z', a⟩ := v.exists_isJetSys e z
    obtain ⟨U, a'⟩ := v.exists_isJetSys e' z
    obtain ⟨M, k⟩ := v.exists_isJetSys e (z.mul pad)
    simpa using (has_pad m fits e.ne_zero).trans ((v.into_bundle m fits e.ne_zero (a'.over e' z)).trans ((free s0 m wide z a' k).2.trans
      (tight e pad x z i (by linarith [v.jetEnt_le_mul e (z.mul x) x]) a k j).2)) (j.over e (z.mul x))
  · have y := z.mul x
    obtain ⟨Z', a⟩ := v.exists_isJetSys e (y.mul x)
    obtain ⟨U, a'⟩ := v.exists_isJetSys e' y
    obtain ⟨M, k⟩ := v.exists_isJetSys e (y.mul pad)
    refine ⟨T, m, U, fits, (a'.degLe (adds _ e'.ne_zero (star ▸ (Divisor.tsupport_smul_subset ..).trans b.2)) deg).mono ?_, ?_⟩
    · rw [le_div_iff₀ c] at thin
      rw [Divisor.peak_star, Divisor.peak_smul, max_eq_left s0.le]; nlinarith [mul_pos s0 q, S.one_le_bound]
    · simpa using (tight e pad x y i (by linarith [v.jetEnt_le_mul e z x]) j k a).1.trans (free s0 m wide y a' k).1

namespace Symmetries

omit [v.Pointed] in
theorem tendsto_shrink {w' : ℝ} (p : 0 < w) (q : 0 < w') : Tendsto (fun n : ℕ => log (w / (n * w'))) atTop atBot :=
  tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const q),
    (eventually_gt_atTop 0).mono fun n _ => Set.mem_Ioi.2 (by positivity)⟩)

theorem thin_shrink {p : Profile G → Prop} (h : ∀ᶠ α in thin G, p α) : ∀ᶠ α : Profile G in thin G, ∀ᶠ s in atBot, p (exp s • α) := by
  obtain ⟨V, u, δ, d, h⟩ := Maass.eventually_thin.1 h
  refine Maass.eventually_thin.2 ⟨V, u, δ, d, fun α n small l => (eventually_le_atBot 0).mono fun s neg => h _ ?_ ?_ fun g => ?_⟩
  · exact Divisor.peak_pos.1 (by simpa [(exp_pos s).le] using mul_pos (exp_pos s) (Divisor.peak_pos.2 n))
  · exact fun g m => small (right_ne_zero_of_mul m)
  · exact (mul_le_of_le_one_left (α.nonneg g) (max_le (exp_le_one_iff.2 neg) zero_le_one)).trans (l g)

theorem DegScaled.degLe (h : R.DegScaled t X d) (x : X.Over R.const R.field) (s) : R.DegLe t (R.conj (R.Fr s) X) (exp s * d) :=
  ⟨R.conj_over _ x, fun {φ} m => by rw [← R.mul_conj _ _ x, mul_left_comm]; exact h φ m s⟩

variable [v.Twists] (h : R.ThickPointsRational) (f : R.HasFractions) (k : v.Corrects) (b : HasBalls G)
include h f k b

theorem exists_reaches (t) : ∃ ρ, R.Reaches t ρ := by
  obtain ⟨_, -, ρ, -, H⟩ := exists_powers h f k b t
  refine ⟨ρ, fun w w0 ε p no => ?_⟩
  obtain ⟨β, ⟨Q, w', w1, q, -, deg, has⟩, no⟩ := ((H ε p).and (thin_shrink no)).exists
  obtain ⟨n, n0, no⟩ := ((eventually_gt_atTop 0).and ((tendsto_shrink w0 (one_pos.trans_le w1)).eventually no)).exists
  have e : exp (log (w / (n * w'))) * (n * w') = w := by rw [exp_log (by positivity)]; field_simp
  generalize log (w / (n * w')) = s at *
  subst e
  refine no ⟨R.conj (R.Fr s) (Q ^ n), ⟨R.conj_over _ (q.pow n), fun {φ} m => ?_⟩, ((deg.pow q n).degLe (q.pow n) s).mono (by linarith)⟩
  rw [← R.mul_conj _ _ (q.pow n), mul_left_comm, Scaling.app_smul]; exact has n n0 φ m s

theorem exists_pads (t) (p : 0 < ε) : ∃ ρ > 0, ∀ w > 0, ∃ᶠ ψ in thin G, ∃ Y, R.IsTight t ε w (ρ * w) ψ Y ∧ R.DegLe t Y (ρ * w) := by
  obtain ⟨C, C0, ρ, ρ0, H⟩ := exists_powers h f k b t
  obtain ⟨δ, δ0, tight⟩ := v.thin_tight p
  obtain ⟨D, slow⟩ := exists_log_plateau C0 δ0
  refine ⟨(D + 1) * ρ + 2, by positivity, fun w w0 no => ?_⟩
  obtain ⟨ψ, no, ⟨e, small⟩, cells, adds, fits⟩ := ((thin_shrink no).and ((S.thin_isCell.and S.thin_nhdsSet).and
    ((R.thin_all (t := t) fun _ _ => S.thin_isCell.and S.thin_nhdsSet).and
      ((R.thin_degScaled t).and ((tendsto_peak_thin.const_mul (2 * S.bound)).eventually_le_const (u := 1) (by simp)))))).exists
  obtain ⟨β, ⟨Q, w', w1, q, grows, deg, has⟩, tight⟩ :=
    ((H δ δ0).and (R.thin_all (t := t) fun φ m => tight (cells φ m).2 (cells φ m).1.ne_zero)).exists
  obtain ⟨c, grows⟩ := grows small e.ne_zero
  obtain ⟨n, ⟨m, le, ent⟩, n0, no⟩ := ((slow grows).and_eventually
    ((eventually_gt_atTop 0).and ((tendsto_shrink w0 (one_pos.trans_le w1)).eventually no))).exists
  have eq : exp (log (w / (n * w'))) * (n * w') = w := by rw [exp_log (by positivity)]; field_simp
  generalize log (w / (n * w')) = s at *
  subst eq
  have one : 1 ≤ n * w' := one_le_mul_of_one_le_of_one_le (mod_cast n0) w1
  have deg : R.DegScaled t (Q ^ (m + n)) ((D + 1) * ρ * (n * w')) := (deg.pow q _).mono <| by
    have : (m : ℝ) ≤ D * n := mod_cast le
    push_cast; nlinarith [mul_pos ρ0 (one_pos.trans_le w1)]
  obtain ⟨Y, j⟩ := h.exists_isJetSys e (q.pow (m + n))
  have key φ (mem : φ ∈ t) := by
    have c : S.IsCell ((R.scaling (R.Fr s * φ)).app ψ) := R.app_Fr_mul φ s ψ ▸ (cells φ mem).1.scale (exp_pos s)
    refine tight φ mem (Z := R.conj (R.Fr s * φ) (Q ^ m)) (Y := R.conj (R.Fr s * φ) Y)
      (d := exp s * ((R.scaling φ).scale * ((D + 1) * ρ * (n * w')))) (exp_pos s) ?_ (has n n0 φ mem s) (R.over_conj _ (q.pow m)) ?_ ?_ ?_
    · rw [Scaling.peak_app]; nlinarith [mul_pos (exp_pos s) (R.scale_pos φ)]
    · simpa only [R.conj_pow _ q, ← pow_add] using deg φ mem s
    · rw [← h.jetEnt_conj (q.pow _) e c, ← h.jetEnt_conj (q.pow m) e c] at ent
      simpa only [R.conj_pow _ q, ← pow_add, R.app_Fr_mul] using ent
    · simpa only [R.conj_pow _ q, ← pow_add, R.app_Fr_mul] using j.conj c
  refine no ⟨R.conj (R.Fr s) Y, ⟨⟨R.conj_over _ j.over, fun {φ} mem => ?_⟩, fun {φ} mem => ?_⟩,
    ((adds j deg).degLe j.over s).mono (by nlinarith [exp_pos s])⟩ <;> rw [← R.mul_conj _ _ j.over, Scaling.app_smul]
  · rw [mul_left_comm]; exact (key φ mem).1
  · exact (key φ mem).2.mono (by linarith)

end Symmetries
end Surface.Var
end SteinbergRankThree
