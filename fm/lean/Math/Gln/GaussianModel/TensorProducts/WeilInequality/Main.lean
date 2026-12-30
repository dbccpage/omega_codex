import Gln.GaussianModel.TensorProducts.WeilInequality.Cycles
import Gln.GaussianModel.TensorProducts.Volume.Main
import Gln.GaussianModel.TensorProducts.Zeros.Lemmas
import Gln.GaussianModel.TensorProducts.Zeros.CharactersAndTwists

noncomputable section
namespace GaussianTensorProducts.WeilInequalityCycles
open Grand Grand.Limit Real Theory Finset Filter Number

theorem norm_eq_one {m N p : ℕ} {α} {F : GL (Fin m) 𝔸 → ℂ} (v : IsVector N α F) (pr : p.Prime) (out : ¬p ∣ N) (i) : ‖α (place p) i‖ = 1 :=
  let ⟨S, _, e⟩ := v.exists_isForm
  Zeros.norm_satake ⟨_, S, α, v.isCuspForm, fun p m => v.satake p (mt (e p).2 m)⟩ (by rwa [e, Cusp.Smooth.mem_place pr]) i

structure Index where
  (R y : ℝ)
  θ : Bool → ℝ
  le : |y| ≤ exp R

theorem rough (χ : ContDiffBump (0 : ℝ)) (σ) : Rough Index.R fun i => ⇑χ * Zeros.oscillatingProfile i.y (i.θ σ) := by
  obtain ⟨K, k⟩ := (χ.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport χ.hasCompactSupport (by simp)
  have a (s) : ‖χ s‖ ≤ 1 := (abs_of_nonneg χ.nonneg).trans_le χ.le_one
  have b (y θ s) : ‖Zeros.oscillatingProfile y θ s‖ ≤ 1 := let ⟨x, y⟩ := Zeros.wave_mem_Icc y θ s; abs_le.2 ⟨by linarith, y⟩
  refine ⟨fun i => K + |i.R|, by bounded, fun i x => ⟨(norm_mul_le_of_le (a _) (b ..)).trans_eq (one_mul _), fun s => ?_⟩⟩
  have : |i.y| + K ≤ exp (K + |i.R|) := by
    rw [exp_add]; nlinarith [add_one_le_exp K, i.le, exp_le_exp.2 (le_abs_self i.R), one_le_exp (abs_nonneg i.R), K.coe_nonneg]
  simp only [Pi.mul_apply]
  rw [show ∀ a b c d : ℝ, a * b - c * d = a * (b - d) + (a - c) * d by intros; ring]
  refine (norm_add_le_of_le (norm_mul_le_of_le (a _) (Zeros.abs_wave_sub_wave_le ..)) (norm_mul_le_of_le (k.norm_sub_le ..) (b ..))).trans ?_
  rw [norm_eq_abs]; nlinarith [abs_nonneg (s - x)]

variable {I : Type} (P : Type) {n : I → ℕ} [Fintype I] [Setting I n P] [Nonempty I] {F : ∀ k, GL (Fin (n k)) 𝔸 → ℂ}
  {A : ∀ k, GaussianFoundations.Ideles.Place ℚ → Fin (n k) → ℂ} {q M : ℕ}

include P in
theorem sharp (vec : ∀ k, IsVector M (A k) (F k)) (pr : q.Prime) (out : ¬q ∣ 6 * M) : Zeros.Sharp (fun p => ∏ k, ∑ i, A k (place p) i) q := by
  classical
  obtain ⟨F, vec, v, pos, vol⟩ := exists_volume P vec
  have ne := (vec (Classical.arbitrary I)).level_ne
  obtain ⟨ρ, r, r', small⟩ : ∃ ρ > (0 : ℝ), ρ ≤ 1 / 10 ∧ 12 * ρ * (Fintype.card (Bool × Slot n) + 1) ≤ 1 := by
    obtain ⟨ρ, r, l⟩ := exists_pos_mul_lt one_pos (12 * (Fintype.card (Bool × Slot n) + 1 : ℝ))
    exact ⟨ρ, r, by nlinarith [(Fintype.card (Bool × Slot n)).cast_nonneg (α := ℝ)], by linarith⟩
  let χ : ContDiffBump (0 : ℝ) := ⟨ρ / 4, ρ / 2, by linarith, by linarith⟩
  have ar : Around (ρ / 2) 0 χ := fun s h => not_lt.1 fun l => h (χ.zero_of_le_dist l.le)
  have ram := norm_eigen fun k => norm_eq_one (vec k) pr fun h => out (h.mul_left 6)
  obtain ⟨C, C₀, bC, h⟩ := exists_cycles P vec r r' small pr out (rough χ)
  obtain ⟨c, bC⟩ := bC.exists_le
  have nz : ⇑χ ≠ 0 := fun e => by simpa [e] using χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)
  refine (datum q ram χ χ.contDiff χ.hasCompactSupport nz).sharp (c + 1) ((eventually_ge_atTop (2 * c + 2)).mono fun a le => ?_).frequently
  set D := max |C₀| (count (∀ k, Fin (n k)) * log q + 2)
  let t (σ : Bool) (i : Index) : ℝ := bif σ then max (a * log (big i.R)) D else 0
  have low (i) : D ≤ t true i := le_max_right ..
  have far (i) : count (∀ k, Fin (n k)) * log q + 1 < t true i := by linarith [(le_max_right ..).trans (low i)]
  have bt : ∀ σ, Bounded Index.R fun i => exp |t σ i|
    | false => .const (exp |0|)
    | true => Bounded.congr (f := fun i : Index => max (big i.R ^ a) (exp D)) (by bounded) fun i => by
      rw [abs_of_nonneg (((abs_nonneg _).trans (le_max_left ..)).trans (low i)), ← exp_log (pow_pos (big_pos _) a), log_pow]; exact exp_monotone.map_max.symm
  obtain ⟨𝒯, S, B, y, legs, h, s, mem, all⟩ := h t bt (fun _ => rfl) fun i => ((le_abs_self _).trans (le_max_left ..)).trans (low i)
  obtain ⟨K, h⟩ := h.total_le ⟨vec, vol, Hodge.mem_levels legs ne, r, by linarith, fun i => (legs i).trans five_le⟩ s pr ram mem bt
    (fun _ _ s h => ar s (left_ne_zero_of_mul h)) (fun i => by simpa [t] using far i)
    (Subtype.val : {i : Index // |i.y| ≤ big i.R ^ a} → _) fun σ => (Lip.of_smooth χ.contDiff χ.hasCompactSupport).mul (.lip_oscillatingProfile ⟨a, fun i => i.2⟩ _)
  filter_upwards [eventually_comap.1 h, eventually_ge_atTop 2, eventually_gt_atTop (M : ℝ), eventually_ge_atTop ((3 + |K|) / v),
    (isLittleO_pow_exp_atTop (n := a)).eventuallyLE, eventually_ge_atTop (Fintype.card (∀ k, Fin (n k)) : ℝ),
    (tendsto_log_atTop.const_mul_atTop (r := (a : ℝ)) (Nat.cast_pos.2 (by omega))).eventually_ge_atTop D] with R h two large k slow card deep y θ θ' l
  let i : Index := ⟨R, y, fun σ => bif σ then θ else θ', (l.trans (le_abs_self _)).trans (slow.trans_eq (abs_exp _))⟩
  have b : big i.R = R := big_eq two
  have z : 0 < R := by linarith
  have e : t true i = a * log R := by simpa [t, b] using deep
  have root : R ^ (c + 1) ≤ exp (a * log R / 2) := by
    have : (2 * c + 2 : ℝ) ≤ a := mod_cast le
    rw [← log_le_iff_le_exp (by positivity), log_pow]; push_cast; nlinarith [log_nonneg (one_le_two.trans two)]
  have self : R ≤ R ^ (c + 1) := le_self_pow₀ (by linarith) (by simp)
  have one : 1 ≤ R ^ c := one_le_pow₀ (by linarith)
  have mild : C i ≤ R ^ c := b ▸ bC i
  have h := h ⟨i, b.symm ▸ l⟩ b
  refine small_of_total ram _ _ _ (fun s h => (ar s h).trans (by linarith)) (s.prime i) (fun p pr o k => norm_eq_one (vec k) pr ?_) (e ▸ far i)
    (fun p pr x y => all i p pr (by rw [pow_succ] at root; nlinarith) (e ▸ y)) (card.trans self) ?_
  · exact o.elim (s.mem i p · k) fun o d => by linarith [(Nat.cast_le (α := ℝ)).2 (Nat.le_of_dvd ne.bot_lt d)]
  rw [e, abs_of_pos pos] at h
  refine le_of_mul_le_mul_left (h.trans ?_) pos
  rw [div_le_iff₀ pos] at k
  rw [pow_succ]; nlinarith [le_abs_self K, abs_nonneg K]

end GaussianTensorProducts.WeilInequalityCycles
