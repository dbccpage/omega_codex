import Gln.GaussianModel.SteinbergForms.Canonical.Langton.NarrowComplexes
import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.Derivative

noncomputable section
namespace SteinbergForms.Canonical.Langton
open CategoryTheory Round Cx Theory Filter Topology Set
open scoped NNReal

variable {σ : Type} {n : ℕ}

section
variable {𝔅 : Bundles σ} {K N : Theory 𝔅} {F : Cx 𝔅} {m t s w : ℝ} {i : ℕ}

theorem h_le_near (d : K.Dim n) (b : K.Small F (reach n + 1) m) (l : |t| ≤ η i) : K.h F ≤ (K.tw 0 t).h F + η i * (cost n * m) := by
  rw [abs_le] at l
  obtain p | p := le_total 0 t
  · obtain ⟨s, z, v⟩ := d (η i) (fun _ => t) fun _ => ⟨p, l.2⟩
    grw [← (z.tw (-1) 0).markov (mul_η i) (b.tw (-1) 1 (by simp)), h_cut, ← corank_nonneg]
    have := v K F; simp [nullity]; rw [tw]; linarith
  · obtain ⟨s, z, v⟩ := d (η i) (fun _ => η i + t) fun _ => ⟨by linarith, by linarith⟩
    grw [← (z.tw 0 (-η i)).markov (mul_η i) (b.tw 0 1 (abs_η i)), h_cut, ← nullity_nonneg, corank, v, ← tw]; simp

theorem nil_limit {J : Type} {l : Filter J} [l.NeBot] {L : J → Theory 𝔅} {M} {s : Sec 𝔅 w M} (z : ∀ j, Nil s n (L j))
    (h : ∀ {F G : Cx 𝔅} (f : F ⟶ G), Tendsto (fun j => (L j).ρ f) l (𝓝 (K.ρ f))) : Nil s n K := by
  induction n generalizing K L with
  | zero => exact fun F => le_of_tendsto' (h _) (z · F)
  | succ n r => exact r z fun _ => (h _).const_mul _

def Bounds (N K : Theory 𝔅) (s : ℝ) (C : ℝ≥0) : Prop := ∀ F m, (∀ t ∈ Icc 0 s, (K.tw 0 t).h F ≤ m) → N.h F ≤ C * m

variable {C : ℝ≥0}

theorem Bounds.tensor (h : Bounds N K s C) (Z) : Bounds (N.tensor Z) (K.tensor Z) s C := fun F m b => by
  simp only [← tw_tensor, ← h_tensor] at b ⊢; exact h _ _ b

theorem Bounds.smul (h : Bounds N K s C) {c : ℝ≥0} (p : (0 : ℝ) < c) : Bounds (c • N) (c • K) s C := fun F m b =>
  (le_div_iff₀' p).1 ((h F _ fun t u => (le_div_iff₀' p).2 (b t u)).trans_eq (mul_div_assoc' ..))

theorem Bounds.wide (h : Bounds N K s C) {M} (x : Sec 𝔅 w M) (p : 0 < w) : Bounds (N.wide x) (K.wide x) s C :=
  (((h.tensor _).smul (by simp [Fintype.card_pos])).tensor _).smul (by simpa)

theorem pow_mul_η {j} (l : i ≤ j) : (2 ^ (j - i) : ℕ) * η j = η i := by simp [η, pow_sub₀, l]; field_simp

theorem tendsto_ratio (a : ℝ≥0) (i) : Tendsto (fun j => (shape a j : ℝ) ^ 2 ^ (j - i)) atTop (𝓝 (Real.exp (a * η i))) := by
  have p j : (0 : ℝ) < shape a j := one_pos.trans_le (one_le_shape a j)
  have x : Tendsto (fun j => (2 ^ (j - i) : ℕ) * ((shape a j : ℝ) - 1)) atTop (𝓝 (a * η i)) := ((tendsto_shape a).mul_const _).congr' <|
    (eventually_ge_atTop i).mono fun j l => by have := η_pos j; simp only [← pow_mul_η l]; field_simp
  have y : Tendsto (fun j => (shape a j : ℝ)) atTop (𝓝 1) := by simpa [(η_pos _).ne'] using ((tendsto_shape a).mul tendsto_η).add_const 1
  refine (tendsto_of_tendsto_of_tendsto_of_le_of_le (f := fun j => (2 ^ (j - i) : ℕ) * Real.log (shape a j)) (div_one (a * η i) ▸ x.div y one_ne_zero) x
    (fun j => ?_) fun j => ?_).rexp.congr fun j => by rw [Real.exp_nat_mul, Real.exp_log (p j)]
  · dsimp only [Pi.div_apply]; grw [← Real.one_sub_inv_le_log_of_pos (p j), mul_div_assoc, sub_div, div_self (p j).ne', one_div]
  · dsimp only; grw [Real.log_le_sub_one_of_pos (p j)]

variable [𝔅.Perfect]

theorem eventually_wide (d : K.Dim n) {a} (h : ∀ t ∈ Icc 0 s, ((K.D a).tw 0 t).h F < m) :
    ∀ᶠ v : Stage 𝔅 in stages.1, ∀ t ∈ Icc 0 s, ((K.wide (v.sec a)).tw 0 t).h F ≤ m := by
  have := d.tame
  refine isCompact_Icc.induction_on (p := fun S => ∀ᶠ v : Stage 𝔅 in stages.1, ∀ t ∈ S, ((K.wide (v.sec a)).tw 0 t).h F ≤ m) (by simp)
    (fun _ _ l h => h.mono fun _ h _ m => h _ (l m)) (fun _ _ h k => (h.and k).mono fun _ h t m => m.elim (h.1 t) (h.2 t)) fun t u => ?_
  obtain ⟨M, b⟩ := (d.tw 0 t).exists_small F (reach n + 2 + (reach n + 1))
  obtain ⟨i, l⟩ := ((tendsto_η.mul_const (cost n * ((cost n + a) * M))).eventually_lt_const (u := m - ((K.D a).tw 0 t).h F) (by simpa using h t u)).exists
  refine ⟨_, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds t (η_pos i)), ?_⟩
  have e : ∀ᶠ v : Stage 𝔅 in stages.1, ((K.tw 0 t).wide (v.sec a)).Small F _ _ := eventually_stages <| .of_forall fun i =>
    have ⟨s, k⟩ := (d.tw 0 t).exists (η_pos i).le; s.eventually_generic_beats.mono fun x g => k.small_stage (v := ⟨i, x⟩) g b a
  filter_upwards [e, ((K.conv a).tensor _ (𝟙 F)).eventually_le_const (lt_sub_comm.1 l)] with v b e r (x : |r - t| ≤ _)
  have := h_le_near (((d.tw 0 t).wide _).tw 0 (r - t)) (b.tw 0 1 (by simpa using x.trans (η_le i))) (abs_sub_comm r t ▸ x)
  simp [tw_wide] at this; exact this.trans (le_sub_iff_add_le.1 e)

end

theorem exists_widens (n i : ℕ) {a : ℝ≥0} (p : 0 < a) : ∃ b, ∃ M ≠ 1, ∀ {𝔅 : Bundles σ} [𝔅.Perfect] {N : Theory 𝔅}, Divisible 𝔅 → N.Dim n →
    ∃ N', Widens (η i) M b N N' ∧ N'.Dim n ∧ ∀ {K s C}, K.Dim n → 0 ≤ s → Bounds N K s C → ∃ C', Bounds N' (K.D a) (s + η i) C' := by
  have q := η_pos i
  obtain ⟨L, l, u⟩ := exists_between (Real.one_lt_exp_iff.2 (by positivity : 0 < a * η i))
  obtain ⟨b, o⟩ := exists_onto n l
  refine ⟨b, ⟨_, Real.exp_nonneg (a * η i)⟩, fun e => (l.trans u).ne' (congrArg Subtype.val e), fun {𝔅 _ N} Q d => ?_⟩
  have (v : Stage 𝔅) : ∃ (M : ℝ≥0) (s : Sec 𝔅 (η i) M), (L ≤ M → Onto s N b) ∧ (i ≤ v.1 → M = shape a v.1 ^ 2 ^ (v.1 - i) ∧
      ∀ (K : Theory 𝔅) F, (K.cut s).h F ≤ (K.cut ((v.sec a).pow (2 ^ (v.1 - i)))).h F) := by
    by_cases h : i ≤ v.1; swap; exact ⟨1, (d.exists q.le).choose, fun h => (l.not_ge h).elim, by simp [h]⟩
    rw [← pow_mul_η h] at q ⊢
    let t := (v.sec a).pow (2 ^ (v.1 - i))
    by_cases h : L ≤ ↑(shape a v.1 ^ 2 ^ (v.1 - i)); swap; exact ⟨_, t, (h · |>.elim), fun _ => ⟨rfl, fun _ _ => le_rfl⟩⟩
    obtain ⟨s, o⟩ := o Q d q.le t h
    obtain ⟨x, y, z⟩ := (s.eventually_generic_beats.and t.eventually_generic_beats).exists
    exact ⟨_, x.corner _ _ t.ratio, fun _ Z F m p h => ((y _ _ _).corank ..).trans (o Z F m p h), fun _ => ⟨rfl, (z _ _ _).cut⟩⟩
  choose M s x y using this
  have late := (tendsto_stages (𝔅 := 𝔅)).eventually_ge_atTop i
  have r : Tendsto (fun v => (M v : ℝ)) stages.1 (𝓝 _) := ((tendsto_ratio a i).comp tendsto_stages).congr' (late.mono fun v h => by simp [(y v h).1])
  obtain ⟨N', t⟩ := Theory.exists_limit stages (fun v => (N.cut (s v)).tw (-1) 0) fun F =>
    ⟨(Real.exp (a * η i) + 1) * N.h F + (N.tw (-1) (η i)).h F, (r.eventually_le_const (lt_add_one _)).mono fun v h => by
      have := N.nonneg (𝟙 F)
      grw [← h]; simpa using ((N.tri_cut (s v)).trd.tw (-1) 0).ρ_le (𝟙 F)⟩
  refine ⟨N', ⟨_, stages, M, s, NNReal.tendsto_coe.1 r, (r.eventually_const_le u).mono x, t⟩,
    fun _ _ h => (d _ _ h).imp fun _ z => ⟨nil_limit (fun _ => (z.1.cut _).tw ..) t, z.2⟩, fun {K w C} d z B => ⟨(η i * Real.exp a * C).toNNReal, fun F m h => ?_⟩⟩
  have : 0 ≤ m := (nonneg ..).trans (h 0 ⟨le_rfl, by positivity⟩)
  rw [Real.coe_toNNReal _ (by positivity)]
  refine ge_of_tendsto (x := 𝓝[>] m) ((tendsto_id.const_mul _).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun m' (e : m < m') => le_of_tendsto (t _) ?_)
  filter_upwards [late, eventually_wide d fun t u => (h t u).trans_lt e] with v l h
  have := this.trans e.le
  have c := η_pos v.1
  have k := pow_mul_η l
  grw [← tw_cut, ← Theory.h, (y v l).2, h_cut_pow _ _ (one_le_shape ..) (m := η v.1 * (C * m')) (by positivity), shape_pow_le a (k.trans_le (η_le i)), ← k]
  · apply le_of_eq; dsimp only [id]; ring
  intro j u
  have u : (j + 1 : ℕ) * η v.1 ≤ η i := by rw [← k]; gcongr; exact u
  have : ((N.wide (v.sec a)).tw 0 ((j + 1 : ℕ) * η v.1)).h F ≤ _ := (B.wide _ c).tensor _ F m' fun t x => by
    rw [← twist, ← tw, tw_tw]; exact h _ ⟨by have := x.1; positivity, by linarith [x.2]⟩
  rw [← tw_wide, Theory.h, wide_ρ _ _ c, div_le_iff₀' c] at this
  simpa [add_mul] using this

theorem exists_wide {I : Type} {l : Filter I} {𝔅 : I → Bundles σ} [∀ i, (𝔅 i).Perfect] {K : ∀ i, Theory (𝔅 i)} {W : Window σ} {r} {S : ∀ i, Sides (𝔅 i) r}
    (Q : ∀ i, Divisible (𝔅 i)) (d : ∀ i, (K i).Dim n) (k : ℕ) : ∀ γ : List ℝ≥0, (∀ a ∈ γ, 0 < a) → ∃ N : ∀ i, Theory (𝔅 i),
      (∀ i, (N i).Dim n) ∧ (∀ i, ∃ C, Bounds (N i) ((K i).IteratedDerivative γ) (γ.length * η k) C) ∧ (Unique l N W S → Unique l K W S)
  | [], _ => ⟨K, d, fun _ => ⟨1, by simp [Bounds]⟩, id⟩
  | a :: γ, h => by
    rw [List.forall_mem_cons] at h
    obtain ⟨N, x, y, z⟩ := exists_wide (l := l) (S := S) Q d k γ h.2
    obtain ⟨b, M, o, e⟩ := exists_widens (σ := σ) n k h.1
    choose N' u using fun i => e (Q i) (x i)
    have := η_pos k
    exact ⟨N', (u · |>.2.1), fun i => by simpa [add_mul] using (u i).2.2 ((d i).dim_iteratedDerivative γ) (by positivity) (y i).choose_spec, fun U => z (U.widens (u · |>.1) x this o)⟩

end SteinbergForms.Canonical.Langton
