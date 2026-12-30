import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.SmithProperty
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.TorusTranslation
import Gln.GaussianModel.SteinbergForms.HodgeMetric.TateLimit.Main

noncomputable section
namespace SteinbergForms.Cover
open GaussianFoundations GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling Levels
open SteinbergRankThree (Bop)
open Filling.Divisor (poles volume)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)]
  {Γ : Type} [Group Γ] {T : Y.Toric Γ} {Θ : ℕ → ℝ} {ε p q : ℝ}

theorem fast_lt (C : ℕ → ℝ) : ∀ᶠ Θ in fast 𝒰, ∀ ε > 0, ∀ᶠ i in 𝒰, C i < ε * Θ i := by
  filter_upwards [fast_pos, eventually_countable_forall.2 fun N : ℕ =>
    eventually_fast fun i => (tendsto_id.const_mul_atTop (Nat.one_div_pos_of_nat (n := N))).eventually_gt_atTop (C i)] with Θ p h ε e
  obtain ⟨N, l⟩ := exists_nat_one_div_lt e
  exact (h N).mono fun i h => h.trans (mul_lt_mul_of_pos_right l (p i))

namespace Frac
variable {x y : Frac Y 𝒰} {D E : Filling.Divisor n}

theorem exists_narrow (v : ℕ → Y.Vertex) [∀ i, (v i).Good] (m : x ∈ S Y 𝒰 D) (h : E.Ample) (e : 0 < ε) (pos : ∀ i, 0 < Θ i) :
    ∃ c ∈ exact Y 𝒰 E, x * c ∈ exact Y 𝒰 (D + E) ∧ Deep v 0 c ∧ 1 - ε ≤ count v Θ c := by
  replace e := mul_pos (half_pos e) h.volume_pos
  obtain ⟨δ, d, l⟩ := (((Divisor.continuous_volume (-E) E).tendsto 0).eventually_const_lt (sub_lt_self _ e)).exists_gt
  obtain ⟨_, ⟨c, mc, rfl⟩, u, f⟩ := m _ (h.smul d)
  choose b mb i r using fun i => Levels.exists_normal (v i) (mc i) (δ • -E + E) e (pos i)
  obtain ⟨a, ea⟩ := exists_coe mb
  simp only [← ea, (v _).rank_eq Y.gauss (mc _), show δ • E + (δ • -E + E) = E by module] at mb i r
  have := le_of_tendsto_of_tendsto' (((tendsto_rank 𝒰 c).const_mul (volume (δ • -E + E))).sub_const (ε / 2 * volume E))
    ((tendsto_count_mul 𝒰 v Θ c a).const_mul (volume E)) r
  refine ⟨of 𝒰 c * of 𝒰 a, mul_exact ⟨c, mc, rfl⟩ ⟨a, mb, rfl⟩, by rw [← mul_assoc]; exact mul_exact f ⟨a, mb, rfl⟩,
    by rw [← map_mul]; exact .of_lattice (.of_forall (by simpa using i)), ?_⟩
  rw [norm_unit u] at this; rw [zero_smul, zero_add] at l; nlinarith [h.volume_pos]

theorem count_le {v w : ℕ → Y.Vertex} {s t α β : ℕ → ℝ} (m : x ∈ exact Y 𝒰 D) (h : ∀ i, level (v i) E 0 ≤ level (w i) E (-α i))
    (k : ∀ i, level (w i) (D + E) 0 ≤ level (v i) (D + E) (-β i)) (l : ∀ i, s i + α i + β i < t i) : volume E * count v s x ≤ volume (D + E) * count w t x := by
  obtain ⟨a, m, rfl⟩ := m
  exact le_of_tendsto_of_tendsto' ((tendsto_count ..).const_mul _) ((tendsto_count ..).const_mul _) fun i => share_le _ _ (m i) (h i) (k i) (l i)

variable (T) in
theorem form_above {Ψ} (pos : ∀ i, 0 < Θ i) (m : x ∈ S Y 𝒰 (poles n Ψ)) (int : x ∈ above 𝒰 (fun _ => Y.gauss) Θ 0) (k) :
    x ∈ above 𝒰 (toward T k <| Θ ·) Θ (-Ψ k) := fun r l => le_of_forall_pos_le_add fun ε e => by
  have up (w i) : level Y.gauss (poles n w) 0 ≤ level (toward T k (Θ i)) (poles n w) (-(w k * Θ i)) := by simpa [level] using gauss_le T k (pos i).le _
  have down (w i) : level (toward T k (Θ i)) (poles n w) 0 ≤ level Y.gauss (poles n w) (-0) := by
    simpa [level, ValuedField.twist_le_iff] using toward_le T k (pos i).le (poles n w)
  obtain ⟨σ, p, eq⟩ : ∃ σ > 0, Ψ k = -r - 5 * σ := ⟨(-Ψ k - r) / 5, by linarith, by ring⟩
  have h : (poles n (both σ)).Ample := by simpa [Divisor.Ample]
  obtain ⟨w, p', l, vol⟩ := ((eventually_lt_nhds p).and (((Divisor.continuous_volume (poles n 1) (poles n (both σ))).tendsto 0).eventually_lt_const
    (lt_add_of_pos_right _ (mul_pos (half_pos e) h.volume_pos)))).exists_gt
  rw [← poles_both, zero_smul, zero_add] at vol
  obtain ⟨c, mc, f, d, u⟩ := exists_narrow (fun _ => Y.gauss) (E := poles n (both w)) m (by simpa [Divisor.Ample]) (half_pos e) fun i => mul_pos (half_pos p) (pos i)
  have a := count_le (β := fun _ => 0) (s := (σ / 2 * Θ ·)) (t := (2 * σ * Θ ·)) mc (up (both σ)) (by rw [← map_add]; exact down _)
    fun i => by dsimp [both]; nlinarith [pos i]
  have b := count_le (β := ((Ψ + both w + both σ) k * Θ ·)) (s := ((r + 2 * σ) * Θ ·)) (t := (-σ * Θ ·)) f (down (both σ)) (by rw [← map_add, ← map_add]; exact up _)
    fun i => by dsimp [both]; rw [eq]; nlinarith [pos i]
  replace b := nonpos_of_mul_nonpos_right (b.trans (mul_nonpos_of_nonneg_of_nonpos (Divisor.volume_nonneg _) (mul_above (r := 0) int (d.above pos) (by simp) _ (by simpa))))
    h.volume_pos
  have le := (count_le_norm (toward T k <| Θ ·) (2 * σ * Θ ·) c).trans c.norm_le_one
  replace a := a.trans (mul_le_mul_of_nonneg_right vol.le (count_nonneg ..))
  have : 1 - ε ≤ count (toward T k <| Θ ·) (2 * σ * Θ ·) c := le_of_mul_le_mul_left (by nlinarith [mul_pos e h.volume_pos, h.volume_pos]) h.volume_pos
  linarith [le_count_mul (toward T k <| Θ ·) x c (r * Θ ·) (2 * σ * Θ ·) ((r + 2 * σ) * Θ ·)]

theorem exists_numerator (v : ℕ → Y.Vertex) [∀ i, (v i).Good] (pos : ∀ i, 0 < Θ i) (h : x ∉ above 𝒰 v Θ p) :
    ∃ c ∈ above 𝒰 v Θ 0, ∃ f, x * c = of 𝒰 f ∧ ∃ r < p, 0 < count v (r * Θ ·) (of 𝒰 f) := by
  obtain ⟨ε, e, bd, z⟩ := exists_null 𝒰
  obtain ⟨c, f, eq, d, u⟩ := exists_normal v x fun i => mul_pos (e i) (pos i)
  refine ⟨_, d.above pos, f, eq, ?_⟩
  contrapose! h
  exact above_of_mul (eq ▸ h) fun δ p => (sub_le_self _ p.le).trans <| u.trans <| count_mono _ _ <|
    ((tendsto_ultrafilterLimitMean 𝒰 ε bd).eventually_le_const (z.trans_lt p)).mono fun i l => mul_le_mul_of_nonneg_right l (pos i).le

theorem prime (E : T.Ergodic) {b : ℕ → _} {r : ℕ → _} (pos : ∀ i, 0 < Θ i) (h : x ∉ above 𝒰 (fun i => T.vertex (b i) (r i)) Θ p)
    (k : y ∉ above 𝒰 (fun i => T.vertex (b i) (r i)) Θ q) : ∃ u ∈ shifts E, ∀ g g' : Laurent.Sym, g • x ⫫ g' • move T (fun _ => (u, 1)) y →
      g • x * g' • move T (fun _ => (u, 1)) y ∉ above 𝒰 (fun i => T.vertex (b i) (r i)) Θ (p + q) := by
  obtain ⟨c, mc, f, ef, s, ls, hf⟩ := exists_numerator _ pos h
  obtain ⟨d, md, a, ea, t, lt, ha⟩ := exists_numerator _ pos k
  obtain ⟨t', l, lt⟩ := exists_between lt
  replace l (i) := mul_lt_mul_of_pos_right l (pos i)
  obtain ⟨u, mem, mix⟩ := exists_shift E (half_pos (mul_pos hf ha)) b r a (fun p => ((f p.1).1 p.2).count (s * Θ p.1)) (fun i c => c.count (t' * Θ i))
    (fun _ => Flags.count_mem ..) (fun _ _ => Flags.count_mem ..) l (fun i c => ValuedField.le_mul_rk_lead _ (l i).le) (fun i => Flags.le_length _ _ (l i).le)
    (tendsto_count 𝒰 (fun i => T.vertex (b i) (r i)) (t * Θ ·) a)
  refine ⟨u, mem, fun g g' ap m => ?_⟩
  obtain ⟨π, fix, ap⟩ := ap.exists_copy (g • c, g • f)
  obtain ⟨ap₁, ap⟩ := prod_apart.1 ap
  obtain ⟨ρ, fix', S, o, o'⟩ := ap.symm.exists_copy (g' • fun i => moveRing T (u, 1) (a i))
  have := mul_above (r := p + q) (mul_above (r := p + q) m (smul_above π (smul_above g mc pos) pos))
    (smul_above ρ (smul_above g' (move_above T (fun _ => (u, 1)) md pos fun _ => one_mul _) pos) pos) (by simp) (s + t') (by linarith)
  have e₁ : g • x * π • g • c = of 𝒰 (π • g • f) := by rw [← smul_of, ← smul_of, ← ef, smul_mul', smul_mul', fix]
  have e₂ : g' • move T (fun _ => (u, 1)) y * ρ • g' • move T (fun _ => (u, 1)) d = of 𝒰 (ρ • g' • fun i => moveRing T (u, 1) (a i)) := by
    rw [← smul_of, ← smul_of, ← move_of T fun _ => (u, 1), ← ea, map_mul, smul_mul', smul_mul', fix']
  rw [(MeanField.commute ap₁.symm).right_comm, mul_assoc, e₁, e₂, ← map_mul] at this
  have pos := mul_pos hf ha
  simp only [count, on_of, Rand.of_apply, Rand.count_mk] at this mix pos
  refine not_lt.2 (mix.trans (le_trans (Weight.mono _ fun ⟨i, z⟩ => ?_) this)) (by linarith)
  simpa [add_mul] using Flags.le_count_mul (on_of_lies (o'.apply i) z) (on_of_lies (o.apply i) z) (s * Θ i) (t' * Θ i)

theorem exists_denom_all {J : Type} [Countable J] (x : J → Frac Y 𝒰) : ∃ (w : ℕ → Width) (c : ℕ → Y.ring) (f : J → ℕ → Y.ring), 0 ≤ w ∧ IsUnit (of 𝒰 c) ∧
    (∀ i, (c i).1 ∈ Y.forms (poles n (w i)) ∧ ∀ j, (f j i).1 ∈ Y.forms (poles n (w i))) ∧ ∀ j, x j * of 𝒰 c = of 𝒰 (f j) := by
  classical
  have (s : Finset J) : ∃ (w : ℕ → Width) (c : ℕ → Y.ring) (f : J → ℕ → Y.ring), 0 ≤ w ∧ IsUnit (of 𝒰 c) ∧
      (∀ i, (c i).1 ∈ Y.forms (poles n (w i)) ∧ ∀ j, (f j i).1 ∈ Y.forms (poles n (w i))) ∧ ∀ j ∈ s, x j * of 𝒰 c = of 𝒰 (f j) := by
    obtain ⟨c, unit, h⟩ := exists_denoms s x
    choose! f e using h
    choose D nn m using fun i => Y.exists_divisor fun j : Option s => (j.elim c (f ·) i).2
    obtain ⟨u, k, w⟩ := exists_units Y 𝒰 (D := fun i => poles n (Divisor.deg (D i)) - D i) (by simp)
    refine ⟨_, c * u, fun j => if j ∈ s then f j * u else 0, fun i => Divisor.deg_nonneg (nn i), by simpa using unit.mul w,
      fun i => ⟨Y.mul_mem' (m i none) (k i), fun j => ?_⟩, by simp +contextual [← mul_assoc, e]⟩
    dsimp only; split; exacts [Y.mul_mem' (m i (some ⟨j, ‹_›⟩)) (k i), zero_mem _]
  obtain ⟨s, t⟩ := exists_seq_tendsto (atTop : Filter (Finset J))
  choose w c f nn u m e using fun k => this (s k)
  obtain ⟨κ, a, b, h⟩ := ((diag_of (𝒰 := 𝒰) c).and ((diag_norm (of 𝒰 <| c ·)).and (eventually_countable_forall.2 fun j => (diag_of (f · j)).and
    ((diag_const_mul (x j) (of 𝒰 <| c ·)).and (diag_congr ((t.eventually_ge_atTop {j}).mono fun k l => e k j (by simpa using l))))))).exists
  exact ⟨fun i => w (κ i) i, fun i => c (κ i) i, fun j i => f (κ i) j i, fun i => nn _ i, a ▸ isUnit_iff_norm.2 (ge_of_tendsto' b fun _ => isUnit_iff_norm.1 (u _)),
    fun i => m _ i, fun j => by rw [← a, ← (h j).2.1, (h j).2.2, (h j).1]⟩

theorem fixed_above (v : ℕ → Y.Vertex) [∀ i, (v i).Good] (x : Frac Y 𝒰) : ∀ᶠ Θ in fast 𝒰, x ∈ above 𝒰 v Θ 0 := by
  obtain ⟨c, f, e, -, u⟩ := exists_normal v x fun _ => one_pos
  choose s h using fun i => (v i).exists_ae_le (f i).2.choose_spec
  filter_upwards [fast_lt (-s ·), fast_lt fun _ => 1] with Θ a b
  exact above_of_mul (e ▸ fun r l => ((Deep.of_lattice (.of_forall h)).count_eq ((a _ (neg_pos.2 l)).mono fun _ _ => by linarith)).le)
    fun ε p => (sub_le_self _ p.le).trans (u.trans (count_mono _ _ ((b ε p).mono fun _ => le_of_lt)))

theorem exists_moved (F : T.Flags) {J : Type} [Countable J] (x : J → Frac Y 𝒰) : ∀ᶠ Θ in fast 𝒰, ∃ b : ℕ → _,
    (∀ {Ψ a}, a ∈ S Y 𝒰 (poles n Ψ) → move T (1, b ·) a ∈ S Y 𝒰 (poles n Ψ)) ∧
      ∀ j (r : ℕ → Fin 2 → Fin n → ℝ), (∀ i k l, r i k l ∈ Set.Icc 0 (Θ i)) → move T (1, b ·) (x j) ∈ above 𝒰 (fun i => T.vertex 1 (r i)) Θ 0 := by
  obtain ⟨w, c, f, nn, u, m, eq⟩ := exists_denom_all x
  obtain ⟨ε, e, bd, z⟩ := exists_null 𝒰
  have null := z ▸ tendsto_ultrafilterLimitMean 𝒰 ε bd
  choose h walls small bound using fun i => exists_flag T F (nn i) (m i).1 (e i)
  choose s bound using fun j i => bound i _ ((m i).2 j)
  filter_upwards [fast_ge, eventually_fast small, eventually_countable_forall.2 fun j => fast_lt (-s j ·)] with Θ one small big
  refine ⟨fun i => h i (Θ i), fun m => move_S T m fun i => walls i _ _, fun j r mem => above_of_mul (y := move T (fun i => (1, h i (Θ i))) (of 𝒰 c)) (fun p l => ?_) fun δ d => ?_⟩
  · rw [← map_mul, eq, move_of]
    exact (count_mono (t := s j) _ _ ((big j _ (neg_pos.2 l)).mono fun _ _ => by linarith)).trans
      (le_of_tendsto' (tendsto_count ..) fun i => bound j i _ (one i) _ (mem i))
  rw [move_of]
  refine le_trans (by simp [norm_unit u, d.le]) ((le_of_tendsto_of_tendsto ((tendsto_rank 𝒰 c).sub null) (tendsto_count 𝒰 _ (fun i => ε i * Θ i) _)
    (small.mono fun i k => by exact k _ (mem i))).trans (count_mono _ _ ((null.eventually_le_const d).mono fun i l => by nlinarith [one i])))

end Frac

open Frac in
theorem Mapped.hasLimits {G : DimGroup} {P : Type} [MulAction G P] {V : Variety K G P} [V.Generating] {v : V.Var} (φ : Mapped T v) {𝒜} (h : v.IsForms 𝒰 𝒜)
    (E : T.Ergodic) (F : T.Flags) : (φ.host h E).HasLimits := fun Z c => by
  have := c.to_subtype
  obtain ⟨Θ, pos, smith, int, b, form, moved⟩ := (fast_pos.and ((smith_all 𝒰 T c).and
    ((eventually_countable_forall.2 fun x : Z => fixed_above (fun _ => Y.gauss) x.1).and (exists_moved F fun x : Z => x.1)))).exists
  refine ⟨{
    toMove := φ.toMove h (1, b ·) form
    perm_eq := rfl
    ring_comm := by
      rintro _ ⟨u, -, rfl⟩ L
      exact (φ.mul_line h ..).symm.trans ((congrArg (φ.line h · L) (by funext; simp)).trans (φ.mul_line h ..))
    fixed := Z
    integers := { above 𝒰 (fun _ => Y.gauss) Θ 0 with one_mem' := one_above pos, mul_mem' := fun a b => mul_above (p := 0) (q := 0) (r := 0) a b }
    V := fun k s => above 𝒰 (toward T k <| Θ ·) Θ s
    mul_mem := fun a b => mul_above a b le_rfl
    smul_integers := fun g m => smul_above (v := fun _ => Y.gauss) g m pos
    shift_integers := by
      rintro _ a ⟨u, -, rfl⟩
      change a ∈ above 𝒰 (fun _ => Y.gauss) Θ 0 → move T (fun _ => (u, 1)) a ∈ above 𝒰 (fun _ => Y.gauss) Θ 0
      rw [← T.vertex_zero]; exact fun m => move_above T _ m pos fun _ => one_mul _
    fixed_mem := fun {a} m => ⟨int ⟨a, m⟩, show move T (1, b ·) a ∈ above 𝒰 (fun _ => Y.gauss) Θ 0 from
      T.vertex_zero ▸ moved ⟨a, m⟩ (fun _ => 0) fun i _ _ => ⟨le_rfl, (pos i).le⟩,
      fun k => moved ⟨a, m⟩ _ fun i _ _ => by simp only [Pi.single_apply, ite_apply]; split_ifs <;> simp [(pos i).le]⟩
    form_mem := form_above T pos
    prime := fun a b => have ⟨u, m, k⟩ := prime E (b := fun _ => 1) pos a b; ⟨_, ⟨u, m, rfl⟩, k⟩
    smith := fun j _ _ _ _ _ _ _ a b => smith j a b }, le_rfl⟩

end SteinbergForms.Cover
