import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Conversion.CellDataExistence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Degrees.LargeScale

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Degrees

open GaussianFoundations QuaternionForms Filter Topology Set Compare Robustness.Link
open GaussianFoundations.Laurent hiding reach
open Grand.Variety (ev)
open Transport (fixed ground)
open Covers (Cvx)
open Robustness.Exact (plan)

variable {P κ : Type} [Grand.Limit.Divisors P] {d D N K : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {H' : (convex (P × ℝ)).Convex} {w q u E e p v o : Deg H} {θ θ' R : ℝ} {f Y : X.F}

noncomputable abbrev seated (l : Deg H × X.F) : Deg H × X.F := (l.1, ev (ev (ev (ev l.2))))

theorem hasFraction {l : Deg H × X.F} {σ τ} (r : Covers.IsRatio p θ l.1 e (ground X.self (ev l.2)) σ τ) (le : θ ≤ θ') (large : Cvx (v - θ • p)) : HasFraction taken θ' v (seated l) := by
  obtain ⟨z, mem, unit⟩ := X.self.exists_central (large.add (.of r.narrow))
  obtain ⟨γ, back⟩ := QuaternionForms.exists_move_eq TestsBoundedBy.even l.2
  obtain ⟨S, -, count, fix⟩ := Nominal.lies (l.2, γ⁻¹ • σ, γ⁻¹ • τ)
  have on : Lies S l.2 ∧ Lies S (γ⁻¹ • σ) ∧ Lies S (γ⁻¹ • τ) := ⟨⟨S, le_rfl, count, fun g k => congr($(fix g k).1)⟩, ⟨S, le_rfl, count, fun g k => congr($(fix g k).2.1)⟩,
    S, le_rfl, count, fun g k => congr($(fix g k).2.2)⟩
  have step {S} {g : 𝔖} {T} (count : Set.Countable S) (on : Lies S l.2) (sub : g '' S ⊆ T) : ∃ k : 𝔖, k • l.2 = ev (g • l.2) ∧ k '' S ⊆ TestsBoundedBy.even '' T := by
    obtain ⟨k, same⟩ := Site.exists_extend (count.image g) TestsBoundedBy.even.injective.injOn
    exact ⟨k * g, (mul_smul ..).trans (move_eq _ (on.image g) same).symm, image_subset_iff.2 fun s m => ⟨_, sub ⟨s, m, rfl⟩, (same _ ⟨s, m, rfl⟩).symm⟩⟩
  obtain ⟨_, e₁, s₁⟩ := step (g := 1) count on.1 (subset_univ _)
  obtain ⟨_, e₂, s₂⟩ := step count on.1 (s₁.trans_eq image_univ)
  obtain ⟨_, e₃, s₃⟩ := step count on.1 s₂
  obtain ⟨g, e₄, s₄⟩ := step count on.1 s₃
  rw [e₃, e₂, e₁, one_smul] at e₄
  have fn (g : 𝔖) s : X.self.fn (g • s) = g • X.self.fn s := (UltraPower.smul_mk ..).symm
  refine ⟨g • γ⁻¹ • σ * z, g • γ⁻¹ • τ * z, ⟨lies_times ((on.2.1.image g).mono s₄) (scalar_lies z _), lies_times ((on.2.2.image g).mono s₄) (scalar_lies z _)⟩, ?_, ?_, ?_, ?_⟩ <;> simp only [← mul_smul]
  · exact X.self.sec_le (le_of_eq (by push_cast; abel)) (X.self.all.mul (X.self.hasSwaps.copy _ r.den) mem)
  · exact X.self.sec_le (le_of_eq (by push_cast; abel)) (X.self.all.mul (X.self.hasSwaps.copy _ r.num) mem)
  · refine le_trans ?_ (OpField.rank_mul_le_left _ (X.self.fn unit.unit⁻¹.1))
    rw [← map_mul, mul_assoc, unit.mul_val_inv, mul_one, fn, Laurent.rank_smul]; linarith only [r.rank, le]
  rw [← e₄, ← inv_smul_smul γ l.2, ← back, ← mul_smul, show ∀ (g : 𝔖) f, ground X.self (g • f) = g • ground X.self f from
    map_smul ((UltraPower.diag _).comp ((UltraPower.diag _).comp X.self.change.hom))]
  grw [map_mul, map_mul, ← mul_assoc, ← sub_mul, OpField.rank_mul_le_left, fn, fn, ← smul_mul', ← smul_sub, Laurent.rank_smul, ← le]; exact r.near

variable (d) in
theorem frequently_whole : ∃ᶠ D : ℕ in atTop, ∀ t ∈ (plan (d + 1)).steps, (⌊t * D⌋₊ / D : ℝ) = t := by
  choose! r e using (plan (d + 1)).rational
  refine frequently_atTop.2 fun n => ⟨(n + 1) * ∏ t ∈ (plan (d + 1)).steps, (r t).den, n.le_succ.trans (Nat.le_mul_of_pos_right _ (by positivity)), fun t m => ?_⟩
  rw [div_eq_iff (by positivity)]
  obtain ⟨k, dvd⟩ := (Finset.dvd_prod_of_mem (r · |>.den) m).mul_left (n + 1)
  obtain ⟨a, num⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 (Rat.cast_nonneg.1 (((plan _).steps_mem t m).1.le.trans (e t m).ge)))
  rw [dvd, show t * ((r t).den * k : ℕ) = (a * k : ℕ) by nth_rw 1 [← e t m]; rw [Rat.cast_def, num]; push_cast; field_simp, Nat.floor_natCast]

theorem monomials_pow (m : Y ∈ monomials X ↑((D : ℝ)⁻¹ • E)) (pos : 0 ≤ u.1) (n : ℕ) : Y ^ n ∈ monomials X ↑((n / D : ℝ) • (u + E)) := by
  refine ⟨fun g => by rw [smul_pow', m.1], fun Z => ?_⟩
  rw [show fixed Z (Y ^ n) = fixed Z Y ^ n from funext fun _ => by simp [fixed], smul_add]
  suffices fixed Z Y ^ n ∈ Z.all.sec ((n / D : ℝ) • E.1) from Z.sec_le (le_add_of_nonneg_left (smul_nonneg (by positivity) pos)) this
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_div, zero_smul]; exact Z.all.one le_rfl
  | succ n ih => rw [pow_succ]; exact Z.sec_le (le_of_eq (by push_cast; module)) (Z.all.mul ih (m.2 Z))

open Classical in
variable (d N K) in
noncomputable def coords : Finset (ℝ × ℝ × ℝ) := letI T := insert 0 (plan (d + 1)).steps
  (Finset.Iic (K + Values.margin d + 3) ×ˢ Finset.Icc (0 : ℤ) (N * N) ×ˢ T ×ˢ T ×ˢ {0, 1}).image fun (n, x, t, s, ε) => (n + x / N + t + 2, ε, n + x / N + t + 2 + s)

theorem coords_box {μ : ℝ} {L : ℕ} (z : 0 ≤ μ) (l : (K + Values.margin d + 3 : ℕ) + N + 4 + μ ≤ L) : ∀ x ∈ coords d N K, x.1 ∈ Icc (2 : ℝ) L ∧ x.2.1 ∈ Icc 0 1 ∧ x.2.2 ∈ Icc 2 (L - μ) := by
  have unit : ∀ t ∈ insert 0 (plan (d + 1)).steps, t ∈ Icc 0 1 :=
    (Finset.forall_mem_insert ..).2 ⟨by simp, fun t m => ⟨((plan _).steps_mem t m).1.le, by linarith only [((plan _).steps_mem t m).2, (plan (d + 1)).le]⟩⟩
  refine Finset.forall_mem_image.2 fun ⟨n, x, t, s, ε⟩ m => ?_
  simp only [Finset.mem_product, Finset.mem_Iic, Finset.mem_Icc] at m
  obtain ⟨a, ⟨b, c⟩, i, j, k⟩ := m
  replace a := (Nat.cast_le (α := ℝ)).2 a
  have low : (0 : ℝ) ≤ x / N := by positivity
  have high : (x / N : ℝ) ≤ N := div_le_of_le_mul₀ N.cast_nonneg N.cast_nonneg (mod_cast c)
  obtain ⟨⟨_, _⟩, _, _⟩ := And.intro (unit t i) (unit s j)
  have := n.cast_nonneg (α := ℝ)
  refine ⟨⟨?_, ?_⟩, by obtain rfl | rfl := (by simpa using k : ε = 0 ∨ ε = 1) <;> simp, ?_, ?_⟩ <;> dsimp only <;> linarith

variable {V δ} (S : Shape X H' V δ) (m : Middle H H')

theorem Shape.grid {a : κ → Deg H × X.F} (z B) (eq : m.μ S.k = w + E + u ∧ m.μ S.e = u + E ∧ m.μ S.q = q ∧ m.μ S.Z = R⁻¹ • E) (large : 1 ≤ R) (pos : 0 ≤ u.1)
    (free : u ∉ Submodule.span ℝ {E, w, q} ∧ E ∉ Submodule.span ℝ {u, w, q}) (flat : ∀ k, Cvx (a k).1 ∧ (a k).1 ∈ Submodule.span ℝ {w, q})
    (whole : ∀ t ∈ (plan (d + 1)).steps, (⌊t * D⌋₊ / D : ℝ) = t) (mem : Y ∈ monomials X ↑((D : ℝ)⁻¹ • E)) : letI y (t : ℝ) := Y ^ ⌊t * D⌋₊
    (∀ t ∈ (plan (d + 1)).steps, y t ∈ monomials X (m.μ (t • S.e))) ∧ Grid (S.order m N K z B (range a) y) (coords d N K) w q u E R D Y (seated <| a ·) := by
  have step t : m.μ (t • S.e) = (t : ℝ) • (u + E) := by rw [map_smul, eq.2.1]
  have units : ∀ x ∈ (fun t : ℝ => (m.μ (t • S.e), Y ^ ⌊t * D⌋₊)) '' (plan (d + 1)).steps, ∃ n : ℕ, x = ((n / D : ℝ) • (u + E), Y ^ n) :=
    forall_mem_image.2 fun t i => ⟨⌊t * D⌋₊, by rw [whole t i, step]⟩
  refine ⟨fun t i => by simpa only [step, whole t i] using monomials_pow mem pos ⌊t * D⌋₊, ⟨eq.1, eq.2.2.2, large⟩, (flat · |>.1), free, Finset.forall_mem_image.2 fun ⟨n, x, t, v⟩ k => ?_, units, ?_⟩
  · simp only [Finset.mem_product] at k
    obtain ⟨s, i, ε, j, e⟩ : ∃ s ∈ insert 0 (plan (d + 1)).steps, ∃ ε ∈ ({0, 1} : Finset ℝ), m.μ v = ε • q + s • (u + E) := by
      have := k.2.2.2
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at this
      obtain (rfl | rfl) | ⟨s, i, rfl⟩ := this
      exacts [⟨0, by simp, 0, by simp⟩, ⟨0, by simp, 1, by simp [eq]⟩, ⟨s, Finset.mem_insert_of_mem i, 0, by simp, by rw [step]; module⟩]
    exact ⟨_, Finset.mem_image.2 ⟨(n, x, t, s, ε), by simp only [Finset.mem_product]; exact ⟨k.1, k.2.1, k.2.2.1, i, j⟩, rfl⟩, by dsimp only; rw [map_add, map_smul, eq.1, e]; module⟩
  rintro _ ⟨_, ⟨l, rfl⟩, v, k, c, on, rfl⟩
  obtain ⟨n, rfl⟩ := k.elim (fun e => ⟨0, by simp [e]⟩) (units v)
  exact ⟨l, n, c, on, (flat l).2, rfl⟩

theorem two_le_stretch (d) : 2 ≤ stretch d := two_le_fineRange.trans (le_mul_of_one_le_left (zero_le_two.trans two_le_fineRange) one_le_ratioOf)

theorem Shape.order_p (z B 𝓛 y) : (S.order m N K z B 𝓛 y).p = (stretch d)⁻¹ • (S.order m N K z B 𝓛 y).k := map_smul ..

end FormsAsCovers.Summit.Robustness.Degrees
