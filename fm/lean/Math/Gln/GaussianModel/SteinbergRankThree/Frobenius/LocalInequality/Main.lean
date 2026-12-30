import Gln.GaussianModel.SteinbergRankThree.Frobenius.LocalInequality.Sequences
import Gln.GaussianModel.SteinbergRankThree.Frobenius.LocalInequality.MaximumPrinciple

namespace SteinbergRankThree.Frobenius.CalculusWithRadius
open Filter Topology Unif

variable {p : ℕ} [Fact p.Prime] {ϖ : Unif p} {M : Type} [CommMonoid M] [MulDistribMulAction ϖ.group M]
  {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [PartialOrder C] [IsOrderedAddMonoid C] [IsOrderedModule ℝ C] {H : C} {𝒦 : CalculusWithRadius ϖ M H}
  {u : Steps} {x f : ϖ.group → ℕ → Diff M} {t : ℝ}

noncomputable def OperatorUHom {A : Type} [AddCommGroup A] : (ϖ.group → A) →+ ϖ.group → A := .mk' U fun _ _ => funext fun _ => Finset.sum_add_distrib

theorem U_mem (h : x ∈ 𝒦.positive u) : OperatorUHom x ∈ 𝒦.positive u := show U x ∈ _ from op_terms x ▸ op_mem h _

theorem HasClass.vertical (h : 𝒦.HasClass u ϖ.B x 0) : OperatorUHom x - p ^ 2 • x ∈ 𝒦.positive u := by
  obtain ⟨R, lists⟩ := exists_lists (ϖ := ϖ) le_rfl isOpen_B
  have eq {A : Type} [AddCommGroup A] (F : _ → A) : op (ϖ.terms + p ^ 2 • R) F = U F - p ^ 2 • F + p ^ 2 • op (1 ::ₘ R) F := by
    rw [← op_terms]; funext g; simp [op, Multiset.map_nsmul, Multiset.sum_nsmul]; abel
  have a := h.op_mem (T := ϖ.terms + p ^ 2 • R) B_le le_rfl fun w weight b => by
    obtain ⟨c, e⟩ := weight.U_sub b
    refine ⟨c + p ^ 2 * op (1 ::ₘ R) w 1, fun g => ?_⟩
    simp [eq, e, (weight.op _).eq_of_const (fun k m => by simpa using lists.fixes b 1 k m) g]; ring
  convert add_mem a (nsmul_mem ((h.op fun _ => lists.fixes).neg.mem (by simp)) (p ^ 2)) using 1
  rw [eq, smul_neg, add_neg_cancel_right]; rfl

theorem HasClass.balance (h : 𝒦.HasClass u ϖ.K f H) (j : ℕ) : ∃ b : ℕ, (p ^ (2 * j) + b) • f - b • op {ϖ.S⁻¹} f - OperatorUHom^[j] f ∈ 𝒦.positive u := by
  have inv : OperatorUHom (op {ϖ.S⁻¹} f) = p ^ 2 • f := funext fun g => by simp [OperatorUHom, U, op, mul_assoc, h.fixes g _ (B_le (n_mem _)), sq]
  have rel := HasClass.vertical (x := (p : ℤ) • op {ϖ.S⁻¹} f - f) (𝒦 := 𝒦) (u := u) <| by
    convert ((h.op (J := ϖ.B) (T := {ϖ.S⁻¹}) fun F a g k m => by simpa [op, mul_assoc] using a (g * ϖ.S⁻¹) _ m.2).zsmul p).sub (h.mono B_le)
    rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul ℝ]; simp [Graded.acts, NeZero.ne p]
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨b, m⟩ := ih
    refine ⟨(p ^ (2 * j) + b) * p ^ 3, ?_⟩
    convert add_mem (U_mem m) (nsmul_mem rel (p ^ (2 * j) + b)) using 1
    simp only [map_sub, map_nsmul, map_zsmul, inv, Function.iterate_succ_apply']; module

variable (𝒦)

theorem exists_top (ℓ : C →L[ℝ] ℝ) (upper : ∀ X, Stable ϖ.K X → 𝒦.τ X ≤ ℓ (𝒦.cls X)) : ∃ u f, ∃ t ≤ ℓ H, 𝒦.HasClass u ϖ.K f H ∧
    𝒦.HasTest u (op {ϖ.S⁻¹} f) t ∧ ∀ n > 0, ∀ x r, 𝒦.HasTest u x r → (n : ℕ) • f - x ∈ 𝒦.positive u → r ≤ n * t := by
  have bound (r) (m : (H, r) ∈ closure 𝒦.values) : r ≤ ℓ H := closure_minimal (s := 𝒦.values) (t := {x : C × ℝ | x.2 ≤ ℓ x.1})
    (fun x ⟨Z, z, s, p, a, b⟩ => b.trans (by simpa [← a, p] using upper Z z)) (isClosed_le (by fun_prop) (by fun_prop)) m
  have zero : (H, 0) ∈ closure 𝒦.values := map_mem_closure (f := (·, (0 : ℝ))) (by fun_prop) 𝒦.nef_stable fun _ ⟨X, f, t, p, e⟩ => by
    obtain rfl | p := p.eq_or_lt
    exacts [⟨1, .one, 1, one_pos, by simpa using e, by simpa using 𝒦.radius.nonneg 1⟩, ⟨X, f, t, p, e, mul_nonneg p.le (𝒦.radius.nonneg _)⟩]
  obtain ⟨t, m, max⟩ : ∃ t, IsGreatest {r | (H, r) ∈ closure 𝒦.values} t := ⟨_, (isClosed_closure.preimage (.prodMk_right H)).isGreatest_csSup ⟨0, zero⟩ ⟨_, bound⟩⟩
  obtain ⟨v, mem, lim⟩ := mem_closure_iff_seq_limit.1 m
  choose Z z s s0 cls le using mem
  let k (i : ℕ) := ⌈s i⌉₊ * (i + 1)
  have k0 (i) : (0 : ℝ) < k i := by have := s0 i; positivity
  let u : Steps := ⟨fun i => s i / k i, fun i => div_pos (s0 i) (k0 i), squeeze_zero (fun i => (div_pos (s0 i) (k0 i)).le) (fun i => by
    rw [div_le_div_iff₀ (k0 i) (by positivity), one_mul]; push_cast [k]; gcongr; exact Nat.le_ceil _) tendsto_one_div_add_atTop_nhds_zero_nat⟩
  obtain ⟨F, a, f, test, cls, lim⟩ : ∃ (F : ℕ → M) (a : ℕ → ℝ), (∀ i, Stable ϖ.K (F i)) ∧ (∀ i, a i ≤ 𝒦.τ (F i)) ∧
      Tendsto (fun i => u.s i • 𝒦.cls (F i)) atTop (𝓝 H) ∧ Tendsto (fun i => u.s i * a i) atTop (𝓝 t) :=
    ⟨fun i => Z i ^ k i, fun i => k i * ((v i).2 / s i), fun i => (z i).pow _, fun i => by dsimp only; grw [← 𝒦.radius.pow, (div_le_iff₀' (s0 i)).2 (le i)],
      lim.fst_nhds.congr fun i => by simp only [u, 𝒦.cls_pow, smul_smul, div_mul_cancel₀ _ (k0 i).ne', cls],
      lim.snd_nhds.congr fun i => by have := s0 i; have := k0 i; simp only [u]; field_simp⟩
  clear_value u
  refine ⟨u, seq ϖ F, t, bound t m, ⟨1, F, fun i => ⟨.one, f i⟩, by simpa⟩, ⟨_, a, fun i => ⟨(f i).ap fun F a g k m => ?_, ?_⟩, seq_ap F, lim⟩, ?_⟩
  · simpa [op, mul_assoc] using a (g * ϖ.S⁻¹) _ m.2
  · rw [← 𝒦.radius.frobenius]; simpa [ap] using test i
  rintro n n0 _ r ⟨X, b, x, rfl, val⟩ ⟨P, j, small, cover⟩
  have n0 : (0 : ℝ) < n := mod_cast n0
  obtain ⟨Q, q⟩ := 𝒦.exists_multiple P
  obtain ⟨R, lists⟩ := exists_lists (ϖ := ϖ) le_rfl isOpen_B
  by_contra! big
  have each : ∀ᶠ i in atTop, u.s i • (𝒦.cls (F i ^ n * (P * Q) ^ j i), (b i + R.card * (n * a i)) / (R.card + 1)) ∈ closure 𝒦.values := by
    filter_upwards [(lim.const_mul (n : ℝ)).eventually_lt val big] with i l
    have le : 𝒦.AttainsLE (X i) (F i ^ n * P ^ j i) := 𝒦.le_of_mem (by convert cover 1 i using 1; simp [seq]; abel)
    have := le (Q ^ j i) _ ((Attains.self (x i).1 (x i).2).mul_right _)
    rw [mul_assoc, ← mul_pow] at this
    exact smul_mem_values (this.glue lists (((f i).pow _).mul (q.pow _)) (le_of_mul_le_mul_left (by linarith) (u.pos i))
      (by grw [← 𝒦.radius.le_mul, ← 𝒦.radius.pow, test])) (u.pos i)
  have : ((n : ℝ) • H + (0 : ℝ) • 𝒦.cls (P * Q), (r + R.card * (n * t)) / (R.card + 1)) ∈ closure 𝒦.values := isClosed_closure.mem_of_tendsto
    ((((cls.const_smul _).add (small.smul_const _)).prodMk_nhds ((val.add ((lim.const_mul _).const_mul _)).div_const _)).congr fun i =>
      Prod.ext (by simp; module) (by simp; ring)) each
  have := @max ((n : ℝ)⁻¹ * ((r + R.card * (n * t)) / (R.card + 1))) (by simpa [n0.ne'] using smul_mem_values this (inv_pos.2 n0))
  rw [inv_mul_le_iff₀ n0, div_le_iff₀ (by positivity)] at this; linarith

theorem sum_le (ℓ : C →L[ℝ] ℝ) (upper : ∀ X, Stable ϖ.K X → 𝒦.τ X ≤ ℓ (𝒦.cls X)) {T : Fin 4 → Multiset ϖ.group}
    (hecke : ∀ (A : Type) [AddCommMonoid A] (F : ϖ.group → A), Fixes ϖ.K F →
      (∀ j, Fixes ϖ.K (op (T j) F)) ∧ op (T 0) F + U (U (op (T 2) F)) = U (op (T 1) F) + U (U (U (op (T 3) F))))
    {y : C} (fixed : ∀ k ∈ ϖ.K, 𝒦.act k y = y) (limit : y ∈ closure {ξ | ∃ X, ∃ t ≥ (0 : ℝ), ∃ c : ℝ, t • 𝒦.cls X - c • H = ξ})
    {X : Fin 4 → M} {s : Fin 4 → ℝ} (stable : ∀ j, Stable ϖ.K (X j)) (pos : ∀ j, 0 ≤ s j)
    (le : ∀ j, s j • 𝒦.cls (X j) ≤ H + (-p ^ 2 : ℝ) ^ j.1 • 𝒦.acts (T j) y) : ∑ j, s j * 𝒦.τ (X j) ≤ 4 * ℓ H := by
  obtain ⟨u, f, t, small, frame, test, max⟩ := 𝒦.exists_top ℓ upper
  obtain ⟨z, cls⟩ := 𝒦.exists_hasClass u fixed limit
  choose x a b using fun j => 𝒦.exists_hasTest u (stable j) (pos j)
  have term (j) := ((frame.add ((cls.op fun F h => (hecke _ F h).1 j).zsmul ((-p ^ 2) ^ j.1))).sub (a j)).mem
    (by simpa [← Int.cast_smul_eq_zsmul ℝ] using le j)
  have root : op (T 0) z = OperatorUHom (op (T 1) z) + OperatorUHom (OperatorUHom (OperatorUHom (op (T 3) z))) - OperatorUHom (OperatorUHom (op (T 2) z)) := eq_sub_of_add_eq (hecke _ z cls.fixes).2
  choose β bal using frame.balance
  have p0 := NeZero.pos p
  have Ut {x r} (h : 𝒦.HasTest u x r) : 𝒦.HasTest u (OperatorUHom x) (p ^ 2 * r) := h.U
  have := max (4 * p ^ 6 + (p ^ 4 * β 1 + p ^ 2 * β 2 + β 3)) (by positivity) _ _ (((((b 0).nsmul (p ^ 6)).add ((Ut (b 1)).nsmul (p ^ 4))).add
    ((Ut (Ut (b 2))).nsmul (p ^ 2))).add (Ut (Ut (Ut (b 3)))) |>.add (test.nsmul (p ^ 4 * β 1 + p ^ 2 * β 2 + β 3))) <| by
      convert add_mem (add_mem (add_mem (nsmul_mem (term 0) (p ^ 6)) (nsmul_mem (add_mem (U_mem (term 1)) (bal 1)) (p ^ 4)))
        (nsmul_mem (add_mem (U_mem (U_mem (term 2))) (bal 2)) (p ^ 2))) (add_mem (U_mem (U_mem (U_mem (term 3)))) (bal 3)) using 1
      simp only [map_sub, map_add, map_zsmul, root, Function.iterate_succ_apply', Function.iterate_zero_apply,
        show (0 : Fin 4).1 = 0 from rfl, show (1 : Fin 4).1 = 1 from rfl, show (2 : Fin 4).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl]
      module
  grw [Fin.sum_univ_four, ← small]
  exact le_of_mul_le_mul_left (a := (p : ℝ) ^ 6) (by push_cast at this; linarith) (by positivity)

end SteinbergRankThree.Frobenius.CalculusWithRadius
