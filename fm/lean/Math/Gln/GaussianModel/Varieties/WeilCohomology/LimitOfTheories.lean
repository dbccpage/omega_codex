import Gln.GaussianModel.Varieties.WeilCohomology.PermutationTrace

noncomputable section
namespace GaussianVarieties.Weil
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Filter Topology Module

structure Tends (k : Type) [RCLike k] {U V : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] (l : Ultrafilter ℕ)
    (To : (ℕ → U) → V → Prop) : Prop where
  eq_zero {x : V} : To (fun _ => 0) x → x = 0
  onto (x : V) : ∃ s, To s x
  add {s t : ℕ → U} {x y : V} : To s x → To t y → To (fun n => s n + t n) (x + y)
  smul {c : ℕ → k} {a : k} {s : ℕ → U} {x : V} : Tendsto c l (𝓝 a) → To s x → To (fun n => c n • s n) (a • x)

namespace Tends
variable {k : Type} [RCLike k] {U V ι : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] {l : Ultrafilter ℕ} {To : (ℕ → U) → V → Prop}
  (L : Tends k l To) {s t : ℕ → U} {x y : V}
include L

theorem const (a : k) (h : To s x) : To (a • s ·) (a • x) := L.smul tendsto_const_nhds h
theorem zero : To (fun _ => 0) 0 := by simpa using L.const 0 (L.onto 0).choose_spec
theorem neg (h : To s x) : To (-s ·) (-x) := by simpa using L.const (-1) h
theorem unique (a : To s x) (b : To t y) (e : ∀ n, s n = t n) : x = y := add_neg_eq_zero.1 (L.eq_zero (by simpa [e] using L.add a (L.neg b)))

theorem sum (I : Finset ι) {s : ι → ℕ → U} {x : ι → V} (h : ∀ i, To (s i) (x i)) : To (∑ i ∈ I, s i ·) (∑ i ∈ I, x i) := by
  induction I using Finset.cons_induction with
  | empty => exact L.zero
  | cons i I _ ih => simpa using L.add (h i) ih

theorem exists_ker [FiniteDimensional k U] [FiniteDimensional k V] {f : Module.End k U} {g : Module.End k V} {r : ℕ → k}
    (h : ∀ s x, To s x → To (fun n => r n • f (s n)) (g x)) (rank : finrank k f.range ≤ finrank k g.range) (z : g x = 0) :
    ∃ s, To s x ∧ ∀ n, f (s n) = 0 := by
  let B := finBasis k g.range
  choose y hy using fun i => (B i).2
  choose s hs using fun i : Option _ => L.onto (i.elim x y)
  have (n : ℕ) : ∃ c ∈ Metric.sphere (0 : Option (Fin (finrank k g.range)) → k) 1, f (∑ i, c i • s i n) = 0 := by
    obtain ⟨c, e, i, o⟩ := Fintype.not_linearIndependent_iff (R := k) (v := fun i => f.rangeRestrict (s i n)) |>.1
      fun l => rank.not_gt (by simpa using l.fintype_card_le_finrank)
    have e : ∑ i, c i • f (s i n) = 0 := by simpa using congr($e.1)
    exact ⟨(‖c‖⁻¹ : k) • c, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm fun z => o congr($z i)), by
      simp only [map_sum, map_smul, Pi.smul_apply, smul_assoc, ← Finset.smul_sum, e, smul_zero]⟩
  choose c m e using this
  obtain ⟨a, one, t⟩ := (isCompact_sphere _ _).ultrafilter_le_nhds' (l.map c) (univ_mem' (f := l) m)
  have lim := L.sum .univ fun i => L.smul (Tendsto.apply_nhds (f := c) t i) (hs i)
  have := L.unique (h _ _ lim) L.zero fun n => by rw [e, smul_zero]
  have o := Fintype.linearIndependent_iff.1 B.linearIndependent (a <| some ·) (Subtype.ext (by simpa [z, hy] using this))
  have : a none ≠ 0 := fun z => by simp [show a = 0 from funext (Option.rec z o)] at one
  exact ⟨_, by convert L.const (a none)⁻¹ lim; simp [o, this], fun n => by rw [map_smul, e, smul_zero]⟩

end Tends

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {E W X Y : C}

structure Theory.Limit {k : Type} [RCLike k] (S : Theory k C) (T : Theory k C) where
  filter : Ultrafilter ℕ
  scale : C → ℕ → ℝ
  scale_pos (X n) : 0 < scale X n
  To {X : C} : (ℕ → S.A X) → T.A X → Prop
  tends {X : C} : Tends k filter (To (X := X))
  one {X : C} : To (X := X) (fun _ => 1) 1
  mul {X : C} {s t} {x y : T.A X} : To s x → To t y → To (fun n => s n * t n) (x * y)
  pull {X Y : C} (f : X ⟶ Y) {s y} : To s y → To (fun n => S.pull f (s n)) (T.pull f y)
  int {X Y : C} {s} {x : T.A (X ⊗ Y)} : To s x → To (fun n => (scale Y n : k) • S.int (s n)) (T.int x)
  chi {X : C} {s} {x : T.A X} : To s x → Tendsto (fun n => scale X n * S.chi (s n)) filter (𝓝 (T.chi x))

namespace Super
open H

structure Hodge (T : Super E) (ω : T.A X) (d : ℕ) : Prop where
  real : T.conj ω = ω
  nilpotent : ω ^ (d + 1) = 0
  sign {n : ℕ} {x : T.H X} : of ω ^ (n + 1) * x = 0 → 0 ≤ (-1) ^ ((d - n) / 2) * (x.conj * (of ω ^ n * x)).chi.re ∧
    (x.conj * (of ω ^ n * x.par)).chi.re = (-1) ^ (d + n) * (x.conj * (of ω ^ n * x)).chi.re

theorem Hodge.of_parts {T : Super E} {ω : T.A X} {d : ℕ} {o} (real : T.conj ω = ω) (nil : ω ^ (d + 1) = 0) (z : ∀ W i j (p q : W ⟶ E), T.pull p o * T.m i j p q = 0)
    (h : ∀ n x u, ω ^ (n + 1) * x = 0 → T.pull (fst X E) (ω ^ (n + 1)) * u = 0 → T.pull (snd ..) o * u = 0 →
      letI a := (T.chi (T.conj x * (ω ^ n * x))).re; letI b := (T.chi (T.conj u * (T.pull (fst ..) (ω ^ n) * u))).re
      0 ≤ (-1) ^ ((d - n) / 2) * (a - b) ∧ a + b = (-1) ^ (d + n) * (a - b)) : T.Hodge ω d := ⟨real, nil, fun {n x} e => by
  simp only [← map_pow] at e ⊢
  simpa [-map_pow, H.chi, even_mul, pair, sg, sub_eq_add_neg] using h n x.even (odd (fst ..) true (snd ..) x) (by simpa [-map_pow] using congr(even $e))
    (by simpa [-map_pow] using congr(odd (fst X E) true (snd ..) $e))
    (T.m_cancel fun W f i j p q => by rw [map_mul, mul_left_comm, pull_odd, ← m_odd, ← mul_assoc]; simp [z])⟩

structure Limit (S : Super E) (T : Super E) extends S.toTheory.Limit T.toTheory where
  scale_curve (n : ℕ) : scale E n = 1
  m {W : C} (i j) (p q : W ⟶ E) : To (fun _ => S.m i j p q) (T.m i j p q)
  conj {X : C} {s} {x : T.A X} : To s x → To (fun n => S.conj (s n)) (T.conj x)

def mult {T : Super E} (a : T.A X) : T.A (X ⊗ X) := T.pull (fst ..) a * T.Δ X

theorem app_mult {T : Super E} (a : T.A X) (x) : app (of (mult a)) x = of a * x := by
  rw [mult, app_apply, map_mul of, of_pull, mul_assoc, H.int_mul, ← app_apply, app_Δ]

namespace Limit
variable {S : Super E} {T : Super E} (L : Limit S T) {s t : ℕ → S.H X} {a b : T.H X}

def LimitToCohomology (s : ℕ → S.H X) (a : T.H X) : Prop := L.To (fun n => (s n).even) a.even ∧ ∀ W (x : W ⟶ X) i p, L.To (fun n => odd x i p (s n)) (odd x i p a)

theorem limitToCohomology_of {s} {x : T.A X} (h : L.To s x) : L.LimitToCohomology (fun n => of (s n)) (of x) := ⟨h, fun _ _ _ _ => L.tends.zero⟩

namespace LimitToCohomology
variable {L} (h : L.LimitToCohomology s a)
include h

theorem mul (k : L.LimitToCohomology t b) : L.LimitToCohomology (fun n => s n * t n) (a * b) :=
  ⟨L.tends.add (L.mul h.1 k.1) (by simpa [pair, L.scale_curve] using L.tends.neg (L.int (L.mul (h.2 _ (fst X E) false (snd ..)) (k.2 _ (fst ..) true (snd ..))))),
    fun _ x _ _ => L.tends.add (L.mul (L.pull x h.1) (k.2 ..)) (L.mul (h.2 ..) (L.pull x k.1))⟩

theorem pull (f : W ⟶ X) : L.LimitToCohomology (fun n => H.pull f (s n)) (H.pull f a) := ⟨L.pull f h.1, fun _ _ => h.2 _ _⟩
theorem par : L.LimitToCohomology (fun n => (s n).par) a.par := ⟨by simpa using h.1, fun W x i p => by simpa using L.tends.neg (h.2 W x i p)⟩

theorem conj : L.LimitToCohomology (fun n => (s n).conj) a.conj :=
  ⟨L.conj h.1, fun W x i p => by simpa [Algebra.smul_def] using L.tends.const (sg i) (L.conj (h.2 W x (!i) p))⟩

omit h in
theorem int {s} {a : T.H (X ⊗ Y)} (h : L.LimitToCohomology s a) : L.LimitToCohomology (fun n => (L.scale Y n : ℂ) • (s n).int) a.int := ⟨L.int h.1, fun _ _ _ _ => L.int (h.2 ..)⟩

end LimitToCohomology

theorem tendsH : Tends ℂ L.filter (L.LimitToCohomology (X := X)) :=
  have add {s t} {a b : T.H X} (h : L.LimitToCohomology s a) (k : L.LimitToCohomology t b) : L.LimitToCohomology (fun n => s n + t n) (a + b) :=
    ⟨L.tends.add h.1 k.1, fun _ _ _ _ => L.tends.add (h.2 ..) (k.2 ..)⟩
  { add
    eq_zero h := H.ext (L.tends.eq_zero h.1) fun _ _ _ _ => L.tends.eq_zero (h.2 ..)
    smul c h := ⟨L.tends.smul c h.1, fun _ _ _ _ => L.tends.smul c (h.2 ..)⟩
    onto a := by
      obtain ⟨s, h⟩ := L.tends.onto a.even
      obtain ⟨t, k⟩ := L.tends.onto (odd (fst X E) false (snd ..) a)
      exact ⟨_, (congrArg _ a.expand).mp (add (L.limitToCohomology_of h) ((L.limitToCohomology_of k).mul (.pull (s := fun _ => spinor true) (a := spinor true)
        ⟨L.tends.zero, fun _ _ _ _ => L.m ..⟩ (snd ..))).int)⟩ }

variable {ω₀ : S.A X} {ω : T.A X} {r : ℕ → ℝ} {d : ℕ} {dim : C → ℕ}

theorem hodge (N : S.Normal dim) (h : S.Hodge ω₀ d) (pos : ∀ n, 0 < r n) (lim : L.To (fun n => (r n : ℂ) • ω₀) ω)
    (giant : ∀ i, ∀ m > 0, ∀ c : Equiv.Perm (Fin m) → ℝ, (∀ W (x y : _ → (W ⟶ X)), immanant (mult (ω ^ i)) c x y = 0) →
      ∀ W (x y : _ → (W ⟶ X)), immanant (mult (ω₀ ^ i)) c x y = 0) : T.Hodge ω d := by
  have pow (i : ℕ) {s a} (k : L.LimitToCohomology s a) : L.LimitToCohomology (fun n => (r n : ℂ) ^ i • (of ω₀ ^ i * s n)) (of ω ^ i * a) := by
    induction i with
    | zero => simpa
    | succ i k => simpa [-Complex.coe_smul, pow_succ', mul_assoc, mul_smul, smul_comm ((r _ : ℂ) ^ i)] using (L.limitToCohomology_of lim).mul k
  refine ⟨L.tends.unique (L.conj lim) lim (by simp [-Complex.coe_smul, h.real]), of_injective ?_, fun {i x} z => ?_⟩
  · simpa using L.tendsH.unique (pow (d + 1) (L.limitToCohomology_of L.one)) L.tendsH.zero (by simp [← map_pow of, h.nilpotent])
  obtain ⟨s, k, o⟩ := L.tendsH.exists_ker (f := app (of (mult (ω₀ ^ (i + 1))))) (g := app (of (mult (ω ^ (i + 1))))) (x := x)
    (fun _ _ k => by simpa only [app_mult, map_pow] using pow (i + 1) k) (not_lt.1 fun l => by
      obtain ⟨a, b, e, h⟩ := exists_traces (mult (ω₀ ^ (i + 1))) N
      obtain ⟨m, p, c, z, n⟩ := exists_immanant _ (l.trans_eq e)
      exact n (h m p c (giant _ m p c z))) (by simpa [app_mult])
  simp only [app_mult, map_pow] at o
  have re {t y} (m : L.LimitToCohomology t y) : Tendsto (fun n => L.scale X n * r n ^ i * ((s n).conj * (of ω₀ ^ i * t n)).chi.re) L.filter (𝓝 (x.conj * (of ω ^ i * y)).chi.re) :=
    (Complex.continuous_re.tendsto _ |>.comp (L.chi (k.conj.mul (pow i m)).1)).congr fun n => by simp [-Complex.coe_smul, H.chi, ← Complex.ofReal_pow, mul_assoc]
  refine ⟨ge_of_tendsto' ((re k).const_mul _) fun n => ?_, tendsto_nhds_unique (re k.par) (((re k).const_mul _).congr fun n => ?_)⟩ <;> rw [mul_left_comm]
  · exact mul_nonneg (mul_pos (L.scale_pos ..) (pow_pos (pos n) _)).le (h.sign (o n)).1
  · rw [(h.sign (o n)).2]

end Limit
end Super
end GaussianVarieties.Weil
