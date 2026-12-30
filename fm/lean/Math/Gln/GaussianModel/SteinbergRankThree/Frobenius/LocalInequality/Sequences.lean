import Gln.GaussianModel.SteinbergRankThree.Frobenius.LocalInequality.InequalityTransport
import Gln.GaussianModel.SteinbergRankThree.Frobenius.LocalInequality.UnramifiedLimit

namespace SteinbergRankThree.Frobenius
open Filter Topology Unif
noncomputable section

variable {p : ℕ} [Fact p.Prime] {ϖ : Unif p} {M : Type} [CommMonoid M] [MulDistribMulAction ϖ.group M]
  {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [PartialOrder C] [IsOrderedAddMonoid C] [IsOrderedModule ℝ C] {H ξ ζ : C}
  {J O : Subgroup ϖ.group} {T : Multiset ϖ.group} {X Y : M} {r r' c : ℝ}

structure Steps where
  s : ℕ → ℝ
  pos (i) : 0 < s i
  tendsto : Tendsto s atTop (𝓝 0)

theorem Steps.tendsto_ceil (u : Steps) {a : ℕ → ℝ} (n : ∀ i, 0 ≤ a i) (t : Tendsto a atTop (𝓝 c)) : Tendsto (fun i => u.s i * ⌈a i / u.s i⌉₊) atTop (𝓝 c) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le t (add_zero c ▸ t.add u.tendsto) (fun i => ?_) fun i => ?_ <;> have := u.pos i <;> dsimp only
  · grw [← Nat.le_ceil, mul_div_cancel₀ _ this.ne']
  · grw [(Nat.ceil_lt_add_one (div_nonneg (n i) this.le)).le, mul_add_one, mul_div_cancel₀ _ this.ne']

variable (M) in
abbrev Diff := Additive (Algebra.GrothendieckGroup M)

def Diff.of (X : M) : Diff M := .ofMul (Algebra.GrothendieckGroup.of X)

@[simp] theorem Diff.of_mul (X Y : M) : of (X * Y) = of X + of Y := by simp only [of, map_mul, ofMul_mul]

@[simp] theorem Diff.of_pow (X : M) (n : ℕ) : of (X ^ n) = n • of X := by simp only [of, map_pow, ofMul_pow]

@[simp] theorem Diff.of_one : of (1 : M) = 0 := by simpa using of_pow (1 : M) 0

variable (ϖ) in
def seq (X : ℕ → M) (g : ϖ.group) (i : ℕ) : Diff M := .of (g • X i)

@[simp] theorem seq_one : seq ϖ (1 : ℕ → M) = 0 := by funext g i; simp [seq]

@[simp] theorem seq_mul (X Y : ℕ → M) : seq ϖ (X * Y) = seq ϖ X + seq ϖ Y := by funext g i; simp [seq]

theorem seq_ap (X : ℕ → M) : (seq ϖ fun i => ap T (X i)) = op T (seq ϖ X) := by
  funext g i; induction T using Multiset.induction <;> simp_all [seq, op, mul_smul]

theorem Unif.op_sub {A : Type} [AddCommGroup A] (x y : _ → A) : op T (x - y) = op T x - op T y := by ext; simp [op, Multiset.sum_map_sub]

variable (ϖ) in
def Unif.terms : Multiset ϖ.group := Finset.univ.val.map fun a => ϖ.n a * ϖ.S

theorem Unif.op_terms {A : Type} [AddCommMonoid A] (F : _ → A) : op ϖ.terms F = U F := by ext; simp [op, terms, U]

namespace CalculusWithRadius
variable (𝒦 : CalculusWithRadius ϖ M H) (u : Steps) {x y : ϖ.group → ℕ → Diff M}

def cone : AddSubmonoid (Diff M) where
  carrier := {a | ∃ X Y, 𝒦.AttainsLE X Y ∧ .of Y - .of X = a}
  zero_mem' := ⟨1, 1, .refl _, sub_self _⟩
  add_mem' := by rintro _ _ ⟨X, Y, a, rfl⟩ ⟨X', Y', b, rfl⟩; exact ⟨_, _, a.mul b, by simp only [Diff.of_mul]; abel⟩

theorem le_of_mem (h : .of Y - .of X ∈ 𝒦.cone) : 𝒦.AttainsLE X Y := by
  obtain ⟨X', Y', l, e⟩ := h
  rw [sub_eq_sub_iff_add_eq_add, ← Diff.of_mul, ← Diff.of_mul] at e
  obtain ⟨Z, e⟩ := (Localization.monoidOf ⊤).exists_of_eq (Additive.ofMul.injective e)
  refine .cancel (Z := X' * Z) ?_
  have := (AttainsLE.refl Z.1).mul (l.mul (.refl X))
  rw [e] at this; convert this using 1 <;> ac_rfl

def positive : AddSubmonoid (ϖ.group → ℕ → Diff M) where
  carrier := {x | ∃ (P : M) (k : ℕ → ℕ), Tendsto (fun i => u.s i * k i) atTop (𝓝 0) ∧ ∀ g i, x g i + k i • .of (g • P) ∈ 𝒦.cone}
  zero_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨P, k, s, a⟩ ⟨Q, l, t, b⟩
    refine ⟨P * Q, k + l, by simpa [mul_add] using s.add t, fun g i => ?_⟩
    convert add_mem (add_mem (a g i) (b g i)) (⟨_, _, .one (g • (P ^ l i * Q ^ k i)), rfl⟩ : _ ∈ 𝒦.cone) using 1
    simp only [Pi.add_apply, smul_mul', smul_pow', Diff.of_mul, Diff.of_pow, Diff.of_one]; module

def HasClass (J : Subgroup ϖ.group) (x : ϖ.group → ℕ → Diff M) (ξ : C) : Prop := ∃ X Y : ℕ → M, (∀ i, Stable J (X i) ∧ Stable J (Y i)) ∧
  seq ϖ Y - seq ϖ X = x ∧ Tendsto (fun i => u.s i • (𝒦.cls (Y i) - 𝒦.cls (X i))) atTop (𝓝 ξ)

def HasTest (x : ϖ.group → ℕ → Diff M) (r : ℝ) : Prop := ∃ (X : ℕ → M) (a : ℕ → ℝ), (∀ i, Stable ϖ.B (X i) ∧ a i ≤ 𝒦.τ (X i)) ∧ seq ϖ X = x ∧
  Tendsto (fun i => u.s i * a i) atTop (𝓝 r)

variable {𝒦 u}

theorem op_mem (h : x ∈ 𝒦.positive u) (T) : op T x ∈ 𝒦.positive u := by
  obtain ⟨P, k, t, h⟩ := h
  refine ⟨ap T P, k, t, fun g i => ?_⟩
  induction T using Multiset.induction with
  | empty => simp [op]
  | cons a T ih => convert add_mem (h (g * a) i) ih using 1; simp [op, mul_smul]; abel

namespace HasClass

theorem zero : 𝒦.HasClass u J 0 0 := ⟨1, 1, fun _ => ⟨.one, .one⟩, by simp⟩

theorem add (a : 𝒦.HasClass u J x ξ) (b : 𝒦.HasClass u J y ζ) : 𝒦.HasClass u J (x + y) (ξ + ζ) := by
  obtain ⟨X, Y, a, rfl, s⟩ := a
  obtain ⟨X', Y', b, rfl, t⟩ := b
  exact ⟨X * X', Y * Y', fun i => ⟨(a i).1.mul (b i).1, (a i).2.mul (b i).2⟩, by simp only [seq_mul]; abel, (s.add t).congr fun i => by simp; module⟩

theorem neg (a : 𝒦.HasClass u J x ξ) : 𝒦.HasClass u J (-x) (-ξ) := by
  obtain ⟨X, Y, a, rfl, s⟩ := a
  exact ⟨Y, X, fun i => (a i).symm, by simp, s.neg.congr fun i => by module⟩

theorem sub (a : 𝒦.HasClass u J x ξ) (b : 𝒦.HasClass u J y ζ) : 𝒦.HasClass u J (x - y) (ξ - ζ) := by simpa only [sub_eq_add_neg] using a.add b.neg

theorem zsmul (a : 𝒦.HasClass u J x ξ) (n : ℤ) : 𝒦.HasClass u J (n • x) (n • ξ) := by
  induction n with
  | zero => simpa using zero
  | succ n ih => simpa only [add_smul, one_smul] using ih.add a
  | pred n ih => simpa only [sub_smul, one_smul] using ih.sub a

theorem mono (a : 𝒦.HasClass u J x ξ) (l : O ≤ J) : 𝒦.HasClass u O x ξ :=
  let ⟨X, Y, a, b⟩ := a; ⟨X, Y, fun i => ⟨(a i).1.mono l, (a i).2.mono l⟩, b⟩

theorem fixes (a : 𝒦.HasClass u J x ξ) : Fixes J x := by
  obtain ⟨X, Y, a, rfl, -⟩ := a
  intro g k m; funext i; simp [seq, mul_smul, (a i).1 k m, (a i).2 k m]

protected theorem op (a : 𝒦.HasClass u O x ξ) (h : ∀ F : _ → Additive M, Fixes O F → Fixes J (op T F)) : 𝒦.HasClass u J (op T x) (𝒦.acts T ξ) := by
  obtain ⟨X, Y, a, rfl, s⟩ := a
  exact ⟨_, _, fun i => ⟨(a i).1.ap h, (a i).2.ap h⟩, by rw [seq_ap, seq_ap, Unif.op_sub], by simpa [Function.comp_def] using ((𝒦.acts T).continuous.tendsto _).comp s⟩

theorem op_mem (a : 𝒦.HasClass u J x ξ) (j : J ≤ ϖ.K) (n : 0 ≤ ξ) (kills : Kills J T) : op T x ∈ 𝒦.positive u := by
  obtain ⟨X, Y, a, rfl, t⟩ := a
  obtain ⟨P, f, big⟩ := 𝒦.exists_ge
  obtain ⟨c, c0, le⟩ := 𝒦.le_norm
  let e (i) := c * ‖ξ - u.s i • (𝒦.cls (Y i) - 𝒦.cls (X i))‖
  refine ⟨ap T P, _, u.tendsto_ceil (a := e) (fun _ => by positivity) (by simpa using (t.const_sub ξ).norm.const_mul c), fun g i => ?_⟩
  refine ⟨_, _, smul_le_of_kills j (a i).1 ((a i).2.mul ((f.mono j).pow ⌈e i / u.s i⌉₊)) ?_ kills g, ?_⟩
  · have p := u.pos i
    rw [𝒦.cls_mul, 𝒦.cls_pow]
    grw [← big, ← smul_le_smul_of_nonneg_right (Nat.le_ceil _) 𝒦.H_nonneg]
    rw [← smul_le_smul_iff_of_pos_left p, smul_add, smul_smul, mul_div_cancel₀ _ p.ne']
    refine le_trans ?_ (add_le_add le_rfl (le _))
    rw [← sub_nonneg]; convert n using 1; module
  · rw [Unif.op_sub, ← seq_ap, ← seq_ap, show ∀ X Y : M, ap T (X * Y) = ap T X * ap T Y by simp [ap], ap_pow]
    simp [seq]; abel

theorem mem (a : 𝒦.HasClass u ϖ.K x ξ) (n : 0 ≤ ξ) : x ∈ 𝒦.positive u := by
  convert a.op_mem (T := {1}) le_rfl n fun w h f => ⟨w 1, by simpa [op] using h.eq_of_const fun k m => by simpa using f 1 k m⟩
  funext g; simp [op]

end HasClass

namespace HasTest

theorem zero : 𝒦.HasTest u 0 0 := ⟨1, 0, fun _ => ⟨.one, 𝒦.radius.nonneg _⟩, by simp⟩

theorem add (a : 𝒦.HasTest u x r) (b : 𝒦.HasTest u y r') : 𝒦.HasTest u (x + y) (r + r') := by
  obtain ⟨X, a, x, rfl, s⟩ := a
  obtain ⟨Y, b, y, rfl, t⟩ := b
  exact ⟨X * Y, a + b, fun i => ⟨(x i).1.mul (y i).1, (add_le_add (x i).2 (y i).2).trans (𝒦.radius.concave ..)⟩, by simp, by simpa [mul_add] using s.add t⟩

theorem nsmul (a : 𝒦.HasTest u x r) (n : ℕ) : 𝒦.HasTest u (n • x) (n * r) := by
  induction n with
  | zero => simpa using zero
  | succ n ih => push_cast [succ_nsmul, add_one_mul]; exact ih.add a

protected theorem U (a : 𝒦.HasTest u x r) : 𝒦.HasTest u (U x) (p ^ 2 * r) := by
  obtain ⟨X, a, x, rfl, s⟩ := a
  refine ⟨fun i => ap ϖ.terms (X i), fun i => p ^ 2 * a i, fun i => ⟨(x i).1.ap fun F h => op_terms F ▸ h.U, ?_⟩, by rw [seq_ap, op_terms],
    (s.const_mul _).congr fun i => by ring⟩
  simpa [terms, sq] using 𝒦.radius.le_ap (T := ϖ.terms) (k := 1) (X := X i) (r := a i) (Multiset.forall_mem_map_iff.2 fun b _ => by
    rw [one_mul, mul_smul, 𝒦.radius.unipotent, 𝒦.radius.frobenius]; exact (x i).2)

end HasTest

variable (𝒦 u)

theorem exists_hasTest (h : Stable ϖ.K X) (n : 0 ≤ c) : ∃ x, 𝒦.HasClass u ϖ.K x (c • 𝒦.cls X) ∧ 𝒦.HasTest u x (c * 𝒦.τ X) := by
  have t := u.tendsto_ceil (fun _ => n) tendsto_const_nhds
  exact ⟨seq ϖ fun i => X ^ ⌈c / u.s i⌉₊, ⟨1, _, fun i => ⟨.one, h.pow ⌈c / u.s i⌉₊⟩, by simp, by simpa [mul_smul] using t.smul_const (𝒦.cls X)⟩,
    _, _, fun i => ⟨(h.pow _).mono B_le, 𝒦.radius.pow ..⟩, rfl, by simpa only [mul_assoc] using t.mul_const (𝒦.τ X)⟩

theorem isClosed_hasClass : IsClosed {ξ | ∃ x, 𝒦.HasClass u J x ξ} := isClosed_of_closure_subset fun ξ h => by
  let S (i) := {ζ | ∃ X Y, (Stable J X ∧ Stable J Y) ∧ u.s i • (𝒦.cls Y - 𝒦.cls X) = ζ}
  have e (i) := (Metric.infDist_lt_iff (s := S i) (x := ξ) ⟨_, 1, 1, ⟨.one, .one⟩, rfl⟩).1 (lt_add_of_pos_right _ (u.pos i))
  choose ζ m l using e
  choose X Y f e using m
  refine ⟨_, X, Y, f, rfl, Metric.tendsto_nhds.2 fun ε p => ?_⟩
  obtain ⟨ξ', ⟨_, X', Y', f', -, t⟩, d⟩ := Metric.mem_closure_iff.1 h ε p
  filter_upwards [(((tendsto_const_nhds (x := ξ)).dist t).add u.tendsto).eventually_lt_const (by simpa : _ < ε)] with i k
  grw [e, dist_comm, (l i).le, Metric.infDist_le_dist_of_mem (s := S i) ⟨_, _, f' i, rfl⟩]; exact k

theorem exists_hasClass (fixed : ∀ k ∈ ϖ.K, 𝒦.act k ξ = ξ) (h : ξ ∈ closure {ξ | ∃ X, ∃ t ≥ (0 : ℝ), ∃ c : ℝ, t • 𝒦.cls X - c • H = ξ}) :
    ∃ x, 𝒦.HasClass u ϖ.K x ξ := by
  have pos {c : ℝ} (n : 0 ≤ c) : ∃ x, 𝒦.HasClass u ϖ.K x (c • H) := (𝒦.isClosed_hasClass u).closure_subset <|
    map_mem_closure (continuous_const_smul c) 𝒦.nef_stable fun _ ⟨X, f, t, p, e⟩ =>
      (𝒦.exists_hasTest u f (mul_nonneg n p)).imp fun _ h => by rw [← e, smul_smul]; exact h.1
  refine closure_minimal ?_ (𝒦.isClosed_hasClass u) (𝒦.mem_closure_stable (S := .univ) fixed (by simpa using h))
  rintro _ ⟨X, f, t, p, c, -, rfl⟩
  obtain ⟨x, a, -⟩ := 𝒦.exists_hasTest u f p
  obtain n | n := le_total 0 c
  · exact ⟨_, a.sub (pos n).choose_spec⟩
  · obtain ⟨y, b⟩ := pos (neg_nonneg.2 n)
    exact ⟨x + y, by simpa [sub_eq_add_neg] using a.add b⟩

end CalculusWithRadius
end
end SteinbergRankThree.Frobenius
