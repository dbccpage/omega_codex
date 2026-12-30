import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Complex.AlgebraicSections

noncomputable section
namespace SteinbergForms.Abelian.Reduction
open Matrix Module
open scoped ComplexOrder Real

variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {A : Torus V ι} {H H' : Matrix ι ι ℂ} {Λ Λ' : Submodule ℤ V} {q : ℕ}

variable (ι) in
abbrev Fn := (ι → ℂ) → ℂ

variable {f g : Fn ι}

theorem exists_nsmul (Λ : Submodule ℤ V) [h : Λ.IsLattice ℚ] (a : V) : ∃ n : ℕ, 0 < n ∧ n • a ∈ Λ := by
  obtain ⟨⟨n, z⟩, m⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors ℤ) ℚ (Λ : Set V) a (h.span_eq_top ▸ trivial)
  rw [Submodule.span_eq] at m
  refine ⟨n.natAbs, by simpa using nonZeroDivisors.ne_zero z, ?_⟩
  rw [← natCast_zsmul, ← Int.sign_mul_self_eq_natAbs, mul_smul]; exact Λ.smul_mem _ m

theorem exists_nsmul_le (Λ : Submodule ℤ V) [Λ.IsLattice ℚ] (h : Λ'.FG) : ∃ n : ℕ, 0 < n ∧ ∀ a ∈ Λ', n • a ∈ Λ := by
  obtain ⟨s, rfl⟩ := h
  choose n p m using exists_nsmul Λ
  refine ⟨∏ a ∈ s, n a, Finset.prod_pos fun a _ => p a, Submodule.span_le (p := Λ.comap ((∏ a ∈ s, n a) • LinearMap.id)).2 fun a i => ?_⟩
  obtain ⟨k, e⟩ := Finset.dvd_prod_of_mem n i
  exact (by rw [e, mul_nsmul]; exact nsmul_mem (m a) k : (∏ a ∈ s, n a) • a ∈ Λ)

theorem isLattice_of (fg : Λ.FG) (h : ∀ a, ∃ r : ℚ, r ≠ 0 ∧ r • a ∈ Λ) : Λ.IsLattice ℚ :=
  ⟨fg, Submodule.eq_top_iff'.2 fun a => let ⟨_, n, m⟩ := h a; (Submodule.smul_mem_iff _ n).1 (Submodule.subset_span m)⟩

theorem isLattice_inf (a : Λ.IsLattice ℚ) (b : Λ'.IsLattice ℚ) : (Λ ⊓ Λ').IsLattice ℚ := isLattice_of (a.fg.of_le inf_le_left) fun x => by
  obtain ⟨n, p, i⟩ := exists_nsmul Λ x
  obtain ⟨k, r, j⟩ := exists_nsmul Λ' (n • x)
  exact ⟨(n * k : ℕ), by positivity, by rw [Nat.cast_smul_eq_nsmul, mul_nsmul]; exact ⟨nsmul_mem i k, j⟩⟩

def divide (Λ : Submodule ℤ V) (r : ℚ) : Submodule ℤ V := Λ.comap (r • LinearMap.id)

@[simp] theorem mem_divide {r a} : a ∈ divide Λ r ↔ r • a ∈ Λ := .rfl

theorem isLattice_divide (a : Λ.IsLattice ℚ) {r : ℚ} (n : r ≠ 0) : (divide Λ r).IsLattice ℚ :=
  isLattice_of (Submodule.fg_of_fg_map_injective (r • LinearMap.id) (smul_right_injective V n) (a.fg.of_le (Submodule.map_comap_le ..))) fun x =>
    let ⟨k, p, m⟩ := exists_nsmul Λ (r • x); ⟨k, by positivity, by rwa [mem_divide, Nat.cast_smul_eq_nsmul, smul_comm]⟩

theorem exists_lattice (A : Torus V ι) : ∃ Λ : Submodule ℤ V, Λ.IsLattice ℚ :=
  let ⟨s, e⟩ := A.finite.fg_top; ⟨.span ℤ s, ⟨s, rfl⟩, by simpa using e⟩

theorem exists_lattice_le {ρ : Type*} (s : Finset ρ) (L : ρ → Submodule ℤ V) (h : ∀ i, (L i).IsLattice ℚ) (l : Λ.IsLattice ℚ) :
    ∃ Λ' ≤ Λ, Λ'.IsLattice ℚ ∧ ∀ i ∈ s, Λ' ≤ L i := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨Λ, le_rfl, l, by simp⟩
  | cons i s _ ih =>
    obtain ⟨M, a, b, c⟩ := ih
    exact ⟨M ⊓ L i, inf_le_of_left_le a, isLattice_inf b (h i), by simpa using fun j m => inf_le_of_left_le (c j m)⟩

theorem finite_image {X : Type*} [Λ.IsLattice ℚ] (h : Λ'.FG) {u : V → X} (p : ∀ l ∈ Λ, u.Periodic l) : (u '' Λ').Finite := by
  have := Module.Finite.iff_fg.2 (h.map Λ.mkQ)
  have : Finite (Λ'.map Λ.mkQ) := finite_of_fg_torsion _ fun ⟨_, a, _, e⟩ => let ⟨n, p, m⟩ := exists_nsmul Λ a
    ⟨⟨n, by simpa using p.ne'⟩, Subtype.ext (by simpa [← e] using (Submodule.Quotient.mk_eq_zero Λ).2 m)⟩
  refine (Set.finite_range fun x : Λ'.map Λ.mkQ => u x.1.out).subset ?_
  rintro _ ⟨a, m, rfl⟩
  exact ⟨⟨_, a, m, rfl⟩, by simpa using p _ ((Submodule.Quotient.eq Λ).1 (Λ.mkQ a).out_eq) a⟩

def powAddr (q : ℕ) (Λ : Submodule ℤ V) : AddSubgroup V where
  carrier := {a | ∃ j : ℕ, q ^ j • a ∈ Λ}
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨j, h⟩ => ⟨j, by simpa using h⟩
  add_mem' := fun ⟨i, a⟩ ⟨j, b⟩ => ⟨i + j, by rw [pow_add, nsmul_add, mul_nsmul, mul_nsmul']; exact add_mem (nsmul_mem a _) (nsmul_mem b _)⟩

omit [Module ℚ V] in
theorem powAddr_mono (l : Λ ≤ Λ') : powAddr q Λ ≤ powAddr q Λ' := fun _ ⟨j, h⟩ => ⟨j, l h⟩

omit [Module ℚ V] in
theorem mem_powAddr {a} (h : a ∈ Λ) : a ∈ powAddr q Λ := ⟨0, by simpa⟩

theorem inv_mem_powAddr (p : q.Prime) {a} (h : a ∈ powAddr q Λ) : (q : ℚ)⁻¹ • a ∈ powAddr q Λ :=
  let ⟨j, h⟩ := h; ⟨j + 1, by rwa [pow_succ, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ q, smul_inv_smul₀ (by simpa using p.ne_zero)]⟩

theorem exists_divide (p : q.Prime) {n : ℕ} (z : 0 < n) {a} (h : a ∈ powAddr q Λ) : ∃ b ∈ powAddr q Λ, n • b - a ∈ Λ := by
  induction n using induction_on_primes generalizing a with
  | zero => omega
  | one => exact ⟨a, h, by simp⟩
  | prime_mul r n pr ih =>
    obtain ⟨b, m, e⟩ := ih (Nat.pos_of_mul_pos_left z) h
    obtain ⟨c, i, k⟩ : ∃ c ∈ powAddr q Λ, r • c - b ∈ Λ := by
      obtain rfl | ne := eq_or_ne r q
      · exact ⟨_, inv_mem_powAddr p m, by rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by simpa using p.ne_zero)]; simp⟩
      obtain ⟨j, l⟩ := id m
      obtain ⟨x, y, e⟩ := (((Nat.coprime_primes pr p).2 ne).pow_right j).isCoprime
      refine ⟨x • b, zsmul_mem m x, ?_⟩
      convert Λ.smul_mem (-y) l using 1
      linear_combination (norm := module) e • b
    exact ⟨c, i, by convert add_mem (nsmul_mem k n) e using 1; module⟩

theorem exists_congruent (p : q.Prime) [l : Λ.IsLattice ℚ] (Λ' : Submodule ℤ V) [Λ'.IsLattice ℚ] {a} (h : a ∈ powAddr q Λ) : ∃ b ∈ powAddr q Λ', b - a ∈ Λ := by
  obtain ⟨n, z, m⟩ := exists_nsmul_le Λ' l.fg
  obtain ⟨b, ⟨j, i⟩, e⟩ := exists_divide p z h
  exact ⟨n • b, ⟨j, by rw [smul_comm]; exact m _ i⟩, e⟩

def root (x : ℝ) : ℂ := Complex.exp (2 * π * x * .I)

theorem root_add (x y) : root (x + y) = root x * root y := by rw [root, root, root, ← Complex.exp_add]; push_cast; ring_nf
theorem root_mul (n : ℕ) (x) : root (n * x) = root x ^ n := by rw [root, root, ← Complex.exp_nat_mul]; push_cast; ring_nf
@[simp] theorem root_ne_zero (x) : root x ≠ 0 := Complex.exp_ne_zero _

theorem root_eq_one {x} : root x = 1 ↔ ∃ k : ℤ, x = k := by
  rw [root, Complex.exp_eq_one_iff]
  refine exists_congr fun k => ?_
  rw [show 2 * π * x * Complex.I = x * (2 * π * .I) by ring, mul_left_inj' Complex.two_pi_I_ne_zero]; norm_cast

theorem isOfFinOrder_root (x : ℚ) : IsOfFinOrder (root x) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨x.den, x.pos, by rw [← root_mul, root_eq_one]; exact ⟨x.num, by exact_mod_cast x.den_mul_eq_num⟩⟩

variable (A H) in
def tr (b : V) : Fn ι →ₗ[ℂ] Fn ι := shift H (A.emb b)

variable (A H) in
def val : Fn ι →ₗ[ℂ] V → ℂ := .pi fun a => .proj 0 ∘ₗ tr A H a

theorem val_apply (f a) : val A H f a = tr A H a f 0 := rfl
@[simp] theorem tr_zero : tr A H 0 f = f := by ext; simp [tr, herm]
@[simp] theorem val_zero : val A H f 0 = f 0 := by simp [val_apply]
theorem tr_mul (a f g) : tr A (H + H') a (f * g) = tr A H a f * tr A H' a g := shift_mul ..
theorem val_mul (f g a) : val A (H + H') (f * g) a = val A H f a * val A H' g a := congrFun (tr_mul a f g) 0
@[simp] theorem tr_one (a) : tr A 0 a 1 = 1 := by ext; simp [tr, herm]
@[simp] theorem val_one (a) : val A 0 1 a = 1 := congrFun (tr_one a) 0
theorem tr_pow (n : ℕ) (a f) : tr A (n • H) a (f ^ n) = tr A H a f ^ n := by
  induction n with
  | zero => simp only [zero_nsmul, pow_zero, tr_one]
  | succ n ih => rw [succ_nsmul, pow_succ, tr_mul, ih, pow_succ]
theorem val_pow (n : ℕ) (f a) : val A (n • H) (f ^ n) a = val A H f a ^ n := congrFun (tr_pow n a f) 0
theorem val_eq_zero {a} : val A H f a = 0 ↔ f (A.emb a) = 0 := by simp [val_apply, tr]

theorem tr_eq_zero {a} : tr A H a f = 0 ↔ f = 0 :=
  ⟨fun h => funext fun z => by simpa [tr] using congrFun h (z - A.emb a), fun h => by simp [h]⟩

theorem form_swap (h : H.IsHermitian) (a b) : A.form H a b = -A.form H b a := by
  rw [Torus.form, Torus.form, ← Complex.conj_im, herm, herm, star_dotProduct, star_mulVec, h, dotProduct_mulVec]; rfl

theorem form_sub (a b c) : A.form H (a - b) c = A.form H a c - A.form H b c := by simp [Torus.form, herm, mulVec_sub]
theorem form_smul (r : ℚ) (a b) : A.form H (r • a) b = r * A.form H a b := by simp [Torus.form, herm, mulVec_smul, Rat.smul_def]
theorem form_smul' (r : ℚ) (a b) : A.form H a (r • b) = r * A.form H a b := by simp [Torus.form, herm, Rat.smul_def]
theorem smul_form (r : ℚ) (a b) : A.form (r • H) a b = r * A.form H a b := by simp [Torus.form, herm, smul_mulVec, Rat.smul_def]
theorem add_form (a b) : A.form (H + H') a b = A.form H a b + A.form H' a b := by simp [Torus.form, herm, add_mulVec]
theorem form_nsmul (r : ℕ) (a b) : A.form H (r • a) b = r * A.form H a b := by simpa [Nat.cast_smul_eq_nsmul] using form_smul r a b
theorem form_nsmul' (r : ℕ) (a b) : A.form H a (r • b) = r * A.form H a b := by simpa [Nat.cast_smul_eq_nsmul] using form_smul' r a b

theorem tr_comm (h : H.IsHermitian) (a b f) : tr A H a (tr A H b f) = root (A.form H b a) • tr A H b (tr A H a f) := by
  have := form_swap (A := A) h a b
  rw [Torus.form, Torus.form] at this
  simp only [tr, shift_shift h, smul_smul, root, ← Complex.exp_add, add_comm (A.emb a), this, Torus.form]
  push_cast; ring_nf

variable (A H) in
structure Pos : Prop where
  posDef : H.PosDef
  rational : A.Rational H

theorem Pos.add (a : Pos A H) (b : Pos A H') : Pos A (H + H') := ⟨a.1.add b.1, a.2.1.add b.2.1, fun x y =>
  let ⟨r, e⟩ := a.2.2 x y; let ⟨s, k⟩ := b.2.2 x y; ⟨r + s, by simp [add_form, e, k]⟩⟩

theorem Pos.smul (a : Pos A H) {r : ℚ} (p : 0 < r) : Pos A (r • H) :=
  have : (r • H).PosDef := Rat.cast_smul_eq_qsmul ℝ r H ▸ a.1.smul (a := (r : ℝ)) (by positivity)
  ⟨this, this.1, fun x y => let ⟨s, e⟩ := a.2.2 x y; ⟨r * s, by simp [smul_form, e]⟩⟩

theorem Pos.nsmul (a : Pos A H) {n : ℕ} (p : 0 < n) : Pos A (n • H) := Nat.cast_smul_eq_nsmul ℚ n H ▸ a.smul (by positivity)

theorem Pos.of [Λ.IsLattice ℚ] (a : A.Ample Λ H) : Pos A H := ⟨a.1, a.rational⟩

theorem Pos.tr_tr (p : Pos A H) (a b) : ∃ c : ℂ, IsOfFinOrder c ∧ ∀ f, tr A H a (tr A H b f) = c • tr A H (a + b) f := by
  obtain ⟨r, e⟩ := p.2.2 a b
  rw [Torus.form] at e
  exact ⟨_, isOfFinOrder_root (-r / 2), fun f => by simp only [tr, shift_shift p.2.1, e, root, map_add]; push_cast; ring_nf⟩

theorem valuation_root (O : ValuationSubring ℂ) {c : ℂ} (h : IsOfFinOrder c) : O.valuation c = 1 :=
  let ⟨n, p, e⟩ := h.exists_pow_eq_one; (pow_eq_one_iff_of_nonneg zero_le p.ne').1 (by rw [← map_pow, e, map_one])

theorem Pos.val_tr (p : Pos A H) (O : ValuationSubring ℂ) (f a b) : O.valuation (val A H (tr A H b f) a) = O.valuation (val A H f (a + b)) := by
  obtain ⟨c, r, e⟩ := p.tr_tr a b
  simp [val_apply, e, valuation_root O r]

def dilate (r : ℚ) : Fn ι →ₐ[ℂ] Fn ι := AlgHom.pi fun z => Pi.evalAlgHom ℂ _ (r • z)

theorem dilate_apply (r z) : dilate r f z = f (r • z) := rfl

theorem tr_dilate (r : ℚ) (a f) : tr A (r ^ 2 • H) a (dilate r f) = dilate r (tr A H (r • a) f) := by
  ext z
  simp [tr, dilate_apply, herm, smul_mulVec, mulVec_smul, Rat.smul_def]
  left; ring_nf

theorem val_dilate (r : ℚ) (f a) : val A (r ^ 2 • H) (dilate r f) a = val A H f (r • a) := by simp [val_apply, tr_dilate, dilate_apply]

theorem dilate_mem (m : f ∈ A.theta Λ H) (r : ℚ) : dilate r f ∈ A.theta (divide Λ r) (r ^ 2 • H) :=
  ⟨m.1.comp (differentiable_id.const_smul r), fun a h => (tr_dilate r a f).trans (congrArg _ (m.2 _ h))⟩

omit [Fintype ι] in
theorem dilate_ne_zero {r : ℚ} (z : r ≠ 0) (n : f ≠ 0) : dilate r f ≠ 0 := fun h => n <| funext fun x => by
  simpa [dilate, z] using congrFun h (r⁻¹ • x)

variable (A H f) in
structure Sec : Prop where
  pos : Pos A H
  level : ∃ Λ : Submodule ℤ V, Λ.IsLattice ℚ ∧ f ∈ A.theta Λ H

namespace Sec

theorem of [Λ.IsLattice ℚ] (a : A.Ample Λ H) (m : f ∈ A.theta Λ H) : Sec A H f := ⟨.of a, Λ, ‹_›, m⟩

theorem differentiable (s : Sec A H f) : Differentiable ℂ f := s.2.choose_spec.2.1

theorem smul (s : Sec A H f) (c : ℂ) : Sec A H (c • f) := let ⟨Λ, l, m⟩ := s.2; ⟨s.1, Λ, l, Submodule.smul_mem _ c m⟩

theorem mul (s : Sec A H f) (t : Sec A H' g) : Sec A (H + H') (f * g) :=
  let ⟨_, l, m⟩ := s.2; let ⟨_, k, n⟩ := t.2
  ⟨s.1.add t.1, _, isLattice_inf l k, Torus.mul_mem_theta (Torus.theta_mono inf_le_left m) (Torus.theta_mono inf_le_right n)⟩

theorem pow (s : Sec A H f) {n : ℕ} (p : 0 < n) : Sec A (n • H) (f ^ n) := by
  induction n, p using Nat.le_induction with
  | base => simpa
  | succ n _ ih => rw [succ_nsmul, pow_succ]; exact ih.mul s

protected theorem dilate (s : Sec A H f) {r : ℚ} (z : r ≠ 0) : Sec A (r ^ 2 • H) (dilate r f) :=
  let ⟨_, l, m⟩ := s.2; ⟨s.1.smul (by positivity), _, isLattice_divide l z, dilate_mem m r⟩

protected theorem tr (s : Sec A H f) (b) : Sec A H (tr A H b f) := by
  obtain ⟨L, _, m⟩ := s.2
  obtain ⟨Λ, le, l, a⟩ := s.1.2.exists_lattice s.1.1 L
  obtain ⟨n, p, i⟩ := exists_nsmul Λ b
  have z : (n : ℚ) ≠ 0 := by positivity
  refine ⟨s.1, _, isLattice_divide l (inv_ne_zero z), Torus.shift_mem_theta s.1.2.1 (Torus.theta_mono (fun x h => le ?_) m) fun x h => ?_⟩
  · simpa [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ z] using nsmul_mem (mem_divide.1 h) n
  obtain ⟨k, e⟩ := a.2 _ i _ (mem_divide.1 h)
  exact ⟨24 * k, by simpa [form_nsmul, form_smul', p.ne'] using e⟩

theorem exists_ne (s : Sec A H f) (n : f ≠ 0) (p : q.Prime) (Λ : Submodule ℤ V) [Λ.IsLattice ℚ] : ∃ a ∈ powAddr q Λ, val A H f a ≠ 0 := by
  contrapose! n
  exact s.differentiable.continuous.ext_on (A.dense_pow Λ p.one_lt) continuous_const (by rintro _ ⟨a, m, rfl⟩; exact val_eq_zero.1 (n a m))

end Sec

def cross (y : ι → ℂ) (g : Fn ι) : Fn ι →ₗ[ℂ] Fn ι := ⟨⟨fun f z => f (z + y) * g (z - y), fun _ _ => by ext; simp [add_mul]⟩, fun _ _ => by ext; simp [mul_assoc]⟩

theorem cross_apply (y z : ι → ℂ) : cross y g f z = f (z + y) * g (z - y) := rfl

theorem cross_mem (h : H.IsHermitian) (a : f ∈ A.theta Λ H) (b : g ∈ A.theta Λ H) (y) : cross y g f ∈ A.theta Λ (H + H) :=
  Torus.square_mem_theta h h a b (y := -y) (by simp [mulVec_neg])

protected theorem Sec.cross (s : Sec A H f) (t : Sec A H g) (y) : Sec A (H + H) (cross y g f) :=
  let ⟨_, l, m⟩ := s.2; let ⟨_, k, n⟩ := t.2
  ⟨s.1.add t.1, _, isLattice_inf l k, cross_mem s.1.2.1 (Torus.theta_mono inf_le_left m) (Torus.theta_mono inf_le_right n) y⟩

theorem tr_cross (a y) : tr A (H + H) a (cross y g f) = cross y (tr A H a g) (tr A H a f) := by
  ext z
  simp only [tr, shift_apply, cross_apply, mul_mul_mul_comm _ (f _), ← Complex.exp_add, herm, add_mulVec, mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub]
  ring_nf

theorem tr_tr_of_mem (h : H.IsHermitian) (m : f ∈ A.theta Λ H) {l} (i : l ∈ Λ) (a) : tr A H l (tr A H a f) = root (A.form H a l) • tr A H a f := by
  rw [tr_comm h, show tr A H l f = f from m.2 l i]

theorem square_mem (h : H.IsHermitian) (a : f ∈ A.theta Λ H) (b : g ∈ A.theta Λ H) (x) : tr A H x f * tr A H (-x) g ∈ A.theta Λ (H + H) := by
  convert Submodule.smul_mem _ (Complex.exp (-π * herm H (A.emb x) (A.emb x))) (cross_mem h a b (A.emb x))
  ext z
  simp [tr, cross_apply, mul_mul_mul_comm _ (f _), ← Complex.exp_add, herm, mulVec_neg]
  ring_nf

theorem cube_mem [Λ.IsLattice ℚ] (p : Pos A H) {k} (a : f ∈ A.theta Λ H) (b : g ∈ A.theta Λ H) (c : k ∈ A.theta Λ H) (x y) :
    tr A H x f * tr A H y g * tr A H (-(x + y)) k ∈ A.theta Λ (H + H + H) := by
  have s {f} (m : f ∈ A.theta Λ H) := Sec.tr ⟨p, Λ, ‹_›, m⟩
  refine ⟨(((s a x).mul (s b y)).mul (s c _)).differentiable, fun l i => ?_⟩
  have e : root (A.form H (-(x + y)) l) * (root (A.form H y l) * root (A.form H x l)) = 1 := by
    rw [← root_add, ← root_add, root_eq_one]; exact ⟨0, by simp [Torus.form, herm, mulVec_add, mulVec_neg]; ring⟩
  change tr A _ l _ = _
  simp only [tr_mul, tr_tr_of_mem p.2.1 a i, tr_tr_of_mem p.2.1 b i, tr_tr_of_mem p.2.1 c i, mul_smul_comm, smul_mul_assoc, smul_smul, e, one_smul]

attribute [irreducible] val root

end SteinbergForms.Abelian.Reduction
