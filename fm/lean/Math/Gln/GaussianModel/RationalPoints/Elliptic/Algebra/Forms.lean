import Gln.GaussianModel.RationalPoints.Elliptic.GroupLaw.GaussianMultiplication

noncomputable section
namespace GaussianFoundations.Points
open Variety Submodule
variable {k : Type} [Field k] {ι κ X Y : Type} {β : Type*} [Variety k X] [Variety k Y]

theorem exists_pencil_eq_one : ∀ p : M k, ∃ a, pen p a = 1
  | .zero => ⟨1, rfl⟩
  | .some .. => ⟨0, rfl⟩

theorem exists_coord_eq_one : ∀ p : M k, ∃ a, coord p a = 1
  | .zero => ⟨2, rfl⟩
  | .some .. => ⟨0, rfl⟩

@[simp] theorem pencil_ne_zero (p : M k) : pen p ≠ 0 := fun h => by simpa [h] using exists_pencil_eq_one p
@[simp] theorem coord_ne_zero (p : M k) : coord p ≠ 0 := fun h => by simpa [h] using exists_coord_eq_one p

theorem coord_eq_pencil_mul : ∀ p : M k, coord p 0 = pen p 0 ^ 2 ∧ coord p 1 = pen p 0 * pen p 1 ∧ coord p 2 = pen p 1 ^ 2
  | .zero | .some .. => by simp [coord, pen]

theorem coord_three_sq : ∀ p : M k, coord p 3 ^ 2 = pen p 0 * pen p 1 ^ 3 - pen p 0 ^ 3 * pen p 1
  | .zero => by simp [coord, pen]
  | .some _ _ h => by simpa [coord, pen] using curve_equation.1 h.1

theorem Variety.nonempty (X : Type) [Variety k X] : Nonempty X := ⟨proj.symm 0⟩

theorem chart_eq [Fintype (Idx X)] (c) (p : X) : chart c p = ∏ j, pen (proj p j) (c j) := finprod_eq_prod_of_fintype _

theorem exists_chart (p : X) : ∃ c, chart c p = 1 := by
  choose c h using exists_pencil_eq_one (k := k)
  exact ⟨fun j => c (proj p j), by simp [chart, h]⟩

@[simp] theorem uniform_zero : uniform X 0 = 0 := by ext; rfl
theorem uniform_add (m n) : uniform X (m + n) = uniform X m + uniform X n := by ext; rfl
@[simp] theorem smul_uniform (m n : ℕ) : m • uniform X n = uniform X (m * n) := by ext; rfl

namespace IsForm
variable {d e : Idx X →₀ ℕ} {f g : X → k}

theorem cast (h : IsForm d f) (q : d = e) : IsForm e f := q ▸ h
theorem congr (h : IsForm d f) (q : ∀ p, f p = g p) : IsForm d g := funext q ▸ h
theorem const_mul (h : IsForm d f) (c : k) : IsForm d fun p => c * f p := ((const c).mul h).cast (zero_add d)
theorem mul_const (h : IsForm d f) (c : k) : IsForm d fun p => f p * c := (h.mul (const c)).cast (add_zero d)
protected theorem neg (h : IsForm d f) : IsForm d fun p => -f p := by simpa using h.const_mul (-1)
protected theorem sub (h : IsForm d f) (h' : IsForm d g) : IsForm d fun p => f p - g p := by simpa [sub_eq_add_neg] using h.add h'.neg

protected theorem sum {s : Finset β} {f : β → X → k} (h : ∀ b ∈ s, IsForm d (f b)) : IsForm d fun p => ∑ b ∈ s, f b p := by
  simpa only [Finset.sum_fn] using Finset.sum_induction f (IsForm d) (fun _ _ => add) (zero d) h

protected theorem prod {s : Finset β} {d : β → Idx X →₀ ℕ} {f : β → X → k} (h : ∀ b ∈ s, IsForm (d b) (f b)) :
    IsForm (∑ b ∈ s, d b) fun p => ∏ b ∈ s, f b p := by
  induction s using Finset.cons_induction with
  | empty => exact const 1
  | cons a s n ih => rw [Finset.forall_mem_cons] at h; simpa only [Finset.sum_cons, Finset.prod_cons] using h.1.mul (ih h.2)

protected theorem pow (h : IsForm d f) (n : ℕ) : IsForm (n • d) fun p => f p ^ n := by simpa using IsForm.prod (s := .range n) fun _ _ => h

protected theorem coord (j : Idx X) (a) : IsForm (.single j 2) fun p : X => coord (proj p j) a := by
  have h a b := ((IsForm.pen j a).mul (.pen j b)).cast (Finsupp.single_add j 1 1).symm
  fin_cases a
  · simpa [coord_eq_pencil_mul, sq] using h 0 0
  · simpa [coord_eq_pencil_mul] using h 0 1
  · simpa [coord_eq_pencil_mul, sq] using h 1 1
  · exact .y j

protected theorem chart (c : Idx X → Fin 2) : IsForm (uniform X 1) (chart c) := by
  classical
  have := Fintype.ofFinite (Idx X)
  exact ((IsForm.prod fun j _ => .pen j (c j)).congr fun p => (chart_eq c p).symm).cast (by ext; simp [Finsupp.single_apply])

theorem chart_pow (c : Idx X → Fin 2) (n : ℕ) : IsForm (uniform X n) fun p => chart c p ^ n := by simpa using (IsForm.chart c).pow n

protected theorem act [Finite ι] {A : X → Matrix κ ι k} {u : X → ι → k} {a} (h : ∀ i, IsForm d (A · a i)) (h' : ∀ i, IsForm e (u · i)) :
    IsForm (d + e) fun p => act (A p) (u p) a := by
  have := Fintype.ofFinite ι
  simpa only [act_apply, smul_eq_mul] using IsForm.sum fun i _ => (h i).mul (h' i)

theorem const_act [Finite ι] {u : X → ι → k} (h : ∀ i, IsForm d (u · i)) (f : Matrix κ ι k) (a) : IsForm d fun p => act f (u p) a :=
  (IsForm.act (A := fun _ => f) (fun _ => const _) h).cast (zero_add d)

theorem act_const [Finite ι] {A : X → Matrix κ ι k} {a} (h : ∀ i, IsForm d (A · a i)) (v : ι → k) : IsForm d fun p => act (A p) v a :=
  (IsForm.act (u := fun _ => v) h fun _ => const _).cast (add_zero d)

protected theorem det [Fintype ι] [DecidableEq ι] {A : X → Matrix ι ι k} {d : ι → Idx X →₀ ℕ} (h : ∀ a i, IsForm (d a) (A · a i)) :
    IsForm (∑ a, d a) fun p => (A p).det := by
  simp only [Matrix.det_apply']
  exact .sum fun σ _ => .const_mul ((IsForm.prod fun i _ => h (σ i) i).cast (Equiv.sum_comp σ d)) _

protected theorem eval {u : X → ι → k} (h : ∀ i, IsForm d (u · i)) {F : MvPolynomial ι k} {n} (hF : F.IsHomogeneous n) :
    IsForm (n • d) fun p => F.eval (u p) := by
  simp only [MvPolynomial.eval_eq]
  refine .sum fun m hm => .const_mul ((IsForm.prod fun i _ => (h i).pow (m i)).cast ?_) _
  rw [← Finset.sum_smul, ← hF.degree_eq_sum_deg_support hm]

theorem subst {φ : Y → X} (e : (Idx X →₀ ℕ) →+ Idx Y →₀ ℕ) (hp : ∀ j a, IsForm (e (.single j 1)) fun p => Points.pen (proj (φ p) j) a)
    (hy : ∀ j, IsForm (e (.single j 2)) fun p => coord (proj (φ p) j) 3) (h : IsForm d f) : IsForm (e d) fun p => f (φ p) := by
  induction h with
  | const c => simpa using const c
  | zero => exact zero _
  | pen j a => exact hp j a
  | y j => exact hy j
  | add _ _ h h' => exact h.add h'
  | mul _ _ h h' => simpa using h.mul h'

protected theorem comp {φ : Y → X} (h : IsForm d f) (e : Idx X → Idx Y) (q : ∀ p j, proj (φ p) j = proj p (e j)) :
    IsForm (d.mapDomain e) fun p => f (φ p) :=
  h.subst (Finsupp.mapDomain.addMonoidHom e) (fun j a => by simpa [q] using pen (e j) a) fun j => by simpa [q] using y (e j)

theorem box {e : Idx Y →₀ ℕ} {g : Y → k} (h : IsForm d f) (h' : IsForm e g) : IsForm (X := X × Y) (d.sumElim e) fun p => f p.1 * g p.2 :=
  ((h.comp (Y := X × Y) (φ := Prod.fst) Sum.inl fun _ _ => rfl).mul (h'.comp (Y := X × Y) (φ := Prod.snd) Sum.inr fun _ _ => rfl)).cast
    (Finsupp.sumElim_eq_add d e).symm

theorem exists_eq_one (d : Idx X →₀ ℕ) (p : X) : ∃ f, IsForm d f ∧ f p = 1 := by
  choose c h using exists_pencil_eq_one (k := k)
  exact ⟨_, (IsForm.prod (s := d.support) fun j _ => (pen j (c (proj p j))).pow (d j)).cast (by simpa [Finsupp.sum] using d.sum_single), by simp [h]⟩

end IsForm

theorem Homog.const (v : ι → k) : Homog fun _ : X => v := ⟨0, fun _ => .const _⟩
protected theorem Homog.coord (j : Idx X) : Homog fun p : X => coord (proj p j) := ⟨_, IsForm.coord j⟩
protected theorem Homog.pen (j : Idx X) : Homog fun p : X => pen (proj p j) := ⟨_, IsForm.pen j⟩
protected theorem Homog.act [Finite ι] {u : X → ι → k} (h : Homog u) (f : Matrix κ ι k) : Homog fun p => act f (u p) :=
  h.imp fun _ h => IsForm.const_act h f

def forms (d : Idx X →₀ ℕ) : Submodule k (X → k) := ⟨⟨⟨{f | IsForm d f}, IsForm.add⟩, .zero d⟩, fun c _ h => IsForm.const_mul h c⟩

@[simp] theorem mem_forms {d : Idx X →₀ ℕ} {f} : f ∈ forms d ↔ IsForm d f := .rfl

def coordinateMonomial (m : ℕ × ℕ × ℕ) (p : M k) : k := pen p 0 ^ m.1 * pen p 1 ^ m.2.1 * coord p 3 ^ m.2.2

def coordinateMonomialDegree (m : ℕ × ℕ × ℕ) : ℕ := m.1 + m.2.1 + 2 * m.2.2

theorem IsForm.monomial [Fintype (Idx X)] {d : Idx X →₀ ℕ} {m : Idx X → ℕ × ℕ × ℕ} (h : ∀ j, coordinateMonomialDegree (m j) = d j) :
    IsForm d fun p : X => ∏ j, coordinateMonomial (m j) (proj p j) := by
  classical
  refine (IsForm.prod fun j _ => (((IsForm.pen j 0).pow _).mul ((IsForm.pen j 1).pow _)).mul ((IsForm.y j).pow _)).cast ?_
  ext j; simp [Finsupp.single_apply, Finset.sum_add_distrib, ← h, coordinateMonomialDegree, mul_comm]

theorem IsForm.mem_of_monomials [Fintype (Idx X)] {d : Idx X →₀ ℕ} {f : X → k} (h : IsForm d f) {A : Submodule k (X → k)}
    (hA : ∀ m : Idx X → ℕ × ℕ × ℕ, (∀ j, coordinateMonomialDegree (m j) = d j) → (fun p => ∏ j, coordinateMonomial (m j) (proj p j)) ∈ A) : f ∈ A := by
  classical
  have one (j : Idx X) m (p : X) : ∏ l, coordinateMonomial (if j = l then m else 0) (proj p l) = coordinateMonomial m (proj p j) := by
    rw [Fintype.prod_eq_single j fun l n => by simp [n.symm, coordinateMonomial]]; simp
  induction h generalizing A with
  | const c => simpa [coordinateMonomial, Pi.smul_def] using A.smul_mem c (hA 0 fun _ => rfl)
  | zero => exact A.zero_mem
  | pen j a =>
    have := hA (fun l => if j = l then (1 - a, a, 0) else 0) fun l => by rw [Finsupp.single_apply]; split <;> fin_cases a <;> rfl
    simp only [one] at this
    fin_cases a <;> simpa [coordinateMonomial] using this
  | y j =>
    have := hA (fun l => if j = l then (0, 0, 1) else 0) fun l => by rw [Finsupp.single_apply]; split <;> rfl
    simp only [one] at this
    simpa [coordinateMonomial] using this
  | add _ _ h h' => exact A.add_mem (h hA) (h' hA)
  | @mul d e f g _ _ h h' =>
    refine h (A := A.comap (.mulRight k g)) fun m hm => h' (A := A.comap (.mulLeft k _)) fun n hn => ?_
    rw [mem_comap]
    convert hA (m + n) fun j => by simp [← hm, ← hn, coordinateMonomialDegree]; ring
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, ← Finset.prod_mul_distrib]
    congr! 1; simp [coordinateMonomial]; ring

theorem IsForm.mem_of_boxes {d : Idx X →₀ ℕ} {e : Idx Y →₀ ℕ} {F : X × Y → k} (h : IsForm (X := X × Y) (d.sumElim e) F)
    {A : Submodule k (X × Y → k)} (hA : ∀ f g, IsForm d f → IsForm e g → (fun p => f p.1 * g p.2) ∈ A) : F ∈ A := by
  have := Fintype.ofFinite (Idx X)
  have := Fintype.ofFinite (Idx Y)
  let : Fintype (Idx (X × Y)) := instFintypeSum ..
  refine h.mem_of_monomials fun m hm => ?_
  convert hA _ _ (.monomial fun j => hm (Sum.inl j)) (.monomial fun j => hm (Sum.inr j)) using 2
  exact Fintype.prod_sum_type _

instance (d : Idx X →₀ ℕ) : FiniteDimensional k (forms d) := by
  have := Fintype.ofFinite (Idx X)
  have fin : {m : Idx X → ℕ × ℕ × ℕ | ∀ j, coordinateMonomialDegree (m j) = d j}.Finite := Set.Finite.pi' (t := fun j => {m | coordinateMonomialDegree m = d j}) fun j =>
    (Set.finite_Iic (d j, d j, d j)).subset fun m h => by simp [coordinateMonomialDegree, Prod.le_def] at *; omega
  have := FiniteDimensional.span_of_finite k (fin.image fun m (p : X) => ∏ j, coordinateMonomial (m j) (proj p j))
  exact finiteDimensional_of_le (S₂ := span k ((fun (m : Idx X → ℕ × ℕ × ℕ) (p : X) => ∏ j, coordinateMonomial (m j) (proj p j)) '' {m | ∀ j, coordinateMonomialDegree (m j) = d j}))
    (fun f h => h.mem_of_monomials fun m hm => subset_span ⟨m, hm, rfl⟩)

def coordWord {n : ℕ} (p : X) (w : Idx X × Fin n → Fin 4) : k := ∏ᶠ l, coord (proj p l.1) (w l)

@[simp] theorem coordWord_ne_zero {n} (p : X) : coordWord (n := n) p ≠ 0 := fun e => by
  choose c h using exists_coord_eq_one (k := k)
  simpa [coordWord, h] using congrFun e fun l => c (proj p l.1)

protected theorem IsForm.coordWord {n} (w : Idx X × Fin n → Fin 4) : IsForm (uniform X (2 * n)) (coordWord · w) := by
  classical
  have := Fintype.ofFinite (Idx X)
  simp only [coordWord, finprod_eq_prod_of_fintype]
  exact (IsForm.prod fun l _ => .coord l.1 (w l)).cast (by ext; simp [Fintype.sum_prod_type, Finsupp.single_apply, mul_comm])

theorem coordinateMonomial_even {n : ℕ} {m} (h : coordinateMonomialDegree m = 2 * n) : ∃ w : Fin n → Fin 4, ∀ p : M k, coordinateMonomial m p = ∏ l, coord p (w l) := by
  induction n generalizing m with
  | zero => simp_all [coordinateMonomialDegree, coordinateMonomial]
  | succ n ih =>
    suffices ∃ a m', coordinateMonomialDegree m' = 2 * n ∧ ∀ p : M k, coordinateMonomial m p = coord p a * coordinateMonomial m' p by
      obtain ⟨a, m', h, e⟩ := this
      obtain ⟨w, e'⟩ := ih h
      exact ⟨Fin.cons a w, by simp [e, e', Fin.prod_univ_succ]⟩
    simp only [coordinateMonomialDegree, coordinateMonomial] at h ⊢
    match m with
    | (a, b, c + 1) => exact ⟨3, (a, b, c), by grind, fun p => by ring⟩
    | (a + 2, b, c) => exact ⟨0, (a, b, c), by grind, fun p => by simp only [coord_eq_pencil_mul]; ring⟩
    | (a, b + 2, c) => exact ⟨2, (a, b, c), by grind, fun p => by simp only [coord_eq_pencil_mul]; ring⟩
    | (a + 1, b + 1, c) => exact ⟨1, (a, b, c), by grind, fun p => by simp only [coord_eq_pencil_mul]; ring⟩
    | (0, 0, 0) | (1, 0, 0) | (0, 1, 0) => grind

theorem IsForm.exists_coordWord [Fintype (Idx X)] [DecidableEq (Idx X)] {n} {f : X → k} (h : IsForm (uniform X (2 * n)) f) :
    ∃ c : (Idx X × Fin n → Fin 4) → k, ∀ p, f p = ∑ w, c w * coordWord p w := by
  have : f ∈ span k (.range fun w p => coordWord (n := n) p w) := h.mem_of_monomials fun m hm => by
    choose w e using fun j => coordinateMonomial_even (k := k) (n := n) (hm j)
    exact subset_span ⟨w.uncurry, by simp [e, coordWord, finprod_eq_prod_of_fintype, Fintype.prod_prod_type]⟩
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun k).1 this
  exact ⟨c, by simp⟩

end GaussianFoundations.Points
