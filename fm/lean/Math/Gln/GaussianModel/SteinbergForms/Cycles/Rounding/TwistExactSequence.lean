import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.CohomologicalFunctor

noncomputable section

namespace SteinbergForms.Round
open CategoryTheory Cx Move Bundles Matrix Function
open Fintype (card)
open scoped NNReal

variable {σ : Type} {𝔅 : Bundles σ} {F G H X A B C Z : Cx 𝔅} {w w' : σ → ℝ} {n n' : ℤ}

namespace Cx

structure Pure (A : Cx 𝔅) (w : σ → ℝ) (n : ℤ) : Prop where
  width (i) : 𝔅.width (A.line i) = w
  deg (i) : A.deg i = n

theorem pure_free (w : σ → ℝ) (a : Type) [Fintype a] [DecidableEq a] (n) : Pure (free (𝔅.O w) a n) w n := ⟨by simp, by simp⟩
theorem pure_unit : Pure 𝔅.unit 0 0 := ⟨by simp, by simp⟩

namespace Pure
variable (a : Pure A w n) (b : Pure B w n) (c : Pure C w n)

include a in
theorem d : A.d = 0 := Matrix.ext fun i j => by_contra fun h => by simpa [a.deg] using (A.d_mem i j).2 h

include a in
theorem tensor (b : Pure B w' n') {u k} (h : w + w' = u := by simp) (e : n + n' = k := by simp) : Pure (A ⊠ B) u k :=
  ⟨by simp [a.width, b.width, h], by simp [a.deg, b.deg, e]⟩

include a in
theorem exists_frame (i) : ∃ f ∈ 𝔅.Hom (A.line i) (𝔅.O w), ∃ g ∈ 𝔅.Hom (𝔅.O w) (A.line i), g * f = 1 ∧ f * g = 1 :=
  𝔅.exists_iso (A.one_mem i) (𝔅.O w).2 (by simp [a.width])

def out (i : A.ι) : 𝔅.R := (a.exists_frame i).choose
def into (i : A.ι) : 𝔅.R := (a.exists_frame i).choose_spec.2.choose

@[simp] theorem into_out (i) : a.into i * a.out i = 1 ∧ a.out i * a.into i = 1 := (a.exists_frame i).choose_spec.2.choose_spec.2

def map : Matrix B.ι A.ι ℤ →+ (A ⟶ B) := .mk' (fun M => hom (.of fun i j => M i j • (b.into i * a.out j))
  (fun i j => ⟨zsmul_mem (𝔅.comp_mem (b.exists_frame i).choose_spec.2.choose_spec.1 (a.exists_frame j).choose_spec.1) _, by simp [a.deg, b.deg]⟩)
    (by simp [a.d, b.d])) fun M N => by ext i j; exact add_smul (M i j) ..

theorem mat_map (M) (i j) : mat (a.map b M) i j = M i j • (b.into i * a.out j) := rfl

@[simp] theorem map_comp (M N) : a.map b M ≫ b.map c N = a.map c (N * M) := by
  ext; simp only [mat_comp, mul_apply, mat_map, smul_mul_smul, mul_assoc, ← mul_assoc (b.out _), into_out, one_mul, Finset.sum_smul]

@[simp] theorem map_one : a.map a 1 = 𝟙 A := by ext i j; by_cases i = j <;> simp [mat_map, *]

include a b in
theorem exists_sum [Nonempty B.ι] : ∃ (p : A.ι → (A ⟶ B)) (q : A.ι → (B ⟶ A)), ∑ i, p i ≫ q i = 𝟙 A := by
  obtain ⟨j⟩ := ‹Nonempty B.ι›
  exact ⟨fun i => a.map b (single j i 1), fun i => b.map a (single i j 1), by simp [← _root_.map_sum, sum_single_one]⟩

end Pure

theorem tensor_add (f : F ⟶ G) (x y : A ⟶ B) : f ⊡ (x + y) = f ⊡ x + f ⊡ y := by ext1; simp [kron_add]

theorem tensor_sum (f : F ⟶ G) {a : Type} (s : Finset a) (x : a → (A ⟶ B)) : f ⊡ (∑ i ∈ s, x i) = ∑ i ∈ s, f ⊡ x i :=
  map_sum (AddMonoidHom.mk' _ (tensor_add f)) x s

end Cx

namespace Theory
variable (K : Theory 𝔅) {K₁ K₂ K₃ : Theory 𝔅} (f : F ⟶ G) (g : G ⟶ H) (x : A ⟶ B) (y : B ⟶ C)

theorem le_left₁ : K.ρ ((f ≫ g) ⊡ x) ≤ K.ρ (f ⊡ x) := by simpa using K.le_left (f ⊡ x) (g ⊡ 𝟙 B)
theorem le_right₁ : K.ρ ((f ≫ g) ⊡ x) ≤ K.ρ (g ⊡ x) := by simpa using K.le_right (f ⊡ 𝟙 A) (g ⊡ x)
theorem le_left₂ : K.ρ (f ⊡ (x ≫ y)) ≤ K.ρ (f ⊡ x) := by simpa using K.le_left (f ⊡ x) (𝟙 G ⊡ y)
theorem le_right₂ : K.ρ (f ⊡ (x ≫ y)) ≤ K.ρ (f ⊡ y) := by simpa using K.le_right (𝟙 F ⊡ x) (f ⊡ y)

theorem le_of_eq₂ {x : A ⟶ B} {y : C ⟶ X} (a : A ⟶ C) (b : X ⟶ B) (e : a ≫ y ≫ b = x) : K.ρ (f ⊡ x) ≤ K.ρ (f ⊡ y) :=
  e ▸ (K.le_right₂ ..).trans (K.le_left₂ ..)

theorem le_tensor_source : K.ρ (f ⊡ x) ≤ (K.tensor A).ρ f := K.le_of_eq₂ f (𝟙 _) x (by simp)
theorem le_tensor_target : K.ρ (f ⊡ x) ≤ (K.tensor B).ρ f := K.le_of_eq₂ f x (𝟙 _) (by simp)

theorem tensor_like (p : Like A B) : K.tensor A = K.tensor B :=
  ext fun _ _ f => (K.le_of_eq₂ f p.map (inv p.map) (by simp)).antisymm (K.le_of_eq₂ f (inv p.map) p.map (by simp))

@[simp] theorem tensor_move (g : Move) : K.tensor (Z.move g) = K.tensor Z := ext fun _ _ f => by
  rw [tensor_ρ, tensor_ρ, K.comm f, K.comm f, ← moveMap_id, move_tensor]

def twist (j : ℤ) (w : σ → ℝ) : Theory 𝔅 := K.tensor (free (𝔅.O w) Unit (-j))

def tw (j : ℤ) (t : ℝ) : Theory 𝔅 := K.twist j fun _ => t

theorem tensor_pure (a : Pure A w n) : K.tensor A = (card A.ι : ℝ≥0) • K.twist (-n) w := ext fun F G f => by
  have b := pure_free (𝔅 := 𝔅) w Unit n
  let e (s : Finset A.ι) := a.map a (diagonal fun i => if i ∈ s then 1 else 0)
  have c s t : e s ≫ e t = e (s ∩ t) := by simp [e, ite_and]
  have o i : K.ρ (f ⊡ e {i}) = (K.twist (-n) w).ρ f := by
    rw [twist, neg_neg, show e {i} = a.map a (single i i 1) by simp [e, ← diagonal_single, ← Pi.single_apply]]
    refine (K.le_of_eq₂ f (a.map b (single () i 1)) (b.map a (single i () 1)) (by simp [a.map_comp b a])).antisymm
      (K.le_of_eq₂ f (b.map a (single i () 1)) (a.map b (single () i 1)) ?_)
    rw [Pure.map_comp, Pure.map_comp, ← b.map_one]; congr 1; simp; rfl
  have s (s) : K.ρ (f ⊡ e s) = s.card * (K.twist (-n) w).ρ f := by
    induction s using Finset.induction with
    | empty => simp [e]
    | insert i s m h =>
      have l := K.frobenius (𝟙 F ⊡ e s) (f ⊡ e (insert i s)) (𝟙 G ⊡ e {i})
      have u := K.add_le (f ⊡ e s) (f ⊡ e {i})
      rw [← tensor_add, show e s + e {i} = e (insert i s) by simp only [e, ← _root_.map_add, diagonal_add]; congr 2; ext; grind] at u
      simp [c, m, show e ∅ = 0 by simp [e]] at l ⊢
      linarith [o i]
  simpa [e, tensor_ρ] using s .univ

theorem tensor_time {t} (a : Pure A (fun _ => t) n) : K.tensor A = (card A.ι : ℝ≥0) • K.tw (-n) t := K.tensor_pure a
theorem twist_tensor (j w) : (K.twist j w).tensor Z = (K.tensor Z).twist j w := tensor_comm ..
@[simp] theorem tw_tensor (j t) : (K.tw j t).tensor Z = (K.tensor Z).tw j t := tensor_comm ..
@[simp] theorem smul_twist (c : ℝ≥0) (j w) : (c • K).twist j w = c • K.twist j w := rfl
@[simp] theorem smul_tw (c : ℝ≥0) (j t) : (c • K).tw j t = c • K.tw j t := rfl

@[simp] theorem twist_twist (j k w w') : (K.twist j w).twist k w' = K.twist (j + k) (w + w') := by
  rw [twist, twist, ← tensor_tensor, K.tensor_pure ((pure_free ..).tensor (pure_free ..) rfl rfl)]; simp [add_comm]

@[simp] theorem twist_zero : K.twist 0 0 = K := by simpa using (K.tensor_pure pure_unit).symm
@[simp] theorem tw_tw (j k s t) : (K.tw j s).tw k t = K.tw (j + k) (s + t) := twist_twist ..
@[simp] theorem tw_zero : K.tw 0 0 = K := K.twist_zero

@[simp] theorem tensor_shift (n) : K.tensor (Z.shift n) = (K.tensor Z).tw n 0 := by
  let p : Like (Z ⊠ free ⟨1, 𝔅.one_mem⟩ Unit (-n)) ((Z.shift n).move left) :=
    { e := Equiv.prodPUnit _, s i := (Z.deg i.1).negOnePow, line _ := by simp, deg _ := rfl
      d i j := by by_cases e : Z.d i.1 j.1 = 0; simp [e]; simp [(Z.d_mem _ _).2 e, Int.negOnePow_add] }
  rw [← K.tensor_move left, ← K.tensor_like p, tensor_tensor, K.tensor_pure (w := 0) (n := -n) ⟨by simp, by simp⟩]
  simp [twist_tensor]; rfl

def Mid (K₁ K₂ K₃ : Theory 𝔅) : Prop := ∀ ⦃F G H : Cx 𝔅⦄ (f : F ⟶ G) (g : G ⟶ H), K₂.ρ (f ≫ g) ≤ K₃.ρ f + K₁.ρ g

theorem Mid.ρ_le (h : Mid K₁ K₂ K₃) (f : F ⟶ G) : K₂.ρ f ≤ K₃.h F + K₁.ρ f := by simpa using h (𝟙 F) f

theorem Mid.tensor (h : Mid K₁ K₂ K₃) (Z) : Mid (K₁.tensor Z) (K₂.tensor Z) (K₃.tensor Z) := fun _ _ _ f g => by
  simpa [tensor_ρ] using h (f ⊡ 𝟙 Z) (g ⊡ 𝟙 Z)

theorem Mid.tw (h : Mid K₁ K₂ K₃) (j t) : Mid (K₁.tw j t) (K₂.tw j t) (K₃.tw j t) := h.tensor _
theorem Mid.smul (h : Mid K₁ K₂ K₃) (c : ℝ≥0) : Mid (c • K₁) (c • K₂) (c • K₃) := fun _ _ _ f g => by simp only [smul_ρ]; grw [h f g, mul_add]

theorem mid_of_exact {x : A ⟶ B} {y : B ⟶ C} (e : Exact x y) : K.ρ ((f ≫ g) ⊡ 𝟙 B) ≤ K.ρ (f ⊡ y) + K.ρ (g ⊡ x) := by
  rw [K.comm, K.comm f, K.comm g]; simpa using K.ghost (e.tensor G) (𝟙 B ⊡ f) (𝟙 B ⊡ g)

theorem mid {x : A ⟶ B} {y : B ⟶ C} (e : Exact x y) : Mid (K.tensor A) (K.tensor B) (K.tensor C) := fun _ _ _ f g =>
  (K.mid_of_exact f g e).trans (add_le_add (le_tensor_target ..) (le_tensor_source ..))

structure Tri (K₁ K₂ K₃ : Theory 𝔅) : Prop where
  fst : Mid (K₃.tw (-1) 0) K₁ K₂
  snd : Mid K₁ K₂ K₃
  trd : Mid K₂ K₃ (K₁.tw 1 0)

theorem Tri.tensor (h : Tri K₁ K₂ K₃) (Z) : Tri (K₁.tensor Z) (K₂.tensor Z) (K₃.tensor Z) :=
  ⟨by simpa using h.fst.tensor Z, h.snd.tensor Z, by simpa using h.trd.tensor Z⟩

theorem Tri.tw (h : Tri K₁ K₂ K₃) (j t) : Tri (K₁.tw j t) (K₂.tw j t) (K₃.tw j t) := h.tensor _
theorem Tri.smul (h : Tri K₁ K₂ K₃) (c : ℝ≥0) : Tri (c • K₁) (c • K₂) (c • K₃) := ⟨h.fst.smul c, h.snd.smul c, h.trd.smul c⟩
theorem Tri.rotate (h : Tri K₁ K₂ K₃) : Tri K₂ K₃ (K₁.tw 1 0) := ⟨by simpa using h.snd, h.trd, by simpa using h.fst.tw 1 0⟩

theorem tri_cone : Tri (K.tensor A) (K.tensor B) (K.tensor (cone x)) :=
  ⟨by simpa using (K.mid (exact_snd x)).tw (-1) 0, K.mid (exact_cokernel₂ x), by simpa using K.mid (exact_glue (cofibre x))⟩

def _root_.SteinbergForms.Round.Cx.Extension (A Z C : Cx 𝔅) : Prop := ∃ δ : C.shift (-1) ⟶ A, Nonempty (Like (cone δ) Z)

structure _root_.SteinbergForms.Round.Cx.Within (A Z : Cx 𝔅) (e : A.ι → Z.ι) : Prop where
  inj : Injective e
  line (i) : Z.line (e i) = A.line i := by intros; rfl
  deg (i) : Z.deg (e i) = A.deg i := by intros; rfl
  d (i j) : Z.d (e i) (e j) = A.d i j := by intros; rfl

theorem tensor_within {a} (p : Within A Z a) (s : Surjective a) : K.tensor A = K.tensor Z :=
  K.tensor_like { e := .ofBijective a ⟨p.inj, s⟩, line := p.line, deg := p.deg, d i j := congrArg _ (p.d i j) }

theorem _root_.SteinbergForms.Round.Cx.Within.exists_cone {a c} (p : Within A Z a) (q : Within C Z c) (n : ∀ i j, a i ≠ c j ∧ Z.d (c j) (a i) = 0)
    (s : ∀ k, (∃ i, a i = k) ∨ ∃ j, c j = k) : Extension A Z C := by
  obtain ⟨e, h⟩ : ∃ e : _ ≃ _, ⇑e = Sum.elim a c := ⟨.ofBijective _ ⟨p.inj.sumElim q.inj fun i j => (n i j).1, fun k => by simpa using s k⟩, rfl⟩
  let δ : C.shift (-1) ⟶ A := hom (Z.d.submatrix a c) (fun i j => by simpa [p.line, p.deg, q.line, q.deg] using Z.d_mem (a i) (c j)) <| by
    ext i j
    have := congrFun₂ Z.square (a i) (c j)
    rw [mul_apply, ← e.sum_comp] at this
    simpa [mul_apply, h, p.d, q.d, eq_neg_iff_add_eq_zero] using this
  let r : Like (cone δ) Z :=
    { e, line := by simp [h, p.line, q.line], deg := by simp [h, p.deg, q.deg]
      d := by rintro (i | i) (j | j) <;> simp [h, p.d, q.d, n]; rfl }
  exact ⟨δ, ⟨r⟩⟩

theorem tri (e : Extension A Z C) : Tri (K.tensor A) (K.tensor Z) (K.tensor C) :=
  have ⟨δ, ⟨r⟩⟩ := e; by simpa [K.tensor_like r] using (K.tri_cone δ).rotate

end Theory

def Cx.Sorted (Z : Cx 𝔅) (wt : Z.ι → ℤ) : Prop := ∀ i j, Z.d i j ≠ 0 → wt j ≤ wt i

theorem Cx.sorted (Z : Cx 𝔅) : Z.Sorted Z.deg := fun i j n => by simp [(Z.d_mem i j).2 n]

abbrev Cx.Sorted.part {wt} (h : Z.Sorted wt) (a b : ℤ) : Cx 𝔅 where
  ι := {i // a ≤ wt i ∧ wt i < b}
  line i := Z.line i
  deg i := Z.deg i
  d := Z.d.submatrix (↑) (↑)
  one_mem i := Z.one_mem i
  d_mem i j := Z.d_mem i j
  square := Matrix.ext fun i j => (Fintype.sum_of_injective _ Subtype.val_injective _ (fun k => Z.d i k * Z.d k j) (fun k m => by_contra fun n =>
    m ⟨⟨k, j.2.1.trans (h _ _ (right_ne_zero_of_mul n)), (h _ _ (left_ne_zero_of_mul n)).trans_lt i.2.2⟩, rfl⟩) fun _ => rfl).trans (congrFun₂ Z.square i j)

namespace Theory
variable (K : Theory 𝔅) {wt : Z.ι → ℤ} (s : Z.Sorted wt) {a b c : ℤ}

theorem _root_.SteinbergForms.Round.Cx.Sorted.extension (l : a ≤ b) (u : b ≤ c) : Extension (s.part b c) (s.part a c) (s.part a b) :=
  Within.exists_cone (a := fun i => ⟨i, l.trans i.2.1, i.2.2⟩) (c := fun i => ⟨i, i.2.1, i.2.2.trans_le u⟩) { inj _ _ := by simp [Subtype.ext_iff] }
    { inj _ _ := by simp [Subtype.ext_iff] } (fun i j => ⟨by grind, by_contra fun n => by have := s j i n; grind⟩) fun k =>
      (le_or_gt b (wt k)).imp (fun h => ⟨⟨k, h, k.2.2⟩, rfl⟩) fun h => ⟨⟨k, k.2.1, h⟩, rfl⟩

theorem tensor_part (h : ∀ i, a ≤ wt i ∧ wt i < b) : K.tensor (s.part a b) = K.tensor Z :=
  K.tensor_within (a := Subtype.val) { inj := Subtype.val_injective } fun i => ⟨⟨i, h i⟩, rfl⟩

theorem tensor_empty (e : IsEmpty Z.ι) (f : F ⟶ G) : (K.tensor Z).ρ f = 0 := by simp [K.tensor_pure (w := 0) (n := 0) ⟨e.elim, e.elim⟩]

end Theory

variable (𝔅) in
structure System where
  I : Type 1
  obj : I → Cx 𝔅
  Step (i j) : (obj i ⟶ obj j) → Prop
  id (i) : Step i i (𝟙 _)
  comp {i j k f g} : Step i j f → Step j k g → Step i k (f ≫ g)

def System.Bound (Φ : System 𝔅) (K : Theory 𝔅) (m : ℝ) : Prop := ∀ i, ∀ ε > 0, ∃ j f, Φ.Step i j f ∧ K.ρ f ≤ m + ε

variable {Φ : System 𝔅} {K K₁ K₂ K₃ : Theory 𝔅} {m m' : ℝ}

theorem Theory.Mid.bound (h : Mid K₁ K₂ K₃) (a : Φ.Bound K₁ m) (b : Φ.Bound K₃ m') : Φ.Bound K₂ (m + m') := fun i ε p =>
  have ⟨j, f, s, l⟩ := b i _ (half_pos p)
  have ⟨k, g, t, u⟩ := a j _ (half_pos p)
  ⟨k, _, Φ.comp s t, by linarith [h f g]⟩

theorem Theory.Mid.vanishes (h : Mid K₁ K₂ K₃) (a : Φ.Bound K₁ 0) (b : Φ.Bound K₃ 0) : Φ.Bound K₂ 0 := by simpa using h.bound a b

namespace System.Bound

theorem of_le (h : ∀ i, K.h (Φ.obj i) ≤ m) : Φ.Bound K m := fun i _ p => ⟨i, _, Φ.id i, by linarith [h i]⟩
theorem mono (h : Φ.Bound K m) (l : m ≤ m') : Φ.Bound K m' := fun i ε p => have ⟨j, f, s, u⟩ := h i ε p; ⟨j, f, s, by linarith⟩

theorem smul (h : Φ.Bound K m) (c : ℝ≥0) : Φ.Bound (c • K) (c * m) := fun i _ p =>
  have ⟨θ, q, l⟩ := exists_pos_mul_lt p (c : ℝ)
  have ⟨j, f, s, u⟩ := h i θ q
  ⟨j, f, s, by grw [Theory.smul_ρ, u]; linarith⟩

theorem of_smul {c : ℝ≥0} (h : Φ.Bound (c • K) m) (n : c ≠ 0) : Φ.Bound K ((c : ℝ)⁻¹ * m) := by simpa [n] using h.smul c⁻¹

theorem part {wt} (s : Z.Sorted wt) (a : ℤ) {m : ℕ → ℝ} :
    ∀ n : ℕ, (∀ r < n, Φ.Bound (K.tensor (s.part (a + r) (a + r + 1))) (m r)) → Φ.Bound (K.tensor (s.part a (a + n))) (∑ r ∈ .range n, m r)
  | 0, _ => .of_le fun _ => (K.tensor_empty ⟨fun i => by have := i.2; omega⟩ _).le
  | n + 1, h => by
    rw [Finset.sum_range_succ_comm, Nat.cast_succ, ← add_assoc]
    exact (K.tri (s.extension (by omega) (by omega))).snd.bound (h n (by omega)) (part s a n fun r l => h r (by omega))

end System.Bound
end SteinbergForms.Round
