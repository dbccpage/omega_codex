import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.FiniteComplexes
import Mathlib.Algebra.Ring.NegOnePow

noncomputable section

namespace SteinbergForms.Round.Cx
open CategoryTheory Matrix Bundles Move

variable {σ : Type} {𝔅 : Bundles σ} {F G H X A B C : Cx 𝔅} {m n : ℤ} {a b c a' b' c' : Type}

theorem move_mul [Fintype b] (g : Move) (x : Matrix a b 𝔅.R) (y : Matrix b c 𝔅.R) : x.map (g • ·) * y.map (g • ·) = (x * y).map (g • ·) := by
  ext; simp [mul_apply, Finset.smul_sum]

abbrev move (g : Move) (F : Cx 𝔅) : Cx 𝔅 where
  ι := F.ι
  line i := g • F.line i
  deg := F.deg
  d := F.d.map (g • ·)
  one_mem i := by simpa using 𝔅.smul_mem g (F.one_mem i)
  d_mem i j := ⟨𝔅.smul_mem g (F.d_mem i j).1, fun n => (F.d_mem i j).2 fun e => by simp [e] at n⟩
  square := by simp [move_mul]

def moveMap (g : Move) (f : F ⟶ G) : F.move g ⟶ G.move g := hom ((mat f).map (g • ·))
  (fun i j => ⟨𝔅.smul_mem g (mat_maps f i j).1, fun n => (mat_maps f i j).2 fun e => by simp [e] at n⟩) (by simp [move_mul, d_mat])

@[simp] theorem mat_moveMap (g : Move) (f : F ⟶ G) : mat (moveMap g f) = (mat f).map (g • ·) := rfl
theorem moveMap_comp (g : Move) (f : F ⟶ G) (h : G ⟶ H) : moveMap g (f ≫ h) = moveMap g f ≫ moveMap g h := by ext1; simp [move_mul]
@[simp] theorem moveMap_id (g : Move) : moveMap g (𝟙 F) = 𝟙 _ := by ext1; simp

def kron (f : Matrix a b 𝔅.R) (g : Matrix a' b' 𝔅.R) : Matrix (a × a') (b × b') 𝔅.R := .of fun i j => left • f i.1 j.1 * right • g i.2 j.2

section
variable (f f' : Matrix a b 𝔅.R) (g g' : Matrix a' b' 𝔅.R)

@[simp] theorem kron_apply (i j) : kron f g i j = left • f i.1 j.1 * right • g i.2 j.2 := rfl

@[simp] theorem kron_mul [Fintype b] [Fintype b'] (x : Matrix b c 𝔅.R) (y : Matrix b' c' 𝔅.R) : kron f g * kron x y = kron (f * x) (g * y) := by
  ext; simp [mul_apply, Finset.smul_sum, Finset.sum_mul_sum, Fintype.sum_prod_type, (𝔅.commute _ _).mul_mul_mul_comm]

@[simp] theorem zero_kron : kron (0 : Matrix a b _) g = 0 := by ext; simp
@[simp] theorem kron_zero : kron f (0 : Matrix a' b' _) = 0 := by ext; simp
@[simp] theorem neg_kron : kron (-f) g = -kron f g := by ext; simp
theorem add_kron : kron (f + f') g = kron f g + kron f' g := by ext; simp [add_mul]
theorem kron_add : kron f (g + g') = kron f g + kron f g' := by ext; simp [mul_add]

@[simp] theorem kron_one [DecidableEq a] [DecidableEq b] : kron (1 : Matrix a a 𝔅.R) (1 : Matrix b b _) = 1 := by
  ext; simp only [kron_apply, one_apply, Prod.ext_iff]; split_ifs <;> simp_all

end

def sgn (F : Cx 𝔅) : Matrix F.ι F.ι 𝔅.R := diagonal fun i => (F.deg i).negOnePow • 1

theorem sgn_maps (F : Cx 𝔅) : F.sgn ∈ maps F F 0 := fun i j => by
  simpa [sgn, diagonal_apply, one_apply, Units.smul_def] using zsmul_mem (F.one_maps i j) (F.deg i).negOnePow

theorem sgn_mul {f} (h : f ∈ maps F G n) : G.sgn * f = n.negOnePow • (f * F.sgn) := by
  ext i j; by_cases e : f i j = 0
  · simp [sgn, e]
  · simp [sgn, (h i j).2 e, Int.negOnePow_add, mul_smul_comm, smul_smul, mul_comm]

theorem kron_mem {f g k} (h : f ∈ maps F G m) (l : g ∈ maps A B n) (e : m + n = k) (i j) :
    kron f g i j ∈ 𝔅.When (G.deg i.1 + B.deg i.2 = F.deg j.1 + A.deg j.2 + k) (left • F.line j.1 * right • A.line j.2) (left • G.line i.1 * right • B.line i.2) :=
  ⟨𝔅.tensor_mem (h _ _).1 (l _ _).1, fun z => by
    have := (h i.1 j.1).2 fun e => by simp [e] at z
    have := (l i.2 j.2).2 fun e => by simp [e] at z
    omega⟩

abbrev tensor (F Z : Cx 𝔅) : Cx 𝔅 where
  ι := F.ι × Z.ι
  line i := left • F.line i.1 * right • Z.line i.2
  deg i := F.deg i.1 + Z.deg i.2
  d := kron F.d 1 + kron F.sgn Z.d
  one_mem i := by simpa using 𝔅.tensor_mem (F.one_mem i.1) (Z.one_mem i.2)
  d_mem i j := add_mem (kron_mem F.d_maps Z.one_maps rfl i j) (kron_mem F.sgn_maps Z.d_maps rfl i j)
  square := by simp [mul_add, add_mul, sgn_mul F.d_maps]

scoped infixl:85 " ⊠ " => tensor

theorem kron_maps {f g} (h : f ∈ maps F G m) (l : g ∈ maps A B 0) : kron f g ∈ maps (F ⊠ A) (G ⊠ B) m := kron_mem h l (add_zero m)

def tensorMap (f : F ⟶ G) (x : A ⟶ B) : F ⊠ A ⟶ G ⊠ B := hom (kron (mat f) (mat x)) (kron_maps (mat_maps f) (mat_maps x)) <| by
  simp [Matrix.mul_add, Matrix.add_mul, sgn_mul (mat_maps f), d_mat]

scoped infixl:85 " ⊡ " => tensorMap

@[simp] theorem mat_tensor (f : F ⟶ G) (x : A ⟶ B) : mat (f ⊡ x) = kron (mat f) (mat x) := rfl
@[simp] theorem tensor_comp (f : F ⟶ G) (g : G ⟶ H) (x : A ⟶ B) (y : B ⟶ C) : f ⊡ x ≫ g ⊡ y = (f ≫ g) ⊡ (x ≫ y) := by ext1; simp
@[simp] theorem tensor_id : 𝟙 F ⊡ 𝟙 A = 𝟙 _ := by ext1; simp
@[simp] theorem zero_tensor (x : A ⟶ B) : (0 : F ⟶ G) ⊡ x = 0 := by ext1; simp
@[simp] theorem tensor_zero (f : F ⟶ G) : f ⊡ (0 : A ⟶ B) = 0 := by ext1; simp
theorem sub_tensor (f g : F ⟶ G) (x : A ⟶ B) : (f - g) ⊡ x = f ⊡ x - g ⊡ x := by ext1; simp [sub_eq_add_neg, add_kron]

theorem null_tensor {f : F ⟶ G} (h : Null f) (Z : Cx 𝔅) : Null (f ⊡ 𝟙 Z) :=
  have ⟨h, m, e⟩ := h
  ⟨kron h 1, kron_maps m Z.one_maps, by simp [e, Matrix.mul_add, Matrix.add_mul, sgn_mul m, add_kron]; abel⟩

macro "entries" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp [sgn, diagonal_apply, one_apply, Int.negOnePow_add, Int.negOnePow_sub, $l,*] <;> try (split_ifs <;> simp_all [add_comm]))

@[simp] theorem move_units (g : Move) (u : ℤˣ) (x : 𝔅.R) : g • u • x = u • g • x := by obtain rfl | rfl := Int.units_eq_one_or u <;> simp

attribute [local simp] mul_smul_comm

@[simps] def fibLike (g : F ⟶ G) (Z : Cx 𝔅) : Like (fib g ⊠ Z) (fib (g ⊡ 𝟙 Z)) where
  e := Equiv.sumProdDistrib ..
  line := by rintro ⟨i | i, _⟩ <;> rfl
  deg := by rintro ⟨i | i, _⟩ <;> simp; omega
  d := by rintro ⟨i | i, _⟩ ⟨j | j, _⟩ <;> entries []

@[simps] def coneLike (g : F ⟶ G) (Z : Cx 𝔅) : Like (cone g ⊠ Z) (cone (g ⊡ 𝟙 Z)) where
  e := Equiv.sumProdDistrib ..
  line := by rintro ⟨i | i, _⟩ <;> rfl
  deg := by rintro ⟨i | i, _⟩ <;> simp; omega
  d := by rintro ⟨i | i, _⟩ ⟨j | j, _⟩ <;> entries []

@[simps] def likeCone (g : F ⟶ G) (Z : Cx 𝔅) (h : Z.d = 0) (k : ∀ i, Z.deg i = 0) : Like (Z ⊠ cone g) (cone (𝟙 Z ⊡ g)) where
  e := Equiv.prodSumDistrib ..
  line := by rintro ⟨_, i | i⟩ <;> rfl
  deg := by rintro ⟨_, i | i⟩ <;> simp [k]
  d := by rintro ⟨_, i | i⟩ ⟨_, j | j⟩ <;> entries [h, k]

theorem Exact.tensor {f : A ⟶ B} {g : B ⟶ C} (h : Exact f g) (Z : Cx 𝔅) : Exact (f ⊡ 𝟙 Z) (g ⊡ 𝟙 Z) where
  null := by simpa using null_tensor h.null Z
  lift v n := by
    obtain ⟨u, p⟩ := h.lift _ (exact_ker g).null
    obtain ⟨w, q⟩ := (exact_ker _).lift v n
    have e : (fibLike g Z).map ≫ ker _ = ker g ⊡ 𝟙 Z := by ext ⟨i, k⟩ ⟨j | j, l⟩ <;> rw [Like.mat_comp] <;> entries []
    refine ⟨w ≫ inv (fibLike g Z).map ≫ u ⊡ 𝟙 Z, ?_⟩
    simpa [sub_tensor, ← e] using add_mem q (comp_null (w ≫ inv (fibLike g Z).map) (null_tensor p Z))

def α : Move := exists_assoc.choose
def τ : Move := exists_swap.choose

section
variable {T : Type} [MulAction Move T] (x : T)

@[simp] theorem alpha_smul_left_smul_left : α • left • left • x = left • x := by simp only [smul_smul, α, exists_assoc.choose_spec]
@[simp] theorem α_lr : α • left • right • x = right • left • x := by simp only [smul_smul, α, exists_assoc.choose_spec]
@[simp] theorem α_r : α • right • x = right • right • x := by simp only [smul_smul, α, exists_assoc.choose_spec]
@[simp] theorem τ_l : τ • left • x = right • x := by simp only [smul_smul, τ, exists_swap.choose_spec]
@[simp] theorem τ_r : τ • right • x = left • x := by simp only [smul_smul, τ, exists_swap.choose_spec]

end

@[simps] def assoc (F A B : Cx 𝔅) : Like ((F ⊠ A ⊠ B).move α) (F ⊠ (A ⊠ B)) where
  e := Equiv.prodAssoc ..
  line i := by simp [mul_assoc]
  deg i := by simp [add_assoc]
  d := by
    rintro ⟨⟨i, a⟩, b⟩ ⟨⟨j, c⟩, e⟩
    by_cases i = j <;> by_cases a = c <;> by_cases b = e <;>
      simp [sgn, diagonal_apply, one_apply, Int.negOnePow_add, add_assoc, *] <;> simp [smul_smul, mul_comm (G := ℤˣ)]

theorem assoc_comm {F' A' B' : Cx 𝔅} (f : F ⟶ F') (x : A ⟶ A') (y : B ⟶ B') :
    (assoc F A B).map ≫ f ⊡ (x ⊡ y) = moveMap α (f ⊡ x ⊡ y) ≫ (assoc F' A' B').map := Like.comm _ _ _ _ fun _ _ => by simp [mul_assoc]

@[simps] def swap (F A : Cx 𝔅) : Like ((F ⊠ A).move τ) (A ⊠ F) where
  e := Equiv.prodComm ..
  s i := (F.deg i.1 * A.deg i.2).negOnePow
  line i := by simp [mul_comm]
  deg i := by simp [add_comm]
  d := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.add_apply, map_apply, smul_add]; rw [add_comm]; congr 1
    · by_cases e : F.d i j = 0 <;> by_cases a = b <;> simp [sgn, *]
      simp [(F.d_mem i j).2 e, add_mul, Int.negOnePow_add, mul_smul]
    · by_cases e : A.d a b = 0 <;> by_cases i = j <;> simp [sgn, *]
      simp [(A.d_mem a b).2 e, mul_add, Int.negOnePow_add, smul_smul, mul_assoc]

variable (𝔅) in
abbrev _root_.SteinbergForms.Round.Bundles.O (w : σ → ℝ) : {L // 1 ∈ 𝔅.Hom L L} := ⟨_, (𝔅.exists_line w).choose_spec.1⟩

@[simp] theorem width_O (w : σ → ℝ) : 𝔅.width (𝔅.exists_line w).choose = w := (𝔅.exists_line w).choose_spec.2

abbrev free (L : {L // 1 ∈ 𝔅.Hom L L}) (a : Type) [Fintype a] [DecidableEq a] (n : ℤ) : Cx 𝔅 :=
  ⟨a, fun _ => L, fun _ => n, 0, fun _ => L.2, fun _ _ => zero_mem _, by simp⟩

variable (𝔅) in
abbrev _root_.SteinbergForms.Round.Bundles.unit : Cx 𝔅 := free ⟨1, 𝔅.one_mem⟩ Unit 0

structure Undoes (g : Move) (F : Cx 𝔅) : Prop where
  line (i) : g • left • F.line i = F.line i
  d (i j) : g • left • F.d i j = F.d i j

theorem eventually_mat (f : Matrix F.ι G.ι 𝔅.R) : ∀ᶠ g in back, ∀ i j, g • left • f i j = f i j := by
  simpa using fun i j => (𝔅.fixed (f i j)).back

theorem eventually_undoes (F : Cx 𝔅) : ∀ᶠ g in back, Undoes g F := by
  filter_upwards [eventually_mat F.d, Filter.eventually_all.2 fun i => (𝔅.fixed_line (F.line i)).back] with g h k using ⟨k, h⟩

@[simps] def Undoes.like {g} (h : Undoes g F) : Like ((F ⊠ 𝔅.unit).move g) F where
  e := Equiv.prodPUnit _
  line i := by simp [h.line]
  deg i := by simp
  d i j := by simp [h.d]

@[simps] def unitLike (F : Cx 𝔅) : Like (F ⊠ 𝔅.unit) (F.move left) where
  e := Equiv.prodPUnit _
  line i := by simp
  deg i := by simp
  d i j := by simp

end SteinbergForms.Round.Cx
