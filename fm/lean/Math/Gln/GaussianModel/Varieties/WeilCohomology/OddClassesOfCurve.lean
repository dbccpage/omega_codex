import Gln.GaussianModel.Varieties.WeilCohomology.LimitOfTheories

noncomputable section
namespace GaussianVarieties.Weil.Theory
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Quaternion Complex

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {T : Theory ℝ C} {E W X Y : C}

def parts (a b : T.A X) : T.complex.A X := (1 ⊗ₜ a + I ⊗ₜ b : TensorProduct ℝ ℂ _)

def bar : T.complex.A X →+* T.complex.A X := (Algebra.TensorProduct.map conjAe.toAlgHom (.id ℝ (T.A X))).toRingHom

section
variable (a b c d : T.A X)
set_option backward.isDefEq.respectTransparency false

theorem tmul_eq (z : ℂ) : z ⊗ₜ a = parts (z.re • a) (z.im • a) := by
  simp only [parts, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]; simp

@[simp] theorem parts_add : parts a b + parts c d = parts (a + c) (b + d) := by simp only [parts, TensorProduct.tmul_add]; exact add_add_add_comm ..

@[simp] theorem parts_inj : parts a b = parts c d ↔ a = c ∧ b = d := by
  refine ⟨fun h => ?_, by simp +contextual⟩
  have e (f : ℂ →ₗ[ℝ] ℝ) := congrArg (TensorProduct.lift (LinearMap.lsmul ℝ (T.A X) ∘ₗ f)) h
  exact ⟨by simpa [parts] using e reLm, by simpa [parts] using e imLm⟩

theorem exists_parts (x : T.complex.A X) : ∃ a b, x = parts a b := by
  change TensorProduct ℝ ℂ _ at x
  induction x with
  | tmul => exact ⟨_, _, tmul_eq ..⟩
  | add _ _ p q => obtain ⟨⟨_, _, rfl⟩, _, _, rfl⟩ := And.intro p q; exact ⟨_, _, parts_add ..⟩

theorem parts_zero : (0 : T.complex.A X) = parts 0 0 := by simp [parts]
theorem parts_one : (1 : T.complex.A X) = parts 1 0 := by simp [parts]; rfl
@[simp] theorem parts_eq_zero : parts a b = 0 ↔ a = 0 ∧ b = 0 := by rw [parts_zero, parts_inj]
@[simp] theorem parts_neg : -parts a b = parts (-a) (-b) := neg_eq_of_add_eq_zero_left (by simp)
@[simp] theorem parts_sub : parts a b - parts c d = parts (a - c) (b - d) := by simp [sub_eq_add_neg]

@[simp] theorem parts_smul (z : ℂ) : z • parts a b = parts (z.re • a - z.im • b) (z.im • a + z.re • b) :=
  (smul_add ..).trans <| (congrArg₂ (· + ·) (tmul_eq a (z * 1)) (tmul_eq b (z * I))).trans <| (parts_add ..).trans (by simp [sub_eq_add_neg])

@[simp] theorem parts_mul : parts a b * parts c d = parts (a * c - b * d) (a * d + b * c) := by
  change ((1 : ℂ) ⊗ₜ[ℝ] a + I ⊗ₜ b) * (1 ⊗ₜ c + I ⊗ₜ d) = 1 ⊗ₜ _ + I ⊗ₜ _
  rw [add_mul, mul_add, mul_add]; repeat erw [Algebra.TensorProduct.tmul_mul_tmul]
  simp [TensorProduct.tmul_sub, TensorProduct.tmul_add, TensorProduct.neg_tmul]; abel

@[simp] theorem pull_parts (f : W ⟶ X) : T.complex.pull f (parts a b) = parts (T.pull f a) (T.pull f b) := map_add ..
@[simp] theorem int_parts (a b : T.A (X ⊗ Y)) : T.complex.int (parts a b) = parts (T.int a) (T.int b) := map_add ..
@[simp] theorem chi_parts : T.complex.chi (parts a b) = T.chi a + I * T.chi b := (map_add ..).trans congr($(one_mul _) + _)
theorem Δ_parts : T.complex.Δ X = parts (T.Δ X) 0 := by simp [parts]; rfl
@[simp] theorem bar_parts : bar (parts a b) = parts a (-b) := (map_add ..).trans <|
  show starRingEnd ℂ 1 ⊗ₜ[ℝ] a + starRingEnd ℂ I ⊗ₜ b = _ + _ by simp [TensorProduct.neg_tmul, TensorProduct.tmul_neg]

end

def units : Fin 4 → ℍ := ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

variable (T E) in
structure Curve where
  o : T.A E
  j : ℍ →ₗ[ℝ] T.A (E ⊗ E)
  Δ_eq : T.Δ E = T.pull (fst ..) o + T.pull (snd ..) o + j 1
  o_mul (u) : T.pull (fst ..) o * j u = 0
  swap (u) : T.pull (lift (snd ..) (fst ..)) (j u) = j (star u)
  chi_j (u) : T.chi (T.pull (lift (𝟙 E) (𝟙 E)) (j u)) = -2 * u.re
  int_j (u x) : T.int (j u * T.pull (snd ..) x) = 0
  fierz {W : C} (p q r s : W ⟶ E) (u v) : T.pull (lift p q) (j u) * T.pull (lift r s) (j v) =
    (-2⁻¹ : ℝ) • ∑ i, T.pull (lift p r) (j (units i)) * T.pull (lift q s) (j (v * units i * star u))
  Δ_mem (X : C) : T.Δ X ∈ T.through E X

namespace Curve
variable (K : T.Curve E)

def re (i j : Bool) : ℍ := ⟨(sg i - sg j) / 4, 0, (1 + sg i * sg j) / 4, 0⟩
def im (i j : Bool) : ℍ := ⟨0, (1 - sg i * sg j) / 4, 0, -(sg i + sg j) / 4⟩

theorem re_im (i j k l) (u : ℍ) :
    (-2⁻¹ : ℝ) • (re k l * u * star (re i j)) - (-2⁻¹ : ℝ) • (im k l * u * star (im i j)) = -((star u * re i k).re • re j l - (star u * im i k).re • im j l) ∧
    (-2⁻¹ : ℝ) • (im k l * u * star (re i j)) + (-2⁻¹ : ℝ) • (re k l * u * star (im i j)) = -((star u * re i k).re • im j l + (star u * im i k).re • re j l) := by
  have h : ∀ i, (sg i : ℝ) ^ 2 = 1 := by simp [sg]
  have := h i; have := h j; have := h k; have := h l; clear h
  constructor <;> ext <;> simp <;> simp only [re, im] <;> grind

theorem expand {M : Type*} [AddCommGroup M] [Module ℝ M] (f : ℍ →ₗ[ℝ] M) :
    ∃ a b c d, ∀ u, f u = u.re • a + u.imI • b + u.imJ • c + u.imK • d :=
  ⟨f (units 0), f (units 1), f (units 2), f (units 3), fun u => by simp only [← map_smul, ← map_add]; congr 1; ext <;> simp [units]⟩

theorem m_mul (i j k l) (p q r s : W ⟶ E) : letI m i j (p q : W ⟶ E) := parts (T.pull (lift p q) (K.j (re i j))) (T.pull (lift p q) (K.j (im i j)))
    m i j p q * m k l r s = -(m i k p r * m j l q s) := by
  have e (u v) : T.pull (lift p r) (K.j u) * T.pull (lift q s) (K.j v) =
      ∑ i, T.pull (lift p r) (K.j (units i)) * T.pull (lift q s) (K.j ((star (units i) * u).re • v)) := by
    obtain ⟨a, b, c, d, e⟩ := expand K.j
    simp [e u, e (units _), Fin.sum_univ_four]; simp [units, add_mul]
  simp only [parts_mul, parts_neg, parts_inj, K.fierz p q r s, e (re _ _), e (im _ _), Finset.smul_sum, ← mul_smul_comm, ← map_smul,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← mul_sub, ← mul_add, ← mul_neg, ← map_sub, ← map_add, ← map_neg]
  simp only [mul_smul_comm, re_im, and_self]

def super : Super E where
  toTheory := T.complex
  m i j p q := parts (T.pull (lift p q) (K.j (re i j))) (T.pull (lift p q) (K.j (im i j)))
  pull_m := by simp
  m_swap i j p q := by
    have (u : ℍ) : T.pull (lift q p) (K.j u) = T.pull (lift p q) (K.j (star u)) := by simp [← K.swap]
    simp only [parts_neg, this, ← map_neg]
    congr 3 <;> ext <;> simp <;> simp only [re, im] <;> ring
  m_mul := K.m_mul
  chi_m := by simp only [chi_parts, K.chi_j]; norm_num [re, im, sg]
  int_m i j x := by obtain ⟨a, b, rfl⟩ := exists_parts x; simp [K.int_j]
  Δ_curve := ⟨parts K.o 0, by obtain ⟨a, b, c, d, e⟩ := expand K.j; simp only [Δ_parts, e]; simp [re, im, sg]; rw [K.Δ_eq, e]; simp; module⟩
  Δ_mem X := by
    rw [Δ_parts]
    refine Submodule.span_induction (p := fun x _ => parts x 0 ∈ T.complex.through E X) ?_ (by simp [← parts_zero])
      (fun _ _ _ _ a b => by simpa using add_mem a b) (fun c _ _ a => by simpa [-Complex.coe_smul] using Submodule.smul_mem _ (c : ℂ) a) (K.Δ_mem X)
    exact fun _ ⟨u, v, e⟩ => Submodule.subset_span ⟨parts u 0, parts v 0, by simpa⟩
  conj := bar
  conj_smul c x := by obtain ⟨a, b, rfl⟩ := exists_parts x; simp [add_comm]
  conj_conj x := by obtain ⟨a, b, rfl⟩ := exists_parts x; simp
  pull_conj f x := by obtain ⟨a, b, rfl⟩ := exists_parts x; simp
  chi_conj x := by obtain ⟨a, b, rfl⟩ := exists_parts x; simp
  conj_m i j p q := by obtain ⟨a, b, c, d, e⟩ := expand K.j; simp only [e]; cases i <;> cases j <;> norm_num [re, im, sg]

set_option backward.isDefEq.respectTransparency false

theorem hodge {ω : T.A X} {d : ℕ} (nil : ω ^ (d + 1) = 0)
    (even : ∀ n x, ω ^ (n + 1) * x = 0 → letI q := T.chi (x * (ω ^ n * x)); 0 ≤ (-1) ^ ((d - n) / 2) * q ∧ q = (-1) ^ (d + n) * q)
    (odd : ∀ n u, T.pull (snd ..) K.o * u = 0 → T.pull (fst X E) ω ^ (n + 1) * u = 0 →
      letI q := -T.chi (u * (T.pull (fst ..) ω ^ n * u)); 0 ≤ (-1) ^ ((d - n) / 2) * q ∧ -q = (-1) ^ (d + n) * q) : K.super.Hodge (parts ω 0) d := by
  have pow (n) : parts ω 0 ^ n = parts (ω ^ n) 0 := by induction n <;> simp [parts_one, pow_succ, *]
  refine .of_parts (T := K.super) (o := parts K.o 0) ((bar_parts ..).trans (by simp)) ((pow _).trans ((parts_eq_zero ..).2 ⟨nil, rfl⟩)) ?_ ?_ <;> dsimp +instances only [super]
  · intro W i j p q
    simp [show ∀ u, T.pull p K.o * T.pull (lift p q) (K.j u) = 0 from fun u => by simpa using congr(T.pull (lift p q) $(K.o_mul u))]
  intro n x u p q o
  obtain ⟨⟨a, b, rfl⟩, u, v, rfl⟩ := And.intro (exists_parts x) (exists_parts u)
  simp [pow] at o p q ⊢
  obtain ⟨a, b, u, v⟩ := And.intro (even n a p.1) <| And.intro (even n b p.2) <| And.intro (odd n u o.1 q.1) (odd n v o.2 q.2)
  exact ⟨by linarith [a.1, b.1, u.1, v.1], by linarith [a.2, b.2, u.2, v.2]⟩

def real : T.A X →ₐ[ℝ] K.super.A X := .ofLinearMap ⟨⟨(parts · 0), fun _ _ => .trans (by simp) (parts_add ..).symm⟩,
  fun c a => .trans (by simp) (parts_smul a 0 c).symm⟩ parts_one.symm fun a b => .trans (show parts _ _ = _ by simp) (parts_mul a 0 b 0).symm

@[simp] theorem real_pull (f : W ⟶ X) (a) : K.real (T.pull f a) = K.super.pull f (K.real a) := ((pull_parts a 0 f).trans (by rw [map_zero]; rfl)).symm
theorem real_int (a : T.A (X ⊗ Y)) : K.real (T.int a) = K.super.int (K.real a) := ((int_parts a 0).trans (by rw [map_zero]; rfl)).symm
@[simp] theorem real_Δ : K.real (T.Δ X) = K.super.Δ X := Δ_parts.symm
@[simp] theorem chi_real (a : T.A X) : K.super.chi (K.real a) = T.chi a := (chi_parts a 0).trans (by simp)
@[simp] theorem conj_real (a : T.A X) : K.super.conj (K.real a) = K.real a := (bar_parts a 0).trans (congrArg _ neg_zero)
theorem real_injective : Function.Injective (K.real (X := X)) := fun a b h => ((parts_inj a 0 b 0).1 h).1

theorem parts_eq (a b : T.A X) : parts a b = K.real a + I • K.real b := show _ = parts a 0 + I • parts b 0 by simp

theorem exists_real (x : K.super.A X) : ∃ a b, x = K.real a + I • K.real b := have ⟨a, b, e⟩ := exists_parts x; ⟨a, b, e.trans (K.parts_eq a b)⟩

theorem bijective {f : W ⟶ X} (h : Function.Bijective (T.pull f)) : Function.Bijective (K.super.pull f) :=
  (Algebra.TensorProduct.congr (.refl (R := ℂ) (A₁ := ℂ)) (.ofBijective _ h)).bijective

theorem mult_real (a : T.A X) (i : ℕ) : Super.mult (K.real a ^ i) = K.real (T.pull (fst ..) (a ^ i) * T.Δ X) := by simp [Super.mult]

end Curve

theorem Normal.super {dim} (N : T.Normal dim) (K : T.Curve E) : K.super.Normal dim := ⟨N.1, N.2, by rw [← map_one K.real, K.chi_real, N.chi_unit]; rfl,
  fun e y d => by obtain ⟨a, b, rfl⟩ := K.exists_real y; simp [-Curve.real_pull, ← K.real_pull, N.chi_iso e _ d]⟩

def Limit.complex {S : Theory ℝ C} (L : S.Limit T) : S.complex.Limit T.complex where
  filter := L.filter
  scale := L.scale
  scale_pos := L.scale_pos
  To s x := ∃ u v a b, L.To u a ∧ L.To v b ∧ (fun n => parts (u n) (v n)) = s ∧ parts a b = x
  tends.eq_zero := by
    rintro _ ⟨u, v, a, b, p, q, e, rfl⟩
    simp only [funext_iff, parts_eq_zero, forall_and] at e ⊢
    exact ⟨L.tends.unique p L.tends.zero e.1, L.tends.unique q L.tends.zero e.2⟩
  tends.onto x := have ⟨a, b, e⟩ := exists_parts x; ⟨_, _, _, a, b, (L.tends.onto a).choose_spec, (L.tends.onto b).choose_spec, rfl, e.symm⟩
  tends.add := by
    rintro _ _ _ _ ⟨_, _, _, _, p, q, rfl, rfl⟩ ⟨_, _, _, _, r, s, rfl, rfl⟩
    exact ⟨_, _, _, _, L.tends.add p r, L.tends.add q s, by simp⟩
  tends.smul := by
    rintro c a _ _ t ⟨_, _, _, _, p, q, rfl, rfl⟩
    have r := (Complex.continuous_re.tendsto _).comp t; have i := (Complex.continuous_im.tendsto _).comp t
    exact ⟨_, _, _, _, L.tends.add (L.tends.smul r p) (L.tends.neg (L.tends.smul i q)), L.tends.add (L.tends.smul i p) (L.tends.smul r q), by simp [sub_eq_add_neg]⟩
  one := ⟨_, _, _, _, L.one, L.tends.zero, by simp [parts_one]⟩
  mul := by
    rintro _ _ _ _ _ ⟨_, _, _, _, p, q, rfl, rfl⟩ ⟨_, _, _, _, r, s, rfl, rfl⟩
    exact ⟨_, _, _, _, L.tends.add (L.mul p r) (L.tends.neg (L.mul q s)), L.tends.add (L.mul p s) (L.mul q r), by simp [sub_eq_add_neg]⟩
  pull := by rintro _ _ f _ _ ⟨_, _, _, _, p, q, rfl, rfl⟩; exact ⟨_, _, _, _, L.pull f p, L.pull f q, by simp⟩
  int := by rintro _ _ _ _ ⟨_, _, _, _, p, q, rfl, rfl⟩; exact ⟨_, _, _, _, L.int p, L.int q, by simp [-Complex.coe_smul]⟩
  chi := by
    rintro _ _ _ ⟨_, _, _, _, p, q, rfl, rfl⟩
    simpa [mul_add, mul_left_comm] using (L.chi p).ofReal.add ((L.chi q).ofReal.const_mul I)

def Limit.super {S : Theory ℝ C} (L : S.Limit T) (K : S.Curve E) (K' : T.Curve E) (e : ∀ n, L.scale E n = 1) (h : ∀ u, L.To (fun _ => K.j u) (K'.j u)) :
    K.super.Limit K'.super where
  toLimit := L.complex
  scale_curve := e
  m _ _ _ _ := ⟨_, _, _, _, L.pull _ (h _), L.pull _ (h _), rfl, rfl⟩
  conj := by rintro _ _ _ ⟨_, _, _, _, p, q, rfl, rfl⟩; exact ⟨_, _, _, _, p, L.tends.neg q, funext fun _ => (bar_parts ..).symm, (bar_parts ..).symm⟩

end GaussianVarieties.Weil.Theory
