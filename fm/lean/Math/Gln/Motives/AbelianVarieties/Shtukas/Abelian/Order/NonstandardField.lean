import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Size

noncomputable section
namespace ShtukaTheory.Abelian.Order
open Matrix Filter

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {I : Index} {ι κ κ' : Type}

theorem mem_mults_iff {n : ℕ} {x : ℤ_[ℓ]} : x ∈ mults ℤ_[ℓ] ℤ_[ℓ] n ↔ (ℓ : ℤ_[ℓ]) ^ n ∣ x :=
  exists_congr fun _ => eq_comm

theorem Den.one : Den (1 : I → ℤ) := ⟨Index.SizeLE.const (1 : ℤ), .of_forall fun _ => one_pos⟩

theorem Den.const {n : ℤ} (h : 0 < n) : Den fun _ : I => n := ⟨Index.SizeLE.const _, .of_forall fun _ => h⟩

theorem Den.mul {m m' : I → ℤ} (h : Den m) (k : Den m') : Den (m * m') :=
  ⟨by simpa using h.1.mul k.1, by filter_upwards [h.2, k.2] with i using mul_pos⟩

theorem null_iff {M : Type} [AddCommGroup M] [Module ℤ_[ℓ] M] [Finite ι] (b : Module.Basis ι ℤ_[ℓ] M) {x : I → M} :
    Null ℓ x ↔ ∀ k, Null ℓ fun i => b.repr (x i) k := by
  refine ⟨fun h k n hn => (h n hn).mono fun i ⟨y, e⟩ => ⟨b.repr y k, by simp [← e]⟩, fun h n hn => ?_⟩
  filter_upwards [eventually_all.2 fun k => h k n hn] with i hi
  choose y e using hi
  exact ⟨b.equivFun.symm y, b.equivFun.injective (funext fun k => by
    rw [LinearMap.smul_apply, LinearMap.id_apply, map_smul, LinearEquiv.apply_symm_apply]; exact e k)⟩

theorem null_matrix {M : Type} [AddCommGroup M] [Module ℤ_[ℓ] M] [Finite ι] [Finite κ] {x : I → Matrix ι κ M} :
    Null ℓ x ↔ ∀ a b, Null ℓ fun i => x i a b := by
  refine ⟨fun h a b n hn => (h n hn).mono fun i ⟨y, e⟩ => ⟨y a b, by simp [← e]⟩, fun h n hn => ?_⟩
  filter_upwards [eventually_all.2 fun a => eventually_all.2 fun b => h a b n hn] with i hi
  choose y e using hi
  exact ⟨.of y, Matrix.ext e⟩

section Mat
variable {A S : Type} [Ring A] [Ring S] (ρ : (I → A) →+* S)

def mat (f : I → Matrix ι κ A) : Matrix ι κ S := .of fun a b => ρ fun i => f i a b

theorem mat_apply (f : I → Matrix ι κ A) (a b) : mat ρ f a b = ρ fun i => f i a b := rfl

theorem hom_add (f g : I → A) : (ρ fun i => f i + g i) = ρ f + ρ g := ρ.map_add f g
theorem hom_sub (f g : I → A) : (ρ fun i => f i - g i) = ρ f - ρ g := ρ.map_sub f g
theorem hom_mul (f g : I → A) : (ρ fun i => f i * g i) = ρ f * ρ g := ρ.map_mul f g
theorem hom_zero : (ρ fun _ => 0) = 0 := ρ.map_zero
theorem hom_one : (ρ fun _ => 1) = 1 := ρ.map_one
theorem hom_sum (s : Finset κ') (f : κ' → I → A) : (ρ fun i => ∑ k ∈ s, f k i) = ∑ k ∈ s, ρ (f k) := by
  rw [← map_sum, Finset.sum_fn]

theorem mat_add (f g : I → Matrix ι κ A) : (mat ρ fun i => f i + g i) = mat ρ f + mat ρ g :=
  Matrix.ext fun _ _ => hom_add ..
theorem mat_sub (f g : I → Matrix ι κ A) : (mat ρ fun i => f i - g i) = mat ρ f - mat ρ g :=
  Matrix.ext fun _ _ => hom_sub ..
theorem mat_zero : (mat ρ fun _ => (0 : Matrix ι κ A)) = 0 := Matrix.ext fun _ _ => hom_zero ρ
theorem mat_sum (s : Finset κ') (f : κ' → I → Matrix ι κ A) : (mat ρ fun i => ∑ k ∈ s, f k i) = ∑ k ∈ s, mat ρ (f k) := by
  ext; simp only [mat_apply, Matrix.sum_apply, hom_sum]
theorem mat_mul [Fintype κ] (f : I → Matrix ι κ A) (g : I → Matrix κ κ' A) :
    (mat ρ fun i => f i * g i) = mat ρ f * mat ρ g := by
  ext; simp only [mat_apply, Matrix.mul_apply, hom_sum, hom_mul]
theorem mat_transpose (f : I → Matrix ι κ A) : (mat ρ fun i => (f i)ᵀ) = (mat ρ f)ᵀ := rfl
theorem mat_scalar [Fintype ι] [DecidableEq ι] (t : I → A) : (mat ρ fun i => scalar ι (t i)) = scalar ι (ρ t) := by
  ext a b; by_cases e : a = b <;> simp [mat_apply, e, hom_zero]
theorem mat_one [DecidableEq ι] : (mat ρ fun _ => (1 : Matrix ι ι A)) = 1 := by
  ext a b; by_cases e : a = b <;> simp [mat_apply, one_apply, e, hom_zero, hom_one]
theorem hom_trace [Fintype ι] (f : I → Matrix ι ι A) : (ρ fun i => (f i).trace) = (mat ρ f).trace := hom_sum ..

end Mat

namespace HasModerateEntries
variable {f g : I → Matrix ι κ ℤ}

theorem const' (f : Matrix ι κ ℤ) : HasModerateEntries fun _ : I => f := fun _ _ => .const _
theorem transpose' (h : HasModerateEntries f) : HasModerateEntries fun i => (f i)ᵀ := fun a b => h b a
theorem mul' [Fintype κ] {g : I → Matrix κ κ' ℤ} (h : HasModerateEntries f) (k : HasModerateEntries g) : HasModerateEntries fun i => f i * g i := fun a b => by
  simpa [Matrix.mul_apply] using Index.Moderate.sum fun c _ => (h a c).mul (k c b)
theorem smul' {m : I → ℤ} (hm : I.Moderate fun i => m i) (h : HasModerateEntries f) : HasModerateEntries fun i => m i • f i := fun a b => by
  simpa only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul] using hm.mul (h a b)
theorem sum' [Fintype κ'] {f : κ' → I → Matrix ι κ ℤ} (h : ∀ k, HasModerateEntries (f k)) : HasModerateEntries fun i => ∑ k, f k i := fun a b => by
  simpa [Matrix.sum_apply] using Index.Moderate.sum fun c _ => h c a b
theorem trace' [Fintype ι] {f : I → Matrix ι ι ℤ} (h : HasModerateEntries f) : I.Moderate fun i => ((f i).trace : ℤ) := by
  simpa [Matrix.trace] using Index.Moderate.sum fun c _ => h c c

end HasModerateEntries

variable (ℓ I) in
structure StarField where
  K : Type
  [field : Field K]
  θ : (I → ℤ_[ℓ]) →+* K
  θ_eq_zero {t} : θ t = 0 ↔ Null ℓ t

attribute [instance] StarField.field

instance : Nonempty (StarField ℓ I) := by
  let J : Ideal (I → ℤ_[ℓ]) :=
    { carrier := {t | Null ℓ t}
      zero_mem' := fun n _ => .of_forall fun _ => zero_mem _
      add_mem' := fun a b n hn => by filter_upwards [a n hn, b n hn] with i using add_mem
      smul_mem' := fun c t a n hn => (a n hn).mono fun i => Submodule.smul_mem _ (c i) }
  have : J.IsPrime := by
    refine ⟨fun e => ?_, fun {x y} h => ?_⟩
    · obtain ⟨i, h⟩ := ((e ▸ trivial : 1 ∈ J) _ (.const 1)).exists
      exact PadicInt.prime_p.not_dvd_one (by simpa using mem_mults_iff.1 h)
    · refine or_iff_not_imp_left.2 fun no n hn => ?_
      obtain ⟨k, hk, no⟩ := not_forall₂.1 (no : ¬ Null ℓ x)
      filter_upwards [Ultrafilter.eventually_not.2 no, h _ (hk.add hn)] with i a b
      rw [mem_mults_iff] at a b ⊢
      obtain ⟨c, e⟩ := (ValuationRing.dvd_total _ _).resolve_left a
      have x0 : x i ≠ 0 := fun e => a (by simp [e])
      rw [pow_add, e, mul_assoc, Pi.mul_apply, mul_dvd_mul_iff_left x0] at b
      exact (dvd_mul_left _ _).trans b
  exact ⟨⟨FractionRing (_ ⧸ J), (algebraMap (_ ⧸ J) _).comp (Ideal.Quotient.mk J),
    (IsFractionRing.to_map_eq_zero_iff (R := _ ⧸ J)).trans Ideal.Quotient.eq_zero_iff_mem⟩⟩

namespace StarField
variable (X : StarField ℓ I)

def ζ : (I → ℤ) →+* X.K := X.θ.comp ((Int.castRingHom _).compLeft I)

theorem θ_int (m : I → ℤ) : (X.θ fun i => m i) = X.ζ m := rfl

theorem ζ_const (n : ℤ) : (X.ζ fun _ => n) = n := map_intCast X.ζ n

theorem ζ_congr {m m' : I → ℤ} (h : ∀ᶠ i in I.𝒰, m i = m' i) : X.ζ m = X.ζ m' := by
  rw [← sub_eq_zero, ← map_sub]
  exact X.θ_eq_zero.2 fun n _ => h.mono fun i e => by simp [e]

variable {X} in
theorem eq_of_ζ {m m' : I → ℤ} (h : I.Moderate fun i => m i) (h' : I.Moderate fun i => m' i) (e : X.ζ m = X.ζ m') :
    ∀ᶠ i in I.𝒰, m i = m' i := by
  rw [← sub_eq_zero, ← map_sub] at e
  have one := hℓ.out.one_lt
  have hn : I.Modulus fun i => Nat.log ℓ (m i - m' i).natAbs :=
    .of_moderate (L := ℓ) (by exact_mod_cast one) <| ((h.sub h').abs.add (.const 1)).of_le <| .of_forall fun i => by
      have := Nat.pow_log_le_add_one ℓ (m i - m' i).natAbs
      rw [abs_of_nonneg (by positivity)]
      simpa using (Nat.cast_le (α := ℝ)).2 this
  filter_upwards [X.θ_eq_zero.1 e _ (hn.add (.const 1))] with i hi
  have := (PadicInt.pow_p_dvd_int_iff _ (m i - m' i)).1 (mem_mults_iff.1 hi)
  exact sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs this (by simpa using Nat.lt_pow_succ_log_self one _))

theorem ζ_ne_zero {m : I → ℤ} (h : Den m) : X.ζ m ≠ 0 := fun e => by
  obtain ⟨i, a, b⟩ := ((eq_of_ζ (m' := 0) h.1.moderate (.const (0 : ℤ)) (e.trans X.ζ.map_zero.symm)).and h.2).exists
  exact b.ne' a

instance : CharZero X.K := charZero_of_inj_zero fun n e => by
  by_contra no
  exact X.ζ_ne_zero (Den.const (n := n) (by omega)) (by rw [ζ_const]; simpa using e)

def ModerateIntegerSubring : Subring X.K where
  carrier := {t | ∃ m : I → ℤ, (I.Moderate fun i => m i) ∧ X.ζ m = t}
  zero_mem' := ⟨0, .const (0 : ℤ), map_zero _⟩
  one_mem' := ⟨1, .const (1 : ℤ), map_one _⟩
  add_mem' := by rintro _ _ ⟨m, h, rfl⟩ ⟨m', h', rfl⟩; exact ⟨m + m', by simpa using h.add h', map_add ..⟩
  mul_mem' := by rintro _ _ ⟨m, h, rfl⟩ ⟨m', h', rfl⟩; exact ⟨m * m', by simpa using h.mul h', map_mul ..⟩
  neg_mem' := by rintro _ ⟨m, h, rfl⟩; exact ⟨-m, by simpa using h.neg, map_neg ..⟩

def Zn : Subring X.K where
  carrier := {t | ∃ m, Den m ∧ X.ζ m * t ∈ X.ModerateIntegerSubring}
  zero_mem' := ⟨1, .one, by simp⟩
  one_mem' := ⟨1, .one, by simp⟩
  add_mem' := fun ⟨m, h, a⟩ ⟨m', h', b⟩ => ⟨_, h.mul h', by
    convert add_mem (mul_mem a ⟨m', h'.1.moderate, rfl⟩) (mul_mem b ⟨m, h.1.moderate, rfl⟩) using 1
    rw [map_mul]; ring⟩
  mul_mem' := fun ⟨m, h, a⟩ ⟨m', h', b⟩ => ⟨_, h.mul h', by rw [map_mul, mul_mul_mul_comm]; exact mul_mem a b⟩
  neg_mem' := fun ⟨m, h, a⟩ => ⟨m, h, by simpa using a⟩

theorem moderateIntegers_le_hyperintegers : X.ModerateIntegerSubring ≤ X.Zn := fun t h => ⟨1, .one, by simpa using h⟩

theorem ζ_mem {m : I → ℤ} (h : I.Moderate fun i => m i) : X.ζ m ∈ X.Zn := X.moderateIntegers_le_hyperintegers ⟨m, h, rfl⟩

theorem inv_mem {m : I → ℤ} (h : Den m) : (X.ζ m)⁻¹ ∈ X.Zn := ⟨m, h, by simp [X.ζ_ne_zero h]⟩

theorem equals_iff {t : I → ℤ_[ℓ]} {u m : I → ℤ} :
    Equals ℓ t u m ↔ Den m ∧ (I.Moderate fun i => u i) ∧ X.ζ m * X.θ t = X.ζ u := by
  rw [Equals, ← X.θ_eq_zero, hom_sub, hom_mul, sub_eq_zero]; rfl

theorem mem_of_equals {t : I → ℤ_[ℓ]} : (∃ u m, Equals ℓ t u m) → X.θ t ∈ X.Zn := fun ⟨u, m, h⟩ =>
  have h := X.equals_iff.1 h
  ⟨m, h.1, u, h.2.1, h.2.2.symm⟩

variable {X}

theorem exists_den [Finite ι] {t : ι → X.K} (h : ∀ k, t k ∈ X.Zn) : ∃ m, Den m ∧ ∀ k, X.ζ m * t k ∈ X.ModerateIntegerSubring := by
  classical
  have := Fintype.ofFinite ι
  choose m hm mem using h
  have (s : Finset ι) : Den (∏ k ∈ s, m k) := Finset.prod_induction _ _ (fun _ _ => .mul) .one fun k _ => hm k
  refine ⟨_, this .univ, fun k => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), map_mul, mul_assoc]
  exact mul_mem ⟨_, (this _).1.moderate, rfl⟩ (mem k)

theorem exists_mat {A : Matrix ι κ X.K} (h : ∀ a b, A a b ∈ X.ModerateIntegerSubring) : ∃ f, HasModerateEntries f ∧ mat X.ζ f = A := by
  choose f hf e using h
  exact ⟨fun i => .of fun a b => f a b i, hf, Matrix.ext e⟩

theorem exists_mats [Finite ι] [Finite κ] [Finite κ'] {A : κ' → Matrix ι κ X.K} (h : ∀ k a b, A k a b ∈ X.Zn) :
    ∃ m, Den m ∧ ∃ f : κ' → I → Matrix ι κ ℤ, (∀ k, HasModerateEntries (f k)) ∧ ∀ k, mat X.ζ (f k) = X.ζ m • A k := by
  obtain ⟨m, hm, h⟩ := exists_den fun x : κ' × ι × κ => h x.1 x.2.1 x.2.2
  choose f hf e using fun k => exists_mat (A := X.ζ m • A k) fun a b => h (k, a, b)
  exact ⟨m, hm, f, hf, e⟩

theorem eq_of_mat [Finite ι] [Finite κ] {f g : I → Matrix ι κ ℤ} (hf : HasModerateEntries f) (hg : HasModerateEntries g)
    (e : mat X.ζ f = mat X.ζ g) : ∀ᶠ i in I.𝒰, f i = g i :=
  (eventually_all.2 fun a => eventually_all.2 fun b => eq_of_ζ (hf a b) (hg a b) (congrFun₂ e a b)).mono
    fun _ => Matrix.ext

variable (X)

theorem mat_congr {f g : I → Matrix ι κ ℤ} (h : ∀ᶠ i in I.𝒰, f i = g i) : mat X.ζ f = mat X.ζ g :=
  Matrix.ext fun _ _ => X.ζ_congr (h.mono fun i e => by rw [e])

theorem mat_ζ_smul (m : I → ℤ) (f : I → Matrix ι κ ℤ) : (mat X.ζ fun i => m i • f i) = X.ζ m • mat X.ζ f :=
  Matrix.ext fun a b => hom_mul X.ζ m (f · a b)

theorem mat_θ_smul (m : I → ℤ_[ℓ]) (f : I → Matrix ι κ ℤ_[ℓ]) : (mat X.θ fun i => m i • f i) = X.θ m • mat X.θ f :=
  Matrix.ext fun _ _ => hom_mul ..

theorem mat_θ_zsmul (m : I → ℤ) (f : I → Matrix ι κ ℤ_[ℓ]) : (mat X.θ fun i => m i • f i) = X.ζ m • mat X.θ f := by
  simp only [← Int.cast_smul_eq_zsmul ℤ_[ℓ], mat_θ_smul, θ_int]

theorem mat_θ_int (f : I → Matrix ι κ ℤ) : (mat X.θ fun i => intMat ℤ_[ℓ] (f i)) = mat X.ζ f := rfl

theorem mat_θ_eq_zero [Finite ι] [Finite κ] {f : I → Matrix ι κ ℤ_[ℓ]} : mat X.θ f = 0 ↔ Null ℓ f := by
  simp only [null_matrix, ← Matrix.ext_iff, mat_apply, Matrix.zero_apply, X.θ_eq_zero]

theorem int_bezout (a b : ℤ) : ∃ g x y s t : ℤ, a = g * x ∧ b = g * y ∧ x * s + y * t = 1 ∧
    ∀ z ∈ [g, x, y, s, t], |z| ≤ (|a| + |b| + 1) ^ 2 := by
  have a0 := abs_nonneg a
  have b0 := abs_nonneg b
  rcases eq_or_ne b 0 with rfl | ne
  · exact ⟨a, 1, 0, 1, 0, by simp, by simp, by simp, by
      simp only [List.forall_mem_cons, abs_zero, abs_one]; refine ⟨?_, ?_, ?_, ?_, ?_, by simp⟩ <;> nlinarith⟩
  obtain ⟨g, x, y, pos, one, ea, eb⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right a ne)
  obtain ⟨s, t, e⟩ := Int.isCoprime_iff_gcd_eq_one.2 one
  have y0 : y ≠ 0 := fun e => ne (by simp [eb, e])
  have hx : |x| ≤ |a| := by rw [ea, abs_mul]; exact le_mul_of_one_le_right (abs_nonneg _) (by simpa using! pos)
  have hy : |y| ≤ |b| := by rw [eb, abs_mul]; exact le_mul_of_one_le_right (abs_nonneg _) (by simpa using! pos)
  have hg : |(g : ℤ)| ≤ |b| := by rw [eb, abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs y0)
  have hs : |s % y| ≤ |b| := by rw [abs_of_nonneg (Int.emod_nonneg _ y0)]; exact (Int.emod_lt_abs _ y0).le.trans hy
  have e' : x * (s % y) + y * (t + s / y * x) = 1 := by rw [Int.emod_def]; linarith
  have ht : |t + s / y * x| ≤ 1 + |a| * |b| := by
    refine (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs y0)).trans ?_
    rw [← abs_mul, eq_sub_of_add_eq' e']
    refine (abs_sub _ _).trans ?_
    rw [abs_one, abs_mul]; gcongr
  refine ⟨g, x, y, _, _, by rw [ea, mul_comm], by rw [eb, mul_comm], e', ?_⟩
  simp only [List.forall_mem_cons]
  have := mul_nonneg a0 b0
  refine ⟨?_, ?_, ?_, ?_, ?_, by simp⟩ <;> linarith [sq_nonneg |a|, sq_nonneg |b|]

theorem bezout (a b : X.ModerateIntegerSubring) : ∃ g x y s t : X.ModerateIntegerSubring, a = g * x ∧ b = g * y ∧ x * s + y * t = 1 := by
  obtain ⟨_, a, ha, rfl⟩ := a
  obtain ⟨_, b, hb, rfl⟩ := b
  choose g x y s t e₁ e₂ e₃ le using fun i => int_bezout (a i) (b i)
  have mem {z : I → ℤ} (h : ∀ i, z i ∈ [g i, x i, y i, s i, t i]) : X.ζ z ∈ X.ModerateIntegerSubring :=
    ⟨z, (((ha.abs.add hb.abs).add (.const 1)).pow 2).of_le (.of_forall fun i => by exact_mod_cast le i _ (h i)), rfl⟩
  refine ⟨⟨X.ζ g, mem (by simp)⟩, ⟨X.ζ x, mem (by simp)⟩, ⟨X.ζ y, mem (by simp)⟩, ⟨X.ζ s, mem (by simp)⟩,
    ⟨X.ζ t, mem (by simp)⟩, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · exact (congrArg X.ζ (funext e₁)).trans (hom_mul ..)
  · exact (congrArg X.ζ (funext e₂)).trans (hom_mul ..)
  · simpa [hom_add, hom_mul, hom_one] using congrArg X.ζ (funext e₃)

end StarField
end ShtukaTheory.Abelian.Order
