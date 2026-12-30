import Gln.GaussianModel.RankTwo.Lattices.AdelicSL2
import Gln.GaussianModel.RankTwo.Lattices.Adele

noncomputable section
namespace RankTwoForms.Lattices
open Matrix
open scoped MatrixGroups

def Γ₀ : Subgroup SL(2, FldInt) where
  carrier := {γ | auxMu ∣ γ 1 0}
  one_mem' := by simp
  mul_mem' {a b} (h : _ ∣ _) (k : _ ∣ _) := show _ ∣ _ from mul_entry a b 1 0 ▸ (h.mul_right _).add (k.mul_left _)
  inv_mem' {a} (h : auxMu ∣ a 1 0) := by simp [Matrix.adjugate_fin_two, h]
theorem mem_Γ₀ {γ} : γ ∈ Γ₀ ↔ auxMu ∣ γ 1 0 := .rfl

irreducible_def Γ : Subgroup G := Γ₀.map ofSL ⊔ .zpowers fricke
theorem fricke_mem : fricke ∈ Γ := Γ_def ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
theorem ofSL_mem {γ} (m : γ ∈ Γ₀) : ofSL γ ∈ Γ := Γ_def ▸ Subgroup.mem_sup_left ⟨γ, m, rfl⟩
theorem exists_fricke_mul {γ} (m : γ ∈ Γ₀) : ∃ δ ∈ Γ₀, fricke * ofSL γ = ofSL δ * fricke := by
  obtain ⟨c, m⟩ := m
  obtain ⟨δ, e⟩ : ∃ δ : SL(2, FldInt), δ.1 = !![γ 1 1, -c; -(auxMu * γ 0 1), γ 0 0] := ⟨⟨_, by have := det_eq γ; simp; grind⟩, rfl⟩
  exact ⟨δ, by simp [mem_Γ₀, e], by have := Leg.mu.root_mul_inv; entries [e, m, ← mu_root_sq] <;> grind⟩
theorem mem_Γ {g} : g ∈ Γ ↔ ∃ γ ∈ Γ₀, ofSL γ = g ∨ ofSL γ * fricke = g := by
  refine ⟨fun h => ?_, by rintro ⟨γ, m, rfl | rfl⟩; exacts [ofSL_mem m, mul_mem (ofSL_mem m) fricke_mem]⟩
  let S := {g | ∃ γ ∈ Γ₀, ofSL γ = g ∨ ofSL γ * fricke = g}
  have a {γ g} (m : γ ∈ Γ₀) : g ∈ S → ofSL γ * g ∈ S := fun ⟨δ, k, e⟩ => ⟨_, mul_mem m k, by simpa [mul_assoc]⟩
  have b {g} : g ∈ S → fricke * g ∈ S := by
    rintro ⟨γ, m, rfl | rfl⟩ <;> obtain ⟨δ, k, e⟩ := exists_fricke_mul m
    exacts [⟨δ, k, .inr e.symm⟩, ⟨-δ, by simpa [mem_Γ₀] using k, .inl (by rw [← mul_assoc, e]; simp [mul_assoc])⟩]
  rw [Γ_def, Subgroup.zpowers_eq_closure, ← (Γ₀.map ofSL).closure_eq, ← Subgroup.closure_union] at h
  refine Subgroup.closure_induction_left (p := fun g _ => g ∈ S) ⟨1, by simp⟩ ?_ ?_ h <;> rintro _ (⟨γ, m, rfl⟩ | rfl) g - k
  exacts [a m k, b k, map_inv ofSL γ ▸ a (inv_mem m) k, by simpa [fricke_inv] using a (γ := -1) (by simp [mem_Γ₀]) (b k)]
theorem root_mu_irrational : Leg.mu.root.1 ∉ Set.range toArch := fun ⟨x, e⟩ => by
  have k : x ^ 2 = auxMu := toArch.injective (by rw [map_pow, e]; exact congrArg Prod.fst mu_root_sq)
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := FldInt) (x := x) two_pos (k ▸ isIntegral_algebraMap)
  have s := datum.span_mu
  rw [show datum.mu = a * a from NumberField.RingOfIntegers.ext (k.symm.trans (sq _)), ← Ideal.span_singleton_mul_span_singleton] at s
  have u := Finset.squarefree_prod_of_pairwise_isCoprime (fun _ _ _ _ n => (IsDedekindDomain.HeightOneSpectrum.isCoprime_of_ne _ _
    (datum.aux_injective.ne n)).isRelPrime) (fun i _ => (datum.aux i).prime.squarefree) _ s.dvd
  exact (datum.aux none).irreducible.not_isUnit (IsUnit.prod_univ_iff.1 (s ▸ u.mul u) none)

theorem eq_zero_of_odd {δ i x} (e : ((ofAux δ * fricke) i 0).1 = toArch x) : x = 0 := by
  replace e : toArch (δ i 1) * Leg.mu.root.1 = toArch x := by simpa [Matrix.mul_apply] using e
  by_cases z : (δ i 1).1 = 0
  · simpa [z] using e.symm
  · exact (root_mu_irrational ⟨(δ i 1).1⁻¹ * x, by rw [map_mul, ← e, ← mul_assoc, ← map_mul, inv_mul_cancel₀ z]; simp⟩).elim
theorem odd_ne (δ γ) : ofAux δ * fricke ≠ ofAux γ := fun e => by
  have k i : γ i 0 = 0 := Subtype.ext (eq_zero_of_odd congr(($e i 0).1))
  simpa [k] using det_eq γ
theorem ofSL_eq (γ) : ofSL γ = ofAux (γ.map (algebraMap ..)) := Matrix.SpecialLinearGroup.ext _ _ fun _ _ => (auxAdele_int _).symm

def IntMat : Type := Γ
instance : Group IntMat := inferInstanceAs (Group Γ)
def ofInt : IntMat →* G := Γ.subtype
theorem ofInt_injective : Function.Injective ofInt := Subtype.val_injective
@[simp] theorem ofInt_mem (γ) : ofInt γ ∈ Γ := Subtype.prop γ
theorem range_ofInt : ofInt.range = Γ := Γ.range_subtype

namespace IntMat
variable (γ δ : IntMat)

def of (γ : SL(2, FldInt)) (m : auxMu ∣ γ 1 0) : IntMat := ⟨_, ofSL_mem m⟩
protected def upper (n : FldInt) : IntMat := of (upper n) (by simp)
protected def slide (n : FldInt) : IntMat := of (lower (auxMu * n)) (by simp)
protected def fricke : IntMat := ⟨_, fricke_mem⟩
instance instNeg : Neg IntMat := ⟨fun γ => γ * (.fricke * .fricke)⟩
def even : Subgroup IntMat := (Γ₀.map ofSL).comap ofInt
open Classical in
def det : FldInt := if γ ∈ even then 1 else auxMu
open Classical in
def leg : Leg := if γ ∈ even then 1 else .mu
theorem exists_entries : ∃ A : Matrix (Fin 2) (Fin 2) FldInt, ∀ i j, ofInt γ i j = γ.leg⁻¹.root * A i j := by
  obtain ⟨δ, m, e | e⟩ := mem_Γ.1 (ofInt_mem γ)
  · exact ⟨δ, by simp [leg, show γ ∈ even from ⟨δ, m, e⟩, ← e]⟩
  · have n : γ ∉ even := fun ⟨η, _, k⟩ => odd_ne _ _ (by simpa only [ofSL_eq] using e.trans k.symm)
    refine ⟨.of fun i => ![auxMu * δ i 1, -δ i 0], fun i j => ?_⟩
    have := Leg.mu.root_mul_inv
    fin_cases j <;> simp [leg, n, ← e, Matrix.mul_apply, ← mu_root_sq] <;> grind
irreducible_def mat : Matrix (Fin 2) (Fin 2) FldInt := γ.exists_entries.choose
instance : CoeFun IntMat fun _ => Fin 2 → Fin 2 → FldInt := ⟨fun γ => γ.mat⟩
end IntMat

theorem ofInt_apply (γ : IntMat) (i j) : ofInt γ i j = γ.leg⁻¹.root * γ i j := by rw [IntMat.mat_def]; exact γ.exists_entries.choose_spec i j
@[simp] theorem ofInt_of (γ m) : ofInt (.of γ m) = ofSL γ := rfl
@[simp] theorem ofInt_upper (n : FldInt) : ofInt (.upper n) = upper (n : Adele) := ofSL_upper n
@[simp] theorem ofInt_slide (n : FldInt) : ofInt (.slide n) = slide n := (ofSL_lower _).trans (congrArg _ (map_mul ..))
@[simp] theorem ofInt_fricke : ofInt .fricke = fricke := rfl
@[simp] theorem ofInt_neg (γ) : ofInt (-γ) = -ofInt γ := by simp [show -γ = γ * (.fricke * .fricke) from rfl]

namespace IntMat
variable (γ δ : IntMat)

theorem mem_even {γ} : γ ∈ even ↔ ∃ δ m, of δ m = γ := by
  simp only [← ofInt_injective.eq_iff, ofInt_of, exists_prop]; rfl
@[simp] theorem of_mem_even (γ m) : of γ m ∈ even := mem_even.2 ⟨_, _, rfl⟩
@[simp] theorem upper_mem_even (n) : .upper n ∈ even := of_mem_even ..
@[simp] theorem slide_mem_even (n) : .slide n ∈ even := of_mem_even ..
@[simp] theorem fricke_notMem_even : .fricke ∉ even := fun ⟨_, _, k⟩ => odd_ne 1 _ (by simpa [ofSL_eq] using k.symm)
theorem cases : ∃ δ m, of δ m = γ ∨ of δ m * .fricke = γ := by
  simpa [← ofInt_injective.eq_iff, mem_Γ₀] using mem_Γ.1 (ofInt_mem γ)
theorem index_even : even.index = 2 := Subgroup.index_eq_two_iff.2 ⟨.fricke⁻¹, fun γ => by
  obtain ⟨δ, m, rfl | rfl⟩ := γ.cases <;> simp [even.mul_mem_cancel_left (of_mem_even δ m)]⟩
instance : even.Normal := even.normal_of_index_eq_two index_even
instance : even.FiniteIndex := ⟨by simp [index_even]⟩
theorem mul_mem_even {γ δ} : γ * δ ∈ even ↔ (γ ∈ even ↔ δ ∈ even) := even.mul_mem_iff_of_index_two index_even
@[simp] theorem val_leg : γ.leg.val = γ.det := by unfold leg det; split_ifs <;> simp
@[simp] theorem cls_leg : γ.leg.cls = 0 := by unfold leg; split_ifs <;> rfl
theorem det_dvd : γ.det ∣ auxMu := by unfold det; split_ifs <;> simp
@[simp] theorem det_ne_zero : γ.det ≠ 0 := ne_zero_of_dvd_ne_zero auxMu_ne_zero γ.det_dvd
theorem coe_apply (i j) : toAdele (γ i j) = γ.leg.root * ofInt γ i j := by simp [ofInt_apply, ← mul_assoc]
theorem det_eq : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = γ.det := toAdele_injective <| by
  simp only [map_sub, map_mul, coe_apply, ← val_leg, ← Leg.root_sq]; linear_combination γ.leg.root ^ 2 * Lattices.det_eq (ofInt γ)
theorem mat_eq {γ : IntMat} {A : Matrix (Fin 2) (Fin 2) FldInt} (h : ∀ i j, γ.leg.root * ofInt γ i j = A i j) : γ.mat = A :=
  Matrix.ext fun i j => toAdele_injective ((coe_apply ..).trans (h i j))
@[simp] theorem mat_of (γ m) : (of γ m).mat = γ.1 := mat_eq (by simp [leg])
@[simp] theorem mat_one : mat 1 = 1 := mat_eq (by simp [leg])
@[simp] theorem mat_upper (n) : mat (.upper n) = !![1, n; 0, 1] := mat_of ..
@[simp] theorem mat_slide (n) : mat (.slide n) = !![1, 0; auxMu * n, 1] := mat_of ..
@[simp] theorem mat_fricke : mat .fricke = !![0, -1; auxMu, 0] := mat_eq (by simp [leg])
@[simp] theorem neg_mem_even {γ} : -γ ∈ even ↔ γ ∈ even := even.mul_mem_cancel_right (mul_mem_even.2 .rfl)
@[simp] theorem leg_neg : (-γ).leg = γ.leg := by by_cases h : γ ∈ even <;> simp [leg, h]
@[simp] theorem leg_inv : γ⁻¹.leg = γ.leg := by by_cases h : γ ∈ even <;> simp [leg, h]
@[simp] theorem mat_neg : (-γ).mat = -γ.mat := mat_eq (by simp [coe_apply])
open Classical in
def carry : FldInt := if γ ∈ even ∨ δ ∈ even then 1 else auxMu
theorem carry_dvd : carry γ δ ∣ auxMu := by unfold carry; split_ifs <;> simp
theorem mul_entry (i j) : carry γ δ * (γ * δ) i j = γ i 0 * δ 0 j + γ i 1 * δ 1 j := toAdele_injective <| by
  by_cases a : γ ∈ even <;> by_cases b : δ ∈ even <;> simp [coe_apply, leg, carry, mul_mem_even, a, b, Matrix.mul_apply, ← mu_root_sq] <;> ring
@[simp] theorem mat_mul {γ δ} (e : γ ∈ even ∨ δ ∈ even) : (γ * δ).mat = γ.mat * δ.mat :=
  Matrix.ext fun i j => by simpa [carry, e, Matrix.mul_apply] using mul_entry γ δ i j
@[simp] theorem mat_inv : γ⁻¹.mat = !![γ 1 1, -γ 0 1; -γ 1 0, γ 0 0] := mat_eq (by simp [coe_apply, adjugate_fin_two])
theorem mu_dvd : auxMu ∣ γ 1 0 := by obtain ⟨δ, m, rfl | rfl⟩ := γ.cases <;> simp [m, Matrix.mul_apply]
theorem det_dvd_diag (i) : γ.det ∣ γ i i := by
  obtain ⟨δ, m, rfl | rfl⟩ := γ.cases <;> fin_cases i <;> simp [det, mul_mem_even, m, Matrix.mul_apply]
theorem mat_injective : Function.Injective mat := fun γ δ e => by
  have d : γ.det = δ.det := by simp only [← det_eq, e]
  have n : auxMu ≠ 1 := fun h => (datum.aux none).irreducible.not_isUnit
    (IsUnit.prod_univ_iff (f := fun i => (datum.aux i).asIdeal).1 (by rw [← datum.span_mu, ← auxMu, h]; simp) none)
  have l : γ.leg = δ.leg := by unfold leg det at *; grind
  exact ofInt_injective (Matrix.SpecialLinearGroup.ext _ _ (by simp [ofInt_apply, e, l]))
instance : Countable IntMat :=
  Function.Injective.countable (f := fun (γ : IntMat) (i j : Fin 2) => γ i j) mat_injective
end IntMat

def sheetEntryIdeal (e : Cls) : Matrix (Fin 2) (Fin 2) (FractionalIdeal (nonZeroDivisors FldInt) Fld) :=
  !![auxPow fun i => (1 - e i) / 2, auxPow fun i => -e i / 2; (datum.aux none).asIdeal * auxPow fun i => (e i + 2) / 2, auxPow fun i => (e i + 1) / 2]

section
open FractionalIdeal
variable {c d m : Option (Fin datum.k) → ℤ} {x y : Fld} {γ δ : SL(2, AuxInt)}

def auxAll (c : Option (Fin datum.k) → ℤ) : FractionalIdeal (nonZeroDivisors FldInt) Fld := ∏ i, ((datum.aux i).asIdeal : FractionalIdeal _ Fld) ^ c i
def padCls (e : Cls) : Option (Fin datum.k) → ℤ := (·.elim 0 e)
@[simp] theorem padCls_zero : padCls 0 = 0 := by ext (_ | _) <;> rfl
theorem padCls_add (e f) : padCls (e + f) = padCls e + padCls f := by ext (_ | _) <;> rfl
theorem padCls_neg (e) : padCls (-e) = -padCls e := by ext (_ | _) <;> rfl
theorem auxPow_eq (e) : auxPow e = auxAll (padCls e) := by simp [auxPow, auxAll, padCls]
@[simp] theorem auxAll_zero : auxAll 0 = 1 := by simp [auxAll]
theorem auxAll_add (c d) : auxAll (c + d) = auxAll c * auxAll d := by
  simp only [auxAll, Pi.add_apply, zpow_add₀ ((coeIdeal_ne_zero (K := Fld)).2 (datum.aux _).ne_bot), Finset.prod_mul_distrib]
theorem auxAll_neg (c) : auxAll (-c) = (auxAll c)⁻¹ := eq_inv_of_mul_eq_one_left (by simp [← auxAll_add])
theorem auxAll_ne_zero (c) : auxAll c ≠ 0 := left_ne_zero_of_mul_eq_one (b := auxAll (-c)) (by simp [← auxAll_add])
theorem auxAll_eq_coe (p : 0 ≤ c) : auxAll c = coeIdealHom _ Fld (∏ i, (datum.aux i).asIdeal ^ (c i).toNat) := by
  simp only [map_prod, map_pow, auxAll, ← zpow_natCast, Int.toNat_of_nonneg (p _)]; rfl
theorem auxAll_le (l : c ≤ d) : auxAll d ≤ auxAll c := by
  rw [← sub_add_cancel d c, auxAll_add, auxAll_eq_coe (sub_nonneg.2 l)]; exact mul_le_of_le_one_left' coeIdeal_le_one
theorem auxAll_one : auxAll 1 = spanSingleton _ (auxMu : Fld) := by
  rw [auxAll_eq_coe zero_le_one, ← coeIdeal_span_singleton, auxMu, datum.span_mu]; simp only [Pi.one_apply, Int.toNat_one, pow_one]; rfl
theorem mul_mem_auxAll (a : x ∈ auxAll c) (b : y ∈ auxAll d) (l : m ≤ c + d) : x * y ∈ auxAll m := auxAll_le l (auxAll_add c d ▸ mul_mem_mul a b)
theorem mu_mem_auxAll : (auxMu : Fld) ∈ auxAll 1 := auxAll_one ▸ mem_spanSingleton_self ..
theorem mu_mul_mem : auxMu * x ∈ auxAll (c + 1) ↔ x ∈ auxAll c := by
  refine ⟨fun h => ?_, fun h => mul_mem_auxAll mu_mem_auxAll h (add_comm ..).le⟩
  have : (auxMu : Fld)⁻¹ ∈ auxAll (-1) := by rw [auxAll_neg, auxAll_one, spanSingleton_inv]; apply mem_spanSingleton_self
  simpa using mul_mem_auxAll this h (m := c) (by simp)
theorem mem_auxInt (h : x ∈ auxAll c) : x ∈ AuxInt := by
  obtain ⟨n, l⟩ := Finite.exists_le fun i => (c i).natAbs
  have k (n : ℕ) : auxMu ^ n * x ∈ auxAll (c + n) := by
    induction n; exacts [by simpa, by rwa [pow_succ', mul_assoc, Nat.cast_succ, ← add_assoc, mu_mul_mem]]
  obtain ⟨a, e⟩ := (mem_one_iff _).1 (auxAll_zero ▸ auxAll_le (fun i => by have := l i; simp; omega) (k n))
  exact ⟨a, _, ⟨n, rfl⟩, by simp [e, mul_right_comm _ x]⟩

def Takes (γ : SL(2, AuxInt)) (c d : Option (Fin datum.k) → ℤ) : Prop :=
  ∀ i j, (γ i j).1 ∈ auxAll fun t => (![-d t, d t + 1] i - ![-c t, c t + 1] j + 1) / 2

theorem Takes.mul (h : Takes γ d m) (k : Takes δ c d) : Takes (γ * δ) c m := fun i j => by
  rw [mul_entry]
  exact Submodule.add_mem _ (mul_mem_auxAll (h ..) (k ..) fun t => by simp; omega) (mul_mem_auxAll (h ..) (k ..) fun t => by simp; omega)
theorem neg_mem_auxAll : -x ∈ auxAll c ↔ x ∈ auxAll c := Submodule.neg_mem_iff _
theorem Takes.inv (h : Takes γ c d) : Takes γ⁻¹ d c := fun i j => by
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, neg_mem_auxAll] <;> exact auxAll_le (fun t => by simp <;> omega) (h ..)
theorem takes_self : Takes γ c c ↔ (γ 0 0).1 ∈ auxAll 0 ∧ (γ 0 1).1 ∈ auxAll (-c) ∧ (γ 1 0).1 / auxMu ∈ auxAll c ∧ (γ 1 1).1 ∈ auxAll 0 := by
  rw [← mu_mul_mem (c := c), mul_div_cancel₀ _ (by simp)]
  simp only [Takes, Fin.forall_fin_two, and_assoc]
  congr! <;> simp <;> omega
theorem takes_zero : Takes γ 0 0 ↔ ofAux γ ∈ Γ := by
  simp only [takes_self, neg_zero, auxAll_zero, mem_one_iff, eq_div_iff (show (auxMu : Fld) ≠ 0 by simp)]
  refine ⟨fun ⟨⟨a, p⟩, ⟨b, q⟩, ⟨c, r⟩, d, s⟩ => ?_, fun h => ?_⟩
  · obtain ⟨δ, e⟩ : ∃ δ : SL(2, FldInt), δ.1 = !![a, b; c * auxMu, d] :=
      ⟨⟨_, NumberField.RingOfIntegers.ext (by simpa [← p, ← q, ← r, ← s] using congr($(det_eq γ).1))⟩, rfl⟩
    convert ofSL_mem (γ := δ) (by simp [mem_Γ₀, e]) using 1
    rw [ofSL_eq]; congr 1; entries [e, Subtype.ext_iff, ← p, ← q, ← r, ← s]
  · obtain ⟨δ, ⟨c, m⟩, e | e⟩ := mem_Γ.1 h
    · have k i j : (δ i j : Fld) = γ i j := toArch.injective congr(($e i j).1)
      simp [← k, m, mul_comm]
    · exact (odd_ne _ _ (ofSL_eq δ ▸ e)).elim

theorem exists_generator {A J : FractionalIdeal (nonZeroDivisors FldInt) Fld} (n : A ≠ 0) (z : J ≠ 0) (l : J ≤ 1) :
    ∃ a ∈ A, a ≠ 0 ∧ A ≤ A * J + spanSingleton _ a := by
  obtain ⟨a, e⟩ := IsDedekindDomain.exists_add_spanSingleton_mul_eq (mul_le_of_le_one_right' (a := A) l) (mul_ne_zero n z) one_ne_zero
  rw [mul_one] at e
  obtain rfl | k := eq_or_ne a 0
  · obtain ⟨a, m, k⟩ : ∃ a ∈ A, a ≠ 0 := by simpa [eq_zero_iff] using n
    exact ⟨a, m, k, e.ge.trans (by simp)⟩
  · exact ⟨a, spanSingleton_le_iff_mem.1 (le_add_self.trans e.le), k, e.ge⟩
theorem exists_det_one {A B C D : FractionalIdeal (nonZeroDivisors FldInt) Fld} (p : A * D ≠ 0) (q : B * C ≠ 0) (e : A * D + B * C = 1) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, ∃ d ∈ D, b * c + a * d = 1 := by
  have k {A D J : FractionalIdeal (nonZeroDivisors FldInt) Fld} (p : A * D ≠ 0) (q : J ≠ 0) (e : A * D + J = 1) :
      ∃ a ∈ A, spanSingleton _ a * D ≠ 0 ∧ J + spanSingleton _ a * D = 1 := by
    obtain ⟨a, m, n, l⟩ := exists_generator (left_ne_zero_of_mul p) q (le_add_self.trans e.le)
    refine ⟨a, m, mul_ne_zero (spanSingleton_ne_zero_iff.2 n) (right_ne_zero_of_mul p), le_antisymm ?_ ?_⟩
    · grw [spanSingleton_le_iff_mem.2 m, add_comm, e]
    · refine e.ge.trans (sup_le ?_ le_self_add)
      grw [l, add_mul, mul_right_comm, show A * D ≤ 1 from le_self_add.trans e.le, one_mul]
  obtain ⟨a, x, p, e⟩ := k p q e
  obtain ⟨b, y, -, e⟩ := k q p e
  rw [add_comm] at e
  obtain ⟨_, r, _, s, e⟩ := (mem_add ..).1 (e.ge (one_mem_one _))
  obtain ⟨c, u, rfl⟩ := mem_singleton_mul.1 r
  obtain ⟨d, v, rfl⟩ := mem_singleton_mul.1 s
  exact ⟨a, x, b, y, c, u, d, v, e⟩
theorem exists_takes (c d) : ∃ γ, Takes γ c d := by
  let A i j := auxAll fun t => (![-d t, d t + 1] i - ![-c t, c t + 1] j + 1) / 2
  obtain ⟨a, p, b, q, c, r, d, s, e⟩ := exists_det_one (A := A 0 0) (B := A 0 1) (C := A 1 0) (D := A 1 1)
    (by simp [A, auxAll_ne_zero]) (by simp [A, auxAll_ne_zero]) <| by
    simp only [A, ← auxAll_add]
    rw [auxAll_eq_coe fun t => by simp; omega, auxAll_eq_coe fun t => by simp; omega, ← _root_.map_add, Ideal.isCoprime_iff_add.1, _root_.map_one]
    refine .prod_left fun i _ => .prod_right fun j _ => ?_
    obtain rfl | n := eq_or_ne i j
    · have k {I : Ideal FldInt} {a b : ℕ} (h : a = 0 ∨ b = 0) : IsCoprime (I ^ a) (I ^ b) := by rcases h with h | h <;> simp [h, Ideal.isCoprime_iff_sup_eq]
      exact k (by simp; omega)
    · exact .pow (IsDedekindDomain.HeightOneSpectrum.isCoprime_of_ne _ _ (datum.aux_injective.ne n))
  obtain ⟨γ, k⟩ : ∃ γ : SL(2, AuxInt), γ.1 = !![⟨a, mem_auxInt p⟩, ⟨b, mem_auxInt q⟩; -⟨c, mem_auxInt r⟩, ⟨d, mem_auxInt s⟩] :=
    ⟨⟨_, (det_fin_two_of ..).trans (Subtype.ext (show a * d - b * -c = 1 by linear_combination e))⟩, rfl⟩
  refine ⟨γ, fun i j => ?_⟩
  rw [k]; fin_cases i <;> fin_cases j
  exacts [p, q, neg_mem_auxAll.2 r, s]

theorem exists_mu_inv : ∃ u : AuxInt, u.1 = (auxMu : Fld)⁻¹ ∧ auxMu * auxAdele u = 1 :=
  (IsLocalization.Away.algebraMap_isUnit (S := AuxInt) auxMu).exists_right_inv.imp fun _ e =>
    ⟨eq_inv_of_mul_eq_one_right (congrArg Subtype.val e), by simpa using congr(auxAdele $e)⟩
theorem exists_fricke_aux (γ) : ∃ δ, fricke * ofAux γ = ofAux δ * fricke ∧ ∀ c d, Takes γ c d → Takes δ (-c) (-d) := by
  obtain ⟨u, a, b⟩ := exists_mu_inv
  obtain ⟨δ, e⟩ : ∃ δ : SL(2, AuxInt), δ.1 = !![γ 1 1, -(u * γ 1 0); -(algebraMap _ _ auxMu * γ 0 1), γ 0 0] :=
    ⟨⟨_, by refine .trans ?_ (det_eq γ); ext; have : (auxMu : Fld) ≠ 0 := (by simp); simp [a]; grind⟩, rfl⟩
  refine ⟨δ, by have := Leg.mu.root_mul_inv; have := mu_root_sq; entries [e] <;> grind, fun c d h i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [e, a, neg_mem_auxAll]
  on_goal 3 => exact mul_mem_auxAll mu_mem_auxAll (h ..) fun t => by simp; omega
  on_goal 2 => rw [← mu_mul_mem, mul_inv_cancel_left₀ (by simp)]
  all_goals exact auxAll_le (fun t => by simp <;> omega) (h ..)

theorem exists_unit_gen (k) : ∃ u, auxAdele u = (Leg.unit k).val ∧ spanSingleton _ u.1 = auxPow (Leg.unit k).cls := by
  simp only [auxPow_eq]
  let S : AddSubgroup ((Fin datum.d → ℤ) × Cls) := {
    carrier := {k | ∃ u, auxAdele u = (Leg.unit k).val ∧ spanSingleton _ u.1 = auxAll (padCls (Leg.unit k).cls)}
    zero_mem' := ⟨1, by simp [Leg.cls]⟩
    add_mem' := fun ⟨u, a, b⟩ ⟨v, c, d⟩ => ⟨u * v, by
      simp [Leg.unit_add, Leg.val_mul, Leg.cls, padCls_add, auxAll_add, ← a, ← b, ← c, ← d]⟩
    neg_mem' := fun {k} ⟨u, a, b⟩ => by
      have n := spanSingleton_ne_zero_iff.1 (b ▸ auxAll_ne_zero _)
      have e : spanSingleton _ u.1⁻¹ = auxAll (padCls (-(Leg.unit k).cls)) := by rw [padCls_neg, auxAll_neg, ← b, spanSingleton_inv]
      refine ⟨⟨_, mem_auxInt (e ▸ mem_spanSingleton_self ..)⟩, (Leg.unit k).isUnit_val.mul_left_cancel ?_, by rwa [Leg.unit_neg]⟩
      rw [Leg.unit_neg, Leg.val_mul_inv, ← a, ← _root_.map_mul, ← auxAdele.map_one]; exact congrArg _ (Subtype.ext (mul_inv_cancel₀ n)) }
  change k ∈ S
  rw [show k = (k.1, 0) + ∑ i, k.2 i • (0, Pi.single i 1) by ext <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]]
  refine S.add_mem ?_ (sum_mem fun i _ => S.zsmul_mem (show ∃ _, _ from ⟨algebraMap _ _ (datum.auxGen i), ?_, ?_⟩) _)
  · obtain ⟨u, e⟩ := Leg.exists_unit k.1
    exact ⟨algebraMap _ _ u.1, by simp [e], (coeIdeal_span_singleton _).symm.trans (by simp [Ideal.span_singleton_eq_top.2 u.isUnit])⟩
  · exact (auxAdele_int _).trans (Leg.val_eq (datum.auxGen_mem i) (by simpa [archLog_apply, Leg.unit, Pi.single_apply, ← Pi.zero_def, Prod.mk_zero_zero] using datum.exp_logRoot i)).symm
  · refine (coeIdeal_span_singleton _).symm.trans ?_
    rw [← auxPow_eq, auxPow, Fintype.prod_eq_single i (by simp +contextual [Leg.unit, Leg.cls])]; simp [datum.span_auxGen, Leg.unit, Leg.cls, coeIdeal_pow]
end

theorem elementary {R : Type} [CommRing R] [IsArtinianRing R] (g : SL(2, R)) : ∃ a b c d, lower a * upper b * lower c * upper d = g := by
  obtain ⟨n, z, e⟩ := IsArtinian.exists_pow_succ_smul_dvd (g 1 0) (1 : R)
  have d := det_eq g
  obtain ⟨t, u⟩ : ∃ t, IsUnit (g 1 0 + t * g 0 0) := by
    refine ⟨1 - g 1 0 * z, not_not.1 fun k => ?_⟩
    obtain ⟨I, _, m⟩ := exists_max_ideal_of_mem_nonunits k
    rw [← Ideal.Quotient.eq_zero_iff_mem] at m
    apply_fun Ideal.Quotient.mk I at e d
    simp only [smul_eq_mul, pow_succ, mul_assoc, map_mul, map_sub, map_add, map_one, map_pow, mul_eq_mul_left_iff, pow_eq_zero_iff'] at e d m
    obtain e | e := e <;> simp_all
  obtain ⟨w, k⟩ := u.exists_right_inv
  refine ⟨-t, (g 0 0 - 1) * w, g 1 0 + t * g 0 0, (g 1 1 + t * g 0 1 - 1) * w, ?_⟩
  clear e u; entries [] <;> grind


theorem mem_sheetEntryIdeal {e} {γ : SL(2, AuxInt)} : (∀ i j, (γ i j).1 ∈ sheetEntryIdeal e i j) ↔ Takes γ 0 (padCls e) := by
  refine forall₂_congr fun i j => iff_of_eq (congrArg (_ ∈ ·) ?_)
  fin_cases i <;> fin_cases j <;> simp [sheetEntryIdeal, auxPow, auxAll, padCls] <;> (try left) <;> congr! 2 <;> omega
theorem exists_omega (e : Cls) : ∃ ω : SL(2, AuxInt), (e = 0 → ω = 1) ∧ ∀ i j, (ω i j).1 ∈ sheetEntryIdeal e i j ∧ (ofAux ω i j).2 = ((1 : G) i j).2 := by
  simp only [forall_and, mem_sheetEntryIdeal]
  obtain rfl | n := eq_or_ne e 0
  · exact ⟨1, by simp [takes_zero]⟩
  obtain ⟨γ, t⟩ := exists_takes 0 (padCls e)
  let f : G →* SL(2, ModN) := SpecialLinearGroup.map (RingHom.snd ..)
  obtain ⟨δ, m, k⟩ : ∃ δ ∈ Γ₀, f (ofSL δ) = (f (ofAux γ))⁻¹ := by
    have := elementary (f (ofAux γ))⁻¹
    simp only [(show Function.Surjective toModN from Ideal.Quotient.mk_surjective).exists] at this
    obtain ⟨a, b, c, d, k⟩ := this
    exact ⟨lower (auxMu * a) * upper b * lower (auxMu * c) * upper d, by repeat' first | apply mul_mem | simp [mem_Γ₀], by rw [← k]; entries [f]⟩
  refine ⟨_, (absurd · n), t.mul (takes_zero.2 (ofSL_eq δ ▸ ofSL_mem m)), fun i j => ?_⟩
  change f (ofAux (γ * δ.map (algebraMap ..))) i j = f 1 i j
  simp [← ofSL_eq, k]
irreducible_def omegaMat (e : Cls) : SL(2, AuxInt) := (exists_omega e).choose
def sheetMatrix (e : Cls) : G := ofAux (omegaMat e)
@[simp] theorem omegaMat_zero : omegaMat 0 = 1 := omegaMat_def 0 ▸ (exists_omega 0).choose_spec.1 rfl
@[simp] theorem sheetMatrix_zero : sheetMatrix 0 = 1 := by simp [sheetMatrix]
theorem omegaMat_mem (e i j) : (omegaMat e i j).1 ∈ sheetEntryIdeal e i j := omegaMat_def e ▸ ((exists_omega e).choose_spec.2 i j).1
theorem sheetMatrix_snd (e i j) : (sheetMatrix e i j).2 = ((1 : G) i j).2 := by rw [sheetMatrix, omegaMat_def]; exact ((exists_omega e).choose_spec.2 i j).2

def hop (r : Leg) : G := dil r * sheetMatrix r.cls
theorem hop_eq_dilation_of_class_eq_zero {r : Leg} (z : r.cls = 0) : hop r = dil r := by simp [hop, z]
@[simp] theorem neighbourMatrix_one : hop 1 = 1 := (hop_eq_dilation_of_class_eq_zero rfl).trans dil_one

def Carries (γ : G) (e e' : Cls) : Prop := (sheetMatrix e')⁻¹ * γ * sheetMatrix e ∈ Γ
variable {γ δ : G} {e e' e'' : Cls}

@[simp] theorem carries_zero : Carries γ 0 0 ↔ γ ∈ Γ := by simp [Carries]
@[simp] theorem carries_one (e) : Carries 1 e e := by simp [Carries]
theorem carries_sheetMatrix (e) : Carries (sheetMatrix e) 0 e := by simp [Carries]
theorem Carries.mul (h : Carries γ e' e'') (k : Carries δ e e') : Carries (γ * δ) e e'' := by simpa [Carries, mul_assoc] using Γ.mul_mem h k
theorem Carries.inv (h : Carries γ e e') : Carries γ⁻¹ e' e := by simpa [Carries, mul_assoc] using Γ.inv_mem h
theorem Carries.mk_eq (h : Carries γ e e') (g : G) : ((g * γ * sheetMatrix e : G) : G ⧸ Γ) = (g * sheetMatrix e' : G) :=
  (QuotientGroup.eq.2 (by simpa [Carries, mul_assoc] using h)).symm
theorem takes_omega (e) : Takes (omegaMat e) 0 (padCls e) := mem_sheetEntryIdeal.1 (omegaMat_mem e)
theorem carries_iff {γ} : Carries (ofAux γ) e e' ↔ Takes γ (padCls e) (padCls e') := by
  simp only [Carries, sheetMatrix, ← map_inv, ← map_mul, ← takes_zero]
  exact ⟨fun h => by simpa [mul_assoc] using ((takes_omega e').mul h).mul (takes_omega e).inv, fun h => ((takes_omega e').inv.mul h).mul (takes_omega e)⟩
theorem Carries.exists_aux (h : Carries γ e e') : ∃ δ, ofAux δ = γ ∨ ofAux δ * fricke = γ := by
  obtain ⟨δ, -, k | k⟩ := mem_Γ.1 h
  · exact ⟨omegaMat e' * δ.map (algebraMap ..) * (omegaMat e)⁻¹, .inl (by simp [← ofSL_eq, k, sheetMatrix, mul_assoc])⟩
  · obtain ⟨η, a, -⟩ := exists_fricke_aux (omegaMat e)⁻¹
    refine ⟨omegaMat e' * δ.map (algebraMap ..) * η, .inr ?_⟩
    simp only [map_mul, mul_assoc, ← a, ← ofSL_eq]; rw [← mul_assoc (ofSL _), k]; simp [sheetMatrix, mul_assoc]
theorem carries_of_mem {γ : SL(2, AuxInt)} (m : ∀ i j, (γ i j).1 ∈ sheetEntryIdeal e i j) : Carries (ofAux γ) 0 e :=
  carries_iff.2 (padCls_zero ▸ mem_sheetEntryIdeal.1 m)
theorem carries_self_iff {γ : SL(2, AuxInt)} : Carries (ofAux γ) e e ↔
    (γ 0 0).1 ∈ auxPow 0 ∧ (γ 0 1).1 ∈ auxPow (-e) ∧ (γ 1 0).1 / auxMu ∈ auxPow e ∧ (γ 1 1).1 ∈ auxPow 0 := by
  simp only [carries_iff, takes_self, auxPow_eq, padCls_zero, padCls_neg]
theorem Carries.exists_even (h : Carries γ e e') (o : γ 0 0 = 1) : ∃ δ, ofAux δ = γ :=
  h.exists_aux.imp fun δ k => k.resolve_right fun k => one_ne_zero (eq_zero_of_odd (δ := δ) (i := 0) (x := 1) (by simp [k, o]))
theorem carries_upper_iff {x} : Carries (upper x) e e ↔ ∃ a : AuxInt, a.1 ∈ auxPow (-e) ∧ auxAdele a = x := by
  have k a : Carries (upper (auxAdele a)) e e ↔ a.1 ∈ auxPow (-e) := by
    simp [show upper (auxAdele a) = ofAux (upper a) by entries [], carries_self_iff, auxPow_eq 0, FractionalIdeal.one_mem_one, FractionalIdeal.zero_mem]
  refine ⟨fun h => ?_, fun ⟨a, m, q⟩ => q ▸ (k a).2 m⟩
  obtain ⟨δ, q⟩ := h.exists_even rfl
  obtain rfl : auxAdele (δ 0 1) = x := congr($q 0 1)
  exact ⟨_, (k _).1 h, rfl⟩
theorem carries_slide_iff {x} : Carries (slide x) e e ↔ ∃ a : AuxInt, a.1 ∈ auxPow e ∧ auxAdele a = x := by
  have k a : Carries (slide (auxAdele a)) e e ↔ a.1 ∈ auxPow e := by
    simp [show slide (auxAdele a) = ofAux (lower (algebraMap _ _ auxMu * a)) by entries [], carries_self_iff, auxPow_eq 0,
      FractionalIdeal.one_mem_one, FractionalIdeal.zero_mem]
  refine ⟨fun h => ?_, fun ⟨a, m, q⟩ => q ▸ (k a).2 m⟩
  obtain ⟨δ, q⟩ := h.exists_even rfl
  obtain ⟨u, -, i⟩ := exists_mu_inv
  have q : auxAdele (δ 1 0) = auxMu * x := congr($q 1 0)
  obtain rfl : auxAdele (u * δ 1 0) = x := by rw [map_mul, q]; linear_combination x * i
  exact ⟨_, (k _).1 h, rfl⟩
theorem carries_upper {a : FldInt} (m : (a : Fld) ∈ auxPow (-e)) : Carries (upper (toAdele a)) e e := carries_upper_iff.2 ⟨_, m, auxAdele_int a⟩
theorem carries_slide {a : FldInt} (m : (a : Fld) ∈ auxPow e) : Carries (slide a) e e := carries_slide_iff.2 ⟨_, m, auxAdele_int a⟩
theorem carries_fricke (e) : Carries fricke e (-e) := by
  obtain ⟨δ, q, t⟩ := exists_fricke_aux (omegaMat e)
  have c : Carries (ofAux δ) 0 (-e) := carries_iff.2 (by simpa [padCls_neg] using t _ _ (takes_omega e))
  simpa [← q, sheetMatrix] using (c.mul (carries_zero.2 fricke_mem)).mul (carries_sheetMatrix e).inv
theorem exists_unit_pair (k) : ∃ u v : AuxInt, u * v = 1 ∧ auxAdele u = (Leg.unit k).root ^ 2 ∧ auxAdele v = (Leg.unit k)⁻¹.root ^ 2 ∧
    u.1 ∈ auxAll (padCls (Leg.unit k).cls) ∧ v.1 ∈ auxAll (-padCls (Leg.unit k).cls) := by
  obtain ⟨u, a, b⟩ := exists_unit_gen k
  obtain ⟨v, c, d⟩ := exists_unit_gen (-k)
  rw [Leg.unit_neg] at c d
  have : auxAdele (u * v) = auxAdele 1 := by simp [a, c]
  simp only [Leg.root_sq, ← padCls_neg, ← auxPow_eq]
  exact ⟨u, v, Subtype.ext (toArch.injective congr($this.1)), a, c, b.le (FractionalIdeal.mem_spanSingleton_self ..), d.le (FractionalIdeal.mem_spanSingleton_self ..)⟩
theorem carries_unit (k e) : Carries (dil (.unit k * .unit k)) (e + (Leg.unit k * .unit k).cls) e := by
  obtain ⟨u, v, o, a, b, c, d⟩ := exists_unit_pair k
  obtain ⟨δ, q⟩ : ∃ δ : SL(2, AuxInt), δ.1 = !![u, 0; 0, v] := ⟨⟨_, by simpa⟩, rfl⟩
  rw [show dil (.unit k * .unit k) = ofAux δ by entries [q, a, b, coe_dil, Leg.root_mul, sq], carries_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [q, FractionalIdeal.zero_mem, Leg.cls, padCls_add]
  exacts [auxAll_le (fun t => by simp [Leg.cls]; omega) c, auxAll_le (fun t => by simp [Leg.cls]; omega) d]
theorem exists_conj_aux (k γ) : ∃ δ, (dil (.unit k))⁻¹ * ofAux γ * dil (.unit k) = ofAux δ ∧
    ∀ e e', Carries (ofAux γ) e e' → Carries (ofAux δ) (e + (Leg.unit k).cls) (e' + (Leg.unit k).cls) := by
  obtain ⟨u, v, o, a, b, c, d⟩ := exists_unit_pair k
  obtain ⟨δ, q⟩ : ∃ δ : SL(2, AuxInt), δ.1 = !![γ 0 0, v * γ 0 1; u * γ 1 0, γ 1 1] := ⟨⟨_, by simp; linear_combination det_eq γ - γ 0 1 * γ 1 0 * o⟩, rfl⟩
  refine ⟨δ, by have := (Leg.unit k).root_mul_inv; entries [q, a, b, coe_dil] <;> grind, fun e e' h => carries_iff.2 fun i j => ?_⟩
  rw [carries_iff] at h
  fin_cases i <;> fin_cases j <;> simp [q, padCls_add]
  exacts [auxAll_le (fun t => by simp) (h ..), mul_mem_auxAll d (h ..) fun t => by simp; omega,
    mul_mem_auxAll c (h ..) fun t => by simp; omega, auxAll_le (fun t => by simp) (h ..)]
theorem Carries.conj_unit (h : Carries γ e e') (k) : Carries ((dil (.unit k))⁻¹ * γ * dil (.unit k)) (e + (Leg.unit k).cls) (e' + (Leg.unit k).cls) := by
  obtain ⟨δ, rfl | rfl⟩ := h.exists_aux <;> obtain ⟨η, q, t⟩ := exists_conj_aux k δ
  · exact q ▸ t _ _ h
  have a := t (-e) e' (by simpa using h.mul (carries_fricke e).inv)
  have b := (carries_fricke _).mul (carries_unit k (e - (Leg.unit k).cls))
  rw [neg_sub, sub_eq_neg_add _ e] at b
  convert a.mul b using 1
  · rw [← q, dil_mul]; simp only [mul_assoc]; rw [← mul_assoc (dil _) fricke, dil_mul_fricke]; group
  · simp [Leg.cls]
theorem conj_heckeMatrix_unit_mem (k) (m : γ ∈ Γ₀.map ofSL) : (hop (.unit k))⁻¹ * γ * hop (.unit k) ∈ Γ₀.map ofSL := by
  obtain ⟨γ, m, rfl⟩ := m
  have c := (carries_zero.2 (ofSL_mem m)).conj_unit k
  obtain ⟨δ, q, -⟩ := exists_conj_aux k (γ.map (algebraMap ..))
  obtain ⟨η, n, e | e⟩ := mem_Γ.1 c
  · exact ⟨η, n, by simp [e, hop, mul_assoc]⟩
  · simp only [ofSL_eq, q, sheetMatrix, ← map_inv, ← map_mul] at e; exact (odd_ne _ _ e).elim

end RankTwoForms.Lattices
