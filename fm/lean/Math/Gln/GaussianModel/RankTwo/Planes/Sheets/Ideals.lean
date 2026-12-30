import Gln.GaussianModel.RankTwo.Planes.Problem

noncomputable section
namespace RankTwoForms.Planes.Sheets
open Lattices Matrix Filter FractionalIdeal
open scoped MatrixGroups nonZeroDivisors

abbrev PrimeExponents : Type := Option (Fin datum.k) → ℤ
variable {a b e e' e'' t t' : PrimeExponents} {x y : Fld}

def wide : Cls →+ PrimeExponents := .mk' (fun c i => i.elim 0 c) fun _ _ => funext fun i => by cases i <;> rfl
@[simp] theorem wide_none (c) : wide c none = 0 := rfl
@[simp] theorem wide_some (c i) : wide c (some i) = c i := rfl

def ideal (a : PrimeExponents) : FractionalIdeal FldInt⁰ Fld := ∏ i, ((datum.aux i).asIdeal : FractionalIdeal FldInt⁰ Fld) ^ a i
def natIdeal (a : PrimeExponents) : Ideal FldInt := ∏ i, (datum.aux i).asIdeal ^ (a i).toNat

@[simp] theorem ideal_zero : ideal 0 = 1 := by simp [ideal]
theorem ideal_add (a b) : ideal (a + b) = ideal a * ideal b := by
  simp only [ideal, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => zpow_add₀ (coeIdeal_ne_zero.2 (datum.aux i).ne_bot) ..
theorem ideal_zsmul (n : ℤ) (a) : ideal (n • a) = ideal a ^ n := by simp [ideal, -Fintype.prod_option, ← Finset.prod_zpow, ← _root_.zpow_mul, mul_comm]
theorem ideal_wide (c) : ideal (wide c) = auxPow c := by simp [ideal, auxPow]

theorem coe_prod {ι : Type} [Fintype ι] (I : ι → Ideal FldInt) : ((∏ i, I i : Ideal _) : FractionalIdeal FldInt⁰ Fld) = ∏ i, (I i : FractionalIdeal FldInt⁰ Fld) :=
  map_prod (coeIdealHom FldInt⁰ Fld) ..
theorem coe_natIdeal (p : 0 ≤ a) : natIdeal a = ideal a :=
  (coe_prod _).trans (Finset.prod_congr rfl fun i _ => by rw [coeIdeal_pow, ← zpow_natCast, Int.toNat_of_nonneg (p i)])
theorem ideal_one : ideal 1 = spanSingleton _ (auxMu : Fld) := by rw [← coeIdeal_span_singleton, auxMu, datum.span_mu, coe_prod]; simp [ideal]
theorem ideal_const (n : ℤ) : ideal n = spanSingleton _ ((auxMu : Fld) ^ n) := by
  rw [← zsmul_one, ideal_zsmul, ideal_one]; cases n <;> simp [spanSingleton_inv]

theorem ideal_anti (l : b ≤ a) : ideal a ≤ ideal b := by
  rw [← add_sub_cancel b a, ideal_add, ← coe_natIdeal (sub_nonneg.2 l)]; exact mul_le_of_le_one_right' coeIdeal_le_one
theorem weaken (m : x ∈ ideal a) (l : ∀ i, b i ≤ a i) : x ∈ ideal b := ideal_anti l m
theorem mem_mul (m : x ∈ ideal a) (n : y ∈ ideal b) : x * y ∈ ideal (a + b) := ideal_add a b ▸ mul_mem_mul m n
theorem mem_zero : x ∈ ideal 0 ↔ ∃ z : FldInt, z = x := by rw [ideal_zero, mem_one_iff]
theorem int_mem (z : FldInt) : (z : Fld) ∈ ideal 0 := mem_zero.2 ⟨z, rfl⟩
theorem mu_mem (n : ℕ) : (auxMu : Fld) ^ n ∈ ideal (n : ℤ) := by rw [ideal_const, zpow_natCast]; apply mem_spanSingleton_self
theorem mem_of_dvd {z} (n : ℕ) : auxMu ^ n ∣ z → (z : Fld) ∈ ideal (n : ℤ) := fun ⟨c, e⟩ => by simpa [e] using mem_mul (mu_mem n) (int_mem c)
theorem mem_natIdeal (p : 0 ≤ a) {z} : z ∈ natIdeal a ↔ (z : Fld) ∈ ideal a := by rw [← coe_natIdeal p, mem_coeIdeal]; simp

theorem mem_auxInt (m : x ∈ ideal a) : x ∈ AuxInt := by
  obtain ⟨n, l⟩ := Finite.exists_le fun i => (a i).natAbs
  obtain ⟨z, e⟩ := mem_zero.1 (weaken (mem_mul m (mu_mem n)) fun i => by have := l i; simp; omega)
  exact ⟨z, _, ⟨n, rfl⟩, by simp [e]⟩

def Has (r : Leg) (a : PrimeExponents) : Prop := ∃ x : AuxInt, auxAdele x = r.val ∧ x.1 ∈ ideal a

theorem has_one : Has 1 0 := ⟨1, by simp, int_mem 1⟩
theorem Has.mul {r s} : Has r a → Has s b → Has (r * s) (a + b) := fun ⟨x, e, m⟩ ⟨y, f, n⟩ => ⟨x * y, by rw [map_mul, e, f, Leg.val_mul], mem_mul m n⟩

theorem has_zpow {r : Leg} {z : FldInt} (v : r.val = z) (s : ideal a = spanSingleton _ (z : Fld)) (n : ℤ) : Has (r ^ n) (n • a) := by
  have m : (z : Fld)⁻¹ ∈ ideal (-a) := by rw [← neg_one_zsmul, ideal_zsmul, s, _root_.zpow_neg_one, spanSingleton_inv]; apply mem_spanSingleton_self
  have o : z ≠ 0 := fun e => by simpa [v, e] using r.val_mul_inv
  have i : Has r⁻¹ (-a) := ⟨⟨_, mem_auxInt m⟩, left_inv_eq_right_inv (by
    rw [v, ← auxAdele_int, ← map_mul, ← map_one auxAdele]; exact congrArg _ (Subtype.ext (by simp [o]))) r.val_mul_inv, m⟩
  induction n with
  | zero => simpa using has_one
  | succ n h => rw [_root_.zpow_add_one, add_smul, one_smul]; exact h.mul ⟨_, (auxAdele_int z).trans v.symm, s ▸ mem_spanSingleton_self ..⟩
  | pred n h => rw [_root_.zpow_sub_one, sub_smul, one_smul, sub_eq_add_neg]; exact h.mul i

theorem has_unit (k) : Has (.unit k) (wide (Leg.unit k).cls) := by
  have add {k l} (a : Has (.unit k) (wide (Leg.unit k).cls)) (b : Has (.unit l) (wide (Leg.unit l).cls)) : Has (.unit (k + l)) (wide (Leg.unit (k + l)).cls) := by
    simpa [Leg.unit_add, Leg.cls] using a.mul b
  rw [← k.fst_add_snd]
  obtain ⟨u, e⟩ := Leg.exists_unit k.1
  refine add ⟨_, (auxAdele_int u).trans e.symm, by rw [Leg.cls_unit_zero, map_zero]; apply int_mem⟩ ?_
  induction k.2 using Pi.single_induction with
  | zero => simpa [Prod.mk_zero_zero, Leg.cls] using has_one
  | add _ _ a b => simpa using add a b
  | single i n =>
    convert has_zpow (r := .unit (0, Pi.single i 1)) (a := wide (Pi.single i (datum.ord i)))
      (Leg.val_eq (datum.auxGen_mem i) (by simpa [archLog_apply, Leg.unit, Pi.single_apply, ← Pi.zero_def, Prod.mk_zero_zero] using datum.exp_logRoot i))
      (by rw [← coeIdeal_span_singleton, datum.span_auxGen, ideal_wide, coeIdeal_pow]; simp [auxPow, Pi.single_apply]) n using 1
    · refine Leg.ext (show _ = n • (Leg.unit _).log from ?_); ext <;> simp [Leg.unit, Pi.single_apply, mul_comm]
    · ext (_ | j) <;> simp +contextual [Leg.unit, Leg.cls, Pi.single_apply, mul_comm]

theorem has_unit_mul (k) (n : ℤ) : Has (.unit k * .mu ^ n) (wide (Leg.unit k).cls + n) := (has_unit k).mul (by simpa using has_zpow Leg.val_mu ideal_one n)

def expo (e j : PrimeExponents) : Fin 2 → PrimeExponents := ![fun i => (j i - e i) / 2, fun i => (j i + e i + 1) / 2]

def Maps (A : Matrix (Fin 2) (Fin 2) AuxInt) (e e' t : PrimeExponents) : Prop := ∀ j r c, (A r c).1 ∈ ideal (expo e' (j + t) r - expo e j c)

theorem Maps.mul {A B} (h : Maps A e' e'' t') (k : Maps B e e' t) : Maps (A * B) e e'' (t + t') := fun j r c => by
  rw [Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum, ← mem_coe]
  exact sum_mem fun m _ => by simpa [add_assoc] using mem_mul (h (j + t) r m) (k j m c)

theorem Maps.adjugate {A} (h : Maps A e e' t) : Maps A.adjugate e' e t := fun j r c => by
  have m := weaken (b := expo e (j + t) r - expo e' j c) (h (j - t) c.rev r.rev) fun i => by fin_cases r <;> fin_cases c <;> simp [expo] <;> omega
  rw [← mem_coe] at m ⊢
  fin_cases r <;> fin_cases c <;> simpa [adjugate_fin_two, -mem_coe] using m

theorem maps_diagonal {x y : AuxInt} (m : x.1 ∈ ideal a) (n : y.1 ∈ ideal b) (e) : Maps (diagonal ![x, y]) e (e + b - a) (a + b) := fun j r c => by
  fin_cases r <;> fin_cases c
  exacts [weaken m fun i => by simp [expo]; omega, zero_mem _, zero_mem _, weaken n fun i => by simp [expo]; omega]

theorem maps_scalar {x : AuxInt} (m : x.1 ∈ ideal a) (e) : Maps (x • 1) e e (a + a) := by
  convert maps_diagonal m m e using 1 <;> simp [smul_one_eq_diagonal]

theorem maps_fricke (e) : Maps !![0, -1; algebraMap _ _ auxMu, 0] (-e) e 1 := fun j r c => by
  fin_cases r <;> fin_cases c
  exacts [zero_mem _, weaken (int_mem (-1)) fun i => by simp [expo]; omega, weaken (mem_of_dvd 1 (pow_one _).dvd) fun i => by simp [expo]; omega, zero_mem _]

theorem maps_int (γ : IntMat) : ∃ t : ℤ, γ.leg = .mu ^ t ∧ Maps (γ.mat.map (algebraMap _ _)) 0 0 t := by
  have m {z} (d : auxMu ∣ z) := mem_of_dvd (z := z) 1 (by simpa)
  by_cases e : γ ∈ IntMat.even
  · refine ⟨0, by simp [IntMat.leg, e], fun j r c => ?_⟩
    fin_cases r <;> fin_cases c <;> first | exact weaken (m γ.mu_dvd) fun i => by simp [expo]; omega | exact weaken (int_mem _) fun i => by simp [expo] <;> omega
  have d i := m (z := γ i i) (by simpa [IntMat.det, e] using γ.det_dvd_diag i)
  refine ⟨1, by simp [IntMat.leg, e], fun j r c => ?_⟩
  fin_cases r <;> fin_cases c <;> [refine weaken (d _) ?_; refine weaken (int_mem _) ?_; refine weaken (m γ.mu_dvd) ?_; refine weaken (d _) ?_] <;> simp [expo] <;> omega

theorem maps_omega (e) : Maps (omegaMat e).1 0 (wide e) 0 := fun j r c => by
  have m := omegaMat_mem e r c
  have z : ((datum.aux none).asIdeal : FractionalIdeal FldInt⁰ Fld) = ideal (Pi.single none 1) := by simp [ideal]
  simp only [sheetEntryIdeal, z, ← ideal_wide, ← ideal_add] at m
  fin_cases r <;> fin_cases c <;> refine weaken m fun i => ?_ <;> cases i <;> simp [expo] <;> omega

theorem maps_carries {γ e e'} (h : Carries (ofAux γ) e e') : Maps γ.1 (wide e) (wide e') 0 := by
  obtain ⟨δ, rfl⟩ : ∃ δ, omegaMat e' * δ * (omegaMat e)⁻¹ = γ := ⟨(omegaMat e')⁻¹ * γ * omegaMat e, by group⟩
  obtain ⟨a, b, c, d⟩ := (carries_self_iff (γ := δ) (e := 0)).1 (by simpa [Carries, sheetMatrix, mul_assoc] using h)
  simp only [neg_zero, ← ideal_wide, map_zero] at a b c d
  replace c := mem_mul c (mu_mem 1)
  rw [pow_one, div_mul_cancel₀ _ (by simp)] at c
  have : Maps δ.1 0 0 0 := fun j r s => by
    fin_cases r <;> fin_cases s <;> [refine weaken a ?_; refine weaken b ?_; refine weaken c ?_; refine weaken d ?_] <;> simp [expo] <;> omega
  simpa using ((maps_omega e').mul this).mul (maps_omega e).adjugate

end RankTwoForms.Planes.Sheets
