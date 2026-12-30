import Gln.Reciprocity.LocalLanglands.Archimedean.RealPlacesSum

set_option autoImplicit false

open Complex
open scoped Classical
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace MainClauses.ArithmeticGeometry.Arch
open AutomorphicRepresentationsGL hiding tR
open WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory.Inf

theorem multiset_eq_of_sum_characters_eq {ι G : Type} [Monoid G] (χ : ι → G →* ℂ) (inj : Function.Injective χ) (M N : Multiset ι)
    (h : ∀ g, (M.map fun i => χ i g).sum = (N.map fun i => χ i g).sum) : M = N := by
  have key (P : Multiset ι) (hP : P.toFinset ⊆ (M + N).toFinset) (g) : (P.map fun i => χ i g).sum = ∑ i ∈ (M + N).toFinset, (P.count i : ℂ) * χ i g := by
    rw [Finset.sum_multiset_map_count]
    simp only [nsmul_eq_mul]
    refine Finset.sum_subset hP fun i _ hi => ?_
    rw [Multiset.count_eq_zero.2 fun m => hi (Multiset.mem_toFinset.2 m), Nat.cast_zero, zero_mul]
  have li := linearIndependent_iff'.1 ((linearIndependent_monoidHom G ℂ).comp χ inj) (M + N).toFinset (fun i => (M.count i : ℂ) - N.count i) (by
    funext g
    have := h g
    rw [key M (by simp) g, key N (by simp) g] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply]
    exact sub_eq_zero.2 this)
  ext i
  by_cases m : i ∈ (M + N).toFinset
  · exact_mod_cast sub_eq_zero.1 (li i m)
  · rw [Multiset.mem_toFinset, Multiset.mem_add, not_or] at m
    rw [Multiset.count_eq_zero.2 m.1, Multiset.count_eq_zero.2 m.2]

theorem exp_inj {z w : ℂ} (h : ∀ s : ℝ, exp (s * z) = exp (s * w)) : z = w := by
  have d (z : ℂ) : HasDerivAt (fun s : ℝ => exp (s * z)) z 0 := by
    simpa using (((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const z).cexp).comp_ofReal
  have e := d z
  rw [funext h] at e
  exact e.unique (d w)

def ex (z : ℂ) : Multiplicative ℝ →* ℂ where
  toFun s := exp (s.toAdd * z)
  map_one' := by simp
  map_mul' a b := by simp [add_mul, exp_add]
theorem ex_ext (M N : Multiset ℂ) (h : ∀ s : ℝ, (M.map fun z => exp (s * (2 * z))).sum = (N.map fun z => exp (s * (2 * z))).sum) : M = N :=
  multiset_eq_of_sum_characters_eq (fun z => ex (2 * z)) (fun _ _ e => mul_left_cancel₀ two_ne_zero (exp_inj fun s => DFunLike.congr_fun e (.ofAdd s))) M N fun s => h s.toAdd

def ch (a : ℤ × ℂ) : ℂˣ →* ℂ where
  toFun u := chC a.1 a.2 u
  map_one' := by simp [chC]
  map_mul' u v := by
    simp only [chC, Units.val_mul, norm_mul, ofReal_mul]
    rw [mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _), mul_div_mul_comm, mul_zpow]
    ring
theorem ch_injective₂ : Function.Injective ch := fun a b e => by
  have h (ζ : ℂ) : chC a.1 a.2 (exp ζ) = chC b.1 b.2 (exp ζ) := DFunLike.congr_fun e (Units.mk0 _ (exp_ne_zero ζ))
  refine Prod.ext ?_ (mul_left_cancel₀ two_ne_zero (exp_inj fun s => ?_))
  · have : (a.1 : ℂ) * I = b.1 * I := exp_inj fun s => by
      have := h (s * I)
      simp only [chC, norm_exp_ofReal_mul_I, ofReal_one, div_one, one_cpow, mul_one, ← exp_int_mul] at this
      rw [mul_left_comm, this, mul_left_comm]
    exact_mod_cast mul_right_cancel₀ I_ne_zero this
  · have := h s
    simp only [chC, norm_exp_ofReal, norm_cpow] at this
    rwa [ofReal_exp, div_self (exp_ne_zero _), one_zpow, one_zpow, one_mul, one_mul] at this

def complexParameterCharacter (φ : Multiset (ℤ × ℂ)) (u : ℂˣ) : ℂ := (φ.map fun a => chC a.1 a.2 u).sum
theorem complex_parameter_eq_of_character_eq (φ φ' : Multiset (ℤ × ℂ)) (h : ∀ u : ℂˣ, (φ.map fun a => chC a.1 a.2 u).sum = (φ'.map fun a => chC a.1 a.2 u).sum) : φ = φ' :=
  multiset_eq_of_sum_characters_eq ch ch_injective₂ φ φ' h

def sg (e : Bool) (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : Multiset ℂ :=
  φ.bind fun a => a.1.elim (fun c => if c.1 = e then {(a.2 : ℂ) + c.2 * I} else 0) fun _ => 0
def up (e : Bool) (z : ℂ) : SymmetricPowerDeduction.RI × ℝ := (.inl (e, z.im), z.re)
def ind (b : ℤ × ℂ) : Multiset (SymmetricPowerDeduction.RI × ℝ) := (SymmetricPowerDeduction.RI.D b.1.natAbs b.2.im).map fun c => (c, b.2.re)

theorem tR_add_sum_sg (φ) (s : ℝ) : tR φ s + ((sg true φ).map fun z => exp (s * (2 * z))).sum = ((sg false φ).map fun z => exp (s * (2 * z))).sum := by
  simp only [tR, sg, Multiset.map_bind, Multiset.sum_bind, ← Multiset.sum_map_add]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  rcases a with ⟨⟨_ | _, t⟩ | c, x⟩ <;> simp

theorem ind_res (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : φ + φ + (sg true φ).map (up false) + (sg false φ).map (up true) =
    (restrictRealParameterToComplex φ).bind ind + (sg false φ).map (up false) + (sg true φ).map (up true) := by
  have e : φ + φ = φ.bind fun a => {a} + {a} := by rw [Multiset.bind_add, Multiset.bind_singleton, Multiset.map_id']
  rw [e]
  simp only [sg, restrictRealParameterToComplex, Multiset.map_bind, Multiset.bind_assoc, ← Multiset.bind_add]
  refine Multiset.bind_congr fun a _ => ?_
  rcases a with ⟨⟨_ | _, t⟩ | c, x⟩
  · simp [ind, up, SymmetricPowerDeduction.RI.D, ← Multiset.singleton_add, add_comm]
    exact add_assoc _ _ _
  · simp [ind, up, SymmetricPowerDeduction.RI.D, ← Multiset.singleton_add, add_comm, add_left_comm]
  · simp [ind, SymmetricPowerDeduction.RI.D, ← Multiset.singleton_add]
    rfl

theorem parR_ext (φ φ' : Multiset (SymmetricPowerDeduction.RI × ℝ)) (h : restrictRealParameterToComplex φ = restrictRealParameterToComplex φ') (h' : ∀ s, tR φ s = tR φ' s) : φ = φ' := by
  have e : sg false φ + sg true φ' = sg false φ' + sg true φ := ex_ext _ _ fun s => by
    simp only [Multiset.map_add, Multiset.sum_add, ← tR_add_sum_sg, h']
    ring
  ext a
  have a1 := congrArg (Multiset.count a) (ind_res φ)
  have a2 := congrArg (Multiset.count a) (ind_res φ')
  have a3 := congrArg (fun m => Multiset.count a (Multiset.map (up false) m)) e
  have a4 := congrArg (fun m => Multiset.count a (Multiset.map (up true) m)) e
  rw [h] at a1
  simp only [Multiset.map_add, Multiset.count_add] at a1 a2 a3 a4
  omega

theorem chC_add (k l : ℤ) (z w : ℂ) (u : ℂˣ) : chC (k + l) (z + w) u = chC k z u * chC l w u := by
  have n : (‖(u : ℂ)‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 u.ne_zero)
  rw [chC, chC, chC, zpow_add₀ (div_ne_zero u.ne_zero n), mul_add, cpow_add _ _ n]
  ring
theorem tC_bind_add_eq_mul (φ φ' : Multiset (ℤ × ℂ)) (u : ℂˣ) : complexParameterCharacter (φ.bind fun a => φ'.map fun b => (a.1 + b.1, a.2 + b.2)) u = complexParameterCharacter φ u * complexParameterCharacter φ' u := by
  simp only [complexParameterCharacter, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, Function.comp_def, chC_add, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]

theorem sum_tenP_eq_mul (f : SymmetricPowerDeduction.RI × ℝ → ℂ) (h : ∀ a b : SymmetricPowerDeduction.RI × ℝ, ((SymmetricPowerDeduction.RI.realWeilTensorDecomposition a.1 b.1).map fun c => f (c, a.2 + b.2)).sum = f a * f b) (φ φ' : Multiset (SymmetricPowerDeduction.RI × ℝ)) :
    ((tenP (l := locR) φ φ' : Multiset (SymmetricPowerDeduction.RI × ℝ)).map f).sum = (φ.map f).sum * (φ'.map f).sum := by
  show ((φ.bind fun a => φ'.bind fun b => (SymmetricPowerDeduction.RI.realWeilTensorDecomposition a.1 b.1).map fun c => (c, a.2 + b.2)).map f).sum = _
  simp only [Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, Function.comp_def, h, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]

theorem tR_tensor_eq (φ φ' : Multiset (SymmetricPowerDeduction.RI × ℝ)) (s : ℝ) : tR (tenP (l := locR) φ φ') s = tR φ s * tR φ' s := by
  refine sum_tenP_eq_mul _ (fun a b => ?_) φ φ'
  rcases a with ⟨⟨e, t⟩ | c, x⟩ <;> rcases b with ⟨⟨e', t'⟩ | c', y⟩
  · have : exp (s * (2 * (x + y + (t + t') * I))) = exp (s * (2 * (x + t * I))) * exp (s * (2 * (y + t' * I))) := by rw [← exp_add]; congr 1; ring
    cases e <;> cases e' <;> simp [SymmetricPowerDeduction.RI.realWeilTensorDecomposition, this]
  · simp [SymmetricPowerDeduction.RI.realWeilTensorDecomposition]
  · simp [SymmetricPowerDeduction.RI.realWeilTensorDecomposition]
  · simp only [SymmetricPowerDeduction.RI.realWeilTensorDecomposition, SymmetricPowerDeduction.RI.D]
    split_ifs <;> simp

def realIrreducibleCharacter (u : ℂˣ) (a : SymmetricPowerDeduction.RI × ℝ) : ℂ := a.1.elim (fun c => chC 0 (a.2 + c.2 * I) u) fun c => chC (c.1 : ℕ) (a.2 + c.2 * I) u + chC (-(c.1 : ℕ)) (a.2 + c.2 * I) u
theorem tC_resRC_eq_sum_tI (φ) (u : ℂˣ) : complexParameterCharacter (restrictRealParameterToComplex φ) u = (φ.map (realIrreducibleCharacter u)).sum := by
  simp only [complexParameterCharacter, restrictRealParameterToComplex, Multiset.map_bind, Multiset.sum_bind]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  rcases a with ⟨c | c, x⟩ <;> simp [realIrreducibleCharacter]
theorem sum_tI_D_eq_chC_add (u : ℂˣ) (m : ℤ) (t x : ℝ) : ((SymmetricPowerDeduction.RI.D m.natAbs t).map fun c => realIrreducibleCharacter u (c, x)).sum = chC m (x + t * I) u + chC (-m) (x + t * I) u := by
  have k (n : ℕ) : ((SymmetricPowerDeduction.RI.D n t).map fun c => realIrreducibleCharacter u (c, x)).sum = chC n (x + t * I) u + chC (-n) (x + t * I) u := by
    unfold SymmetricPowerDeduction.RI.D
    split_ifs with h
    · simp [realIrreducibleCharacter]
    · obtain rfl : n = 0 := by omega
      simp [realIrreducibleCharacter]
  rw [k]
  rcases Int.natAbs_eq m with e | e
  · rw [← e]
  · rw [← e, add_comm, show (m.natAbs : ℤ) = -m by omega]
theorem tC_resRC_tensor_eq (φ φ' : Multiset (SymmetricPowerDeduction.RI × ℝ)) (u : ℂˣ) : complexParameterCharacter (restrictRealParameterToComplex (tenP (l := locR) φ φ')) u = complexParameterCharacter (restrictRealParameterToComplex φ) u * complexParameterCharacter (restrictRealParameterToComplex φ') u := by
  rw [tC_resRC_eq_sum_tI, tC_resRC_eq_sum_tI, tC_resRC_eq_sum_tI]
  refine sum_tenP_eq_mul _ (fun a b => ?_) φ φ'
  have z (x y t t' : ℝ) : ((x + y : ℝ) : ℂ) + ((t + t' : ℝ) : ℂ) * I = (x + t * I) + (y + t' * I) := by push_cast; ring
  rcases a with ⟨c | c, x⟩ <;> rcases b with ⟨c' | c', y⟩
  · simp only [SymmetricPowerDeduction.RI.realWeilTensorDecomposition, Multiset.map_singleton, Multiset.sum_singleton, realIrreducibleCharacter, Sum.elim_inl, z, ← chC_add, add_zero]
  · simp only [SymmetricPowerDeduction.RI.realWeilTensorDecomposition, Multiset.map_singleton, Multiset.sum_singleton, realIrreducibleCharacter, Sum.elim_inl, Sum.elim_inr, z, mul_add, ← chC_add, zero_add]
  · simp only [SymmetricPowerDeduction.RI.realWeilTensorDecomposition, Multiset.map_singleton, Multiset.sum_singleton, realIrreducibleCharacter, Sum.elim_inl, Sum.elim_inr, z, add_mul, ← chC_add, add_zero]
  · have e := sum_tI_D_eq_chC_add u (((c.1 : ℕ) : ℤ) + (c'.1 : ℕ)) (c.2 + c'.2) (x + y)
    rw [show (((c.1 : ℕ) : ℤ) + (c'.1 : ℕ)).natAbs = c.1 + c'.1 by omega] at e
    have e' := sum_tI_D_eq_chC_add u (((c.1 : ℕ) : ℤ) - (c'.1 : ℕ)) (c.2 + c'.2) (x + y)
    rw [z, neg_add, chC_add, chC_add] at e
    rw [z, neg_sub', sub_neg_eq_add, chC_add, sub_eq_add_neg _ ((c'.1 : ℕ) : ℤ), chC_add, ← sub_eq_add_neg] at e'
    simp only [SymmetricPowerDeduction.RI.realWeilTensorDecomposition, Multiset.map_add, Multiset.sum_add]
    rw [e, e']
    simp only [realIrreducibleCharacter, Sum.elim_inr]
    ring

end MainClauses.ArithmeticGeometry.Arch
