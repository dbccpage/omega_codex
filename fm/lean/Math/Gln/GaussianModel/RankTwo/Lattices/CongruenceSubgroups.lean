import Gln.GaussianModel.RankTwo.Lattices.IdentityComponent

noncomputable section
namespace RankTwoForms.Lattices
open Matrix
open scoped MatrixGroups
variable {γ δ : IntMat} {M N : Ideal FldInt}

namespace IntMat

def low (γ : IntMat) : FldInt := γ.mu_dvd.choose
theorem corner_eq (γ : IntMat) : γ 1 0 = auxMu * γ.low := γ.mu_dvd.choose_spec
theorem low_eq {c} : γ.low = c ↔ γ 1 0 = auxMu * c := by simp [corner_eq]
@[simp] theorem low_one : low 1 = 0 := by simp [low_eq]
@[simp] theorem low_upper (n) : low (.upper n) = 0 := by simp [low_eq]
@[simp] theorem low_slide (n) : low (.slide n) = n := by simp [low_eq]
@[simp] theorem low_inv : γ⁻¹.low = -γ.low := by simp [low_eq, γ.corner_eq]
theorem low_mul (e : γ ∈ even) : (γ * δ).low = γ.low * δ 0 0 + γ 1 1 * δ.low := by
  simp [low_eq, e, Matrix.mul_apply, γ.corner_eq, δ.corner_eq]; ring
theorem det_low (e : γ ∈ even) : γ 0 0 * γ 1 1 - γ 0 1 * (auxMu * γ.low) = 1 := by rw [← corner_eq, det_eq]; simp [det, e]
theorem exists_of_det {a b c d : FldInt} (h : a * d - b * (auxMu * c) = 1) : ∃ γ ∈ even, γ.mat = !![a, b; auxMu * c, d] ∧ γ.low = c := by
  obtain ⟨δ, e⟩ : ∃ δ : SL(2, FldInt), δ.1 = !![a, b; auxMu * c, d] := ⟨⟨_, by simpa⟩, rfl⟩
  exact ⟨of δ (by simp [e]), by simp [e, low_eq]⟩
theorem ofInt_even (e : γ ∈ even) (i j) : ofInt γ i j = γ i j := by simp [ofInt_apply, leg, e]

end IntMat
open IntMat (even)

def gamma (N : Ideal FldInt) : Subgroup IntMat where
  carrier := {γ | γ ∈ even ∧ γ 0 0 - 1 ∈ N ∧ γ 0 1 ∈ N ∧ γ.low ∈ N ∧ γ 1 1 - 1 ∈ N}
  one_mem' := by simp
  mul_mem' := by
    simp +contextual [← Ideal.Quotient.eq_zero_iff_mem, sub_eq_zero, IntMat.mul_mem_even, IntMat.low_mul, Matrix.mul_apply]
  inv_mem' := by simp +contextual
abbrev Γm (N : Ideal FldInt) : Subgroup G := (gamma N).map ofInt

theorem mem_gamma : γ ∈ gamma N ↔ γ ∈ even ∧ γ 0 0 - 1 ∈ N ∧ γ 0 1 ∈ N ∧ γ.low ∈ N ∧ γ 1 1 - 1 ∈ N := .rfl
theorem gamma_le_even : gamma N ≤ even := fun _ h => h.1
@[simp] theorem upper_mem_gamma {n} : .upper n ∈ gamma N ↔ n ∈ N := by simp [mem_gamma]
@[simp] theorem slide_mem_gamma {n} : .slide n ∈ gamma N ↔ n ∈ N := by simp [mem_gamma]

def IntMat.residues (N : Ideal FldInt) (γ : IntMat) : Fin 4 → FldInt ⧸ N := fun i => Ideal.Quotient.mk N (![γ 0 0, γ 0 1, γ.low, γ 1 1] i)
theorem gamma_eq_iff (e : γ ∈ even) (f : δ ∈ even) : (γ : _ ⧸ gamma N) = δ ↔ γ.residues N = δ.residues N := by
  have a := congrArg (Ideal.Quotient.mk N) (IntMat.det_low e)
  simp only [map_sub, map_mul, map_one] at a
  simp [QuotientGroup.eq, mem_gamma, ← Ideal.Quotient.eq_zero_iff_mem, IntMat.mul_mem_even, IntMat.low_mul, Matrix.mul_apply, e, f, IntMat.residues,
    funext_iff, Fin.forall_fin_succ, γ.corner_eq, δ.corner_eq]
  constructor <;> rintro ⟨_, _, _, _⟩ <;> and_intros <;> grobner

instance gamma_normal (N) : (gamma N).Normal := ⟨fun γ m δ => by
  have k {γ δ} (m : γ ∈ gamma N) (e : δ ∈ even) : δ * γ * δ⁻¹ ∈ gamma N := by
    have a := congrArg (Ideal.Quotient.mk N) (IntMat.det_low e)
    simp only [mem_gamma, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, sub_eq_zero] at a m ⊢
    simp [IntMat.mul_mem_even, IntMat.low_mul, Matrix.mul_apply, e, m, γ.corner_eq, δ.corner_eq]
    and_intros <;> grobner
  obtain ⟨δ, _, rfl | rfl⟩ := δ.cases
  · exact k m (by simp)
  obtain ⟨η, e, a, b⟩ := IntMat.exists_of_det (a := γ 1 1) (b := -γ.low) (c := -γ 0 1) (d := γ 0 0) (by linear_combination IntMat.det_low m.1)
  have : .fricke * γ = η * .fricke := IntMat.mat_injective (by
    simp [m.1, e, a, funext_iff, Matrix.vecMul, dotProduct, γ.corner_eq, mul_comm auxMu])
  rw [mul_assoc _ _ γ, this]
  simpa [mul_assoc] using k (γ := η) (by simp [mem_gamma, e, a, b, mem_gamma.1 m]) (IntMat.of_mem_even δ ‹_›)⟩

theorem exists_gamma_cosets (N : Ideal FldInt) : ∃ f : Bool × (Fin 4 → FldInt ⧸ N) → IntMat ⧸ gamma N, f.Surjective := by
  refine ⟨fun z => ((IntMat.residues N).invFunOn even z.2 : _ ⧸ gamma N) * (cond z.1 .fricke 1 : IntMat), QuotientGroup.mk_surjective.forall.2 fun γ => ?_⟩
  obtain ⟨δ, m, e⟩ := γ.cases
  obtain ⟨a, b⟩ := Function.invFunOn_pos (f := IntMat.residues N) (s := even) ⟨_, IntMat.of_mem_even δ m, rfl⟩
  rw [← gamma_eq_iff a (by simp)] at b
  obtain rfl | rfl := e
  exacts [⟨(false, (IntMat.of δ m).residues N), by simp [b]⟩, ⟨(true, (IntMat.of δ m).residues N), by simp [b]⟩]
instance (N) [NeZero N] : (gamma N).FiniteIndex :=
  have := N.finiteQuotientOfFreeOfNeBot (NeZero.ne N)
  have := Finite.of_surjective _ (exists_gamma_cosets N).choose_spec; Subgroup.finiteIndex_of_finite_quotient
instance (p : RayPrime) : NeZero p.gen := ⟨p.gen_ne_zero⟩
instance neZero_asIdeal (v : IsDedekindDomain.HeightOneSpectrum FldInt) : NeZero v.asIdeal := ⟨v.ne_bot⟩
instance neZero_span (a : FldInt) [NeZero a] : NeZero (Ideal.span {a}) := ⟨by simp [NeZero.ne a]⟩
instance neZero_top : NeZero (⊤ : Ideal FldInt) := ⟨top_ne_bot⟩
theorem index_gamma_le (N) [NeZero N] : (gamma N).index ≤ 2 * N.absNorm ^ 4 :=
  have := N.finiteQuotientOfFreeOfNeBot (NeZero.ne N)
  (Nat.card_le_card_of_surjective _ (exists_gamma_cosets N).choose_spec).trans_eq (by simp [Nat.card_fun]; rfl)
theorem gamma_mono : Monotone gamma := fun _ _ l _ ⟨e, a, b, c, d⟩ => ⟨e, l a, l b, l c, l d⟩
theorem gamma_le (d : M ∣ N) : gamma N ≤ gamma M := gamma_mono (Ideal.le_of_dvd d)
theorem gamma_top : gamma ⊤ = even := by ext; simp [mem_gamma]
theorem Γm_le (N) : Γm N ≤ Γ := range_ofInt ▸ Subgroup.map_le_range ..

theorem exists_unit_val (k) : ∃ a b : FldInt, a * b = 1 ∧ (Leg.unit (k, 0)).val = a ∧ (Leg.unit (k, 0))⁻¹.val = b := by
  obtain ⟨u, e⟩ := Leg.exists_unit k
  exact ⟨u, ↑u⁻¹, u.mul_inv, e, left_inv_eq_right_inv (Leg.val_inv_mul _) (by rw [e, ← map_mul, u.mul_inv, map_one])⟩
theorem conj_unit_mem (k) {N γ} (m : γ ∈ Γm N) : (dil (.unit (k, 0)))⁻¹ * γ * dil (.unit (k, 0)) ∈ Γm N := by
  obtain ⟨γ, m, rfl⟩ := m
  obtain ⟨a, b, e, x, y⟩ := exists_unit_val k
  obtain ⟨δ, f, d, l⟩ := IntMat.exists_of_det (a := γ 0 0) (b := γ 0 1 * b) (c := a * γ.low) (d := γ 1 1)
    (by linear_combination IntMat.det_low m.1 - γ 0 1 * auxMu * γ.low * e)
  refine ⟨δ, mem_gamma.2 (by simp [d, f, l, mem_gamma.1 m, Ideal.mul_mem_left, Ideal.mul_mem_right]), ?_⟩
  apply ext_entries <;> rw [conj_dil] <;> simp [d, x, y, IntMat.ofInt_even, f, m.1, γ.corner_eq]; ring
theorem dil_unit_sq (k) : dil (.unit (k, 0) * .unit (k, 0)) ∈ Γ := by
  simpa [show (Leg.unit (k, 0) * .unit (k, 0)).cls = 0 from funext fun _ => by simp [Leg.cls, Leg.unit]] using carries_unit (k, 0) 0

end RankTwoForms.Lattices
