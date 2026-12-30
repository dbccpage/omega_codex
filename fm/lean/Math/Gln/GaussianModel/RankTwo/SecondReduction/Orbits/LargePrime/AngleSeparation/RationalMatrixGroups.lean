import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.AngleSeparation.FiniteOrderAngles
import Gln.GaussianModel.RankTwo.Lattices.SpaceOfLattices

noncomputable section
namespace RankTwoForms.Integers.Orbits.Apart
open Lattices Filter Matrix Angle IsDedekindDomain
open scoped MatrixGroups

abbrev Frac := Fld × ModN

def toFrac : FldInt →+* Frac := (algebraMap _ _).prod toModN
def fracAdele : Frac →+* Adele := toArch.prodMap (.id _)
def toRat : SL(2, FldInt) →* SL(2, Frac) := SpecialLinearGroup.map toFrac
def ofRat : SL(2, Frac) →* G := SpecialLinearGroup.map fracAdele

@[simp] theorem toFrac_fst (a) : (toFrac a).1 = a := rfl
@[simp] theorem toFrac_snd (a) : (toFrac a).2 = toModN a := rfl
theorem toFrac_injective : Function.Injective toFrac := fun _ _ e => NumberField.RingOfIntegers.ext (congrArg Prod.fst e)
@[simp] theorem toRat_apply (γ i j) : toRat γ i j = toFrac (γ i j) := rfl
@[simp] theorem ofRat_toRat (γ) : ofRat (toRat γ) = ofSL γ := rfl

abbrev shear (x : Fld) : SL(2, Frac) := lower (auxMu * x, 0)

theorem ofRat_shear (x : Fld) : ofRat (shear x) = slide (Adele.inf (toArch x)) := by entries [ofRat]; ext : 1 <;> simp [fracAdele]

def reflect (a : SL(2, Frac)) : SL(2, Frac) := ⟨!![a 1 1, -(((auxMu : Fld)⁻¹, 1) * a 1 0); -(((auxMu : Fld), 1) * a 0 1), a 0 0],
  .trans (by ext <;> simp; field [show (auxMu : Fld) ≠ 0 by simp]; ring) (det_eq a)⟩

@[simp] theorem coe_reflect (a) : (reflect a).1 = !![a 1 1, -(((auxMu : Fld)⁻¹, 1) * a 1 0); -(((auxMu : Fld), 1) * a 0 1), a 0 0] := rfl
@[simp] theorem reflect_reflect (a) : reflect (reflect a) = a := by apply ext_entries <;> ext <;> simp
theorem reflect_shear (x) : (reflect (shear x))⁻¹ = upper (x, 0) := by apply ext_entries <;> ext <;> simp [adjugate_fin_two]

theorem reflect_mul (a b) : reflect (a * b) = reflect a * reflect b := by
  have : (auxMu : Fld) ≠ 0 := by simp
  apply ext_entries <;> simp only [mul_entry, coe_reflect] <;> ext <;> simp <;> grind

theorem fricke_mul_ofRat (a) : fricke * ofRat a = ofRat (reflect a) * fricke := by
  have e : fracAdele (auxMu, 1) = Leg.mu.root ^ 2 := mu_root_sq ▸ Prod.ext rfl toModN_auxMu.symm
  have i : fracAdele ((auxMu : Fld)⁻¹, 1) * fracAdele (auxMu, 1) = 1 := by simp [← map_mul, Prod.mk_one_one]
  have := Leg.mu.root_mul_inv
  apply ext_entries <;> simp only [mul_entry] <;> simp [ofRat] <;> grind

theorem exists_denominator {J : Type} [Finite J] (x : J → Frac) : ∃ d ≠ 0, ∀ j, ∃ a, toFrac a = toFrac d * x j := by
  obtain ⟨d, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors FldInt) fun j => (x j).1
  refine ⟨natLevel * d, mul_ne_zero (mod_cast natLevel_pos.ne') (nonZeroDivisors.coe_ne_zero d), fun j => ?_⟩
  obtain ⟨a, e⟩ := h j
  exact ⟨natLevel * a, Prod.ext (by simp [e, Algebra.smul_def, mul_assoc]) (by simp)⟩

theorem exists_conj (b : SL(2, Frac)) : ∃ d ≠ 0, ∀ u : SL(2, FldInt), (∀ i j, d ∣ (u.1 - 1) i j) → ∃ γ ∈ Γ₀, toRat u * b = b * toRat γ := by
  obtain ⟨d, n, h⟩ := exists_denominator fun i : Fin 2 × Fin 2 => b i.1 i.2
  choose Z e using fun i j => h (i, j)
  refine ⟨d * d * auxMu, by simpa, fun u this => ?_⟩
  choose X k using this
  let f := toFrac.mapMatrix (m := Fin 2)
  replace e : f (of Z) = toFrac d • b.1 := Matrix.ext e
  have a : (toRat u).1 = 1 + (toFrac d * toFrac d) • f (auxMu • of X) := Matrix.ext fun i j => by
    have := congrArg toFrac (k i j); simp [f, one_apply] at this ⊢; linear_combination this
  have k : f (1 + (of Z).adjugate * (auxMu • of X) * of Z) = (b⁻¹ * toRat u * b).1 := by
    rw [map_add, map_mul, map_mul, RingHom.map_adjugate, e]
    simp [a, adjugate_smul, mul_add, add_mul, adjugate_mul, smul_smul]
  let γ : SL(2, FldInt) := ⟨1 + (of Z).adjugate * (auxMu • of X) * of Z, (map_eq_one_iff _ toFrac_injective).1 ((toFrac.map_det _).trans (k ▸ (b⁻¹ * toRat u * b).2))⟩
  exact ⟨γ, show _ ∣ (1 + (of Z).adjugate * (auxMu • of X) * of Z) 1 0 by simp [-smul_of], by rw [show toRat γ = _ from Subtype.ext k]; group⟩

theorem finite_lattices (b) : (Set.range fun γ => ((ofInt γ * ofRat b : G) : Lattices.Lat)).Finite := by
  suffices h : ∀ b, (Set.range fun γ => ((ofSL γ * ofRat b : G) : Lattices.Lat)).Finite by
    refine ((h b).union (h (reflect b))).subset (Set.range_subset_iff.2 fun γ => ?_)
    obtain ⟨δ, m, rfl | rfl⟩ := γ.cases
    exacts [.inl ⟨δ, by simp⟩, .inr ⟨δ, mk_eq_mk.2 ⟨.fricke, by simp [mul_assoc, fricke_mul_ofRat]⟩⟩]
  intro b
  obtain ⟨d, z, h⟩ := exists_conj b
  have := Ideal.finiteQuotientOfFreeOfNeBot (.span {d}) (by simpa)
  let H := (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk (.span {d}))).ker
  refine (Set.finite_range fun γ : _ ⧸ H => ((ofSL γ.out * ofRat b : G) : Lattices.Lat)).subset (Set.range_subset_iff.2 fun γ => ⟨γ, ?_⟩)
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul H γ
  obtain ⟨δ, m, k⟩ := h u fun i j => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 congr($(u.2.trans (map_one (SpecialLinearGroup.map (Ideal.Quotient.mk _))).symm) i j))
  exact (mk_eq_mk.2 ⟨.of δ (mem_Γ₀.1 m), by simpa [e, mul_assoc] using congrArg ofRat k.symm⟩).symm

variable {𝔭 : HeightOneSpectrum FldInt} {x : Fld}

theorem inv_le_mu (l : 1 < 𝔭.valuation Fld x) : 𝔭.valuation Fld x⁻¹ ≤ 𝔭.valuation Fld auxMu := by
  have free : Squarefree (Ideal.span {auxMu}) := datum.span_mu ▸ Finset.squarefree_prod_of_pairwise_isCoprime
    (fun i _ j _ n => (HeightOneSpectrum.isCoprime_of_ne _ _ (datum.aux_injective.ne n)).isRelPrime) fun i _ => (datum.aux i).irreducible.squarefree
  have k := mt (𝔭.intValuation_le_pow_iff_dvd auxMu 2).1 fun d => 𝔭.prime.2.1 (free _ (sq 𝔭.asIdeal ▸ d))
  obtain ⟨i, e⟩ : ∃ i, 𝔭.intValuation auxMu = .exp i := ⟨_, (WithZero.exp_log (𝔭.intValuation_ne_zero _ auxMu_ne_zero)).symm⟩
  obtain ⟨j, f⟩ : ∃ i, 𝔭.valuation Fld x = .exp i := ⟨_, (WithZero.exp_log (zero_lt_one.trans l).ne').symm⟩
  rw [𝔭.valuation_of_algebraMap]
  simp only [map_inv₀, e, f, ← WithZero.exp_neg, ← WithZero.exp_zero, WithZero.exp_lt_exp, WithZero.exp_le_exp] at l k ⊢; omega

theorem exists_step {a b : Fld} {m n : FldInt} (m0 : m ≠ 0) (n0 : n ≠ 0) (x0 : x ≠ 0) (b0 : b ≠ 0) (l : 𝔭.valuation Fld x⁻¹ ≤ 𝔭.valuation Fld m)
    (le : 𝔭.valuation Fld a ≤ 𝔭.valuation Fld (m * b)) : ∃ (t : FldInt) (c : Fld), c = a + m * t * b ∧
      𝔭.valuation Fld c = 𝔭.valuation Fld (b / x) ∧ 𝔭.valuation Fld (b + x * c) ≤ 𝔭.valuation Fld (n * c) := by
  replace m0 : (m : Fld) ≠ 0 := by simpa
  obtain ⟨t, near⟩ := 𝔭.exists_valuation_sub_lt_of_integer (x := -(x⁻¹ / m) - a / (m * b)) (Valuation.map_sub_le _
    (by rw [Valuation.map_neg, map_div₀]; exact div_le_one_of_le₀ l zero_le) (by rw [map_div₀]; exact div_le_one_of_le₀ le zero_le))
    (.mk0 (𝔭.valuation Fld (n * x⁻¹ / (m * x))) (by simp_all))
  generalize k : algebraMap FldInt Fld t - _ = e at near
  rw [Units.val_mk0, map_div₀, lt_div_iff₀ (by simp_all [zero_lt_iff]), ← map_mul] at near
  have s : 𝔭.valuation Fld (e * (m * x) - 1) = 1 := (Valuation.map_sub_eq_of_lt_right _ (near.trans_le (by
    rw [map_mul, map_one]; exact mul_le_one' (𝔭.valuation_le_one n) (l.trans (𝔭.valuation_le_one m))))).trans (map_one _)
  refine ⟨t, b / x * (e * (m * x) - 1), by simp only [← k]; field, by rw [map_mul, s, mul_one], ?_⟩
  rw [show b + x * (b / x * (e * (m * x) - 1)) = b * (e * (m * x)) by field, ← mul_assoc (n : Fld), map_mul _ _ (_ - _), s, mul_one, div_eq_mul_inv, mul_left_comm (n : Fld),
    map_mul _ b, map_mul _ b]
  grw [near]

variable {Δ : Subgroup SL(2, Frac)} (int : ∀ γ ∈ Γ₀, toRat γ ∈ Δ)
include int

theorem exists_divisible (m : shear x ∈ Δ) (m' : upper (x, 0) ∈ Δ) (l : 1 < 𝔭.valuation Fld x) (n : ℕ) :
    ∃ g ∈ Δ, 𝔭.valuation Fld (g 0 1).1 ≤ 𝔭.valuation Fld (g 1 1).1 ∧ 𝔭.valuation Fld (g 1 1).1 = 𝔭.valuation Fld (auxMu * x * x)⁻¹ ^ n := by
  induction n with
  | zero => exact ⟨1, one_mem _, by simp⟩
  | succ n h =>
    obtain ⟨g, mem, le, eq⟩ := h
    have x0 : x ≠ 0 := by rintro rfl; simp at l
    have b0 : (g 1 1).1 ≠ 0 := fun e => by simpa [e, x0] using eq.symm
    obtain ⟨t, a, ea, va, le⟩ := exists_step (𝔭 := 𝔭) (x := auxMu * x) (a := (g 0 1).1) one_ne_zero auxMu_ne_zero (by simpa) b0
      (by simpa [div_eq_mul_inv] using div_le_one_of_le₀ (inv_le_mu l) zero_le) (by simpa)
    obtain ⟨u, b, eb, vb, le⟩ := exists_step auxMu_ne_zero one_ne_zero x0 (fun e => by simpa [e, x0, b0] using va.symm) (inv_le_mu l) le
    obtain ⟨h, k⟩ : ∃ h, h = upper (x, 0) * (toRat (lower (auxMu * u)) * (shear x * (toRat (upper t) * g))) := ⟨_, rfl⟩
    have e : (h 1 1).1 = b ∧ (h 0 1).1 = a + x * b := by simp only [k, mul_entry]; simp [eb, ea, -mul_eq_mul_left_iff]; constructor <;> ring
    refine ⟨h, k ▸ mul_mem m' (mul_mem (int _ (by simp [mem_Γ₀])) (mul_mem m (mul_mem (int _ (by simp [mem_Γ₀])) mem))), by simpa [e] using le, ?_⟩
    rw [e.1, vb, map_div₀, va, ← map_div₀, div_div, div_eq_mul_inv, map_mul, eq, pow_succ]

theorem shear_mem {g} (m : g ∈ Δ) {d : Fld} {a b : FldInt} (e : a = d * (g 0 1).1) (f : b = d * (g 1 1).1) (u : FldInt) : shear (u • (natLevel * d ^ 2)) ∈ Δ := by
  obtain ⟨γ, k⟩ : ∃ γ : SL(2, FldInt), γ.1 = !![1 + auxMu * u * natLevel * a * b, -auxMu * u * natLevel * a ^ 2; auxMu * (u * natLevel * b ^ 2), 1 - auxMu * u * natLevel * a * b] :=
    ⟨⟨_, by simp; ring⟩, rfl⟩
  convert mul_mem (inv_mem m) (mul_mem (int γ (by simp [mem_Γ₀, k])) m)
  have det : (g 0 0).1 * (g 1 1).1 - (g 0 1).1 * (g 1 0).1 = 1 := congrArg Prod.fst (det_eq g)
  rw [eq_inv_mul_iff_mul_eq]
  apply ext_entries <;> simp only [mul_entry] <;> ext <;> simp [k, e, f, Algebra.smul_def] <;> grind

theorem exists_dense (r : ∀ a ∈ Δ, reflect a ∈ Δ) (m : shear x ∈ Δ) (n : x ∉ (algebraMap FldInt Fld).range) :
    ∃ M : Submodule FldInt Fld, (∀ y ∈ M, shear y ∈ Δ) ∧ Dense (M.map frac : Set Angle) := by
  refine ⟨{ carrier := {y | ∀ u : FldInt, shear (u • y) ∈ Δ}
            add_mem' := fun a b u => by simpa [shear, mul_add, ← lower_add] using mul_mem (a u) (b u)
            zero_mem' := by simp [shear, Prod.mk_zero_zero]
            smul_mem' := fun c y h u => by simpa only [mul_smul] using h (u * c) }, fun y h => by simpa using h 1, dense_map fun a z => ?_⟩
  obtain ⟨𝔭, l⟩ : ∃ 𝔭 : HeightOneSpectrum FldInt, 1 < 𝔭.valuation Fld x := by contrapose! n; exact HeightOneSpectrum.mem_integers_of_valuation_le_one _ _ n
  have div := exists_divisible int m (reflect_shear x ▸ inv_mem (r _ m)) l
  replace l : 1 < 𝔭.valuation Fld (auxMu * x * x) := by grw [map_mul, map_mul, ← inv_le_mu l]; simpa
  clear m n
  generalize auxMu * x * x = x at l div
  have x0 : x ≠ 0 := by rintro rfl; simp at l
  obtain ⟨k, big⟩ : ∃ k : ℕ, 1 < 𝔭.valuation Fld (a * natLevel) * (𝔭.valuation Fld x ^ k) ^ 2 := by
    obtain ⟨i, e⟩ : ∃ i, 𝔭.valuation Fld (a * natLevel) = .exp i := ⟨_, (WithZero.exp_log (by simp [z, natLevel_pos.ne'])).symm⟩
    obtain ⟨j, f⟩ : ∃ i, 𝔭.valuation Fld x = .exp i := ⟨_, (WithZero.exp_log (by simpa)).symm⟩
    simp only [e, f, ← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_lt_exp] at l ⊢
    exact ⟨i.natAbs + 1, by simp; nlinarith [neg_abs_le i, abs_nonneg i]⟩
  obtain ⟨g, mem, le, eq⟩ := div k
  have b0 : (g 1 1).1 ≠ 0 := fun e => by simpa [e, x0] using eq.symm
  obtain ⟨c, d, e⟩ := 𝔭.exists_primeCompl_mul_eq_of_integer ((g 0 1).1 / (g 1 1).1) (by rw [map_div₀]; exact div_le_one_of_le₀ le zero_le)
  refine ⟨_, shear_mem int mem (d := (d.1 : Fld) / (g 1 1).1) (a := c) (b := d) (e.symm.trans (by ring)) (by field), fun h => ?_⟩
  obtain ⟨b, -, h⟩ := frac_eq_zero.1 h
  refine (𝔭.valuation_le_one (K := Fld) b).not_gt (big.trans_eq ?_)
  have one : 𝔭.valuation Fld (d.1 : Fld) = 1 := 𝔭.valuation_eq_one_iff_notMem.2 d.2
  simp [h, Algebra.smul_def, eq, one, mul_assoc]

end RankTwoForms.Integers.Orbits.Apart
