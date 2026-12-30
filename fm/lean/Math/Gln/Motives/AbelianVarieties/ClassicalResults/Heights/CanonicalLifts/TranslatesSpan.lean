import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.ConjugateThetaPointDefs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
open ShtukaTheory.Abelian Complex
open SiegelFamily (sym siegel pos classicalThetaSeries IsClassicalThetaFunction)
open scoped Real

namespace ThetaTranslatesSpan
variable {g d : ℕ}

theorem mem_of_sum_mem {V ι κ : Type*} [AddCommGroup V] [Module ℂ V] (W : Submodule ℂ V) (A : κ → V →ₗ[ℂ] V) (l : κ → ι → ℂ)
    (hW : ∀ j, ∀ f ∈ W, A j f ∈ W) (hl : ∀ c c', (∀ j, l j c = l j c') → c = c') (S : Finset ι) :
    ∀ w : ι → V, (∀ j c, A j (w c) = l j c • w c) → ∑ c ∈ S, w c ∈ W → ∀ c ∈ S, w c ∈ W := by
  classical
  induction S using Finset.induction_on with
  | empty => intro w _ _ c hc; simp at hc
  | insert c₁ S h₁ ih =>
    intro w hw hs
    rw [Finset.sum_insert h₁] at hs
    have key : ∀ c ∈ S, w c ∈ W := fun c hc => by
      obtain ⟨j, hj⟩ : ∃ j, l j c ≠ l j c₁ := not_forall.1 fun h => h₁ (hl c c₁ h ▸ hc)
      refine (W.smul_mem_iff (sub_ne_zero.2 hj)).1 (ih (fun c => (l j c - l j c₁) • w c) (fun i c => ?_) ?_ c hc)
      · rw [map_smul, hw, smul_comm]
      · have h := W.sub_mem (hW j _ hs) (W.smul_mem (l j c₁) hs)
        rw [map_add, map_sum, hw, smul_add, add_sub_add_left_eq_sub, Finset.smul_sum, ← Finset.sum_sub_distrib] at h
        simpa only [hw, sub_smul] using h
    intro c hc
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact (W.add_mem_iff_left (W.sum_mem key)).1 hs
    · exact key c hc

def expo (d : ℕ) (τ : sym g) (y z : Fin g → ℂ) : ℂ := π * I * d * ∑ i, ∑ j, y i * τ.1 i j * y j + 2 * π * I * d * ∑ i, y i * z i

def ser (d : ℕ) (τ : sym g) (x z : Fin g → ℂ) : ℂ := ∑' ν : Fin g → ℤ, exp (expo d τ ((fun i => (ν i : ℂ)) + x) z)

theorem vth_eq_ser (c : Fin g → Fin d) (τ : sym g) : classicalThetaSeries d c τ = ser d τ fun i => ((c i : ℕ) : ℂ) / d := rfl

theorem ser_int (τ : sym g) (x : Fin g → ℂ) (n : Fin g → ℤ) : ser d τ (x + fun i => (n i : ℂ)) = ser d τ x := by
  funext z
  refine Eq.trans (tsum_congr fun ν => ?_)
    ((Equiv.addRight n).tsum_eq fun ν : Fin g → ℤ => exp (expo d τ ((fun i => (ν i : ℂ)) + x) z))
  congr 2
  funext i
  simp only [Pi.add_apply, Equiv.coe_addRight, Int.cast_add]
  ring

theorem expo_add_single (τ : sym g) (y z : Fin g → ℂ) (j : Fin g) (t : ℂ) :
    expo d τ y (z + Pi.single j t) = expo d τ y z + 2 * π * I * d * (y j * t) := by
  simp only [expo, Pi.add_apply, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring

theorem exponent_add_single (τ : sym g) (y z : Fin g → ℂ) (j : Fin g) (t : ℂ) : expo d τ (y + Pi.single j t) z =
    π * I * d * t ^ 2 * τ.1 j j + 2 * π * I * d * t * z j + expo d τ y (z + t • τ.1 j) := by
  have h1 : ∑ i, y i * τ.1 i j * t = t * ∑ i, y i * τ.1 j i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [τ.2 i j]; ring
  have h2 : ∑ i, t * τ.1 j i * y i = t * ∑ i, y i * τ.1 j i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∑ i, y i * (t * τ.1 j i) = t * ∑ i, y i * τ.1 j i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [expo, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib, Pi.single_apply, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.smul_apply, smul_eq_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [h1, h2, h3]
  ring

def op (m : (Fin g → ℂ) → ℂ) (δ : Fin g → ℂ) : ((Fin g → ℂ) → ℂ) →ₗ[ℂ] (Fin g → ℂ) → ℂ where
  toFun f z := m z * f (z + δ)
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

theorem op_apply (m f : (Fin g → ℂ) → ℂ) (δ z : Fin g → ℂ) : op m δ f z = m z * f (z + δ) := rfl

theorem op_one (hd : 0 < d) (τ : sym g) (x : Fin g → ℂ) (j : Fin g) :
    op 1 (Pi.single j (d : ℂ)⁻¹) (ser d τ x) = exp (2 * π * I * x j) • ser d τ x := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  funext z
  rw [op_apply, Pi.one_apply, one_mul, Pi.smul_apply, smul_eq_mul, ser, ser, ← tsum_mul_left]
  refine tsum_congr fun ν => ?_
  rw [expo_add_single, ← exp_add, exp_eq_exp_iff_exists_int]
  refine ⟨ν j, ?_⟩
  simp only [Pi.add_apply]
  field_simp
  ring

theorem op_tau (hd : 0 < d) (τ : sym g) (x : Fin g → ℂ) (j : Fin g) :
    op (fun z => exp (π * I / d * τ.1 j j + 2 * π * I * z j)) ((d : ℂ)⁻¹ • τ.1 j) (ser d τ x) =
      ser d τ (x + Pi.single j (d : ℂ)⁻¹) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  funext z
  rw [op_apply, ser, ser, ← tsum_mul_left]
  refine tsum_congr fun ν => ?_
  rw [← add_assoc, exponent_add_single, ← exp_add]
  congr 2
  field_simp

theorem pos_add (τ : sym g) (a b : HomologyBasisIndex g → ℚ) : pos τ (toR (a + b)) = pos τ (toR a) + pos τ (toR b) := by
  funext i
  simp only [pos, toR, Pi.add_apply, Rat.cast_add, ofReal_add, mul_add, Finset.sum_add_distrib]
  ring

theorem pos_inr (τ : sym g) (j : Fin g) (t : ℚ) : pos τ (toR (Pi.single (.inr j) t)) = Pi.single j (t : ℂ) := by
  funext i
  by_cases h : i = j <;> simp [pos, toR, h]

theorem pos_inl (τ : sym g) (j : Fin g) (t : ℚ) : pos τ (toR (Pi.single (.inl j) t)) = (t : ℂ) • τ.1 j := by
  funext i
  rw [pos, Finset.sum_eq_single j (fun k _ h => by simp [toR, h]) (by simp), τ.2 i j]
  simp [toR, mul_comm]

def spn (d : ℕ) (τ : sym g) : Submodule ℂ ((Fin g → ℂ) → ℂ) :=
  .span ℂ {f | ∃ s : Fin d → HomologyBasisIndex g → ℚ, ∑ i, s i = 0 ∧ f = prodTh τ s}

theorem stable (hd : 0 < d) (τ : sym g) (k : HomologyBasisIndex g) (m : (Fin g → ℂ) → ℂ)
    (h : ∀ u, ∃ κ, ∀ z, m z * classicalThetaSeries 1 0 τ (z + u + pos τ (toR (Pi.single k 1))) = κ * classicalThetaSeries 1 0 τ (z + u)) :
    ∀ f ∈ spn d τ, op m (pos τ (toR (Pi.single k (d : ℚ)⁻¹))) f ∈ spn d τ := by
  refine (Submodule.span_le (p := (spn d τ).comap _)).2 ?_
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  set δ : HomologyBasisIndex g → ℚ := Pi.single k ((e + 1 : ℕ) : ℚ)⁻¹ with hδ
  let s' : Fin (e + 1) → HomologyBasisIndex g → ℚ := fun i => δ + s i - (Pi.single 0 (Pi.single k 1) : Fin (e + 1) → HomologyBasisIndex g → ℚ) i
  have hs' : ∑ i, s' i = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hs, Finset.sum_pi_single', ite_eq_left (Finset.mem_univ _), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, hδ, ← Pi.single_smul', nsmul_eq_mul, mul_inv_cancel₀ (by positivity), add_zero, sub_self]
  have h0 : δ + s 0 = s' 0 + Pi.single k 1 := by simp [s']
  have h1 : ∀ i : Fin e, δ + s i.succ = s' i.succ := fun i => by simp [s']
  obtain ⟨κ, hκ⟩ := h (pos τ (toR (s' 0)))
  have hne : ∏ i, ex (qd τ (s' i) / 2) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => exp_ne_zero _
  have key : op m (pos τ (toR δ)) (prodTh τ s) = (κ * (∏ i, ex (qd τ (s i) / 2)) / ∏ i, ex (qd τ (s' i) / 2)) • prodTh τ s' := by
    funext z
    have h2 : m z * ∏ i, classicalThetaSeries 1 0 τ (z + pos τ (toR δ) + pos τ (toR (s i))) = κ * ∏ i, classicalThetaSeries 1 0 τ (z + pos τ (toR (s' i))) := by
      simp only [add_assoc, ← pos_add]
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, h0, pos_add, ← add_assoc, ← mul_assoc, hκ, mul_assoc]
      simp only [h1]
    rw [op_apply, Pi.smul_apply, smul_eq_mul, prodTh, prodTh, Finset.prod_mul_distrib, Finset.prod_mul_distrib, mul_left_comm, h2]
    field_simp
  rw [SetLike.mem_coe, Submodule.mem_comap, key]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s', hs', rfl⟩)

theorem all_of_one (hd : 0 < d) (τ : sym g) (W : Submodule ℂ ((Fin g → ℂ) → ℂ))
    (h : ∀ x j, ser d τ x ∈ W → ser d τ (x + Pi.single j (d : ℂ)⁻¹) ∈ W) (c₀ c : Fin g → Fin d) (h₀ : classicalThetaSeries d c₀ τ ∈ W) :
    classicalThetaSeries d c τ ∈ W := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  let P : AddSubmonoid (Fin g → ℂ) :=
    { carrier := {y | ∀ x, ser d τ x ∈ W → ser d τ (x + y) ∈ W}
      add_mem' := fun ha hb x hx => add_assoc x _ _ ▸ hb _ (ha x hx)
      zero_mem' := fun x hx => (add_zero x).symm ▸ hx }
  have h1 : ∑ j, ((c j : ℕ) + (d - c₀ j)) • (Pi.single j (d : ℂ)⁻¹ : Fin g → ℂ) ∈ P :=
    P.sum_mem fun j _ => P.nsmul_mem (fun x => h x j) _
  have h2 := h1 _ (vth_eq_ser c₀ τ ▸ h₀)
  rw [vth_eq_ser, ← ser_int τ _ 1]
  convert h2 using 2
  funext i
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Pi.one_apply, Int.cast_one]
  rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_sub (c₀ i).2.le]
  field_simp
  ring

end ThetaTranslatesSpan
open ThetaTranslatesSpan

theorem lSpan (quasi : LQuasi) (series : SiegelFamily.StSeries) (basis : SiegelFamily.StBasis) : ThetaTranslateProductsSpan := by
  intro g d τ hτ c hd
  have cl : IsClassicalThetaFunction 1 τ 0 fun z => classicalThetaSeries 1 0 τ (z + 0) := (((series g).2.2 1 0 one_pos).2 τ hτ).2 0
  simp only [add_zero] at cl
  have hA : ∀ j, ∀ f ∈ spn d τ, op 1 (Pi.single j (d : ℂ)⁻¹) f ∈ spn d τ := fun j => by
    have h := stable hd τ (.inr j) 1 fun u => ⟨1, fun z => by rw [pos_inr, Rat.cast_one, cl.one, Pi.one_apply]⟩
    rwa [pos_inr, Rat.cast_inv, Rat.cast_natCast] at h
  have hB : ∀ j, ∀ f ∈ spn d τ, op (fun z => exp (π * I / d * τ.1 j j + 2 * π * I * z j)) ((d : ℂ)⁻¹ • τ.1 j) f ∈ spn d τ := fun j => by
    have h := stable hd τ (.inl j) (fun z => exp (π * I / d * τ.1 j j + 2 * π * I * z j)) fun u =>
      ⟨exp (π * I / d * τ.1 j j - π * I * τ.1 j j - 2 * π * I * u j), fun z => by
        rw [pos_inl, Rat.cast_one, one_smul, cl.tau, ← mul_assoc, ← exp_add]
        congr 2
        simp only [Pi.add_apply, Pi.zero_apply, Nat.cast_one]
        ring⟩
    rwa [pos_inl, Rat.cast_inv, Rat.cast_natCast] at h
  have h0 : ∑ i : Fin d, (0 : Fin d → HomologyBasisIndex g → ℚ) i = 0 := by simp
  obtain ⟨k, hk⟩ := (basis g d τ 0 hd hτ).2 _ ((quasi g τ hτ).2.2 d 0 h0).1
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, k c₀ ≠ 0 := by
    refine not_forall.1 fun h => (basis g 1 τ (pos τ (toR 0)) one_pos hτ).1.ne_zero 0 (funext fun z => ?_)
    have h1 := hk z
    simp only [h, zero_mul, Finset.sum_const_zero] at h1
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h1
    exact (mul_eq_zero.1 hi).resolve_left (exp_ne_zero _)
  have hs : ∑ c, k c • classicalThetaSeries d c τ ∈ spn d τ := Submodule.subset_span ⟨0, h0, funext fun z => by simp [hk]⟩
  have h₀ := mem_of_sum_mem (spn d τ) _ (fun j (c : Fin g → Fin d) => exp (2 * π * I * (((c j : ℕ) : ℂ) / d))) hA
    (fun c c' h => funext fun j => Fin.ext ((isPrimitiveRoot_exp d hd.ne').pow_inj (c j).2 (c' j).2 (by
      rw [← exp_nat_mul, ← exp_nat_mul]
      convert h j using 2 <;> ring))) _ (fun c => k c • classicalThetaSeries d c τ)
    (fun j c => by rw [map_smul, vth_eq_ser, op_one hd, smul_comm]) hs c₀ (Finset.mem_univ _)
  exact all_of_one hd τ (spn d τ) (fun x j hx => op_tau hd τ x j ▸ hB j _ hx) c₀ c (((spn d τ).smul_mem_iff hc₀).1 h₀)

end AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
