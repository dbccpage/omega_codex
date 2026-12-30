import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.SymplecticBasis

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.PeriodTheorem
open ShtukaTheory.Abelian Matrix
open AppellHumbert₂ (E Period lat Principal)
open SiegelFamily (chg)

namespace Reduce
variable {n V : Type} [Fintype n] [DecidableEq n] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem norm_int_smul (d : ℤ) (v : V) : ‖d • v‖ = |(d : ℝ)| * ‖v‖ := by
  rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul, Real.norm_eq_abs]

theorem one_le_abs_cast {d : ℤ} (h : d ≠ 0) : (1 : ℝ) ≤ |(d : ℝ)| := by
  exact_mod_cast Int.one_le_abs h

theorem pow_add_le {Z : ℝ} (h : 2 ≤ Z) {a b : ℕ} (hab : a ≤ b) : Z ^ a + Z ^ b ≤ Z ^ (b + 1) := by
  have h1 : Z ^ a ≤ Z ^ b := pow_le_pow_right₀ (by linarith) hab
  have h2 : 0 ≤ Z ^ b := pow_nonneg (by linarith) _
  rw [pow_succ]
  nlinarith

theorem exists_near (Ω : (n → ℝ) →ₗ[ℝ] V) (N : Matrix n n ℤ) (hN : N.det ≠ 0) {Y : ℝ}
    (hY : ∀ j, ‖Ω fun i => (N i j : ℝ)‖ ≤ Y) (v : n → ℤ) {a : ℤ} (ha : a ≠ 0) :
    ∃ m : n → ℤ, ‖Ω fun i => ((v - a • m) i : ℝ)‖ ≤ Fintype.card n * (|(a : ℝ)| * Y) := by
  have hU : IsUnit (intMat ℝ N).det := by
    rw [← Int.cast_det, isUnit_iff_ne_zero]
    exact_mod_cast hN
  obtain ⟨t, ht⟩ : ∃ t : n → ℝ, intMat ℝ N *ᵥ t = fun i => (v i : ℝ) :=
    ⟨(intMat ℝ N)⁻¹ *ᵥ _, by rw [mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec]⟩
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  refine ⟨N *ᵥ fun j => ⌊t j / a⌋, ?_⟩
  have e : (fun i => ((v - a • N *ᵥ fun j => ⌊t j / a⌋) i : ℝ)) =
      ∑ j, (a * Int.fract (t j / a)) • fun i => (N i j : ℝ) := by
    funext i
    have h := congrFun ht i
    simp only [mulVec, dotProduct, Matrix.map_apply] at h
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Finset.sum_apply]
    push_cast
    rw [← h, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Int.fract]
    field_simp
  rw [e, map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => |(a : ℝ)| * Y) fun j _ => ?_).trans (by simp))
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Int.fract_nonneg (t j / a))]
  exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (Int.fract_lt_one _).le) (hY j) (norm_nonneg _) (abs_nonneg _)

theorem eq_zero_of_cols (N : Matrix n n ℤ) (hN : N.det ≠ 0) (φ : (n → ℤ) →ₗ[ℤ] ℤ) (h : ∀ j, φ (fun i => N i j) = 0)
    (x : n → ℤ) : φ x = 0 := by
  have e : N.det • x = ∑ j, (N.adjugate *ᵥ x) j • fun i => N i j := by
    rw [← one_mulVec x, ← smul_mulVec, ← mul_adjugate, ← mulVec_mulVec, one_mulVec]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have := congrArg φ e
  simp only [map_sum, map_smul, h, smul_eq_mul, mul_zero, Finset.sum_const_zero] at this
  exact (mul_eq_zero.1 this).resolve_left hN

structure Data (Λ : (n → ℤ) →ₗ[ℤ] V) (B : (n → ℤ) →ₗ[ℤ] (n → ℤ) →ₗ[ℤ] ℤ) (b : n → n → ℤ) (Z : ℝ) : Prop where
  alt (x y) : B x y = -B y x
  uni (u : n → ℤ) : ∃ y, ∀ x, B x y = x ⬝ᵥ u
  le (x y) : |(B x y : ℝ)| ≤ ‖Λ x‖ * ‖Λ y‖
  span (φ : (n → ℤ) →ₗ[ℤ] ℤ) : (∀ j, φ (b j) = 0) → ∀ x, φ x = 0
  two : 2 ≤ Z
  card : (Fintype.card n : ℝ) ≤ Z
  short (j) : ‖Λ (b j)‖ ≤ Z
  near (v) (a : ℤ) : a ≠ 0 → ∃ m, ‖Λ (v - a • m)‖ ≤ |(a : ℝ)| * Z ^ 2

variable {Λ : (n → ℤ) →ₗ[ℤ] V} {B : (n → ℤ) →ₗ[ℤ] (n → ℤ) →ₗ[ℤ] ℤ} {b : n → n → ℤ} {Z Z' : ℝ}

omit [DecidableEq n] [NormedSpace ℝ V] in
theorem Data.mono (h : Data Λ B b Z) (hZ : Z ≤ Z') : Data Λ B b Z' :=
  ⟨h.alt, h.uni, h.le, h.span, h.two.trans hZ, h.card.trans hZ, fun j => (h.short j).trans hZ, fun v a ha =>
    (h.near v a ha).imp fun _ hm => hm.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [h.two]) hZ 2) (abs_nonneg _))⟩

omit [DecidableEq n] in
theorem Data.partner (h : Data Λ B b Z) {x v : n → ℤ} (hx : ‖Λ x‖ ≤ Z ^ 5) (hv : B x v = 1) :
    ∃ w, B x w = 1 ∧ ‖Λ w‖ ≤ Z ^ 16 := by
  have z : 0 ≤ Z := by linarith [h.two]
  obtain ⟨j, hj⟩ : ∃ j, B x (b j) ≠ 0 := by
    by_contra! c
    exact one_ne_zero (hv.symm.trans (h.span _ c v))
  obtain ⟨m, hm⟩ := h.near v _ hj
  have h1 : |(B x (b j) : ℝ)| ≤ Z ^ 5 * Z := (h.le _ _).trans (mul_le_mul hx (h.short j) (norm_nonneg _) (by positivity))
  have e : B x (v - B x (b j) • m) = 1 - B x (b j) * B x m := by rw [map_sub, map_smul, hv, smul_eq_mul]
  generalize v - B x (b j) • m = r at hm e
  have h2 : ‖Λ r‖ ≤ Z ^ 8 := hm.trans ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by ring))
  have h3 : |(B x r : ℝ)| ≤ Z ^ 13 :=
    (h.le _ _).trans ((mul_le_mul hx h2 (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have h4 : |(B x m : ℝ)| ≤ Z ^ 14 :=
    calc _ ≤ |(B x (b j) : ℝ)| * |(B x m : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) (one_le_abs_cast hj)
      _ = |1 - (B x r : ℝ)| := by rw [← abs_mul, e]; push_cast; rw [sub_sub_cancel]
      _ ≤ |(1 : ℝ)| + |(B x r : ℝ)| := abs_sub _ _
      _ ≤ Z ^ 0 + Z ^ 13 := by rw [abs_one, pow_zero]; linarith
      _ ≤ _ := pow_add_le h.two (by omega)
  refine ⟨r + B x m • b j, by rw [map_add, map_smul, e, smul_eq_mul]; ring, ?_⟩
  rw [map_add, map_smul]
  refine (norm_add_le _ _).trans (le_trans (add_le_add h2 ?_) (pow_add_le h.two (a := 8) (b := 15) (by omega)))
  rw [norm_int_smul]
  exact (mul_le_mul h4 (h.short j) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem Data.step (h : Data Λ B b Z) {k : ℕ} (hk : 2 * k < Fintype.card n) {e f : Fin k → n → ℤ}
    (hee : ∀ i j, B (e i) (e j) = 0) (hff : ∀ i j, B (f i) (f j) = 0) (hef : ∀ i j, B (e i) (f j) = if i = j then 1 else 0)
    (he : ∀ i, ‖Λ (e i)‖ ≤ Z) (hf : ∀ i, ‖Λ (f i)‖ ≤ Z) :
    ∃ x y, B x y = 1 ∧ (∀ i, B x (e i) = 0 ∧ B x (f i) = 0 ∧ B y (e i) = 0 ∧ B y (f i) = 0) ∧
      ‖Λ x‖ ≤ Z ^ 20 ∧ ‖Λ y‖ ≤ Z ^ 20 := by
  have z : 1 ≤ Z := by linarith [h.two]
  have z0 : 0 ≤ Z := by linarith
  obtain ⟨P, hP⟩ : ∃ P : (n → ℤ) →ₗ[ℤ] (n → ℤ), ∀ v, P v = v - ∑ i, B v (f i) • e i + ∑ i, B v (e i) • f i :=
    ⟨LinearMap.id - ∑ i, (B.flip (f i)).smulRight (e i) + ∑ i, (B.flip (e i)).smulRight (f i), fun v => by
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
        LinearMap.flip_apply, LinearMap.id_apply]⟩
  have hfe : ∀ i j, B (f i) (e j) = -if j = i then 1 else 0 := fun i j => by rw [h.alt, hef]
  have hw : ∀ v w, B (P v) w = B v w - ∑ i, B v (f i) * B (e i) w + ∑ i, B v (e i) * B (f i) w := fun v w => by
    simp only [hP, map_add, map_sub, map_sum, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hPe : ∀ v j, B (P v) (e j) = 0 := fun v j => by simp [hw, hee, hfe]
  have hPf : ∀ v j, B (P v) (f j) = 0 := fun v j => by simp [hw, hff, hef]
  have hS : ∀ (v) (c d : Fin k → n → ℤ), (∀ i, ‖Λ (c i)‖ ≤ Z) → (∀ i, ‖Λ (d i)‖ ≤ Z) →
      ‖Λ (∑ i, B v (c i) • d i)‖ ≤ k * (‖Λ v‖ * Z * Z) := fun v c d hc hd => by
    rw [map_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => ‖Λ v‖ * Z * Z) fun i _ => ?_).trans (by simp))
    rw [map_smul, norm_int_smul]
    exact mul_le_mul ((h.le _ _).trans (mul_le_mul_of_nonneg_left (hc i) (norm_nonneg _))) (hd i) (norm_nonneg _)
      (by positivity)
  have hkZ : (2 * k : ℝ) ≤ Z := le_trans (by exact_mod_cast hk.le) h.card
  have hN : ∀ v, ‖Λ (P v)‖ ≤ ‖Λ v‖ * Z ^ 4 := fun v => by
    rw [hP, map_add, map_sub]
    have h1 := hS v f e hf he
    have h2 := hS v e f he hf
    have h3 := mul_le_mul_of_nonneg_right hkZ (show 0 ≤ ‖Λ v‖ * Z * Z by positivity)
    have h4 := mul_le_mul_of_nonneg_left (pow_add_le h.two (a := 0) (b := 3) (by omega)) (norm_nonneg (Λ v))
    refine (norm_add_le_of_le (norm_sub_le_of_le le_rfl h1) h2).trans (le_trans ?_ h4)
    linarith
  obtain ⟨j, hj⟩ : ∃ j, P (b j) ≠ 0 := by
    by_contra! c
    let L : (n → ℤ) →ₗ[ℤ] (Fin k ⊕ Fin k → ℤ) := LinearMap.pi fun i => B.flip (Sum.elim e f i)
    have hL : Function.Injective L := (injective_iff_map_eq_zero L).2 fun x hx => by
      have h1 : ∀ i, B x (e i) = 0 := fun i => congrFun hx (Sum.inl i)
      have h2 : ∀ i, B x (f i) = 0 := fun i => congrFun hx (Sum.inr i)
      have h3 : P x = x := by simp [hP, h1, h2]
      funext i
      rw [← h3]
      exact h.span (LinearMap.proj i ∘ₗ P) (fun j => congrFun (c j) i) x
    have := LinearMap.finrank_le_finrank_of_injective hL
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at this
    omega
  obtain ⟨d, x, u, hd, hx, hxu⟩ := AppellHumbert₂.Symplectic.exists_primitive _ hj
  have hx0 : ∀ w, B (P (b j)) w = 0 → B x w = 0 := fun w hw => by
    rw [hx, map_smul, LinearMap.smul_apply, smul_eq_mul] at hw
    exact (mul_eq_zero.1 hw).resolve_left hd
  have hxe := fun i => hx0 _ (hPe _ i)
  have hxf := fun i => hx0 _ (hPf _ i)
  have hx5 : ‖Λ x‖ ≤ Z ^ 5 :=
    calc _ ≤ |(d : ℝ)| * ‖Λ x‖ := le_mul_of_one_le_left (norm_nonneg _) (one_le_abs_cast hd)
      _ = ‖Λ (P (b j))‖ := by rw [hx, map_smul, norm_int_smul]
      _ ≤ Z * Z ^ 4 := (hN _).trans (mul_le_mul_of_nonneg_right (h.short j) (by positivity))
      _ = _ := by ring
  obtain ⟨v, hv⟩ := h.uni u
  obtain ⟨w, hxw, hw16⟩ := h.partner hx5 ((hv x).trans hxu)
  refine ⟨x, P w, ?_, fun i => ⟨hxe i, hxf i, hPe _ i, hPf _ i⟩, hx5.trans (pow_le_pow_right₀ z (by omega)),
    (hN w).trans ((mul_le_mul_of_nonneg_right hw16 (by positivity)).trans_eq (by ring))⟩
  simp only [hP, map_add, map_sub, map_sum, map_smul, hxe, hxf, hxw, smul_zero, Finset.sum_const_zero, sub_zero, add_zero]

theorem Data.pairs (h : Data Λ B b Z) (k : ℕ) (hk : 2 * k ≤ Fintype.card n) :
    ∃ e f : Fin k → n → ℤ, (∀ i j, B (e i) (e j) = 0) ∧ (∀ i j, B (f i) (f j) = 0) ∧
      (∀ i j, B (e i) (f j) = if i = j then 1 else 0) ∧ (∀ i, ‖Λ (e i)‖ ≤ Z ^ 20 ^ k) ∧ ∀ i, ‖Λ (f i)‖ ≤ Z ^ 20 ^ k := by
  have z : 1 ≤ Z := by linarith [h.two]
  induction k with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨e, f, hee, hff, hef, he, hf⟩ := ih (by omega)
    obtain ⟨x, y, hxy, ho, hx, hy⟩ := (h.mono (le_self_pow₀ z (by positivity))).step (by omega) hee hff hef he hf
    rw [← pow_mul, ← pow_succ] at hx hy
    have hm : Z ^ 20 ^ k ≤ Z ^ 20 ^ (k + 1) := pow_le_pow_right₀ z (Nat.pow_le_pow_right (by omega) (by omega))
    have h0 : ∀ x, B x x = 0 := fun x => by have := h.alt x x; omega
    have hxe := fun i => (ho i).1
    have hxf := fun i => (ho i).2.1
    have hyf := fun i => (ho i).2.2.2
    have hex : ∀ j, B (e j) x = 0 := fun j => by rw [h.alt, hxe, neg_zero]
    have hey : ∀ j, B (e j) y = 0 := fun j => by rw [h.alt, (ho j).2.2.1, neg_zero]
    have hfy : ∀ j, B (f j) y = 0 := fun j => by rw [h.alt, hyf, neg_zero]
    refine ⟨Fin.cons x e, Fin.cons y f, fun i j => ?_, fun i j => ?_, fun i j => ?_,
      Fin.cases hx fun i => (he i).trans hm, Fin.cases hy fun i => (hf i).trans hm⟩
    · cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [Fin.cons_zero, Fin.cons_succ, h0, hxe, hex, hee]
    · cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [Fin.cons_zero, Fin.cons_succ, h0, hyf, hfy, hff]
    · cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [Fin.cons_zero, Fin.cons_succ, hxy, hxf, hey, hef, Fin.succ_inj, Fin.succ_ne_zero,
          (Fin.succ_ne_zero _).symm, ite_true, ite_false]

def latticeLinearMap {g : ℕ} (Ω : Period g) : (HomologyBasisIndex g → ℤ) →ₗ[ℤ] E g :=
  (AddMonoidHom.mk' (lat Ω) fun a b => by
    rw [lat, lat, lat, ← map_add]
    congr 1
    funext i
    simp).toIntLinearMap

end Reduce

open Reduce in
theorem reduce : LReduce := by
  intro g
  refine ⟨(Fintype.card (HomologyBasisIndex g) + 1) * 20 ^ g, fun Ω N Y ⟨ψ, hdet, hψ⟩ hY hN hb => ?_⟩
  have hU : IsUnit ψ.det := by rw [hdet]; exact isUnit_one
  have hB : ∀ x y, (toBilin' ψ x y : ℝ) = (inner ℂ (lat Ω x) (lat Ω y)).im := fun x y => by
    rw [lat, lat, hψ, toBilin'_apply']
    simp [dotProduct, mulVec]
  have alt : ∀ x y, toBilin' ψ x y = -toBilin' ψ y x := fun x y => by
    have : (toBilin' ψ x y : ℝ) = -(toBilin' ψ y x : ℝ) := by rw [hB, hB, ← inner_conj_symm, Complex.conj_im]
    exact_mod_cast this
  have hW : Y + 2 ≤ (Y + 2) ^ (Fintype.card (HomologyBasisIndex g) + 1) := le_self_pow₀ (by linarith) (by omega)
  have hc : (Fintype.card (HomologyBasisIndex g) : ℝ) ≤ (Y + 2) ^ (Fintype.card (HomologyBasisIndex g) + 1) := by
    refine le_trans ?_ (pow_le_pow_left₀ zero_le_two (by linarith) _)
    exact_mod_cast (Nat.le_succ _).trans Nat.lt_two_pow_self.le
  rw [pow_mul]
  generalize (Y + 2) ^ (Fintype.card (HomologyBasisIndex g) + 1) = Z at hW hc
  have D : Data (latticeLinearMap Ω) (toBilin' ψ) (fun j i => N i j) Z :=
    { alt := alt
      uni := fun u => ⟨ψ⁻¹ *ᵥ u, fun x => by rw [toBilin'_apply', mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec]⟩
      le := fun x y => by
        rw [hB]
        exact (Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)
      span := eq_zero_of_cols N hN
      two := by linarith
      card := hc
      short := fun j => (hb j).trans (by linarith)
      near := fun v a ha => (exists_near Ω.toLinearMap N hN hb v ha).imp fun m hm => le_trans hm
        ((mul_le_mul hc (mul_le_mul_of_nonneg_left (show Y ≤ Z by linarith) (abs_nonneg _)) (by positivity)
          (by linarith)).trans_eq (by ring)) }
  obtain ⟨e, f, hee, hff, hef, he, hf⟩ := D.pairs g (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  have hfe : ∀ i j, toBilin' ψ (f i) (e j) = -if i = j then 1 else 0 := fun i j => by
    rw [alt, hef]; simp only [eq_comm]
  let c : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ := Matrix.of (Sum.elim f e)
  have hc : ∀ i j, (c * ψ * cᵀ) i j = toBilin' ψ (Sum.elim f e i) (Sum.elim f e j) := fun i j => by
    rw [toBilin'_apply', Matrix.mul_assoc]; rfl
  have hJ : c * ψ * cᵀ = J (Fin g) ℤ := by
    ext i j
    rw [hc]
    rcases i with i | i <;> rcases j with j | j <;> simp [J, hee, hff, hef, hfe, one_apply]
  refine ⟨cᵀ, ?_, fun a b => ?_, ?_⟩
  · have := isUnit_det_J (Fin g) ℤ
    rw [← hJ, det_mul] at this
    exact (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right this)
  · have e1 : intMat ℝ (c * ψ * cᵀ) = (intMat ℝ cᵀ)ᵀ * intMat ℝ ψ * intMat ℝ cᵀ := by
      ext i j
      simp [Matrix.mul_apply]
    have e2 : intMat ℝ (J (Fin g) ℤ) = J (Fin g) ℝ := map_J (Fin g) (Int.castRingHom ℝ)
    rw [chg, chg, hψ, ← e2, ← hJ, e1, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
  · rintro (j | j)
    exacts [hf j, he j]

end AbelianMotives.ClassicalResults₂.PeriodTheorem
