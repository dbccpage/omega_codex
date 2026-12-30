import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Projector.CasimirCapelli

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Leaf

open Infinity Infinity.Capelli Finset
open Newton (ac)

variable {n : ℕ}

section

variable {A : Type*} [Ring A] (W : Weyl n A) {x : A}

structure Apart (x : A) : Prop where
  z (a) : br x (W.z a) = 0
  d (a) : br x (W.d a) = 0
  ψ (a) : x * W.ψ a + W.ψ a * x = 0
  ι (a) : x * W.ι a + W.ι a * x = 0

def anti (x y : A) : A := x * y + y * x

theorem add_anti (x y z : A) : anti (x + y) z = anti x z + anti y z := by unfold anti; noncomm_ring
theorem sum_anti {ι} (s : Finset ι) (f : ι → A) (z) : anti (∑ i ∈ s, f i) z = ∑ i ∈ s, anti (f i) z := by simp [anti, sum_mul, mul_sum, sum_add_distrib]
theorem anti_sum {ι} (s : Finset ι) (f : ι → A) (z) : anti z (∑ i ∈ s, f i) = ∑ i ∈ s, anti z (f i) := by simp [anti, sum_mul, mul_sum, sum_add_distrib]
theorem mul_anti (x y z : A) : anti (x * y) z = x * br y z + anti x z * y := by unfold anti br; noncomm_ring
theorem anti_mul (x y z : A) : anti x (y * z) = br x y * z + y * anti x z := by unfold anti br; noncomm_ring
theorem bracket_mul_eq_anti_sub (x y z : A) : br x (y * z) = anti x y * z - y * anti x z := by unfold anti br; noncomm_ring
theorem anti_ψψ (a b) : anti (W.ψ a) (W.ψ b) = 0 := by simp [anti, W.ψψ a b]
theorem anti_ψι (a b) : anti (W.ψ a) (W.ι b) = if b = a then 1 else 0 := by simp [anti, W.ιψ]

def period : Fin n ⊕ Fin n → CoordinateIndex₂ n := Sum.elim .p .α

def down (a b : Fin n ⊕ Fin n) : A := W.z (period a) * W.ι b

def turn (a b : Fin n ⊕ Fin n) : A := W.bos (period a) (period b) + W.fer a b

theorem turn_down (s : Fin n → Fin n ⊕ Fin n) (h : ∀ i j, period (s i) = period (s j) ↔ i = j) : ∑ i, ∑ j, turn W (s i) (s j) * down W (s j) (s i) =
    (∑ j, turn W (s j) (s j) - 2 * ∑ j, W.fer (s j) (s j) + n - 1) * ∑ i, down W (s i) (s i) := by
  have this (i j) : turn W (s i) (s j) * down W (s j) (s i) =
      (W.bos (period (s j)) (period (s j)) + 1 - if j = i then 1 else 0) * down W (s i) (s i) - W.fer (s i) (s i) * down W (s j) (s j) := by
    rw [turn, add_mul, sub_eq_add_neg (_ * _)]; congr 1
    · have this (a b c) : W.z a * W.d b * W.z c = W.z a * W.z c * W.d b + if b = c then W.z a else 0 := by simp [mul_assoc, mul_eq_add_bracket (W.d b), W.dz, mul_add]
      by_cases e : j = i <;> simp [Weyl.bos, down, ← mul_assoc, this, h, e, add_mul, W.z_comm (period (s j)) (period (s i))]
    · have this (a b y) : W.ι a * (W.z b * y) = W.z b * (W.ι a * y) := (commutator_eq_zero_iff_commute.1 (W.ιz a b)).left_comm y
      simp only [Weyl.fer, down, mul_assoc, this]; rw [W.ιι]; simp
  simp only [this, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_fin, nsmul_one]
  simp only [turn, sum_add_distrib]; noncomm_ring

def bivector : A := ∑ i, ∑ a, W.z (.g i a) * (W.ι (.inl i) * W.ι (.inr a))

def onG (k l : Fin n) : A := ∑ a, W.bos (.g a k) (.g a l)

theorem theta_bivector : br W.theta (bivector W) = (∑ i, W.fer (.inl i) (.inl i)) * ∑ a, down W (.inr a) (.inr a) -
    (∑ a, W.fer (.inr a) (.inr a)) * ∑ i, down W (.inl i) (.inl i) + ∑ k, ∑ l, onG W k l * down W (.inr l) (.inr k) - ∑ i, ∑ j, W.T j i * down W (.inl j) (.inl i) := by
  have ιz (a b y) : W.ι a * (W.z b * y) = W.z b * (W.ι a * y) := (commutator_eq_zero_iff_commute.1 (W.ιz a b)).left_comm y
  have ιd (a b) : W.ι a * W.d b = W.d b * W.ι a := commutator_eq_zero_iff_commute.1 (W.ιd a b)
  have dz (i a b y) : W.d (.g i a) * (W.z (period b) * y) = W.z (period b) * (W.d (.g i a) * y) := (commutator_eq_zero_iff_commute.1 (by cases b <;> simp [W.dz, period])).left_comm y
  have this (i a) : br W.theta (W.z (.g i a) * (W.ι (.inl i) * W.ι (.inr a))) =
      W.fer (.inl i) (.inl i) * down W (.inr a) (.inr a) - W.fer (.inr a) (.inr a) * down W (.inl i) (.inl i) +
        ∑ l, W.bos (.g i a) (.g i l) * down W (.inr l) (.inr a) - ∑ j, W.bos (.g i a) (.g j a) * down W (.inl j) (.inl i) := by
    rw [bracket_mul₃, bracket_mul_eq_anti_sub]
    simp only [Weyl.fer, down, Weyl.bos, mul_assoc, ιz, dz]
    simp [Weyl.theta, add_bracket, sum_bracket, mul_bracket, add_anti, sum_anti, mul_anti, anti_ψι, W.dz, period, add_mul, mul_sub, sum_mul, mul_sum, mul_assoc, ιz, ιd, W.ιι (.inr a) (.inl i), ite_and]
    abel
  simp only [bivector, commutator_sum_right, this, sum_add_distrib, sum_sub_distrib, onG, Weyl.T, sum_mul_sum]
  simp only [sum_mul]
  congr 1; congr 1; congr 1
  exacts [sum_comm, sum_comm.trans (sum_congr rfl fun _ _ => sum_comm), sum_congr rfl fun _ _ => sum_comm]

theorem sum_onG_mul_onG : ∑ k, ∑ l, onG W k l * onG W l k = ∑ i, ∑ j, W.T j i * W.T i j := by
  have this (a b c d) : W.bos a b * W.bos c d = W.z a * W.z c * (W.d b * W.d d) + if b = c then W.bos a d else 0 := by
    simp only [Weyl.bos]; rw [mul_assoc, ← mul_assoc (W.d b), mul_eq_add_bracket (W.d b), W.dz]; simp [add_mul, mul_add, mul_assoc]
  simp only [onG, Weyl.T, sum_mul_sum, this, sum_add_distrib]
  congr 1
  · simp only [← Fintype.sum_prod_type']
    exact Fintype.sum_bijective (fun x => (x.2.2.1, x.2.2.2, x.1, x.2.1)) (Function.Involutive.bijective fun _ => rfl) _ _ fun _ => congrArg _ (commutator_eq_zero_iff_commute.1 (W.dd ..))
  · simp [ite_and, ← mul_sum]; rw [sum_comm]

variable {W} (h : Apart W x)
include h

theorem Apart.gens : (∀ i a, br (W.del + x) (W.z (.g i a)) = 0) ∧ (∀ a, br (W.del + x) (W.d a) = 0) ∧ (∀ a, br (W.del + x) (W.z (period a)) = W.ψ a) ∧
    (∀ a, anti (W.del + x) (W.ψ a) = 0) ∧ ∀ a, anti (W.del + x) (W.ι a) = W.d (period a) := by
  have a : ∀ a, anti x _ = 0 := h.ψ; have b : ∀ a, anti x _ = 0 := h.ι
  simp [Weyl.del, add_bracket, sum_bracket, mul_bracket, add_anti, sum_anti, mul_anti, anti_ψι, anti_ψψ, W.dz, W.dd, W.dψ, W.dι, h.z, h.d, a, b, period]

theorem Apart.anti_down (a b) : anti (W.del + x) (down W a b) = turn W a b := by simp only [down, anti_mul, h.gens]; exact add_comm ..

theorem Apart.bracket_del_add_turn_eq_zero (a b) : br (W.del + x) (turn W a b) = 0 := by
  rw [turn, bracket_add₄, Weyl.bos, bracket_mul₃, Weyl.fer, bracket_mul_eq_anti_sub]; simp only [h.gens]; simp

theorem Apart.side (s : Fin n → Fin n ⊕ Fin n) (T : Fin n → Fin n → A) (c : ∀ i j, br (W.del + x) (T i j) = 0) (t : ∀ a b i j, br (turn W a b) (T i j) = 0) :
    ∑ i, ∑ j, (T i j + turn W (s i) (s j)) * (T j i + turn W (s j) (s i)) = ∑ i, ∑ j, T i j * T j i +
      (2 * anti (W.del + x) (∑ i, ∑ j, T i j * down W (s j) (s i)) + anti (W.del + x) (∑ i, ∑ j, turn W (s i) (s j) * down W (s j) (s i))) := by
  simp only [anti_sum, anti_mul _ _ (down ..), h.bracket_del_add_turn_eq_zero, h.anti_down, c, zero_mul, zero_add, add_mul, mul_add, sum_add_distrib, fun a b i j => (commutator_eq_zero_iff_commute.1 (t a b i j)).eq]
  rw [sum_comm (f := fun i j => T j i * _)]; noncomm_ring

theorem Apart.bracket_bivector_eq_zero : br x (bivector W) = 0 := by
  have b : ∀ a, anti x _ = 0 := h.ι
  simp [bivector, commutator_sum_right, bracket_mul₃ _ (W.z _), bracket_mul_eq_anti_sub _ (W.ι _), h.z, b]

end

open Newton

theorem apart : Apart (weyl false) (del true : FormOperator n) ∧ Apart (weyl false) (theta true : FormOperator n) := by
  have key (X : Period n → FormOperator n) (h : ∀ a, (weyl false).Central (X a)) : Apart (weyl false) (∑ a, (weyl true).ψ a * X a) := by
    refine ⟨fun b => ?_, fun b => ?_, fun b => show anti _ _ = 0 from ?_, fun b => show anti _ _ = 0 from ?_⟩ <;>
      simp only [sum_bracket, mul_bracket, sum_anti, mul_anti, (h _).z, (h _).d, (h _).ψ, (h _).ι, mul_zero, zero_add] <;> refine sum_eq_zero fun a _ => mul_eq_zero_of_left ?_ _
    · exact commutator_eq_zero_iff_commute.2 (cliff_mul_comm ..)
    · exact commutator_eq_zero_iff_commute.2 (wd_cliff ..).symm
    · exact add_eq_zero_iff_eq_neg.2 (cliff_ψψ ..)
    · simp [anti, weyl, cliff_ιψ]
  have d (c) : (weyl false).Central ((weyl (n := n) true).d c) :=
    ⟨fun _ => (commutator_deriv_mul_coord ..).trans (by simp), fun _ => commutator_deriv_const_const .., fun _ => commutator_eq_zero_iff_commute.2 (wd_cliff ..), fun _ => commutator_eq_zero_iff_commute.2 (wd_cliff ..)⟩
  have s (a b : Fin n → CoordinateIndex₂ n) : (weyl false).Central (∑ i, (weyl true).bos (a i) (b i)) := by
    have c (i) := central_weyl_part (e := false) (e' := true) (by simp) (a i) (b i)
    constructor <;> simp [sum_bracket, (c _).z, (c _).d, (c _).ψ, (c _).ι]
  rw [← weyl_del, ← weyl_theta]
  exact ⟨by simpa only [Fintype.sum_sum_type] using! key _ fun a => d (period a),
    by simpa only [Fintype.sum_sum_type] using! key _ fun a => s (a.elim (fun _ => .α) fun _ => .p) (a.elim .g fun k => (.g · k))⟩

def radial : FormOperator n := ∑ i, down (weyl false) (.inl i) (.inl i) - ∑ i, down (weyl false) (.inr i) (.inr i)

def dilation : FormOperator n := ∑ i, (weyl false).L i i - ∑ i, (weyl false).R i i

theorem L_eq (i j : Fin n) : (weyl false).L j i = (weyl false).T j i + turn (weyl false) (.inl i) (.inl j) := add_assoc ..

theorem R_eq (i j : Fin n) : (weyl false).R i j = onG (weyl false) i j + turn (weyl false) (.inr i) (.inr j) := add_assoc ..

theorem dilation_eq : (dilation : FormOperator n) = ∑ i, turn (weyl false) (.inl i) (.inl i) - ∑ i, turn (weyl false) (.inr i) (.inr i) := by
  simp only [dilation, L_eq, R_eq, sum_add_distrib, onG, Weyl.T]; rw [sum_comm]; abel

theorem d₁_eq : (d₁ : FormOperator n) = (weyl false).del + theta true := by rw [weyl_del]; rfl

theorem anti_radial : d₁ * radial + radial * d₁ = (dilation : FormOperator n) := by
  simp only [dilation_eq, ← apart.2.anti_down, ← anti_sum, ← d₁_eq, radial]; simp only [anti]; noncomm_ring

variable (n) in
def leafy : Submodule ℂ (Forms n) := LinearMap.ker radial ⊓ LinearMap.ker dilation

theorem casimir_eq {X : Forms n} (h : X ∈ leafy n) : (cas (.of fun i j => (weyl false).L j i) - cas (.of (weyl false).R) : FormOperator n) X = (2 : ℂ) • casimir X := by
  have g := (apart (n := n)).2.gens
  have t (a b c d e f) : br (turn (weyl (n := n) false) a b) ((weyl false).bos (.g c d) (.g e f)) = 0 := by
    cases a <;> cases b <;> simp [Weyl.bos.eq_1 _ (.g c d), bracket_mul₃, turn, add_bracket, period]
  have a := (apart (n := n)).2.side .inl (fun i j => (weyl false).T j i) (by simp [Weyl.T, Weyl.bos, commutator_sum_right, bracket_mul₃, g]) (by simp only [Weyl.T, commutator_sum_right, t]; simp)
  have b := (apart (n := n)).2.side .inr (onG (weyl false)) (by simp [onG, Weyl.bos, commutator_sum_right, bracket_mul₃, g]) (by simp only [onG, commutator_sum_right, t]; simp)
  have c : (casimir : FormOperator n) = anti d₁ (br (del true) (bivector (weyl false)) - br (weyl false).theta (bivector (weyl false))) := by
    rw [weyl_theta, ← sub_bracket]; change hat poisson = anti d₁ (br d₂ poisson); simp only [hat, anti, br]; noncomm_ring
  have comm : br d₁ (dilation : FormOperator n) = 0 := by simp [dilation_eq, d₁_eq, bracket_sub, commutator_sum_right, apart.2.bracket_del_add_turn_eq_zero]
  have swap : br (dilation : FormOperator n) (∑ i, down (weyl false) (.inr i) (.inr i)) = 0 := by simp [dilation, commutator_sum_right, down, bracket_mul₃, sub_bracket, sum_bracket, period]
  have h' : d₁ X ∈ leafy n := ⟨by simpa [show radial X = 0 from h.1, show dilation X = 0 from h.2] using congr($anti_radial X),
    by simpa [br, show dilation X = 0 from h.2] using congr($comm X)⟩
  have key {X} (h : X ∈ leafy n) := And.intro (show radial X = 0 from h.1) ((LinearMap.congr_fun (commutator_eq_zero_iff_commute.1 swap).eq X).trans (show _ = (0 : Forms n) by rw [Module.End.mul_apply, show dilation X = 0 from h.2, map_zero]))
  replace h := key h; replace h' := key h'
  simp only [cas, Matrix.of_apply, L_eq, R_eq]
  rw [a, b, c, apart.1.bracket_bivector_eq_zero, theta_bivector, sum_onG_mul_onG, turn_down _ _ (by simp [period]), turn_down _ _ (by simp [period]), ← d₁_eq]
  simp only [radial, dilation_eq, Module.End.mul_apply, LinearMap.sub_apply, sub_eq_zero] at h h'
  simp only [anti, two_mul, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.zero_apply, map_add, map_sub, map_zero, h.1, h.2, h'.1, h'.2]
  module

end FormsAsCovers.Summit.Tempered.Leaf
