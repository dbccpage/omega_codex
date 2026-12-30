import Mathlib
import Gln.ZilberPink.Khovanskii.PfaffianCalculus.FunctionSpaces
import Gln.ZilberPink.SiegelEffective.ThetaConstantsClass.JacobiDecomposition

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelEffective.PfaffianBoxChart
open Finset KhovanskiiBound KhovanskiiBound.A Real
open scoped ContDiff

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : List (Fn ι)} {α D : ℕ}

theorem layer {κ : Type} (hL : Chain α L) {F : κ → Fn ι} (hF : ∀ a, IsSmoothOfAllOrders (F a) ∧ ∀ j, coordinatePartialDeriv₃ j (F a) ∈ W (F a :: L) ^ α)
    (l : List κ) : Chain α (l.map F ++ L) := by
  induction l with
  | nil => exact hL
  | cons a l ih => exact ⟨ih, (hF a).1, fun j => sub (List.cons_subset_cons _ (List.subset_append_right ..)) ((hF a).2 j)⟩

omit [DecidableEq ι] in
theorem fd_comp {u : Fn ι} {h : ℝ → ℝ} {q : ℝ} {x : ι → ℝ} (hu : DifferentiableAt ℝ u x) (hh : HasDerivAt h q (u x))
    (ξ : ι → ℝ) : fderiv ℝ (fun y => h (u y)) x ξ = q * fderiv ℝ u x ξ :=
  DFunLike.congr_fun (hh.comp_hasFDerivAt x hu.hasFDerivAt).fderiv ξ

omit [DecidableEq ι] in
theorem contDiff_of_mem_W_pow (h : ∀ f ∈ L, ContDiff ℝ ω f) {f : Fn ι} (hf : f ∈ W L ^ D) : ContDiff ℝ ω f := by
  induction hf using Submodule.pow_induction_on_left' with
  | algebraMap c => exact contDiff_const
  | add x y i _ _ a b => exact a.add b
  | mem_mul m hm i x hx a =>
    refine ContDiff.mul ?_ a
    induction hm using Submodule.span_induction with
    | mem g hg =>
      obtain (rfl | ⟨i, rfl⟩) | hg := hg
      exacts [contDiff_const, contDiff_apply .., h g hg]
    | zero => exact contDiff_const
    | add x y _ _ a b => exact a.add b
    | smul c x _ a => exact a.const_smul c

theorem layer' {κ : Type} (hL : Chain α L ∧ ∀ f ∈ L, ContDiff ℝ ω f) {u q : κ → Fn ι} {h : ℝ → ℝ} (hu : ∀ a, u a ∈ W L ^ D)
    (hh : ∀ a x, HasDerivAt h (q a x) (u a x) ∧ ContDiffAt ℝ ω h (u a x)) (hq : ∀ a, q a ∈ W ((fun x => h (u a x)) :: L) ^ 2)
    (l : List κ) : Chain (2 + (D + α)) ((l.map fun a x => h (u a x)) ++ L) ∧
      ∀ f ∈ (l.map fun a x => h (u a x)) ++ L, ContDiff ℝ ω f := by
  have c := (alg_holds.1 ι L α 0).2.2.2.2.2.2.1 hL.1
  have an : ∀ a, ContDiff ℝ ω fun x => h (u a x) := fun a =>
    contDiff_iff_contDiffAt.2 fun x => (hh a x).2.comp x (contDiff_of_mem_W_pow hL.2 (hu a)).contDiffAt
  refine ⟨layer (c.2.1 _ (by omega)) (fun a => ⟨fun k => (an a).of_le le_top, fun j => ?_⟩) l, fun f hf => ?_⟩
  · have n := noe c.1 (hu a)
    exact Set.mem_of_eq_of_mem (funext fun x => fd_comp (SmoothFunctionCalculus₂.d n.1 x) (hh a x).1 _)
      (mul_mem (hq a) (sub (List.subset_cons_self ..) (n.2 j)))
  · rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hf
      exact an a
    · exact hL.2 f hf

omit [Fintype ι] [DecidableEq ι] in
theorem w1 {f : Fn ι} (h : f ∈ L) : f ∈ W L ^ 1 := (pow_one (W L)).ge (l_mem h)
omit [Fintype ι] [DecidableEq ι] in
theorem mem_layer {κ : Type} [Fintype κ] (F : κ → Fn ι) (a : κ) : F a ∈ univ.toList.map F ++ L :=
  List.mem_append_left _ (List.mem_map_of_mem (mem_toList.2 (mem_univ a)))
omit [Fintype ι] [DecidableEq ι] in
theorem neg_sq_mem {f : Fn ι} : -(f * f) ∈ W (f :: L) ^ 2 :=
  neg_mem (mul_mem (D := 1) (D' := 1) (w1 List.mem_cons_self) (w1 List.mem_cons_self))
end

theorem d_inv {s : ℝ} (h : s ≠ 0) : HasDerivAt (fun s : ℝ => s⁻¹) (-(s⁻¹ * s⁻¹)) s ∧ ContDiffAt ℝ ω (fun s : ℝ => s⁻¹) s :=
  ⟨(hasDerivAt_inv h).congr_deriv (by rw [sq, mul_inv]), contDiffAt_inv ℝ h⟩

def th (s : ℝ) : ℝ := 2 / π * arctan s

theorem th_lt (s : ℝ) : |th s| < 1 := by
  rw [th, abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_lt_one pi_pos]
  linarith [abs_lt.2 ⟨neg_pi_div_two_lt_arctan s, arctan_lt_pi_div_two s⟩]

theorem th_tan {u : ℝ} (h : |u| < 1) : th (tan (π / 2 * u)) = u := by
  rw [abs_lt] at h
  rw [th, arctan_tan (by nlinarith [pi_pos]) (by nlinarith [pi_pos])]
  field_simp

theorem th_inj {s t : ℝ} (h : th s = th t) : s = t := arctan_injective (mul_left_cancel₀ (by positivity) h)

abbrev Tri (g : ℕ) := {p : Fin g × Fin g // p.1 ≤ p.2}
abbrev Cx (g : ℕ) := Tri g ⊕ Tri g
variable {g : ℕ}

def xx (p : Tri g) : Fn (Cx g) := fun t => th (t (.inl p))
def nu (i j : Fin g) : Fn (Cx g) :=
  if h : i < j then fun t => th (t (.inr ⟨(i, j), h.le⟩)) else fun _ => if i = j then 1 else 0
def rr (l : ℕ) : Fn (Cx g) :=
  if h : l < g then fun t => 2 + 2 * th (t (.inr ⟨(⟨l, h⟩, ⟨l, h⟩), le_rfl⟩)) else fun _ => 1
def ee (k : ℕ) : Fn (Cx g) := ∏ l ∈ range k, rr l
def dd (k : Fin g) : Fn (Cx g) := fun t => (ee (k + 1) t)⁻¹
def yc (i j : Fin g) : Fn (Cx g) := fun t => jy (fun a b => nu a b t) (fun k => dd k t) i j
def L1 (g : ℕ) : List (Fn (Cx g)) := (univ.toList.map fun l t => (1 + t l * t l)⁻¹) ++ []
def L2 (g : ℕ) : List (Fn (Cx g)) := (univ.toList.map fun l t => arctan (t l)) ++ L1 g
def L3 (g : ℕ) : List (Fn (Cx g)) := univ.toList.map dd ++ L2 g
def L4 (g : ℕ) : List (Fn (Cx g)) := (univ.toList.map fun (p : Tri g) t => exp (-(2 * π) * yc p.1.1 p.1.2 t)) ++ L3 g

theorem partialProduct_succ₃ (k : ℕ) (t : Cx g → ℝ) : ee (k + 1) t = ee k t * rr k t := congrFun (prod_range_succ _ k) t

theorem rr_pos_and_le_four (l : ℕ) (t : Cx g → ℝ) : 0 < rr l t ∧ rr l t ≤ 4 := by
  unfold rr
  split_ifs with h
  · have := abs_lt.1 (th_lt (t (.inr ⟨(⟨l, h⟩, ⟨l, h⟩), le_rfl⟩)))
    constructor <;> linarith [this.1, this.2]
  · norm_num

theorem partialProduct_pos (k : ℕ) (t : Cx g → ℝ) : 0 < ee k t := by
  induction k with
  | zero => exact one_pos
  | succ k ih => rw [partialProduct_succ₃]; exact mul_pos ih (rr_pos_and_le_four k t).1

theorem ee_le_four_pow_mul {k n : ℕ} (h : k ≤ n) (hn : n ≤ g) (t : Cx g → ℝ) : ee n t ≤ 4 ^ g * ee k t := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (partialProduct_pos k t).le)
  clear hn
  induction h with
  | refl => exact le_mul_of_one_le_left (partialProduct_pos k t).le (one_le_pow₀ (by norm_num))
  | step _ ih =>
    rw [partialProduct_succ₃, pow_succ, mul_right_comm]
    exact mul_le_mul ih (rr_pos_and_le_four _ t).2 (rr_pos_and_le_four _ t).1.le (mul_pos (by positivity) (partialProduct_pos k t)).le

theorem growth_bound (t : Cx g → ℝ) : DiagonalGrowth (4 ^ g) fun k => dd k t :=
  ⟨fun _ => inv_pos.2 (partialProduct_pos _ t), fun i => (le_mul_inv_iff₀ (partialProduct_pos _ t)).2
    ((one_mul _).trans_le ((ee_le_four_pow_mul (Nat.zero_le _) i.2 t).trans_eq (mul_one _))), fun _ i h =>
      (le_mul_inv_iff₀ (partialProduct_pos _ t)).2 ((inv_mul_le_iff₀ (partialProduct_pos _ t)).2
        ((ee_le_four_pow_mul (Nat.succ_le_succ h) i.2 t).trans_eq (mul_comm _ _)))⟩

theorem nu_zero {i j : Fin g} (h : j < i) : nu i j = fun _ => 0 := by rw [nu, dif_neg h.not_gt, if_neg h.ne']

theorem uni (t : Cx g → ℝ) : Uni fun a b => nu a b t :=
  ⟨fun i => by simp [nu], fun _ _ h => by simp only [nu_zero h], fun i j => by
    unfold nu
    split_ifs
    exacts [(th_lt _).le, by simp, by simp]⟩

theorem th_mem (l : Cx g) : (fun t => th (t l)) ∈ W (L2 g) ^ 1 :=
  Submodule.smul_mem _ (2 / π) (w1 (mem_layer (fun l (t : Cx g → ℝ) => arctan (t l)) l))

theorem nu_mem (i j : Fin g) : nu i j ∈ W (L2 g) ^ 1 := by
  unfold nu
  by_cases h : i < j
  · rw [dif_pos h]; exact th_mem _
  · rw [dif_neg h]; exact c_mem _

theorem ee_mem_W_pow (k : ℕ) : ee k ∈ W (L2 g) ^ k := by
  induction k with
  | zero => exact c_mem 1
  | succ k ih =>
    rw [ee, prod_range_succ]
    refine mul_mem ih ?_
    unfold rr
    split_ifs
    exacts [add_mem (c_mem 2) (Submodule.smul_mem _ (2 : ℝ) (th_mem _)), c_mem 1]

theorem yc_eq_sum_dd_mul_nu (i j : Fin g) : yc i j = ∑ k, dd k * nu k i * nu k j := funext fun t => by simp [yc, jy]

theorem yc_mem_W_pow_three (i j : Fin g) : yc i j ∈ W (L3 g) ^ 3 := by
  have h : ∀ a b, nu a b ∈ W (L3 g) ^ 1 := fun a b => sub (List.subset_append_right _ (L2 g)) (nu_mem a b)
  have h' : ∀ k, dd k ∈ W (L3 g) ^ 1 := fun k => w1 (mem_layer dd k)
  rw [yc_eq_sum_dd_mul_nu]
  exact sum_mem fun k _ => A.mul_mem (A.mul_mem (h' k) (h k i)) (h k j)

theorem chain4 (g : ℕ) : Chain (g + 14) (L4 g) ∧ ∀ f ∈ L4 g, ContDiff ℝ ω f := by
  have co : ∀ (L : List (Fn (Cx g))) l, (fun t => t l) ∈ W L ^ 1 := fun L l => (pow_one (W L)).ge (co_mem l)
  have c1 := layer' (L := []) (α := 0) (D := 2) (u := fun l (t : Cx g → ℝ) => 1 + t l * t l) (h := fun s => s⁻¹)
    ⟨trivial, by simp⟩ (fun l => add_mem (c_mem 1) (A.mul_mem (co _ l) (co _ l)))
    (fun l t => d_inv (by nlinarith [mul_self_nonneg (t l)])) (fun _ => neg_sq_mem) univ.toList
  have c2 := layer' (L := L1 g) (q := fun l t => (1 + t l * t l)⁻¹) (h := arctan) c1 (co _)
    (fun l t => ⟨sq (t l) ▸ hasDerivAt_arctan' _, contDiff_arctan.contDiffAt⟩)
    (fun l => up one_le_two (w1 (List.mem_cons_of_mem _ (mem_layer (fun l (t : Cx g → ℝ) => (1 + t l * t l)⁻¹) l))))
    univ.toList
  have c3 := layer' (L := L2 g) (D := g) (u := fun k : Fin g => ee (k + 1)) (h := fun s => s⁻¹) c2
    (fun k => up k.2 (ee_mem_W_pow _)) (fun _ t => d_inv (partialProduct_pos _ t).ne') (fun _ => neg_sq_mem) univ.toList
  have c4 := layer' (L := L3 g) (u := fun (p : Tri g) t => -(2 * π) * yc p.1.1 p.1.2 t) (h := exp) c3
    (fun p => Submodule.smul_mem _ (-(2 * π)) (yc_mem_W_pow_three _ _)) (fun _ _ => ⟨hasDerivAt_exp _, contDiff_exp.contDiffAt⟩)
    (fun _ => up one_le_two (w1 List.mem_cons_self)) univ.toList
  exact ⟨((alg_holds.1 _ _ _ 0).2.2.2.2.2.2.1 c4.1).2.1 _ (by omega), c4.2⟩

theorem card_tri (g : ℕ) : Fintype.card (Tri g) ≤ g * g := (Fintype.card_subtype_le _).trans_eq (by simp)

theorem length_L4_le (g : ℕ) : (L4 g).length ≤ 5 * (g * g) + g := by
  have := card_tri g
  simp only [L4, L3, L2, L1, List.length_append, List.length_map, length_toList, card_univ, Fintype.card_sum,
    Fintype.card_fin, List.length_nil]
  omega

theorem pow_layerTwo_le_pow_layerFour {D : ℕ} : W (L2 g) ^ D ≤ W (L4 g) ^ D :=
  sub fun _ h => List.mem_append_right _ (List.mem_append_right _ h)

theorem chart_inj {t t' : Cx g → ℝ} (hx : ∀ p, xx p t = xx p t') (hy : ∀ i j, i ≤ j → yc i j t = yc i j t') : t = t' := by
  have h1 := fun i j hij => (ld_eq_of_eq_jacobiMatrix (uni t) (growth_bound t).pos (fun _ _ _ => rfl) i j hij).symm.trans
    (ld_eq_of_eq_jacobiMatrix (uni t') (growth_bound t').pos hy i j hij)
  have h2 : ∀ i, dd i t = dd i t' := fun i => by simpa only [(uni t).one, (uni t').one, mul_one] using h1 i i le_rfl
  have h3 : ∀ k ≤ g, ee k t = ee k t' := fun k hk => by
    cases k with
    | zero => rfl
    | succ k => exact inv_injective (h2 ⟨k, hk⟩)
  funext l
  rcases l with p | ⟨⟨i, j⟩, hij⟩
  · exact th_inj (hx p)
  rcases hij.eq_or_lt with e | l
  · obtain rfl : i = j := e
    have h4 := h3 (i + 1) i.2
    rw [partialProduct_succ₃, partialProduct_succ₃, h3 i i.2.le, mul_right_inj' (partialProduct_pos _ _).ne', rr, dif_pos i.2] at h4
    exact th_inj (by linarith)
  · have h4 := h1 i j hij
    rw [h2, mul_right_inj' ((growth_bound t').pos i).ne', nu, dif_pos (show i < j from l)] at h4
    exact th_inj h4

theorem chart_surj {ν Y : Fin g → Fin g → ℝ} {d : Fin g → ℝ} {η : ℝ} (X : Tri g → ℝ) (hX : ∀ p, |X p| < 1)
    (n1 : ∀ i, ν i i = 1) (n2 : ∀ i j, i < j → |ν i j| ≤ 1 / 2) (d0 : ∀ i, 0 < d i)
    (d1 : ∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) (d2 : ∀ i : Fin g, (i : ℕ) = 0 → 1 / 2 ≤ d i)
    (hη : ∀ i, 8 * η ≤ d i) (h : ∀ i j, i ≤ j → |ld Y i j - d i * ν i j| ≤ η) :
    ∃ t, (∀ p, xx p t = X p) ∧ (∀ i, dd i t = ld Y i i) ∧ ∀ i j, i ≤ j → yc i j t = Y i j := by
  have w : ∀ i, d i - η ≤ ld Y i i ∧ ld Y i i ≤ d i + η := fun i => by
    have := abs_le.1 (h i i le_rfl)
    rw [n1] at this
    constructor <;> linarith [this.1, this.2]
  have w0 : ∀ i, 0 < ld Y i i := fun i => by linarith [(w i).1, hη i, d0 i]
  let D : ℕ → ℝ := fun k => k.casesOn 1 fun k => if h : k < g then ld Y ⟨k, h⟩ ⟨k, h⟩ else 1
  have D1 : ∀ i : Fin g, D (i + 1) = ld Y i i := fun i => dif_pos i.2
  have D2 : ∀ i : Fin g, 0 < D i ∧ D i < 4 * ld Y i i := by
    rintro ⟨_ | k, hk⟩
    · exact ⟨one_pos, show (1 : ℝ) < _ by linarith [(w ⟨0, hk⟩).1, hη ⟨0, hk⟩, d2 ⟨0, hk⟩ rfl]⟩
    · have hk' := Nat.lt_of_succ_lt hk
      rw [show D (⟨k + 1, hk⟩ : Fin g) = _ from D1 ⟨k, hk'⟩]
      exact ⟨w0 _, by linarith [(w ⟨k, hk'⟩).2, (w ⟨k + 1, hk⟩).1, hη ⟨k + 1, hk⟩, d1 ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl, d0 ⟨k + 1, hk⟩]⟩
  let t : Cx g → ℝ := fun l => tan (π / 2 * l.elim X fun p =>
    if p.1.1 = p.1.2 then D p.1.1 / ld Y p.1.1 p.1.1 / 2 - 1 else ld Y p.1.1 p.1.2 / ld Y p.1.1 p.1.1)
  have r : ∀ i : Fin g, rr i t = D i / ld Y i i := fun i => by
    have a := div_pos (D2 i).1 (w0 i)
    have b := (div_lt_iff₀ (w0 i)).2 (D2 i).2
    rw [rr, dif_pos i.2]
    simp only [t, Sum.elim_inr, if_true, Fin.eta]
    rw [th_tan (abs_lt.2 ⟨by linarith, by linarith⟩)]
    ring
  have e : ∀ k ≤ g, ee k t = (D k)⁻¹ := fun k hk => by
    induction k with
    | zero => exact inv_one.symm
    | succ k ih =>
      rw [partialProduct_succ₃, ih (Nat.le_of_succ_le hk), r ⟨k, hk⟩, D1 ⟨k, hk⟩, div_eq_mul_inv, inv_mul_cancel_left₀ (D2 ⟨k, hk⟩).1.ne']
  have e1 : ∀ i, dd i t = ld Y i i := fun i => by rw [dd, e _ i.2, inv_inv, D1]
  have e2 : ∀ i j, i ≤ j → nu i j t = ld Y i j / ld Y i i := fun i j hij => by
    rcases hij.eq_or_lt with rfl | l
    · rw [div_self (w0 i).ne']; exact (uni t).one i
    · rw [nu, dif_pos l]
      simp only [t, Sum.elim_inr, if_neg l.ne]
      refine th_tan ?_
      have a := abs_sub_abs_le_abs_sub (ld Y i j) (d i * ν i j)
      rw [abs_mul, abs_of_pos (d0 i)] at a
      rw [abs_div, abs_of_pos (w0 i), div_lt_one (w0 i)]
      linarith [h i j hij, (w i).1, hη i, d0 i, mul_le_mul_of_nonneg_left (n2 i j l) (d0 i).le]
  refine ⟨t, fun p => th_tan (hX p), e1, fun i j hij => ?_⟩
  rw [yc, jacobiMatrix_eq_add_sum_Iio (uni t), e1, e2 i j hij, mul_div_cancel₀ _ (w0 i).ne', ld_eq_sub_sum, sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj]
  refine sum_congr rfl fun k hk => ?_
  have hk := (mem_Iio.1 hk).le
  rw [e1, e2 k i hk, e2 k j (hk.trans hij), mul_div_cancel₀ _ (w0 k).ne', mul_div_assoc]

theorem abs_fderiv_imaginaryEntry_le {t ξ : Cx g → ℝ} {Λ : ℝ} (h1 : ∀ i j, |fderiv ℝ (nu i j) t ξ| ≤ Λ)
    (h2 : ∀ k : Fin g, |fderiv ℝ (ee (k + 1)) t ξ| ≤ Λ) (i j : Fin g) :
    |fderiv ℝ (yc i j) t ξ| ≤ g * (3 * ((4 ^ g * dd i t) ^ 2 * Λ)) := by
  have df : ∀ {f : Fn (Cx g)} {D}, f ∈ W (L4 g) ^ D → DifferentiableAt ℝ f t := fun h =>
    ((contDiff_of_mem_W_pow (chain4 g).2 h).differentiable (by simp)) t
  have a := fun a b => df (pow_layerTwo_le_pow_layerFour (nu_mem a b))
  have b := fun k => df (w1 (List.mem_append_right _ (mem_layer dd k)))
  have Λ0 := (abs_nonneg _).trans (h1 i j)
  rw [yc_eq_sum_dd_mul_nu, fderiv_sum fun k _ => ((b k).mul (a k i)).mul (a k j), ContinuousLinearMap.sum_apply]
  refine sum_le_g _ (by positivity) fun k _ => ?_
  rcases le_or_gt k i with l | l
  · have e := fd_comp (df (pow_layerTwo_le_pow_layerFour (ee_mem_W_pow (k + 1)))) (d_inv (partialProduct_pos (k + 1) t).ne').1 ξ
    change fderiv ℝ (dd k) t ξ = -(dd k t * dd k t) * _ at e
    rw [fderiv_mul ((b k).mul (a k i)) (a k j), fderiv_mul (b k) (a k i)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.mul_apply, e]
    have g1 := (growth_bound t).le k i l
    have g2 := (growth_bound t).one i
    have g0 := (growth_bound t).pos k
    generalize 4 ^ g * dd i t = A at g1 g2 ⊢
    have m : ∀ c u v, 0 ≤ c → c ≤ A ^ 2 → |u| ≤ 1 → |v| ≤ Λ → |c * u * v| ≤ A ^ 2 * Λ := fun c u v c0 hc hu hv => by
      rw [abs_mul, abs_mul, abs_of_nonneg c0]
      exact mul_le_mul ((mul_le_of_le_one_right c0 hu).trans hc) hv (abs_nonneg _) (sq_nonneg _)
    have m1 := abs_le.1 (m _ _ _ g0.le (by nlinarith) ((uni t).le k i) (h1 k j))
    have m2 := abs_le.1 (m _ _ _ g0.le (by nlinarith) ((uni t).le k j) (h1 k i))
    have m3 := abs_le.1 (m (dd k t * dd k t) (nu k i t * nu k j t) _ (mul_self_nonneg _) (by nlinarith)
      ((abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) ((uni t).le k i)).trans ((uni t).le k j))) (h2 k))
    rw [abs_le]
    constructor <;> linarith [m1.1, m1.2, m2.1, m2.2, m3.1, m3.2]
  · rw [nu_zero l, show dd k * (fun _ => 0) * nu k j = fun _ => 0 from funext fun _ => by simp]
    simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, abs_zero]
    positivity

open Complex in
theorem exp_th (u y : ℝ) : cexp (2 * π * I * (th u + y * I)) =
    ((1 + I * u) * (1 + I * u) * ((1 + u * u)⁻¹ : ℝ)) * ((1 + I * u) * (1 + I * u) * ((1 + u * u)⁻¹ : ℝ)) *
      (Real.exp (-(2 * π) * y) : ℝ) := by
  have h : cexp (2 * Real.arctan u * I) = (1 + I * u) * (1 + I * u) * ((1 + u * u)⁻¹ : ℝ) := by
    rw [mul_assoc, two_mul, Complex.exp_add, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_arctan, Real.sin_arctan, ← sq u]
    conv_rhs => rw [← Real.sq_sqrt (show 0 ≤ 1 + u ^ 2 by positivity)]
    push_cast; ring
  rw [← h, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, th]
  generalize Real.arctan u = a
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_ne_zero
  congr 1
  push_cast
  field_simp
  linear_combination (π * y) * I_sq

end SiegelEffective.PfaffianBoxChart
