import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Projector.Frames
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Projector.NaturalCoefficients

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Leaf

open Infinity Infinity.Newton Infinity.Tail Finset Matrix Asymptotics
open Capelli hiding Mat word Q
open Datum (Bd)

attribute [-simp] Complex.coe_smul

variable {n k : ℕ} {κ : Type} {H : ℝ} {c d e : ℤ} {σ : κ × Datum k H → ℝ} {X : κ × Datum k H → Forms (k + 2)} {u w : Datum k H → Fin (k + 2) → ℂ}
  {v v' : κ × Datum k H → ExteriorFockSpace (Idx (k + 2))}

theorem up {f : Datum k H → ℂ} {g : Datum k H → ℝ} (h : f =O[⊤] g) : (fun a : κ × Datum k H => f a.2) =O[⊤] fun a => g a.2 := h.comp_tendsto le_top

variable (σ c) in
def rough : Submodule ℂ (κ × Datum k H → Forms (k + 2)) where
  carrier := {X | ∀ d B, Deg d B → (fun a => B (X a) a.2.x ∅) =O[⊤] fun a => a.2.R ^ (c + d) * σ a}
  zero_mem' _ _ _ := (isBigO_zero ..).congr_left (by simp)
  add_mem' x y d B b := ((x d B b).add (y d B b)).congr_left (by simp)
  smul_mem' c _ x d B b := ((x d B b).const_mul_left c).congr_left (by simp)

theorem rough_op {B} (h : X ∈ rough c σ) (b : Deg d B) (l : c + d ≤ e := by omega) : (fun a => B (X a)) ∈ rough e σ :=
  fun j _ a => add_sub_cancel c (e + j) ▸ h _ _ (a.mul b)

theorem rough_smul {f : Datum k H → ℂ} (h : X ∈ rough c σ) (b : f =O[⊤] (·.R ^ d)) : (fun a => f a.2 • X a) ∈ rough (c + d) σ := fun j B g =>
  ((up b).mul (h j B g)).congr (by simp) fun a => by simp only [zpow_add₀ a.2.R_pos.ne']; ring

theorem rough_mul {f : Datum k H → ℂ} (h : X ∈ rough c σ) (b : f =O[⊤] fun _ => (1 : ℝ)) : (fun a => f a.2 • X a) ∈ rough c σ := add_zero c ▸ rough_smul h b

theorem differentialOrder_basic (q : Bool × Option (Fin n)) : ActsWithDegree (cliffordAction false) (cost q) fun x => basic q x.2.1 x := by
  obtain ⟨_ | _, j⟩ := q
  swap; exact actsWithDegree_clifford_wV_vecMul j
  obtain _ | j := j
  · exact (actsWithDegree_contraction_vector (d := 1) (fun i => steady_base (isBase_pCoord i)) (.inr ⟨le_rfl, rfl⟩)).congr (fun _ _ => by ext (_ | _) <;> rfl) le_rfl
  · exact (actsWithDegree_contraction_vector (d := 2) (fun i => sub_mem (algebraMap_mem _ ((Pi.single j 1 : _ → ℂ) i)) (mul_mem (steady_dual j) (steady_base (isBase_pCoord i)))) (.inl le_rfl)).congr
      (fun _ _ => by ext (_ | _); simp only [basic, perp, tauCovector_eq_tau]; rfl; rfl) le_rfl

theorem graded (h : X ∈ rough c σ) : Graded (fun a => a.2.R ^ c * σ a) fun a => X a a.2.x := fun L => by
  induction L generalizing X c with
  | nil => exact (h 0 1 .one).congr_right (by simp)
  | cons q L p =>
    obtain ⟨B, b, e⟩ := differentialOrder_basic q.2 q.1
    exact (p (rough_op h b le_rfl)).congr (fun a => congrArg _ (e _ _ a.2.nat.mem)) fun a => by
      simp only [List.map_cons, List.sum_cons, zpow_add₀ a.2.R_pos.ne']; ring

variable (c σ v) in
def Value : Prop := ∃ X ∈ rough c σ, ∀ a, X a a.2.x = v a

namespace Value

theorem add (h : Value c σ v) (j : Value c σ v') : Value c σ fun a => v a + v' a :=
  let ⟨_, x, e⟩ := h; let ⟨_, y, f⟩ := j; ⟨_, add_mem x y, fun a => congr($(e a) + $(f a))⟩

theorem smul {f : Datum k H → ℂ} (h : Value c σ v) (b : f =O[⊤] (·.R ^ d)) : Value (c + d) σ fun a => f a.2 • v a :=
  let ⟨_, x, e⟩ := h; ⟨_, rough_smul x b, fun a => congr(f a.2 • $(e a))⟩

theorem worded (h : Value c σ v) : HasWordCoefficientBounds (fun a => a.2.R ^ c * σ a) v := let ⟨_, x, e⟩ := h; (graded x).worded.congr e

theorem of {U : Type} [AddCommGroup U] [Module ℂ U] {L : Act (k + 2) U} {F} (h : X ∈ rough c σ) (g : ActsWithDegree L d F) :
    Value (c + d) σ fun a => L.run false (X a) a.2.x (F a.2.x) := let ⟨_, b, e⟩ := g false; ⟨_, rough_op h b le_rfl, fun a => e _ _ a.2.nat.mem⟩

theorem cl {o F} (h : Value c σ v) (g : ActsWithDegree (cliffordAction o) d F) : Value (c + d) σ fun a => clAt o false (v a) (F a.2.x) :=
  let ⟨_, x, e⟩ := h; funext e ▸ of x g

theorem span (Φ : κ × Datum k H → (Fin (k + 2) → ℂ) → _) (s : Fin (k + 2) → Datum k H → _) (lin : ∀ a, IsLinearMap ℂ (Φ a))
    (h : ∀ i, Value c σ fun a => Φ a (s i a.2)) (b : Bd w) (e : ∀ a, w a = ∑ i, w a i • s i a) : Value c σ fun a => Φ a (w a.2) := by
  choose X x f using h
  refine ⟨_, sum_mem (t := univ) fun i _ => rough_mul (x i) (b i), fun a => ?_⟩
  conv_rhs => beta_reduce; rw [e, ← IsLinearMap.mk'_apply (lin a), map_sum]
  simp [f, (lin a).2]

theorem any (Φ : κ × Datum k H → (Fin (k + 2) → ℂ) → _) (lin : ∀ a, IsLinearMap ℂ (Φ a)) (h : ∀ i, Value c σ fun a => Φ a (Pi.single i 1)) (b : Bd w) :
    Value c σ fun a => Φ a (w a.2) := span Φ (fun i _ => Pi.single i 1) lin h b fun _ => pi_eq_sum_univ' _

end Value

def Across (w : Datum k H → Fin (k + 2) → ℂ) : Prop := Bd w ∧ ∀ a, w a ⬝ᵥ a.x.2.1 = 0

theorem across_rows (j : Fin (k + 1)) : Across fun a : Datum k H => rows a j.succ := ⟨bd_rows _, fun a => rows_cols a _ 0⟩

theorem linear_run {U : Type} [AddCommGroup U] [Module ℂ U] (L : Act n U) (X x) (F : (Fin n → ℂ) → U) (a : ∀ u v, F (u + v) = F u + F v)
    (s : ∀ (c : ℂ) u, F (c • u) = c • F u) : IsLinearMap ℂ fun u => L.run false X x (F u) := ⟨by simp [a, L.add], by simp [s, L.smul]⟩

theorem linear_cl (o) (v : ExteriorFockSpace (Idx n)) (F : (Fin n → ℂ) → Flat n) (h : ∀ i, IsLinearMap ℂ (F · i) := by
    rintro (_ | _) <;> constructor <;> simp [add_vecMul, smul_vecMul, mulVec_add, mulVec_smul]) : IsLinearMap ℂ fun u => clAt o false v (F u) :=
  ⟨fun _ _ => (congrArg _ (funext fun i => (h i).1 ..)).trans (clAt_add ..), fun c _ => (congrArg _ (funext fun i => (h i).2 ..)).trans (clAt_smul o false v c _)⟩

namespace Across

variable (b : Across w)
include b

theorem value (Φ : κ × Datum k H → (Fin (k + 2) → ℂ) → _) (lin : ∀ a, IsLinearMap ℂ (Φ a)) (h : ∀ i, Value c σ fun a => Φ a (wV (some i) a.2.x.2.1)) :
    Value c σ fun a => Φ a (w a.2) := .span Φ (fun i a => wV (some i) a.x.2.1) lin h b.1 fun a => by simpa [uV, b.2 a] using (sum_w a.x.2.1 (w a)).symm

theorem wedge (h : Value c σ v) : Value (c + -2) σ fun a => clAt true false (v a) (Sum.elim (w a.2) 0) :=
  b.value _ (fun a => linear_cl true (v a) (Sum.elim · 0)) fun i => h.cl (actsWithDegree_clifford_wV (some i))

theorem contract (h : Value c σ v) : Value (c + 0) σ fun a => clAt false false (v a) (Sum.elim (0 : Fin (k + 2) → ℂ) (w a.2 ᵥ* gm a.2.x)) :=
  b.value _ (fun a => linear_cl false (v a) fun w => Sum.elim (0 : Fin (k + 2) → ℂ) (w ᵥ* gm a.2.x)) fun i => h.cl (actsWithDegree_clifford_wV_vecMul (some i))

variable (h : X ∈ rough c σ)
include h

theorem alpha : Value (c + -1) σ fun a => wirtingerDeriv false (X a) a.2.x (mk 0 0 (w a.2 ᵥ* gm a.2.x)) :=
  b.value _ (fun a => linear_run derives (X a) a.2.x (fun w => mk 0 0 (w ᵥ* gm a.2.x)) (fun _ _ => by apply point_ext₂ <;> simp [add_vecMul])
    fun _ _ => by apply point_ext₂ <;> simp [smul_vecMul]) fun i => .of h (actsWithDegree_derives_wV_vecMul (some i))

theorem lattice (j) : Value (c + (wt j - 1)) σ fun a => wirtingerDeriv false (X a) a.2.x (mk (vecMulVec (uV j a.2.x.2.1) (w a.2 ᵥ* gm a.2.x)) 0 0) :=
  b.value _ (fun a => linear_run derives (X a) a.2.x (fun w => mk (vecMulVec (uV j a.2.x.2.1) (w ᵥ* gm a.2.x)) 0 0)
    (fun _ _ => by apply point_ext₂ <;> simp [add_vecMul, vecMulVec_add]) fun _ _ => by apply point_ext₂ <;> simp [smul_vecMul]) fun i => .of h (actsWithDegree_derives_vecMulVec j (some i))

end Across

theorem form_L (u w : Fin n → ℂ) (X : Forms n) {x} (m : x ∈ dom n) : form (weyl false).L u w X x =
    wirtingerDeriv false X x (mk (vecMulVec u (w ᵥ* gm x)) ((w ⬝ᵥ x.2.1) • u) 0) + clAt true false (clAt false false (X x) (Sum.elim u 0)) (Sum.elim w 0) := by
  simp only [form, LinearMap.sum_apply, Forms.sum_apply, LinearMap.smul_apply, Forms.smul_apply, L_apply _ _ _ _ m, smul_add, sum_add_distrib]
  congr 1
  · refine Eq.trans (b := wirtingerDeriv false X x (∑ i, ∑ j, (u i * w j) • leftVectorField i j x)) (by simp only [wirtinger_sum_right, wirtinger_smul_right]; rfl) (congrArg _ ?_)
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, leftVectorField, leftField, Tail.mk, vecMulVec_apply, vecMul, dotProduct, gm, mul_sum, mul_assoc, mul_comm _ (u _)]
  · rw [sum_comm]; simp [clAt, cl, smul_sum, smul_smul, mul_comm]

theorem form_R (u w : Fin n → ℂ) (X : Forms n) {x} (m : x ∈ dom n) : form (weyl false).R u w X x =
    wirtingerDeriv false X x (mk (vecMulVec (gm x *ᵥ u) w) 0 0) + (x.2.2 ⬝ᵥ u) • wirtingerDeriv false X x (mk 0 0 w) +
      clAt true false (clAt false false (X x) (Sum.elim (0 : Fin n → ℂ) w)) (Sum.elim (0 : Fin n → ℂ) u) := by
  simp only [form, LinearMap.sum_apply, Forms.sum_apply, LinearMap.smul_apply, Forms.smul_apply, R_apply _ _ _ _ m, smul_add, sum_add_distrib]
  congr 1
  · have : ∑ i, ∑ j, (u i * w j) • rightField i j x = mk (vecMulVec (gm x *ᵥ u) w) 0 0 + (x.2.2 ⬝ᵥ u) • mk 0 0 w := by
      ext <;> simp [Prod.fst_sum, Prod.snd_sum, rightField, Tail.mk, vecMulVec_apply, mulVec, dotProduct, gm, sum_mul] <;> congr! 1 <;> ring
    simpa only [wirtinger_sum_right, wirtinger_smul_right, wirtinger_add_right] using! congrArg (wirtingerDeriv false X x) this
  · simp [clAt, cl, smul_sum, smul_smul]

def mirror (u w : Fin n → ℂ) (x : Point n) : FormOperator n := form (weyl false).R ((gm x)⁻¹ *ᵥ u) (w ᵥ* gm x)

theorem mirror_apply (u w : Fin n → ℂ) (X : Forms n) {x} (m : x ∈ dom n) : mirror u w x X x =
    wirtingerDeriv false X x (mk (vecMulVec u (w ᵥ* gm x)) 0 0) + (beta x ⬝ᵥ u) • wirtingerDeriv false X x (mk 0 0 (w ᵥ* gm x)) +
      clAt true false (clAt false false (X x) (Sum.elim (0 : Fin n → ℂ) (w ᵥ* gm x))) (Sum.elim (0 : Fin n → ℂ) ((gm x)⁻¹ *ᵥ u)) := by
  rw [mirror, form_R _ _ _ m, mulVec_mulVec, gm_inv m, one_mulVec, dotProduct_mulVec]; rfl

theorem right_eq₂ (a : Datum k H) (i j) : rgt a i j = (scale a j / scale a i) • mirror (cols a j) (rows a i) a.x -
    if i = j then ((k + 2 : ℕ) : ℂ)⁻¹ • ∑ i, (weyl false).R i i else 0 := by
  rw [rgt, rightD, traceless, between_less (lat_mul a), less_apply]; congr 1
  simp only [between, mirror, form, of_apply, smul_sum]; rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [lat, lat', transpose_apply, of_apply, Pi.smul_apply, smul_eq_mul]; module

theorem sq_le : (fun a : Datum k H => (a.l : ℂ) ^ 2) =O[⊤] (·.R) := isBigO_top.2 ⟨H, fun a => by simpa [abs_of_pos a.R_pos] using a.near⟩

variable (h : X ∈ rough 0 σ)
include h

theorem value_mirror (b : Across w) (j) : Value (wt j - 1) σ fun a => mirror (uV j a.2.x.2.1) (w a.2) a.2.x (X a) a.2.x := by
  simp only [fun u w X (a : Datum k H) => mirror_apply u w X a.nat.mem]
  have β : (fun a : Datum k H => beta a.x ⬝ᵥ uV j a.x.2.1) =O[⊤] (·.R ^ wt j) := by
    obtain _ | j := j
    · exact (Datum.bound (sym_a.dot nat_p)).congr_left fun a => by simp [aS, Tail.nat, pS, uV, beta, Datum.pt, dotProduct_mulVec, smul_vecMul]
    · exact (sq_le.mul (Datum.bound (sym_b j))).congr (fun a => by simp [bS, uV, Datum.pt, lam, show (a.l : ℂ) ≠ 0 from lam_ne a]) (by simp [wt])
  exact .add (.add (by simpa using b.lattice h j) (by simpa [neg_add_eq_sub] using (b.alpha h).smul β)) (by simpa using (b.contract ⟨X, h, fun _ => rfl⟩).cl (actsWithDegree_clifford_inv_mulVec_uV j))

omit h in
theorem HasWordCoefficientBounds.slight (h : HasWordCoefficientBounds (fun a => a.2.l * (σ a / a.2.R)) v) : HasWordCoefficientBounds (fun a => σ a / a.2.l) v :=
  h.mono <| ((up sq_le).norm_left.mul (isBigO_refl (fun a => σ a / a.2.R / a.2.l) _)).congr
    (fun a => by have := a.2.one; simp; field_simp) fun a => by have := a.2.R_pos; field_simp

theorem worded_middle (b : Across w) (i : Fin k) : HasWordCoefficientBounds (fun a => σ a / a.2.l) fun a =>
    form (weyl false).L (cols a.2 i.succ.succ) (w a.2) (X a) a.2.x - mirror (cols a.2 i.succ.succ) (w a.2) a.2.x (X a) a.2.x -
      (w a.2 ⬝ᵥ cols a.2 i.succ.succ) • X a a.2.x := by
  have x : Value 0 σ _ := ⟨X, h, fun _ => rfl⟩
  have ne (a : Datum k H) : (a.l : ℂ) ≠ 0 := lam_ne a
  have l : (fun a : κ × Datum k H => (a.2.l : ℂ)) =O[⊤] (·.2.l) := .of_bound' (by simp)
  have bd : Bd fun a : Datum k H => (gm a.x)⁻¹ *ᵥ cols a i.succ.succ := fun j => (bd_lat' j i.succ.succ).congr_left fun _ => one_mul _
  refine .slight <| .congr (.sub (((b.wedge x).worded.contract (c := fun a => Sum.elim ((gm a.2.x)⁻¹ *ᵥ cols a.2 i.succ.succ) 0)
    (·.rec (fun j => up (bd j)) fun _ => isBigO_zero ..)).smul l.neg_left fun a => by have := a.2.R_pos; simp only [zero_add, zpow_neg]; field_simp)
    (((b.contract x).worded.wedge (v := fun a => (a.2.l : ℂ)⁻¹ • Sum.elim (0 : Fin (k + 2) → ℂ) ((gm a.2.x)⁻¹ *ᵥ cols a.2 i.succ.succ)) fun c =>
      (up (IsBigO.fun_sum (s := univ) fun j _ => (bd j).const_mul_left (c (.inr j)))).congr_left fun a => by
        rw [dotProduct_smul, per_false, sumElim_dotProduct_sumElim, dotProduct_zero, zero_add, smul_dotProduct, inv_smul_smul₀ (ne _)]; rfl).smul l (by simp))) fun a => ?_
  have : per false a.2.l a.2.x (Sum.elim ((gm a.2.x)⁻¹ *ᵥ cols a.2 i.succ.succ) 0) = (a.2.l : ℂ)⁻¹ • Sum.elim (cols a.2 i.succ.succ) 0 := by
    ext (_ | _) <;> simp [per_false, gm_inv a.2.nat.mem]
  have ac := clL_anticomm true false false (Sum.elim (cols a.2 i.succ.succ) 0) (Sum.elim (w a.2) 0) (X a a.2.x)
  simp only [clL_apply, and_self, ite_true, sumElim_dotProduct_sumElim, dotProduct_zero, add_zero, dotProduct_comm _ (w _), tw_false] at ac
  simp only [this, clAt_smul, form_L _ _ _ a.2.nat.mem, mirror_apply _ _ _ a.2.nat.mem, b.2, beta_cols, zero_smul, tw_false, neg_smul, smul_inv_smul₀ (ne _), ← ac]
  abel

variable (k κ H) in
def leftOperatorMatrix : Matrix (Fin (k + 2)) (Fin (k + 2)) (κ × Datum k H → FormOperator (k + 2)) := .of fun i j a => lft a.2 i j

variable (k κ H) in
def rightOperatorMatrix : Matrix (Fin (k + 2)) (Fin (k + 2)) (κ × Datum k H → FormOperator (k + 2)) := .of fun i j a => rgt a.2 i j

theorem Relation.worded {A} (rel : Relation (leftOperatorMatrix k κ H) (rightOperatorMatrix k κ H) A) (leaf : ∀ a, X a ∈ leafy _) (r : ∀ i j, (fun a => rgt a.2 i j (X a)) ∈ rough 0 σ) :
    HasWordCoefficientBounds (fun a => σ a / a.2.l) fun a => A a (X a) a.2.x := by
  have lf (a : Datum k H) (i j) : lft a i j = form (weyl false).L (cols a i) (rows a j) - if i = j then ((k + 2 : ℕ) : ℂ)⁻¹ • ∑ i, (weyl false).L i i else 0 := by
    rw [lft, leftFormDerivation, traceless, between_less (cols_rows a)]; rfl
  have inv {v} (h : Value 0 σ v) : HasWordCoefficientBounds (fun a => σ a / a.2.l) fun a => (a.2.l : ℂ)⁻¹ • v a :=
    h.worded.smul (g := fun a => a.2.l⁻¹) (.of_bound' (by simp)) (by simp [div_eq_inv_mul])
  have one (a : Datum k H) : scale a 1 = (a.l : ℂ)⁻¹ := rfl
  have mid (a : Datum k H) (i : Fin k) : scale a i.succ.succ = 1 := rfl
  cases rel with
  | row j =>
    refine .slight <| .congr ((((across_rows j).lattice h none).add ((across_rows j).wedge (Value.cl ⟨X, h, fun _ => rfl⟩ (differentialOrder_basic (false, none))))).worded.smul
      (f := fun _ => 1) (g := (·.2.l)) (.of_norm_le fun a => by simpa using a.2.one) (by simp [wt, div_eq_inv_mul])) fun a => ?_
    simp [leftOperatorMatrix, lf, j.succ_ne_zero.symm, form_L _ _ _ a.2.nat.mem, (across_rows j).2]; rfl
  | column i =>
    refine ((worded_middle h (across_rows 0) i).add (inv ⟨_, r 1 i.succ.succ, fun _ => rfl⟩)).congr fun a => ?_
    simp [leftOperatorMatrix, lf, right_eq₂, rows_cols, i.succ_succ_ne_one, i.succ_succ_ne_one.symm, one, mid, show (a.2.l : ℂ) ≠ 0 from lam_ne a.2]
  | first i =>
    refine .slight <| ((value_mirror h (across_rows i.succ) none).worded.smul (f := (·.2.l)) (g := (·.2.l)) (.of_bound' (by simp))
      (by simp [wt, div_eq_inv_mul])).congr fun a => ?_
    simp [rightOperatorMatrix, right_eq₂, mid]; rfl
  | second i =>
    refine (inv (.any (fun a u => mirror u (rows a.2 i.succ.succ) a.2.x (X a) a.2.x) (fun a => ?_)
      (fun j => value_mirror h (across_rows i.succ) (some j)) (bd_cols 1))).congr fun a => by simp [rightOperatorMatrix, right_eq₂, mid, one, i.succ_succ_ne_one]
    constructor <;> simp [mirror, form, mulVec_add, mulVec_smul, add_mul, add_smul, sum_add_distrib, smul_sum, mul_smul]
  | middle i j =>
    refine (worded_middle h (across_rows j.succ) i).congr fun a => ?_
    have : (∑ i, (weyl false).L i i) (X a) = (∑ i, (weyl false).R i i) (X a) := sub_eq_zero.1 (leaf a).2
    obtain rfl | ne := eq_or_ne i j
    · simp [leftOperatorMatrix, rightOperatorMatrix, lf, right_eq₂, rows_cols, mid, this, -LinearMap.coe_sum]
    · simp [leftOperatorMatrix, rightOperatorMatrix, lf, right_eq₂, rows_cols, mid, ne, ne.symm]

end FormsAsCovers.Summit.Tempered.Leaf
