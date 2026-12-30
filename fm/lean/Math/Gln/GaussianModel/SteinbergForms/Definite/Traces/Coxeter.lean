import Gln.GaussianModel.SteinbergForms.Definite.Defs
import Mathlib.NumberTheory.Padics.Hensel

noncomputable section
namespace SteinbergForms.Definite.Traces
open Unitary.Building (periods)
open Finset
open scoped MatrixGroups Matrix

variable [Datum] {p : ℕ} [Fact p.Prime] {u v : Fin n → ℤ} {a b : Mat ℚ_[p]} {x : Fin n → ℚ_[p]} {g : SL(n, ℚ_[p])}

omit [Datum] in
theorem one_lt_p : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt

theorem exists_norm_sum (x : Fin n → ℚ_[p]) : ∃ i, ‖∑ i, x i‖ ≤ ‖x i‖ := by simpa using IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty univ_nonempty x

theorem sum_le {r} (h : ∀ i, ‖x i‖ ≤ r) : ‖∑ i, x i‖ ≤ r := (exists_norm_sum x).elim fun i k => k.trans (h i)
theorem sum_lt {r} (h : ∀ i, ‖x i‖ < r) : ‖∑ i, x i‖ < r := (exists_norm_sum x).elim fun i k => k.trans_lt (h i)

structure Weak (a : Mat ℚ_[p]) : Prop where
  le (i j) : ‖a i j‖ ≤ ‖a (.last m) (.last m)‖
  lt {j} : j ≠ .last m → ‖a (.last m) j‖ < ‖a (.last m) (.last m)‖

structure Dominant (a : Mat ℚ_[p]) : Prop where
  le (i j) : ‖a i j‖ ≤ ‖a (.last m) (.last m)‖
  lt (i) {j} : j ≠ .last m → ‖a i j‖ < ‖a (.last m) (.last m)‖

theorem Dominant.weak (h : Dominant a) : Weak a := ⟨h.le, h.lt _⟩

theorem weak_of_iwahori (h : IsIwahori a) : Weak a := ⟨by simpa only [h.diag] using h.le, fun z => h.diag _ ▸ h.lt (Fin.lt_last_iff_ne_last.2 z)⟩

theorem Weak.pos (h : Weak a) : 0 < ‖a (.last m) (.last m)‖ := (norm_nonneg _).trans_lt (h.lt (j := 0) (Fin.ne_of_val_ne (NeZero.ne' m)))

theorem Weak.norm_mul (h : Weak a) (k : Weak b) : ‖(a * b) (.last m) (.last m)‖ = ‖a (.last m) (.last m)‖ * ‖b (.last m) (.last m)‖ := by
  obtain ⟨i, -, le⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty univ_nonempty fun i : Fin m => a (.last m) i.castSucc * b i.castSucc (.last m)
  have lt := le.trans_lt ((_root_.norm_mul ..).trans_lt (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (h.lt i.castSucc_ne_last) (k.le ..) (norm_nonneg _) k.pos))
  rw [← _root_.norm_mul] at lt ⊢
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Padic.add_eq_max_of_ne lt.ne, max_eq_right lt.le]

theorem Dominant.mul (h : Dominant a) (k : Weak b) : Dominant (a * b) := by
  refine ⟨fun i j => ?_, fun i j z => ?_⟩ <;> rw [h.weak.norm_mul k]
  · exact sum_le fun _ => norm_mul_le_of_le (h.le ..) (k.le ..)
  refine sum_lt fun l => (norm_mul ..).trans_lt ?_
  obtain rfl | e := eq_or_ne l (.last m)
  exacts [mul_lt_mul' (h.le ..) (k.lt z) (norm_nonneg _) h.weak.pos, mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (h.lt _ e) (k.le ..) (norm_nonneg _) k.pos]

open Polynomial in
theorem Dominant.regular (h : Dominant a) (f) {k} (two : 2 ≤ k) : a.charpoly ≠ f ^ k := fun e => by
  have pos := h.weak.pos
  have z := norm_pos_iff.1 pos
  let c := a (.last m) (.last m)
  let b : Matrix (Fin n) (Fin n) ℤ_[p] := fun i j => ⟨a i j / c, by rw [norm_div]; exact (div_le_one pos).2 (h.le ..)⟩
  have red (x : ℤ_[p]) : x.toZMod = 0 ↔ ‖x‖ < 1 := by rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
  have zero (i) {j} (z : j ≠ .last m) : (b i j).toZMod = 0 := (red _).2 ((norm_div (a i j) c).trans_lt ((div_lt_one pos).2 (h.lt i z)))
  have one : b (.last m) (.last m) = 1 := Subtype.ext (div_self z)
  have poly : b.charpoly.map PadicInt.toZMod = X ^ m * (X - 1) := by
    rw [← Matrix.charpoly_map, Matrix.charpoly_of_isUpperTriangular (b.map PadicInt.toZMod) fun i j l => zero i (Fin.ne_last_of_lt l), Fin.prod_univ_castSucc]
    simp [one, zero]
  have r : ‖b.charpoly.aeval (1 : ℤ_[p])‖ < 1 := (red _).1 (by rw [coe_aeval_eq_eval, ← eval_one_map, poly]; simp)
  have d : ‖b.charpoly.derivative.aeval (1 : ℤ_[p])‖ = 1 := (PadicInt.norm_le_one _).eq_of_not_lt <| (red _).not.1 <| by
    rw [coe_aeval_eq_eval, ← eval_one_map, ← derivative_map, poly]; simp
  obtain ⟨t, root, -, simple, -⟩ := hensels_lemma (F := b.charpoly) (a := (1 : ℤ_[p])) (by rwa [d, one_pow])
  have scale : C (c ^ n) * b.charpoly.map PadicInt.Coe.ringHom = f.comp (C c * X) ^ k := Polynomial.funext fun x => by
    have := Matrix.det_smul (Matrix.scalar _ x - b.map PadicInt.Coe.ringHom) c
    rw [Fintype.card_fin] at this
    rw [← pow_comp, ← e, ← Matrix.charpoly_map, eval_mul, eval_C, eval_comp, Matrix.eval_charpoly, Matrix.eval_charpoly, ← this]
    congr 1; ext i j
    change c * (_ - a i j / c) = _
    simp [mul_sub, mul_div_cancel₀ _ (show c ≠ 0 from z), Matrix.diagonal_apply]
  generalize f.comp (C c * X) = f at scale
  rw [coe_aeval_eq_eval] at root simple
  have s := congrArg (eval (PadicInt.Coe.ringHom t)) scale
  rw [eval_mul, eval_map_apply, root, map_zero, mul_zero, eval_pow] at s
  have q := congrArg (·.derivative.eval (PadicInt.Coe.ringHom t)) scale
  simp only [derivative_C_mul, derivative_pow, derivative_map, eval_mul, eval_C, eval_pow, eval_map_apply, eq_zero_of_pow_eq_zero s.symm,
    zero_pow (show k - 1 ≠ 0 by omega), mul_zero, zero_mul] at q
  rw [d, PadicInt.coe_eq_zero.1 ((mul_eq_zero.1 q).resolve_left (pow_ne_zero _ z))] at simple
  simp at simple

def Box (u : Fin n → ℤ) (x : Fin n → ℚ_[p]) : Prop := ∀ i, ‖x i‖ ≤ p ^ u i
def Keeps (u : Fin n → ℤ) (a : Mat ℚ_[p]) : Prop := ∀ i k, ‖a i k‖ ≤ p ^ (u i - u k)

omit [Datum] in
theorem le_pow {x : ℚ_[p]} {s t : ℤ} (h : ‖x‖ ≤ p ^ s) (le : s ≤ t) : ‖x‖ ≤ p ^ t := h.trans (zpow_le_zpow_right₀ one_lt_p.le le)

omit [Datum] in
theorem mul_le_pow {x y : ℚ_[p]} {s t : ℤ} (h : ‖x‖ ≤ p ^ s) (k : ‖y‖ ≤ p ^ t) : ‖x * y‖ ≤ p ^ (s + t) :=
  (norm_mul_le_of_le h k).trans (zpow_add₀ (NeZero.ne _) ..).ge

namespace Keeps

theorem box (h : Keeps u a) (k : Box u x) : Box u (a *ᵥ x) := fun i => sum_le fun j => le_pow (mul_le_pow (h i j) (k j)) (by omega)

theorem mul (h : Keeps u a) (k : Keeps u b) : Keeps u (a * b) := fun i l => sum_le fun j => le_pow (mul_le_pow (h i j) (k j l)) (by omega)

theorem one : Keeps u (1 : Mat ℚ_[p]) := fun i k => by obtain rfl | e := eq_or_ne i k <;> simp [*, zpow_nonneg]

theorem adjugate (h : Keeps u a) : Keeps u a.adjugate := fun i k => by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun σ _ => (norm_units_zsmul ..).trans_le ?_
  have le (r s) : ‖a.updateRow k (Pi.single i 1) r s‖ ≤ p ^ (u r - u s + if r = k then u i - u k else 0) := by
    by_cases e : r = k
    · by_cases f : s = i <;> simp [e, f]; positivity
    · simpa [e] using h r s
  refine le_pow (s := ∑ s, (u (σ s) - u s + if σ s = k then u i - u k else 0)) ?_ ?_
  · induction (univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => simp
    | cons _ _ _ k => rw [prod_cons, sum_cons]; exact mul_le_pow (le ..) k
  · rw [sum_add_distrib, sum_sub_distrib, Equiv.sum_comp σ u, Equiv.sum_comp σ (if · = k then _ else _)]; simp

theorem moves (h : Keeps u a) (le : u ≤ v) (near : v ≤ u + 1) (one : ∀ k l, u k < v k → l ≠ k → v l ≤ u l) (b : Box v x) (z : ¬Box u x) (c : Box v (a *ᵥ x)) :
    Keeps v a := fun i l => by
  obtain ⟨k, z⟩ := not_forall.1 z
  replace one l := one k l (not_le.1 fun l => z (le_pow (b k) l))
  obtain e | rfl := ne_or_eq l k
  · exact le_pow (h i l) (sub_le_sub (le i) (one l e))
  have y := h.box (x := Pi.single l (x l) - x) fun j => by
    by_cases e : j = l
    · simp [e]; positivity
    · simpa [e] using le_pow (b j) (one j e)
  rw [Padic.norm_le_pow_iff_norm_lt_pow_add_one, not_lt] at z
  rw [zpow_sub₀ (NeZero.ne _), le_div_iff₀ (zpow_pos (one_pos.trans one_lt_p) _)]
  grw [(zpow_le_zpow_right₀ one_lt_p.le (near l)).trans z]
  simpa [Matrix.mulVec_sub, mul_comm] using (Padic.nonarchimedean ..).trans (max_le (le_pow (y i) (le i)) (c i))

end Keeps

def lat (j : ℤ) (i : Fin n) : ℤ := if i.1 < j then 1 else if i.1 ≤ j + m then 0 else -1

theorem lat_eq (j i) : i.1 ≤ m ∧ (lat j i = 1 ∧ i.1 < j ∨ lat j i = 0 ∧ j ≤ i.1 ∧ i.1 ≤ j + m ∨ lat j i = -1 ∧ j + m < i.1) := by
  have := i.is_le
  unfold lat; split_ifs <;> omega

variable (p) in
def stab (j : Fin n) : Subgroup SL(n, ℚ_[p]) where
  carrier := {g | Keeps (lat j.1) g.1}
  one_mem' := Keeps.one
  mul_mem' := Keeps.mul
  inv_mem' := Keeps.adjugate

variable (p) in
def chamber : Subgroup SL(n, ℚ_[p]) := ⨅ j, stab p j

variable (p) in
def wall (s : Fin n) : Subgroup SL(n, ℚ_[p]) := ⨅ j ≠ s, stab p j

theorem mem_chamber : g ∈ chamber p ↔ ∀ j, g ∈ stab p j := Subgroup.mem_iInf
theorem mem_wall {s} : g ∈ wall p s ↔ ∀ j ≠ s, g ∈ stab p j := by simp only [wall, Subgroup.mem_iInf]

theorem keeps_of_iwahori (h : IsIwahori a) (j : Fin n) : Keeps (lat j.1) a := fun i k => by
  have := lat_eq j.1 i; have := lat_eq j.1 k
  obtain l | l := lt_or_ge k i
  · exact le_pow (s := -1) ((Padic.norm_le_pow_iff_norm_lt_pow_add_one ..).2 (by simpa using h.lt l)) (by omega)
  · exact le_pow (s := 0) (by simpa using h.le i k) (by omega)

theorem mem_chamber_iff : g ∈ chamber p ↔ IsIwahori g.1 := by
  refine ⟨fun h => ?_, fun h => mem_chamber.2 (keeps_of_iwahori h)⟩
  have le {g} (h : g ∈ chamber p) (i k) : ‖g.1 i k‖ ≤ 1 := by
    simpa using le_pow (t := 0) (mem_chamber.1 h i i k) (by have := lat_eq i.1 i; have := lat_eq i.1 k; omega)
  have lt {g} (h : g ∈ chamber p) {i k} (l : k < i) : ‖g.1 i k‖ < 1 :=
    (mem_chamber.1 h i i k).trans_lt (zpow_lt_one_of_neg₀ one_lt_p (by have := lat_eq i.1 i; have := lat_eq i.1 k; omega))
  refine ⟨le h, lt h, fun i => (le h i i).eq_of_not_lt fun z => ?_⟩
  have : ‖(g * g⁻¹).1 i i‖ < 1 := sum_lt fun k => (norm_mul ..).trans_lt <| by
    obtain l | l := lt_or_ge i k
    · exact (mul_le_of_le_one_left (norm_nonneg _) (le h ..)).trans_lt (lt (inv_mem h) l)
    · exact (mul_le_of_le_one_right (norm_nonneg _) (le (inv_mem h) ..)).trans_lt (l.lt_or_eq.elim (lt h) (by rintro rfl; exact z))
  rw [mul_inv_cancel] at this; simp at this

theorem keeps_of_wall {s} (h : g ∈ wall p s) (j : ℤ) (c : -1 ≤ j ∧ j ≤ m + 1 ∧ j ≠ s.1 ∧ j ≠ s.1 + m + 1 ∧ j + m + 1 ≠ s.1) : Keeps (lat j) g.1 := fun i k => by
  obtain ⟨l, le, e⟩ : ∃ l ≤ m, j = l ∨ j = l + m + 1 ∨ j + m + 1 = l := ⟨if j < 0 then m else if m < j then 0 else j.toNat, by split_ifs <;> omega⟩
  refine le_pow (s := lat l i - lat l k) (mem_wall.1 h ⟨l, Nat.lt_succ_of_le le⟩ (Fin.ne_of_val_ne (show l ≠ _ by omega)) i k) ?_
  have := lat_eq j i; have := lat_eq j k; have := lat_eq l i; have := lat_eq l k; omega

theorem exists_wallChamber (s) : ∃ g ∈ wall p s, g ∉ chamber p := by
  have := two_le_m; have := s.is_le
  obtain ⟨k, c, e⟩ : ∃ (k : Fin n) (c : ℤ), s.1 = 0 ∧ k.1 = m ∧ c = 1 ∨ s.1 = k.1 + 1 ∧ c = 0 := by
    cases s using Fin.cases with | zero => exact ⟨.last m, 1, by simp⟩ | succ k => exact ⟨k.castSucc, 0, by simp⟩
  have z : s ≠ k := by omega
  refine ⟨.transvection z (p ^ (-c)), mem_wall.2 fun j o i l => ?_, fun h => ?_⟩
  · rw [SLn.transvection_apply]
    by_cases e : s = i ∧ k = l
    · obtain ⟨rfl, rfl⟩ := e
      exact le_pow (s := c) (by simp [z]) (by have := lat_eq j.1 s; have := lat_eq j.1 k; have := j.is_le; omega)
    · simpa only [e, ite_false, add_zero, Matrix.one_apply] using Keeps.one (p := p) i l
  · have le := mem_chamber.1 h s s k
    refine le.not_gt ((zpow_lt_zpow_right₀ one_lt_p (show _ < c by have := lat_eq s.1 s; have := lat_eq s.1 k; omega)).trans_eq ?_)
    rw [SLn.transvection_apply]; simp [z]

theorem isOpen_stab (j) : IsOpen (stab p j : Set SL(n, ℚ_[p])) ∧ IsCompact (stab p j : Set SL(n, ℚ_[p])) := by
  have e : (stab p j : Set SL(n, ℚ_[p])) = (fun g : SL(n, ℚ_[p]) => g.1) ⁻¹' Set.univ.pi fun i => Set.univ.pi fun k => Metric.closedBall 0 (p ^ (lat j.1 i - lat j.1 k)) :=
    Set.ext fun g => ⟨fun h i _ k _ => mem_closedBall_zero_iff.2 (h i k), fun h i k => mem_closedBall_zero_iff.1 (h i trivial k trivial)⟩
  have c := Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin n) (R := ℚ_[p])
  rw [e]
  exact ⟨(isOpen_set_pi Set.finite_univ fun _ _ => isOpen_set_pi Set.finite_univ fun _ _ => IsUltrametricDist.isOpen_closedBall _ (zpow_ne_zero _ (NeZero.ne _))).preimage c.continuous,
    c.isCompact_preimage (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall ..)⟩

instance (s) : Fintype (wall p s ⧸ (chamber p).subgroupOf _) := by
  have o : IsOpen (chamber p : Set SL(n, ℚ_[p])) := by rw [chamber, Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun j => (isOpen_stab j).1
  have : CompactSpace (wall p s) := isCompact_iff_compactSpace.1 <| (isOpen_stab (s + 1)).2.of_isClosed_subset
    ((wall p s).isClosed_of_isOpen (Subgroup.isOpen_mono (fun g h => mem_wall.2 fun j _ => mem_chamber.1 h j) o)) fun g h => mem_wall.1 h _ (Unitary.Building.ne_next s).symm
  have := ((chamber p).subgroupOf (wall p s)).quotient_finite_of_isOpen (o.preimage continuous_subtype_val)
  exact .ofFinite _

def PreservesCorners (α : SL(n, ℚ_[p]) →* SL(n, ℚ_[p])) : Prop := ∀ j g, α g ∈ stab p j ↔ g ∈ stab p j

theorem preservesCorners_conj (h : g ∈ chamber p) : PreservesCorners (MulAut.conj g).toMonoidHom := fun j _ =>
  (mul_mem_cancel_right (inv_mem (mem_chamber.1 h j))).trans (mul_mem_cancel_left (mem_chamber.1 h j))

theorem exists_preservesCorners_toGL_eq_conj {h : GL (Fin n) ℚ_[p]} {c d : ℚ_[p]} (a : IsIwahori (c • h.1)) (b : IsIwahori (d • h⁻¹.1)) : ∃ α, PreservesCorners α ∧ ∀ g, (α g).toGL = h * g.toGL * h⁻¹ := by
  have k {h : GL (Fin n) ℚ_[p]} {c d : ℚ_[p]} (a : IsIwahori (c • h.1)) (b : IsIwahori (d • h⁻¹.1)) {j : Fin n} {g} (k : Keeps (lat j.1) g) : Keeps (lat j.1) (h.1 * g * h⁻¹.1) := fun i l => by
    have e := (weak_of_iwahori a).norm_mul (weak_of_iwahori b)
    rw [a.diag, b.diag, smul_mul_smul_comm, Units.mul_inv, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, mul_one] at e
    have := ((keeps_of_iwahori a j).mul k).mul (keeps_of_iwahori b j) i l
    rwa [smul_mul_assoc, smul_mul_smul_comm, Matrix.smul_apply, norm_smul, e, one_mul] at this
  refine ⟨.mk' (fun g => ⟨h.1 * g.1 * h⁻¹.1, (Matrix.det_units_conj ..).trans g.2⟩) fun x y => Subtype.ext ?_,
    fun j g => ⟨fun z => ?_, k a b⟩, fun _ => Units.ext rfl⟩
  · change h.1 * (x.1 * y.1) * h⁻¹.1 = h.1 * x.1 * h⁻¹.1 * (h.1 * y.1 * h⁻¹.1)
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  have := k (g := h.1 * g.1 * h⁻¹.1) b a z
  simp only [inv_inv, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one] at this; exact this

variable (p) in
structure Word where
  ι : Type
  [fintype : Fintype ι]
  g : ι → SL(n, ℚ_[p])
  keeps {α} {f : _ → ℝ} : PreservesCorners α → chamber p ≤ periods f → ∑ i, f (α (g i)) = ∑ i, f (g i)
  inj {f : _ → ℝ} : chamber p ≤ periods f → (∀ x, ∑ i, f (x * g i) = 0) → ∀ x, f x = 0
attribute [instance] Word.fintype

theorem periods_left {f : SL(n, ℚ_[p]) → ℝ} (h : chamber p ≤ periods f) (x) : chamber p ≤ periods fun y => f (x * y) := fun k a y => by
  simp only [← mul_assoc, h a _]

theorem Word.level (V : Word p) {f : _ → ℝ} (h : chamber p ≤ periods f) : chamber p ≤ periods fun x => ∑ i, f (x * V.g i) := fun k a x => by
  simpa [← mul_assoc, h (inv_mem a) _] using V.keeps (preservesCorners_conj a) (periods_left h x)

def Word.mul (V W : Word p) : Word p where
  ι := V.ι × W.ι
  g i := V.g i.1 * W.g i.2
  keeps a h := by simp only [Fintype.sum_prod_type, map_mul, W.keeps a (periods_left h _), V.keeps a (W.level h)]
  inj h e := W.inj h (V.inj (W.level h) (by simpa only [Fintype.sum_prod_type, mul_assoc] using e))

theorem exists_reflection (s) : ∃ V : Word p, ∀ i, V.g i ∈ wall p s ∧ V.g i ∉ chamber p := by
  classical
  let Q := wall p s ⧸ (chamber p).subgroupOf _
  have eq (x y : wall p s) : (x : Q) = y ↔ x.1⁻¹ * y ∈ chamber p := QuotientGroup.eq
  have out {f : _ → ℝ} (h : chamber p ≤ periods f) (x : wall p s) : f (x : Q).out = f x := by simpa using h ((eq x (x : Q).out).1 (Quotient.out_eq _).symm) x
  have perm {f : _ → ℝ} (h : chamber p ≤ periods f) (β : wall p s → wall p s) (inj : ∀ x y, (β x).1⁻¹ * β y ∈ chamber p → x.1⁻¹ * y ∈ chamber p) :
      ∑ q : Q, f (β q.out) = ∑ q : Q, f q.out := Fintype.sum_bijective (fun q : Q => (β q.out : Q))
    (Function.Injective.bijective_of_finite fun q r e => q.out_eq.symm.trans (((eq ..).2 (inj _ _ ((eq ..).1 e))).trans r.out_eq)) _ _ fun _ => (out h _).symm
  have sum {f : _ → ℝ} (h : chamber p ≤ periods f) : ∑ q : {q : Q // q ≠ (1 : wall p s)}, f q.1.out = ∑ q : Q, f q.out - f 1 := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ ((1 : wall p s) : Q), out h]; simp; congr!
  refine ⟨⟨{q : Q // q ≠ (1 : wall p s)}, (·.1.out), fun {α f} a h => ?_, fun {f} h e x => ?_⟩, fun q => ⟨q.1.out.2, fun z => q.2 <|
    q.1.out_eq.symm.trans ((eq ..).2 (by simpa using z))⟩⟩
  · have c (g) : α g ∈ chamber p ↔ g ∈ chamber p := by simp only [mem_chamber, a _ _]
    rw [sum h, sum (f := fun g => f (α g)) fun k z x => by simp only [map_mul, h ((c _).2 z) _], map_one,
      perm h (fun g => ⟨α g, by simpa only [mem_wall, a _ _] using g.2⟩) fun x y z => (c _).1 (by simpa)]
  replace e (x) : ∑ q : Q, f (x * q.out) = f x := by simpa [sub_eq_zero] using (sum (periods_left h x)).symm.trans (e x)
  have c (g : wall p s) : f (x * g) = f x := by
    rw [← e x, ← e, ← perm (periods_left h x) (g * ·) (by simp [mul_assoc])]; simp only [mul_assoc, Subgroup.coe_mul]
  obtain ⟨g, a, b⟩ := exists_wallChamber (p := p) s
  have : Nontrivial Q := ⟨_, _, (eq 1 ⟨g, a⟩).not.2 (by simpa)⟩
  exact eq_zero_of_mul_eq_self_left (b := (Fintype.card Q : ℝ)) (mod_cast Fintype.one_lt_card.ne') (by simpa [c] using e x)

variable (p) in
theorem exists_coxeter : ∃ V : Word p, ∀ i, Dominant (V.g i).1 := by
  have := two_le_m
  have k (s) (le : s ≤ m + 1) : ∃ V : Word p, ∀ i, Box (lat s) ((V.g i).1 · (.last m)) ∧ ¬Box (lat (s - 1)) ((V.g i).1 · (.last m)) ∧
      ∀ j ≠ Fin.last m, Box (lat (if s ≤ m then -1 else 0)) ((V.g i).1 · j) := by
    induction s with
    | zero =>
      refine ⟨⟨Unit, 1, by simp, by simp⟩, fun _ => ⟨fun i => le_pow (Keeps.one (u := lat 0) i _) (by have := lat_eq 0 (.last m); rw [Nat.cast_zero]; omega), fun h => ?_,
        fun j z i => le_pow (Keeps.one (u := lat (-1)) i j) ?_⟩⟩
      · exact (h (.last m)).not_gt ((zpow_lt_one_of_neg₀ one_lt_p (by have := lat_eq ((0 : ℕ) - 1) (.last m); rw [Fin.val_last] at this; omega)).trans_eq (by simp))
      · have := lat_eq (-1) j; have := Fin.val_lt_last z; simp; omega
    | succ s k =>
      obtain ⟨⟨V, h⟩, W, k⟩ := And.intro (exists_reflection (p := p) ⟨s, le⟩) (k (by omega))
      refine ⟨V.mul W, fun (i, l) => ?_⟩
      obtain ⟨⟨w, z⟩, a, b, c⟩ := And.intro (h i) (k l)
      have K := keeps_of_wall w
      simp only [Nat.cast_succ, add_sub_cancel_right, show s ≤ m by omega, ite_true] at K c ⊢
      have mono {s t} (l : s ≤ t) (i) : lat s i ≤ lat t i := by have := lat_eq s i; have := lat_eq t i; omega
      refine ⟨(K (s + 1) (by omega)).box fun i => le_pow (a i) (mono (by omega) i), fun y => z (mem_chamber.2 fun j => ?_),
        fun j e => (K _ (by omega)).box fun i => le_pow (c j e i) (mono (by omega) i)⟩
      obtain e | rfl := ne_or_eq j ⟨s, le⟩
      · exact mem_wall.1 w j e
      refine (K (s - 1) (by omega)).moves (v := lat s) (mono (by omega)) (fun i => show _ ≤ lat _ i + 1 from ?_) (fun i j => ?_) a b y <;>
        have := lat_eq s i <;> have := lat_eq (s - 1) i
      · omega
      · have := lat_eq s j; have := lat_eq (s - 1) j; omega
  refine (k _ le_rfl).imp fun V h i => ?_
  obtain ⟨a, b, c⟩ := h i
  generalize (V.g i).1 = g at *
  obtain ⟨l, b⟩ := not_forall.1 b
  obtain rfl : l = .last m := Fin.ext <| by
    have := mt (le_pow (a l)) b; have := lat_eq (m + 1 : ℕ) l; have := lat_eq ((m + 1 : ℕ) - 1) l; rw [Fin.val_last]; omega
  have e := lat_eq ((m + 1 : ℕ) - 1) (.last m)
  have lt (i) {j} (z : j ≠ .last m) := (le_pow (c j z i) (by have := lat_eq (if m + 1 ≤ m then -1 else 0) i; omega)).trans_lt (not_le.1 b)
  refine ⟨fun i j => ?_, lt⟩
  obtain z | rfl := ne_or_eq j (.last m)
  · exact (lt i z).le
  rw [Padic.norm_le_pow_iff_norm_lt_pow_add_one, not_lt] at b
  exact (le_pow (a i) (by have := lat_eq (m + 1 : ℕ) i; omega)).trans b

end SteinbergForms.Definite.Traces
