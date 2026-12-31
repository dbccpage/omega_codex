import Gln.Reciprocity.FontaineMazur.Local.Lattice.RealDigitAction
import Gln.Reciprocity.FontaineMazur.Local.Infinity.SharpBoxes

noncomputable section

open Real FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale FontaineMazurTheory.Traces FontaineMazurTheory.Local.Lattice

namespace FontaineMazurTheory.Local.Infinity

def mulDigits {M : ℕ} (c : ℂ) (w : RealDigits M) : RealDigits M := realDigits M (c * realLift w)

variable {I ι κ : Type} {S : Scale I} {Ω : I → Type} {M : I → ℕ} [∀ i, NeZero (M i)] {a b : I → ℂ}

variable (S a) in
def IsMild : Prop := Mild S fun i => ‖a i‖

theorem isMild_of_le {C : ℝ} (h : ∀ i, ‖a i‖ ≤ C) : IsMild S a := (mild_const C).mono h

theorem isMild_const (c : ℂ) : IsMild S fun _ => c := mild_const _

theorem IsMild.add (h : IsMild S a) (k : IsMild S b) : IsMild S fun i => a i + b i := (Mild.add h k).mono fun _ => norm_add_le ..

theorem IsMild.sub (h : IsMild S a) (k : IsMild S b) : IsMild S fun i => a i - b i := (Mild.add h k).mono fun _ => norm_sub_le ..

theorem IsMild.mul (h : IsMild S a) (k : IsMild S b) : IsMild S fun i => a i * b i := (Mild.mul h k).mono fun _ => norm_mul_le ..

theorem IsMild.pow (h : IsMild S a) (n : ℕ) : IsMild S fun i => a i ^ n := by
  induction n with
  | zero => exact isMild_const _
  | succ n ih => exact ih.mul h

theorem isMild_sum (s : Finset ι) {c : ι → I → ℂ} (h : ∀ j, IsMild S (c j)) : IsMild S fun i => ∑ j ∈ s, c j i :=
  (mild_sum s h).mono fun _ => norm_sum_le ..

section Spells

variable {w w' : ∀ i, Ω i → RealDigits (M i)} {z z' : ∀ i, Ω i → ℂ}

variable (S w z) in
structure Spells : Prop where
  null : Null S M fun i x => realLift (w i x) - z i x

omit [∀ i, NeZero (M i)] in
variable (w) in
theorem spells : Spells S w fun i x => realLift (w i x) := ⟨(mild_const 0).null (by simp)⟩

theorem Spells.add (h : Spells S w z) (k : Spells S w' z') : Spells S (fun i x => w i x + w' i x) fun i x => z i x + z' i x :=
  ⟨((null_realLift_add w w').add (h.1.add k.1)).of_eq fun _ _ => by ring⟩

theorem Spells.mul (h : Spells S w z) (m : IsMild S a) : Spells S (fun i x => mulDigits (a i) (w i x)) fun i x => a i * z i x :=
  ⟨(((Mild.mul m (mild_const 2)).null_realLift (M := M) (f := fun i x => a i * realLift (w i x))
    fun _ _ => by grw [norm_mul, norm_realLift_le]).add (h.1.mul m)).of_eq fun _ _ => by rw [mulDigits]; ring⟩

theorem spells_sum (s : Finset ι) {w : ι → ∀ i, Ω i → RealDigits (M i)} {z : ι → ∀ i, Ω i → ℂ} (h : ∀ j, Spells S (w j) (z j)) :
    Spells S (fun i x => ∑ j ∈ s, w j i x) fun i x => ∑ j ∈ s, z j i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using spells (S := S) (Ω := Ω) (M := M) fun _ _ => 0
  | cons j s _ ih => simpa only [Finset.sum_cons] using (h j).add ih

theorem Spells.close (h : Spells S w z) (k : Spells S w' z') (eq : ∀ i x, z i x = z' i x) : S.Close w w' :=
  ⟨by simpa only [eq, sub_sub_sub_cancel_right, realDigits_sub] using (h.1.sub k.1).smallRange_realDigits⟩

end Spells

theorem IsMild.isAlmostHom (m : IsMild S a) : S.IsAlmostHom fun i => mulDigits (M := M i) (a i) :=
  ⟨(((spells _).add (spells _)).mul m).close (((spells _).mul m).add ((spells _).mul m)) fun _ _ => mul_add ..⟩

variable {P : I → Points} {β : ∀ i, (P i).Pairing} (E : Elements S β)

def times (a : I → ℂ) : (E.El fun i => RealDigits (M i)) →+ E.El fun i => RealDigits (M i) := E.inducedElementHom fun i => mulDigits (a i)

variable [Fintype ι] [Fintype κ]

def comb (c : I → ι → ℂ) (x : ι → E.El fun i => RealDigits (M i)) := ∑ j, times E (fun i => c i j) (x j)

variable [S.Moderate fun i => ZMod (M i)]

instance : E.IsDefHom (times (M := M) E a) := by unfold times; infer_instance

variable [∀ i, (β i).IsLocal] (x : E.El fun i => RealDigits (M i))

@[simp] theorem zero_times : times E (fun _ => 0) x = 0 := by unfold times mulDigits; simp

@[simp] theorem one_times : times E (fun _ => 1) x = x := by unfold times mulDigits; simp

theorem times_times (h : IsMild S a) (k : IsMild S b) : times E a (times E b x) = times E (fun i => a i * b i) x := by
  rw [times, times, E.inducedElementHom_comp h.isAlmostHom k.isAlmostHom, E.almostHomMap_congr_of_close (h.isAlmostHom.comp k.isAlmostHom)
    ((((spells _).mul k).mul h).close ((spells fun _ w => w).mul (h.mul k)) fun _ _ => (mul_assoc ..).symm)]; rfl

theorem add_times (h : IsMild S a) (k : IsMild S b) : times E (fun i => a i + b i) x = times E a x + times E b x := by
  rw [times, E.almostHomMap_congr_of_close (h.add k).isAlmostHom (((spells fun _ w => w).mul (h.add k)).close
    (((spells fun _ w => w).mul h).add ((spells fun _ w => w).mul k)) fun _ _ => add_mul ..)]
  exact E.almostHomMap_add h.isAlmostHom k.isAlmostHom x

omit [Fintype ι] in
theorem sum_times (s : Finset ι) {c : ι → I → ℂ} (h : ∀ j, IsMild S (c j)) :
    times E (fun i => ∑ j ∈ s, c j i) x = ∑ j ∈ s, times E (c j) x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s _ ih => simp only [Finset.sum_cons, add_times E x (h j) (isMild_sum s h), ih]

theorem times_congr (h : IsMild S a) (k : IsMild S b) (near : Mild S fun i => M i * ‖a i - b i‖) : times E a x = times E b x := by
  have zero : times (M := M) E (fun i => a i - b i) = 0 := E.almostHomMap_eq_zero_of_fewValues <|
    ((near.mul (mild_const 2)).null fun _ _ => by grw [norm_mul, norm_realLift_le, mul_assoc]).smallRange_realDigits
  simpa [zero] using add_times E x (h.sub k) k

variable {c : I → ι → ℂ} (y : ι → E.El fun i => RealDigits (M i))

omit [S.Moderate fun i => ZMod (M i)] [∀ i, (β i).IsLocal] in
@[simp] theorem comb_zero : comb (M := M) E c (fun _ => 0) = 0 := by simp [comb]

theorem times_comb (h : IsMild S a) (k : ∀ j, IsMild S (c · j)) : times E a (comb E c y) = comb E (fun i j => a i * c i j) y := by
  simp only [comb, map_sum, times_times E _ h (k _)]

theorem comb_comb {d : I → κ → ℂ} {c : I → κ → ι → ℂ} (h : ∀ n, IsMild S (d · n)) (k : ∀ n j, IsMild S (c · n j)) :
    (comb E d fun n => comb E (c · n) y) = comb E (fun i j => ∑ n, d i n * c i n j) y := by
  simp only [comb, map_sum, times_times E _ (h _) (k _ _), sum_times E _ _ fun n => (h n).mul (k n _)]
  exact Finset.sum_comm

theorem comb_single [DecidableEq ι] (n : ι) (a : I → ℂ) : comb E (fun i j => if n = j then a i else 0) y = times E a (y n) := by
  rw [comb, Fintype.sum_eq_single n fun j h => by simp [h.symm]]; simp

variable {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Finite (V i)] [S.Moderate V] (f : ι → ∀ i, V i →+ RealDigits (M i))

theorem almostHomMap_sum_mulDigits (h : ∀ j, IsMild S (c · j)) (z : E.El V) :
    E.inducedElementHom (fun i v => ∑ j, mulDigits (c i j) (f j i v)) z = comb E c fun j => E.map (f j) z :=
  (E.almostHomMap_sum _ (fun j => (h j).isAlmostHom.comp (isAlmostHom (f j))) z).trans <|
    Finset.sum_congr rfl fun j _ => (E.almostHomMap_map (h j).isAlmostHom (f j) z).symm

variable (P) in
theorem exists_solutions [BoundedPrimes V] [BoundedPrimes fun i => ZMod (M i)] {c : I → κ → ι → ℂ} (h : ∀ n j, IsMild S (c · n j)) :
    ∃ ξ : ∀ i, (P i).Point (V i), S.IsSharp ξ ∧ ∀ {β : ∀ i, (P i).Pairing} [∀ i, (β i).IsLocal] (E : Elements S β) z,
      z ∈ E.group ξ ↔ ∀ n, (comb E (c · n) fun j => E.map (f j) z) = 0 := by
  have hom : S.IsAlmostHom fun i v n => ∑ j, mulDigits (c i n j) (f j i v) :=
    isAlmostHom_pi fun n => isAlmostHom_sum _ fun j _ => (h n j).isAlmostHom.comp (isAlmostHom (f j))
  have r := hom.isApprox_ker.represents (P := P)
  refine ⟨_, r.isSharp, fun E z => ?_⟩
  have e n : (comb E (c · n) fun j => E.map (f j) z) = E.proj n (E.inducedElementHom (fun i v n => ∑ j, mulDigits (c i n j) (f j i v)) z) := by
    rw [← almostHomMap_sum_mulDigits E f (h n), Elements.proj, E.map_almostHomMap hom]; rfl
  simp only [r.group_ker E hom, AddMonoidHom.mem_ker, e]
  exact ⟨by simp +contextual, fun k => E.tuple_ext (by simpa using k)⟩

theorem entry_leftMap {τ : Type} [Fintype τ] {c : I → Matrix κ ι ℂ} (h : MildEntries S c)
    (z : E.El fun i => Matrix ι τ (RealDigits (M i))) (n : κ) (t : τ) :
    E.map (fun _ => Matrix.entryAddMonoidHom _ n t) (leftMap E c z) =
      comb E (c · n) fun j => E.map (fun _ => Matrix.entryAddMonoidHom _ j t) z := by
  rw [← almostHomMap_sum_mulDigits E _ (h n), leftMap, E.map_almostHomMap h.isAlmostHom]
  refine DFunLike.congr_fun (E.almostHomMap_congr_of_close ((isAlmostHom _).comp h.isAlmostHom) ?_) z
  exact Spells.close ⟨(readsReal fun _ m => m).leftAct h n t⟩ (spells_sum _ fun j => (spells _).mul (h n j)) fun _ _ => rfl

theorem le_rank_times [BoundedPrimes fun i => ZMod (M i)] {d p : I → ℕ} (eq : ∀ i, M i = d i * p i) :
    (E.value fun i => log (p i)) ≤ E.rank (times (M := M) E fun i => (d i : ℂ)⁻¹) := by
  rw [times, (isMild_of_le (C := 1) fun i => by simpa using Nat.cast_inv_le_one (α := ℝ) (d i)).isAlmostHom.rank_almostHomMap]
  refine E.value_mono fun i => log_natCast_mono ?_
  have pos : 0 < d i := Nat.pos_of_mul_pos_right (eq i ▸ NeZero.pos (M i))
  have key (j : Fin (p i)) : (mulDigits (M := M i) (d i : ℂ)⁻¹ (((d i * j : ℕ) : ZMod (M i)), 0)).1.val = j := by
    have lt : d i * j < M i := by rw [eq]; gcongr; exact j.2
    have := precision_pos (M i)
    have e : (M i : ℝ) * ((d i : ℂ)⁻¹ * realLift (M := M i) (((d i * j : ℕ) : ZMod (M i)), 0)).re = (j : ℕ) := by
      rw [realLift, ZMod.val_cast_of_lt lt]; simp; field_simp
    simp only [mulDigits, realDigits, e, Int.floor_natCast, Int.cast_natCast]
    exact ZMod.val_cast_of_lt ((Nat.le_mul_of_pos_left _ pos).trans_lt lt)
  exact (Nat.card_fin _).ge.trans <| Nat.card_le_card_of_injective
    (fun j : Fin (p i) => Set.rangeFactorization (mulDigits (M := M i) (d i : ℂ)⁻¹) (((d i * j : ℕ) : ZMod (M i)), 0))
    fun j l e => Fin.ext ((key j).symm.trans ((congrArg (·.1.1.val) e).trans (key l)))

end FontaineMazurTheory.Local.Infinity
