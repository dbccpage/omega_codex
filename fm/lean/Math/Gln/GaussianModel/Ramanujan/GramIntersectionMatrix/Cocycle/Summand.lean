import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Cocycle.ChernClasses
import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Cocycle.SimpleZeros
import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.ChernClassesOfPair

noncomputable section
namespace RamanujanBound.Gram.Cocycle
open Matrix Tube Variety Placing Chern PowerSeries Function
variable {k Φ : Type} [Field k] {m r r' : ℕ} {I J : Finset (Fin (m + 1))} {R : Subalgebra k (Φ → k)} {G H : Φ → GL (Fin (m + 1)) k}
  {M N : Matrix (Fin (m + 1)) (Fin (m + 1)) k}

namespace Reg
theorem inv (h : Reg R G) : Reg R fun w => (G w)⁻¹ := ⟨h.2, h.1⟩
theorem dual (h : Reg R G) : Reg R fun w => dualGL (G w) := ⟨fun i j => h.2 j i, fun i j => h.1 j i⟩
theorem pow [IsFrobenius k r] (h : Reg R G) : Reg R fun w => frobeniusGL r (G w) := ⟨fun i j => R.pow_mem (h.1 i j) r, fun i j => R.pow_mem (h.2 i j) r⟩
theorem mul (h : Reg R G) (h' : Reg R H) : Reg R fun w => G w * H w :=
  have key {G H : Φ → GL (Fin (m + 1)) k} (h : Reg R G) (h' : Reg R H) (i j) : (fun w => ∑ l, (G w).1 i l * (H w).1 l j) ∈ R :=
    Placing.sum_mem fun l => R.mul_mem (h.1 i l) (h'.1 l j)
  ⟨key h h', key h'.inv h.inv⟩
end Reg

variable (I M) in
abbrev block : Matrix I I k := M.submatrix (↑) (↑)

theorem block_mul (h : Keeps I N) : block I (M * N) = block I M * block I N := Matrix.ext fun _ j => mul_keeps h _ j.2
theorem block_compl (h : Keeps I M) : block Iᶜ (M * N) = block Iᶜ M * block Iᶜ N := transpose_injective <| by
  simpa only [transpose_mul, transpose_submatrix] using block_mul (I := Iᶜ) (M := Nᵀ) (N := Mᵀ) fun i a j b => h j (by simpa using b) i (by simpa using a)

theorem row_zero (zero : 0 ∉ I) (h : Keeps I M) {j} (z : ∀ l ∉ insert 0 I, N l j = 0) : (M * N) 0 j = M 0 0 * N 0 j :=
  mul_apply.trans <| Fintype.sum_eq_single (0 : Fin _) fun l n => by by_cases m : l ∈ I <;> simp [h 0 zero l, z l, m, n]

variable (G) in
abbrev cob (w w' : Φ) : Matrix (Fin (m + 1)) (Fin (m + 1)) k := ((G w)⁻¹ * G w').1

theorem cob_dual (w w' i j) : cob (fun w => dualGL (G w)) w' w j i = cob G w w' i j := by rw [cob, ← map_inv, ← map_mul]; rfl

variable {W : Variety k} {U : W.Placing R}

variable (U I G) in
structure IsFlag : Prop where
  reg : Reg R G
  zero : 0 ∉ I
  small {w w'} : U.pt w = U.pt w' → Keeps I (cob G w w')
  large {w w'} : U.pt w = U.pt w' → Keeps (insert 0 I) (cob G w w')

theorem IsFlag.dual (h : IsFlag I G U) : IsFlag (insert 0 I)ᶜ (fun w => dualGL (G w)) U :=
  ⟨h.reg.dual, by simp, fun e => by have := keeps_dual.2 (h.large e); rwa [map_mul] at this,
    fun e => by have := keeps_dual.2 (h.small e); rwa [map_mul, ← insert_compl h.zero] at this⟩

variable (I G H) in
abbrev homs (w w' : Φ) : Matrix I I k := cob G w' w 0 0 • block I (cob H w w')

theorem isVector_turn [IsFrobenius k r] [IsFrobenius k r'] (φ : Φ → Frame k r r' I) (h : IsFlag I (fun w => (φ w).B) U) :
    U.IsVector (homs I (fun w => (φ w).B) fun w => frobeniusGL r (frobeniusGL r' (φ w).B)) 0 fun w j => (turn (φ w)).1 0 j := by
  refine ⟨fun j => (h.reg.inv.mul h.reg.pow.pow).1 0 j, fun {w w'} e => funext fun j => ?_⟩
  have : turn (φ w') = (φ w').B⁻¹ * (φ w).B * turn (φ w) * frobeniusGL r (frobeniusGL r' ((φ w).B⁻¹ * (φ w').B)) := by simp [turn, mul_assoc]
  rw [this, Units.val_mul, mul_keeps (keeps_pow (keeps_pow (h.small e))) 0 j.2, AddChar.map_zero_eq_one, one_smul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Units.val_mul, row_zero h.zero (h.small e.symm) fun _ n => turn_corner _ n l.2, map_mul, map_mul, mul_assoc, mul_left_comm]
  rfl

variable [W.Projective]

instance : Algebra ℚ (BundleGrothendieckRing W) := ((algebraMap ℂ _).comp (algebraMap ℚ ℂ)).toAlgebra

theorem series_eq_fall {B : Type*} [CommRing B] [Algebra ℚ B] {q : ℚ} (hq : 1 < q) {u v : B} {P : B⟦X⟧} (one : constantCoeff P = 1)
    (h : rescale (algebraMap ℚ B q) P * (1 - C v * X) = P * (1 - C u * X)) (n : ℕ) : coeff n P = fall q u v n := by
  induction n with
  | zero => simpa [fall]
  | succ n ih =>
    have := congr(coeff (n + 1) $h)
    simp only [mul_sub, mul_one, ← mul_assoc, map_sub, coeff_succ_mul_X, coeff_mul_C, coeff_rescale] at this
    rw [fall, ← ih, eq_inv_smul_iff₀ (one_sub_ne n hq)]
    simp only [Algebra.smul_def, map_sub, map_pow, map_one]
    linear_combination -this

variable {p : ℕ} [CharP k p] [Fact p.Prime] [(plain W).Smooth] {c : (BundleGrothendieckRing W)⟦X⟧} {u v : BundleGrothendieckRing W}

variable (U G v) in
def HasLine : Prop := U.HasChern (char fun w w' => cob G w' w 0 0) (1 + C v * X)

theorem change_block (h : U.HasChern (fun w w' => block I (cob G w w')) c) (g : Reg R G) (g' : Reg R H)
    (mul : ∀ {M N : Matrix _ _ k}, Keeps J M → Keeps J N → block I (M * N) = block I M * block I N) (keeps : ∀ w, Keeps J ((G w)⁻¹ * H w).1)
    (same : ∀ {w w'}, U.pt w = U.pt w' → Keeps J (cob G w w')) : U.HasChern (fun w w' => block I (cob H w w')) c := by
  refine h.conj rfl (fun w => block I ((G w)⁻¹ * H w).1) (fun i j => (g.inv.mul g').1 i j)
    (fun w => ⟨_, (mul (keeps w).inv (keeps w)).symm.trans (by rw [Units.inv_mul]; exact submatrix_one _ Subtype.val_injective)⟩) fun w w' e => ?_
  rw [← mul (same e) (keeps w'), ← mul (keeps w) (keeps_of_mul (keeps w).inv (same e) (keeps w').inv (by group))]
  simp only [← Units.val_mul, mul_assoc, mul_inv_cancel_left]

variable [W.Integral] [IsAlgClosed k] [U.Covers]

theorem IsFlag.split (h : IsFlag I G U) : ∃ s t c, U.HasChern (fun w w' => block I (cob G w w')) s ∧ HasLine (fun w => dualGL (G w)) U t ∧
    U.HasChern (fun w w' => block (insert 0 I)ᶜ (cob G w w')) c ∧ s * (1 + C t * X) * c = 1 := by
  have all : U.HasChern (cob G) 1 := HasChern.one.conj rfl (fun w => (G w).1) h.reg.1 (fun w => ⟨_, (G w).inv_mul⟩) fun _ _ _ => by simp [cob, -coe_units_inv]
  obtain ⟨a, c, ha, hc, e⟩ := all.split (α := ↥(insert 0 I)) (β := ↥(insert 0 I)ᶜ) (↑) (↑)
    ⟨.sumElim Subtype.val_injective Subtype.val_injective fun i j e => Finset.mem_compl.1 j.2 (e ▸ i.2), fun i => by simp [-Finset.mem_insert, -Finset.compl_insert, em]⟩
    fun e i j => h.large e i (Finset.mem_compl.1 i.2) j j.2
  obtain ⟨s, l, hs, hl, rfl⟩ := ha.split (fun i : I => ⟨i, by simp⟩) (fun _ : Unit => ⟨0, by simp⟩)
    ⟨.sumElim (fun _ _ => by simp) (injective_of_subsingleton _) fun i _ e => h.zero (Subtype.mk.inj e ▸ i.2), by simp +contextual [Surjective]⟩
    fun e _ j => h.small e 0 h.zero j j.2
  have hl := hl.congr (ρ' := char fun w w' => cob (fun w => dualGL (G w)) w' w 0 0) fun _ _ _ =>
    Matrix.ext fun _ _ => (cob_dual ..).symm
  obtain ⟨t, rfl⟩ := hl.eq_line
  exact ⟨s, t, c, hs, hl, hc, e⟩

theorem IsFlag.exists_line (h : IsFlag I G U) : ∃ v, HasLine G U v := let ⟨_, t, _, _, l, _⟩ := h.dual.split; ⟨t, l⟩

theorem IsFlag.eq_neg (h : IsFlag I G U) (l : HasLine G U v) (l' : HasLine (fun w => dualGL (G w)) U u) : u = -v := by
  obtain ⟨c, hc, e⟩ := HasChern.smul l' l
  obtain rfl := HasChern.one.unique <| hc.congr fun w w' e => Matrix.ext fun _ _ => by
    have := row_zero h.zero (h.small e.symm) fun l n => h.large e l n 0 (by simp)
    simp only [← Units.val_mul, mul_assoc, mul_inv_cancel_left, inv_mul_cancel] at this
    rw [← cob_dual w w', Units.val_one, one_apply_eq] at this
    exact this.symm
  simpa [Finset.sum_range_succ, eq_neg_iff_add_eq_zero, add_comm] using e.symm

theorem IsFlag.line_dual (h : IsFlag I G U) (l : HasLine G U v) : HasLine (fun w => dualGL (G w)) U (-v) :=
  let ⟨_, _, _, _, l', _⟩ := h.split; h.eq_neg l l' ▸ l'

variable {q : ℚ}

theorem HasLine.homs (l : HasLine G U v) (h : U.HasChern (fun w w' => block I (cob H w w')) c) {x y} (e : ∀ i, coeff i c = fall q x y i) :
    ∃ c, U.HasChern (homs I G H) c ∧ coeff I.card c = twist q x y v I.card := by
  simpa only [Fintype.card_coe, e, twist_eq_sum] using h.smul l

omit [U.Covers] in
theorem block_pow [IsFrobenius k r] (h : U.HasChern (fun w w' => block I (cob G w w')) c) (hr : ∃ n, r = p ^ n) :
    U.HasChern (fun w w' => block I (cob (fun w => frobeniusGL r (G w)) w w')) (rescale (r : BundleGrothendieckRing W) c) :=
  (h.frobenius hr).congr fun w w' _ => congr(block I ($((frobeniusGL r).map_mul (G w)⁻¹ (G w'))).1)

theorem half [IsFrobenius k r] [IsFrobenius k r'] (hq : r * r' = q) (one : 1 < q) (hr : ∃ n, r = p ^ n) (hr' : ∃ n, r' = p ^ n) (φ : Φ → Frame k r r' I)
    (a : IsFlag I (fun w => (φ w).A) U) (b : IsFlag I (fun w => (φ w).B) U) (hv : HasLine (fun w => (φ w).A) U v) (hu : HasLine (fun w => (φ w).B) U u) :
    fall q u ((r : ℚ) • v) (I.card + 1) = 0 ∧
    (∃ c, U.HasChern (homs I (fun w => (φ w).A) fun w => (φ w).A) c ∧ coeff I.card c = twist q ((r' : ℚ) • u) ((r' : ℚ) • (r : ℚ) • v) v I.card) ∧
    ∃ c, U.HasChern (homs I (fun w => (φ w).B) fun w => frobeniusGL r (frobeniusGL r' (φ w).B)) c ∧ coeff I.card c = twist q (q • u) (q • (r : ℚ) • v) u I.card := by
  obtain ⟨s', _, c', hs', l', hc', e'⟩ := a.split
  obtain ⟨s, _, c, hs, l, hc, e⟩ := b.split
  obtain rfl := a.eq_neg hv l'
  obtain rfl := b.eq_neg hu l
  obtain rfl := (change_block hs' a.reg b.reg.pow (fun _ => block_mul) (fun w => keeps_low (φ w)) a.small).unique (block_pow hs hr')
  obtain rfl := (change_block hc b.reg a.reg.pow (fun h _ => block_compl h) (fun w => keeps_up (φ w)) b.large).unique (block_pow hc' hr)
  have both : rescale (r : BundleGrothendieckRing W) (rescale (r' : BundleGrothendieckRing W) s) = rescale (algebraMap ℚ _ q) s := by simp [rescale_rescale, ← hq, mul_comm]
  have key := series_eq_fall (u := u) (v := (r : ℚ) • v) one hs.const <| by
    have := congr(rescale (r : BundleGrothendieckRing W) $e')
    have z : rescale (r : BundleGrothendieckRing W) (C v) = C v := by ext (_ | n) <;> simp
    simp only [map_mul, map_add, map_one, map_neg, both, z, rescale_X, Algebra.smul_def, map_natCast] at this e ⊢
    linear_combination s * (1 - C u * X) * this - rescale (algebraMap ℚ _ q) s * (1 - r * C v * X) * e
  refine ⟨key _ ▸ hs.coeff_eq_zero (by simp), hv.homs hs' fun i => ?_, hu.homs (block_pow (block_pow hs hr') hr) fun i => ?_⟩
  · rw [fall_smul, coeff_rescale, key, Algebra.smul_def (_ ^ _), map_pow, map_natCast]
  · rw [both, fall_smul, coeff_rescale, key, Algebra.smul_def (_ ^ _), map_pow]
end RamanujanBound.Gram.Cocycle
