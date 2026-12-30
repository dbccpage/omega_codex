import Gln.GaussianModel.SteinbergForms.Theta.ManySolutions.FarProblems
import Gln.GaussianModel.SteinbergForms.Theta.ManySolutions.Primes
import Gln.GaussianModel.SteinbergForms.Legs.Congruences.Defs

noncomputable section
namespace SteinbergForms.Theta.Many
open Abelian NumberField Matrix Finset Module
open scoped Classical NNReal ComplexConjugate

variable [Datum] (P : QPlace) {x y : QMats} {a b : ℝ≥0}

abbrev matsC := matsOf fun w => (embeddingQbar w).comp (IsCMField.complexConj M : M →+* M)

def both : D →ₗ[ℚ] Ix ⊕ Ix → Qbar := (AddMonoidHom.mk' (fun d => Sum.elim (fun k : Ix => matsQ d k.1.1 k.2 k.1.2) fun k : Ix => matsC d k.1.1 k.2 k.1.2)
  fun _ _ => by ext (_ | _) <;> simp).toRatLinearMap

theorem isUnit_both (b : Basis (Ix ⊕ Ix) ℚ D) : IsUnit (Matrix.of fun i => both (b i)) := by
  refine mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero (mulVecLin _)).2 fun c h => ?_)
  have e : (dotProductBilin ℚ ℚ).flip c ∘ₗ both = 0 := b.ext (congrFun h)
  have all (z : Mats) : ∑ k : Ix, z k.1.1 k.2 k.1.2 * toC (c (.inl k)) + ∑ k : Ix, conj (z k.1.1 k.2 k.1.2) * toC (c (.inr k)) = 0 :=
    (dense_mats D).induction_on z (isClosed_eq (by fun_prop) (by fun_prop)) fun d => by
      simpa [both, dotProduct, matsOf_apply, mats_apply, ← toComplex_embeddingQbar, toComplex_complexConj] using congr(toC ($e d))
  have each (k : Ix) (u : ℂ) : u * toC (c (.inl k)) + conj u * toC (c (.inr k)) = 0 := by
    simpa [apply_ite conj] using all fun w => .of fun i j => if ((w, j), i) = k then u else 0
  ext (k | k) <;> refine toC.injective ?_ <;> have a := each k 1 <;> have b := each k .I <;> simp only [Complex.conj_I, map_one, Pi.zero_apply, map_zero] at a b ⊢ <;>
    grind [Complex.I_ne_zero]

def EntriesLe (x : QMats) (a : ℝ≥0) : Prop := ∀ w i j, P.v (x w i j) ≤ a

def padics : Subring QMats := ⨅ w, (padic P).matrix.comap (Pi.evalRingHom _ w)

variable {P}

theorem mem_padics : x ∈ padics P ↔ ∀ w i j, x w i j ∈ padic P := Subring.mem_iInf
theorem le_of_padics (h : x ∈ padics P) : EntriesLe P x 1 := fun _ _ _ => v_le_of_padic (mem_padics.1 h _ _ _)
theorem EntriesLe.mono (h : EntriesLe P x a) (l : a ≤ b) : EntriesLe P x b := fun _ _ _ => (h ..).trans l
theorem EntriesLe.add (h : EntriesLe P x a) (k : EntriesLe P y a) : EntriesLe P (x + y) a := fun _ _ _ => P.v.map_add_le (h ..) (k ..)
theorem EntriesLe.mul (h : EntriesLe P x a) (k : EntriesLe P y b) : EntriesLe P (x * y) (a * b) := fun w i j => P.v.map_sum_le (s := univ) fun l _ => (map_mul ..).trans_le (mul_le_mul' (h w i l) (k w l j))
theorem EntriesLe.left (h : EntriesLe P x 1) (k : EntriesLe P y a) : EntriesLe P (x * y) a := one_mul a ▸ h.mul k
theorem EntriesLe.right (h : EntriesLe P x a) (k : EntriesLe P y 1) : EntriesLe P (x * y) a := mul_one a ▸ h.mul k

theorem le_smul_iff : EntriesLe P (P.p • x) (P.v P.p * a) ↔ EntriesLe P x a := by
  simp only [EntriesLe, Pi.smul_apply, Matrix.smul_apply]; simp only [nsmul_eq_mul, map_mul, mul_le_mul_iff_right₀ (v_p_pos P)]

theorem le_smul_one : EntriesLe P (P.p • x) (P.v P.p) ↔ EntriesLe P x 1 := by rw [← le_smul_iff (a := 1), mul_one]

variable (P) in
structure Fills (T : Submodule ℤ D) : Prop where
  mem {d} : d ∈ T → matsQ d ∈ padics P ∧ matsC d ∈ padics P
  tame {d} : EntriesLe P (matsQ d) 1 → EntriesLe P (matsC d) 1 → ∃ k : ℕ, k.Coprime P.p ∧ k • d ∈ T
  dense {x ε} : x ∈ padics P → 0 < ε → ∃ d ∈ T, EntriesLe P (matsQ d - x) ε ∧ EntriesLe P (matsC d) ε

theorem coprime_den {r : ℚ} (h : P.v r ≤ 1) : r.den.Coprime P.p := (P.prime.coprime_iff_not_dvd.2 fun d => P.prime.ne_one <|
  Nat.eq_one_of_dvd_coprimes r.reduced (Int.natCast_dvd.1 ((v_int_lt P).1 (by
    rw [show (r.num : Qbar) = r * r.den from mod_cast r.mul_den_eq_num.symm, map_mul]; exact (mul_le_of_le_one_left' h).trans_lt (P.v_natCast_lt.2 d)))) d).symm

theorem exists_fills (T : Submodule ℤ D) [T.IsLattice ℚ] : ∃ s : Finset Qbar, ∀ P, (∀ x ∈ s, x ∈ padic P) → Fills P T := by
  let b₀ : Basis (Ix ⊕ Ix) ℤ T := (Free.chooseBasis ℤ T).reindex (Fintype.equivOfCardEq (by
    rw [← finrank_eq_card_basis ((Free.chooseBasis ℤ T).extendOfIsLattice ℚ), (point ∅).finrank_eq, Fintype.card_sum, two_mul]))
  let b := b₀.extendOfIsLattice ℚ
  have mem (i) : b i ∈ T := by simp [b]
  obtain ⟨U, e⟩ := isUnit_both b
  have sum (c : _ → ℚ) : both (∑ i, c i • b i) = (fun i => (c i : Qbar)) ᵥ* U.1 := by simp only [map_sum, map_smul]; ext; simp [e, vecMul, dotProduct, Rat.smul_def, -Fintype.sum_sum_type]
  refine ⟨image₂ U.1 univ univ ∪ image₂ U⁻¹.1 univ univ, fun P h => ?_⟩
  obtain ⟨h, k⟩ : (∀ i j, U.1 i j ∈ padic P) ∧ ∀ i j, U⁻¹.1 i j ∈ padic P :=
    ⟨fun _ _ => h _ (mem_union_left _ (mem_image₂_of_mem (mem_univ _) (mem_univ _))), fun _ _ => h _ (mem_union_right _ (mem_image₂_of_mem (mem_univ _) (mem_univ _)))⟩
  refine ⟨fun {d} m => ?_, fun {d} l l' => ?_, fun {x ε} m p => ?_⟩
  · have this (j) : both d j ∈ padic P := by
      rw [← show ∑ i, (b₀.repr ⟨d, m⟩ i : ℚ) • b i = d by
        simpa only [b, Basis.extendOfIsLattice_apply, Int.cast_smul_eq_zsmul, Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val (b₀.sum_repr ⟨d, m⟩), sum]
      exact sum_mem fun i _ => mul_mem (by simp) (h _ _)
    exact ⟨mem_padics.2 fun w i j => this (.inl ((w, j), i)), mem_padics.2 fun w i j => this (.inr ((w, j), i))⟩
  · have e := congrFun (congrArg (· ᵥ* U⁻¹.1) (sum (b.repr d)))
    simp only [b.sum_repr, vecMul_vecMul, U.mul_inv, vecMul_one] at e
    refine ⟨∏ i, (b.repr d i).den, .prod_left fun i _ => coprime_den (e i ▸ P.v.map_sum_le fun j _ => (map_mul ..).trans_le
      (mul_le_one' (by cases j; exacts [l .., l' ..]) (v_le_of_padic (k _ _)))), ?_⟩
    conv => rhs; rhs; rw [← b.sum_repr d]
    rw [smul_sum]
    refine sum_mem fun i m => ?_
    rw [← mul_prod_erase _ _ m, mul_nsmul, ← smul_assoc (b.repr d i).den, nsmul_eq_mul (b.repr d i).den, Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]
    exact nsmul_mem (zsmul_mem (mem i) _) _
  let t : Ix ⊕ Ix → Qbar := Sum.elim (fun k => x k.1.1 k.2 k.1.2) 0
  choose z near using fun i => show (t ᵥ* U⁻¹.1) i ∈ padic P from sum_mem fun j _ => mul_mem (by cases j; exacts [mem_padics.1 m _ _ _, zero_mem _]) (k _ _)
  have this (j) : P.v (both (∑ i, (z i ε p : ℚ) • b i) j - t j) ≤ ε := by
    rw [← show t ᵥ* U⁻¹.1 ᵥ* U.1 = t by rw [vecMul_vecMul, U.inv_mul, vecMul_one], sum, P.v.map_sub_swap, ← Pi.sub_apply, ← sub_vecMul]
    exact P.v.map_sum_le fun i _ => (map_mul ..).trans_le (mul_le_of_le_of_le_one (near i ε p) (v_le_of_padic (h _ _)))
  exact ⟨∑ i, (z i ε p : ℚ) • b i, sum_mem fun i _ => Int.cast_smul_eq_zsmul ℚ _ (b i) ▸ zsmul_mem (mem i) _, fun w i j => this (.inl ((w, j), i)),
    fun w i j => (congrArg P.v (sub_zero _)).ge.trans (this (.inr ((w, j), i)))⟩

variable {T : Submodule ℤ D} {E : QMats}

variable (P T E) in
def neighbour : Submodule ℤ D := T ⊓ AddSubgroup.toIntSubmodule
  { carrier := {d | EntriesLe P (matsQ d * E) (P.v P.p)}
    zero_mem' := by simp [EntriesLe]
    add_mem' a b := by simpa [add_mul] using a.add b
    neg_mem' := by simp [EntriesLe] }

theorem mem_neighbour {d} : d ∈ neighbour P T E ↔ d ∈ T ∧ EntriesLe P (matsQ d * E) (P.v P.p) := .rfl

theorem isLimit_right {T' : Submodule ℤ D} (h : ∀ ε > 0, ε ≤ P.v P.p → ∃ γ, EntriesLe P (matsQ γ - x) ε ∧ ∀ d ∈ T, ∃ k : ℕ, k.Coprime P.p ∧ k • (d * γ) ∈ T') :
    Legs.IsLimit P (point ∅) T T' (right x) := fun k => by
  obtain ⟨γ, l, h⟩ := h _ (lt_min (pow_pos (v_p_pos P) k) (v_p_pos P)) inf_le_right
  refine ⟨rightHom γ, ?_, fun i j => ?_⟩
  · rintro _ ⟨d, m, rfl⟩
    exact (h d m).imp fun k => .imp_right fun m => (map_nsmul ..).symm.trans ((Submodule.Quotient.mk_eq_zero _).2 (by simpa using m))
  · simp only [rightHom_mat, right, of_apply]; split; exacts [(l ..).trans inf_le_left, by simp]

namespace Fills
variable (f : Fills P T) (m : E ∈ padics P) (idem : E * E = E)
include f

theorem le {d} (h : d ∈ T) : EntriesLe P (matsQ d) 1 := le_of_padics (f.mem h).1

theorem exists_mul (m : x ∈ padics P) {ε} (p : 0 < ε) (l : ε ≤ P.v P.p) : ∃ γ, EntriesLe P (matsQ γ - x) ε ∧ ∀ d ∈ T, ∃ k : ℕ, k.Coprime P.p ∧ k • (d * γ) ∈ T :=
  let ⟨γ, i, h, _⟩ := f.dense m p
  ⟨γ, h, fun d j => f.tame (map_mul matsQ .. ▸ (f.le j).left (f.le i)) (le_of_padics (map_mul matsC .. ▸ mul_mem (f.mem j).2 (f.mem i).2))⟩

include m

theorem smul_mem {d} (h : d ∈ T) : P.p • d ∈ neighbour P T E :=
  mem_neighbour.2 ⟨nsmul_mem h _, by rw [map_nsmul, smul_mul_assoc, le_smul_one]; exact (f.le h).left (le_of_padics m)⟩

theorem isLimit : Legs.IsLimit P (point ∅) T T (right E) := isLimit_right fun _ => f.exists_mul m

include idem

theorem isLimit_up : Legs.IsLimit P (point ∅) T (neighbour P T E) (right (P.p • E + (1 - E))) := isLimit_right fun ε p l => by
  obtain ⟨γ, near, h⟩ := f.exists_mul (add_mem (nsmul_mem m P.p) (sub_mem (one_mem _) m)) p l
  refine ⟨γ, near, fun d i => (h d i).imp fun k => .imp_right fun j => mem_neighbour.2 ⟨j, ?_⟩⟩
  rw [← smul_mul_assoc, map_mul, mul_assoc]
  refine (f.le (nsmul_mem i k)).left ?_
  simpa only [sub_mul, add_mul, smul_mul_assoc, one_mul, idem, sub_self, add_zero, sub_add_cancel] using
    ((near.mono l).right (le_of_padics m)).add (le_smul_one.2 (le_of_padics m))

omit idem in
theorem isLimit_down : Legs.IsLimit P (point ∅) (neighbour P T E) T (right ((P.p : Qbar)⁻¹ • E + (1 - E))) := isLimit_right fun ε p l => by
  have o := sub_mem (one_mem _) m
  obtain ⟨γ, -, near, far⟩ := f.dense (add_mem m (nsmul_mem o P.p)) (mul_pos (v_p_pos P) p)
  obtain ⟨γ, rfl⟩ : ∃ d, P.p • d = γ := ⟨(P.p : D)⁻¹ * γ, by simp [P.prime.ne_zero]⟩
  have small := mul_le_of_le_one_right' (a := P.v P.p) (l.trans P.v_lt.le)
  refine ⟨γ, ?_, fun d i => f.tame ?_ ?_⟩
  · rwa [← le_smul_iff, smul_sub, smul_add, ← map_nsmul, ← smul_assoc, nsmul_eq_mul _ (P.p : Qbar)⁻¹, mul_inv_cancel₀ (mod_cast P.prime.ne_zero), one_smul]
  · rw [← le_smul_one]
    convert (((f.le i.1).left (near.mono small)).add (mem_neighbour.1 i).2).add (le_smul_one.2 ((f.le i.1).left (le_of_padics o))) using 1
    simp only [map_mul, map_nsmul, mul_sub, mul_add, mul_smul_comm]; abel
  · rw [map_mul]; exact (le_of_padics (f.mem i.1).2).left (le_smul_one.1 (map_nsmul matsC .. ▸ far.mono small))

end Fills

def stretch (B : QMatsˣ) (S : Finset Col) (a b : Qbar) : QMats := B⁻¹.1 * (fun w => diagonal fun j => if (w, j) ∈ S then a else b) * B.1

variable (B : QMatsˣ) (S : Finset Col)

theorem stretch_eq (a) : stretch B S a 1 = a • stretch B S 1 0 + (1 - stretch B S 1 0) := by
  rw [← show B⁻¹.1 * 1 * B.1 = 1 by simp]
  simp only [stretch, ← smul_mul_assoc _ _ B.1, ← mul_smul_comm _ B⁻¹.1, ← sub_mul, ← mul_sub, ← add_mul, ← mul_add]
  congr 2; ext w i j; simp [diagonal_apply, one_apply]; grind

theorem stretch_idem : stretch B S 1 0 * stretch B S 1 0 = stretch B S 1 0 := by
  simp only [stretch, mul_assoc, Units.mul_inv_cancel_left]; rw [← mul_assoc _ _ B.1]
  congr 2; funext w; simp +contextual

variable {B} (h : B.1 ∈ padics P) (k : B⁻¹.1 ∈ padics P)
include h k

theorem stretch_mem : stretch B S 1 0 ∈ padics P := mul_mem (mul_mem k (mem_padics.2 fun _ _ _ => by rw [diagonal_apply]; split_ifs <;> simp)) h

theorem Fills.relIndex (f : Fills P T) : (neighbour P T (stretch B S 1 0)).toAddSubgroup.relIndex T.toAddSubgroup = P.p ^ #(S ×ˢ (univ : Finset (Fin n))) := by
  let c (d : T) (i : (S ×ˢ univ : Finset Ix)) := (matsQ d * B⁻¹.1) i.1.1.1 i.1.2 i.1.1.2
  choose z near using fun d i => show ∃ z : ℤ, P.v (c d i - z) ≤ P.v P.p from mem_padics.1 (mul_mem (f.mem d.2).1 k) _ _ _ _ (v_p_pos P)
  have spec {d i} {y : ℤ} : (z d i : ZMod P.p) = y ↔ P.v (c d i - y) ≤ P.v P.p := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨fun ⟨t, e⟩ => ?_, fun h => (v_int_lt P).1 (lt_of_le_of_lt (by simpa using P.v.map_sub_le (near d i) h) P.v_lt)⟩
    simpa using P.v.map_sub_le (near d i) (show P.v (y - z d i : ℤ) ≤ _ by simpa [e] using mul_le_of_le_one_right' (v_int_le P t))
  let φ : T.toAddSubgroup →+ (S ×ˢ univ : Finset Ix) → ZMod P.p := .mk' (fun d i => z d i) fun a b => funext fun i =>
    (spec.2 (le_trans (congrArg _ (by simp [c, add_mul]; ring)).le (P.v.map_add_le (near a i) (near b i)))).trans (Int.cast_add ..)
  have onto : φ.range = ⊤ := φ.range_eq_top.2 fun y => by
    let x : QMats := fun w => .of fun i j => if m : ((w, j), i) ∈ S ×ˢ univ then (y ⟨_, m⟩).val else 0
    obtain ⟨d, m, l, -⟩ := f.dense (mul_mem (mem_padics (x := x) |>.2 fun _ _ _ => by simp only [x, of_apply]; split; exacts [natCast_mem .., zero_mem _]) h) (v_p_pos P)
    replace l := l.right (le_of_padics k)
    rw [sub_mul, B.mul_inv_cancel_right] at l
    refine ⟨⟨d, m⟩, funext fun i => ((spec (d := ⟨d, m⟩) (i := i) (y := (y i).val)).2 ?_).trans (by simp)⟩
    simpa only [c, x, Pi.sub_apply, Matrix.sub_apply, of_apply, i.2, ↓reduceDIte, Int.cast_natCast] using l i.1.1.1 i.1.2 i.1.1.2
  have ker : (neighbour P T (stretch B S 1 0)).toAddSubgroup.addSubgroupOf T.toAddSubgroup = φ.ker := by
    ext d
    trans EntriesLe P (matsQ d * B⁻¹.1 * fun w => diagonal fun j => if (w, j) ∈ S then 1 else 0) (P.v P.p)
    · exact ⟨fun l => by simpa [stretch, mul_assoc] using (mem_neighbour.1 l).2.right (le_of_padics k),
        fun l => mem_neighbour.2 ⟨d.2, by simpa [stretch, mul_assoc] using l.right (le_of_padics h)⟩⟩
    trans ∀ i, (z d i : ZMod P.p) = (0 : ℤ)
    · simp only [spec, EntriesLe, c]; generalize matsQ d * B⁻¹.1 = x
      exact ⟨fun l i => by simpa [(mem_product.1 i.2).1] using l i.1.1.1 i.1.2 i.1.1.2, fun l w i j => by
        by_cases m : (w, j) ∈ S; exacts [by simpa [m] using l ⟨((w, j), i), by simpa⟩, by simp [m]]⟩
    · simp only [Int.cast_zero]; exact funext_iff.symm
  rw [AddSubgroup.relIndex, ker, AddSubgroup.index_ker, onto, AddSubgroup.card_top, Nat.card_fun, Nat.card_zmod, Nat.card_eq_finsetCard]

end SteinbergForms.Theta.Many
