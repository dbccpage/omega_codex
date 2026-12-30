import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Frames.PolarisationCriterion
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Frames.Casimir

noncomputable section
namespace ShtukaTheory.Abelian.Order.WeilPolynomialFrames
open Matrix Polynomial Finset
open scoped ComplexConjugate

variable {h : ℕ} {c₀ : ℝ} (w : Weil h c₀)

def bas {S : Type} [Monoid S] (F V : S) : HomologyBasisIndex h → S := Sum.elim (fun m => F ^ (m.val + 1)) fun m => V ^ m.val

abbrev row (z : ℂ) : HomologyBasisIndex h → ℂ := bas z (conj z)

theorem row_indep (c : HomologyBasisIndex h → ℂ) (e : ∀ z : ℂ, aeval z w.P = 0 → ∑ m, c m * row z m = 0) (m) : c m = 0 := by
  let ex : HomologyBasisIndex h → Fin (2 * h) := Sum.elim (fun m => ⟨h - 1 + (m + 1), by omega⟩) fun m => ⟨h - 1 - m, by omega⟩
  let E := Equiv.ofBijective ex <| (Fintype.bijective_iff_injective_and_card _).2
    ⟨by rintro (a | a) (b | b) <;> simp [ex, Fin.ext_iff] <;> omega, by simp [two_mul]⟩
  let s : HomologyBasisIndex h → ℂ := Sum.elim 1 fun m => w.p ^ m.val
  have := congrFun (powers_indep w (fun k => c (E.symm k) * s (E.symm k)) fun z hz => by
    rw [← E.sum_comp, ← mul_zero (z ^ (h - 1)), ← e z hz, Finset.mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [E.symm_apply_apply]
    rcases m with m | m
    · simp only [s, E, ex, bas, Equiv.ofBijective_apply, Sum.elim_inl, Pi.one_apply]; ring
    · simp only [s, E, ex, bas, Equiv.ofBijective_apply, Sum.elim_inr, ← mul_conj w hz]
      rw [← pow_sub_mul_pow z (show m.val ≤ h - 1 by omega)]; ring) (E m)
  rw [E.symm_apply_apply] at this
  exact (mul_eq_zero.1 this).resolve_right (by rcases m with m | m <;> simp [s, w.prime.ne_zero])

theorem rel_root {z : ℂ} (hz : aeval z w.P = 0) : Rel w z (conj z) :=
  .of_root (mul_conj w hz) (by rw [mul_comm, mul_conj w hz]) hz
    (IsRegular.of_ne_zero (by exact_mod_cast w.prime.ne_zero)).left

variable (h c₀) in
def spanned : AddSubgroup (Weil h c₀ → ℂ → ℂ) where
  carrier := {f | ∃ c : HomologyBasisIndex h → Weil h c₀ → ℤ, (∀ m, (fun w => (c m w : ℂ)) ∈ tame h c₀) ∧
    ∀ w z, aeval z w.P = 0 → f w z = ∑ m, c m w * row z m}
  zero_mem' := ⟨fun _ _ => 0, fun _ => tame_const _, by simp⟩
  add_mem' := fun ⟨a, s, e⟩ ⟨b, t, f⟩ => ⟨a + b, fun m => by convert add_mem (s m) (t m); simp, fun w z hz => by
    simp only [Pi.add_apply, e w z hz, f w z hz, Int.cast_add, add_mul, sum_add_distrib]⟩
  neg_mem' := fun ⟨a, s, e⟩ => ⟨-a, fun m => by convert neg_mem (s m); simp, fun w z hz => by
    simp only [Pi.neg_apply, e w z hz, Int.cast_neg, neg_mul, sum_neg_distrib]⟩

theorem spanned_of {f g : Weil h c₀ → ℂ → ℂ} (m : f ∈ spanned h c₀) (e : ∀ w z, aeval z w.P = 0 → g w z = f w z) :
    g ∈ spanned h c₀ :=
  let ⟨a, s, k⟩ := m; ⟨a, s, fun w z hz => (e w z hz).trans (k w z hz)⟩

theorem spanned_mul {f : Weil h c₀ → ℂ → ℂ} {c : Weil h c₀ → ℤ} (t : (fun w => (c w : ℂ)) ∈ tame h c₀)
    (m : f ∈ spanned h c₀) : (fun w z => c w * f w z) ∈ spanned h c₀ :=
  let ⟨a, s, k⟩ := m
  ⟨fun m w => c w * a m w, fun m => by convert mul_mem t (s m); simp, fun w z hz => by
    simp only [k w z hz, Finset.mul_sum, Int.cast_mul, mul_assoc]⟩

theorem spanned_row (n : HomologyBasisIndex h) : (fun _ z => row z n) ∈ spanned h c₀ :=
  ⟨fun m _ => if m = n then 1 else 0, fun _ => tame_const _, by simp⟩

theorem spanned_stable (pos : 0 < h) (n : HomologyBasisIndex h) :
    (fun _ z => z * row z n) ∈ spanned h c₀ ∧ (fun _ z => conj z * row z n) ∈ spanned h c₀ := by
  have tp : (fun w => ((w.p : ℤ) : ℂ)) ∈ tame h c₀ := by simpa using tame_p
  have V₀ (k) (lt : k < h) : (fun _ z => conj z ^ k) ∈ spanned h c₀ := spanned_row (.inr ⟨k, lt⟩)
  have F₀ : ∀ k ≤ h, (fun _ z => z ^ k) ∈ spanned h c₀
    | 0, _ => by simpa using V₀ 0 pos
    | k + 1, lt => spanned_row (.inl ⟨k, lt⟩)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one.2 pos
  have top (w : Weil (d + 1) c₀) : w.P.coeff (d + 1 + d + 1) = 1 := by rw [← coeff_top w]; congr 1; ring
  have V₁ : (fun _ z => conj z ^ (d + 1)) ∈ spanned (d + 1) c₀ :=
    spanned_of (neg_mem (add_mem (add_mem (spanned_mul (tame_coeff (d + 1)) (V₀ 0 pos)) (F₀ _ le_rfl))
      (sum_mem (t := range d) fun k hk => spanned_mul (tame_coeff (d + 1 + k + 1))
        (add_mem (F₀ (k + 1) (by grind)) (V₀ (k + 1) (by grind)))))) fun w z hz => by
      have := (rel_root w hz).rel
      simp only [rel, sum_range_succ, top, zsmul_eq_mul, Pi.neg_apply, Pi.add_apply, Finset.sum_apply, Int.cast_one] at this ⊢
      linear_combination this
  have F₁ : (fun _ z => z ^ (d + 2)) ∈ spanned (d + 1) c₀ :=
    spanned_of (neg_mem (add_mem (add_mem (spanned_mul (tame_coeff (d + 1)) (F₀ 1 pos)) (spanned_mul tp (V₀ d (by omega))))
      (sum_mem (t := range d) fun k hk => spanned_mul (tame_coeff (d + 1 + k + 1))
        (add_mem (F₀ (k + 2) (by grind)) (spanned_mul tp (V₀ k (by grind))))))) fun w z hz => by
      have := (rel_root w hz).rel
      simp only [rel, sum_range_succ, top, zsmul_eq_mul, Pi.neg_apply, Pi.add_apply, Finset.sum_apply, Int.cast_one,
        Int.cast_natCast, ← mul_conj w hz] at this ⊢
      have e (a : ℂ) (k : ℕ) : a * (z ^ (k + 2) + z * conj z * conj z ^ k) = z * (a * (z ^ (k + 1) + conj z ^ (k + 1))) := by
        ring
      simp only [e, ← Finset.mul_sum]
      linear_combination z * this
  rcases n with ⟨m, lt⟩ | ⟨m, lt⟩ <;> simp only [bas, Sum.elim_inl, Sum.elim_inr, ← pow_succ'] <;> constructor
  · rcases Nat.lt_succ_iff_lt_or_eq.1 lt with lt | rfl
    exacts [F₀ _ (by omega), F₁]
  · exact spanned_of (spanned_mul tp (F₀ m lt.le)) fun w z hz => by rw [Int.cast_natCast, ← mul_conj w hz]; ring
  · rcases m with _ | m
    · simpa using F₀ 1 pos
    · exact spanned_of (spanned_mul tp (V₀ m (by omega))) fun w z hz => by rw [Int.cast_natCast, ← mul_conj w hz]; ring
  · rcases Nat.lt_succ_iff_lt_or_eq.1 lt with lt | rfl
    exacts [V₀ _ (by omega), V₁]

def values (z : ℂ) : Subring (Matrix (HomologyBasisIndex h) (HomologyBasisIndex h) ℤ × ℂ) where
  carrier := {A | act A.1ᵀ (row z) = A.2 • row z}
  zero_mem' := by ext; simp [act_apply]
  one_mem' := by simp [act, intMat]
  add_mem' {A B} a b := by
    change _ = (A.2 + B.2) • _
    rw [add_smul, ← show _ = _ from a, ← show _ = _ from b]
    ext; simp [-Fintype.sum_sum_type, act_apply, add_mul, sum_add_distrib]
  mul_mem' {A B} a b := by
    change act (A.1 * B.1)ᵀ _ = (A.2 * B.2) • _
    rw [transpose_mul, act_mul, show _ = _ from a, map_smul, show _ = _ from b, mul_smul]
  neg_mem' {A} a := by
    change _ = (-A.2) • _
    rw [neg_smul, ← show _ = _ from a]
    ext; simp [-Fintype.sum_sum_type, act_apply]

theorem mem_values {z c : ℂ} {A : Matrix (HomologyBasisIndex h) (HomologyBasisIndex h) ℤ} : (A, c) ∈ values z ↔ ∀ n, ∑ m, A m n * row z m = c * row z n :=
  funext_iff

theorem col_eq {a b : HomologyBasisIndex h → ℤ} (e : ∀ z : ℂ, aeval z w.P = 0 → ∑ m, a m * row z m = ∑ m, b m * row z m) (m) : a m = b m :=
  Int.cast_injective (α := ℂ) <| sub_eq_zero.1 <| row_indep w (fun m => a m - b m) (fun z hz => by
    simp only [sub_mul, sum_sub_distrib, e z hz, sub_self]) m

def Regular (F V : Matrix (HomologyBasisIndex h) (HomologyBasisIndex h) ℤ) : Prop := ∀ z : ℂ, aeval z w.P = 0 → (F, z) ∈ values z ∧ (V, conj z) ∈ values z

theorem exists_regular (pos : 0 < h) : ∃ F V : Weil h c₀ → Matrix (HomologyBasisIndex h) (HomologyBasisIndex h) ℤ, (∀ w, Regular w (F w) (V w)) ∧
    ∀ {I : Index} {w : I → Weil h c₀}, I.Moderate (fun i => (w i).p) → HasModerateEntries (fun i => F (w i)) ∧ HasModerateEntries fun i => V (w i) := by
  choose F tF eF using fun n => (spanned_stable (c₀ := c₀) pos n).1
  choose V tV eV using fun n => (spanned_stable (c₀ := c₀) pos n).2
  exact ⟨fun w => .of fun m n => F n m w, fun w => .of fun m n => V n m w,
    fun w z hz => ⟨mem_values.2 fun n => (eF n w z hz).symm, mem_values.2 fun n => (eV n w z hz).symm⟩,
    fun k => ⟨fun m n => tame_int (tF n m) k, fun m n => tame_int (tV n m) k⟩⟩

theorem Rel.mem {S S' : Type} [Ring S] [Ring S'] {w : Weil h c₀} {F V : S} {F' V' : S'} (r : Rel w F' V')
    {T : Subring (S × S')} (a : (F, F') ∈ T) (b : (V, V') ∈ T) :
    (F * V, (w.p : S')) ∈ T ∧ (V * F, (w.p : S')) ∈ T ∧ (WeilPolynomialFrames.rel w F V, 0) ∈ T ∧ ((w.p : S), (w.p : S')) ∈ T := by
  refine ⟨r.mul ▸ mul_mem a b, r.mul' ▸ mul_mem b a, ?_, natCast_mem T w.p⟩
  have := (WeilPolynomialFrames.rel w (⟨_, a⟩ : T) ⟨_, b⟩).2
  rw [← Subring.subtype_apply, map_rel] at this
  have a := map_rel w (RingHom.fst S S') (F, F') (V, V')
  have b := map_rel w (RingHom.snd S S') (F, F') (V, V')
  simp only [RingHom.coe_fst, RingHom.coe_snd, r.rel, Subring.subtype_apply] at a b this
  rwa [← a, ← b, Prod.mk.eta]

namespace Regular
variable {w} {F V : Matrix (HomologyBasisIndex h) (HomologyBasisIndex h) ℤ} (r : Regular w F V)
include r

theorem rel : Rel w F V := by
  have eq {A B : Matrix (HomologyBasisIndex h) (HomologyBasisIndex h) ℤ} (k : ∀ z : ℂ, aeval z w.P = 0 → ∃ c, (A, c) ∈ values z ∧ (B, c) ∈ values z) :
      A = B := by
    ext m n
    refine col_eq w (a := (A · n)) (b := (B · n)) (fun z hz => ?_) m
    obtain ⟨c, a, b⟩ := k z hz
    rw [mem_values.1 a, mem_values.1 b]
  have k (z : ℂ) (hz : aeval z w.P = 0) := (rel_root w hz).mem (r z hz).1 (r z hz).2
  exact ⟨eq fun z hz => ⟨_, (k z hz).1, (k z hz).2.2.2⟩, eq fun z hz => ⟨_, (k z hz).2.1, (k z hz).2.2.2⟩,
    eq fun z hz => ⟨0, (k z hz).2.2.1, zero_mem _⟩⟩

theorem bas_apply (pos : 0 < h) (n m : HomologyBasisIndex h) : bas F V n m (.inr ⟨0, pos⟩) = if m = n then 1 else 0 := by
  refine col_eq w (a := (bas F V n · (.inr ⟨0, pos⟩))) (b := fun m => if m = n then 1 else 0) (fun z hz => ?_) m
  have : (bas F V n, row z n) ∈ values z := by
    rcases n with n | n
    exacts [pow_mem (r z hz).1 _, pow_mem (r z hz).2 _]
  rw [mem_values.1 this]
  simp [bas]

theorem eigen (pos : 0 < h) {z : ℂ} (hz : aeval z w.P = 0) : ∃ t ≠ 0, act Vᵀ t = z • t :=
  ⟨row (conj z), fun e => by simpa [bas] using congrFun e (.inr ⟨0, pos⟩),
    (show _ = _ from (r _ (root_conj w hz)).2).trans (by rw [Complex.conj_conj])⟩

end Regular
end ShtukaTheory.Abelian.Order.WeilPolynomialFrames
