import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Twist.Algebra

noncomputable section
namespace ShtukaTheory.Abelian.Twist
open Matrix Polynomial Module NumberField IntermediateField

variable {L : Type} [NormedField L] [CharZero L]

def Tame (q : ℝ) (k : ℕ) (z : L) : Prop := IsIntegral ℤ z ∧ ∃ (F : IntermediateField ℚ L) (_ : FiniteDimensional ℚ F) (h : z ∈ F),
  finrank ℚ F ≤ 2 ^ k ∧ ∀ τ : F →+* ℂ, ‖τ ⟨z, h⟩‖ ≤ q ^ k

theorem Tame.ops {q : ℝ} (hq : 2 ≤ q) {k l : ℕ} {x y : L} (a : Tame q k x) (b : Tame q l y) :
    Tame q (k + l + 1) (x + y) ∧ Tame q (k + l + 1) (x * y) := by
  obtain ⟨i, F, _, m, d, a⟩ := a
  obtain ⟨i', F', _, m', d', b⟩ := b
  have deg : finrank ℚ ↥(F ⊔ F') ≤ 2 ^ (k + l + 1) :=
    ((finrank_sup_le F F').trans (Nat.mul_le_mul d d')).trans (by rw [pow_succ, pow_add]; omega)
  let X := inclusion (le_sup_left : F ≤ F ⊔ F') ⟨x, m⟩
  let Y := inclusion (le_sup_right : F' ≤ F ⊔ F') ⟨y, m'⟩
  have hX (τ : ↥(F ⊔ F') →+* ℂ) : ‖τ X‖ ≤ q ^ k := a (τ.comp (inclusion _).toRingHom)
  have hY (τ : ↥(F ⊔ F') →+* ℂ) : ‖τ Y‖ ≤ q ^ l := b (τ.comp (inclusion _).toRingHom)
  have o (k) : 1 ≤ q ^ k := one_le_pow₀ (by linarith)
  have le : q ^ k * q ^ l * 2 ≤ q ^ (k + l + 1) := by rw [pow_succ, pow_add]; gcongr
  refine ⟨⟨i.add i', F ⊔ F', inferInstance, (X + Y).2, deg, fun τ => ?_⟩, i.mul i', F ⊔ F', inferInstance, (X * Y).2, deg, fun τ => ?_⟩
  · exact (congrArg _ (τ.map_add X Y)).trans_le ((norm_add_le_of_le (hX τ) (hY τ)).trans (by nlinarith [o k, o l]))
  · exact (congrArg _ (τ.map_mul X Y)).trans_le ((norm_mul_le_of_le (hX τ) (hY τ)).trans (by nlinarith [o k, o l]))

def tameRing {X : Type} (q : X → ℝ) (hq : ∀ x, 2 ≤ q x) : Subring (X → L) where
  carrier := {f | ∃ k, ∀ x, Tame (q x) k (f x)}
  zero_mem' := ⟨0, fun _ => ⟨isIntegral_zero, ⊥, inferInstance, zero_mem _, IntermediateField.finrank_bot.le,
    fun τ => (congrArg _ τ.map_zero).trans_le (by simp)⟩⟩
  one_mem' := ⟨0, fun _ => ⟨isIntegral_one, ⊥, inferInstance, one_mem _, IntermediateField.finrank_bot.le,
    fun τ => (congrArg _ τ.map_one).trans_le (by simp)⟩⟩
  add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, fun x => ((a x).ops (hq x) (b x)).1⟩
  mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, fun x => ((a x).ops (hq x) (b x)).2⟩
  neg_mem' := fun ⟨k, a⟩ => ⟨k, fun x => let ⟨i, F, f, m, d, a⟩ := a x
    ⟨i.neg, F, f, neg_mem m, d, fun τ => ((congrArg _ (τ.map_neg ⟨_, m⟩)).trans (norm_neg _)).trans_le (a τ)⟩⟩

theorem Tame.lower [IsUltrametricDist L] (nat : ∀ m : ℕ, m ≠ 0 → 1 ≤ ‖(m : L)‖ * m) {q : ℝ} (hq : 2 ≤ q) {k : ℕ} {z : L}
    (h : Tame q k z) (n : z ≠ 0) : 1 ≤ ‖z‖ * q ^ (k * 2 ^ k) := by
  obtain ⟨i, F, _, m, d, a⟩ := h
  have : NumberField F := {}
  let x : 𝓞 F := ⟨⟨z, m⟩, (isIntegral_algHom_iff F.val.toRingHom.toIntAlgHom Subtype.val_injective).1 i⟩
  have mem := Ideal.absNorm_mem (Ideal.span {x})
  rw [Ideal.absNorm_span_singleton, Ideal.mem_span_singleton] at mem
  obtain ⟨y, e⟩ := mem
  refine (nat (Algebra.norm ℤ x).natAbs fun k => n ?_).trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · exact congrArg (fun x : 𝓞 F => x.1.1) (show x = 0 by simpa using k)
  · let f := F.val.toRingHom.comp (algebraMap (𝓞 F) F)
    rw [← map_natCast f, e, map_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((Valuation.integer.integers (NormedField.valuation (K := L))).mem_of_integral
      ((RingOfIntegers.isIntegral y).map f.toIntAlgHom).tower_top)
  · have := congrArg norm (Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F))
    rw [← Algebra.coe_norm_int, map_intCast, Complex.norm_intCast, norm_prod] at this
    rw [Nat.cast_natAbs, Int.cast_abs, this, pow_mul]
    calc _ ≤ ∏ _ : F →ₐ[ℚ] ℂ, q ^ k := by gcongr with τ; exact a τ.toRingHom
      _ ≤ _ := by
        rw [Finset.prod_const, Finset.card_univ, AlgHom.card]
        exact pow_le_pow_right₀ (one_le_pow₀ (by linarith)) d

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem IsWeil.roots [IsAlgClosed L] {D : ℕ} {q : ℝ} (hq : 2 ≤ q) {A : Matrix κ κ L} (h : IsWeil D q A) :
    ∃ r : Fin (Fintype.card κ) → L, A.trace = ∑ a, r a ∧ A.det = ∏ a, r a ∧ ∀ a, Tame q (D + 1) (r a) := by
  obtain ⟨P, m, d, e, w⟩ := h
  rw [← charpoly_natDegree_eq_dim A, (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots, ← Multiset.length_toList]
  refine ⟨A.charpoly.roots.toList.get, by simp [trace_eq_sum_roots_charpoly], by simp [det_eq_prod_roots_charpoly], fun a => ?_⟩
  have r := aeval_root e (Multiset.mem_toList.1 (List.get_mem _ a))
  generalize A.charpoly.roots.toList.get a = z at r
  have i : IsIntegral ℤ z := ⟨P, m, r⟩
  refine ⟨i, ℚ⟮z⟯, adjoin.finiteDimensional i.tower_top, mem_adjoin_simple_self _ _, ?_, fun τ => ?_⟩
  · refine (adjoin.finrank i.tower_top).trans_le ((natDegree_le_natDegree (minpoly.min ℚ z (m.map (algebraMap ℤ ℚ))
      (by rwa [aeval_map_algebraMap]))).trans (natDegree_map_le.trans ?_))
    have := (D + 1).lt_two_pow_self
    omega
  · have r' : aeval (⟨z, mem_adjoin_simple_self _ _⟩ : ℚ⟮z⟯) P = 0 :=
      Subtype.ext ((aeval_algHom_apply ℚ⟮z⟯.val.toRingHom.toIntAlgHom _ P).symm.trans r)
    have := w (τ ⟨z, mem_adjoin_simple_self _ _⟩) ((aeval_algHom_apply τ.toIntAlgHom _ P).trans (by rw [r', map_zero]))
    exact le_trans (by nlinarith) (le_self_pow₀ (by linarith) (by omega))

theorem defect_lower [IsAlgClosed L] [IsUltrametricDist L] (nat : ∀ m : ℕ, m ≠ 0 → 1 ≤ ‖(m : L)‖ * m) (D D' : ℕ) :
    ∃ c : ℕ, ∀ (q : ℝ) (A B : Matrix κ κ L), 2 ≤ q → IsWeil D q A → IsWeil D' q B → defect A B ≠ 0 →
      1 ≤ ‖defect A B‖ * q ^ c := by
  let X := {x : ℝ × Matrix κ κ L × Matrix κ κ L // 2 ≤ x.1 ∧ IsWeil D x.1 x.2.1 ∧ IsWeil D' x.1 x.2.2}
  let R := tameRing (L := L) (fun x : X => x.1.1) fun x => x.2.1
  have key {D} {A : X → Matrix κ κ L} (h : ∀ x, IsWeil D x.1.1 (A x)) : (fun x => (A x).trace) ∈ R ∧ (fun x => (A x).det) ∈ R := by
    choose r t d k using fun x => (h x).roots x.2.1
    simp only [t, d]
    rw [← Finset.sum_fn, ← Finset.prod_fn]
    exact ⟨sum_mem fun a _ => ⟨_, (k · a)⟩, prod_mem fun a _ => ⟨_, (k · a)⟩⟩
  have a := key fun x => x.2.2.1
  have b := key fun x => x.2.2.2
  obtain ⟨k, h⟩ := sub_mem (mul_mem (pow_mem a.1 (Fintype.card κ)) b.2) (mul_mem (pow_mem b.1 (Fintype.card κ)) a.2)
  exact ⟨_, fun q A B hq a b => (h ⟨(q, A, B), hq, a, b⟩).lower nat hq⟩

end ShtukaTheory.Abelian.Twist
