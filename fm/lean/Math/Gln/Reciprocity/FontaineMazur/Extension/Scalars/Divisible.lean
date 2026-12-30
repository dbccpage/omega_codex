import Mathlib
import Gln.ForMathlib.ValuedLattice.Basic

noncomputable section

namespace FontaineMazurTheory.Scalars

section Order

variable {A : Type*} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]

theorem inf_nsmul_eq_zero {a b : A} (h : a ⊓ b = 0) (n : ℕ) : a ⊓ n • b = 0 := by
  have ha : 0 ≤ a := h ▸ inf_le_left
  have hb : 0 ≤ b := h ▸ inf_le_right
  induction n with
  | zero => simpa
  | succ n ih =>
    refine le_antisymm ((le_inf inf_le_left ?_).trans h.le) (le_inf ha (nsmul_nonneg hb _))
    calc a ⊓ (n + 1) • b ≤ (a + b) ⊓ (n • b + b) :=
          inf_le_inf (le_add_of_nonneg_right hb) (succ_nsmul b n).le
      _ = b := by rw [← inf_add, ih, zero_add]

theorem nsmul_inf_eq (n : ℕ) (a b : A) : n • (a ⊓ b) = n • a ⊓ n • b := by
  have h : (b - a ⊓ b) ⊓ (a - a ⊓ b) = 0 := by rw [← inf_sub, inf_comm, sub_self]
  have := inf_nsmul_eq_zero ((inf_comm ..).trans (inf_nsmul_eq_zero h n)) n
  rw [nsmul_sub, nsmul_sub, ← inf_sub, sub_eq_zero] at this
  exact this.symm

theorem nsmul_sup_eq (n : ℕ) (a b : A) : n • (a ⊔ b) = n • a ⊔ n • b := by
  rw [← neg_inj, ← smul_neg, neg_sup, neg_sup, nsmul_inf_eq, smul_neg, smul_neg]

theorem abs_nsmul_eq (n : ℕ) (a : A) : |n • a| = n • |a| := by rw [abs, abs, nsmul_sup_eq, smul_neg]

end Order

variable {A : Type} [NormedAddCommGroup A] (hom : ∀ (n : ℕ) (a : A), ‖n • a‖ = n * ‖a‖)
include hom

theorem norm_ratHom (g : ℚ →+ A) (q : ℚ) : ‖g q‖ = |(q : ℝ)| * ‖g 1‖ := by
  have z (n : ℤ) (a : A) : ‖n • a‖ = |(n : ℝ)| * ‖a‖ := by
    obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp [hom]
  have e : q.den • g q = q.num • g 1 := by rw [← map_nsmul, ← map_zsmul]; simp
  have := congrArg norm e
  rw [hom, z] at this
  rw [Rat.cast_def, abs_div, Nat.abs_cast]
  field_simp
  linarith

theorem norm_realHom (f : ℝ →+ A) (cont : Continuous f) (r : ℝ) : ‖f r‖ = |r| * ‖f 1‖ :=
  Rat.denseRange_cast.induction_on r (isClosed_eq (by fun_prop) (by fun_prop)) fun q => by
    simpa using norm_ratHom hom (f.comp (Rat.castHom ℝ).toAddMonoidHom) q

variable [CompleteSpace A] (div : ∀ n : ℕ, n ≠ 0 → Function.Surjective fun a : A => n • a)
include div

theorem exists_realHom (a : A) : ∃ f : ℝ →+ A, Continuous f ∧ f 1 = a := by
  let _ : DivisibleBy A ℕ := divisibleByOfSMulRightSurj A ℕ (div _)
  let _ : DivisibleBy A ℤ := AddGroup.divisibleByIntOfDivisibleByNat A
  obtain ⟨g, hg⟩ := (Module.Baer.of_divisible A).extension_property_addMonoidHom (Int.castAddHom ℚ)
    Int.cast_injective (zmultiplesHom A a)
  have one : g 1 = a := by simpa using DFunLike.congr_fun hg 1
  obtain ⟨f, lip, eq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_lipschitzWith_extension (b := g) (C := ‖a‖₊)
    fun p q => by rw [dist_eq_norm, ← map_sub, norm_ratHom hom, one, Real.dist_eq, mul_comm]; simp
  have cont := lip.continuous
  refine ⟨.mk' f fun r s => ?_, cont, by simpa [one] using eq 1⟩
  exact Rat.denseRange_cast.induction_on₂ (p := fun r s => f (r + s) = f r + f s)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun p q => by rw [← Rat.cast_add, eq, eq, eq, map_add]) r s

theorem nonempty_normedSpace : Nonempty (NormedSpace ℝ A) := by
  choose f cont one using exists_realHom hom div
  have unique (g : ℝ →+ A) (hg : Continuous g) (r : ℝ) : f (g 1) r = g r := by
    simpa [one, sub_eq_zero] using norm_realHom hom (f (g 1) - g) ((cont _).sub hg) r
  let _ : SMul ℝ A := ⟨fun r a => f a r⟩
  let _ : Module ℝ A := .ofMinimalAxioms
    (fun r a b => show f (a + b) r = f a r + f b r by
      simpa [one] using unique (f a + f b) ((cont a).add (cont b)) r)
    (fun r s a => map_add (f a) r s)
    (fun r s a => show f a (r * s) = f (f a s) r by
      simpa using (unique ((f a).comp (.mulRight s)) ((cont a).comp (continuous_mul_const s)) r).symm)
    one
  exact ⟨⟨fun r a => (norm_realHom hom (f a) (cont a) r).trans_le (by rw [one]; rfl)⟩⟩

end FontaineMazurTheory.Scalars
