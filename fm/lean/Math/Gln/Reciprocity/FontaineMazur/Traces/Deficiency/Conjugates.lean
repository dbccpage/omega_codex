import Gln.Reciprocity.FontaineMazur.Traces.Deficiency.ShortVectorPresented
import Gln.Reciprocity.FontaineMazur.Traces.Deficiency.Spectrum
import Gln.Reciprocity.FontaineMazur.Traces.Torus.TorusSubgroups

noncomputable section

open Finset Real NumberField
open scoped BigOperators

namespace FontaineMazurTheory.Traces.Deficiency

theorem le_exp_self (x : ℝ) : x ≤ exp x := by linarith [add_one_le_exp x]

theorem pow_span_le {K A V : Type*} [CommRing K] [CommRing A] [Algebra K A] [Fintype V] (f : V → A)
    (d : ℕ) : Submodule.span K (insert 1 (.range f)) ^ d ≤
      .span K (.range fun e : V → Fin (d + 1) => ∏ v, f v ^ (e v : ℕ)) := by
  classical
  induction d with
  | zero => exact Submodule.one_le.2 (Submodule.subset_span ⟨0, by simp⟩)
  | succ d ih =>
    grw [pow_succ, ih, Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨e, rfl⟩, _, rfl | ⟨u, rfl⟩, rfl⟩
    · exact ⟨fun v => (e v).castSucc, by simp⟩
    · refine ⟨fun v => ⟨e v + if v = u then 1 else 0, by split_ifs <;> omega⟩, ?_⟩
      simp only [pow_add, prod_mul_distrib]
      simp

variable {E : Type} [Field E] [NumberField E]

variable (E) in
theorem exists_sum_repr_le : ∃ C : ℕ, ∀ z : 𝓞 E,
    ∑ a, |((RingOfIntegers.basis E).repr z a : ℝ)| ≤ C * house (z : E) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ (z : 𝓞 E) i,
      ‖((((integralBasis E).reindex (equivReindex E).symm).repr z i : ℚ) : ℂ)‖ ≤ c * house (z : E) :=
    ⟨_, house.basis_repr_norm_le_const_mul_house E⟩
  refine ⟨Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) * ⌈c⌉₊, fun z => ?_⟩
  have := house_nonneg (z : E)
  refine (sum_le_card_nsmul _ _ (⌈c⌉₊ * house (z : E)) fun a _ => ?_).trans (by simp [mul_assoc])
  grw [← Nat.le_ceil c]
  simpa using hc z ((equivReindex E).symm a)

theorem le_house_pow {N : ℕ} (f : 𝓞 E →+* ZMod N) {z : 𝓞 E} (ne : z ≠ 0) (zero : f z = 0) :
    N ≤ house (z : E) ^ Module.finrank ℚ E := by
  have dvd : z ∣ ((Algebra.norm ℤ z).natAbs : ℕ) := by
    rw [← Ideal.mem_span_singleton, ← Ideal.absNorm_span_singleton]
    exact Ideal.absNorm_mem _
  replace dvd := map_dvd f dvd
  rw [zero, zero_dvd_iff, map_natCast, ZMod.natCast_eq_zero_iff] at dvd
  have le := Nat.le_of_dvd (Int.natAbs_pos.2 (Algebra.norm_ne_zero_iff.2 ne)) dvd
  have := house_nonneg (z : E)
  calc (N : ℝ) ≤ ((Algebra.norm ℤ z).natAbs : ℕ) := Nat.cast_le.2 le
    _ = ‖Algebra.norm ℚ (z : E)‖ := by
        rw [← Algebra.coe_norm_int, Int.norm_cast_rat, Int.norm_eq_abs]; simp
    _ ≤ _ := by
        grw [norm_norm_le_norm_mul_house_pow (z : E) (Classical.arbitrary _), norm_embedding_le_house,
          mul_pow_sub_one Module.finrank_pos.ne']

variable (E) in
theorem exists_character_near : ∃ C : ℕ, ∀ {N s : ℕ} (f : 𝓞 E →+* ZMod N), 0 < s → 2 ^ (C * s) ≤ N →
    ∀ c : Module.Free.ChooseBasisIndex ℤ (𝓞 E) → UnitAddCircle, ∃ ω : ZMod N →+ UnitAddCircle,
      ∀ a, ‖ω (f (RingOfIntegers.basis E a)) - c a‖ ≤ exp (-s) := by
  set b := RingOfIntegers.basis E
  set k := Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E))
  have kpos : 0 < k := Fintype.card_pos
  obtain ⟨C, hC⟩ := pow_unbounded_of_one_lt (k * ∑ a, house (b a : E)) one_lt_two
  refine ⟨(C + 2) * Module.finrank ℚ E, fun {N s} f hs hN c => ?_⟩
  have : NeZero N := ⟨((Nat.two_pow_pos _).trans_le hN).ne'⟩
  have fills : Fills (AddMonoidHom.pi fun a => ZMod.toAddCircle.comp (.mulRight (f (b a))))
      (k * exp s) := by
    intro n small zero
    refine funext (Fintype.linearIndependent_iff.1 b.linearIndependent n (by_contra fun ne => ?_))
    refine ((Nat.cast_le.2 hN).trans (le_house_pow f ne ?_)).not_gt ?_
    · rw [← ZMod.toAddCircle_eq_zero]
      simp only [map_sum, map_zsmul]
      simpa using zero 1
    rw [Nat.cast_pow, mul_right_comm, pow_mul, Nat.cast_two]
    refine pow_lt_pow_left₀ ?_ (house_nonneg _) Module.finrank_pos.ne'
    calc _ = house (∑ a, (n a : E) * b a) := by simp
      _ ≤ ∑ a, k * exp s * house (b a : E) :=
          (house_sum_le_sum_house _ _).trans <| sum_le_sum fun a _ => (house_mul_le _ _).trans <|
            mul_le_mul_of_nonneg_right (by simpa using small a) (house_nonneg _)
      _ = (k * ∑ a, house (b a : E)) * exp 1 ^ s := by rw [← mul_sum, exp_one_pow]; ring
      _ < 2 ^ C * exp 1 ^ s := by gcongr
      _ ≤ 2 ^ (C * s) * (2 ^ 2) ^ s := by
          gcongr
          exacts [one_le_two, Nat.le_mul_of_pos_right _ hs, by linarith [exp_one_lt_three]]
      _ = _ := by rw [← pow_mul, ← pow_add, add_mul]
  obtain ⟨u, near⟩ := fills.exists_near (by positivity) c
  refine ⟨ZMod.toAddCircle.comp (.mulLeft u), fun a => ?_⟩
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ (by positivity)] at near
  refine ((single_le_sum (fun _ _ => norm_nonneg _) (mem_univ a)).trans near).trans_eq ?_
  change _ * (k : ℝ) = _
  rw [exp_neg]; field_simp

variable (R : Rep)

def entry : Option (Fin R.r × Fin R.r) → R.Γ → ℤ_[R.ℓ]
  | none, g => R.χ g
  | some a, g => R.ρ g a.1 a.2

def affine : Submodule ℤ_[R.ℓ] (R.Γ → ℤ_[R.ℓ]) := .span _ (insert 1 (.range (entry R)))

theorem entry_mem (v) : entry R v ∈ affine R := Submodule.subset_span (.inr ⟨v, rfl⟩)

theorem character_mem (h : R.Γ) : (fun g => R.χ (h * g)) ∈ affine R ^ 1 := by
  rw [pow_one]
  convert (affine R).smul_mem (R.χ h) (entry_mem R none)
  simp [entry]

theorem trace_mem (m : ℕ) (h : R.Γ) : (fun g => (R.ρ ((h * g) ^ m)).trace) ∈ affine R ^ m := by
  have first (a b) : (fun g => R.ρ (h * g) a b) ∈ affine R := by
    convert (affine R).sum_mem fun c (_ : c ∈ univ) =>
      (affine R).smul_mem (R.ρ h a c) (entry_mem R (some (c, b)))
    simp [entry, Matrix.mul_apply]
  have all : ∀ a b, (fun g => R.ρ ((h * g) ^ m) a b) ∈ affine R ^ m := by
    induction m with
    | zero => intro a b; simp only [pow_zero]; exact Submodule.algebraMap_mem (R.ρ 1 a b)
    | succ m ih =>
      intro a b
      rw [pow_succ]
      convert Submodule.sum_mem _ fun c (_ : c ∈ univ) => Submodule.mul_mem_mul (ih a c) (first c b)
      rw [pow_succ, map_mul, Matrix.mul_apply, Finset.sum_apply]; rfl
  convert Submodule.sum_mem _ fun a (_ : a ∈ univ) => all a a
  rw [Finset.sum_apply]; rfl

variable {R}

theorem entry_mul {n : ℕ} {h : R.Γ} (mem : h ∈ jointLevel R n) (v) (g : R.Γ) :
    PadicInt.toZModPow n (entry R v (g * h)) = PadicInt.toZModPow n (entry R v g) := by
  cases v with
  | none => rw [entry, ← characterMod_apply, map_mul, MonoidHom.mem_ker.1 mem.2, mul_one]; rfl
  | some a => rw [entry, ← matrixMod_apply, map_mul, MonoidHom.mem_ker.1 mem.1, mul_one]; rfl

theorem conjugate_mem_tame (ι : 𝓞 E →+* ℤ_[R.ℓ]) {z : ℕ × ℕ → 𝓞 E} {f : R.Γ → ℤ_[R.ℓ]} {m K : ℕ}
    (polynomial : ∀ h, (fun g => f (h * g)) ∈ affine R ^ m)
    (value : ∀ d (ν : Node R d), f (ν.g ^ ν.j) = ι (z (ν.p, ν.j)))
    (bound : ∀ d (ν : Node R d), house (z (ν.p, ν.j) : E) ≤ exp (K * (d + 1))) (σ : E →+* ℂ) :
    (fun t => σ (z t)) ∈ tame R := by
  refine ⟨.span ℂ (insert 1 (.range fun (_ : Unit) t => σ (z t))), ?_, Submodule.subset_span (.inl rfl),
    Submodule.subset_span (.inr ⟨(), rfl⟩)⟩
  obtain ⟨C₁, repr_le⟩ := exists_sum_repr_le E
  obtain ⟨C₂, near⟩ := exists_character_near E
  generalize RingOfIntegers.basis E = b at repr_le near
  let P : Polynomial ℕ := (.X + 1) * C₁ + .X * (K * (.X + 1))
  let Q : Polynomial ℕ := (m * .X + 1) ^ (R.r * R.r + 1)
  refine ⟨P + Q + R.ℓ * (C₂ * (P + 1)), fun d => ?_⟩
  rw [show Polynomial.eval d (P + Q + R.ℓ * (C₂ * (P + 1))) =
    P.eval d + Q.eval d + R.ℓ * (C₂ * (P.eval d + 1)) by simp]
  have small (ν : Node R d) :
      ∑ a : Fin (d + 1) × _, |(b.repr (z (ν.p, ν.j) ^ (a.1 : ℕ)) a.2 : ℝ)| ≤ exp (P.eval d : ℕ) := by
    simp only [Fintype.sum_prod_type]
    refine (sum_le_card_nsmul _ _ (C₁ * exp (K * (d + 1)) ^ d) fun e _ => ?_).trans ?_
    · have := house_nonneg (z (ν.p, ν.j) : E)
      grw [repr_le]
      push_cast
      grw [house_pow_le, bound d ν]
      gcongr
      exacts [one_le_exp (by positivity), by omega]
    · rw [nsmul_eq_mul, ← mul_assoc, ← exp_nat_mul]
      refine (mul_le_mul_of_nonneg_right (le_exp_self _) (exp_nonneg _)).trans_eq ?_
      simp [P, exp_add]
  have card : Fintype.card (Option (Fin R.r × Fin R.r) → Fin (m * d + 1)) = Q.eval d := by simp [Q]
  generalize P.eval d = A at small
  generalize Q.eval d = B at card
  refine ⟨Fin (d + 1) × _, inferInstance, fun a t => b.repr (z t ^ (a.1 : ℕ)) a.2, ?_,
    fun ν => (small ν).trans (by gcongr; omega), fun s hs => ?_⟩
  · refine (pow_span_le _ d).trans (Submodule.span_le.2 ?_)
    rintro _ ⟨e, rfl⟩
    have : ∏ v, (fun t => σ (z t)) ^ (e v : ℕ) =
        ∑ a, σ (b a) • fun t => (b.repr (z t ^ (e () : ℕ)) a : ℂ) := by
      ext t
      have := congrArg (σ.comp (algebraMap (𝓞 E) E)) (b.sum_repr (z t ^ (e () : ℕ))).symm
      rw [map_sum] at this
      simpa [mul_comm] using this
    simp only [this]
    exact sum_mem fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(e (), a), rfl⟩)
  have two := R.prime.out.two_le
  obtain ⟨n, hn⟩ : ∃ n, n = C₂ * ((A + 1) * s) := ⟨_, rfl⟩
  have total : B + n * R.ℓ ≤ (A + B + R.ℓ * (C₂ * (A + 1))) * s := by
    rw [hn]; nlinarith [Nat.zero_le (A * s)]
  let α (e : Option (Fin R.r × Fin R.r) → Fin (m * d + 1)) (g : R.Γ) : ZMod (R.ℓ ^ n) :=
    ∏ v, PadicInt.toZModPow n (entry R v g) ^ (e v : ℕ)
  refine ⟨_, inferInstance, fun e g => (α e g).val, by omega, fun g => ?_, fun e g h hh => ?_,
    fun h c => ?_⟩
  · refine (sum_le_card_nsmul _ _ ((R.ℓ : ℝ) ^ n) fun e _ => ?_).trans ?_
    · rw [Int.cast_natCast, Nat.abs_cast]; exact_mod_cast (α e g).val_le
    · grw [card_univ, card, nsmul_eq_mul, ← total, Nat.cast_add, Nat.cast_mul, exp_add, exp_nat_mul,
        ← le_exp_self, ← le_exp_self]
  · simp only [α, entry_mul (jointLevel_antitone R (le_trans (by nlinarith) total) hh : h ∈ jointLevel R n)]
  choose ω hω using fun e : Fin (d + 1) => near (s := (A + 1) * s) ((PadicInt.toZModPow n).comp ι)
    (by positivity) (hn ▸ Nat.pow_le_pow_left two _) fun a => c (e, a)
  have mem (e : Fin (d + 1)) : (fun g => f (h⁻¹ * g)) ^ (e : ℕ) ∈ affine R ^ (m * d) :=
    mem_pow_of_le (Submodule.subset_span (.inl rfl))
      (pow_mul (affine R) m e ▸ Submodule.pow_mem_pow _ (polynomial _) e) (by gcongr; omega)
  choose β hβ using fun e => (Submodule.mem_span_range_iff_exists_fun _).1 (pow_span_le _ _ (mem e))
  refine ⟨fun i => ∑ e, ω e (PadicInt.toZModPow n (β e i)), fun ν => ?_⟩
  have key (e) : ∑ i, ((α i (h * ν.g ^ ν.j)).val : ℤ) • ω e (PadicInt.toZModPow n (β e i)) =
      ∑ a, b.repr (z (ν.p, ν.j) ^ (e : ℕ)) a • ω e ((PadicInt.toZModPow n).comp ι (b a)) := by
    simp only [← map_zsmul (ω e), ← map_zsmul (RingHom.comp _ ι), ← map_sum, b.sum_repr]
    congr 1
    have := congrArg (PadicInt.toZModPow n) (congrFun (hβ e) (h * ν.g ^ ν.j))
    rw [Pi.pow_apply, inv_mul_cancel_left, value, ← map_pow] at this
    rw [RingHom.comp_apply, ← this, Finset.sum_apply, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    simp [α, mul_comm]
  refine le_trans (le_of_eq ?_)
    ((norm_sum_zsmul_le (exp_nonneg _) (small ν) fun a => hω a.1 a.2).trans ?_)
  · simp only [smul_sum, smul_sub, sum_sub_distrib, Fintype.sum_prod_type, ← key]
    rw [sum_comm]
  · have : (1 : ℝ) ≤ s := mod_cast hs
    rw [← exp_add, exp_le_exp]
    push_cast
    nlinarith [A.cast_nonneg (α := ℝ)]

end FontaineMazurTheory.Traces.Deficiency
