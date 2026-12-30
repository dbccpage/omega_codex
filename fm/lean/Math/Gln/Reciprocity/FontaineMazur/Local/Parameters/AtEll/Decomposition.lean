import Gln.Reciprocity.FontaineMazur.Local.Parameters.HaarMean
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.FontaineMazur.Local.Periods.PeriodRing
import Gln.Reciprocity.FontaineMazur.Local.Transport.Invariants
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.OnePrime
import Gln.Reciprocity.FontaineMazur.Local.Monodromy.IntegralForm
import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Weights

noncomputable section

open PeriodRingTheory NumberField Filter Topology IntermediateField FontaineMazurTheory.Character FontaineMazurTheory.Character.Adic

namespace FontaineMazurTheory.Local.Parameters.AtEll

open Periods (restrict restrict_apply)

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {ℓ j : ℕ} [hℓ : Fact ℓ.Prime] {p : Nat.Primes} {𝔓 : PrimeAbove Ω p}

local notation "𝕜" => PadicAlgCl ℓ

variable (ℓ 𝔓) in
structure Embedding where
  e : Ω →+* 𝕜
  eq : (p : ℕ) = ℓ
  mem_iff : ∀ x : 𝓞 Ω, x ∈ 𝔓.ideal ↔ ‖e x‖ < 1

omit [IsGalois ℚ Ω] in
theorem exists_ideal (e : Ω →+* 𝕜) : ∃ I : Ideal (𝓞 Ω), I.IsMaximal ∧ (ℓ : 𝓞 Ω) ∈ I ∧ ∀ x, x ∈ I ↔ ‖e x‖ < 1 := by
  let I : Ideal (𝓞 Ω) :=
    { carrier := {a | ‖e a‖ < 1}
      add_mem' {a b} ha hb := by simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' c a ha := by simpa using mul_lt_one_of_nonneg_of_lt_one_right (norm_integer_le e c) (norm_nonneg _) ha }
  have : I.IsPrime := ⟨(Ideal.ne_top_iff_one _).2 (show ¬‖e (1 : 𝓞 Ω)‖ < 1 by simp), fun {a b} (h : ‖e (a * b : 𝓞 Ω)‖ < 1) => by
    show ‖e a‖ < 1 ∨ ‖e b‖ < 1
    contrapose! h
    simpa using one_le_mul_of_one_le_of_one_le h.1 h.2⟩
  have mem : (ℓ : 𝓞 Ω) ∈ I := show ‖e (ℓ : 𝓞 Ω)‖ < 1 by simpa using norm_prime_lt ℓ
  exact ⟨I, CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := ℤ) I <| (this.comap _).isMaximal <|
    (Submodule.ne_bot_iff _).2 ⟨ℓ, by simpa using mem, Nat.cast_ne_zero.2 hℓ.out.ne_zero⟩, mem, fun _ => .rfl⟩

variable (𝔓) in
theorem nonempty_embedding (eq : (p : ℕ) = ℓ) : Nonempty (Embedding ℓ 𝔓) := by
  let e := (IsAlgClosed.lift (R := ℚ) (S := Ω) (M := 𝕜)).toRingHom
  obtain ⟨I, max, mem, iff⟩ := exists_ideal e
  obtain ⟨γ, h⟩ := Transport.exists_conj_prime hℓ.out 𝔓.isMaximal max (eq ▸ 𝔓.mem) mem
  obtain ⟨J, max', -, iff'⟩ := exists_ideal (e.comp (γ : Ω →+* Ω))
  exact ⟨_, eq, max'.eq_of_le 𝔓.isMaximal.ne_top (fun x m => h x ((iff _).2 ((iff' x).1 m))) ▸ iff'⟩

theorem norm_galois (g : GalK ℚ_[ℓ]) (x : 𝕜) : ‖g x‖ = ‖x‖ := (spectralNorm_eq_of_equiv g x).symm

theorem continuous_restrict (e : Ω →+* 𝕜) : Continuous (restrict e) := DeRham.Kummer.continuous_decomposition e

omit [IsGalois ℚ Ω] in
theorem exists_preimage [IsAlgClosed Ω] (e : Ω →+* 𝕜) {y : 𝕜} (h : IsIntegral ℚ y) : ∃ x, e x = y :=
  h.mem_range_algHom_of_minpoly_splits (IsAlgClosed.splits _) e.toRatAlgHom

theorem restrict_injective [IsAlgClosed Ω] (e : Ω →+* 𝕜) : Function.Injective (restrict e) := fun g h eq =>
  have cont (g : GalK ℚ_[ℓ]) : Continuous (g : 𝕜 → 𝕜) := (AddMonoidHomClass.isometry_of_norm g (norm_galois g)).continuous
  DFunLike.coe_injective <| (cont g).ext_on dense_isIntegral_rat (cont h) fun y m => by
    obtain ⟨x, rfl⟩ := exists_preimage e m
    rw [← restrict_apply, eq, restrict_apply]

def IsWeil (j : ℕ) (g : GalK ℚ_[ℓ]) : Prop := ∀ f > 0, ∀ ζ : 𝕜, ζ ^ ℓ ^ f = ζ → g⁻¹ ζ = ζ ^ ℓ ^ j

namespace Embedding

variable (E : Embedding ℓ 𝔓)

theorem restrict_mem (g : GalK ℚ_[ℓ]) : restrict E.e g ∈ 𝔓.group := 𝔓.mem_group_iff.2 fun x => by
  rw [E.mem_iff, E.mem_iff, ← map_inv, ← norm_galois g⁻¹ (E.e x), ← restrict_apply]; rfl

theorem norm_le_one (φ : 𝔓.group) {y : Ω} (h : ‖E.e y‖ ≤ 1) : ‖E.e (φ.val y)‖ ≤ 1 := by
  obtain ⟨a, b, out, eq⟩ : ∃ a b : 𝓞 Ω, b ∉ 𝔓.ideal ∧ y * b = a := by
    have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) y)
    have := NumberField.of_module_finite ℚ ℚ⟮y⟯
    obtain ⟨a, b, out, eq⟩ := exists_fraction (j := E.e.comp (algebraMap ℚ⟮y⟯ Ω)) (z := AdjoinSimple.gen ℚ y) h
    exact ⟨algebraMap _ _ a, algebraMap _ _ b, (E.mem_iff _).not.2 out, congrArg Subtype.val eq⟩
  rw [← 𝔓.mem_group_iff.1 (inv_mem φ.2), inv_inv, E.mem_iff, not_lt] at out
  refine (le_mul_of_one_le_right (norm_nonneg _) out).trans (le_trans (le_of_eq ?_) (norm_integer_le E.e (φ.val • a)))
  change _ * ‖E.e (φ.val b)‖ = ‖E.e (φ.val a)‖
  rw [← eq, map_mul, map_mul, norm_mul]

theorem exists_restrict_eq (φ : 𝔓.group) : ∃ g, restrict E.e g = φ := by
  refine (InfiniteGalois.fixingSubgroup_fixedField ⟨(restrict E.e).range, (isCompact_range (continuous_restrict E.e)).isClosed⟩).le
    fun ⟨x, fixed⟩ => E.e.injective (?_ : E.e (φ.val x) = E.e x)
  obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[ℓ]) (E.e x)).2 fun g => by
    rw [← restrict_apply]; exact congrArg E.e (fixed ⟨_, g, rfl⟩)
  refine eq_of_forall_dist_le fun ε pos => ?_
  obtain ⟨n, small⟩ := exists_pow_lt_of_lt_one (half_pos pos) (norm_prime_lt ℓ)
  have u : 0 < ‖(ℓ : 𝕜)‖ ^ n := pow_pos (norm_pos_iff.2 (NeZero.ne _)) n
  obtain ⟨m, near⟩ := Padic.rat_dense ℓ c u
  rw [← norm_algebraMap' 𝕜, map_sub, hc, map_ratCast] at near
  have := E.norm_le_one φ (y := (x - m) / ℓ ^ n)
  simp only [map_div₀, map_sub, map_ratCast, map_pow, map_natCast, norm_div, norm_pow, div_le_one u] at this
  grw [dist_triangle_right _ _ (m : 𝕜), dist_eq_norm, dist_eq_norm, this near.le]
  linarith

variable [IsAlgClosed Ω]

def lift : 𝔓.group ≃* GalK ℚ_[ℓ] := .symm <| .ofBijective ((restrict E.e).codRestrict _ E.restrict_mem)
  ⟨fun _ _ h => restrict_injective E.e (congrArg Subtype.val h), fun φ => (E.exists_restrict_eq φ).imp fun _ => Subtype.ext⟩

@[simp] theorem restrict_lift (φ : 𝔓.group) : restrict E.e (E.lift φ) = φ := congrArg Subtype.val (E.lift.symm_apply_apply φ)

theorem continuous_lift : Continuous E.lift :=
  ((continuous_restrict E.e).isClosedEmbedding (restrict_injective E.e)).continuous_iff.2 <|
    continuous_subtype_val.congr fun φ => (E.restrict_lift φ).symm

attribute [irreducible] lift

theorem tendsto_lift : Tendsto E.lift (𝓝 1) (𝓝 1) := E.continuous_lift.tendsto' _ _ (map_one _)

theorem isWeil {φ : 𝔓.group} (h : HasDegree j φ) : IsWeil j (E.lift φ) := fun f pos ζ root => by
  have int : IsIntegral ℤ ζ := ⟨(Polynomial.X : Polynomial ℤ) ^ (ℓ ^ f : ℕ) - Polynomial.X, Polynomial.monic_X_pow_sub (n := ℓ ^ f) (p := (Polynomial.X : Polynomial ℤ)) (by
    rw [Polynomial.degree_X]; exact_mod_cast Nat.one_lt_pow pos.ne' hℓ.out.one_lt), by simp [Polynomial.eval₂_sub, root]⟩
  obtain ⟨x, rfl⟩ : ∃ x : 𝓞 Ω, E.e x = ζ := by
    obtain ⟨x, rfl⟩ := exists_preimage E.e int.tower_top
    exact ⟨⟨x, (isIntegral_algHom_iff E.e.toIntAlgHom E.e.injective).1 int⟩, rfl⟩
  replace root : x ^ (p : ℕ) ^ f = x := RingOfIntegers.ext (E.e.injective (by simpa [E.eq] using root))
  have := Groups.artinSchreier_eq 𝔓.mem pos (by rw [← smul_pow', pow_right_comm, root, sub_self, sub_self]) (h x)
  rw [← restrict_apply, map_inv, restrict_lift, ← map_pow]
  simp only [E.eq] at this
  exact congrArg (fun y : 𝓞 Ω => E.e y) this

end Embedding

end FontaineMazurTheory.Local.Parameters.AtEll
