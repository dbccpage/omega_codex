import Gln.Results.Clauses.EtaleCohomology.SmoothProper.LFunctionSteps
import Gln.Results.Clauses.Motives.Projectors.NewtonIdentities
import Gln.Results.Clauses.EtaleCohomology.Automorphy.WeilConjectures

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry Polynomial Filter ReciprocityAllWeights.EtaleCohomologyOfVarieties MainClauses.ArithmeticGeometry.Mixed

namespace MainClauses.ArithmeticGeometry.Proper

namespace Frobenius

def powerSum (A : ℕ → Multiset ℂ) (n e : ℕ) : ℂ := ∑ i ∈ Finset.range n, (-1) ^ i * ((A i).map (· ^ e)).sum

theorem powerSum_add (c : ℕ) (A B : ℕ → Multiset ℂ) (n e : ℕ) : powerSum (fun i => c • A i + B i) n e = c * powerSum A n e + powerSum B n e := by
  simp only [powerSum, Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

variable {k : CharactersWithLocalConditions.Fld}

theorem map_euler {ℓ : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) {A : ℕ → OperatorSpace Gal(CharactersWithLocalConditions.Qb/k) ℚ_[ℓ]} {r : ℕ → ℕ}
    {R : ∀ i, Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin (r i)) (PadicAlgCl ℓ)} (h : ∀ i, (A i).HasMatrix (R i)) (n e : ℕ) (g) :
    σ (algebraMap ℚ_[ℓ] _ (euler A n (g ^ e))) = powerSum (fun i => ((R i g).val.charpoly.map σ.toRingHom).roots) n e := by
  rw [euler, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨b, hb⟩ := h i
  have pow : ((R i g).val ^ e).map σ = (R i g).val.map σ.toRingHom ^ e := map_pow σ.toRingHom.mapMatrix _ e
  simp only [map_mul, map_pow, map_neg, map_one]
  rw [LinearMap.trace_eq_matrix_trace _ b, AddMonoidHom.map_trace, ← hb, map_pow, Units.val_pow_eq_pow_val, AddMonoidHom.map_trace, pow,
    Matrix.trace_eq_sum_roots_charpoly, Projector.Image.roots_pow, Matrix.charpoly_map]

variable [NumberField k]

def IsWeil (v : HeightOneSpectrum (𝓞 k)) (P : ℕ → ℤ[X]) : Prop := ∀ i, (P i).Monic ∧ ∀ α ∈ (P i).aroots ℂ, ‖α‖ ^ 2 = (Ideal.absNorm v.asIdeal : ℝ) ^ i

theorem IsWeil.mul {v : HeightOneSpectrum (𝓞 k)} {R P : ℕ → ℤ[X]} (r : IsWeil v R) (p : IsWeil v P) (c : ℕ) :
    IsWeil v (fun i => R i ^ c * P i) ∧ ∀ i, (R i ^ c * P i).aroots ℂ = c • (R i).aroots ℂ + (P i).aroots ℂ := by
  have monic (i) := ((r i).1.pow c).mul (p i).1
  have roots (i) : (R i ^ c * P i).aroots ℂ = c • (R i).aroots ℂ + (P i).aroots ℂ := by rw [aroots_mul (monic i).ne_zero, aroots_pow]
  refine ⟨fun i => ⟨monic i, fun α mem => ?_⟩, roots⟩
  rw [roots, Multiset.mem_add] at mem
  exact mem.elim (fun h => (r i).2 α (Multiset.mem_of_mem_nsmul h)) ((p i).2 α)

theorem term (Y : Variety k) : ∃ P : HeightOneSpectrum (𝓞 k) → ℕ → ℤ[X], ∀ᶠ v in cofinite, IsWeil v (P v) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ), (ℓ : 𝓞 k) ∉ v.asIdeal → ∀ g, Projector.IsFrobenius v g → ∀ n e : ℕ,
      σ (algebraMap ℚ_[ℓ] _ (euler (cohomology Y.g ℓ) n (g⁻¹ ^ e))) = powerSum (fun i => (P v i).aroots ℂ) n e := by
  obtain ⟨b, P, h⟩ := Etale.weilConjectures k Y.Y Y.g Y.d Y.variety
  refine ⟨fun v i => P i v, h.good.mono fun v good => ⟨fun i => ⟨(h.monic i v good).1, fun α mem => ?_⟩, fun ℓ _ σ away g ⟨𝔓, max, lies, frob⟩ n e => ?_⟩⟩
  · rw [h.pure i v good α mem, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  · choose R coh using h.cohomology ℓ
    rw [map_euler σ (A := cohomology Y.g ℓ) coh]
    refine congrArg (powerSum · n e) (funext fun i => ?_)
    rw [((h.independent ℓ i _ (R i) (coh i)).2.2 v good away 𝔓 max lies).2 g frob, Etale.roots_map]

theorem virtual (L : List (Variety k × ℤ)) : ∃ P Q : HeightOneSpectrum (𝓞 k) → ℕ → ℤ[X], ∀ᶠ v in cofinite, IsWeil v (P v) ∧ IsWeil v (Q v) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ), (ℓ : 𝓞 k) ∉ v.asIdeal → ∀ g, Projector.IsFrobenius v g → ∀ n e : ℕ,
      σ (algebraMap ℚ_[ℓ] _ (L.map fun t => (t.2 : ℚ_[ℓ]) * euler (cohomology t.1.g ℓ) n (g⁻¹ ^ e)).sum) + powerSum (fun i => (Q v i).aroots ℂ) n e =
        powerSum (fun i => (P v i).aroots ℂ) n e := by
  induction L with
  | nil =>
    have one (v : HeightOneSpectrum (𝓞 k)) : IsWeil v fun _ => 1 := fun _ => ⟨monic_one, by simp⟩
    exact ⟨_, _, .of_forall fun v => ⟨one v, one v, fun ℓ _ σ _ g _ n e => by simp⟩⟩
  | cons t L ih =>
    obtain ⟨P, Q, h⟩ := ih
    obtain ⟨R, h'⟩ := term t.1
    refine ⟨fun v i => R v i ^ t.2.toNat * P v i, fun v i => R v i ^ (-t.2).toNat * Q v i, (h.and h').mono fun v ⟨⟨p, q, a⟩, r, a'⟩ =>
      ⟨(r.mul p _).1, (r.mul q _).1, fun ℓ _ σ away g frob n e => ?_⟩⟩
    have c : ((t.2.toNat : ℕ) : ℂ) - ((-t.2).toNat : ℕ) = t.2 := by exact_mod_cast congrArg (Int.cast (R := ℂ)) (Int.toNat_sub_toNat_neg t.2)
    rw [funext (r.mul p _).2, funext (r.mul q _).2, powerSum_add, powerSum_add, List.map_cons, List.sum_cons, map_add, map_add, map_mul, map_mul, map_intCast,
      map_intCast, a' ℓ σ away g frob, ← a ℓ σ away g frob, ← c]
    ring

end Frobenius

open Frobenius in
theorem frobenius (motive : St_Motive) (hE : St_Euler) (separate : St_Separate) : St_Frobenius := by
  intro k _ X f d hf i
  obtain ⟨L, hL⟩ := hE k f hf.2
  obtain ⟨P, Q, h⟩ := virtual L
  refine ⟨fun v => P v i /ₘ Q v i, fun ℓ prime σ r ρ coh => ?_⟩
  obtain ⟨n, hn, lt⟩ := ((hL ℓ).and (eventually_gt_atTop i)).exists
  have (j : ℕ) : ∃ (s : ℕ) (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin s) (PadicAlgCl ℓ)), IsCohomology f j R ∧ (j = i → ∀ g, (R g).val.charpoly = (ρ g).val.charpoly) := by
    obtain rfl | ne := eq_or_ne j i
    · exact ⟨r, ρ, coh, fun _ _ => rfl⟩
    · obtain ⟨s, R, c⟩ := (motive k X f d hf ℓ j).1
      exact ⟨s, R, c, fun e => absurd e ne⟩
  choose s R c same using this
  have pure := (eventually_all_finset (Finset.range n)).2 fun j _ => ((motive k X f d hf ℓ j).2 _ _ (c j)).1.2
  filter_upwards [h, pure, GoodReductionPurity.eventually_away k prime.out.ne_zero] with v ⟨p, q, a⟩ pure away g frob
  have roots : 1 • ((R i g⁻¹).val.charpoly.map σ.toRingHom).roots + (Q v i).aroots ℂ = (P v i).aroots ℂ := by
    refine separate (Ideal.absNorm v.asIdeal) n (fun j => 1 • ((R j g⁻¹).val.charpoly.map σ.toRingHom).roots + (Q v j).aroots ℂ) (fun j => (P v j).aroots ℂ)
      (Nat.one_lt_cast.2 (NumberField.HeightOneSpectrum.one_lt_absNorm v)) (fun j hj α mem => ?_) (fun e => (powerSum_add 1 _ _ n e).trans ?_) i lt
    · rw [one_smul, Multiset.mem_add, Multiset.mem_add] at mem
      obtain (mem | mem) | mem := mem
      · obtain ⟨β, rfl⟩ := σ.surjective α
        exact pure j (Finset.mem_range.2 hj) g frob β ((isRoot_map_iff σ.toRingHom.injective).1 (isRoot_of_mem_roots mem)) σ
      · exact (q j).2 α mem
      · exact (p j).2 α mem
    · rw [Nat.cast_one, one_mul, ← map_euler σ (A := cohomology f ℓ) c, hn]
      exact a ℓ σ away g frob n e
  have q' := (q i).1.map (algebraMap ℤ ℂ)
  have m := q'.mul ((R i g⁻¹).val.charpoly_monic.map σ.toRingHom)
  have eq := (IsAlgClosed.splits _).eq_prod_roots_of_monic m
  rw [one_smul, add_comm, aroots_def, aroots_def, ← roots_mul m.ne_zero] at roots
  rw [roots, ← (IsAlgClosed.splits _).eq_prod_roots_of_monic ((p i).1.map _)] at eq
  rw [map_divByMonic _ (q i).1, ← eq, mul_divByMonic_cancel_left _ q', same i rfl]

end MainClauses.ArithmeticGeometry.Proper
