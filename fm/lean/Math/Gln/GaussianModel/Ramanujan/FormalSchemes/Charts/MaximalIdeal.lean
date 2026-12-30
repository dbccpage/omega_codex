import Gln.GaussianModel.Ramanujan.FormalSchemes.Charts.CommutativeAlgebra

namespace RamanujanBound.Formal

open MvPowerSeries IsLocalRing

variable {k : Type*} [Field k] {d N : ℕ} {R : Type*} [CommRing R] [Algebra k R] {φ ψ : MvPowerSeries (Fin d) k}

theorem Chart.aeval_mem_pow {ι : Type*} {z : ι → R} {I : Ideal R} (m : ∀ i, z i ∈ I) {P : MvPolynomial ι k}
    (h : ∀ α : ι →₀ ℕ, α.degree < N → P.coeff α = 0) : P.aeval z ∈ I ^ N :=
  Ideal.le_comap_pow (MvPolynomial.aeval z) N <| Ideal.pow_right_mono (Ideal.span_le.2 (Set.range_subset_iff.2 (by simpa))) N
    ((MvPolynomial.mem_pow_idealOfVars_iff' N P).2 h)

theorem Chart.mem_pow_one {I : Ideal R} {f : R} : f ∈ I ^ 1 ↔ f ∈ I := by rw [pow_one]

theorem Chart.mem_maximalIdeal : φ ∈ maximalIdeal _ ↔ φ.constantCoeff = 0 := by simp [isUnit_iff_constantCoeff]

theorem Chart.mem_pow {I : Ideal (MvPowerSeries (Fin d) k)} (m : ∀ i, X i ∈ I) (h : ∀ α : Fin d →₀ ℕ, α.degree < N → φ.coeff α = 0) :
    φ ∈ I ^ N := by
  choose! b le e using fun α : Fin d →₀ ℕ => α.exists_le_degree_eq N
  obtain ⟨ψ, hψ⟩ : ∃ ψ : _ → MvPowerSeries _ k, ∀ β γ, (ψ β).coeff γ = if b (β + γ) = β then φ.coeff (β + γ) else 0 := ⟨_, fun _ _ => rfl⟩
  have : φ = ∑ β ∈ (Finsupp.finite_of_degree_eq N).toFinset, monomial β 1 * ψ β := by
    ext α
    have (β : Fin d →₀ ℕ) : (monomial β 1 * ψ β).coeff α = if b α = β then if β ≤ α then φ.coeff α else 0 else 0 := by
      by_cases l : β ≤ α <;> simp [coeff_monomial_mul, hψ, l, add_tsub_cancel_of_le]
    obtain l | l := lt_or_ge α.degree N
    exacts [by simp [this, h α l], by simp [this, e α l, le α l]]
  refine this ▸ sum_mem fun β e => Ideal.mul_mem_right _ _ ?_
  rw [← (by simpa using e : β.degree = N), monomial_one_eq, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (m i) _

theorem mem_maximalIdeal_pow : φ ∈ maximalIdeal _ ^ N ↔ ∀ α : Fin d →₀ ℕ, α.degree < N → φ.coeff α = 0 := by
  refine ⟨fun m α l => coeff_of_lt_order ((Nat.cast_lt.2 l).trans_le ?_), Chart.mem_pow fun _ => Chart.mem_maximalIdeal.2 (by simp)⟩
  clear l
  induction m using Submodule.pow_induction_on_right' with
  | algebraMap => simp
  | add _ _ _ _ _ a b => exact (le_min a b).trans min_order_le_add
  | mul_mem _ _ _ a _ m => exact (add_le_add a (one_le_order_iff_constCoeff_eq_zero.2 (Chart.mem_maximalIdeal.1 m))).trans le_order_mul

theorem Chart.maximalIdeal_eq : maximalIdeal (MvPowerSeries (Fin d) k) = .span (.range X) :=
  le_antisymm (fun _ m => mem_pow_one.1 (mem_pow (fun i => Ideal.subset_span (Set.mem_range_self i)) (mem_maximalIdeal_pow.1 (mem_pow_one.2 m))))
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun _ => mem_maximalIdeal.2 (by simp)))

instance Chart.isAdicComplete : IsAdicComplete (maximalIdeal (MvPowerSeries (Fin d) k)) (MvPowerSeries (Fin d) k) := by
  rw [maximalIdeal_eq]; infer_instance

theorem Chart.eq_of_forall_pow (h : ∀ N, φ - ψ ∈ maximalIdeal _ ^ N) : φ = ψ :=
  ext fun α => sub_eq_zero.1 (mem_maximalIdeal_pow.1 (h _) α (Nat.lt_succ_self _))

theorem Chart.existsUnique_extension {S : Type*} [CommRing S] [Algebra k S] (ρ : R →ₐ[k] S) (τ : R →ₐ[k] MvPowerSeries (Fin d) k) {I : Ideal R}
    (l : I ≤ (maximalIdeal _).comap τ) (dense : ∀ N g, ∃ a, ρ a - g ∈ I.map ρ ^ N) (cont : ∀ N a, ρ a ∈ I.map ρ ^ N → a ∈ I ^ N) :
    ∃! σ : S →ₐ[k] MvPowerSeries (Fin d) k, ∀ a, σ (ρ a) = τ a := by
  have (N : ℕ) : ∃ σ : S →ₐ[k] _ ⧸ maximalIdeal (MvPowerSeries (Fin d) k) ^ N, ∀ a g, ρ a - g ∈ I.map ρ ^ N → σ g = Ideal.Quotient.mk _ (τ a) := by
    let u := (Ideal.Quotient.mkₐ k (I.map ρ ^ N)).comp ρ
    have su : Function.Surjective u := Ideal.Quotient.mk_surjective.forall.2 fun g => (dense N g).imp fun _ => Ideal.Quotient.eq.2
    refine ⟨(u.liftOfSurjective su ((Ideal.Quotient.mkₐ k _).comp τ) fun a m => ?_).comp (Ideal.Quotient.mkₐ k _), fun a g m => ?_⟩
    · exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.le_comap_pow τ N (Ideal.pow_right_mono l N (cont N a (Ideal.Quotient.eq_zero_iff_mem.1 m))))
    · rw [AlgHom.comp_apply, ← show u a = Ideal.Quotient.mkₐ k _ g from Ideal.Quotient.eq.2 m]; exact u.liftOfSurjective_apply ..
  choose σ e using this
  refine existsUnique_of_exists_of_unique ⟨IsAdicComplete.liftAlgHom _ σ fun {M N} le => AlgHom.ext fun g => ?_, fun a => ?_⟩ fun σ σ' e e' => ?_
  · obtain ⟨a, m⟩ := dense N g
    rw [AlgHom.comp_apply, e N a g m, e M a g (Ideal.pow_le_pow_right le m)]; rfl
  · exact eq_of_forall_pow fun N => Ideal.Quotient.eq.1 (by rw [IsAdicComplete.mk_liftAlgHom, e N a _ (by simp)])
  · refine AlgHom.ext fun g => eq_of_forall_pow fun N => ?_
    obtain ⟨a, m⟩ := dense N g
    have (σ : S →ₐ[k] _) (e : ∀ a, σ (ρ a) = τ a) : σ (ρ a - g) ∈ maximalIdeal _ ^ N :=
      Ideal.le_comap_pow σ N (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun b m => by simpa only [Ideal.mem_comap, e] using l m) N m)
    simpa [e, e'] using sub_mem (this σ' e') (this σ e)

end RamanujanBound.Formal
