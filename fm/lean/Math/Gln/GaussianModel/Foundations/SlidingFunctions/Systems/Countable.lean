import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Module
import Gln.GaussianModel.Foundations.Motives.Arithmetic.Main

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Systems.Proof
open GaussianFoundations.Motives Filter Set Submodule NumberField Metric
open scoped Classical Nat
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

theorem exists_least (n B : ℕ) : ∃ N₀ : Subgroup GalQ, IsOpen (N₀ : Set GalQ) ∧
    ∀ N : Subgroup GalQ, IsOpen (N : Set GalQ) → N.index ≤ n → (∀ p ≥ B, p.Prime → inertia p ≤ N) → N₀ ≤ N := by
  have F := finite_of_discr_bdd Qbar ((n ! * ∏ p ∈ .Ico 1 B, p) ^ n !)
  refine ⟨⨅ E ∈ F.toFinset, E.1.fixingSubgroup, ?_, fun N o i u => ?_⟩
  · simp only [Subgroup.coe_iInf]; exact isOpen_biInter_finset fun ⟨E, _⟩ _ => E.fixingSubgroup_isOpen
  have := finiteIndex_of_isOpen o
  obtain ⟨_, _, e⟩ := GalQ.fixedField_spec N.normalCore (N.normalCore.isOpen_of_isClosed_of_finiteIndex (N.normalCore_isClosed (N.isClosed_of_isOpen o)))
  generalize IntermediateField.fixedField N.normalCore = E at *
  have d : Module.finrank ℚ E ≤ n ! := by
    grw [IntermediateField.finrank_eq_fixingSubgroup_index, e, N.normalCore_eq_ker, Subgroup.index_ker, Subgroup.card_le_card_group, Nat.card_perm]
    exact Nat.factorial_le i
  have pos : 0 < n ! * ∏ p ∈ .Ico 1 B, p := mul_pos n.factorial_pos (Finset.prod_pos fun _ m => (Finset.mem_Ico.1 m).1)
  refine iInf₂_le_of_le ⟨E, inferInstance⟩ (F.mem_toFinset.2 ?_) (e.trans_le N.normalCore_le)
  change |discr E| ≤ _
  rw [Int.abs_eq_natAbs, Nat.cast_le]
  refine (Nat.le_of_dvd (pow_pos (mul_pos Module.finrank_pos (Nat.pos_of_mul_pos_left pos)) _) (Arithmetic.discr_dvd E (.Ico 1 B) fun p q h =>
    Finset.mem_Ico.2 ⟨q.pos, not_le.1 fun l => (inertia_le_iff_not_dvd E q).1 (e ▸ Subgroup.normal_le_normalCore.2 (u p l q)) h⟩)).trans ?_
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ d) _).trans (Nat.pow_le_pow_right pos d)

theorem exists_coset {d : GalQ → ℚ_[ℓ]} (c : Continuous d) (nz : d ≠ 0) {Z : Finset (GalQ → ℚ_[ℓ])} (l : ∀ g, (fun σ => d (σ * g)) ∈ span ℤ_[ℓ] Z) :
    ∃ (N : Subgroup GalQ) (σ : GalQ), IsOpen (N : Set GalQ) ∧ N.index ≤ ℓ ^ Z.card ∧ kernel d ≤ N ∧ ∀ g ∈ N, d (σ * g) ≠ 0 := by
  obtain ⟨τ, -, max⟩ := isCompact_univ.exists_isMaxOn univ_nonempty c.norm.continuousOn
  rw [isMaxOn_univ_iff] at max
  have pos : 0 < ‖d τ‖ := let ⟨σ, n⟩ := Function.ne_iff.1 nz; (norm_pos_iff.2 n).trans_le (max σ)
  obtain ⟨N, mem⟩ : ∃ N : Subgroup GalQ, ∀ g, g ∈ N ↔ ∀ σ, d (σ * g) ∈ ball (d σ) ‖d τ‖ := ⟨kernel fun σ => ball (d σ) ‖d τ‖,
    fun g => forall_congr' fun σ => ⟨fun e => e.le (mem_ball_self pos), fun m => (IsUltrametricDist.ball_eq_of_mem m).symm⟩⟩
  obtain ⟨s, le, b, -, e⟩ := Arithmetic.exists_subfamily _ (span_le.2 (range_subset_iff.2 l))
  choose a e using fun g => (mem_span_range_iff_exists_fun _).1 (e.ge (subset_span ⟨g, rfl⟩))
  replace e g σ : d (σ * g) = ∑ i, a g i • d (σ * b i) := by simpa using (congrFun (e g) σ).symm
  have inj : Function.Injective fun (x : GalQ ⧸ N) i => (a x.out i).toZMod := fun x y h => by
    rw [← x.out_eq', ← y.out_eq', QuotientGroup.eq, mem]
    refine (mul_right_surjective x.out).forall.2 fun σ => ?_
    rw [mul_assoc, mul_inv_cancel_left, mem_ball_iff_norm, e, e, ← Finset.sum_sub_distrib, ← mem_ball_zero_iff]
    refine (IsUltrametricDist.ball_openAddSubgroup ℚ_[ℓ] pos).sum_mem fun i _ => mem_ball_zero_iff.2 ?_
    grw [← sub_smul, Algebra.smul_def, norm_mul, max (σ * b i)]
    exact mul_lt_of_lt_one_left pos (PadicInt.mem_nonunits.1 (PadicInt.ker_toZMod.le ((RingHom.sub_mem_ker_iff _).2 (congrFun h i).symm)))
  have := Finite.of_injective _ inj; have := N.finiteIndex_of_finite_quotient
  refine ⟨N, τ, N.isOpen_of_isClosed_of_finiteIndex ?_, (Nat.card_le_card_of_injective _ inj).trans (by simpa using Nat.pow_le_pow_right hℓ.out.pos le),
    fun g m => (mem g).2 fun σ => m σ ▸ mem_ball_self pos, fun g m z => by simpa [z] using (mem g).1 m τ⟩
  convert isClosed_iInter fun σ => (IsUltrametricDist.isClosed_ball (d σ) ‖d τ‖).preimage (c.comp (continuous_const_mul σ))
  ext; simp [mem]

theorem countable [Densities] : {f | ∃ (k : IntermediateField ℚ Qbar) (_ : NumberField k) (S : System k ℓ), S.f = f}.Countable := by
  choose N o least using fun n B => exists_least (ℓ ^ (n + n)) B
  have _ n B := (N n B).quotient_finite_of_isOpen (o n B)
  let F {n B} (x : GalQ ⧸ N n B) (p : ℕ) := Classical.epsilon fun σ : GalQ => x = σ ∧ IsFrobenius p σ
  let A n B (p : GalQ ⧸ N n B → ℕ) (a : GalQ ⧸ N n B → ℤ) := {f : GalQ → ℚ_[ℓ] | Continuous f ∧ (∀ p ≥ B, p.Prime → IsGood ℓ f p) ∧
    (∀ x, x = F x (p x) ∧ f (F x (p x)) = a x) ∧ ∃ Z : Finset (GalQ → ℚ_[ℓ]), Z.card = n ∧ ∀ g, (fun σ => f (σ * g)) ∈ span ℤ_[ℓ] Z}
  refine (countable_iUnion fun n => countable_iUnion fun B => countable_iUnion fun p => countable_iUnion fun a =>
    Subsingleton.countable (s := A n B p a) ?one).mono ?_
  case one =>
    rintro f ⟨c, u, v, Z, e, l⟩ f' ⟨c', u', v', Z', e', l'⟩
    by_contra ne
    obtain ⟨H, σ, o, i, k, z⟩ := exists_coset (d := f - f') (c.sub c') (sub_ne_zero.2 ne) (Z := Z ∪ Z')
      fun g => Submodule.sub_mem _ (span_mono (by simp) (l g)) (span_mono (by simp) (l' g))
    refine z _ (least n B H o (i.trans (Nat.pow_le_pow_right hℓ.out.pos ((Z.card_union_le Z').trans (by omega))))
      (fun p l q => ((u p l q).comp₂ (u' p l q) (· - ·)).3.trans k) (QuotientGroup.eq.1 (v σ).1)) ?_
    rw [mul_inv_cancel_left, Pi.sub_apply, (v _).2, (v' _).2, sub_self]
  rintro _ ⟨k, _, S, rfl⟩
  obtain ⟨B, u⟩ := eventually_atTop.1 S.isTrace.good
  obtain ⟨_, b, h⟩ := exists_basis S
  obtain ⟨Z, e⟩ : S.module.FG := h.2 ▸ fg_span (finite_range _)
  obtain ⟨_, s⟩ := S.isTrace.small
  have (x : GalQ ⧸ N Z.card B) : ∃ p, ∃ a : ℤ, x = F x p ∧ S.f (F x p) = a := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨σ, ⟨p, -, s, f⟩, m⟩ := (Densities.chebotarev s).exists_mem_open ((o Z.card B).preimage (continuous_const_mul g⁻¹)) ⟨g, by simp⟩
    have ⟨e, f⟩ := Classical.epsilon_spec (p := fun σ : GalQ => (g : GalQ ⧸ N Z.card B) = σ ∧ IsFrobenius p σ) ⟨σ, QuotientGroup.eq.2 m, f⟩
    exact ⟨p, (s _ f).imp fun _ h => ⟨e, h.1⟩⟩
  choose p a v using this
  simp only [mem_iUnion]
  exact ⟨_, B, p, a, S.continuous_f, u, v, Z, rfl, fun g => e.ge (subset_span ⟨g, rfl⟩)⟩

end GaussianFoundations.SlidingFunctions.Systems.Proof
