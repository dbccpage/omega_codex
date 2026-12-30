import Gln.Motives.AbelianVarieties.Weights.Purity.PureParts
import Gln.Motives.AbelianVarieties.Weights.Purity.TopWeight

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Weights.Purity
open Weights.Statement Weights.Rep Weights.Field Module Filter Polynomial
attribute [local instance high] Classical.propDecidable

variable {ℓ : ℕ} [Fact ℓ.Prime] {K M k : Type} [Field K] [NumberField K] [Field M] [NumberField M]
  [Field k] [CharZero k] [IsAlgClosed k]

variable {V U : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup U] [Module k U]
  {ρ : Representation k (NumberFieldGaloisGroup K) V}

omit [CharZero k] [IsAlgClosed k] [NumberField K] in
theorem isGaloisRepK_of_linear [TopologicalSpace k] [IsTopologicalRing k] (h : IsNumberFieldGaloisRepresentation ρ)
    {τ : Representation k (NumberFieldGaloisGroup K) U} (L : End k V →ₗ[k] End k U) (e : ∀ σ, τ σ = L (ρ σ)) : IsNumberFieldGaloisRepresentation τ := by
  refine ⟨fun v l => ?_, h.2.mono fun v h σ i => by rw [e, h σ i, ← map_one ρ, ← e, map_one]⟩
  let b := finBasis k V
  have (σ : NumberFieldGaloisGroup K) : l (τ σ v) = ∑ i, b.end.repr (ρ σ) i * l (L (b.end i) v) := by
    conv_lhs => rw [e, ← b.end.sum_repr (ρ σ)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  simp only [this]
  refine continuous_finsetSum _ fun i _ => Continuous.mul ?_ continuous_const
  simpa [Matrix.stdBasis, LinearMap.toMatrix_apply] using h.1 (b i.2) (b.coord i.1)

theorem exists_graded (H : ∀ A B : Subrepresentation ρ, A ⋖ B →
      ∃ w : ℕ, ∀ᶠ v in cofinite, ∀ σ, IsFrobeniusAt v σ → IsPure A B σ ((ResidueFieldSize v : ℝ) ^ (w / 2 : ℝ))) :
    ∃ a : ℕ → NumberFieldGaloisGroup K → Multiset k, (∀ w, From ρ (a w)) ∧
      (∀ᶠ v in cofinite, ∀ σ, IsFrobeniusAt v σ → ∀ w : ℕ,
        a w σ = (spec ρ σ).filter fun z => Conj z (‖·‖ = (ResidueFieldSize v : ℝ) ^ (w / 2 : ℝ))) ∧
      ∀ᶠ n in atTop, a n = 0 ∧ spec ρ = ∑ w ∈ Finset.range n, a w := by
  obtain ⟨l, e, hl⟩ := exists_series ρ
  rw [e]
  clear e
  induction l using Multiset.induction with
  | empty => exact ⟨0, fun _ => .zero, .of_forall (by simp), .of_forall (by simp)⟩
  | cons b l ih =>
    obtain ⟨⟨-, sb, A, B, hAB, mem⟩, hl⟩ := Multiset.forall_mem_cons.1 hl
    obtain ⟨u, hu⟩ := H A B hAB
    obtain ⟨a, sa, eq, sum⟩ := ih hl
    refine ⟨fun w => (if u = w then b else 0) + a w, fun w => .add (by split_ifs; exacts [sb, .zero]) (sa w), ?_, ?_⟩
    · filter_upwards [eq, hu] with v eq hu σ f w
      have hb (z) (hz : z ∈ b σ) : Conj z (‖·‖ = (ResidueFieldSize v : ℝ) ^ (u / 2 : ℝ)) := hu σ f z ((mem σ z).1 hz)
      simp only [Multiset.sum_cons, Pi.add_apply, Multiset.filter_add, eq σ f w, add_left_inj]
      split_ifs with e
      · exact (Multiset.filter_eq_self.2 fun z hz => e ▸ hb z hz).symm
      · refine (Multiset.filter_eq_nil.2 fun z hz c => e ?_).symm
        obtain ⟨x, h1, h2⟩ := ((hb z hz).and c).exists
        simpa using (Real.strictMono_rpow_of_base_gt_one (b := ResidueFieldSize v) (mod_cast two_le_norm_place v)).injective (h1.symm.trans h2)
    · filter_upwards [sum, eventually_gt_atTop u] with n h hn
      simp [hn.ne, hn, h.1, Finset.sum_add_distrib, h.2]

theorem small_part {Q : Place K → M[X]} {v : Place K} (mon : (Q v).Monic) (int : ∀ i, IsIntegral ℤ ((Q v).coeff i))
    (w i : ℕ) : IsIntegral ℤ ((part Q w v).coeff i) ∧
      ∀ e : M →+* ℂ, ‖e ((part Q w v).coeff i)‖ ≤ (ResidueFieldSize v : ℝ) ^ (w * (Q v).natDegree + (Q v).natDegree) := by
  have m : (part Q w v).Monic := monic_weightPart _ _
  have dvd : part Q w v ∣ Q v := weightPart_dvd mon.ne_zero _
  obtain ⟨P, hP, eq⟩ := exists_int_multiple mon int
  refine ⟨isIntegral_trans _ (isIntegral_coeff_of_dvd P _ hP m (eq ▸ dvd) i), fun e => ?_⟩
  have two : (2 : ℝ) ≤ ResidueFieldSize v := mod_cast two_le_norm_place v
  have deg := natDegree_le_of_dvd dvd mon.ne_zero
  rw [← Polynomial.coeff_map, pow_add, pow_mul]
  refine (coeff_le_of_roots_le (B := (ResidueFieldSize v : ℝ) ^ w) i m (IsAlgClosed.splits _) fun z hz => ?_).trans
    (mul_le_mul (pow_le_pow_right₀ (one_le_pow₀ (by linarith)) ((Nat.sub_le _ _).trans deg)) ?_ (by positivity) (by positivity))
  · rw [hasWeight_part Q w v (by simp) e z hz, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (half_le_self w.cast_nonneg)
  · exact_mod_cast (Nat.choose_le_two_pow _ _).trans
      ((Nat.pow_le_pow_right two_pos deg).trans (Nat.pow_le_pow_left (two_le_norm_place v) _))

theorem weightDecomposition (H : SystemPurity ℓ) : WeightDecomposition ℓ := by
  intro K M _ _ _ _ d Q ρ h
  choose a sa eq sum using fun ι => exists_graded (H K M d Q ρ h ι)
  have ι₀ : M →+* PadicAlgCl ℓ := (IsAlgClosed.lift : M →ₐ[ℚ] PadicAlgCl ℓ).toRingHom
  have roots (ι) : ∀ᶠ v in cofinite, ∀ σ, IsFrobeniusAt v σ → ∀ w, a ι w σ = ((part Q w v).map ι).roots := by
    filter_upwards [eq ι, h.charpoly ι] with v eq ch σ f w
    rw [eq σ f, part, roots_weightPart, ← ch σ f]; rfl
  choose dim hdim using fun w => (sa ι₀ w).isSpec.card
  have ex (w ι) : ∃ τ : Representation (PadicAlgCl ℓ) (NumberFieldGaloisGroup K) (Fin (dim w) → PadicAlgCl ℓ),
      spec τ = a ι w ∧ IsNumberFieldGaloisRepresentation τ := by
    obtain ⟨v, h1, h2⟩ := ((roots ι).and (roots ι₀)).exists
    obtain ⟨σ, f⟩ := exists_isFrobeniusAt v
    obtain ⟨τ, L, e, hL⟩ := (sa ι w).exists_rep (σ := σ) (d := dim w) (by
      simp only [← hdim w σ, h1 σ f, h2 σ f, IsAlgClosed.card_roots_eq_natDegree, natDegree_map])
    exact ⟨τ, e, isGaloisRepK_of_linear (h.galois ι) L hL⟩
  choose τ hτ gal using ex
  have ch (ι) : ∀ᶠ v in cofinite, ∀ σ, IsFrobeniusAt v σ → ∀ w, (τ w ι σ).charpoly = (part Q w v).map ι := by
    filter_upwards [roots ι] with v e σ f w
    rw [charpoly_eq_prod, ← spec, hτ, e σ f]
    exact ((IsAlgClosed.splits _).eq_prod_roots_of_monic ((monic_weightPart _ _).map ι)).symm
  refine ⟨dim, τ, fun w => ⟨gal w, fun ι => (ch ι).mono fun v h σ f => h σ f w, w * d + d, ?_⟩, hasWeight_part Q, ?_⟩
  · obtain ⟨C, small⟩ := h.small
    filter_upwards [small, eventually_monic h] with v s m
    exact m.2 ▸ small_part m.1 (fun i => (s i).1) w
  filter_upwards [eventually_all.2 sum] with n sum
  have e (ι σ) : eigs (ρ ι σ) = ∑ w ∈ Finset.range n, eigs (τ w ι σ) := by
    simpa only [← hτ, Finset.sum_apply, spec] using congrFun (sum ι).2 σ
  have prod (ι σ) : (ρ ι σ).charpoly = ∏ w ∈ Finset.range n, (τ w ι σ).charpoly := by
    simp only [charpoly_eq_prod, e, ← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.prod_sum]
  refine ⟨by rw [← hdim n 1, (sum ι₀).1]; rfl, by simpa [card_eigs] using congrArg Multiset.card (e ι₀ 1), ?_, prod,
    fun ι σ => by simp only [trace_eq_sum, e, Multiset.sum_sum]⟩
  filter_upwards [ch ι₀, h.charpoly ι₀] with v ch ch'
  obtain ⟨σ, f⟩ := exists_isFrobeniusAt v
  exact Polynomial.map_injective ι₀ ι₀.injective (by simp only [← ch' σ f, prod, Polynomial.map_prod, ch σ f])

end Weights.Purity
