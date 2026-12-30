import Gln.Results.Clauses.AbelianVarieties.Statements.HomomorphismSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms.AbsoluteValuesIntegrality
open Polynomial Filter

variable {ℓ : ℕ} [Fact ℓ.Prime]

def size {d : ℕ} (w : Multiset (PadicAlgCl ℓ)) (c : Fin d → ℚ_[ℓ]) : ℝ :=
  ‖(w.map fun z => ∑ i, algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (c i) * z ^ (i : ℕ)).prod‖

theorem continuous_size {d : ℕ} (w : Multiset (PadicAlgCl ℓ)) : Continuous (size (d := d) w) := by
  refine continuous_norm.comp (continuous_multiset_prod _ fun z _ => continuous_finsetSum _ fun i _ => ?_)
  exact ((continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp (continuous_apply i)).mul continuous_const

theorem size_smul {d : ℕ} (w : Multiset (PadicAlgCl ℓ)) (b : ℚ_[ℓ]) (c : Fin d → ℚ_[ℓ]) :
    size w (fun i => b * c i) = ‖algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) b‖ ^ w.card * size w c := by
  unfold size
  rw [← norm_pow, ← norm_mul]
  simp only [map_mul, mul_assoc, ← Finset.mul_sum]
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]

theorem extend (w w' : Multiset (PadicAlgCl ℓ)) (hc : w.card = w'.card)
    (h : ∀ F : ℤ[X], ‖(w.map fun z => aeval z F).prod‖ = ‖(w'.map fun z => aeval z F).prod‖) (F : ℚ_[ℓ][X]) :
    ‖(w.map fun z => aeval z F).prod‖ = ‖(w'.map fun z => aeval z F).prod‖ := by
  have hZ : ∀ (d : ℕ) (c : Fin d → ℤ), size w (fun i => (c i : ℚ_[ℓ])) = size w' (fun i => (c i : ℚ_[ℓ])) := by
    intro d c
    have := h (∑ i, C (c i) * X ^ (i : ℕ))
    simpa [size, map_sum] using this
  have hQ : ∀ (d : ℕ) (c : Fin d → ℚ), size w (fun i => (c i : ℚ_[ℓ])) = size w' (fun i => (c i : ℚ_[ℓ])) := by
    intro d c
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) c
    choose e he using hb
    have hb0 : ((b : ℤ) : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero b
    have h1 : (fun i => (e i : ℚ_[ℓ])) = fun i => ((b : ℤ) : ℚ_[ℓ]) * (c i : ℚ_[ℓ]) := by
      funext i
      have h2 : ((e i : ℚ)) = ((b : ℤ) : ℚ) * c i := by simpa using he i
      exact_mod_cast congrArg (fun x : ℚ => (x : ℚ_[ℓ])) h2
    have h3 := hZ d e
    rw [h1, size_smul, size_smul, hc] at h3
    exact mul_left_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2 ((_root_.map_ne_zero _).2 hb0))) h3
  have hP : ∀ d : ℕ, size (d := d) w = size w' := fun d =>
    (DenseRange.piMap fun _ : Fin d => Padic.denseRange_ratCast ℓ).equalizer (continuous_size w) (continuous_size w') (funext fun c => hQ d c)
  have h4 := congrFun (hP (F.natDegree + 1)) fun i => F.coeff i
  unfold size at h4
  simp only [aeval_eq_sum_range, Algebra.smul_def, Finset.sum_range]
  exact h4

theorem cancel (u w w' : Multiset (PadicAlgCl ℓ))
    (h : ∀ F : ℚ_[ℓ][X], ‖((u + w).map fun z => aeval z F).prod‖ = ‖((u + w').map fun z => aeval z F).prod‖) (F : ℚ_[ℓ][X]) :
    ‖(w.map fun z => aeval z F).prod‖ = ‖(w'.map fun z => aeval z F).prod‖ := by
  classical
  have hcont : ∀ v : Multiset (PadicAlgCl ℓ), Continuous fun s : ℚ_[ℓ] => ‖(v.map fun z => aeval z F + algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) s).prod‖ := fun v =>
    continuous_norm.comp (continuous_multiset_prod _ fun z _ => continuous_const.add (continuous_algebraMap _ _))
  have hfin : (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) ⁻¹' ((u.map fun z => -aeval z F).toFinset : Set (PadicAlgCl ℓ))).Finite :=
    (Finset.finite_toSet _).preimage (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective.injOn
  have heq := Continuous.ext_on (dense_univ.sdiff_finite hfin) (hcont w) (hcont w') fun s hs => by
    have h1 := h (F + C s)
    simp only [Multiset.map_add, Multiset.prod_add, norm_mul, map_add, aeval_C] at h1
    refine mul_left_cancel₀ (norm_ne_zero_iff.2 (Multiset.prod_ne_zero fun h0 => hs.2 ?_)) h1
    obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.1 h0
    simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_map]
    exact ⟨z, hz, by linear_combination -hz0⟩
  simpa using congrFun heq 0

theorem eq_of_sizes (n : ℕ) : ∀ P Q : ℚ_[ℓ][X], P.Monic → Q.Monic → P.natDegree = n → Q.natDegree = n →
    (∀ F : ℚ_[ℓ][X], ‖((P.aroots (PadicAlgCl ℓ)).map fun z => aeval z F).prod‖ = ‖((Q.aroots (PadicAlgCl ℓ)).map fun z => aeval z F).prod‖) → P = Q := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P Q hP hQ dP dQ h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hP.natDegree_eq_zero.1 dP, hQ.natDegree_eq_zero.1 dQ]
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero (PadicAlgCl ℓ) P (by rw [degree_eq_natDegree hP.ne_zero, dP]; exact_mod_cast hn.ne')
  have hzi : IsIntegral ℚ_[ℓ] z := ⟨P, hP, hz⟩
  have hm := minpoly.monic hzi
  have h1 := h (minpoly ℚ_[ℓ] z)
  rw [Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨z, mem_aroots.2 ⟨hP.ne_zero, hz⟩, minpoly.aeval _ _⟩), norm_zero, eq_comm, norm_eq_zero,
    Multiset.prod_eq_zero_iff] at h1
  obtain ⟨y, hy, hy0⟩ := Multiset.mem_map.1 h1
  have hmy : minpoly ℚ_[ℓ] z = minpoly ℚ_[ℓ] y := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hzi) hy0 hm
  obtain ⟨P', rfl⟩ := minpoly.dvd ℚ_[ℓ] z hz
  obtain ⟨Q', rfl⟩ : minpoly ℚ_[ℓ] z ∣ Q := hmy ▸ minpoly.dvd ℚ_[ℓ] y (mem_aroots.1 hy).2
  have hP' := hm.of_mul_monic_left hP
  have hQ' := hm.of_mul_monic_left hQ
  rw [hm.natDegree_mul hP'] at dP
  rw [hm.natDegree_mul hQ'] at dQ
  have hpos := minpoly.natDegree_pos hzi
  rw [aroots_mul hP.ne_zero, aroots_mul hQ.ne_zero] at h
  rw [ih P'.natDegree (by omega) P' Q' hP' hQ' rfl (by omega) (cancel _ _ _ h)]

theorem exists_far (N : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ w : Multiset (PadicAlgCl ℓ), w.card ≤ N → ∃ t : ℕ, ∀ z ∈ w, δ ≤ ‖(t : PadicAlgCl ℓ) - z‖ := by
  classical
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ s t : Fin (N + 1), s ≠ t → ε < ‖((s : ℕ) : PadicAlgCl ℓ) - ((t : ℕ) : PadicAlgCl ℓ)‖ := by
    simp only [eventually_all]
    intro s t hst
    exact mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (norm_pos_iff.2 (sub_ne_zero.2 fun h => hst (Fin.ext (Nat.cast_injective h)))))
  obtain ⟨ε, hsep, hε⟩ := (hev.and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε
  refine ⟨ε / 2, by positivity, fun w hw => ?_⟩
  by_contra hcon
  push Not at hcon
  choose f hf hlt using hcon
  have hinj : Function.Injective fun t : Fin (N + 1) => f t := by
    intro s t hst
    by_contra hne
    have h1 := hsep s t hne
    have h2 := norm_sub_le (((s : ℕ) : PadicAlgCl ℓ) - f s) (((t : ℕ) : PadicAlgCl ℓ) - f t)
    have h3 : f s = f t := hst
    have h4 := hlt s
    have h5 := hlt t
    rw [h3] at h2 h4
    rw [sub_sub_sub_cancel_right] at h2
    linarith
  have h6 := Finset.card_le_card_of_injOn (s := Finset.univ) (t := w.toFinset) (fun t : Fin (N + 1) => f t)
    (fun t _ => Multiset.mem_toFinset.2 (hf t)) hinj.injOn
  have h7 := w.toFinset_card_le
  rw [Finset.card_univ, Fintype.card_fin] at h6
  omega

theorem pow_le_norm_prod (δ : ℝ) (hδ : 0 ≤ δ) (w : Multiset (PadicAlgCl ℓ)) (h : ∀ z ∈ w, δ ≤ ‖z‖) : δ ^ w.card ≤ ‖w.prod‖ := by
  induction w using Multiset.induction_on with
  | empty => simp
  | cons a w ih =>
    rw [Multiset.card_cons, Multiset.prod_cons, norm_mul, pow_succ']
    exact mul_le_mul (h a (Multiset.mem_cons_self _ _)) (ih fun z hz => h z (Multiset.mem_cons_of_mem hz)) (by positivity) (norm_nonneg _)

theorem norm_le_one (w : Multiset (PadicAlgCl ℓ)) (h : ∀ t k : ℕ, ‖(w.map fun z => (t : PadicAlgCl ℓ) - z ^ k).prod‖ ≤ 1) : ∀ a ∈ w, ‖a‖ ≤ 1 := by
  intro a ha
  by_contra hlt
  push Not at hlt
  obtain ⟨v, rfl⟩ := Multiset.exists_cons_of_mem ha
  obtain ⟨δ, hδ, hfar⟩ := exists_far (ℓ := ℓ) v.card
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 + (δ ^ v.card)⁻¹) hlt
  obtain ⟨t, ht⟩ := hfar (v.map (· ^ k)) (by simp)
  have h1 := pow_le_norm_prod δ hδ.le (v.map fun z => (t : PadicAlgCl ℓ) - z ^ k) (by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
    exact ht _ (Multiset.mem_map_of_mem _ hz))
  rw [Multiset.card_map] at h1
  have h2 := h t k
  rw [Multiset.map_cons, Multiset.prod_cons, norm_mul] at h2
  have h3 : ‖(t : PadicAlgCl ℓ)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ t
  have h4 := norm_sub_norm_le (a ^ k) (t : PadicAlgCl ℓ)
  rw [norm_pow, norm_sub_rev] at h4
  have h5 : 0 < δ ^ v.card := by positivity
  have h6 : (δ ^ v.card)⁻¹ < ‖(t : PadicAlgCl ℓ) - a ^ k‖ := by linarith
  have h7 := mul_lt_mul_of_pos_right h6 h5
  rw [inv_mul_cancel₀ h5.ne'] at h7
  have h8 := mul_le_mul_of_nonneg_left h1 (norm_nonneg ((t : PadicAlgCl ℓ) - a ^ k))
  linarith

theorem norm_coeff_le_one (w : Multiset (PadicAlgCl ℓ)) (h : ∀ a ∈ w, ‖a‖ ≤ 1) (i : ℕ) : ‖(w.map fun a => X - C a).prod.coeff i‖ ≤ 1 := by
  induction w using Multiset.induction_on generalizing i with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs <;> simp
  | cons a w ih =>
    have ih := ih fun z hz => h z (Multiset.mem_cons_of_mem hz)
    have h1 : ‖-(a * (w.map fun a => X - C a).prod.coeff i)‖ ≤ 1 := by
      rw [norm_neg, norm_mul]
      exact mul_le_one₀ (h a (Multiset.mem_cons_self _ _)) (norm_nonneg _) (ih i)
    rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, coeff_sub, coeff_C_mul, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ h1)
    cases i with
    | zero => simp
    | succ i => rw [coeff_X_mul]; exact ih i

theorem mem_range_intCast (c : ℚ) (h : ∀ (p : ℕ) [Fact p.Prime], ‖(c : ℚ_[p])‖ ≤ 1) : c ∈ Set.range (Int.castRingHom ℚ) := by
  by_cases hd : c.den = 1
  · exact ⟨c.num, Rat.coe_int_num_of_den_eq_one hd⟩
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hd
  haveI := Fact.mk hp
  have h1 := PadicInt.isUnit_iff.1 (PadicInt.isUnit_den c (h p))
  have h2 := (PadicInt.norm_int_lt_one_iff_dvd (p := p) (c.den : ℤ)).2 (Int.natCast_dvd_natCast.2 hdvd)
  rw [Int.cast_natCast] at h2
  exact absurd h1 h2.ne

end MainClauses.AbelianCuspForms.AbsoluteValuesIntegrality

namespace MainClauses.AbelianCuspForms
open Polynomial

theorem sizes : St_sizes := by
  intro ℓ _ P Q hP hQ hd h
  refine AbsoluteValuesIntegrality.eq_of_sizes Q.natDegree P Q hP hQ hd rfl (AbsoluteValuesIntegrality.extend _ _ ?_ h)
  rw [IsAlgClosed.card_aroots_eq_natDegree, IsAlgClosed.card_aroots_eq_natDegree, hd]

theorem integral : St_integral := by
  intro P H hP h
  refine (mem_lifts P).1 ((lifts_iff_coeff_lifts P).2 fun i => AbsoluteValuesIntegrality.mem_range_intCast _ fun p _ => ?_)
  have h1 := AbsoluteValuesIntegrality.norm_le_one (P.aroots (PadicAlgCl p)) fun t k => by
    have h2 := h p ((t : ℤ[X]) - X ^ k)
    simp only [map_sub, map_natCast, map_pow, aeval_X] at h2
    rw [← h2]
    exact IsUltrametricDist.norm_intCast_le_one _ _
  have h3 := AbsoluteValuesIntegrality.norm_coeff_le_one _ h1 i
  rw [aroots_def, prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hP.map _) IsAlgClosed.card_roots_eq_natDegree, coeff_map] at h3
  rw [← PadicAlgCl.norm_extends p]
  simpa using h3

end MainClauses.AbelianCuspForms
