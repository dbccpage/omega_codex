import Gln.GaussianModel.SteinbergForms.Minors.Graph.Main
import Gln.GaussianModel.SteinbergForms.Minors.MatchingCount
import Gln.GaussianModel.SteinbergForms.Minors.FiniteRank.StepFunctions

noncomputable section
namespace SteinbergForms.Minors
open Finset Filter Topology MeasureTheory Equiv
open ExteriorAlgebra (algebraMapInv)

variable [Datum] {ι κ α : Type} {e : LeafGroup → ℝ}

theorem theta_apply (a b : ι) (K g v p) :
    theta a b K g v p = ∑ q ∈ cosets, K (g a) (q.out⁻¹ • g b) * algebraMapInv (graphClass a b q.out p [v]) := by simp [theta, series]

variable [Fintype ι] [Fintype κ] {M : Mesh (ι × Fin 2) (Fin (m + 1))} {χ : Poly ι →ₗ[ℝ] ℝ}

theorem HasNumbers.exists_steps {p : κ × Fin 2 → ι} {k} (h : HasNumbers χ p k) (cycle : IsCycle χ) (ne : ∀ i, p (i, 0) ≠ p (i, 1)) (fits : ∀ e, M.Fits e) :
    ∃ 𝒮, HasSmall 𝒮 ∧ ∀ s : Set LeafGroup →₀ ℝ, (∀ U ∈ s.support, U ∈ 𝒮 ∧ IsOpen U ∧ IsCompact (closure U)) → ∃ x ∈ families M (Fintype.card κ * (2 * m)),
      x.1 = ∏ i, theta (p (i, 0)) (p (i, 1)) (kernel (steps s)) ∧
        (-1) ^ Fintype.card κ * χ x.2 = ∑ᶠ U : κ → s.support, (∏ i, s (U i)) * ∫ u in .pi .univ fun i => (U i).1, k u := by
  classical
  obtain ⟨𝒮, small, h⟩ := h
  refine ⟨_, small.inter (.of_eventually (𝒮 := {U | Sparse (graphSpread ⊔ ℓ * horizon * ℓ * (ℓ * horizon * ℓ)) U}) (eventually_sparse _)), fun s mem => ?_⟩
  let e (i) (U : s.support) : Edge ι := have h := mem U U.2
    ⟨_, _, ne i, U, h.2.1.measurableSet, h.2.2, h.1.2.mono le_sup_left le_rfl⟩
  choose t q fam one eq using fun i (U : s.support) => exists_family fits (e i U) ((mem U U.2).1.2.mono le_sup_right le_rfl)
  refine ⟨_, prod_mem_families (s := univ) fun i _ => sum_mem (t := univ) fun U _ => Submodule.smul_mem _ (s U.1) (fam i U), ?_, ?_⟩
  · rw [Prod.fst_prod]
    refine prod_congr rfl fun i _ => funext₃ fun g v x => ?_
    simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, theta_apply, kernel_steps fun U m => (mem U m).2.2, smul_eq_mul, mul_sum, sum_mul,
      ← sum_coe_sort s.support, mul_assoc]
    exact sum_comm
  simp only [Prod.snd_prod, Prod.snd_sum, Prod.smul_snd, Fintype.prod_sum, prod_smul, map_sum, map_smul, finsum_eq_sum_of_fintype, mul_sum]
  refine sum_congr rfl fun U _ => (mul_left_comm ..).trans (congrArg _ ?_)
  obtain ⟨top, low⟩ := h (fun i => e i (U i)) fun i => ⟨(mem _ (U i).2).1.1, rfl, rfl⟩
  have a := cycle.eq_zero_of_mem_verticalIdeal (x := (-1 : ℝ) ^ Fintype.card κ • ∏ i, t i (U i) - ∏ i, ∑ j ∈ Icc 1 (2 * m), (q i (U i) j).1 * divisor (e i (U i)) ^ j) <|
    Ideal.Quotient.eq.1 (by simp only [← card_univ, ← prod_const, ← prod_smul, neg_one_smul, map_prod, map_neg, eq, neg_neg])
  rw [map_sub, map_smul, sub_eq_zero, prod_univ_sum, map_sum, sum_eq_single_of_mem (fun _ => 2 * m) (by have := two_le_m; simp; omega)] at a
  · simpa [one, top] using! a
  intro j m n
  simp only [Fintype.mem_piFinset, mem_Icc] at m
  rw [prod_mul_distrib]; exact low _ (prod_mem fun _ _ => Subtype.prop _) j m ((Function.ne_iff.1 n).imp fun i => (m i).2.lt_of_ne)

theorem IsFinite.exists_relation (h : IsFinite e) : ∃ r > 0, ∃ c : Perm (Fin r) → ℝ, c ≠ 0 ∧ ∀ χ (k : Perm (Fin r) → (Fin r → LeafGroup) → ℝ), IsCycle χ →
    (∀ π, HasNumbers χ (fun i => ![Sum.inl i.1, .inr (π i.1)] i.2) (k π)) → (∀ π, Measurable (k π) ∧ ∃ C, ∀ u, |k π u| ≤ C) →
      ∑ π, c π * ∫ u, (∏ i, e (u i)) * k π u = 0 := by
  classical
  obtain ⟨f, K, rank, bump, near, lim⟩ := h.out
  obtain ⟨a, eq⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 rank
  let W : Option (a.support × Option cosets) → BoundedContinuousFunction LeafGroup ℝ
    | none => 0 | some (w, none) => w.1.1 | some (w, some q) => w.1.2.compContinuous ⟨_, continuous_const_smul q.1.out⁻¹⟩
  obtain ⟨r, pos, rel⟩ := exists_negligible (w := W) (K := K.curry) (fun i => (bump i).2) (fun g g' => lim.tendsto_at (g, g')) fun q m => by
    convert sum_mem (t := univ) fun w _ => Submodule.smul_mem _ (a w.1)
      (Submodule.subset_span (Set.mem_range_self (f := fun (k : _ × _) g g' => W k.1 g * W k.2 g') (some (w, none), some (w, some ⟨q, m⟩)))) using 1
    ext; simp [← eq, W, Finsupp.sum, ← sum_attach a.support]
  have le (g) : |K g| ≤ ∑ w ∈ a.support, |a w| * (‖w.1‖ * ‖w.2‖) := by
    grw [← eq, Finsupp.sum, Finset.sum_apply, abs_sum_le_sum_abs]; simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    gcongr <;> exact BoundedContinuousFunction.norm_coe_le_norm (β := ℝ) ..
  obtain ⟨M, fits⟩ := (eventually_all.2 (eventually_fits m (J := (Fin r ⊕ Fin r) × Fin 2))).exists
  obtain ⟨c, n, y, vert, small⟩ := rel M fits
  refine ⟨r, pos, c, n, fun χ k cycle num tame => ?_⟩
  choose 𝒮 has step using fun π => (num π).exists_steps cycle (by simp) fits
  obtain ⟨s, mem, near, lim⟩ := exists_steps (𝒮 := univ.inf 𝒮) (K := K.curry) h.integrable bump near lim
    (inf_induction (p := HasSmall) (.of_eventually (by simp)) (fun _ a _ => a.inter) fun π _ => has π)
  choose x fam fst snd using fun i π => step π (s i) fun U m => (mem i U m).imp_left (inf_le (f := 𝒮) (mem_univ π) ·)
  obtain ⟨d, e⟩ : ∃ d, r * (2 * m) = d + 1 := Nat.exists_eq_add_of_le' (by nlinarith [two_le_m])
  simp only [Fintype.card_fin, e] at fam vert snd
  have t := cycle.bounded.tendsto (L := atTop) (fun i => sub_mem (sum_mem (t := univ) fun π _ => Submodule.smul_mem _ (c π) (fam i π)) (vert i).1) fun v p => by
    have k (π : Perm (Fin r)) := tendsto_prod_sub (l := atTop.comap Prod.fst)
      (a := fun i (q : ℕ × _) => theta (Sum.inl i) (.inr (π i)) (kernel (steps (s q.1))) q.2 v p) (b := fun i q => theta (Sum.inl i) (.inr (π i)) K.curry q.2 v p)
      (fun i => by
        simpa [theta_apply, sub_mul] using tendsto_finsetSum cosets fun q _ => (lim.comp (x := atTop.comap Prod.fst) (f := fun x : ℕ × (Fin r ⊕ Fin r → LeafGroup) =>
          (x.1, x.2 (.inl i), q.out⁻¹ • x.2 (.inr (π i)))) (tendsto_comap_iff.2 tendsto_comap)).mul_const (algebraMapInv (graphClass (Sum.inl i) (.inr (π i)) q.out p [v])))
      (fun i => ⟨_, fun _ => by rw [theta_apply]; exact norm_sum_le_of_le (E := ℝ) _ fun q _ => norm_mul_le_of_le (le _) le_rfl⟩) univ
    simpa [Prod.fst_sum, fst, mul_sub, theta] using (tendsto_finsetSum univ fun π _ => (k π).const_mul (c π)).sub (small v p)
  refine tendsto_nhds_unique (tendsto_finsetSum _ fun π _ => (tendsto_integral_prod (fun i => integrable_steps fun U m => (mem i U m).2) h.integrable near
    (tame π).1 (tame π).2).const_mul (c π)) (mul_zero ((-1 : ℝ) ^ r) ▸ (t.const_mul _).congr fun i => ?_)
  simp [cycle.eq_zero_of_mem_verticalIdeal (vert i).2, Prod.snd_sum, mul_sum, mul_left_comm _ (c _), snd, integral_steps (fun U m => (mem i U m).2) (tame _).1 (tame _).2]

end SteinbergForms.Minors
