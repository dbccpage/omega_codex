import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.ClassCount.TwistedCocycleModule
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Modules.Defs

namespace SteinbergForms.Definite.Wang.Twisted
open Minors SteinbergForms.Unitary Building Finset Filter Topology MeasureTheory Module Equiv Definite.Count
open ExteriorAlgebra (algebraMapInv)
variable [Datum] {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] {e : LeafGroup → ℝ} {f : ℕ → LeafGroup → ℝ} {K : LeafGroup × LeafGroup → ℝ} {r : ℕ}

theorem exists_cup {col : Fin r ⊕ Fin r → _} {M : Mesh _ (Fin (m + 1))} (cl : ∀ (i j : Fin r) g, IsClass M mats (2 * m) fun δ => series (Sum.inl i) (.inr j) K.curry (δ • g))
    (mem : ∀ i j p l, (series (.inl i) (.inr j) K.curry · p l) ∈ coreForms col {.inl i, .inr j}) (π : Perm (Fin r)) (s : Finset (Fin r)) :
    ∃ z : (Fin r ⊕ Fin r → LeafGroup) → _, (∀ g, IsClass M mats (#s * (2 * m)) fun δ => z (δ • g)) ∧ (∀ p l, (z · p l) ∈ coreForms col (s.disjSum (s.image π))) ∧
      ∀ g p v, algebraMapInv (z g p [v]) = ∏ i ∈ s, algebraMapInv (series (.inl i) (.inr (π i)) K.curry g p [v]) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ l => if l.length = 1 then 1 else 0, fun _ => by simpa using isClass_one, fun _ _ => Submodule.subset_span ⟨1, ?_, _, funext fun _ => one_smul ..⟩, by simp⟩
    refine le_core ((Submodule.span_singleton_le_iff_mem ..).2 ⟨⟨fun _ _ _ => rfl, fun _ _ _ => rfl, continuous_const⟩, ⟨1, by simp⟩, by simp, by simp, fun _ _ _ _ => rfl⟩)
      (fun s => (Submodule.span_singleton_le_iff_mem ..).2 (Submodule.subset_span (funext fun _ => ?_))) (Submodule.mem_span_singleton_self 1)
    simp only [mean_apply, Pi.one_apply, sum_option_zmod_const]; exact inv_smul_smul₀ (by positivity) _
  | insert i s new ih =>
    obtain ⟨z, a, b, c⟩ := ih
    refine ⟨fun g p => cup (z g p) (series (.inl i) (.inr (π i)) K.curry g p), fun g => ?_, fun p l => cup_mem_fun fun _ t k _ => ?_, by simp [cup, c, new, mul_comm]⟩
    · rw [card_insert_of_notMem new, add_one_mul]
      exact (a g).cup (cl _ _ g)
    convert mul_mem_coreForms (b p _) (T := {.inl i, .inr (π i)}) ?_ (by simpa) using 2
    · ext (_ | _) <;> simp
    exact mem _ _ p (t :: k)

theorem exists_negligible {U} (Q : Turns U) (h : Approx e f K) (symm : ∀ u, e u⁻¹ = e u) {t : Q.ι → Move} (k : ∀ j, (t j).Fixes K) (eq : ∀ j, (t j).h = Full.toAddr (Q.h j)) :
    ∃ r > 0, ∀ M : Mesh _ (Fin (m + 1)), (∀ e, M.Fits e) → ∃ c : Perm (Fin r) → ℝ, Count.Acts (n ^ 2 * finrank ℝ (Q.steinberg e) + 1) c ∧
      (fun g v p => ∑ π, c π * ∏ i, theta (Sum.inl i) (.inr (π i)) (twisted K t).curry g v p) ∈ negligible M (r * (2 * m)) := by
  obtain ⟨r, many, pos⟩ := ((eventually_relation (n ^ 2 * finrank ℝ (Q.steinberg e))).and (eventually_gt_atTop 0)).exists
  refine ⟨r, pos, fun M fits => ?_⟩
  let col : Fin r ⊕ Fin r → _ := Sum.elim (fun _ => columns (twisted K t)) fun _ => columns (twisted (K ∘ Prod.swap) (t · |>.inv))
  obtain ⟨A, faithful, _, onto, harm⟩ := Twisted.exists_coeffs (col := col) (μ := finrank ℝ (Q.steinberg e)) (K := Sum.elim (fun _ => K) fun _ => K ∘ Prod.swap)
    (f := Sum.elim (fun _ => f) fun _ i u => f i u⁻¹) (Sum.rec (fun _ => h.1) fun _ => h.swap) (Sum.rec (fun _ => columns_le k) fun _ => columns_le (k · |>.swap)) <|
    Sum.rec (fun _ => classBound_columns_twisted Q h k Q.inv (by simp [Move.inv, eq, Q.h_inv])) fun _ =>
      classBound_columns_twisted Q ⟨h.swap, h.integrable, h.near.congr fun i => (integral_inv_eq_self ..).symm.trans (by simp [symm])⟩ (k · |>.swap) (.refl _) (by simp [Move.inv, eq])
  choose z cl mem val using fun π => exists_cup (col := col) (fun _ _ => isClass_twisted h.1 Sum.inl_ne_inr fits) (fun _ _ => twisted_mem h.1 k Sum.inl_ne_inr rfl rfl) π univ
  simp only [card_univ, Fintype.card_fin, image_univ_equiv, univ_disjSum_univ] at cl mem
  obtain ⟨Y, _, x, le, vert⟩ := faithful.exists_mem_negligible_of_sum_smul_eq_zero (by nlinarith [two_le_m]) harm cl fun π p l => Submodule.span_le.2 (by
    rintro _ ⟨φ, k, α, rfl⟩
    obtain ⟨x, e⟩ := onto φ k
    exact ⟨x ⊗ₜ α, funext (by simp [e])⟩) (mem π p l)
  obtain ⟨c, zero, acts⟩ := many Y x (le.trans_eq (by rw [Fintype.card_sum, Fintype.card_fin]; rw [mul_pow, ← pow_mul, ← mul_two, mul_comm 2 (r * 2), mul_left_comm]))
  exact ⟨c, acts, by simpa only [val, theta] using vert c zero⟩

theorem exists_common {M : Mesh (ι × Fin 2) (Fin (m + 1))} {χ : J → Minors.Poly ι →ₗ[ℝ] ℝ} {p : κ × Fin 2 → ι} {k : J → _} (h : ∀ j, HasNumbers (χ j) p (k j))
    (cycle : ∀ j, IsCycle (χ j)) (ne : ∀ i, p (i, 0) ≠ p (i, 1)) (fits : ∀ e, M.Fits e) :
    ∃ 𝒮, HasSmall 𝒮 ∧ ∀ s : Set LeafGroup →₀ ℝ, (∀ U ∈ s.support, U ∈ 𝒮 ∧ IsOpen U ∧ IsCompact (closure U)) → ∃ x ∈ families M (Fintype.card κ * (2 * m)),
      x.1 = ∏ i, theta (p (i, 0)) (p (i, 1)) (kernel (steps s)) ∧
        ∀ j, (-1) ^ Fintype.card κ * χ j x.2 = ∑ᶠ U : κ → s.support, (∏ i, s (U i)) * ∫ u in .pi .univ fun i => (U i).1, k j u := by
  classical
  choose 𝒮 small h using h
  replace small : HasSmall (univ.inf 𝒮) := inf_induction (p := HasSmall) (.of_eventually (by simp)) (fun _ a _ => a.inter) fun j _ => small j
  refine ⟨_, small.inter (.of_eventually (𝒮 := {U | Sparse (graphSpread ⊔ ℓ * horizon * ℓ * (ℓ * horizon * ℓ)) U}) (eventually_sparse _)), fun s mem => ?_⟩
  let e (i) (U : s.support) : Edge ι := have h := mem U U.2
    ⟨_, _, ne i, U, h.2.1.measurableSet, h.2.2, h.1.2.mono le_sup_left le_rfl⟩
  choose t q fam one eq using fun i (U : s.support) => exists_family fits (e i U) ((mem U U.2).1.2.mono le_sup_right le_rfl)
  refine ⟨_, prod_mem_families (s := univ) fun i _ => sum_mem (t := univ) fun U _ => Submodule.smul_mem _ (s U.1) (fam i U), ?_, fun o => ?_⟩
  · rw [Prod.fst_prod]
    refine prod_congr rfl fun i _ => funext₃ fun g v x => ?_
    simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, theta_apply, kernel_steps fun U m => (mem U m).2.2, smul_eq_mul, mul_sum, sum_mul,
      ← sum_coe_sort s.support, mul_assoc]
    exact sum_comm
  simp only [Prod.snd_prod, Prod.snd_sum, Prod.smul_snd, Fintype.prod_sum, prod_smul, map_sum, map_smul, finsum_eq_sum_of_fintype, mul_sum]
  refine sum_congr rfl fun U _ => (mul_left_comm ..).trans (congrArg _ ?_)
  obtain ⟨top, low⟩ := h o (fun i => e i (U i)) fun i => ⟨inf_le (f := 𝒮) (mem_univ o) (mem _ (U i).2).1.1, rfl, rfl⟩
  have a := (cycle o).eq_zero_of_mem_verticalIdeal (x := (-1 : ℝ) ^ Fintype.card κ • ∏ i, t i (U i) - ∏ i, ∑ j ∈ Icc 1 (2 * m), (q i (U i) j).1 * divisor (e i (U i)) ^ j) <|
    Ideal.Quotient.eq.1 (by simp only [← card_univ, ← prod_const, ← prod_smul, neg_one_smul, map_prod, map_neg, eq, neg_neg])
  rw [map_sub, map_smul, sub_eq_zero, prod_univ_sum, map_sum, sum_eq_single_of_mem (fun _ => 2 * m) (by have := two_le_m; simp; omega)] at a
  · simpa [one, top] using! a
  intro j m n
  simp only [Fintype.mem_piFinset, mem_Icc] at m
  rw [prod_mul_distrib]; exact low _ (prod_mem fun _ _ => Subtype.prop _) j m ((Function.ne_iff.1 n).imp fun i => (m i).2.lt_of_ne)

theorem sum_eq_zero {M : Mesh _ (Fin (m + 1))} {χ w} {c : Perm (Fin r) → ℝ} {k : J → Perm (Fin r) → (Fin r → LeafGroup) → ℝ} (h : Approx e f K) (pos : 0 < r) (fits : ∀ e, M.Fits e)
    (link : Linked χ w) (small : (fun g v p => ∑ j, ∑ π, c π * ∏ i, theta (Sum.inl i) (.inr (π i)) K.curry (w j g) v p) ∈ negligible M (r * (2 * m)))
    (num : ∀ j π, HasNumbers (χ j) (fun i => ![Sum.inl i.1, .inr (π i.1)] i.2) (k j π)) (tame : ∀ j π, Measurable (k j π) ∧ ∃ C, ∀ u, |k j π u| ≤ C) :
    ∑ j, ∑ π, c π * ∫ u, (∏ i, e (u i)) * k j π u = 0 := by
  classical
  obtain ⟨_, le⟩ := (of_finiteRank h.rank).2.1
  choose 𝒮 has step using fun π => exists_common (num · π) link.cycle (by simp) fits
  obtain ⟨s, mem, near, lim⟩ := exists_steps (𝒮 := univ.inf 𝒮) (K := K.curry) h.integrable h.bump h.near h.lim
    (inf_induction (p := HasSmall) (.of_eventually (by simp)) (fun _ a _ => a.inter) fun π _ => has π)
  choose x fam fst snd using fun i π => step π (s i) fun U m => (mem i U m).imp_left (inf_le (f := 𝒮) (mem_univ π) ·)
  obtain ⟨d, e⟩ : ∃ d, r * (2 * m) = d + 1 := Nat.exists_eq_add_of_le' (by nlinarith [two_le_m])
  simp only [Fintype.card_fin, e] at fam small snd
  have t := link.tendsto (fun i => sum_mem (t := univ) fun π _ => Submodule.smul_mem _ (c π) (fam i π)) small fun v p => by
    have k (j) (π : Perm (Fin r)) := tendsto_prod_sub (l := atTop.comap Prod.fst)
      (a := fun i (q : ℕ × _) => theta (Sum.inl i) (.inr (π i)) (kernel (steps (s q.1))) (w j q.2) v p) (b := fun i q => theta (Sum.inl i) (.inr (π i)) K.curry (w j q.2) v p)
      (fun i => by
        simpa [theta_apply, sub_mul] using tendsto_finsetSum cosets fun q _ => (lim.comp (x := atTop.comap Prod.fst) (f := fun x : ℕ × (Fin r ⊕ Fin r → LeafGroup) =>
          (x.1, w j x.2 (.inl i), q.out⁻¹ • w j x.2 (.inr (π i)))) (tendsto_comap_iff.2 tendsto_comap)).mul_const (algebraMapInv (graphClass (Sum.inl i) (.inr (π i)) q.out p [v])))
      (fun i => ⟨_, fun _ => by rw [theta_apply]; exact norm_sum_le_of_le (E := ℝ) _ fun q _ => norm_mul_le_of_le (le _) le_rfl⟩) univ
    simpa [Prod.fst_sum, fst, mul_sub] using tendsto_finsetSum univ fun j _ => tendsto_finsetSum univ fun π _ => (k j π).const_mul (c π)
  refine tendsto_nhds_unique (tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun π _ => (tendsto_integral_prod (fun i => integrable_steps fun U m => (mem i U m).2)
    h.integrable near (tame j π).1 (tame j π).2).const_mul (c π)) (mul_zero ((-1 : ℝ) ^ r) ▸ (t.const_mul _).congr fun i => ?_)
  simp [Prod.snd_sum, mul_sum, mul_left_comm _ (c _), snd, integral_steps (fun U m => (mem i U m).2) (tame _ _).1 (tame _ _).2]

end SteinbergForms.Definite.Wang.Twisted
