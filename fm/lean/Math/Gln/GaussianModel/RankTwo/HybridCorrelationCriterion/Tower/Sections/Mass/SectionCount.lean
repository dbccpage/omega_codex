import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.Mass.HammingDimensions
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.Mass.Volume
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Ideals.Basic
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Existence.PaddingProducts

namespace RankTwoForms.Hybrid.RescaledLength
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Multi Filter Topology SubsystemClass Finset Nagata
variable {A : Multi} {n : ℕ} {O : Origins A} {u : ℕ → ℕ} {s : Finset (Fin n)} {B : Ball} {τ : ℝ}

theorem over_pull (j : Fin n) {Y : SubsystemClass (Fun A.k)} (y : Y.Over (A.S j).V.const (A.S j).V.field) : ((Fun.value A.k j).subsystemMap Y).Over (A.var n).const ⊤ := by
  obtain ⟨C, N, K, rfl⟩ := Y.exists_rep
  rw [over_subsystemClassMk, Surf.const_eq] at y
  obtain ⟨⟨C, -, rfl⟩, l, ⟨N, -, rfl⟩, -, p⟩ := y
  rw [SitedFieldEmbedding.subsystemMap_subsys, over_subsystemClassMk, var_const]
  exact ⟨⟨C, trivial, (Fun.value_const ..).symm⟩, (Fun.value A.k j).mono l, ⟨N, trivial, (Fun.value_const ..).symm⟩, trivial, by rwa [Emb.excess_hom_eq]⟩

theorem Dim.pull {j : Fin n} {κ p} {Y : ℕ → SubsystemClass (Fun A.k)} (h : Dim (A.S j).V.const κ Y p) : Dim (A.var n).const κ (fun i => (Fun.value A.k j).subsystemMap (Y i)) p := by
  have (X : Sys (Fun A.k)) (Λ) : ((Fun.value A.k j).sysMap X).raw (A.var n).const Λ = X.raw (A.S j).V.const Λ := by
    rw [← X.sys_source, SitedFieldEmbedding.sysMap_sys, Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull, var_const, Surf.const_eq]
    refine unnormalisedHull_emb ((Fun.value A.k j).toPartialFieldEmb ⊤) le_top (fun _ => ⟨?_, ?_⟩) trivial trivial _
    · rintro ⟨C, -, rfl⟩; exact ⟨_, ⟨C, trivial, rfl⟩, Fun.value_const ..⟩
    · rintro ⟨_, ⟨C, -, rfl⟩, rfl⟩; exact ⟨C, trivial, (Fun.value_const ..).symm⟩
  simpa only [Dim, SitedFieldEmbedding.sub_subsystemMap, SitedFieldEmbedding.whole_subsystemMap, this, SitedFieldEmbedding.rank_sysMap] using h

theorem exists_levels {m : ℕ} (p : 0 < m) (R : ℕ) {c : Fin n → ℕ} (l : c ≤ fun j => if j ∈ s then m else 0) (e : ∑ j, c j = ⌈B.radius * m⌉₊) :
    ∃ t : Fin n → ℕ, R + 1 ≤ ∑ j, t j ∧ ∀ j, (if j ∈ s then ⌈B.radius * ((t j - 1 : ℕ) / (R + 1)) * m⌉₊ else t j) ≤ c j := by
  have := B.pos
  have w : 0 < B.radius * m / (R + 1) := by positivity
  refine ⟨fun j => if j ∈ s then ⌊c j / (B.radius * m / (R + 1))⌋₊ + 1 else 0, Nat.cast_le (α := ℝ).1 (le_of_mul_le_mul_right ?_ w), fun j => ?_⟩
  · rw [Nat.cast_succ, mul_div_cancel₀ _ (by positivity)]
    refine (Nat.ceil_le.1 e.ge).trans ?_
    rw [Nat.cast_sum, Nat.cast_sum, sum_mul]
    refine sum_le_sum fun j _ => ?_
    split_ifs with m
    · exact (div_le_iff₀ w).1 (Nat.lt_succ_floor _).le
    · simpa [m] using l j
  by_cases h : j ∈ s <;> simp only [h, ↓reduceIte, Nat.zero_le, Nat.add_sub_cancel, Nat.ceil_le]
  exact le_of_eq_of_le (by ring) ((le_div_iff₀ w).1 (Nat.floor_le (by positivity)))

variable [NeZero n] (h : O.Small B) (ne : s.Nonempty) (pos : ∀ i, 0 < u i) (top : Tendsto u 𝒩 atTop)

include pos top in
theorem line_prod {E : Fin n → Sys (Fun A.k)} (e : ∀ j : Fin n, (A.S j).Fixed (E j)) (s : Finset (Fin n)) : letI Z := ∏ j ∈ s, (Fun.value A.k j).sysMap (E j)
    A.Fixed Z ∧ NS.mk (A.line u Z) = ∑ j ∈ s, A.pullback u j ((A.S j).cls (E j)) := by
  induction s using Finset.induction with
  | empty => exact ⟨Rational.one, by simp [line, ← Pi.one_def]⟩
  | insert j s m ih =>
    rw [prod_insert m, sum_insert m, ← ih.2, pullback_cls pos (e j), ← NS.cls_mul (rational_line (fixed_value (e j)) u) (rational_line ih.1 u)]
    exact ⟨Rational.mul (fixed_value (e j)) ih.1, by simp only [line, mul_pow]; rfl⟩

include h ne pos top in
theorem vol_le (R : ℕ) (p : 0 < τ) :
    ((A.diag _).ns (O.whole u univ B) + ((A.diag _).ns (O.whole u s B) - O.ball u s B)).vol ≤
      (∏ j ∈ s, area (O.of j) B 2 τ - Stair.low (fun j : Fin n => weights (O.of j) B R) s (R + 1)) * ∏ j ∈ sᶜ, area (O.of j) B 1 τ := by
  choose T κ pad w o whole part using fun j : Fin n => exists_dims (h j) (A.point j) top R p
  let E (j : Fin n) : Sys (Fun (A.gen n).k) := (Fun.map (A.point j).emb).sysMap ((O.of j).prod B.members)
  have e (j : Fin n) : ((A.gen n).S j).Fixed (E j) := Balls.fixed_map (A.point j).toHom ((O.of j).fixed_prod _)
  obtain ⟨z, cls⟩ := line_prod (A := A.gen n) pos top e univ
  replace cls := cls.trans (c := (A.diag _).ns (O.whole u univ B)) <| by
    simp only [Origins.whole, map_sum, Hom.numericalMap_pullback pos top _ _ (Surf.nef_cls _)]
    exact sum_congr rfl fun j _ => congrArg _ (Balls.cls_map (A.point j).toHom ((O.of j).fixed_prod _))
  have flat Λ := h.le_hull ne pos top (Λ := Λ) z
  rw [cls] at flat
  generalize NS.vol (𝓕 := (A.gen n).scaled u n) _ = v at flat ⊢
  obtain ⟨g, t, le⟩ := exists_preHull_le (k := ((A.gen n).var n).const) (X := O.vanishing B.members) (r' := R + 1) (κ := κ)
    (P := fun i j => (Fun.value _ j).sysMap (T j i * E j ^ u i)) (m := fun i j => if j ∈ s then u i else 0) (r := fun i => ⌈B.radius * u i⌉₊)
    (f := fun i j t => if j ∈ s then ⌈B.radius * ((t - 1 : ℕ) / (R + 1)) * u i⌉₊ else t)
    (p := fun j t => if j ∈ s then area (O.of j) B 2 τ - weights (O.of j) B R (t - 1) else if t = 0 then area (O.of j) B 1 τ else 0)
    (fun j => over_pull (A := A.gen n) j ((A.point j).over_vanishing ((O.of j).fixed_prod _).isOver))
    (fun i j => by simpa only [SitedFieldEmbedding.subsystemMap_full, over_full] using over_pull (A := A.gen n) j (over_full.2 ((o j i).mul ((e j).isOver.pow (u i)))))
    (fun i j _ _ l => by have := B.pos; dsimp only; split_ifs; exacts [by gcongr, l]) (by simp) (fun i _ => exists_levels (pos i) R) (fun j => (pad j).unit_pos) (abs_nonneg v)
    fun j t l => by
      by_cases m : j ∈ s <;> simp only [m, ↓reduceIte]
      · simpa only [map_mul (Fun.value _ j).subsystemMap, SitedFieldEmbedding.subsystemMap_hamming, SitedFieldEmbedding.subsystemMap_full] using! Dim.pull (A := A.gen n) (part j (t - 1) (by omega))
      obtain _ | t := t
      · simpa [SubsystemClass.hamming, ← SubsystemClass.one_def] using! Dim.pull (A := A.gen n) (whole j)
      filter_upwards [eventually_ge_atTop 0] with W w
      refine tendsto_const_nhds.congr fun i => (div_eq_zero_iff.2 (.inl ?_)).symm
      have w := mul_nonneg w ((pad j).unit_pos i).le
      exact (Sys.unnormalised_nonneg w).antisymm' ((Sys.unnormalizedHull_le_size w).trans (by simp [SubsystemClass.hamming, atLeast, (powersetCard_eq_empty (s := (∅ : Finset ℕ))).2 t.add_one_pos]))
  have ideal := h.isIdeal_hamming₂ ne pos top one_pos
  simp only [one_mul] at ideal
  have x := (rational_line z u).over.mul ideal.sub.over
  have q := isPad_prod (A := A.gen n) pad fun j => (w j).soaks (pad j).box.even.over (pad j).unit_pos
  have a := (tendsto_hullIn (q.box.even.over.mul x) q.unit_pos (abs_nonneg v)).mul ideal.1.tendsto
  rw [ideal.2, mul_one] at a
  refine (le_min le_rfl (le_abs_self v)).trans <| (flat _ (abs_nonneg v)).trans <| (q.hull_le x (abs_nonneg v)).trans <| (le_of_tendsto_of_tendsto a t ?_).trans_eq ?_
  · filter_upwards [q.box.even.over.mul (rational_line z u).over, ideal.sub.over, ideal.whole.over] with i a b c
    have m : ∑ j, .replicate (if j ∈ s then u i else 0) (O.vanishing B.members j) = u i • s.val.map (O.vanishing B.members) := by
      simp only [← Multiset.nsmul_singleton, ite_smul, zero_smul, sum_ite_mem, univ_inter, ← smul_sum, ← Multiset.bind_singleton]; rfl
    have le := le i
    simp only [m, ← Origins.ham.eq_1, SubsystemClass.sub_mul, sub_full, whole_mul, whole_full, map_mul, _root_.map_pow, prod_mul_distrib, prod_pow] at le
    simp only [Pi.mul_apply, ← mul_assoc] at a ⊢
    have k : 0 < ∏ j, κ j i := q.unit_pos i
    rw [mul_comm _ (O.ham s B (u i)).sub, Sys.hull_eq_div, SubsystemClass.share, div_div, div_mul_div_comm, Sys.rank_mul, div_le_iff₀ (mul_pos (mul_pos (mul_pos b.pos a.pos) k) c.pos)]
    exact (mul_le_mul_of_nonneg_right le b.pos.le).trans_eq (by rw [Sys.rank_mul]; ring)
  · simp only [ite_sub_ite, Nat.zero_sub, weights.eq_1, Nat.add_sub_cancel, sub_zero, sub_sub_cancel, Nat.add_one_ne_zero, ↓reduceIte]
    rw [Stair.low_ite, prod_ite]; simp [filter_not, ← compl_eq_univ_sdiff]; ring

end RankTwoForms.Hybrid.RescaledLength
