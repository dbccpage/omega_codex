import Gln.GaussianModel.MaassForms.Variety.StableHull.CorankInOneField

namespace SteinbergRankThree.Descent.Pads.Thin
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Sys Maass.Petridis Hulls

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {T V K M : Sys Ω} {u v ρ θ ε L Λ : ℝ}

theorem exists_tame (r : k.Rich) (o : T.Over k ⊤) (v : V.Over k ⊤) (h : K.IsSub k (T * V)) (t : ℝ) :
    ∃ (X : Sys Ω) (d : ℝ), X.IsSub k T ∧ Tame k V K.rank t X ∧ t * (T.size - X.size) ≤ d ∧ ∀ Λ ≥ 0,
      (X * V).raw k Λ + d ≤ (T * V).size - K.size + Λ * K.rank ∧ ∀ M : Sys Ω, k M.source →
        (T * V * M).raw k Λ ≤ (X * V * M).raw k Λ + d * M.size + Λ * (K.rank * M.rank) := by
  obtain ⟨P, B, N, A, U, u, p, b, n, a, rfl, rfl⟩ := Sys.exists_pair V T
  rw [sys_mul_of_disjoint disjoint_compl_left n a p b] at h ⊢
  obtain ⟨J, kj, le, -, rfl⟩ := exists_sub_off h Set.countable_empty (by simp) (by simp)
  obtain ⟨W, w, n₁, a₁, j₁⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and (eventually_on J)))
  have s : (W ∩ Uᶜ).Countable := w.mono Set.inter_subset_left
  have j : On (W ∩ Uᶜ ∪ U) J := On.mono j₁ (by grind)
  obtain ⟨X, x, m⟩ := exists_best k s u (On.inter n₁ n) p j t
  have kp := (over_sys.1 v).1
  have e := exc_sup_eq_sub_of_le (inf_le_inf_right P m.mem.2.2) J
  refine ⟨sys X A, exc (N ⊓ P) (J ⊔ X ⊓ P), isSub_sys m.mem.1 m.mem.2.2 A, ?_, ?_, fun Λ l => ?_⟩
  · simpa using tame_of_best r s u (disjoint_compl_left.mono_left Set.inter_subset_right) (On.inter a₁ a) p b j kp kj x m
  · have h := m.le (Y := N) ⟨(over_sys.1 o).1, n, le_rfl⟩
    simp only [scaledRankSubExcess, size_sys] at h ⊢
    linarith
  rw [sys_mul_of_disjoint disjoint_compl_left m.mem.2.1 a p b]
  simp only [raw_sys_eq_unnormalisedHull, size_sys, rank_sys]
  refine ⟨by linarith [rawHull_le (N := X ⊓ P) (A := A ⊔ B) l kj, excess_of_ge₂ le], fun M km => ?_⟩
  have sup (C D E : Ω.Sub Unit) : (sys (C ⊔ D) E * M).raw k Λ ≤ (sys C E * M).raw k Λ + (sys D E * M).raw k Λ := by
    obtain ⟨S, s, c, d, e⟩ := Site.exists_large ((eventually_on C).and ((eventually_on D).and (eventually_on E)))
    obtain ⟨Q, R, S', -, i, q, r, rfl⟩ := M.exists_off s
    simp only [sys_mul_of_disjoint i (Class.sup _ c d) e q r, sys_mul_of_disjoint i c e q r, sys_mul_of_disjoint i d e q r, raw_sys_eq_unnormalisedHull]
    rw [Indep.sup_inf (R := C) (R' := D) (Q := Q) (by sites) (by sites)]
    exact unnormalisedHull_sup_le l ..
  have z := raw_le_mul_rank (source_mem_mul (isSub_sys kj le (A ⊔ B)).source km) l
  rw [rank_mul, rank_sys] at z
  linarith [raw_mul_le_add_excess (k := k) l (N ⊓ P) (J ⊔ X ⊓ P) (A ⊔ B) M, sup J (X ⊓ P) (A ⊔ B)]

theorem hull_mul_le (r : k.Rich) (t : T.Over k ⊤) (o : V.Over k ⊤) (m : M.Over k ⊤) (u0 : 0 < u) (v0 : 0 < v) (r1 : 1 ≤ ρ) (θ0 : 0 < θ)
    (l : 0 ≤ Λ) (L0 : 0 ≤ L) (few : (T * V).hull k (v * (L + 1)) ≤ v * (L + ε))
    (grow : ∀ K : Sys Ω, K.IsSub k T → L - ε - ρ * ((T.size - K.size) / T.rank / u) ≤ K.rank / T.rank * ((K * V).hull k (v * L) / v)) :
    (V * (T * M)).hull k (v * Λ) / v ≤ (ρ + θ) * ((T * M).hull k (u * Λ) / u) + (2 * Λ + M.size / M.rank) * (2 * (ρ / θ + 1)) * ε := by
  have := t.pos; have := o.pos; have := m.pos
  obtain ⟨K, sub, eq, -⟩ := exists_minimiser (t.mul o).source (Λ := v * (L + 1)) (by positivity)
  obtain ⟨X, d, x, tame, c, h⟩ := exists_tame r t o sub ((ρ + θ) * v / u * V.rank)
  have k0 := K.rank_nonneg
  have d0 : 0 ≤ d := (mul_nonneg (by positivity) (sub_nonneg.2 x.size_le)).trans c
  have a : (d / v + K.rank) / (T.rank * V.rank) ≤ ρ * ((T.size - X.size) / T.rank / u) + 2 * ε := by
    linear_combination (norm := (apply le_of_eq; field)) grow X x + few / v +
      ((h (v * L) (by positivity)).1 - eq + (t.mul o).raw_eq_rank_mul_hull (v * (L + 1)) + rank_mul T V * (T * V).hull k (v * (L + 1)) +
        V.rank * rank_mul_hull_mul x.source o (Λ := v * L) (by positivity)) / (v * T.rank * V.rank)
  have small : (d / v + K.rank) / (T.rank * V.rank) ≤ 2 * (ρ / θ + 1) * ε := by
    linear_combination (norm := (apply le_of_eq; field)) (ρ / θ + 1) * a + ρ / θ * (c / v + k0) / (T.rank * V.rank)
  obtain ⟨Z, z, e, -⟩ := exists_minimiser (t.mul m).source (Λ := u * Λ) (by positivity)
  obtain ⟨Y, y, y', cor⟩ := exists_inf (x.mul_right m.source) z
  have p : 0 ≤ v * Λ := by positivity
  have h₁ := tame M Y m y _ p
  rw [Sys.rank_mul_hull (source_mem_mul y.source o.source) p, mul_right_comm X,
    Sys.rank_mul_hull (source_mem_mul (source_mem_mul x.source o.source) m.source) p] at h₁
  have h₂ := (h _ p).2 M m.source
  grw [h₁, raw_le_mul_rank (source_mem_mul y.source o.source) p, rank_mul, y'.rank_le, cor] at h₂
  rw [show T * V * M = V * (T * M) by ac_rfl, (o.mul (t.mul m)).raw_eq_rank_mul_hull, rank_mul, rank_mul] at h₂
  rw [(t.mul m).raw_eq_rank_mul_hull, rank_mul] at e
  have : 0 ≤ M.size := rk_nonneg _
  have := Z.rank_nonneg
  linear_combination (norm := (apply le_of_eq; field)) (h₂ / (v * V.rank) - (ρ + θ) / u * e + Λ * Z.rank * (r1 + θ0.le)) / (T.rank * M.rank) +
    (2 * Λ + M.size / M.rank) * small + (2 * Λ / v * d0 + M.size / M.rank * k0) / (T.rank * V.rank)

end SteinbergRankThree.Descent.Pads.Thin
