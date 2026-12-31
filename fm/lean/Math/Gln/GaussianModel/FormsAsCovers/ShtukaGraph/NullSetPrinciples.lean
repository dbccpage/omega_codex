import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Finite
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Weight

namespace FormsAsCovers.Graph
open Grand.Limit Filter Topology Set
variable {d : ℕ} {P : Type} [Meets d P] {X ι : Type*} [PseudoMetricSpace X] [Fintype ι] {z Z A D u : P → ℝ} {g : P → X} {o : X} {r C a : ℝ}
  {S : Set P} {f : ι → P → ℝ}

theorem isVertical_of_le (hz : IsConvex z) (z0 : 0 ≤ z) (Z0 : 0 ≤ Z) (pos : 0 < a) (unit : (fun p => Z p - a * z p) ∈ units P)
    (apart : ∀ p, Z p = 0 ∨ z p = 0) (hD : IsDivisor D) (D0 : 0 ≤ D) (le : ∀ᶠ p in almost P, 0 < Z p → D p ≤ C * Z p) : IsVertical z D := by
  refine ⟨hz, z0, hD, D0, fun x => ?_⟩
  have hZ : IsDivisor Z := ((IsDivisor.of_unit unit).add (hz.isDivisor.const_mul a)).congr (by simp)
  have e := cl_unit unit
  rw [cl_sub, cl_mul, sub_eq_zero] at e
  have div := hD.min (hZ.const_mul C)
  have i := deg_apart (hD.sub div) hZ (le.mono fun p h => (Z0 p).lt_or_eq.imp (fun k => by simp [h k]) .symm) x
  have j := deg_apart div hz.isDivisor (.of_forall fun p => (apart p).imp_left fun k => by simpa [k] using D0 p) x
  simpa [e, cl_sub, sub_mul, j, pos.ne', mul_assoc] using i

theorem IsVertical.exists_weighted (v : IsVertical z D) (lab : IsLabel z A g) (le : ∀ p, D p ≤ C * max (A p) 0) (o : X) (r : ℝ) (aff : IsAffine S) :
    ∃ (l : _) (T : Local l D), Nonempty (Times l D g) ∧ (∀ {Q : P → Prop}, (∀ᶠ p in l, Q p) ↔ ∀ᶠ p in almost P, z p = 0 → dist (g p) o < r → Q p) ∧
      ∀ c ∈ under D, (∀ p, 0 ≤ c p) → ∀ K, IsConvex K → (∀ᶠ p in l, 0 < c p → p ∈ S ∧ c p = -K p) → T.B c (cl c ^ d) = 0 → ∀ᶠ p in l, c p = 0 := by
  obtain ⟨T, null⟩ := v.exists_local
  obtain ⟨W⟩ := lab.times (l := sharp z) v.nonneg le (by simp [eventually_sharp])
  have w := ((Lip.const r).sub (.dist o)).isWeight_cutoffFunction
  refine ⟨_, T.weigh W w, ⟨W.mono inf_le_left⟩, by simp [eventually_inf_principal, eventually_sharp, cutoffFunction], fun c m pos K hK h vol => ?_⟩
  have m' := under_of_le (W.mem (fun x => cutoffFunction (r - dist x o)) c) (W.mem ..).1.abs fun _ => (abs_abs _).le
  have e := T.congr m' (W.mem ..) ((W.eq w.signed m).mono fun p e => abs_of_nonneg (e ▸ mul_nonneg (w.2 _).1 (pos p)))
  refine eventually_inf_principal.2 (((null _ m' (fun _ => abs_nonneg _) fun H q => ?_).and (W.eq w.signed m)).mono fun p k i =>
    (mul_eq_zero.1 (k.2 ▸ abs_eq_zero.1 k.1)).resolve_left (ne_of_gt i))
  choose U flat big using fun i => aff.poly (q i)
  rw [e]
  refine (prod_le_pow ((T.weigh W w).B c) (fun x => Local.nonneg _ m (.of_forall pos)) fun i => (q i).convex).trans ?_
  refine Local.rees _ m pos hK (.sum fun i _ => (q i).convex) (.sum (s := .univ) fun i _ => flat i)
    (h.mono fun p h k => ⟨(h k).1, (h k).2, Finset.sum_le_sum fun i _ => big i p (h k).1⟩) ?_
  rw [← neg_one_smul ℝ, smul_pow, map_smul, Fintype.card_fin, vol, smul_zero]

theorem exists_concave [Nonempty ι] (flat : ∀ i, FlatOn S (f i)) : ∃ K, IsConvex K ∧ ∀ p ∈ S, ∀ a, IsLeast (range (f · p)) a → a = -K p := by
  choose _ K _ c e using flat
  refine ⟨_, .sup' Finset.univ_nonempty fun i _ => c i, fun p m a ⟨⟨i, q⟩, le⟩ => neg_eq_iff_eq_neg.1 (le_antisymm ?_ ?_)⟩
  · exact Finset.le_sup'_of_le _ (Finset.mem_univ i) (by simp [← q, (e i p m).2])
  · exact Finset.sup'_le _ _ fun j _ => le_neg.1 ((le ⟨j, rfl⟩).trans_eq (e j p m).2)

theorem IsVertical.rees (v : IsVertical z D) (lab : IsLabel z A g) (le : ∀ p, D p ≤ C * max (A p) 0) (aff : IsAffine S) (card : Fintype.card ι ≤ d)
    (flat : ∀ i, FlatOn S (f i)) (h : ∀ᶠ p in almost P, z p = 0 → dist (g p) o < r → 0 < D p → p ∈ S ∧ IsLeast (range (f · p)) (D p)) :
    ∀ᶠ p in almost P, z p = 0 → dist (g p) o < r → D p = 0 := by
  obtain ⟨l, T, -, iff, rees⟩ := v.exists_weighted lab le o r aff
  rw [← iff] at h ⊢
  cases isEmpty_or_nonempty ι
  · exact h.mono fun p k => le_antisymm (not_lt.1 fun l => isEmptyElim (k l).2.1.choose) (v.nonneg p)
  obtain ⟨K, c, e⟩ := exists_concave flat
  refine rees D v.mem v.nonneg K c (h.mono fun p h k => ⟨(h k).1, e p (h k).1 _ (h k).2⟩) ?_
  exact (T.eq_of_res v.mem (S := {p | 0 < D p}) (.of_forall fun p => (v.nonneg p).lt_of_ne')
    (by rw [map_pow, map_zero, pow_eq_zero_of_le card (T.res_pow (S := {p | 0 < D p}) v.divisor flat h)])).trans (map_zero _)

theorem IsVertical.minimum [ProperSpace X] (v : IsVertical z D) (lab : IsLabel z A g) (le : ∀ p, D p ≤ C * max (A p) 0) (hu : IsDivisor u) (u0 : 0 ≤ u)
    (near : ∀ x, dist x o ≤ r → ∀ ε > 0, ∃ δ > 0, ∃ T U, FlatOn T U ∧
      ∀ᶠ p in almost P, z p = 0 → dist (g p) o < r → dist (g p) x < δ → 0 < D p → p ∈ T ∧ |u p - U p| ≤ ε * majorant p)
    (aff : IsAffine S) (card : Fintype.card ι ≤ d) (flat : ∀ i, FlatOn S (f i)) (flat' : FlatOn S u)
    (h : ∀ᶠ p in almost P, z p = 0 → dist (g p) o < r → 0 < D p → 0 < u p → p ∈ S ∧ IsLeast (range (f · p)) (D p)) :
    ∀ᶠ p in almost P, z p = 0 → dist (g p) o < r → D p = 0 ∨ u p = 0 := by
  obtain ⟨l, T, ⟨W⟩, iff, rees⟩ := v.exists_weighted lab le o r aff
  simp only [← iff] at h near ⊢
  have pos (p) : 0 ≤ D p ∧ 0 ≤ u p := ⟨v.nonneg p, u0 p⟩
  obtain ⟨c, ec⟩ : ∃ c : P → ℝ, ∀ p, c p = min (D p) (u p) := ⟨_, fun _ => rfl⟩
  replace h : ∀ᶠ p in l, p ∈ {p | 0 < c p} → p ∈ S ∧ IsLeast (range (f · p)) (D p) := by simpa [ec] using h
  suffices ∀ᶠ p in l, c p = 0 from this.mono (by clear * - ec; grind)
  have c0 (p) : 0 ≤ c p := by simp [ec, pos]
  cases isEmpty_or_nonempty ι
  · exact h.mono fun p k => le_antisymm (not_lt.1 fun l => isEmptyElim (k l).2.1.choose) (c0 p)
  have m : c ∈ under D := under_of_le v.mem ((v.divisor.min hu).congr (by simp [ec])) (by clear * - ec pos; grind)
  have supp : ∀ᶠ p in l, c p ≠ 0 → p ∈ {p | 0 < c p} := .of_forall fun p => (c0 p).lt_of_ne'
  have key (x) : T.B c (cl c * x) = T.B c (cl D * x) := by
    have i := T.nearly_flat W v.mem v.nonneg hu (isCompact_closedBall o r) (iff.2 (.of_forall fun _ _ => le_of_lt)) near x
    have j := T.eq_of_res m supp (x := cl u * x) (y := 0) (by rw [map_mul, T.res_flat hu flat' (h.mono fun _ h k => ⟨(h k).1, rfl⟩), zero_mul, map_zero])
    have := T.apart (sub_mem v.mem m) (hu.sub m.1) (by simp only [Pi.sub_apply]; clear * - ec; grind) x
    simp only [cl_sub, sub_mul, map_sub, LinearMap.sub_apply, i, j, map_zero, T.symm v.mem m] at this
    linarith
  have pow (k : ℕ) (x) : T.B c (cl c ^ k * x) = T.B c (cl D ^ k * x) := by
    induction k generalizing x with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, ih, mul_left_comm, key, pow_succ', mul_assoc]
  obtain ⟨K, hK, e⟩ := exists_concave flat
  obtain ⟨_, V, -, hV, e'⟩ := flat'
  refine rees c m c0 _ (hK.max hV) (h.mono fun p h k => ⟨(h k).1, by rw [ec, e p (h k).1 _ (h k).2, (e' p (h k).1).2, min_neg_neg]⟩) ?_
  rw [← mul_one (_ ^ d), pow, mul_one]
  exact (T.eq_of_res m supp (by rw [map_pow, map_zero, pow_eq_zero_of_le card (T.res_pow v.divisor flat h)])).trans (map_zero _)

end FormsAsCovers.Graph
