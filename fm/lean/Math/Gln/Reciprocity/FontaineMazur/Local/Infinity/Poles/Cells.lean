import Gln.Reciprocity.FontaineMazur.Local.Infinity.Poles.Ideals

noncomputable section

open Real Filter MeasureTheory FontaineMazurTheory.Fine FontaineMazurTheory.Traces FontaineMazurTheory.Local.Lattice

namespace FontaineMazurTheory.Local.Infinity.Poles

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} {T : Tower K Ω G} {V W : Type} [Fintype V] [Fintype W] {N : Level Ω}

variable (T) in
structure IsFine (N : Level Ω) (C : Probe T.toSites V) (v : V → T.Place) : Prop where
  pos : ∀ k, 0 < C.depth k
  mem : ∀ k, C.fn k (v k) ≠ 0
  prime_eq : ∀ {k w}, C.fn k w ≠ 0 → T.prime w = T.prime (v k)
  res_eq : ∀ {k w}, C.fn k w ≠ 0 → N.res (T.gal (T.sheet w)) = N.res (T.gal (T.sheet (v k)))

open Classical in
structure Refines (C' : Probe T.toSites W) (C : Probe T.toSites V) (f : W → V) : Prop where
  rep_eq : ∀ k, C'.rep k = C.rep (f k)
  fn_eq : ∀ {k w}, C'.fn k w ≠ 0 → C'.fn k w = C.fn (f k) w
  sum_eq : ∀ k, ∑ l with f l = k, C'.depth l = C.depth k

variable (T) in
theorem measurable_res (N : Level Ω) : Measurable fun v => N.res (T.gal (T.sheet v)) :=
  (N.continuous_res.comp T.continuous_gal).measurable.comp T.measurable_sheet

theorem exists_refines (N : Level Ω) (C : Probe T.toSites V) (s : Finset ℕ) (primes : ∀ k v, C.fn k v ≠ 0 → T.prime v ∈ s) :
    ∃ (W : Type) (_ : Fintype W) (C' : Probe T.toSites W) (f : W → V) (v : W → T.Place), Refines C' C f ∧ IsFine T N C' v := by
  classical
  let F (z : V × s × Gal(N.Fixed/ℚ)) := {v | T.prime v = z.2.1 ∧ N.res (T.gal (T.sheet v)) = z.2.2}.indicator (C.fn z.1)
  have meas (p : ℕ) g : MeasurableSet {v | T.prime v = p ∧ N.res (T.gal (T.sheet v)) = g} :=
    (T.measurable_prime (.singleton p)).inter (measurable_res T N (.singleton g))
  have int z : Integrable (F z) := (C.integrable _).indicator (meas ..)
  have nonneg z : 0 ≤ F z := Set.indicator_nonneg fun v _ => C.nonneg _ v
  have ne {z v} (h : F z v ≠ 0) : (T.prime v = z.2.1 ∧ N.res (T.gal (T.sheet v)) = z.2.2) ∧ C.fn z.1 v ≠ 0 :=
    Set.indicator_apply_ne_zero.1 h
  let W := {z // T.chart (F z) ≠ 0}
  have disjoint {z z' : W} {v} (h : F z v ≠ 0) (h' : F z' v ≠ 0) : z = z' := Subtype.ext <| Prod.ext (C.disjoint (ne h).2 (ne h').2) <|
    Prod.ext (Subtype.ext ((ne h).1.1.symm.trans (ne h').1.1)) ((ne h).1.2.symm.trans (ne h').1.2)
  choose v mem using fun z : W => Function.ne_iff.1 fun e : F z = 0 => z.2 (by rw [e, Chart.map_zero])
  refine ⟨W, inferInstance, ⟨fun z => F z, fun z => nonneg z, fun z => (C.measurable _).indicator (meas ..), fun z => int z, disjoint,
    T.chart.apart (fun z _ => int _) (fun z _ => nonneg _) fun z _ z' _ n v => by_contra fun h => n (disjoint (not_or.1 h).1 (not_or.1 h).2),
    fun z => C.rep z.1.1⟩, fun z => z.1.1, v, ⟨fun _ => rfl, fun h => Set.indicator_of_mem (by exact (ne h).1) _, fun k => ?_⟩,
    fun z => (T.chart.nonneg (int z) (nonneg z)).lt_of_ne' z.2, mem, fun h => (ne h).1.1.trans (ne (mem _)).1.1.symm,
    fun h => (ne h).1.2.trans (ne (mem _)).1.2.symm⟩
  have total : ∑ y, F (k, y) = C.fn k := funext fun v => by
    by_cases e : C.fn k v = 0
    · simp [F, Set.indicator_apply, e]
    rw [Finset.sum_apply, Fintype.sum_eq_single (⟨_, primes k v e⟩, N.res (T.gal (T.sheet v)))]
    · simp [F]
    · exact fun y n => by_contra fun h => n (Prod.ext (Subtype.ext (ne h).1.1.symm) (ne h).1.2.symm)
  rw [Probe.depth, ← total, T.chart.map_sum fun _ _ => int _]
  symm
  refine Finset.sum_bij_ne_zero (fun y _ h => ⟨(k, y), h⟩) (by simp) (fun _ _ _ _ _ _ e => congrArg (·.1.2) e) (fun z m _ => ?_) fun _ _ _ => rfl
  obtain rfl : z.1.1 = k := by simpa using m
  exact ⟨z.1.2, Finset.mem_univ _, z.2, rfl⟩

namespace Refines

variable {C' : Probe T.toSites W} {C : Probe T.toSites V} {f : W → V} (h : Refines C' C f)
include h

theorem ne_zero {k w} (ne : C'.fn k w ≠ 0) : C.fn (f k) w ≠ 0 := h.fn_eq ne ▸ ne

theorem sum_mul (g : V → ℝ) : ∑ l, size (C'.depth l) * g (f l) = ∑ k, size (C.depth k) * g k := by
  classical
  rw [← Finset.sum_fiberwise _ f]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← h.sum_eq, size_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l m => by rw [(Finset.mem_filter.1 m).2]

theorem total : totalSize C'.depth = totalSize C.depth := by simpa [totalSize] using h.sum_mul 1

theorem fits {bad g j top} (k : C.Fits bad g j top) : C'.Fits bad g j top := fun l v ne => by
  rw [h.fn_eq ne, h.rep_eq]; exact k _ v (h.ne_zero ne)

theorem isBalanced {σ : Type} [Fintype σ] {cls : V → σ} {ε} (b : IsBalanced C.depth cls ε) : IsBalanced C'.depth (cls ∘ f) ε := by
  classical
  refine ⟨h.total ▸ b.1, fun j => (b.2 j).trans_eq' ?_⟩
  simp only [share, h.total, ← Finset.sum_div]
  congr 4
  simpa [Finset.sum_filter] using (h.sum_mul fun k => if cls k = j then 1 else 0).symm

end Refines

theorem exists_isFine (N : Level Ω) {w : T.Place → ℝ} (nonneg : 0 ≤ w) (meas : Measurable w) (int : Integrable w) (s : Finset ℕ)
    (primes : ∀ v, w v ≠ 0 → T.prime v ∈ s) : ∃ (W : Type) (_ : Fintype W) (C : Probe T.toSites W) (v : W → T.Place),
      IsFine T N C v ∧ (∀ {k v}, C.fn k v ≠ 0 → C.fn k v = w v) ∧ ∑ k, C.depth k = T.chart w ∧ totalSize C.depth = ∫ v, w v := by
  obtain ⟨W, _, C, f, v, h, fine⟩ := exists_refines N (T := T) (V := Unit)
    ⟨fun _ => w, fun _ => nonneg, fun _ => meas, fun _ => int, fun _ _ => rfl, ⟨fun _ _ => T.chart.nonneg int nonneg, by simp⟩, 1⟩ s fun _ => primes
  exact ⟨W, _, C, v, fine, h.fn_eq, by simpa using h.sum_eq (), h.total.trans (by simpa [totalSize] using T.chart.size_eq int)⟩

theorem IsFine.depth_le {C : Probe T.toSites V} {v k} (h : IsFine T N C v) (hp : (T.prime (v k)).Prime) {a : ℝ}
    (le : ∀ w, C.fn k w ≠ 0 → C.fn k w ≤ exp a) : C.depth k ≤ exp a • T.primes (T.prime (v k)) := by
  have int := (T.isBand_over hp).integrable
  rw [← T.chart_prime hp, ← T.chart.map_smul _ int]
  refine T.chart.mono (C.integrable k) (int.smul _) fun w => ?_
  by_cases e : C.fn k w = 0
  · exact e.trans_le (mul_nonneg (exp_pos _).le (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
  · simpa [h.prime_eq e] using le w e

theorem frob_u (v : T.Place) : (T.frob v).u = log (T.prime v) := rfl

theorem exists_primes {C : Probe T.toSites V} {bad g top} (h : C.Fits bad g 1 top) :
    ∃ s : Finset ℕ, ∀ k v, C.fn k v ≠ 0 → T.prime v ∈ s := by
  obtain ⟨M, le⟩ := Finite.exists_le fun k => (C.rep k).u
  refine ⟨.Iic ⌊exp (M + 1)⌋₊, fun k v ne => Finset.mem_Iic.2 (Nat.le_floor ((le_exp_log _).trans (exp_le_exp.2 ?_)))⟩
  have := (abs_lt.1 ((abs_u_sub_le ..).trans_lt (h k v ne).2.2.2)).2
  rw [pow_one, frob_u] at this
  linarith [le k]

variable [Registers G] {I ι : Type} [Fintype ι] [DecidableEq ι] {Q : Classes K ι} {S : Scale I} {R V : I → Type}
  [∀ i, CommRing (R i)] [∀ i, Finite (R i)] [∀ i, Fintype (V i)] {M : I → ℕ} [∀ i, NeZero (M i)]
  {X : ∀ i, Setting T.toSites G Q (R i) (M i)} {C : ∀ i, Probe T.toSites (V i)} {x y : I → Pt K}

theorem exists_fine_system (s : IsSystem S X C x y) (N : I → Level Ω) : ∃ (W : I → Type) (_ : ∀ i, Fintype (W i))
    (C' : ∀ i, Probe T.toSites (W i)) (v : ∀ i, W i → T.Place), IsSystem S X C' x y ∧ ∀ i, IsFine T (N i) (C' i) (v i) := by
  obtain ⟨top, fits, small, le⟩ := s.fits
  choose W _ C' f v h fine using fun i => exists_refines (N i) (C i) _ (exists_primes (fits i)).choose_spec
  refine ⟨W, ‹_›, C', v, ⟨?_, by simpa only [(h _).total] using s.total,
    ⟨top, fun i => (h i).fits (fits i), small, by simpa only [(h _).total] using le⟩, fun i => ?_⟩, fine⟩
  · exact (s.tame.pull (S' := S.comap Sigma.fst) (p := fun j : Σ i, W i => ⟨j.1, f j.1 j.2⟩) fun ⟨g, h, le⟩ => ⟨g, h, fun _ => le _⟩).of_eq
      fun j => by rw [(h _).rep_eq]
  · obtain ⟨a, ha, b, hb, cls, mem, bal⟩ := s.spans i
    exact ⟨a, ha, b, hb, _, fun k => (h i).rep_eq k ▸ mem (f i k), (h i).isBalanced bal⟩

end FontaineMazurTheory.Local.Infinity.Poles
