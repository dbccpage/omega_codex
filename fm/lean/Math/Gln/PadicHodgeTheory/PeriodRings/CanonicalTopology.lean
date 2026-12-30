import Gln.PadicHodgeTheory.PeriodRings.DeRhamPeriodRing

open WittVector NNReal Filter Topology
noncomputable section
namespace PeriodRingTheory

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [Fact (¬ IsUnit (p : R))]
  (C : Type) [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]
  [Algebra R C] [IsC p R C]

def lat (k m : ℕ) : AddSubgroup (DeRhamPeriodRingPlus₂ p R) where
  carrier := {y | ∃ a, y - p ^ k * iota p R a ∈ fil p R m}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by
    convert add_mem ha hb using 1
    rw [map_add]
    ring⟩
  neg_mem' := fun ⟨a, ha⟩ => ⟨-a, by
    convert neg_mem ha using 1
    rw [map_neg]
    ring⟩

variable {p R}

theorem lat_anti {k k' m m' : ℕ} (hk : k ≤ k') (hm : m ≤ m') : lat p R k' m' ≤ lat p R k m := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rintro y ⟨a, ha⟩
  refine ⟨p ^ j * a, fil_anti hm ?_⟩
  simpa [pow_add, mul_assoc] using ha

theorem mul_mem_lat {x y : DeRhamPeriodRingPlus₂ p R} {k l m : ℕ} (hx : (p : DeRhamPeriodRingPlus₂ p R) ^ l * x ∈ lat p R 0 m)
    (hy : y ∈ lat p R (k + l) m) : x * y ∈ lat p R k m := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨a * b, ?_⟩
  convert add_mem (Ideal.mul_mem_left _ x hb) (Ideal.mul_mem_left _ (p ^ k * iota p R b) ha) using 1
  rw [map_mul]
  ring

theorem lat_basis : RingSubgroupsBasis fun n => lat p R n n := by
  refine .of_comm _ (fun i j => ⟨max i j, le_inf (lat_anti ?_ ?_) (lat_anti ?_ ?_)⟩)
    (fun i => ⟨i, ?_⟩) fun x i => ?_
  iterate 4 simp
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact mul_mem_lat (l := 0) (by simpa using lat_anti i.zero_le le_rfl hx) hy
  · obtain ⟨l, a, ha⟩ := exists_iota_approx x i
    exact ⟨i + l, fun y hy => mul_mem_lat ⟨a, by simpa⟩ (lat_anti le_rfl (by simp) hy)⟩

include C in
theorem eq_zero_of_mem_lat {y : DeRhamPeriodRingPlus₂ p R} (h : ∀ n, y ∈ lat p R n n) : y = 0 :=
  eq_zero_of_mem_fil fun m => mem_fil_of_forall C fun k =>
    lat_anti (le_max_left k m) (le_max_right k m) (h _)

theorem exists_lat_lim (x : ℕ → DeRhamPeriodRingPlus₂ p R) (h : ∀ n, x (n + 1) - x n ∈ lat p R n n) :
    ∃ y, ∀ n, y - x n ∈ lat p R n n := by
  choose a ha using h
  let s (n : ℕ) : Ainf p R := ∑ i ∈ Finset.range n, p ^ i * a i
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := Ideal.span {(p : Ainf p R)}) (M := Ainf p R)
    inferInstance (f := s) fun {m n} h => by
      rw [SModEq.comm, SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton, ← Finset.sum_Ico_eq_sub _ h]
      exact Finset.dvd_sum fun i hi => (pow_dvd_pow _ (Finset.mem_Ico.1 hi).1).mul_right _
  obtain ⟨y, hy⟩ := exists_fil_lim (fun n => x n - iota p R (s n)) fun n => by
    convert ha n using 1
    simp only [s, Finset.sum_range_succ, map_add, map_mul, map_pow, map_natCast]
    ring
  refine ⟨y + iota p R L, fun n => ?_⟩
  have := (hL n).symm
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow] at this
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 this
  refine ⟨c, ?_⟩
  convert hy n using 1
  rw [sub_eq_iff_eq_add.1 hc]
  simp only [map_add, map_mul, map_pow, map_natCast]
  ring

include C in
theorem exists_extend {A : Type} [NormedRing A] (f : A →+* DeRhamPeriodRingPlus₂ p R)
    (hf : ∀ n, ∃ ε > 0, ∀ z, ‖z‖ < ε → f z ∈ lat p R n n) :
    ∃ j : UniformSpace.Completion A →+* DeRhamPeriodRingPlus₂ p R, (∀ z : A, j z = f z) ∧
      ∀ n, ∀ᶠ x in 𝓝 0, j x ∈ lat p R n n := by
  have hB := lat_basis (p := p) (R := R)
  letI := hB.topology
  haveI : IsTopologicalRing (DeRhamPeriodRingPlus₂ p R) := hB.toRingFilterBasis.isTopologicalRing
  letI := IsTopologicalAddGroup.rightUniformSpace (DeRhamPeriodRingPlus₂ p R)
  haveI : IsUniformAddGroup (DeRhamPeriodRingPlus₂ p R) := isUniformAddGroup_of_addCommGroup
  haveI : T2Space (DeRhamPeriodRingPlus₂ p R) := IsTopologicalAddGroup.t2Space_of_zero_sep fun y hy => by
    obtain ⟨n, hn⟩ := not_forall.1 (mt (eq_zero_of_mem_lat C) hy)
    exact ⟨_, hB.hasBasis_nhds_zero.mem_of_mem (i := n) trivial, hn⟩
  have hU := hB.hasBasis_nhds_zero.uniformity_of_nhds_zero
  haveI := hU.isCountablyGenerated
  haveI : CompleteSpace (DeRhamPeriodRingPlus₂ p R) := UniformSpace.complete_of_convergent_controlled_sequences _
    (fun n => hU.mem_of_mem (i := n) trivial) fun u hu => by
      obtain ⟨y, hy⟩ := exists_lat_lim u fun n => hu n n (n + 1) le_rfl n.le_succ
      refine ⟨y, (hB.hasBasis_nhds y).tendsto_right_iff.2 fun n _ => ?_⟩
      filter_upwards [eventually_ge_atTop n] with m hm
      simpa using neg_mem (lat_anti hm hm (hy m))
  have hc : Continuous f := continuous_of_tendsto_nhds_zero f <|
    hB.hasBasis_nhds_zero.tendsto_right_iff.2 fun n _ => by
      obtain ⟨ε, h0, h⟩ := hf n
      filter_upwards [Metric.ball_mem_nhds 0 h0] with z hz using h z (by simpa using hz)
  refine ⟨UniformSpace.Completion.extensionHom f hc,
    UniformSpace.Completion.extensionHom_coe f hc, fun n => ?_⟩
  have : Continuous (UniformSpace.Completion.extensionHom f hc) :=
    UniformSpace.Completion.continuous_extension
  exact hB.hasBasis_nhds_zero.tendsto_right_iff.1 (by simpa using this.tendsto 0) n trivial

end PeriodRingTheory
