import Gln.GaussianModel.RankTwo.Lattices.LevelCovers

noncomputable section
namespace RankTwoForms.Lattices.Overgroups
open Filter Topology Set MeasureTheory
open scoped Pointwise ENNReal
variable {S : Submonoid G} {H Δ : Subgroup G} {h : G}

theorem exists_nhds {U : Set G} (u : U ∈ 𝓝 1) : ∃ V, IsOpen V ∧ 1 ∈ V ∧ ∀ a ∈ V, ∀ b ∈ V, (a⁻¹ * b : G) ∈ U :=
  have ⟨V, o, m, k⟩ := exists_open_nhds_one_split u
  ⟨V ∩ V⁻¹, o.inter o.inv, by simpa, fun _ a _ b => k _ a.2 _ b.1⟩

theorem inv_mem_of_conj [IsLattice H] (c : IsClosed (S : Set G)) (i : ∀ γ, ofInt γ ∈ S) (m : h ∈ S) (l : H ≤ Γ) (k : ∀ γ ∈ H, h⁻¹ * γ * h ∈ Γ) : h⁻¹ ∈ S := by
  by_contra n
  obtain ⟨V, o, one, s⟩ := exists_nhds ((c.isOpen_compl.preimage (continuous_mul_const h⁻¹)).mem_nhds (x := 1) (by simpa))
  replace l : ∀ γ ∈ H, 1⁻¹ * γ * 1 ∈ Γ := by simpa using fun _ m => l m
  set A : Set Lat := QuotientGroup.mk '' (V * (S : Set G))
  have a : MeasurableSet A := (QuotientGroup.isOpenMap_coe _ o.mul_right).measurableSet
  have mem (g : G) : ↑g ∈ A ↔ ∃ v ∈ V, v⁻¹ * g ∈ S := by
    refine ⟨?_, fun ⟨v, x, y⟩ => ⟨_, mul_mem_mul x y, by simp⟩⟩
    rintro ⟨_, ⟨v, x, t, y, rfl⟩, e⟩
    obtain ⟨γ, rfl⟩ := mk_eq_mk.1 e
    exact ⟨v, x, by simpa [mul_assoc] using S.mul_mem y (i γ)⟩
  have p := preserving_shift l
  have e : shift (Λ' := H) Γ 1 ⁻¹' A =ᵐ[volume] shift Γ h ⁻¹' A := ae_eq_of_subset_of_measure_ge (QuotientGroup.mk_surjective.forall.2 fun g => by
      simp only [mem_preimage, shift_mk l, shift_mk k, mem, mul_one, ← mul_assoc]
      exact .imp fun v x => ⟨x.1, mul_mem x.2 m⟩)
    (by rw [p.measure_preimage a.nullMeasurableSet, (preserving_shift k).measure_preimage a.nullMeasurableSet]) (p.1 a).nullMeasurableSet (measure_ne_top _ _)
  obtain ⟨_, e, g, x, rfl⟩ := (Measure.dense_of_ae e.mem_iff).exists_mem_open (QuotientGroup.isOpenMap_coe _ (o.preimage (continuous_mul_const h)))
    (.image _ ⟨h⁻¹, by simpa⟩)
  simp only [mem_ofPred, mem_preimage, shift_mk l, shift_mk k, mem] at e
  obtain ⟨v, y, z⟩ := e.2 ⟨_, x, by rw [inv_mul_cancel]; exact S.one_mem⟩
  exact s v y _ x (by simpa [mul_assoc] using z)

theorem finite_cosets (c : IsClosed (Δ : Set G)) (n : (Δ : Set G).Countable) (l : Γ ≤ Δ) : ((↑) '' (Δ : Set G) : Set Lat).Finite := by
  classical
  have : Countable Δ := n.to_subtype
  have : LocallyCompactSpace Δ := c.locallyCompactSpace
  have : DiscreteTopology Δ := by
    obtain ⟨x, y, k⟩ := nonempty_interior_of_iUnion_of_closed (f := fun x : Δ => {x}) (fun _ => isClosed_singleton) (iUnion_of_singleton _)
    obtain rfl : y = x := mem_singleton_iff.1 (interior_subset k)
    have o : IsOpen {y} := isOpen_iff_mem_nhds.2 (by simpa [mem_interior_iff_mem_nhds] using k)
    exact discreteTopology_of_isOpen_singleton_one (by simpa using o.preimage (continuous_const_mul y))
  obtain ⟨U, u, e⟩ := nhds_inter_eq_singleton_of_mem_discrete (s := (Δ : Set G)) ⟨this⟩ Δ.one_mem
  obtain ⟨V, o, one, s⟩ := exists_nhds u
  have eq {a b} (x : a ∈ V) (y : b ∈ V) (m : a⁻¹ * b ∈ Δ) : a = b := inv_mul_eq_one.1 (e.le ⟨s a x b y, m⟩)
  set T : Set Lat := (↑) '' (Δ : Set G)
  have := (n.image ((↑) : G → Lat)).to_subtype
  choose t m k using fun x : T => x.2
  have i := measurable_one.indicator (β := ℝ≥0∞) o.measurableSet
  have f := lintegral_fold Γ (f := fun g => ∑' x : T, V.indicator 1 (g * (t x)⁻¹)) (by fun_prop)
  rw [lintegral_tsum fun _ => by fun_prop] at f
  simp only [lintegral_mul_right_eq_self (V.indicator 1), lintegral_indicator_one o.measurableSet] at f
  by_contra z
  have := Set.Infinite.to_subtype z
  rw [ENNReal.tsum_const_eq_top_of_ne_zero (o.measure_ne_zero _ ⟨1, one⟩)] at f
  refine ENNReal.mul_ne_top IsLattice.finite (ne_top_of_le_ne_top (by simp) (lintegral_mono (g := 1) fun Λ => ?_)) f
  rw [fold, ← ENNReal.tsum_prod]
  by_cases! j : ∃ w : Γ × T, Λ.out * w.1 * (t w.2)⁻¹ ∈ V
  swap; simp [indicator_of_notMem (j _)]
  obtain ⟨a, x⟩ := j
  rw [tsum_eq_single a fun b ne => indicator_of_notMem (fun y => ne ?_) _]
  · simp [x]
  have e := eq y x (by simpa [mul_assoc] using mul_mem (m b.2) (mul_mem (inv_mem (l b.1.2)) (mul_mem (l a.1.2) (inv_mem (m a.2)))))
  have q : b.2 = a.2 := Subtype.ext <| by
    rw [← k, ← k]
    simpa [← mul_assoc, QuotientGroup.mk_mul_of_mem _ (inv_mem (Subtype.prop _))] using congrArg (fun g => ((g⁻¹ * Λ.out : G) : Lat)) e
  exact Prod.ext (by simpa [q] using e) q

end RankTwoForms.Lattices.Overgroups
