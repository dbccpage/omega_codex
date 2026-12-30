import Gln.Motives.AbelianVarieties.Comparison.Chebotarev.WeilInequality
import Gln.GaussianModel.Foundations.Motives.Reductions.Tower

noncomputable section
namespace AbelianMotives.ModelBaseHypothesis
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Rules MeasureTheory Set FiniteCoverTheory.DivisibilityMarkings.ChebotarevSplittingField
open Integers (placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {F : Frobenii D} {K : Galois.SubField L}
  {ρ : Integers.Acts Z K} (T : Tower F ρ)

theorem energy_coset : ∃ C ≥ (0 : ℝ), ∀ (S : Finset ℕ) (N : Subgroup GalQ) [N.Normal], IsOpen (N : Set GalQ) →
    (∀ p ∉ S, p.Prime → inertia p ≤ N) → ∀ M, C * (1 + Real.log N.index + ∑ p ∈ S, Real.log p) ≤ M →
    ∀ (Y : Flow) (q : Onto Z Y) (lie) (U : Set Y) (g : GalQ), IsOpen U → (∀ z, q z ∈ U ↔ g⁻¹ * T.galois z ∈ N) →
      ∀ ι ∈ Ioc (0 : ℝ) (1 / 2), (T.curve q lie).energy (cell U ι) ≤ .ofReal (M / ι * comass (cell U ι)) := by
  obtain ⟨C, h⟩ := T.energy_strip
  refine ⟨|C|, abs_nonneg C, fun S N _ o unr M hM Y q lie U g u e ι i => ?_⟩
  obtain ⟨_, _, fix⟩ := GalQ.fixedField_spec N o
  generalize IntermediateField.fixedField N = E at *
  subst fix
  have gen := genus_le E S unr
  rw [IntermediateField.finrank_eq_fixingSubgroup_index] at gen
  have one := Arithmetic.one_le_genus E
  have O := isOpen_cell u ι
  have eq : constIndicatorProfile 1 {z | Z.pos z ∈ Ioo 0 (0 + ι) ∧ g⁻¹ * T.galois z ∈ E.fixingSubgroup} = cell U ι ∘ q := by
    classical
    ext z; simp [cell_apply, constIndicatorProfile, indicator_apply, e]
  have := h E g 0 1 one_pos ι i
  simp only [eq, q.comass_comp O.lsc.measurable] at this
  rw [T.energy_curve q lie O]
  refine this.trans (ENNReal.ofReal_le_ofReal ?_)
  have l0 : 0 ≤ Real.log ι⁻¹ := Real.log_nonneg ((one_le_inv₀ i.1).2 (by linarith [i.2]))
  have l1 := Real.log_le_sub_one_of_pos (inv_pos.2 i.1)
  have c0 := abs_nonneg C
  have a : |C| * genus E ≤ M := (mul_le_mul_of_nonneg_left (by linarith) c0).trans hM
  have b : |C| ≤ M := (le_mul_of_one_le_right c0 one).trans a
  rw [mul_one, mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (comass_nonneg O.profile)
  calc _ ≤ |C| * (genus E + Real.log ι⁻¹) := mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
    _ ≤ M + M * (ι⁻¹ - 1) := by rw [mul_add]; exact add_le_add a (mul_le_mul b l1 l0 (c0.trans b))
    _ = _ := by ring

include T in
theorem windowBounds_of : WindowBounds := by
  obtain ⟨C, C0, en⟩ := energy_coset T
  refine ⟨C, C0, fun S N _ o unr => ?_⟩
  replace unr (p) (n : p ∉ S) (h : p.Prime) : inertia p ≤ N := (inertia_le (N.isClosed_of_isOpen o)).2 (unr p n h)
  have := N.quotient_finite_of_isOpen o
  let := Fintype.ofFinite (GalQ ⧸ N)
  have := QuotientGroup.discreteTopology o
  obtain ⟨Y, q, c, lie, e, -, -, good⟩ := T.exists_finite_curve (G := GalQ ⧸ N) ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩
  replace e (z) : c (q z) = QuotientGroup.mk' N (T.galois z) := e z
  replace good (p : Nat.Primes) (n : p.val ∉ S) : p ∈ (T.curve q lie).good :=
    good p (T.pos_inertia p) fun σ m => (QuotientGroup.eq_one_iff σ).2 (unr p n p.2 m)
  have on (γ t) : ∃ y, Y.pos y = t ∧ c y = γ := by
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk'_surjective N γ
    obtain ⟨z, a, rfl⟩ := T.exists_galois_eq σ t
    exact ⟨q z, (q.pos_hom z).trans a, e z⟩
  refine ⟨GalQ ⧸ N, inferInstance, inferInstance, QuotientGroup.mk' N, share c (T.curve q lie).toCurve, QuotientGroup.mk'_surjective N,
    QuotientGroup.ker_mk' N, sum_share_univ c _, fun p n σ τ f ne => ?_,
    fun p n τ τ' => share_conj c _ (fun γ => (on γ 0).imp fun _ => And.right) (good p n), fun M one hM A H inv u δ a b d s hs => ?_⟩
  · obtain ⟨v, rfl, a, b⟩ := ((frequently_ae_iff.2 fun z => ne (by rw [share, Measure.real, z]; rfl)).and_eventually
      ((T.galois_frob p).and (F.isFrobenius p))).exists
    rw [T.frob_curve, e, a]
    exact IsFrobMod.isConj _ (by rw [QuotientGroup.ker_mk']; exact unr p n p.2) p.2 f.mod b
  refine upper c (T.curve q lie).toCurve on one (fun B n ι i => ?_) A H inv u δ a b d s fun p m => ⟨good p (hs p m).1, (hs p m).2⟩
  have k : 1 ≤ M / ι := (one_le_div i.1).2 (by linarith [i.2])
  have band := en S ⊤ isOpen_univ (fun _ _ _ => le_top) M (.trans (mul_le_mul_of_nonneg_left (by
    simpa using Real.log_natCast_nonneg N.index) C0) hM) Y q lie univ 1 isOpen_univ (by simp) ι i
  have := energy_cell_le (T.curve q lie).toCurve (s := c) (isOpen_colours c) isOpen_univ i
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top band) (K := M / ι) (by linarith) (fun γ => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N γ
      exact en S N o unr M hM Y q lie _ g (isOpen_colours c _)
        (fun z => by rw [mem_preimage, mem_singleton_iff, e, eq_comm]; exact QuotientGroup.eq) ι i) n
  rw [univ_inter] at this
  refine this.trans (ENNReal.ofReal_le_ofReal ?_)
  have c0 := comass_nonneg (isOpen_cell (Z := Y) isOpen_univ ι).profile
  have := (ENNReal.toReal_le_of_le_ofReal (by positivity) band).trans
    (mul_le_of_le_one_right (by linarith) (comass_cell_le_one isOpen_univ i))
  rw [mul_div_assoc]; linarith

end AbelianMotives.ModelBaseHypothesis
