import Gln.GaussianModel.QuaternionForms.WeilGroup.NumberFields.WeilGroupExistence
import Gln.GaussianModel.QuaternionForms.WeilGroup.NumberFields.PrimeSums
import Gln.GaussianModel.QuaternionForms.WeilGroup.NumberFields.RamificationUniqueness

noncomputable section
namespace QuaternionForms.Weil
open GaussianFoundations (Flow)
open GaussianFoundations.Motives hiding inertia
open Conductors Set MeasureTheory WeilGroup Group Cone Numbers
open QuaternionForms.Local (IsFiltration)
open scoped ENNReal Pointwise
variable {Z : Flow} {γ : Z →ₜ* GalQ} {D : Spot → Subgroup Z} {μ : Spot → Measure Z} {κ : Measure Z}

theorem Numbers.sums_eq {𝓔 S} (h : Setting 𝓔 κ S γ) (s : Splits κ D μ) {I : Nat.Primes → Subgroup GalQ} {ν : Nat.Primes → ℝ → Measure GalQ}
    (t : ∀ p : Nat.Primes, IsTerm p (I p) (ν p))
    (sub : ∀ p : Nat.Primes, ∀ z ∈ D p, Z.pos z = 0 → γ z ∈ I p) {X : Set GalQ} (c : IsClosed X) (conj : ∀ x g, x⁻¹ * (g * x) ∈ X ↔ g ∈ X)
    (rest : ∀ p, ∃ N : Subgroup GalQ, IsClosed (N : Set GalQ) ∧ ∀ g, g ∈ N ↔ g ∈ I p ∧ g ∉ X) :
    ∑' p : Nat.Primes, μ p (γ ⁻¹' X ∩ Z.pos ⁻¹' {0}) = ∑' p : Nat.Primes, .ofReal (Real.log p) * ∫⁻ r in Ioi 0, ν p r X := by
  classical
  have := fun p => (t p).finite
  choose N closed mem using rest
  have thick p : ∃ V : Subgroup GalQ, IsOpen (V : Set GalQ) ∧ N p ≤ V ∧ ∀ g ∈ V, g ∉ X := by
    obtain ⟨W, near, k⟩ := compact_open_separated_mul_right (closed p).isCompact c.isOpen_compl fun g m => ((mem p g).1 m).2
    obtain ⟨E, _, g, le⟩ := GalQ.exists_field near
    have := (InfiniteGalois.normal_iff_isGalois E).2 g
    exact ⟨N p ⊔ E.fixingSubgroup, Subgroup.isOpen_mono le_sup_right E.fixingSubgroup_isOpen, le_sup_left,
      fun g m => k (mul_subset_mul_left le ((Subgroup.mul_normal ..).le m))⟩
  choose V o le out using thick
  have few := eventually_primes_iff.2 (eventually_inertia_subset ((o default).mem_nhds (one_mem _)))
  let W (i : Nat.Primes × GalQ) : OpenSubgroup GalQ := ⟨(V i.1).comap (MulAut.conj i.2).toMonoidHom, (o i.1).preimage (IsTopologicalGroup.continuous_conj _)⟩
  have outW i g (m : g ∈ W i) : g ∉ X := by simpa [← conj i.2⁻¹ g, mul_assoc] using out _ _ m
  obtain ⟨F, cover⟩ := (isCompact_conjugates ((few.insert default).isCompact_biUnion fun p _ => ((V p).isClosed_of_isOpen (o p)).isCompact)).elim_finite_subcover
    (fun i => W i) (fun i => (W i).isOpen) fun g m => by
      obtain ⟨x, a, k, rfl⟩ := mem_conjugates.1 m
      obtain ⟨p, -, m⟩ := mem_iUnion₂.1 k
      exact mem_iUnion.2 ⟨(p, x⁻¹), show _ ∈ V p by simpa [mul_assoc] using m⟩
  have a (W : Nat.Primes × GalQ → OpenSubgroup GalQ) (U : OpenSubgroup GalQ) : Agree κ γ ν (U ∪ ⋃ i ∈ F, W i) := by
    clear cover
    induction F using Finset.induction generalizing W U with
    | empty => simpa using agree_subgroup h t U.isOpen
    | insert i F _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (agree_subgroup h t U.isOpen).union (ih W (W i)) (by simpa [inter_union_distrib_left, inter_iUnion] using ih (U ⊓ W ·) (U ⊓ W i))
  obtain ⟨T, a, e⟩ : ∃ T, Agree κ γ ν T ∧ ∀ p, ∀ g ∈ I p, outside T g = X.indicator 1 g := ⟨_, a W (W default), fun p g m => by
    by_cases k : g ∈ X
    · rw [indicator_of_mem k]
      exact (congrArg _ (eq_univ_of_forall fun x => by simp [fun i => mt (outW i _) (not_not.2 ((conj x g).2 k))])).trans Measure.haarMeasure_self
    rw [indicator_of_notMem k]
    refine measure_mono_null (fun x n => n (.inr (cover (mem_conjugates.2 ⟨x⁻¹, g, ?_, by group⟩)))) measure_empty
    by_cases l : ↑(GaussianFoundations.Motives.inertia p) ⊆ (V default : Set GalQ)
    exacts [mem_biUnion (.inl rfl) (l ((t p).le m)), mem_biUnion (.inr l) (le p ((mem p g).2 ⟨m, k⟩))]⟩
  have zero := Z.measurable_pos (.singleton 0)
  refine .trans ?_ (a.eq.trans (tsum_congr fun p => congrArg _ (lintegral_congr fun r =>
    (lintegral_congr_ae (((t p).mem r).mono (e p))).trans (lintegral_indicator_one c.measurableSet))))
  rw [← lintegral_indicator zero, s.lintegral_eq (((measurable_outside a.isOpen).fun_comp (map_continuous γ).measurable).indicator zero) fun x y => by
    simp [indicator, Z.pos_mul, add_comm, outside_comm (γ x)]]
  simp only [lintegral_indicator zero]
  refine .trans (tsum_congr fun p => ?_) ((Option.some_injective _).tsum_eq (Option.forall.2 ⟨(absurd (setLIntegral_measure_zero _ _ (s.null 0)) ·), by simp⟩))
  have m := (c.preimage (map_continuous γ)).measurableSet
  rw [← Measure.restrict_apply m, ← lintegral_indicator_one m]
  exact setLIntegral_congr_fun_ae zero ((s.mem p).mono fun z m k => (e p _ (sub p z m.1 k)).symm)

variable {p : Nat.Primes} [Fact (p : ℕ).Prime] {ι : Qbar →ₐ[ℚ] PadicAlgCl p} {e : WeilGroup p ≃ₜ* D p}

theorem Numbers.exists_inertia (w : IsWeil γ ι e) {z} (m : z ∈ D p) (zero : Z.pos z = 0) : ∃ v ∈ ramificationGroup p 0, res ι v = γ z := by
  obtain ⟨v, k⟩ := e.surjective ⟨z, m⟩
  obtain rfl : e v = z := congrArg Subtype.val k
  exact ⟨v, ram_zero.ge (mem_inertia.2 (by simpa only [w.pos, mul_eq_zero, p.2.log_pos.ne', or_false, Int.cast_eq_zero] using zero)), (w.gal v).symm⟩

theorem IsTower.crossing_inertia (h : IsTower γ D μ) (w : IsWeil γ ι e) (U : Subgroup (WeilGroup p)) [n : U.Normal] (o : IsOpen (U : Set (WeilGroup p))) :
    μ p ((fun w => (e w : Z)) '' (↑(ramificationGroup p 0) \ ↑U)) = .ofReal (Real.log p) * ∫⁻ r in Ioi 0, 1 - (U.relIndex (ramificationGroup p r) : ℝ≥0∞)⁻¹ := by
  obtain ⟨𝓔, κ, S, t, s⟩ := h.splits
  have c := ((Local.isFiltration_ram p).compact 0).diff o
  have closed := c.image (continuous_res ι)
  let X := conjugatesOfSet (res ι '' (↑(ramificationGroup p 0) \ ↑U))
  have inj : Function.Injective (res ι) := (restrict_injective ι).comp Local.gal_injective
  have ne {v} (m : v ∉ U) : res ι v ≠ 1 := (map_ne_one_iff _ inj).2 (ne_of_mem_of_not_mem U.one_mem m).symm
  have ours v (m : v ∈ ramificationGroup p 0) : res ι v ∈ X ↔ v ∉ U := by
    refine ⟨fun k => (inj.mem_set_image (s := ↑(ramificationGroup p 0) \ ↑U).1 ?_).2, fun k => subset_conjugatesOfSet ⟨v, ⟨m, k⟩, rfl⟩⟩
    obtain ⟨x, _, ⟨u, ⟨a, b⟩, rfl⟩, k⟩ := mem_conjugates.1 k
    obtain ⟨σ, rfl⟩ := mem_of_conj (ne b) (res_mem u) (k ▸ res_mem v)
    have := continuous_restrict ι
    rw [← k]
    exact Local.denseRange_gal.induction_on σ (closed.isClosed.preimage (by fun_prop)) fun x =>
      ⟨x * u * x⁻¹, ⟨(Local.normal_ram 0).conj_mem _ a x, fun k => b (by simpa using n.mem_comm k)⟩, by simp [res]⟩
  have (q : Nat.Primes) : ∃ I ν, IsTerm q I ν ∧ (∀ z ∈ D q, Z.pos z = 0 → γ z ∈ I) ∧ (q ≠ p → ∀ g ∈ I, g ∉ X) ∧
      (q = p → I = (ramificationGroup p 0).map (res ι) ∧ ∀ r, ν r X = 1 - (U.relIndex (ramificationGroup p r) : ℝ≥0∞)⁻¹) := by
    obtain rfl | k := eq_or_ne q p
    · obtain ⟨ν, t, e⟩ := exists_term ι
      exact ⟨_, ν, t, fun _ => exists_inertia w, by simp, fun _ => ⟨rfl, fun r => e r U X o (isCompact_conjugates closed).isClosed ours⟩⟩
    have := Fact.mk q.2
    obtain ⟨j, _, w⟩ := h.exists_isWeil (p := q)
    obtain ⟨ν, t, -⟩ := exists_term j
    refine ⟨_, ν, t, fun _ => exists_inertia w, fun _ g ⟨v, _, a⟩ m => ?_, k.elim⟩
    obtain ⟨x, _, ⟨u, b, rfl⟩, rfl⟩ := mem_conjugates.1 m
    exact ne b.2 (conj_eq_one_iff.1 (eq_one_of_ne (Nat.Primes.coe_nat_injective.ne k)
      ((mem_decomp_comp (ι := ι) (g := x⁻¹)).2 (by simpa only [inv_inv, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using res_mem u)) (a ▸ res_mem v : x * _ * x⁻¹ ∈ _)))
  choose I ν term sub other self using this
  have := sums_eq t s term sub (X := X) (isCompact_conjugates closed).isClosed
    (fun x g => ⟨fun m => by simpa using conj_mem_conjugatesOfSet (c := x) m, fun m => by simpa [mul_assoc] using conj_mem_conjugatesOfSet (c := x⁻¹) m⟩) fun q => by
      obtain rfl | k := eq_or_ne q p
      · refine ⟨(ramificationGroup q 0 ⊓ U).map (res ι), ((((Local.isFiltration_ram q).compact 0).inter_right (U.isClosed_of_isOpen o)).image (continuous_res ι)).isClosed, fun g => ?_⟩
        simp only [(self q rfl).1, Subgroup.mem_map, Subgroup.mem_inf]; clear_value X; clear * - ours; grind
      exact ⟨I q, (term q).closed, fun g => (and_iff_left_of_imp (other q k g)).symm⟩
  rw [tsum_eq_single p fun q k => measure_eq_zero_iff_ae_notMem.2 ((s.mem q).mono fun z m n => other q k _ (sub q z m.1 n.2) n.1),
    tsum_eq_single p fun q k => by simp [fun r => measure_eq_zero_iff_ae_notMem.2 (((term q).mem r).mono (other q k))]] at this
  simp only [← (self p rfl).2, ← this]
  have zero v (m : v ∈ ramificationGroup p 0) : Z.pos (e v) = 0 := by simp [w.pos, mem_inertia.1 m.1]
  refine measure_congr ((s.mem p).mono fun z m => propext ⟨?_, fun k => ?_⟩)
  · rintro ⟨v, k, rfl⟩; exact ⟨(congrArg (· ∈ X) (w.gal v)).mpr ((ours v k.1).2 k.2), zero v k.1⟩
  obtain ⟨v, m, e⟩ := exists_inertia w m.1 k.2
  exact ⟨v, ⟨m, (ours v m).1 (e ▸ k.1)⟩, h.ext ((zero v m).trans k.2.symm) ((w.gal v).trans e)⟩

set_option linter.unusedVariables false in
theorem IsTower.exists_weil (h : IsTower γ D μ)
    (plain : ∀ z ∈ D p, Z.pos z = 0 → ∀ A ⊆ {z | 0 < Z.pos z}, MeasurableSet A → μ p ((z * ·) ⁻¹' A) = μ p A) :
    ∃ (ι : Qbar →ₐ[ℚ] PadicAlgCl p) (e : WeilGroup p ≃ₜ* D p), IsWeil γ ι e := h.exists_isWeil

theorem IsTower.eq_ram (h : IsTower γ D μ) {ι} {e : WeilGroup p ≃ₜ* D p} (w : IsWeil γ ι e) {R : ℝ → Subgroup (WeilGroup p)}
    (f : IsFiltration R) (normal : ∀ s, (R s).Normal) (zero : R 0 = WeilGroup.inertia p)
    (crossing : ∀ U : Subgroup (WeilGroup p), U.Normal → IsOpen (U : Set (WeilGroup p)) → μ p ((fun w => (e w : Z)) '' (↑(R 0) \ ↑U)) =
      .ofReal (Real.log p) * ∫⁻ r in Ioi 0, 1 - (U.relIndex (R r) : ENNReal)⁻¹) : R = ramificationGroup p := by
  have f' := Local.isFiltration_ram p
  rw [← ram_zero] at zero
  have same (U : Subgroup (PadicAbsoluteGaloisGroup p)) [U.Normal] (o : IsOpen (U : Set (PadicAbsoluteGaloisGroup p))) := sup_eq_sup (U := U.comap gal ⊓ R 0) f f' zero
    (fun U n o => (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 p.2.log_pos).ne' ENNReal.ofReal_ne_top).1 ((crossing U n o).symm.trans (zero ▸ h.crossing_inertia w U o)))
    inferInstance ((o.preimage continuous_gal).inter f.isOpen) inf_le_right
  have le {A B : Subgroup (WeilGroup p)} (c : IsCompact (B : Set (WeilGroup p)))
      (h : ∀ (U : Subgroup (PadicAbsoluteGaloisGroup p)) [U.Normal], IsOpen (U : Set (PadicAbsoluteGaloisGroup p)) → A ⊔ U.comap gal ⊓ R 0 = B ⊔ U.comap gal ⊓ R 0) : A ≤ B := fun v m =>
    Local.gal_injective.mem_set_image.1 <| mem_of_quotients (c.image continuous_gal).isClosed fun U _ o => by
      obtain ⟨b, n, u, k, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 ((h U o).le (Subgroup.mem_sup_left m))
      exact ⟨_, ⟨b, n, rfl⟩, by simpa using k.1⟩
  exact funext fun s => (le (f'.compact s) fun U _ o => same U o s).antisymm (le (f.compact s) fun U _ o => (same U o s).symm)

end QuaternionForms.Weil
