import Gln.Reciprocity.FontaineMazur.DeRham.Sections.RiemannRoch.IntegrableDivisors
import Gln.Reciprocity.FontaineMazur.DeRham.Sections.RiemannRoch.Dimension
import Gln.Reciprocity.FontaineMazur.DeRham.Sections.RiemannRoch.MarkingSteps
import Gln.Reciprocity.FontaineMazur.Fibres.Continuity
import Gln.Reciprocity.FontaineMazur.Marks.FrobeniusLaw
import Gln.Reciprocity.FontaineMazur.Fibres.DivisibleValues

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice RealFiltration

namespace FontaineMazurTheory.DeRham

open Cover Fibres

variable {Λ : DepthSpace} {E W B : Bundle Λ} [IsSpace W] {ι : Type*} {P : PrimeDepths Λ} {s : Finset ι} {a : ι → ℝ} {d : ℝ}

theorem Roch.tendsto_dist_eta {K : Type} [Fintype K] [Group K] {bad : Finset ℕ} {law : ℕ → K → ℝ} (V : PlaceDepths P bad law)
    {z z' : Marking K W} {b l h : ℝ} {J : Finset ℝ} (hb : 0 < b) (zero : ∀ v ∉ Icc l h, z v = 0) (zero' : ∀ v ∉ Icc l h, z' v = 0)
    (finite : (range z).Finite) (eq : ∀ v ∉ J, z v = z' v) (κ : K) :
    Tendsto (fun x => dist (eta V b z x κ) (eta V b z' x κ)) atTop (𝓝 0) := by
  obtain ⟨M, le⟩ := (((finite.union (J.finite_toSet.image z')).prod (finite_univ (α := K))).image fun v => ‖v.1 v.2‖).bddAbove
  have norm v κ : ‖z v κ‖ ≤ M := le ⟨(z v, κ), ⟨.inl ⟨v, rfl⟩, trivial⟩, rfl⟩
  have norm' v κ : ‖z' v κ‖ ≤ M := by
    by_cases mem : v ∈ J
    · exact le ⟨(z' v, κ), ⟨.inr ⟨v, mem, rfl⟩, trivial⟩, rfl⟩
    · exact eq v mem ▸ norm v κ
  refine tendsto_order.2 ⟨fun _ lt => .of_forall fun _ => lt.trans_le dist_nonneg, fun e pos => ?_⟩
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt pos (J.card * (2 * M))
  obtain ⟨x₀, spread⟩ := (eventually_spread hε).exists
  filter_upwards [eventually_ge_atTop (x₀ + h)] with x hx
  refine (dist_eta_le_of_eq V spread hb (carries_between (u := x₀) zero (by linarith) le_rfl)
    (carries_between zero' (by linarith) le_rfl) (fun p hp => ?_) norm norm' (J := J) le_rfl
    (fun v hv => eq v fun mem => by simpa using hv v mem) κ).trans_lt (by linarith)
  have := Finset.mem_filter.1 hp
  exact (le_log_iff_exp_le (mod_cast this.2.pos)).2 (Nat.ceil_le.1 (Finset.mem_Icc.1 this.1).1)

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] {V : PlaceDepths P (Primes.ramified F) (Primes.law F)}
  {S : (Pt Gal(F/ℚ) → ℝ) → E.Sub} {L : Pt Gal(F/ℚ) → ℝ} {b M : ℝ} {z : Marking Gal(F/ℚ) W} {u r : ι → ℝ}

theorem along_galoisLaw (X : Scales ℕ) [X.IsFar] : (galoisLaw F).Along X :=
  ⟨fun _ cont supp => (tendsto_frobeniusSum_galois F cont supp).comp X.tendsto_log_factor⟩

theorem IsMarked.tendsto_meanAbove {D : ι → Pt Gal(F/ℚ) → ℝ} {y : ι → RealFiltration W.Sub} (m : IsMarked s D y a)
    (profile : ∀ i ∈ s, IsProfile (D i)) (h : IsWeakCurve V.toPlaces d S) (t : Tensor E W B) (hL : IsDivisor L)
    (avoids : ∀ i ∈ s, ∀ x, L x = 0 ∨ D i x = 0) (room : ∑ i ∈ s, a i * deg (D i) ≤ d) (κ : Gal(F/ℚ)) :
    Tendsto (fun x => meanAbove (etaAt V.toPlaces s D y ⟨x, κ⟩) (deg L - d)) atTop
      (𝓝 (d * val (t.left (S L) ⊓ s.inf fun i => condition t S (D i) (y i)))) := by
  refine tendsto_iff_seq_tendsto.2 fun x far => (tendsto_iff_ultrafilter ..).2 fun U le => ?_
  let X : Scales ℕ := ⟨U, fun n => exp (x n), fun _ => exp_pos _, id, le⟩
  have : X.IsFar := ⟨tendsto_exp_atTop.comp (far.mono_left le)⟩
  have := along_galoisLaw (F := F) X
  have m' : IsMarked s (fun i => right ⟨0, κ⟩ (D i)) y a := ⟨fun i hi => (m.divisor i hi).right _,
    fun i hi j hj ne v => by simpa [right] using m.apart i hi j hj ne _, m.nonneg, m.mem⟩
  have eq := Dimension.val_eq m' (h.rightTranslate ⟨0, κ⟩) t X (hL.right ⟨0, κ⟩)
    (fun i hi v => by simpa [right] using avoids i hi _) (by simpa using room)
  simp only [condition, right_smul, right_right, inv_mul_cancel, right_one, deg_right, Pt.frequency_mk, exp_zero, one_mul] at eq ⊢
  rw [eq, ← meanAbove_harderNarasimhan]
  refine ((m'.filtLim_etaAt (fun i hi => (profile i hi).right_sheet κ) X).tendsto_relVal (.const _)).congr fun n => ?_
  have point : (⟨x n, κ⟩ : Pt Gal(F/ℚ)) = X.point n * ⟨0, κ⟩ := Pt.ext (by simp [X]) (by simp)
  rw [Function.comp_apply, point]
  simp only [meanAbove, etaAt, Places.depthAt, right, Pt.frequency_mul, Pt.frequency_mk, exp_zero, mul_one,
    one_mul, mul_assoc]

omit [IsSpace W] in
theorem IsProfile.eventually_pairing_depthAt (h : IsProfile L) (x : ℝ) (κ : Gal(F/ℚ)) :
    ∀ᶠ N in atTop, ∀ w y : RealFiltration W.Sub, pairing (V.toPlaces.depthAt L ⟨x, κ⟩) w y =
      ∑ v ∈ (Finset.range N).filter Nat.Prime ×ˢ Finset.univ,
        pairing (L ⟨x - log v.1, v.2⁻¹ * κ⟩ • (exp x / v.1) • V v.1 v.2) w y := by
  filter_upwards [V.toPlaces.eventually_depthAt_eq h.hasCompactSupport ⟨x, κ⟩] with N eq w y
  have apart := (apart_depth V one_pos x ((Finset.range N).filter Nat.Prime ×ˢ Finset.univ)).smul
    fun (v : ℕ × Gal(F/ℚ)) _ => h.1.apply_nonneg ⟨x - log v.1, v.2⁻¹ * κ⟩
  simp only [one_mul] at apart
  rw [← pairing_sum_depth apart.nonneg fun i hi j hj => apart.disjoint i hi j hj, eq, Finset.sum_product, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [PlaceDepths.toPlaces_chart]
  split_ifs with prime
  · refine Finset.sum_congr rfl fun g _ => ?_
    rw [Places.weight, show (Pt.frob p g)⁻¹ * ⟨x, κ⟩ = ⟨x - log p, g⁻¹ * κ⟩ from Pt.ext (neg_add_eq_sub _ _) rfl,
      Pt.frequency_mk, exp_sub, exp_log (mod_cast prime.pos), smul_smul, mul_comm]
  · refine Finset.sum_eq_zero fun g hg => ?_
    rw [le_antisymm (((Finset.single_le_sum (fun g _ => V.nonneg p g) hg).trans (sum_places_le p)).trans_eq (P.eq_zero prime))
      (V.nonneg p g), smul_zero]

theorem IsMarked.eta_eq_etaAt {D : ι → Pt Gal(F/ℚ) → ℝ} {y : ι → RealFiltration W.Sub} (m : IsMarked s D y a)
    (profile : ∀ i ∈ s, IsProfile (D i)) (hb : 0 < b)
    (eq : ∀ i ∈ s, ∀ v κ, D i ⟨log b + v, κ⟩ ≠ 0 → z v κ = (D i ⟨log b + v, κ⟩).toNNReal • y i)
    (zero : ∀ v κ, (∀ i ∈ s, D i ⟨log b + v, κ⟩ = 0) → z v κ = 0) (x : ℝ) (κ : Gal(F/ℚ)) :
    eta V b z x κ = etaAt V.toPlaces s D y ⟨log b + x, κ⟩ := by
  have large : ∀ᶠ p : ℕ in atTop, z (x - log p) = 0 := by
    filter_upwards [s.eventually_all.2 fun i hi => eventually_apply_frob_eq_zero (profile i hi).hasCompactSupport ⟨log b + x, 1⟩]
      with p hp
    exact funext fun g => zero _ _ fun i hi => (congrArg (D i) (Pt.ext (by simp; ring) (by simp))).trans (hp i hi g⁻¹)
  obtain ⟨N, large, sum⟩ := ((eventually_forall_ge_atTop.2 large).and
    (s.eventually_all.2 fun i hi => (profile i hi).eventually_pairing_depthAt (V := V) (W := W) (log b + x) κ)).exists
  have freq : exp (log b + x) = b * exp x := by rw [exp_add, exp_log hb]
  rw [eta_eq V hb.le (s := (Finset.range N).filter Nat.Prime)
    (fun p hp ne => by simpa [hp] using not_le.1 (mt (large p) ne)) (by simp), etaAt, Pt.frequency_mk, freq]
  congr 1
  refine barycentre_eq_barycentre fun w => ?_
  rw [Finset.sum_congr rfl fun i hi => sum i hi w (y i), Finset.sum_comm, freq]
  refine Finset.sum_congr rfl fun v hv => ?_
  have nonneg := (apart_depth V hb x _).nonneg v hv
  rw [add_sub_assoc]
  by_cases! none : ∀ i ∈ s, D i ⟨log b + (x - log v.1), v.2⁻¹ * κ⟩ = 0
  · rw [zero _ _ none, pairing_zero_right nonneg, Finset.sum_eq_zero fun i hi => by rw [none i hi, zero_smul, pairing_zero_depth]]
  · obtain ⟨i, hi, ne⟩ := none
    rw [Finset.sum_eq_single_of_mem i hi fun j hj lt => by
      rw [(m.apart j hj i hi lt _).resolve_right ne, zero_smul, pairing_zero_depth], eq i hi _ _ ne, pairing_smul_right nonneg,
      Real.coe_toNNReal _ ((m.divisor i hi).apply_nonneg _)]

variable {y : ι → Gal(F/ℚ) → RealFiltration W.Sub}

omit [IsSpace W] in
theorem isMarked_cells (apart : (s : Set ι).PairwiseDisjoint fun j => Ico (u j) (u j + r j))
    (mem : ∀ j ∈ s, 0 ≤ a j ∧ ∀ κ, y j κ ∈ Icc (const (-a j)) (const 0)) :
    IsMarked (s ×ˢ Finset.univ) (fun i => cell (Ico (u i.1) (u i.1 + r i.1)) i.2) (fun i => y i.1 i.2) fun i => a i.1 := by
  refine ⟨fun _ _ => Roch.isDivisor_cell .., fun i hi j hj ne x => ?_, fun i hi => (mem _ (Finset.mem_product.1 hi).1).1,
    fun i hi => (mem _ (Finset.mem_product.1 hi).1).2 _⟩
  by_contra! h
  have h₁ := mem_of_indicator_ne_zero h.1
  have h₂ := mem_of_indicator_ne_zero h.2
  exact ne (Prod.ext (apart.elim_set (Finset.mem_product.1 hi).1 (Finset.mem_product.1 hj).1 _ h₁.1 h₂.1) (h₁.2.symm.trans h₂.2))

theorem IsStep.tendsto_dist_etaAt (step : IsStep b z s u r y)
    (mem : ∀ j ∈ s, 0 ≤ a j ∧ ∀ κ, y j κ ∈ Icc (const (-a j)) (const 0)) (κ : Gal(F/ℚ)) :
    Tendsto (fun x => dist (etaAt V.toPlaces (s ×ˢ Finset.univ) (fun i => cell (Ico (u i.1) (u i.1 + r i.1)) i.2)
      (fun i => y i.1 i.2) ⟨log b + x, κ⟩) (eta V b z x κ)) atTop (𝓝 0) := by
  classical
  have (v : ℝ) : ∃ w ∈ insert 0 (y '' s), (∀ j ∈ s, log b + v ∈ Ico (u j) (u j + r j) → w = y j) ∧
      ((∀ j ∈ s, log b + v ∉ Ico (u j) (u j + r j)) → w = 0) := by
    by_cases! h : ∀ j ∈ s, log b + v ∉ Ico (u j) (u j + r j)
    · exact ⟨0, .inl rfl, fun j hj mem => (h j hj mem).elim, fun _ => rfl⟩
    · obtain ⟨i, hi, h⟩ := h
      exact ⟨y i, .inr ⟨i, hi, rfl⟩, fun j hj mem => congrArg y (step.apart.elim_set hi hj _ h mem), fun k => (k i hi h).elim⟩
  choose z' values eq zero using this
  obtain ⟨J, ends⟩ : ∃ J : Finset ℝ, ∀ j ∈ s, u j - log b ∈ J ∧ u j + r j - log b ∈ J :=
    ⟨s.image (u · - log b) ∪ s.image fun j => u j + r j - log b, fun j hj =>
      ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)⟩⟩
  obtain ⟨l, hl⟩ := J.bddBelow
  obtain ⟨h, hh⟩ := J.bddAbove
  have out : ∀ v ∉ Icc l h, ∀ j ∈ s, log b + v ∉ Icc (u j) (u j + r j) := fun v hv j hj ⟨_, _⟩ =>
    hv ⟨by linarith [hl (ends j hj).1], by linarith [hh (ends j hj).2]⟩
  refine (Roch.tendsto_dist_eta V (z := z') (z' := z) (J := J) step.scale_pos
    (fun v hv => zero v fun j hj mem => out v hv j hj (Ico_subset_Icc_self mem)) (fun v hv => step.eq_zero v (out v hv))
    (((s.finite_toSet.image y).insert 0).subset (range_subset_iff.2 values)) (fun v hv => ?_) κ).congr fun x => ?_
  · by_cases! k : ∀ j ∈ s, log b + v ∉ Icc (u j) (u j + r j)
    · rw [step.eq_zero v k, zero v fun j hj mem => k j hj (Ico_subset_Icc_self mem)]
    · obtain ⟨j, hj, ge, le⟩ := k
      have lt := le.lt_of_ne fun e => hv (by simpa [← e] using (ends j hj).2)
      rw [eq v j hj ⟨ge, lt⟩, step.eq j hj v ⟨ge.lt_of_ne fun e => hv (by simpa [e] using (ends j hj).1), lt⟩]
  · congr 1
    refine (isMarked_cells step.apart mem).eta_eq_etaAt (fun _ _ => isProfile_cell ..) step.scale_pos (fun i hi v g ne => ?_)
      (fun v g none => congrFun (zero v fun j hj k => ?_) g) x κ
    · obtain ⟨k, rfl : g = i.2⟩ := mem_of_indicator_ne_zero ne
      rw [eq v _ (Finset.mem_product.1 hi).1 k, Roch.cell_apply, if_pos ⟨k, rfl⟩, toNNReal_one, one_smul]
    · have := none (j, g) (by simpa)
      rw [Roch.cell_apply, if_pos ⟨k, rfl⟩] at this
      exact one_ne_zero this

theorem IsStep.tendsto_meanAbove (step : IsStep b z s u r y) (h : IsWeakCurve V.toPlaces d S) (t : Tensor E W B)
    (mem : ∀ j ∈ s, 0 ≤ a j ∧ ∀ κ, y j κ ∈ Icc (const (-a j)) (const 0)) (hL : IsDivisor L)
    (avoids : ∀ j ∈ s, ∀ x, x.u ∈ Ico (u j) (u j + r j) → L x = 0) (room : ∑ j ∈ s, a j * r j ≤ d) (κ : Gal(F/ℚ)) :
    Tendsto (fun x => meanAbove (eta V b z x κ) (deg L - d)) atTop
      (𝓝 (d * val (t.left (S L) ⊓ s.inf fun j => sections t S (Ico (u j) (u j + r j)) (y j)))) := by
  have := (isMarked_cells step.apart mem).tendsto_meanAbove (fun _ _ => isProfile_cell ..) h t hL
    (fun i hi x => or_iff_not_imp_right.2 fun ne => avoids _ (Finset.mem_product.1 hi).1 x (mem_of_indicator_ne_zero ne).1)
    (by
      rw [Finset.sum_product]
      refine (Finset.sum_congr rfl fun j hj => ?_).trans_le room
      simp only [Roch.deg_cell, add_sub_cancel_left, max_eq_left (step.pos j hj).le, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp) κ
  rw [Finset.inf_product_left] at this
  exact (this.comp (tendsto_atTop_add_const_left _ (log b) tendsto_id)).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_meanAbove_le ..) (step.tendsto_dist_etaAt mem κ))

end FontaineMazurTheory.DeRham
