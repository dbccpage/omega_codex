import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Cover.FunctionLattice

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

open Metric Frobenius

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {K : Type} [Group K] [CompactGroup K] {V : Frobenius P K}
  {𝓠 : Filter ℕ} {𝓜 : Filter (Set K → ℝ → G.Sub)} {Ω C : Set K} {ε : ℝ}

namespace HeckeEquidistribution

theorem exists_translate_inter_le (m : MeasurableSet Ω) : ∃ g : K, volume.real (Ω ∩ (g * ·) ⁻¹' Ω) ≤ volume.real Ω ^ 2 := by
  have shear := measurePreserving_mul_prod (volume : Measure K) volume
  have m' := shear.1 (m.prod m)
  obtain ⟨g, le⟩ := exists_le_lintegral (μ := volume) (measurable_measure_prodMk_left (ν := volume) m').aemeasurable
  rw [← Measure.prod_apply m', shear.measure_preimage (m.prod m).nullMeasurableSet, Measure.prod_prod] at le
  refine ⟨g, ?_⟩
  rw [inter_comm, sq]
  exact (ENNReal.toReal_mono (by finiteness) le).trans_eq ENNReal.toReal_mul

theorem real_preimage_mul (g : K) (Ω : Set K) : volume.real ((g * ·) ⁻¹' Ω) = volume.real Ω := by
  simp [Measure.real, measure_preimage_mul]

theorem exists_translate_diff_lt (m : MeasurableSet Ω) (pos : 0 < ε) :
    ∃ ρ > 0, ∀ g g' : K, dist g g' < ρ → volume.real ((g * ·) ⁻¹' Ω \ (g' * ·) ⁻¹' Ω) < ε := by
  obtain ⟨A, sub, closed, small⟩ := exists_isClosed_real_diff_lt volume m (half_pos pos)
  obtain ⟨U, sub', isOpen, small'⟩ := exists_isOpen_real_diff_lt volume m (half_pos pos)
  obtain ⟨ρ, hρ, thick⟩ := closed.isCompact.exists_thickening_subset_open isOpen (sub.trans sub')
  refine ⟨ρ, hρ, fun g g' lt => ?_⟩
  rw [← real_preimage_mul g] at small
  rw [← real_preimage_mul g'] at small'
  refine ((measureReal_mono fun k hk => ?_).trans (measureReal_union_le ..)).trans_lt ((add_lt_add small small').trans_eq (add_halves ε))
  by_cases mem : g * k ∈ A
  exacts [.inr ⟨thick (mem_thickening_iff.2 ⟨_, mem, by rwa [dist_mul_right, dist_comm]⟩), hk.2⟩, .inl ⟨hk.1, mem⟩]

structure IsCapacity (φ : Set K → ℝ) : Prop where
  empty : φ ∅ ≤ 0
  le_add : ∀ ⦃A B⦄, MeasurableSet A → MeasurableSet B → φ A ≤ φ B + volume.real (A \ B)
  supermodular : ∀ ⦃A B⦄, MeasurableSet A → MeasurableSet B → φ A + φ B ≤ φ (A ∪ B) + φ (A ∩ B)

variable {φ : Set K → ℝ}

theorem IsCapacity.invariant (hφ : IsCapacity φ) (h : V.Generates 𝓠)
    (le : ∀ g ∈ V.support, ∀ ⦃Ω⦄, MeasurableSet Ω → φ Ω ≤ φ ((g * ·) ⁻¹' Ω)) (m : MeasurableSet Ω) (g : K) :
    φ ((g * ·) ⁻¹' Ω) = φ Ω := by
  have m' (g : K) := measurable_const_mul g m
  have continuous : Continuous fun g : K => φ ((g * ·) ⁻¹' Ω) := Metric.continuous_iff.2 fun g ε pos =>
    (exists_translate_diff_lt m pos).imp fun ρ h => ⟨h.1, fun g' lt => abs_sub_lt_iff.2
      ⟨by linarith [hφ.le_add (m' g') (m' g), h.2 g' g lt], by linarith [hφ.le_add (m' g) (m' g'), h.2 g g' (dist_comm g' g ▸ lt)]⟩⟩
  simpa using h.apply_eq (f := fun g => -φ ((g⁻¹ * ·) ⁻¹' Ω)) (continuous.comp continuous_inv).neg
    (fun g mem κ => by simpa [preimage_preimage, mul_assoc] using le g mem (m' (g * κ)⁻¹)) g⁻¹

theorem IsCapacity.le_mul (hφ : IsCapacity φ) (invariant : ∀ ⦃Ω⦄, MeasurableSet Ω → ∀ g : K, φ ((g * ·) ⁻¹' Ω) = φ Ω)
    (m : MeasurableSet Ω) : φ Ω ≤ volume.real Ω * φ univ := by
  refine le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨c, hc, rfl⟩ : ∃ c > 0, 2 * c = ε := ⟨ε / 2, half_pos pos, by ring⟩
  let χ (A : {A : Set K // MeasurableSet A}) := φ A - volume.real A.1 * φ univ + c * volume.real A.1 ^ 2
  have bound (A) : χ A ≤ volume.real A.1 * (1 - volume.real A.1) + c := by
    have h₀ : 0 ≤ volume.real A.1 := measureReal_nonneg
    have h₁ : volume.real A.1 ≤ 1 := measureReal_le_one
    have h₂ : φ A ≤ volume.real A.1 := by linarith [hφ.empty, diff_empty (s := A.1) ▸ hφ.le_add A.2 .empty]
    have h₃ : φ A ≤ φ univ := by simpa using hφ.le_add A.2 .univ
    exact add_le_add (by nlinarith) (mul_le_of_le_one_right hc.le (pow_le_one₀ h₀ h₁))
  have bdd : BddAbove (range χ) := ⟨1 + c, forall_mem_range.2 fun A => by nlinarith [bound A, sq_nonneg (volume.real A.1 - 1 / 2)]⟩
  have step (A) : χ A ≤ max (2 * c) (iSup χ - c * c ^ 2) := by
    rcases le_total (volume.real A.1 * (1 - volume.real A.1)) c with le | ge
    · exact le_max_of_le_left (by linarith [bound A])
    obtain ⟨g, small⟩ := exists_translate_inter_le A.2
    have m := measurable_const_mul g A.2
    have h₁ := le_ciSup bdd ⟨_, A.2.union m⟩
    have h₂ := le_ciSup bdd ⟨_, A.2.inter m⟩
    have h₃ := invariant A.2 g ▸ hφ.supermodular A.2 m
    have h₄ : c * c ^ 2 ≤ c * (volume.real A.1 - volume.real (A.1 ∩ (g * ·) ⁻¹' A.1)) ^ 2 := by gcongr; linarith
    refine le_max_of_le_right ?_
    generalize iSup χ = s at h₁ h₂ ⊢
    simp only [χ] at h₁ h₂ ⊢
    rw [eq_sub_of_add_eq (measureReal_union_add_inter (s := A.1) m), real_preimage_mul] at h₁
    linarith
  have : Nonempty {A : Set K // MeasurableSet A} := ⟨⟨Ω, m⟩⟩
  have le := (le_ciSup bdd ⟨Ω, m⟩).trans ((le_max_iff.1 (ciSup_le step)).resolve_right (not_le.2 (sub_lt_self _ (by positivity))))
  simp only [χ] at le
  linarith [mul_nonneg hc.le (sq_nonneg (volume.real Ω))]

theorem lengthMod_le_above_add (V : Frobenius P K) (p : ℕ) (m : MeasurableSet C) {t : ℝ} (ht : 0 ≤ t) (S T : G.Sub) :
    lengthMod (t • P p) S T ≤ lengthMod (t • V.above p C) S T + t * log p * (V.law p).real Cᶜ * val S := by
  have nonneg := smul_nonneg ht (V.above_nonneg p m.compl)
  rw [← V.above_add_compl p m, smul_add, mul_assoc t, ← V.size_above p m.compl, ← size_smul,
    lengthMod_add (Depth.smul_inf_smul_eq_zero (V.above_inf_eq_zero p m m.compl disjoint_compl_right) ht ht)]
  exact add_le_add le_rfl ((lengthMod_le nonneg S T).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (CompleteMetricLattice.val_nonneg _)) (size_nonneg nonneg)))

theorem exists_relAt_le {ι : Type} {F : Filter ι} {a b : Moment ι → G.Sub} (h : V.Generates 𝓠) (le : ModLE (V.pieces F atTop 1) 0 a b)
    (pos : 0 < ε) : ∃ Q ∈ 𝓠, ∀ᶠ i in F, ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ p : ℕ in atTop, p ∈ Q → p.Prime → ∀ u,
      relAt P p (θ * exp u) (a ⟨i, p, u⟩) (b ⟨i, p, u⟩) ≤ ε := by
  have e : 0 < ε / 3 := by positivity
  obtain ⟨ρ, hρ, le⟩ := exists_boundOn_of_eventually e.le (le _ e)
  obtain ⟨Q, hQ, T, hT, small⟩ := eventually_inf.1 ((h.tendsto_one _ (closedBall_mem_nhds 1 hρ)).eventually_le_const e)
  have m : MeasurableSet (closedBall (1 : K) ρ) := measurableSet_closedBall
  refine ⟨Q, hQ, (le _ e).mono fun i le => ?_⟩
  filter_upwards [le, self_mem_nhdsWithin] with θ le (hθ : 0 < θ)
  filter_upwards [le, hT] with p le hT mem hp u
  rw [relAt_le_iff hp (by positivity)]
  grw [lengthMod_le_above_add V p m (by positivity), le u _ ⟨V.above_nonneg p m, le_rfl⟩, V.size_above_le p m, val_le_one',
    small p ⟨mem, hT⟩]
  linarith

theorem fine_marks (h : V.Generates 𝓠) (moving : IsMoving P 𝓜 volume) (moves : V.Moves atTop 𝓜) (m : MeasurableSet Ω) :
    Fine P ⊤ 𝓠 𝓜 fun Z => Z Ω := fun ε pos => by
  have same := moves.modSame moving tendsto_id 1 m
  simp only [one_smul, preimage_id'] at same
  obtain ⟨Q, hQ, le⟩ := exists_relAt_le h same.1 (half_pos pos)
  obtain ⟨Q', hQ', ge⟩ := exists_relAt_le h same.2 (half_pos pos)
  refine ⟨_, inter_mem hQ hQ', ?_⟩
  filter_upwards [le, ge, (moving.tame m).tame pos] with Z le ge tame
  obtain ⟨θ, hθ, le, ge⟩ := (eventually_mem_nhdsWithin.and (le.and ge)).exists
  obtain ⟨N, large⟩ := eventually_atTop.1 (le.and ge)
  refine tame.of_congruent (N := N) hθ (.of_forall fun u p mem hp le => ?_)
  obtain ⟨le, ge⟩ := large p (mod_cast le)
  exact (add_le_add (le mem.1 hp u) (ge mem.2 hp u)).trans_eq (add_halves ε)

theorem exists_val_inf_le (moving : IsMoving P 𝓜 volume) (moves : V.Moves atTop 𝓜) (e : Embedding G.toBundle G.toBundle) {g : K}
    (mem : g ∈ V.support) (m : MeasurableSet Ω) (pos : 0 < ε) :
    ∀ᶠ Z in 𝓜, ∀ R : ℝ → G.Sub, Rational P atTop R → ∃ c, ∀ᶠ u in atTop,
      val (e.sub (Z Ω (u + c)) ⊓ R (u + c)) ≤ val (e.sub (Z ((g * ·) ⁻¹' Ω) u) ⊓ R u) + 6 * ε := by
  obtain ⟨ρ, hρ, le⟩ := exists_boundOn_of_eventually (V := V) (F := 𝓜) (a := fun m => m.index Ω m.next)
    (b := fun m => m.index ((g * ·) ⁻¹' Ω) m.u) pos.le ((moves.modSame moving tendsto_id g m).2 _ pos)
  have mb : MeasurableSet (closedBall g ρ) := measurableSet_closedBall
  obtain ⟨η, hη, often⟩ : ∃ η > 0, ∃ᶠ p in atTop, η < (V.law p).real (closedBall g ρ) := by
    by_contra! no
    exact mem _ (closedBall_mem_nhds g hρ) (tendsto_zero_of_eventually_le (fun _ => measureReal_nonneg) no)
  have small := mul_pos pos hη
  filter_upwards [le _ small, (moving.tame (measurable_const_mul g m)).tame pos] with Z le tame R hR
  obtain ⟨θ, (hθ : 0 < θ), le, tame, hR⟩ :=
    (eventually_mem_nhdsWithin.and (le.and (tame.eventually.and (rational_iff.1 hR _ small).eventually))).exists
  obtain ⟨p, share, le, large, (deep : _ ≤ θ * (ε * η) * log p), one_lt⟩ := (often.and_eventually (le.and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop θ⁻¹).and ((((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (mul_pos hθ small)).eventually_ge_atTop (θ⁻¹ + θ⁻¹)).and (eventually_gt_atTop 1))))).exists
  refine ⟨log p, hR.mono fun u hR => ?_⟩
  have t : 0 < θ * exp u := by positivity
  have hlog : 0 < log p := log_pos (mod_cast one_lt)
  have hδ := smul_nonneg t.le (V.above_nonneg p mb)
  have big : θ * exp u * (log p * η) ≤ size ((θ * exp u) • V.above p (closedBall g ρ)) := by rw [size_smul, V.size_above p mb]; gcongr
  have h₁ := (e.lengthMod_sub ..).trans_le (le u _ ⟨V.above_nonneg p mb, le_rfl⟩)
  have h₂ := (lengthMod_mono (smul_le_smul_of_nonneg_left (V.above_le p mb) t.le) le_rfl le_rfl).trans
    ((lengthMod_eq_mul_relAt ..).trans_le (mul_le_mul_of_nonneg_left (relAt_le_distAt'.trans (hR.distAt_le p trivial large)) (by positivity)))
  have h₃ := ((eventually_top.1 tame u).height.map e).contact_le
    (hR.height.mono (mul_le_of_le_one_right pos.le (share.le.trans measureReal_le_one)) le_rfl) hδ
  have all := (le_lengthMod hδ (e.sub (Z Ω (u + log p)) ⊓ R (u + log p)) (e.sub (Z ((g * ·) ⁻¹' Ω) u) ⊓ R u)).trans
    ((lengthMod_inf_le hδ ..).trans (add_le_add_three ((lengthMod_mono le_rfl inf_le_left le_rfl).trans h₁)
      ((lengthMod_mono le_rfl inf_le_right le_rfl).trans h₂) h₃))
  refine le_of_mul_le_mul_left ?_ (big.trans_lt' (by positivity))
  rw [size_smul] at all big ⊢
  rw [div_eq_mul_inv] at all
  linarith [mul_le_mul_of_nonneg_left big pos.le, mul_le_mul_of_nonneg_left deep (exp_pos u).le]

theorem val_inf_le (h : V.Generates 𝓠) (moving : IsMoving P 𝓜 volume) (moves : V.Moves atTop 𝓜)
    (e : Embedding G.toBundle G.toBundle) (m : MeasurableSet Ω) (pos : 0 < ε) :
    ∀ᶠ Z in 𝓜, ∀ R : ℝ → G.Sub, Rational P atTop R → ∀ᶠ u in atTop, val (e.sub (Z Ω u) ⊓ R u) ≤ volume.real Ω * val (R u) + ε := by
  have := h.thick
  let F := 𝓜 ×ˢ 𝓟 {R : ℝ → G.Sub | Rational P atTop R}
  let S (Ω : Set K) (i : ((Set K → ℝ → G.Sub) × (ℝ → G.Sub)) × ℝ) := e.sub (i.1.1 Ω i.2) ⊓ i.1.2 i.2
  suffices ∀ᶠ i in F.curry atTop, val (S Ω i) ≤ volume.real Ω * val (i.1.2 i.2) + ε from
    eventually_prod_principal_iff.1 (eventually_curry_iff.1 this)
  have moved {g Ω ε} (mem : g ∈ V.support) (m : MeasurableSet Ω) (pos : 0 < ε) :
      ∀ᶠ i in F.curry atTop, val (S Ω i) ≤ val (S ((g * ·) ⁻¹' Ω) i) + ε := by
    have small : 0 < ε / 10 := by positivity
    have rational : ∀ᶠ i in F, Rational P atTop i.2 := tendsto_principal.1 tendsto_snd
    obtain ⟨Q, hQ, fine⟩ := ((((fine_marks h moving moves m).germ (l := atTop)).comp (F' := F) tendsto_fst).map fun _ => e).inf
      (fine_of_rational rational) _ small
    obtain ⟨s, hs, share⟩ := this.exists_share Q hQ
    rw [eventually_curry_iff]
    filter_upwards [fine, rational, tendsto_fst.eventually (exists_val_inf_le moving moves e mem m small)] with i fine rational le
    obtain ⟨c, le⟩ := le _ rational
    obtain ⟨a, const⟩ := fine.exists_val share hs
    filter_upwards [le, const, (IsRange.tendsto_add atTop c).eventually const] with u le h₁ h₂
    simp only [S]
    linarith [(abs_le.1 h₁).2, (abs_le.1 h₂).1]
  refine mem_iff_ultrafilter.2 fun 𝒰 le => ?_
  have limit (Ω) : ∃ a, Tendsto (fun i => val (S Ω i)) 𝒰 (𝓝 a) :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds (𝒰.map fun i => val (S Ω i))
      (tendsto_principal.2 (.of_forall fun _ => ⟨CompleteMetricLattice.val_nonneg _, val_le_one' _⟩))).imp fun _ h => h.2
  choose φ lim using limit
  have grading := moving.along (tendsto_fst.comp (tendsto_fst.mono_left (le.trans curry_le_prod))) Prod.snd
  have cut {Ω a} (h : AsympEq 𝒰.toFilter (fun i => i.1.1 Ω i.2) a) :
      Tendsto (fun i => val (e.sub (a i) ⊓ i.1.2 i.2)) 𝒰 (𝓝 (φ Ω)) :=
    ((h.map e.sub).inf .rfl).tendsto_val (lim Ω)
  have capacity : IsCapacity φ := by
    refine ⟨le_of_tendsto' (cut grading.empty) (by simp), fun A B a b => ?_, fun A B a b => ?_⟩
    · refine le_of_tendsto_of_tendsto' (lim A) ((lim B).add (grading.tendsto_relVal a b)) fun i => ?_
      have : relVal (S A i) (S B i) ≤ relVal (i.1.1 A i.2) (i.1.1 B i.2) :=
        (relVal_inf_eq_of_le inf_le_right _).trans_le ((relVal_mono inf_le_left le_rfl).trans_eq (e.relVal_sub ..))
      simp only [Function.comp]
      linarith [val_sub_val (S A i) (S B i), relVal_nonneg (S B i) (S A i)]
    · refine le_of_tendsto_of_tendsto' ((lim A).add (lim B)) ((cut (grading.union a b)).add (cut (grading.inter a b))) fun i => ?_
      simpa only [S, Function.comp, SupHomClass.map_sup, InfHomClass.map_inf, inf_comm (i.1.2 i.2)] using
        val_inf_supermodular (i.1.2 i.2) (e.sub (i.1.1 A i.2)) (e.sub (i.1.1 B i.2))
  have key := capacity.le_mul (fun _ => capacity.invariant h fun g mem Ω m => le_of_forall_pos_le_add fun ε pos =>
    le_of_tendsto_of_tendsto (lim _) ((lim _).add_const ε) (le (moved mem m pos))) m
  filter_upwards [(lim Ω).eventually_lt (((cut grading.univ).const_mul (volume.real Ω)).add_const ε) (by linarith)] with i lt
  simpa using lt.le

end HeckeEquidistribution

end FontaineMazurTheory.Monodromy
