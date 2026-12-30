import Gln.GaussianModel.SteinbergRankThree.Coordinates.Values.Exchange
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.Inequalities
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.Invariance
import Gln.GaussianModel.MaassForms.RichFields.Cancellation
import Gln.GaussianModel.MaassForms.RichFields.SubspaceComparison
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Maass.Adic Half Set

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {σ : Scale} {K : Lin} [Tensor K] [Complete K]
  (𝒜 : Adic σ F K) {z ζ : Fin 3 → F} {B w w' : ℝ} {β β' : Addr → ℝ} {M M' : Set (Mark F K)} {S T : Set Site} {X Y N : K.Sub Unit}

private theorem pow_unit' (X : K.Sub Unit) : X.pow Unit = X := by ext; simp [Unique.forall_iff]

theorem step_le (h : IsThickness β) (p : 0 < β 0) (e : count 𝒜 z w (insert ⟨0, β, Y⟩ M) = count 𝒜 z w M) : step 𝒜 z w M ≤ Y := sInf_le ⟨β, h, p, e⟩

namespace Values

theorem eventually_marks (hM : IsProblem M) : ∀ᶠ T in Site.large, ∀ μ ∈ M, On T μ.sub := hM.finite.eventually_all.2 fun _ _ => eventually_on _

theorem count_insert_eq_iff (hz : LinearIndependent ℚ_[ℓ] z) (hw : 0 < w) (hM : IsProblem M) (h : IsThickness β) {R : Chart (Idx (stdLevel σ) w)}
    (t : 𝒜.top R = ⊤) (d : Disjoint T R.sites) (o : ∀ μ ∈ M, On T μ.sub) (y : On T Y) :
    count 𝒜 z w (insert ⟨0, β, Y⟩ M) = count 𝒜 z w M ↔ sol 𝒜 z R M ≤ kernel 𝒜 z R 0 β ⊔ Y := by
  rw [← excess_eq_zero₂, excess_solutions_eq 𝒜 R hz (isLevel_stdLevel σ) hw hM h (fun μ m => On.mono (o μ m) d.subset_compl_right) (by sites)]
  simp [t, hw.ne', sub_eq_zero, eq_comm (a := count 𝒜 z w M)]

variable [IsRich K]

theorem exists_least {K' : Lin} [Tensor K'] [Complete K'] (j : SitedFieldEmbedding K K') {Y' : K'.Sub Unit} (s : S.Countable) (t : T.Countable) (d : Disjoint T S)
    (n : On S N) (x : On (S ∪ T) X) (y : On T Y') (l : j X ≤ j N ⊔ Y') : ∃ Y, On T Y ∧ j Y ≤ Y' ∧ X ≤ N ⊔ Y := by
  obtain rfl | p := eq_top_or_lt_top N; exact ⟨⊥, by simp⟩
  obtain ⟨Y, e⟩ : ∃ Y : K.Sub Unit, ∀ Z, Z ≤ Y ↔ j Z ≤ Y' := ⟨⨆ Z : {Z // j Z ≤ Y'}, Z.1, fun Z =>
    ⟨fun l => (j.mono l).trans ((j.map_iSup _).trans_le (iSup_le (·.2))), fun l => le_iSup_of_le ⟨Z, l⟩ le_rfl⟩⟩
  have b := (e Y).1 le_rfl
  have o : On T Y := by
    refine ⟨T, le_rfl, t, fun g f => eq_of_le_of_rk_le ((e _).2 ?_) (by simp)⟩
    obtain ⟨U, u, -, k⟩ := y
    rw [← k g fun s m => f s (u m)]; simpa using b
  refine ⟨Y, o, b, ?_⟩
  obtain ⟨c, new⟩ := exists_cancel p s n (by simp) t
  have := c.disjoint
  have : c.down X ≤ Y := (e _).2 <| by
    rw [c.map_down, ← (c.map j).down_off (Y := Y') (by rw [c.map_new]; sites), ← (c.map j).down_sup_kernel Y']
    exact Cancel.down_mono _ (by rwa [pow_unit', sup_comm])
  rw [← c.down_off (Y := Y) (by sites), c.down_le_iff (by sites) (by sites)] at this
  simpa [pow_unit', sup_comm] using this

theorem exists_jets (h : IsBoundedThickness β) (hz : HasBoundedDistortion z B) (l : ∀ v, 0 < β v → jetCostInterpolationConst B * β v ≤ w) (hM : IsProblem M) (t : T.Countable)
    (o : ∀ μ ∈ M, On T μ.sub) : ∃ (R : Chart (Idx (stdLevel σ) w)) (c : Cancel R.sites (kernel 𝒜 z R 0 β) ⊤),
      𝒜.top R = ⊤ ∧ Disjoint T R.sites ∧ Disjoint c.new T ∧ ∀ Y, On T Y → exc (c.down (sol 𝒜 z R M)) Y = reading 𝒜 z w M β Y := by
  have hw := h.degree_pos l
  have hm := isLevel_stdLevel σ
  have p := mass_pos h.1 h.pos
  obtain ⟨R, d, top, off⟩ := hM.exists_chart 𝒜 hm.poly hw t
  have e := h.rk_kernel 𝒜 hz hm l R
  rw [top] at e
  obtain ⟨c, new⟩ := exists_cancel (E := ⊤) (lt_top_iff_ne_top.2 fun k : kernel 𝒜 z R 0 β = ⊤ => by simpa [k, p.ne', hw.ne'] using e.symm)
    R.sites.countable_toSet (on_kernel 𝒜 R) (by simp) t
  refine ⟨R, c, top, d, new, fun Y y => ?_⟩
  have := c.disjoint
  have := on_sol 𝒜 (z := z) R o
  rw [c.excess_down_left_eq_div (by sites) (by sites), e, pow_unit', pow_unit', inf_top_eq, sup_comm, excess_solutions_eq 𝒜 R hz.indep hm hw hM h.1 off (by sites)]
  simp [top, reading, div_div_div_cancel_right₀ (pow_pos hw 3).ne']

end Values
open Values
variable [IsRich K]

theorem IsBoundedThickness.count_eq (h : IsBoundedThickness β) (hz : HasBoundedDistortion z B) (l : ∀ v, 0 < β v → jetCostInterpolationConst B * β v ≤ w) (Y : K.Sub Unit) :
    count 𝒜 z w {⟨0, β, Y⟩} = w ^ 3 - mass β * (1 - rk Y) := by
  have hw := h.degree_pos l
  have hm := isLevel_stdLevel σ
  have hM : IsProblem {(⟨0, β, Y⟩ : Mark F K)} := ⟨finite_singleton _, by simpa using h.1⟩
  obtain ⟨R, -, top, off⟩ := hM.exists_chart 𝒜 hm.poly hw countable_empty
  have e := h.rk_kernel 𝒜 hz hm l R
  have s := rk_sol 𝒜 R hz.indep hm hw hM off
  have r := rk_sup_add_inf (kernel 𝒜 z R 0 β) Y
  have y : On (↑R.sites)ᶜ Y := off _ rfl
  have k : On R.sites (kernel 𝒜 z R 0 β) := on_kernel 𝒜 R
  rw [Indep.rk_inf (by sites)] at r
  simp [sol, top] at e s
  field_simp at e s
  linear_combination -s + w ^ 3 * r - (1 - rk Y) * e

theorem on_step (hz : LinearIndependent ℚ_[ℓ] z) (hw : 0 < w) (hM : IsProblem M) (o : ∀ μ ∈ M, On S μ.sub) : On S (step 𝒜 z w M) := by
  obtain ⟨T, t, k⟩ := Site.exists_large (eventually_marks hM)
  refine ⟨S ∩ T, inter_subset_left, t.mono inter_subset_right, fun g f => .symm (eq_of_le_of_rk_le ?_ (by simp))⟩
  have e : (fun μ : Mark F K => ⟨μ.shift, μ.thick, perm g μ.sub⟩) '' M = M := EqOn.image_eq_self fun μ m =>
    let ⟨_, u, _, e⟩ := On.inter (o μ m) (k μ m); Mark.ext rfl rfl (e g fun s m => f s (u m))
  conv_rhs => rw [step, sInf_eq_iInf', Emb.map_iInf]
  refine le_iInf fun ⟨Y, β, h, p, c⟩ => step_le 𝒜 h p ?_
  dsimp only; rw [← c, ← count_perm 𝒜 (M := insert ⟨0, β, Y⟩ M) g, image_insert_eq, e]

theorem step_mono (hz : LinearIndependent ℚ_[ℓ] z) (hw : 0 < w) (hM : IsProblem M) (hM' : IsProblem M') (h : Stronger M M') (l : w ≤ w') :
    step 𝒜 z w M ≤ step 𝒜 z w' M' := le_sInf fun Y ⟨β, b, p, e⟩ => step_le 𝒜 b p <| by
  linarith [count_insert_le 𝒜 hz hw hM (μ := ⟨0, β, Y⟩) b, count_sub_insert_le 𝒜 hz hw hM (μ := ⟨0, β, Y⟩) hM' b h l]

theorem map_step {K' : Lin} [Tensor K'] [Complete K'] (j : SitedFieldEmbedding K K') (hz : LinearIndependent ℚ_[ℓ] z) (hw : 0 < w) (hM : IsProblem M) :
    j (step 𝒜 z w M) = step (𝒜.map j) z w ((fun μ => ⟨μ.shift, μ.thick, j μ.sub⟩) '' M) := by
  refine le_antisymm (le_sInf fun Y' ⟨β, b, p, e⟩ => ?_) ?_; swap
  · conv_rhs => rw [step, sInf_eq_iInf']
    refine (le_iInf fun ⟨Y, β, h, p, c⟩ => step_le _ h p ?_).trans (j.map_iInf _).ge
    dsimp only; rw [count_map, ← c, ← count_map 𝒜 j, image_insert_eq]
  obtain ⟨T, t, o, y⟩ := Site.exists_large ((eventually_marks hM).and (eventually_on Y'))
  obtain ⟨R, d, top, -⟩ := hM.exists_chart 𝒜 (isLevel_stdLevel σ).poly hw t
  rw [count_insert_eq_iff (𝒜.map j) hz hw ⟨hM.finite.image _, by rintro _ ⟨μ, m, rfl⟩; exact hM.thick μ m⟩
    b (by simp [← 𝒜.map_top, top]) d (by rintro _ ⟨μ, m, rfl⟩; exact j.on (o μ m)) y] at e
  obtain ⟨Y, y, l, k⟩ := Values.exists_least j (N := kernel 𝒜 z R 0 β) R.sites.countable_toSet t d (on_kernel 𝒜 R) (on_sol 𝒜 (z := z) R o) y <| by
    simpa only [sol, iInf_image, kernel, ← 𝒜.map_top, ← 𝒜.map_ker', j.map_inf, j.map_iInf, j.map_sup] using e
  exact (j.mono (step_le 𝒜 b p ((count_insert_eq_iff 𝒜 hz hw hM b top d o y).2 k))).trans l

theorem Margin.exists_between (h : Margin B β w M w' M') (hz : HasBoundedDistortion z B) (b : IsBoundedThickness β') (l : β' ≤ β) (Y) :
    ∃ Z, reading 𝒜 z w M β Z = 0 ∧ reading 𝒜 z w M β Y ≤ exc Z Y ∧ exc Z Y ≤ reading 𝒜 z w' M' β' Y := by
  obtain ⟨T, t, ⟨o, o'⟩, y⟩ := Site.exists_large (((eventually_marks h.2).and (eventually_marks h.3)).and (eventually_on Y))
  obtain ⟨R, c, -, d, n, e⟩ := Values.exists_jets 𝒜 h.probe hz h.le h.2 t o
  obtain ⟨R', c', top, d', n', e'⟩ := Values.exists_jets 𝒜 b hz (h.mono b l).le' h.3 (t.union (R.sites.countable_toSet.union c.countable))
    fun μ m => On.inl (o' μ m)
  have := c.disjoint
  have := c'.disjoint
  have s := on_sol 𝒜 (z := z) R o
  have s' := on_sol 𝒜 (z := z) R' o'
  have k := h.sol_le 𝒜 hz (isLevel_stdLevel σ) h.probe b le_rfl l R R' (Finset.disjoint_coe.1 (by sites)) fun μ m => On.mono (o' μ m) (by sites)
  obtain ⟨Z, on, lo, hi⟩ := (On.indepOver (S := T) (c.on_down s) (c'.on_down s') (by sites)).exists_between <| excess_eq_zero₂.1 <| by
    rw [c.excess_down_down_eq_div_mul c' (by sites) (by sites) (by sites) (by sites) (by sites)]
    exact div_eq_zero_iff.2 (.inl (by simpa [pow_unit', top, sup_assoc] using k))
  exact ⟨Z, by rwa [← e Z on, excess_eq_zero₂], e Y y ▸ excess_mono₃ lo le_rfl, e' Y (On.inl y) ▸ excess_mono₃ hi le_rfl⟩

theorem IsBoundedThickness.reading_eq_zero_iff_count_insert_eq (h : IsBoundedThickness β) : reading 𝒜 z w M β Y = 0 ↔ count 𝒜 z w (insert ⟨0, β, Y⟩ M) = count 𝒜 z w M := by
  simpa [reading, (mass_pos h.1 h.pos).ne', sub_eq_zero] using eq_comm

theorem Margin.exc_step_le_reading (h : Margin B β w M w' M') (hz : HasBoundedDistortion z B) (Y) : exc (step 𝒜 z w M) Y ≤ reading 𝒜 z w' M' β Y :=
  let ⟨_, e, _, l⟩ := h.exists_between 𝒜 hz h.probe le_rfl Y
  (excess_mono₃ (step_le 𝒜 h.probe.1 h.probe.pos ((h.probe.reading_eq_zero_iff_count_insert_eq 𝒜).1 e)) le_rfl).trans l

theorem Margin.reading_le_exc_step (h : Margin B β w M w' M') (hz : HasBoundedDistortion z B) (Y) : reading 𝒜 z w M β Y ≤ exc (step 𝒜 z w' M') Y := by
  obtain ⟨s, cs, eq : _ = iInf _⟩ := exists_countable_iInf
    (Subtype.val : {Y | ∃ β, IsThickness β ∧ 0 < β 0 ∧ count 𝒜 z w' (insert ⟨0, β, Y⟩ M') = count 𝒜 z w' M'} → _)
  obtain ⟨T, t, ⟨o, y⟩, k⟩ := Site.exists_large (((eventually_marks h.2).and (eventually_on Y)).and
    ((eventually_countable_ball cs).2 fun X _ => eventually_on X.1))
  obtain ⟨R, c, -, -, -, e⟩ := Values.exists_jets 𝒜 h.probe hz h.le h.2 t o
  rw [← e Y y, step, sInf_eq_iInf']
  refine excess_mono₃ ((le_iInf₂ fun X m => excess_eq_zero₂.1 (le_antisymm ?_ (exc_nonneg ..))).trans eq.le) le_rfl
  obtain ⟨A, a, p, good⟩ := X.2
  have b := h.probe.inf a p
  obtain ⟨_, -, lo, hi⟩ := h.exists_between 𝒜 hz b inf_le_left X
  refine ((e _ (k X m)).trans_le (lo.trans hi)).trans_eq ((b.reading_eq_zero_iff_count_insert_eq 𝒜).2 ?_)
  exact (count_insert_le 𝒜 hz.indep h.pos' h.3 b.1).antisymm (good.ge.trans (count_le_count 𝒜 hz.indep h.pos' (h.3.insert a) (h.3.insert b.1)
    (forall_mem_insert.2 ⟨⟨_, .inl rfl, rfl, by simp, le_rfl⟩, Stronger.of_subset (subset_insert ..)⟩)))

theorem Margin.count_insert (h : Margin B β w M w' M') (hz : HasBoundedDistortion z B) (l : step 𝒜 z w' M' ≤ Y) :
    count 𝒜 z w (insert ⟨0, β, Y⟩ M) = count 𝒜 z w M :=
  (h.probe.reading_eq_zero_iff_count_insert_eq 𝒜).1 (((h.reading_le_exc_step 𝒜 hz Y).trans_eq (excess_eq_zero₂.2 l)).antisymm
    (div_nonneg (sub_nonneg.2 (count_insert_le 𝒜 hz.indep h.pos h.2 h.probe.1)) (mass_nonneg β)))

end SteinbergRankThree.Coordinates
