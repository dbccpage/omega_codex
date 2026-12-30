import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.TwoRadii
import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.Nondegeneration
import Gln.GaussianModel.RankTwo.Congruence.Rows.MarkedPoints.LengthContinuity

noncomputable section
namespace RankTwoForms.Integers.Jensen
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology Congruence MeasureTheory
open Lattices hiding move
open Congruence.Rows (Small marked mean tubeLen)

variable {K : Lin} [Tensor K] [ValuedField K] {p : RayPrime} {𝒰 : Ultrafilter ℝ} {𝓕 : ℝ → (Fld → K.Sub Unit) → Prop} {T U : Set Site}
  {jets : G → K.Mod Unit → K.Mod Unit → ℝ} {r D ϵ : ℝ}

theorem exists_quadrature {G ι : Type} [TopologicalSpace G] [TopologicalSpace.PseudoMetrizableSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSingletonClass G] [Finite ι] {J : G → K.Sub ι} (cont : Continuous J) (ν : Measure G) [IsFiniteMeasure ν] {A : Set G} (ae : ∀ᵐ g ∂ν, g ∈ A)
    (pos : 0 < ϵ) : ∃ (s : Finset G) (c : G → ℝ), ↑s ⊆ A ∧ ∀ (f : G → ℝ) θ, 0 ≤ θ → Integrable f ν → (∀ g g', |f g - f g'| ≤ θ * dist (J g) (J g')) →
      |∫ g, f g ∂ν - ∑ g ∈ s, c g * f g| ≤ ϵ * θ := by
  obtain rfl | ⟨a, mem⟩ := A.eq_empty_or_nonempty
  · obtain rfl : ν = 0 := by simpa using ae
    exact ⟨∅, 0, by simp, fun _ _ _ _ _ => by simp; positivity⟩
  let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric G
  let φ := SimpleFunc.approxOn id measurable_id A a mem
  have m (n) : Measurable fun g => dist (J g) (J (φ n g)) :=
    (φ n).measurable_bind (fun a g => dist (J g) (J a)) fun _ => (cont.dist continuous_const).measurable
  obtain ⟨C, le⟩ : Bdd fun x : G × G => dist (J x.1) (J x.2) := by fun_prop
  simp only [Prod.forall, ← Real.norm_eq_abs] at le
  obtain ⟨n, small⟩ := (tendsto_integral_filter_of_norm_le_const (μ := ν) (l := atTop) (.of_forall fun n => (m n).aestronglyMeasurable)
    ⟨C, .of_forall fun n => .of_forall fun g => le g _⟩ (ae.mono fun g h => tendsto_const_nhds.dist
      ((cont.tendsto _).comp (SimpleFunc.tendsto_approxOn measurable_id mem (subset_closure h))))).eventually_le_const (u := ϵ) (by simpa) |>.exists
  refine ⟨(φ n).range, fun g => (ν.map (φ n)).real {g}, by simpa [Set.range_subset_iff] using SimpleFunc.approxOn_mem _ mem n, fun f θ θ0 i lip => ?_⟩
  have eq : (ν.map (φ n)).restrict (φ n).range = ν.map (φ n) :=
    Measure.restrict_eq_self_of_ae_mem ((ae_map_iff (φ n).aemeasurable (φ n).range.measurableSet).2 (.of_forall (φ n).mem_range_self))
  have i' : Integrable f (ν.map (φ n)) := eq ▸ IntegrableOn.finset
  have sum := setIntegral_finset (φ n).range i'.integrableOn
  rw [eq, integral_map (φ n).aemeasurable i'.1] at sum
  simp only [smul_eq_mul] at sum
  grw [← sum, ← integral_sub (g := fun g => f (φ n g)) i (i'.comp_measurable (φ n).measurable), ← small, mul_comm, ← integral_const_mul, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (.const_mul (.of_bound (m n).aestronglyMeasurable C (.of_forall fun g => le g _)) _) (.of_forall fun g => lip ..)

theorem len_le_add_two {M M' L L' : K.Mod Unit} {t : ℝ} (pos : 0 ≤ t) (w : M ≲ L) (m : twist t M' ≤ M) (l : twist t L ≤ L') (Z) :
    len M' (L' ⊔ sub Z) ≤ len M (L ⊔ sub Z) + 2 * t := by
  have a := len_le_mul_card pos m; have b := len_le_mul_card (Y := L ⊔ sub Z) (Z := L' ⊔ sub Z) pos (by simp [le_sup_of_le_left l])
  simp only [Nat.card_unique, Nat.cast_one] at a b
  linarith [len_triangle M' M (L' ⊔ sub Z), len_triangle M (L ⊔ sub Z) (L' ⊔ sub Z)]

variable (U jets) in
structure Steady : Prop where
  mem {θ L} (g) : 0 ≤ θ → Lies Uᶜ L → ball θ ≤ L → jets g (ball 0) L ∈ Set.Icc 0 θ
  lipschitz : ∃ (m : ℕ) (J : G → K.Sub (Fin m)), Continuous J ∧
    ∀ {θ L}, 0 ≤ θ → Lies Uᶜ L → ball θ ≤ L → ∀ g g', |jets g (ball 0) L - jets g' (ball 0) L| ≤ θ * dist (J g) (J g')

theorem Steady.continuous (h : Steady U jets) {θ L} (pos : 0 ≤ θ) (off : Lies Uᶜ L) (le : ball θ ≤ L) : Continuous (jets · (ball 0) L) :=
  let ⟨_, J, c, lip⟩ := h.lipschitz
  continuous_iff_continuousAt.2 fun g => tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (by simp) (lip pos off le · g) <|
    Continuous.tendsto' (by fun_prop) _ _ (by simp)


theorem Bezout.exists_kernels (b : Bezout p 𝒰 𝓕 T jets r D) (u : (𝒰 : Filter ℝ) ≤ atTop) (cT : T.Countable) (r0 : 0 < r) (D0 : 0 ≤ D) (proper : Proper 𝓕)
    (rank : ∀ δ > 0, ∀ᶠ ρ in 𝒰, Small ρ δ fun g => |jets g (ball 0) (ball 1) - r|) (st : Steady U jets) (pos : 0 < ϵ) :
    ∃ (S : Set Site) (s : Finset G) (c : G → ℝ) (B : G → K.Sub Unit) (C : ℝ), S.Countable ∧ Disjoint T S ∧
      ∀ᶠ ρ in 𝒰, ∀ θ L, 0 ≤ θ → Lies (U ∪ S)ᶜ L → L ∈ Set.Icc (ball θ) (ball 0) →
        |∫ g, (if Affine p g then jets g (ball 0) L else 0) ∂marked ρ - ∑ g ∈ s, c g * len (ball 0) (L ⊔ sub (B g))| ≤ 15 * ϵ * θ + C := by
  obtain ⟨S, cS, disj, Y, large, radii⟩ := b.radii u cT r0 D0 proper rank pos
  obtain ⟨ρ₀, mem₀⟩ := 𝒰.nonempty_of_mem large
  obtain ⟨v, b⟩ := b.exists
  obtain ⟨ε, ⟨E, -⟩, ε0 : 0 < ε⟩ := ((b 1 one_pos).and_eventually eventually_mem_nhdsWithin).exists
  obtain ⟨_, J, cont, lip⟩ := st.lipschitz
  obtain ⟨s, c, aff, near⟩ := exists_quadrature cont ((marked ρ₀).restrict _) (ae_restrict_mem (measurableSet_affine p)) pos
  obtain ⟨t, t0, hi, lo⟩ := E.lattice.exists_pos
  refine ⟨S ∪ E.sites, s, (c · / (ε * E.unit)), E.Z, 14 * ϵ + ∑ g ∈ s, |c g / (ε * E.unit)| * (2 * t), cS.union E.countable, disj.union_right E.disjoint,
    mem_of_superset large fun ρ mem θ L θ0 off le => ?_⟩
  have oU : Lies Uᶜ L := by sites
  have oE : Lies E.sitesᶜ L := by sites
  have m := (st.continuous θ0 oU le.1).measurable
  have a (ρ h ρ' h') := radii ρ h ρ' h' θ L (by sites) le m (st.mem · θ0 oU le.1)
  have near := near _ θ θ0 (Rows.integrable_marked _ _ m (.of_mem (st.mem · θ0 oU le.1))).restrict (lip θ0 oU le.1)
  simp only [← integral_indicator (measurableSet_affine p), Set.indicator_apply, Set.mem_ofPred_eq] at near
  have last : |∑ g ∈ s, c g * jets g (ball 0) L - ∑ g ∈ s, c g / (ε * E.unit) * len (ball 0) (L ⊔ sub (E.Z g))| ≤ ∑ g ∈ s, |c g / (ε * E.unit)| * (2 * t) := by
    grw [← sum_sub_distrib, abs_sum_le_sum_abs]; gcongr with g m
    have e := E.len_eq (M := ball 0) (aff m) (by simp) oE (ball_within le.1 0)
    have l := E.lies; have := E.pos
    rw [ball_mul_eq, twist_zero] at e
    have x : twist t L ≤ L * E.C := by simpa using mul_le_mul_of_apart (le_refl L) lo
    have y := len_le_add_two t0.le (ball_within le.1 0) hi x (E.Z g)
    have z := len_le_add_two (L := L * E.C) (L' := L) t0.le (by within) lo (by simpa using mul_le_mul_of_apart (le_refl L) hi) (E.Z g)
    rw [show c g * jets g (ball 0) L = c g / (ε * E.unit) * (ε * E.unit * jets g (ball 0) L) by field, ← mul_sub, abs_mul]
    gcongr; rw [abs_le]; constructor <;> linarith only [e, y, z]
  rw [abs_le] at near last ⊢; constructor <;> linarith only [near, last, a ρ mem ρ₀ mem₀, a ρ₀ mem₀ ρ mem]

variable {Q : Type} {𝒱 : Ultrafilter Q} {A : G × Q → K.Sub Unit}

variable (𝒰 𝒱 U jets A) in
structure Follows (ϵ : ℝ) : Prop extends Steady U jets where
  near : ∀ᶠ ρ in 𝒰, ∀ θ L, 0 ≤ θ → Lies Uᶜ L → L ∈ Set.Icc (ball θ) (ball 0) → ∫ g, |jets g (ball 0) L - tubeLen 𝒱 A (ball 0) L g| ∂marked ρ ≤ ϵ * θ

theorem len_eq_loss {θ : ℝ} (pos : 0 < θ) (Y Z : K.Sub Unit) : len (ball 0) (lat Y ⊔ ball θ ⊔ sub Z) = θ * (exc ⊤ (Y ⊔ Z) + loss θ Y Z) := by
  have := len_twist_sup (.refl _) pos.le Z
  rw [twist_ball, add_zero, len_eq_of_le_left (lat_le_ball Y) _, ← sup_assoc, sup_comm (ball θ), ← mul_excMod Y Z pos] at this
  simp only [loss, exc, top_sup_eq] at this ⊢; linarith

set_option maxHeartbeats 400000 in
theorem Bezout.tame (b : Bezout p 𝒰 𝓕 T jets r D) (u : (𝒰 : Filter ℝ) ≤ atTop) (cT : T.Countable) (cU : U.Countable) (disj : Disjoint T U) (r0 : 0 < r) (D0 : 0 ≤ D)
    (proper : Proper 𝓕) (rank : ∀ δ > 0, ∀ᶠ ρ in 𝒰, Small ρ δ fun g => |jets g (ball 0) (ball 1) - r|) (onA : ∀ z, On T (A z)) (f : Follows 𝒰 U jets 𝒱 A ϵ)
    (cont : Rows.TubeContinuous 𝒱 A) (tight : ∀ g Y, Tendsto (fun θ => ultrafilterLimitMean 𝒱 fun q => loss θ Y (A (g, q))) atTop (𝓝 0))
    (pos : 0 < ϵ) {R : Set Site} (cR : R.Countable) : Tame (((mean 𝒰).prod (ultrafilterLimitMean 𝒱)).restrict {z | Affine p z.1}) A R (16 * ϵ) := by
  obtain ⟨S, s, c, B, C, cS, dS, near⟩ := b.exists_kernels u cT r0 D0 proper rank f.toSteady pos
  obtain ⟨σ, fix, off⟩ := exists_perm_disjoint cT cR (cU.union cS) (disj.union_right dS).symm
  have fixA (z) : perm σ (A z) = A z := On.fixed (onA z) fix
  obtain ⟨B, near⟩ : ∃ B : G → K.Sub Unit, ∀ᶠ ρ in 𝒰, ∀ θ L, 0 ≤ θ → Lies R L → L ∈ Set.Icc (ball θ) (ball 0) →
      |∫ g, (if Affine p g then tubeLen 𝒱 A (ball 0) L g else 0) ∂marked ρ - ∑ g ∈ s, c g * len (ball 0) (L ⊔ sub (B g))| ≤ 16 * ϵ * θ + C := by
    refine ⟨fun g => perm σ⁻¹ (B g), (near.and f.near).mono fun ρ ⟨a, b⟩ θ L θ0 o mem => ?_⟩
    have oL : Lies (U ∪ S)ᶜ (move σ L) := Lies.compl (Lies.image o σ) off
    replace mem : move σ L ∈ Set.Icc (ball θ) (ball 0) := by simpa using mem
    have eq (Z) : len (ball 0) (L ⊔ sub Z) = len (ball 0) (move σ L ⊔ sub (perm σ Z)) := by rw [← len_move σ]; simp [-len_move]
    simp only [tubeLen, eq, fixA, ← perm_mul, mul_inv_cancel, perm_one]; clear eq; generalize move σ L = L at oL mem
    have oU : Lies Uᶜ L := Lies.mono oL (by simp)
    have := (f.continuous θ0 oU mem.1).measurable; have := Bdd.of_mem (f.mem · θ0 oU mem.1)
    have := (Rows.continuous_tubeLen 𝒱 cont (ball_within mem.1 0)).measurable; have := Rows.bdd_tubeLen 𝒱 A (ball_within mem.1 0)
    simp only [← tubeLen.eq_1]
    refine (abs_sub_le ..).trans ((add_le_add (le_trans ?_ (b θ L θ0 oU mem)) (a θ L θ0 oL mem)).trans_eq (by ring))
    rw [← integral_sub (Rows.integrable_marked ρ _) (Rows.integrable_marked ρ _), ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (Rows.integrable_marked ρ _) (.of_forall fun g => by split <;> simp [abs_sub_comm])
  have limit {F : G × Q → ℝ} {x a} (m : Continuous fun g => ultrafilterLimitMean 𝒱 fun q => F (g, q)) (b : Bdd fun g => ultrafilterLimitMean 𝒱 fun q => F (g, q))
      (h : ∀ᶠ ρ in 𝒰, |∫ g, (if Affine p g then ultrafilterLimitMean 𝒱 fun q => F (g, q) else 0) ∂marked ρ - x| ≤ a) :
      |((mean 𝒰).prod (ultrafilterLimitMean 𝒱)).restrict {z | Affine p z.1} F - x| ≤ a := by
    convert le_of_tendsto ((Rows.tendsto_mean u _ (measurable_affine m.measurable measurable_const) (.ite _ b (.const 0))).sub_const x).abs h using 3
    rw [Weight.restrict_apply, Weight.prod_apply]; refine Weight.congr _ fun g => ?_
    by_cases k : coord g 1 1 ∈ p.asIdeal <;> simp [Affine, k]
  refine ⟨G, s, c, B, C, fun Y o => limit ?_ (by fun_prop) (near.mono fun ρ near => ?_), fun θ L θ0 o mem =>
    limit (Rows.continuous_tubeLen 𝒱 cont (ball_within mem.1 0)) (Rows.bdd_tubeLen 𝒱 A (ball_within mem.1 0)) (near.mono fun _ h => h θ L θ0 o mem)⟩
  · convert (Rows.continuous_limitMean_rankModulo 𝒱 cont ⊤).sub (Rows.continuous_limitMean_rankModulo 𝒱 cont Y) using 2; simp [exc]
  have w (θ) : ball 0 ≲ lat Y ⊔ ball θ := ball_within le_sup_right 0
  have a := tendsto_integral_filter_of_norm_le_const (μ := marked ρ) (l := atTop) (f := fun g => if Affine p g then ultrafilterLimitMean 𝒱 fun q => exc ⊤ (Y ⊔ A (g, q)) else 0)
    (F := fun θ g => (if Affine p g then tubeLen 𝒱 A (ball 0) (lat Y ⊔ ball θ) g else 0) / θ)
    (.of_forall fun θ => ((measurable_affine (Rows.continuous_tubeLen 𝒱 cont (w θ)).measurable measurable_const).div_const θ).aestronglyMeasurable)
    ⟨1, (eventually_ge_atTop 0).mono fun θ θ0 => .of_forall fun g => by
      obtain ⟨a, b⟩ := Rows.tubeLen_mem 𝒱 A g (w θ)
      have := b.trans (len_le_mul_card θ0 (by simp))
      split; exacts [(Real.norm_of_nonneg (by positivity)).trans_le (div_le_one_of_le₀ (by simpa using this) θ0), by simp]⟩
    (.of_forall fun g => by
      split; swap; simp
      exact .congr' ((eventually_gt_atTop 0).mono fun θ θ0 => by simp [tubeLen, len_eq_loss θ0, θ0.ne']) (add_zero (M := ℝ) _ ▸ (tight g Y).const_add _))
  have b (Z) : Tendsto (fun θ => len (ball 0) (lat Y ⊔ ball θ ⊔ sub Z) / θ) atTop (𝓝 (exc ⊤ (Y ⊔ Z))) := by
    have := ((tendsto_excMod_atTop Y Z).const_sub (exc Y Z)).const_add (exc ⊤ (Y ⊔ Z)); rw [sub_self, add_zero] at this
    exact this.congr' ((eventually_gt_atTop 0).mono fun θ θ0 => by simp [len_eq_loss θ0, θ0.ne', loss])
  refine (le_of_tendsto_of_tendsto (a.sub (tendsto_finsetSum s fun g _ => (b (B g)).const_mul (c g))).abs ((tendsto_id.const_div_atTop C).const_add (16 * ϵ))
    ((eventually_gt_atTop 0).mono fun θ θ0 => ?_)).trans (by simp)
  simp only [← mul_div_assoc, ← sum_div, integral_div, ← sub_div, abs_div, abs_of_pos θ0, id]
  grw [near θ _ θ0.le (Class.sup _ (lies_lat.2 o) (by simp)) ⟨le_sup_right, sup_le (by simp) (ball_le_ball θ0.le)⟩]; apply le_of_eq; field

end RankTwoForms.Integers.Jensen
