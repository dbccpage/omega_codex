import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.FirstTest.StepPolynomial
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.FirstTest.UniformSharpCondition
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.ValuationDetermination

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift.First

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks Generic ZeroObject
open Language.Thick (coh)
open Transport.Frame (irreg)
open FormsAsCovers.Shear (tw twAdd twZero)
open Hall.Angles.Regular (pow powMap)
open Hall.Angles.Ordinary (Datum centralSectionMatrices action)
open Products.Rough (IsFull rows dm dim_range_eq_sub_dim_ker length_top_rowModule)
open Grand.GradedComplexes (Kills)
open scoped Grand.GradedComplexes

variable {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r a b c m n t μ N L : ℕ} [NeZero r]
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {A : Rich 𝔸} {h : G} {X Y Z : 𝔸.Mod R} {P : Polynomial ℝ} {κ : Kind 𝒜} {C x : ℝ} {σ : Stability (𝔸.Mod R)}

theorem AreSteps.iso (s : AreSteps h c n μ P X Y) (e : Y ≅ Z) : AreSteps h c n μ P X Z := by
  induction s with
  | nil k => exact .nil (k ≪≫ e)
  | cons s _ ih => exact .cons s (ih e)

theorem has_scale (am : IsAmple A h) (pos : 0 < x) (k : κ.Has h X) : κ.Has (x • h) X := by
  have := cost_twist_constant_pos r x
  refine ⟨squeeze_zero (fun _ => thin_nonneg ..) (g := fun θ => cost r x * thin κ.U h ((θ * x) • h) X) (fun θ => thin_le_of (mul_nonneg this.le (thin_nonneg ..)) fun s u m => ?_) ?_, k.2, k.3⟩
  · grw [loss_le am.nef (Dom.refl (A.nef.smul_mem pos.le am.nef)), loss_le_thin u m, mul_smul]
  simpa using (k.thick.comp (tendsto_nhdsWithin_iff.2 ⟨((continuous_mul_const x).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin.mono fun θ (p : θ ∈ Set.Ioi 0) => mul_pos p pos⟩)).const_mul (cost r x)

theorem pieces (w : IsWindow A h a b N C σ) (small : κ.Small A ((2 * C)⁻¹ • h)) {y : ℕ → Form 𝒜} {d : ℕ → G} {k} (deg : ∀ i, (y i).g = d (i + 1) - d i)
    (dom : ∀ i ≤ k, Dom A ((200 * C)⁻¹ • h) (d i)) {p : 𝔸.Mod R → Prop} (k0 : 0 < k) (base : ∀ i < k, ∀ Q, κ.Has h Q ∧ σ.Between (-(1 / 4)) (1 / 4) Q → Kills (y i) (𝟙 Q.obj) → p Q)
    (ext : ∀ I E Q, IsExt I E Q → (∀ X ∈ [I, E, Q], κ.Has h X ∧ σ.Between (-(1 / 4)) (1 / 4) X) → p I → p Q → p E)
    (has : κ.Has h X) (n : σ.Between (-(1 / 5)) (1 / 5) X) (kills : Kills (∏ i ∈ range k, y i) (𝟙 X.obj)) : p X := by
  have := Real.pi_gt_three; have := one_pos.trans_le w.one_le
  have turn {i j} (x : i ≤ k) (y : j ≤ k) : σ.Turns σ.toSlicing (tw 𝔸 R (d j - d i)).obj (1 / 100) :=
    (w.turns (δ := (200 * C)⁻¹ + (200 * C)⁻¹) (by positivity) (((dom j y).add (dom i x).neg).congr (add_smul ..).symm (by module))).mono (le_of_eq (by field_simp; norm_num))
  suffices ∀ i ≤ k, ∀ E, κ.Has h E → σ.above (-(1 / 5)) E → (∀ j ≤ k, i ≤ j → σ.below (1 / 4) ((tw 𝔸 R (d i - d j)).obj E)) → Kills (∏ j ∈ Ico i k, y j) (𝟙 E.obj) → p E from
    this 0 k.zero_le X has n.above (fun j l _ => ((turn l k.zero_le).below n.below).mono) (range_eq_Ico k ▸ kills)
  intro i l
  induction l using Nat.decreasingInduction with
  | self => exact fun E has up lo z => base 0 k0 E ⟨has, up.mono, (lo k le_rfl le_rfl).of_iso (twZero (sub_self _) E)⟩ (z.of_dvd (by simp))
  | of_succ i l ih => ?_
  intro E has up lo z
  rw [prod_eq_prod_Ico_succ_bot l] at z
  have self := (lo i l.le le_rfl).of_iso (twZero (sub_self _) E)
  have ty := deg i ▸ turn l.le l
  have sum (j) (o : i + 1 ≤ j) : (∏ j ∈ Ico (i + 1) j, y j).g = d j - d (i + 1) := by
    induction j, o using Nat.le_induction with
    | base => simp; rfl
    | succ j o ih => simp [prod_Ico_succ_top o, ih, deg]
  have tz := sum k l ▸ turn l le_rfl
  have e : (tw 𝔸 R (y i).g).obj ((tw 𝔸 R (d i - d (i + 1))).obj E) ≅ E := twAdd rfl E ≪≫ twZero (by simp [deg]) E
  have c := σ.cuts (-(1 / 4)) (Tests.Mods.res (y i) ((tw 𝔸 R (d i - d (i + 1))).obj E))
  obtain ⟨I, t, u, k₁, k₂⟩ := Tests.Mods.kills_image (θ := -(1 / 4)) (ε := 1 / 100) (ty.above c.above) (tz.above c.above) (tz.above (up.of_iso e.symm)).mono
    (by norm_num) (by linarith) (lo _ l i.le_succ).mono (up.of_iso e.symm).mono (Tests.Mods.kills_twist_obj.2 z)
  replace t := t.iso₂ e
  have low : σ.below (1 / 4) I := u.below₂ (lo _ l i.le_succ) c.below.mono
  have loose := (w.loose_cut (κ := κ) small.2 c ((loose_tw w.ample has.loose _).of_le has.loose fun _ m => m.le₃ ((Tests.Mods.ext_res _ _).iso₂ e))).2
  obtain ⟨x, q⟩ := w.has_of_gap small t has (has.loose.of_le loose fun _ m => m.le₁ t) low c.above
  replace q := And.intro q (show σ.Between (-(1 / 4)) (1 / 4) _ from ⟨c.above, t.below₃ low self⟩)
  exact ext _ _ _ t (by simp only [List.forall_mem_cons]; exact ⟨⟨x, (t.above₁ up c.above).mono, low⟩, ⟨has, up.mono, self⟩, q, nofun⟩) (ih I x (t.above₁ up c.above)
    (fun j o o' => (u.map (tw 𝔸 R _)).below₂ ((lo j o (by omega)).of_iso (twAdd (sub_add_sub_cancel ..) E).symm) ((turn o l).below c.below).mono) k₂) (base i l _ q k₁)

variable [GaussianFoundations.Laurent.OpField K] [Algebra ℚ Kᵐᵒᵖ]

theorem isStep {d} {x : Arrow (centralSectionMatrices A.divisible).𝒞} (deg : 𝔸.h = L • h) (fit : Products.Rough.Fits r c L d t) (ne : d.a ≠ d.b) (full : IsFull K A d m x.hom) (X : 𝔸.Mod Kᵐᵒᵖ) :
    IsStep h (3 * c) m d.a d.b t X ((shiftFunctor (𝔸.Mod Kᵐᵒᵖ) (if d.a < d.b then 0 else -1 : ℤ)).obj ((action A.divisible Kᵐᵒᵖ).cone X x)) := by
  obtain ⟨l₁, l₂, l₃, l₄, l₅, -⟩ := fit.le
  have e : A.divisible.deg (1 * d.η) = t • h := by
    rw [Language.Rich.deg_eq, deg, one_mul, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, show (d.η * L : ℝ) = t from mod_cast fit.eq]
  let α := action A.divisible Kᵐᵒᵖ
  obtain ⟨U, W, Z, f, q, hZ, tri, ⟨u⟩, ⟨w⟩, rank⟩ : ∃ (U W Z : 𝔸.Mod Kᵐᵒᵖ) (f : U ⟶ W) (q : W ⟶ Z), α.cone X x = Z ∧ IsTri f q ∧ Nonempty (U ≅ pow X (m * d.a)) ∧
      Nonempty (W ≅ pow ((tw 𝔸 _ (t • h)).obj X) (m * d.b)) ∧ ∀ a, RamanujanBound.rank ((cohMap ((α.on X).map x.hom)).app a) = dm (((rows K 𝔸).map f).app a).hom.range :=
    ⟨_, _, _, (α.on X).map x.hom, _, rfl, (IsTri.cone _).choose_spec.choose_spec, ⟨(α.on X).mapIso full.left.some ≪≫ powMap (α.on X) .. ≪≫ Hall.Angles.Ordinary.powIso (α.unit X) _⟩,
      e ▸ ⟨(α.on X).mapIso full.right.some ≪≫ powMap (α.on X) .. ≪≫ Hall.Angles.Ordinary.powIso (α.twist d.η X) _⟩, fun a => (Products.Rough.length_range_rowModule_map ..).symm⟩
  rw [hZ]
  have size {U X : 𝔸.Mod Kᵐᵒᵖ} {k} (e : U ≅ pow X k) (a) : Products.Rough.rowLen (Frame.rowsOf U) a ≤ k * RamanujanBound.len ((coh 0 X).obj a) := by
    refine ((length_top_rowModule ..).trans (len_congr ((At 𝔸 _ a).mapIso e))).trans_le ?_
    clear e; induction k with
    | zero => simpa [pow] using (len_eq_zero (Large.isZero_iff.1 (FinPart.isZero_iff.1 (isZero_zero (𝔸.Mod Kᵐᵒᵖ))) a 0)).le
    | succ k ih => exact (Products.Rough.len_coh_le (.biprod (pow X k) X) 0 a).trans (by push_cast; linarith)
  have z := (shiftFunctorZero (𝔸.Mod Kᵐᵒᵖ) ℤ).app Z
  have ext := (tri.isExt.iso₁ u).iso₂ w
  refine ⟨⟨ne, by omega⟩, by split; exacts [.inl ⟨‹_›, ext.iso₃ z.symm⟩, .inr ⟨‹_›, ext.inv⟩], fun {g δ} near => ?_⟩
  have x : irreg X g ≤ δ := by simpa using near 0
  have y : irreg X (g + t • h) ≤ δ := by simpa using near t (by omega)
  have pos := (Frame.irreg_nonneg ..).trans x
  have gap := full.rank (X := X) (c := g) e fun j l => (congrArg _ (by module)).trans_le (near (j * t) (by grw [Int.natAbs_mul, l, Int.natAbs_natCast, l₂]; omega))
  have both : irreg W g + irreg U g + (m * min d.a d.b : ℕ) * (2 ^ (r + 1) * (r + 2) * δ) ≤ m * (3 * c : ℕ) * δ := by
    grw [irreg_iso w, irreg_iso u, Products.Rough.irreg_pow, Products.Rough.irreg_pow, irreg_tw, x, y, show 3 * c ≥ d.b + d.a + min d.a d.b * (2 ^ (r + 1) * (r + 2)) by omega]
    push_cast; linarith only
  rw [rank] at gap
  by_cases l : d.a < d.b
  · rw [ite_eq_left l] at gap ⊢; rw [min_eq_left l.le] at gap both; rw [irreg_iso (Y := Z) z]
    linarith only [gap, both, (Products.Rough.irreg_cone tri g).1, size u g, dim_range_eq_sub_dim_ker (((rows K 𝔸).map f).app g).hom]
  have k := size w g
  rw [len_congr (exists_twist X rfl).choose] at k
  rw [ite_eq_right l] at gap ⊢; rw [min_eq_right (not_lt.1 l)] at gap both
  linarith only [gap, both, k, (Products.Rough.irreg_cone tri g).2, Products.Rough.ex_of_le (le_top : (((rows K 𝔸).map f).app g).hom.range ≤ ⊤)]

theorem areSteps {l steps O T} {t : Datum → ℕ} (made : (Products.Rough.seeds K A steps).Made l O T) (deg : 𝔸.h = L • h) (fit : ∀ d ∈ steps, Products.Rough.Fits r c L d (t d)) :
    ∃ μ : ℕ, T ≤ c ^ l * μ ∧ ∃ (P : _) (o : ℤ), ∀ X : 𝔸.Mod Kᵐᵒᵖ, AreSteps h (3 * c) l μ P X ((Ordinary.apply O X)⟦o⟧) := by
  induction made with
  | nil => exact ⟨1, by simp, 1, 0, fun X => .nil ((shiftFunctorZero (𝔸.Mod Kᵐᵒᵖ) ℤ).app X).symm⟩
  | @cons l O T d m x made ok full ih =>
    obtain ⟨μ, le, P, o, ih⟩ := ih
    have η0 := d.pos.1
    refine ⟨μ * m, ?_, _, (if d.a < d.b then 0 else -1) + o, fun X => .cons (isStep deg (fit d ok.1) ok.2 full X) ((ih _).iso
      ((shiftFunctor _ o).mapIso ((action A.divisible Kᵐᵒᵖ).shift O _ _).some ≪≫ ((shiftFunctorAdd (𝔸.Mod Kᵐᵒᵖ) _ o).app _).symm))⟩
    grw [le, show (d.η * d.b : ℝ) ≤ c from mod_cast (fit d ok.1).le.2.2.2.2.2]; exact le_of_eq (by push_cast; ring)

set_option maxHeartbeats 800000 in
theorem exists_smoothing (r : ℕ) [NeZero r] (W : ℝ) : (∀ (i : Frame.Case r) (X : i.𝔸.Mod i.c.R), IsZero X) ∨ ∃ (c n e a b N : ℕ) (C : ℝ), ∃ L ≥ (1 : ℝ),
    ∀ {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [GaussianFoundations.Laurent.OpField K] [Algebra ℚ Kᵐᵒᵖ]
    {𝔸 : Axes 𝒜 r} {A : Rich 𝔸} {h}, Rate.Moves 𝒜 .univ → IsAmple A h → ∃ σ : Stability (𝔸.Mod Kᵐᵒᵖ), IsWindow A (L • h) a b N C σ ∧ ∀ s : List (𝔸.Mod Kᵐᵒᵖ), ∀ ε > 0,
      ∃ μ > (0 : ℕ), ∃ (P : _) (F : 𝔸.Mod Kᵐᵒᵖ → 𝔸.Mod Kᵐᵒᵖ) (o : ℤ), (∀ {X Y Z}, IsExt X Y Z → IsExt (F X) (F Y) (F Z)) ∧ (∀ X, AreSteps h c n μ P ((tw 𝔸 _ (e • h)).obj X) (F X)) ∧
        ∀ X ∈ s, σ.Between (-(1 / 4)) (1 / 4) X → ∀ g, Dom A (W • h) g → side {o}ᶜ (F X) g ≤ μ * ε := by
  refine (Products.Rough.exists_sharp_smooth r).imp_right fun ⟨steps, ne, w, w0, n, n0, T, smooth⟩ => ?_
  obtain ⟨L, L0, wide, t, ht⟩ : ∃ L > (0 : ℕ), W ≤ w * L ∧ ∃ t : Datum → ℕ, ∀ d ∈ steps, d.η * L = t d := by
    obtain ⟨n, a, b⟩ := ((((tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop).const_mul_atTop w0).eventually_ge_atTop W).and
      (steps.finite_toSet.eventually_all.2 fun d _ => eventually_ge_atTop d.η.den)).exists
    refine ⟨_, n.factorial_pos, a, fun d => d.η.num.toNat * (n.factorial / d.η.den), fun d m => ?_⟩
    conv_lhs => rw [← Nat.mul_div_cancel' (Nat.dvd_factorial d.η.pos (b d m)), Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num, ← Int.toNat_of_nonneg (Rat.num_pos.2 d.pos.1).le]
    simp only [Int.cast_natCast, Nat.cast_mul]
  obtain ⟨c, fit⟩ : ∃ c, ∀ d ∈ steps, Products.Rough.Fits r c L d (t d) := have g := eventually_ge_atTop (α := ℕ)
    (steps.finite_toSet.eventually_all.2 fun d m => ((g _).and ((g _).and ((g _).and ((g _).and ((g _).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop _)))))).mono fun _ h => Products.Rough.Fits.mk (r := r) (ht d m) h).exists
  obtain ⟨b, o, N, -, -, window⟩ := exists_window r r.lt_add_one
  obtain ⟨C, window⟩ := (window T).exists
  refine ⟨3 * c, steps.length, o * (n * L), r + 1, b, N, C, n * L, mod_cast Nat.mul_pos n0 L0, ?_⟩
  intro G B S K _ _ _ _ _ _ 𝒜 _ _ _ 𝔸 A h moves am
  have big : IsAmple A ((L : ℝ) • h) := am.smul (by positivity)
  have : Same big.axes 𝔸 := Same.symm inferInstance
  obtain ⟨τ, smooth, sharp⟩ := smooth ⟨big.rich, ⟨Kᵐᵒᵖ⟩⟩
  obtain ⟨z, sharp⟩ := sharp A (h := (n * L : ℝ) • h) (am.smul (by positivity)) (by rw [mul_smul, inv_smul_smul₀ (by positivity)]; rfl)
  have deg : big.axes.h = L • h := Nat.cast_smul_eq_nsmul ..
  refine ⟨_, window ⟨A, ⟨Kᵐᵒᵖ⟩⟩ moves sharp, fun s ε pos => ?_⟩
  rw [show o • (n * L : ℝ) • h = (o * (n * L)) • h by module]
  generalize (o * (n * L)) • h = e
  let Φ := tw 𝔸 Kᵐᵒᵖ e ⋙ switch big.axes
  obtain ⟨m, bound⟩ := (s.finite_toSet.eventually_all.2 fun X _ => eventually_ge_atTop ‖Φ.obj X‖).exists
  obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt pos (c ^ steps.length : ℝ)
  obtain ⟨U, T, T0, made, tiny⟩ := smooth m (Products.Rough.seeds K big.rich steps) (fun d m => ⟨m, ne d m⟩) δ δ0
  obtain ⟨μ, le, P, j, k⟩ := areSteps made deg fit
  have same (J) (X : big.axes.Mod Kᵐᵒᵖ) (g) : side J ((switch 𝔸).obj X) g = side J X g := congrArg ENNReal.toReal (tsum_congr fun _ => Same.homologyLength_large_obj ..)
  refine ⟨μ, Nat.pos_of_ne_zero fun z => by simpa [z] using T0.trans_le le, P, fun X => (switch 𝔸).obj ((Ordinary.apply (𝔸 := big.axes) U (Φ.obj X))⟦j⟧), -(2 * (r + 1)) - j,
    fun {X Y Z} t => IsExt.map (IsExt.shift (Products.Rough.isExt_apply U (t.map Φ)) j) _,
    fun X => (k _).map (switch 𝔸) (fun g X => (switchTw g X).symm) (e := 0) (by simp only [irreg_eq, same, add_zero, implies_true]) (ObjectProperty.isoMk _ (Same.back.app _)), fun X o n g d => ?_⟩
  grw [← lt, ← mul_assoc, mul_comm (μ : ℝ), ← le, same, ← tiny (Φ.obj X) ⟨⟨n.1, n.2⟩, bound X o⟩ g ((d.of_le am.nef wide).congr (mul_smul ..) rfl)]
  refine ((hasSum_side ..).unique (((Equiv.addRight j).hasSum_iff.2 (hasSum_side ..)).congr_fun fun i => ?_)).le
  simp [Set.indicator, Products.Rough.len_coh_shift, eq_sub_iff_add_eq]

end FormsAsCovers.Summit.Prime.Lift.First
