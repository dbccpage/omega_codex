import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Defs
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Limit.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.ApproximateIsomorphismPullbackLeak

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Generic
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks
open FormsAsCovers.Shear (tw sec)
open Language.Thick (coh len_coh)
open Transport.Frame (irreg)
open Far.Lift (isoError_pullback)

theorem exists_windows (r : ℕ) [NeZero r] {a : ℕ} (big : r < a) : ∃ b N C, 1 ≤ C ∧ ∀ l : Stage r, ∃ σ : Stability l.Cx, IsWindow l.A l.h a b N C σ := by
  obtain ⟨C₀, z, -, -, sharp⟩ := Frame.exists_sharp r
  obtain ⟨b, o, N, -, -, window⟩ := exists_window r big
  obtain ⟨C, window, one⟩ := ((window C₀).and (eventually_ge_atTop 1)).exists
  exact ⟨b, N, C, one, fun l => ⟨_, window l.toCase l.moves (sharp l.toCase l.h l.ample).choose_spec⟩⟩

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r a b N K : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {A : Rich 𝔸} {κ : Kind 𝒜} {h : G} {C η δ : ℝ} {σ : Stability (𝔸.Mod R)} {Q : 𝔸.Mod R}
  {M V W : GrMod 𝒜 (Spaces R)}

theorem NearCommonModule.mono (l : η ≤ δ) : NearCommonModule κ h K M V η → NearCommonModule κ h K M V δ := fun ⟨Z, u, v, k⟩ => ⟨Z, u, v, fun n m => ⟨(k n m).1, (k n m).2.1.trans l, (k n m).2.2.trans l⟩⟩

theorem NearCommonModule.symm : NearCommonModule κ h K M V η → NearCommonModule κ h K V M η := fun ⟨Z, u, v, k⟩ => ⟨Z, v, u, fun n m => ⟨(k n m).1.imp_right .symm, (k n m).2.symm⟩⟩

theorem NearCommonModule.push (f : V ⟶ W) (l : ∀ n ∈ Icc 1 K, κ.Inverts W (n • h) ∧ isoError (f.app (n • h)) ≤ δ) : NearCommonModule κ h K M V η → NearCommonModule κ h K M W (η + δ) :=
  fun ⟨Z, u, v, k⟩ => ⟨Z, u, v ≫ f, fun n m => let ⟨i, x, y⟩ := k n m; ⟨⟨i.1, i.2.1, (l n m).1⟩, le_add_of_le_of_nonneg x ((isoError_nonneg _).trans (l n m).2), by
    have := (l n m).2; rw [isoError_eq] at y this ⊢; rw [GrMod.comp_app]; linarith [rank_sylvester (v.app (n • h)) (f.app (n • h))]⟩⟩

theorem NearCommonModule.iso (e : V ≅ W) (k : NearCommonModule κ h K M V η) : NearCommonModule κ h K M W η := add_zero η ▸ k.push e.hom fun n m => let ⟨_, _, _, k⟩ := k
  have i := (GrMod.isIso_iff e.hom).1 inferInstance
  ⟨fun y o => have := (k n m).1.2.2 y o; IsIso.of_isIso_fac_left (e.hom.comm _ _ y.x).symm, (isoError_eq_zero_iff.2 (i _)).le⟩

theorem NearCommonModule.pull (f : W ⟶ V) (l : ∀ n ∈ Icc 1 K, κ.Inverts W (n • h) ∧ isoError (f.app (n • h)) ≤ δ) : NearCommonModule κ h K M V η → NearCommonModule κ h K M W (η + δ) := by
  refine fun ⟨Z, u, v, k⟩ => ⟨pullback v f, pullback.fst v f ≫ u, pullback.snd v f, fun n m => ?_⟩
  obtain ⟨⟨i, x, y⟩, j, z⟩ := And.intro (k n m) (l n m)
  have p (a) : IsPullback ((pullback.fst v f).app a) ((pullback.snd v f).app a) (v.app a) (f.app a) := (IsPullback.of_hasPullback v f).map (GrMod.eval 𝒜 _ a)
  refine ⟨⟨fun s o => ?_, i.2.1, j⟩, ?_, (isoError_pullback (p _).flip).trans (le_add_of_le_of_nonneg y ((isoError_nonneg _).trans z))⟩
  · have := i.1 s o; have := i.2.2 s o; have := j s o
    have q := (p (n • h - s.g)).of_iso (.refl _) (asIso (Z.act _ (n • h) s.x)) (asIso (W.act _ (n • h) s.x)) (asIso (V.act _ (n • h) s.x))
      (Category.id_comp _).symm (Category.id_comp _).symm (v.comm ..).symm (f.comm ..).symm
    convert (q.isoIsPullback _ _ (p (n • h))).isIso_hom using 1
    exact (p _).hom_ext (((pullback.fst v f).comm ..).trans (by simp)) (((pullback.snd v f).comm ..).trans (by simp))
  have := (isoError_pullback (p (n • h))).trans z
  rw [isoError_eq] at x this ⊢; rw [GrMod.comp_app]; linarith [rank_sylvester ((pullback.fst v f).app (n • h)) (u.app (n • h))]

set_option maxHeartbeats 600000 in
theorem IsNear.narrow (k : IsNear κ h K M Q η) (w : IsWindow A h a b N C σ) (small : κ.Small A ((2 * C)⁻¹ • h)) (le : N ≤ K) : ∃ E X Y : 𝔸.Mod R,
    IsNear κ h K M E ((1 + 4 * cost r K * C ^ 2) * η) ∧ σ.Between (-(1 / 5)) (1 / 5) E ∧ (∀ ⦃t⦄, κ.IsAdditive h t → t Q = t X + t E + t Y) ∧
      size h X + size h Y ≤ 2 * C ^ 2 * η ∧ ∀ F ∈ [E, X, Y], κ.Has h F ∧ ∀ θ ∈ Set.Icc 0 1, κ.gauge h θ F ≤ (4 * C) ^ 2 * κ.gauge h θ Q := by
  have one := w.one_le; have := cost_twist_constant_pos r K; have nef := w.ample.nef; have := pi_gt_three
  have c := σ.cuts (1 / 5) Q; have c' := σ.cuts (-(1 / 5)) (σ.lo (1 / 5) Q)
  obtain ⟨hL, hY⟩ := w.has_cut small c k.has
  obtain ⟨hX, hE⟩ := w.has_cut small c' hL
  obtain ⟨uL, uY⟩ := w.under_cut (κ := κ) (η := (κ.gauge h · Q)) c.isExt c.below.mono c.above fun _ _ => le_rfl
  obtain ⟨uX, uE⟩ := w.under_cut c'.isExt c'.below.mono c'.above uL
  have reg (n) (m : n ∈ Icc 1 N) := k.irreg n (Icc_subset_Icc_right le m)
  have sY : size h (σ.hi (1 / 5) Q) ≤ C * (C * η) := by grw [w.le_mass, w.hi_le fun n m => pos_le_irreg.trans (reg n m)]
  have sX : size h (σ.lo (-(1 / 5)) (σ.lo (1 / 5) Q)) ≤ C * (C * η) := by
    grw [w.le_mass, σ.mass_iso (σ.loLoIso (by norm_num) _), w.lo_le fun n m => neg_le_irreg.trans (reg n m)]
  have row {F : 𝔸.Mod R} (l : size h F ≤ C * (C * η)) {n} (m : n ∈ Icc 1 K) : Tests.Mods.row F (n • h) ≤ cost r K * (C * (C * η)) := by
    grw [row_le nef (K := K) ((Dom.of_nef (nsmul_mem nef n) (nef_sub nef (mem_Icc.1 m).2)).congr (e' := rfl)) F, l]
  have pos : 0 ≤ cost r K * (C * (C * η)) := mul_nonneg (by positivity) ((size_nonneg ..).trans sY)
  refine ⟨σ.hi (-(1 / 5)) (σ.lo (1 / 5) Q), σ.lo (-(1 / 5)) (σ.lo (1 / 5) Q), σ.hi (1 / 5) Q,
    ⟨hE, ((k.roof.pull (cohMap (σ.loι (1 / 5) Q)) fun n m => ⟨hL.inverts _, (isoError_le_row (σ.isTri ..) _).trans
    (mul_le_mul_of_nonneg_left (row sY m) zero_le_two)⟩).push (cohMap (σ.hiπ (-(1 / 5)) _)) fun n m => ⟨hE.inverts _, (isoError_le_row (σ.isTri ..).rot.choose_spec _).trans
      (mul_le_mul_of_nonneg_left ((Tests.Mods.row_shift ..).trans_le (row sX m)) zero_le_two)⟩).mono (by linarith), fun n m => ?_⟩, σ.between_slice ..,
    fun t add => by rw [add c.isExt hL k.has hY, add c'.isExt hX hL hE], by linarith, ?_⟩
  · linarith only [pos, k.irreg n m, row sX m, row sY m, (irreg_near c.isExt (n • h)).2, (irreg_near c'.isExt.rot (n • h)).1.trans_eq (congrArg _ (Tests.Mods.row_shift ..))]
  simp only [List.forall_mem_cons]
  refine ⟨⟨hE, fun θ m => (uE θ m).trans_eq (by dsimp; ring)⟩, ⟨hX, fun θ m => (uX θ m).trans_eq (by dsimp; ring)⟩, ⟨hY, fun θ m => (uY θ m).trans ?_⟩, nofun⟩
  exact mul_le_mul_of_nonneg_right (by nlinarith) (Kind.gauge_nonneg m.1)

theorem hl_shift₂ (X : 𝔸.Mod R) (n : ℤ) (a j) : (X⟦n⟧).obj.hl a j = X.obj.hl a (j + n) := by rw [cohomologyLength_congr₂ (FinPart.shiftIso X n), Large.cohomologyLength_shift₂]

variable [NeZero r]

variable (𝔸) in
open Grand.GradedComplexes Tests.Mods in
theorem exists_sides (a : G) : ∃ n : ℕ, ∀ {R : Type} [Ring R] [BigLength R] {s} {σ : Stability (𝔸.Mod R)}, Standard s σ →
    ∀ {E} (j : ℤ), σ.below (π / 2) E ∧ n < j ∨ σ.above (-(π / 2)) E ∧ j < -n → E.obj.hl a j = 0 := by
  obtain ⟨C, h⟩ := 𝔸.exists_cohomologyLength_le_sum a
  refine ⟨C + r + 1, fun {R _ _ s σ} st E j l => nonpos_iff_eq_zero.1 ((h R _ j).trans (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun n _ =>
    Finset.sum_eq_zero fun k m => nonpos_iff_eq_zero.1 ?_)).le)⟩
  have := s.le; have := two_le_pi; have := mem_Icc.1 m
  have arg z : r * -π ≤ r * Complex.arg z := by gcongr; exact (Complex.neg_pi_lt_arg z).le
  refine le_trans (by simp) ((cohomologyLength_le_up ((𝔸.toSpace.push R).obj E.obj) n (j + k)).trans (le_of_eq ?_))
  obtain ⟨b, l⟩ | ⟨b, l⟩ := l
  · exact Lines.boxCohomologyVanishesAbove_of_below (c := n) (j := r + 1) (st.turns_U.below b) (by grw [← arg]; push_cast; linarith) _ (by simp [Lines.box]) _ (by omega)
  · exact Lines.boxCohomologyVanishesBelow_of_above (c := n) (j := -(r + 1)) (st.turns_U.above b) (by grw [Complex.arg_le_pi]; push_cast; linarith) _ (by simp [Lines.box]) _ (by omega)

variable (𝔸) in
class HasStandard : Prop where
  out (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] : ∃ (s : _) (σ : Stability (𝔸.Mod R)), Standard s σ

variable (A h a b N C) in
theorem bounded_degrees [HasStandard 𝔸] (x : G) : ∃ n : ℕ, ∀ {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {σ : Stability (𝔸.Mod R)} {E}, IsWindow A h a b N C σ → σ.Between (-2) (1 / 2) E →
    ∀ j : ℤ, n < |j| → E.obj.hl x j = 0 := by
  choose n sides using exists_sides 𝔸
  obtain ⟨m, le⟩ : ∃ m, ∀ k ∈ Icc 1 N, n (k • h) ≤ m := ⟨_, fun _ => le_sup (f := fun k : ℕ => n (k • h))⟩
  refine ⟨n x + m + 1, fun {R _ _ _ σ E} w o j l => ?_⟩
  obtain ⟨s, τ, st⟩ := HasStandard.out (𝔸 := 𝔸) R
  have := pi_gt_three
  obtain l | l := lt_abs.1 l
  · refine .trans (by rw [hl_shift₂, sub_add_cancel]) (sides x st (E := E⟦(m + 1 : ℤ)⟧) (j - (m + 1)) (.inl ⟨τ.below_iff.2 fun Y y => ?_, by omega⟩))
    apply (σ.below_iff (θ := -(1 / 5) - m * π)).1 (Slicing.below_shift.2 (o.below.mono (by push_cast; linarith)))
    exact (w.above_of (X := Y⟦(-m : ℤ)⟧) fun k i j l => (hl_shift₂ ..).trans (sides _ st _ (.inr ⟨y.mono, by have := le k i; omega⟩))).of_shift (by push_cast; linarith)
  refine .trans (by rw [hl_shift₂, sub_add_cancel]) (sides x st (E := E⟦(-m - 1 : ℤ)⟧) (j - (-m - 1)) (.inr ⟨τ.above_iff.2 fun Y y => ?_, by omega⟩))
  apply (σ.above_iff (θ := 1 / 5 + m * π)).1 (Slicing.above_shift.2 (o.above.mono (by push_cast; linarith)))
  refine (σ.mass_hi_eq_zero.1 ((σ.mass_nonneg _).antisymm' ((w.hi_le (X := Y⟦(m : ℤ)⟧) (η := 0) fun k i => ?_).trans_eq (mul_zero _)))).of_shift (by push_cast; linarith)
  exact Eq.le <| side_eq_zero fun j (l : 0 < j) => (hl_shift₂ ..).trans (sides _ st _ (.inl ⟨y.mono, by have := le k i; omega⟩))

end FormsAsCovers.Summit.Generic
