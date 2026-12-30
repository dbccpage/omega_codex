import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.RankCancellation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.FasterModelRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.CoveredApproximation

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Join
open CategoryTheory RamanujanBound Filter Transport Values Tests.Filtration
open Grand.Limit (Divisors IsConvex)
open Summit.Near (EvenSiteBaseChange)
open Finset (Icc)
open QuaternionForms (Rk)
open Ranks (koszulHomologyLength₃ weight)

section
variable {G B S R V : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R] [AddCommGroup V] [Module R V]
  {φ : B →+* Module.End R V} {a b g : G}

theorem AreLinked.gauge_le (ℓ : QuaternionForms.Gauge R) (A C : Sub 𝒜 φ) : AreLinked 𝒜 a b → ℓ (A.row a) (C.row a) ≤ ℓ (A.row b) (C.row b)
  | ⟨u, x, y⟩ => gauge_image (φ u) (A.stable x) fun v m => by simpa [← Module.End.mul_apply, ← map_mul] using C.stable y m.2

theorem AreLinked.row_le {A C : Sub 𝒜 φ} (le : A.row b ≤ C.row (b + g)) : AreLinked 𝒜 a b → A.row a ≤ C.row (a + g)
  | ⟨u, x, y⟩, v, m => Set.mem_of_eq_of_mem (s := C.row (a + g)) (DFunLike.congr_fun (u.map φ.toMonoidHom).inv_mul v).symm
    (C.stable (b := a + g) (add_sub_add_right_eq_sub a b g ▸ y) (le (A.stable x m)))

theorem exists_wider [BigLength R] [Gauged R] {A A' C C' : Sub 𝒜 φ} (fin : A'.IsFinite) (top : A ≤ A') (bot : C ≤ C') : ∃ f : A.sp C ⟶ A'.sp C', ∀ a,
    isoError (f.app a) ≤ len ((A'.sp C).obj a) - len ((A'.sp C').obj a) + 2 * (Gauged.gauge (A'.row a) (A.row a)).toReal := by
  refine ((fin.mono top).exists_hom (u := .id) fin (fun _ _ => rfl) (fun a => (Submodule.map_id _).trans_le (top a)) fun a => (Submodule.map_id _).trans_le (bot a)).imp fun f e a => ?_
  rw [isoError_eq, e, fin.len_sp_obj_eq_toReal, fin.len_sp_obj_eq_toReal, (fin.mono top).len_sp_obj_eq_toReal, Submodule.map_id]
  linarith [ENNReal.toReal_le_add (Gauged.gauge.triangle (A'.row a) (A.row a) (C'.row a)) (fin.ne_top _) ((fin.mono top).ne_top _),
    ENNReal.toReal_mono (fin.ne_top (C.row a)) (QuaternionForms.Gauge.mono_left _ (top a))]
end

variable {P : Type} [Divisors P] {d k R N : ℕ} [NeZero d] {X : Summit.Model P d} {C : Whole.Charts X} {H : (convex P).Convex} {η B : ℝ}

def torsionSplittingConstantCost (d R : ℕ) : ℝ := (d + 2) ^ R * (1 + weight d * 2) + 2

variable {e : Summit.Model.Shift C.model.self X.self id} (turn : IsTurn e)
include turn

set_option maxHeartbeats 800000 in
theorem exists_killed {𝕋 : EvenSiteBaseChange X.self} {p h : Deg H} {V W : Type} [AddCommGroup V] [Module 𝕋.base.Cᵐᵒᵖ V] [AddCommGroup W] [Module 𝕋.base.Cᵐᵒᵖ W]
    {φ : X.self.all.Alg H →+* Module.End 𝕋.base.Cᵐᵒᵖ V} {χ : X.self.all.Alg H →+* Module.End 𝕋.base.Cᵐᵒᵖ W} {A A' K : Sub (X.self.all.deg H) φ} {F : Sub (X.self.all.deg H) χ} {D I u}
    (am : IsAmple (C.model.self.all.rich H) p) (link : AreLinked (X.self.all.deg H) p h) (bed : Whole.IsBaseLattice 𝕋 (F.mod (.sum ∅ id))) (map : IsMap χ φ u) (onto : F.map map = A')
    (one : ∀ g : Deg H, 0 ≤ g.1 → φ (X.self.all.of g 1) = 1 ∧ χ (X.self.all.of g 1) = 1) (up : 0 ≤ p.1 ∧ ∀ g ∈ D, 0 ≤ g) (sub : Whole.killed k h D ⊆ I) (fin : F.IsFinite) (le : A ≤ A')
    (pos : 0 ≤ η ∧ 0 ≤ B) (wide : k ≤ N) (size : Rk (F.row (N • h)) ⊥ ≤ .ofReal B) (near : ∀ n ∈ Icc 1 (2 * R + d + 1), Rk (A'.row (n • h)) (A.row (n • h)) ≤ .ofReal η)
    (reg : ∀ n ∈ Icc 1 (2 * R), koszulHomologyLength₃ am.axes ((slower H e).res (A.sp K)) (n • p) ≤ η) (kills : Rk ((A'.moved I).row (R • h) ⊓ A'.row (R • h)) (K.row (R • h)) ≤ .ofReal η) :
    ∃ (M : _) (f : (slower H e).res (A.sp K) ⟶ M), IsKilled (𝕋 := slowCopier 𝕋 C) k p B D M ∧ ∀ n ∈ Icc 1 R, isoError (f.app (n • p)) ≤ torsionSplittingConstantCost d R * η := by
  replace fin : A'.IsFinite := onto ▸ fin.map map
  replace near (n m) := ENNReal.toReal_le_of_le_ofReal pos.1 (((link.nsmul n).gauge_le Rk A' A).trans (near n m))
  let J := A'.moved I ⊓ A'
  let low (S : Sub (X.self.all.deg H) φ) : Sub (C.model.self.all.deg H) (φ.comp (slower H e).alg) := ⟨S.row, fun _ _ _ m => S.stable ((slower H e).alg_mem _ _ m)⟩
  obtain ⟨f, first⟩ := exists_wider fin le (le_refl K)
  obtain ⟨g, second⟩ := exists_wider fin le (le_sup_right : K ≤ J ⊔ K)
  obtain ⟨i, third⟩ := exists_restrict (F := A') (K := K) (A := low A') (C := low (A' ⊓ K)) (slower H e).deg _ (slower H e).alg_mem fin (fun _ _ _ => rfl) fun _ => ⟨rfl, rfl⟩
  have w0 : 0 ≤ weight d * (2 * η) := by have := pos.1; unfold weight; positivity
  have fin' : (low A').IsFinite := fin
  obtain ⟨j, fourth⟩ := Sub.IsFinite.exists_quotient (l := stage (slowCopier 𝕋 C) am (kind _ H ∅)) (J := low J) (C := low (A' ⊓ K)) (K := R) (η := η + weight d * (2 * η)) fin'
    (fun _ => inf_le_right) (fun n m => by
      refine (Ranks.defect_le_add_of_isoError_le (𝔸 := am.axes) i fun _ _ => (third _).le).1.trans ?_
      rw [mul_zero, add_zero]
      refine (Ranks.defect_le_add_of_isoError_le (𝔸 := am.axes) ((gradedRestrictionFunctor (slower H e)).map f) fun k o => ?_).2.trans (add_le_add (reg n m) le_rfl)
      rw [IsAmple.axes_h, ← add_smul]
      exact (first ((n + k) • p)).trans (by rw [sub_self, zero_add]; exact mul_le_mul_of_nonneg_left (near _ (by clear * - m o; grind)) zero_le_two))
    (le_add_of_le_of_nonneg (ENNReal.toReal_le_of_le_ofReal pos.1 (((Rk.anti_right (inf_le_inf_right _ inf_le_right)).trans_eq (Rk.self_inf (J.row (R • p)) _)).trans
      (((link.nsmul R).gauge_le Rk J K).trans kills))) w0)
  refine ⟨_, (gradedRestrictionFunctor (slower H e)).map g, ⟨?_, fun z m n l => ?_⟩, fun n m => (second (n • p)).trans ?_⟩
  · obtain ⟨⟨Γ, ι, all, of, hall⟩, π, dense⟩ := And.intro bed (fin.exists_onto map onto (J ⊔ K))
    refine HasFreeCover.res (sameDegrees H) ⟨Γ, _, ι, π, fun a v _ c => hall a v 0 (.inr c) le_rfl, of, fun x m => (ENNReal.ofReal_le_ofReal_iff pos.2).1 ((Whole.dim_le of (by rw [all]; trivial)).trans
      ((Sub.len_mod Rk).trans_le ((Rk.mono (F.le_of_one (of_mem (N • p - x • p) 1) (one _ ?_).2) (iSup_emptyset.trans_le bot_le)).trans
        (((link.nsmul N).gauge_le Rk F (.sum ∅ id)).trans ((Rk.anti_right bot_le).trans size))))), dense⟩ turn ⟨1, le_rfl, (one_smul ..).ge⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ]; exact sub_nonneg.2 (smul_le_smul_of_nonneg_right (m.2.trans (Nat.cast_le.2 wide)) up.1)
  · have mem : X.self.all.of z 1 ∈ X.self.all.deg H (n • p + z - n • p) := by rw [add_sub_cancel_left]; exact of_mem ..
    have := (slower H e).res_act (a := n • p) (b := n • p + z) (A'.sp (J ⊔ K)) (C.model.self.all.one (by rw [add_sub_cancel_left]; exact up.2 _ m))
    rw [← map_sub, add_sub_cancel_left, map_one] at this
    refine this.trans (rank_eq_zero_iff.1 ((fin.rank_act mem).trans ?_))
    have into : A'.row (n • p) ≤ (J ⊔ K).row (n • p + z) :=
      le_sup_of_le_left (le_inf ((link.nsmul n).row_le (A'.le_moved (sub ⟨n, l, z, m, rfl⟩))) (A'.le_of_one mem (one z (up.2 _ m)).1))
    rw [(one z (up.2 _ m)).1, Module.End.one_eq_id, Submodule.map_id, QuaternionForms.Gauge.eq_zero _ into]; rfl
  have := le_of_abs_le ((abs_len_sub_le (j.app (n • p))).trans (fourth n m))
  rw [fin'.len_sp_obj_eq_toReal, fin'.len_sp_obj_eq_toReal] at this
  change (Rk (A'.row _) (A'.row _ ⊓ K.row _)).toReal - (Rk (A'.row _) (J.row _ ⊔ A'.row _ ⊓ K.row _)).toReal ≤ _ at this
  rw [Rk.self_inf, inf_comm (A'.row _), ← sup_inf_assoc_of_le _ (show J.row _ ≤ _ from inf_le_right), Rk.inf_self] at this
  rw [fin.len_sp_obj_eq_toReal, fin.len_sp_obj_eq_toReal]
  exact (add_le_add this (mul_le_mul_of_nonneg_left (near n (by clear * - m; grind)) zero_le_two)).trans_eq (by unfold torsionSplittingConstantCost; ring)

set_option maxHeartbeats 800000 in
theorem eventually_killed {ι : Type} {𝒰 : Ultrafilter ι} {𝕋 : ι → EvenSiteBaseChange X.self} {p h : ι → Deg H} {ample : ∀ i, IsAmple (X.self.all.rich H) (h i)} {κ D : ι → _} {units I M}
    (F : Whole.Frame 𝒰 (L := fun i => stage (𝕋 i) (ample i) (κ i)) N R units I M) (beds : ∀ i, Whole.IsBaseLattice (𝕋 i) (F.lattice i)) (am : ∀ i, IsAmple (C.model.self.all.rich H) (p i))
    (link : ∀ i, AreLinked (X.self.all.deg H) (p i) (h i)) (wide : k ≤ N ∧ 2 * R + d + 1 ≤ N) (pos : 0 < η) (unit : ∀ i (g : Deg H), 0 ≤ g.1 → X.self.all.of g 1 ∈ units i)
    (sub : ∀ i, Whole.killed k (h i) (D i) ⊆ I i) (up : ∀ᶠ i in 𝒰, 0 ≤ (p i).1 ∧ ∀ g ∈ D i, 0 ≤ g)
    (reg : ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 (2 * R), koszulHomologyLength₃ (am i).axes ((slower H e).res (M i)) (n • p i) ≤ η) : ∃ B, ∀ᶠ i in 𝒰, ∃ (M' : _) (f : (slower H e).res (M i) ⟶ M'),
    IsKilled (𝕋 := slowCopier (𝕋 i) C) k (p i) B (D i) M' ∧
      ∀ n ∈ Icc 1 R, isoError (f.app (n • p i)) ≤ torsionSplittingConstantCost d R * η ∧ koszulHomologyLength₃ (am i).axes ((slower H e).res (M i)) (n • p i) ≤ torsionSplittingConstantCost d R * η := by
  obtain @⟨V, W, _, (_ : ∀ i, Module (𝕋 i).base.Cᵐᵒᵖ (V i)), _, (_ : ∀ i, Module (𝕋 i).base.Cᵐᵒᵖ (W i)), φ, χ, A, K, F, u, map, rfl, le, fin, one, near, bounded, kills⟩ := F
  obtain ⟨B, B0, lt, -⟩ := ENNReal.lt_iff_exists_real_btwn.1 bounded.lt_top
  refine ⟨B, ?_⟩
  filter_upwards [up, reg, (tendsto_limsup ..).eventually_le_const (kills.trans_lt (ENNReal.ofReal_pos.2 pos)), (tendsto_limsup ..).eventually_le_const lt,
    (eventually_all_finset _).2 fun n m => (tendsto_limsup ..).eventually_le_const ((near n m).trans_lt (ENNReal.ofReal_pos.2 pos))] with i up reg kills size near
  exact (exists_killed turn (am i) (link i) (beds i) (map i) rfl (fun g z => one i _ (unit i g z)) up (sub i) (fin i) (le i) ⟨pos.le, B0⟩ wide.1 size
    (fun n m => near n (Finset.Icc_subset_Icc_right wide.2 m)) reg ((Rk.mono_left inf_le_left).trans kills)).imp fun _ => .imp fun _ => .imp_right fun l n m =>
      ⟨l n m, (reg n (by clear * - m; grind)).trans (le_mul_of_one_le_left pos.le (le_add_of_nonneg_of_le (by unfold weight; positivity) one_le_two))⟩

end FormsAsCovers.Summit.Robustness.Join
