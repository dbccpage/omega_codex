import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.KoszulHomology

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Matrix
open Summit.Near (EvenSiteBaseChange)
open Weak (Degrees Rows ample)
open Products.Rough (ex dm Finite' ex_map ex_eq ex_of_le ex_mono dim_submodule_mono dim_map_eq_sub_dim_inf_ker ex_triangle ex_nonneg ex_map_le ex_comap_le)
open CategoryTheory Finset Tests.Filtration
open RamanujanBound (GrMod Axes)
open Transport (IsAmple Same)
open Products.Rough (HasLengths submoduleKoszulLength)

variable {P K L : Type} [Divisors P] [OpField K] [OpField L] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {a b c e h : Deg H}

local notation "𝐡" => Tests.Space.polar H

open Summit.Model.Over (mem_step seq_central mem_wideSec seq_apply)
open Summit.Near (map_central)

section
variable {A : Type} [Ring A] {sec : (P → ℝ) → AddSubgroup A} {n : Deg H → ℕ} {R : Rows K (ample H) n sec} {p : ∀ a, Matrix (Fin (n a)) (Fin (n a)) K}

def quotRows (i : ∀ a, p a * p a = p a) (k : R.Keeps (Mx.img <| p ·)) : Rows K (ample H) n sec where
  act a b s := (1 - p b) * R.act a b s
  add m l := by rw [R.add m l, Matrix.mul_add]
  mul {a b c s t} g m l := by
    by_cases g' : ample H c; swap; simp [R.off _ (g' ·.2)]
    have : (1 - p c) * R.act b c t * p b = 0 := Summit.Model.mulVec_ext fun v => by
      obtain ⟨w, e⟩ := k.mem (Weak.isConvex_of_ample g) (Weak.isConvex_of_ample g') l ⟨v, rfl⟩
      rw [Mx.lin_apply, Mx.lin_apply] at e
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← e, mulVec_mulVec, one_sub_mul, i, sub_self, zero_mulVec, zero_mulVec]
    rw [← Matrix.mul_assoc, Matrix.mul_sub, this, sub_zero, Matrix.mul_one, Matrix.mul_assoc, R.mul g m l]
  off s h := by simp [R.off s h]
  one := R.one

end

section
variable {n : Deg H → ℕ} {R : Rows K (ample H) n Y.all.sec} {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (Z : Rel M R) {η : ℝ}

def Rel.error (U : ∀ a, Submodule Kᵐᵒᵖ (Fin (n a) → K)) (a : Deg H) : ℝ :=
  ex (Mx.img (R.act a a 1)) (Z.image ⊤ a) + ex (Z.image ⊥ a) (U a) + (ex ⊤ (bwd (Z.row a) ⊤) + dm (bwd (Z.row a) (U a)))

theorem Rel.abs_le [HasLengths M] {p : ∀ a, Matrix (Fin (n a)) (Fin (n a)) K} (i : ∀ a, p a * p a = p a) (k : R.Keeps (Mx.img <| p ·)) (𝔸 : Axes (Y.all.deg H) d) (g : ample H a)
    (c : IsConvex 𝔸.h.1) (l : ∀ k ≤ d + 1, Z.error (Mx.img <| p ·) (a + k • 𝔸.h) ≤ η) :
    |submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : Products.GradedSubmodules M) a - fault (quotRows i k) (Y.all.value <| 𝔸.x ·) 𝔸.h a| ≤ 3 * 2 ^ (d + 1) * η := by
  refine fault_rel _ 𝔸 g c (fun a => (Z.row a).map (.prodMap .id (Mx.lin (1 - p a)))) ?_ fun j m => le_trans ?_ (l j m)
  · rintro a b s _ _ x y m ⟨⟨v, w⟩, r, ⟨⟩⟩
    refine ⟨_, Z.mem x y m r, Prod.ext rfl ?_⟩
    simpa only [quotRows, ← mulVec_mulVec, Z.one r] using! congrArg (· *ᵥ w) ((quotRows i k).mul_one m).symm
  generalize a + j • 𝔸.h = a
  have ker : (Mx.lin (1 - p a)).ker = Mx.img (p a) := le_antisymm (fun v m => ⟨v, Eq.symm (by simpa [sub_mulVec, sub_eq_zero] using m)⟩)
    (by rintro _ ⟨v, rfl⟩; simp [one_sub_mul, i])
  have f S : fwd ((Z.row a).map (.prodMap .id (Mx.lin (1 - p a)))) S = (fwd (Z.row a) S).map (Mx.lin (1 - p a)) := by ext; simp [mem_fwd]; grind
  have b S : bwd ((Z.row a).map (.prodMap .id (Mx.lin (1 - p a)))) S = bwd (Z.row a) (S.comap (Mx.lin (1 - p a))) := by ext; simp [mem_relationPreimage_iff]
  rw [slack, f, f, b, b, dm, ex_map _ _ ⊥, Submodule.comap_bot, ker, Submodule.comap_top]
  rw [show Mx.img ((quotRows i k).act a a 1) = _ from Mx.img_mul (1 - p a) (R.act a a 1)]
  exact add_le_add_left (add_le_add_left (ex_map_le ..) _) _

end

abbrev axesOf {A : Type} [Ring A] {F : Tests.Filtration (convex P) d A} [F.IsWhole] (am : IsAmple (F.rich H) h) (y : Fin (d + 1) → Subring.center A) : Axes (F.deg H) d :=
  am.axesOf (F.of h <| y ·) (fun _ => of_mem ..) fun i x => (Subring.mem_center_iff.1 (F.cen h (y i)).2 x).symm

abbrev scalars (𝔸 : Axes (Y.all.deg H) d) (i : Fin (d + 1)) : Subring.center Y.Ring := ⟨_, Transport.Frame.value_central (𝔸.central i)⟩

namespace Space
variable [big : Fact (X.IsBig H)] (A : Space H 𝕋) {η : ℝ}

theorem wide_steady (z : Subring.center Y.Ring) (m : z.1 ∈ Y.all.sec ↑(b - a)) : A.wide.act a b (Y.seq fun _ => z) = (A.R.act a b z).map (values 𝕋) := by
  rw [wide, Rows.map_act]; erw [A.ready.wideMat_seq big.out (.of_forall fun _ => m)]
  refine Matrix.ext fun i j => congrArg (regroupRingHom <| steady 𝕋 ·) (lift_of_odd ?_)
  simpa using A.lies m (S := ∅) (.of_fixed fun γ => by
    obtain ⟨θ, -, θ', -, i, e⟩ := Y.hasSwaps γ z
    rw [← e, Subring.mem_center_iff.1 z.2, mul_assoc, i, mul_one]) i j

variable [NeZero d]

theorem exists_slow (c : IsConvex h.1) : ∃ (y : Fin (d + 1) → Subring.center Y.flat.Fn) (v : Fin (d + 1) → Subring.center 𝕋.base.flat.Ring), (∀ i, (y i).1 ∈ Y.wide.sec h) ∧
    (∀ i, (v i).1 ∈ 𝕋.base.flat.all.sec h) ∧ (∀ i a, A.rows.act a (a + h) (v i) = A.wide.act a (a + h) (y i)) ∧
    ∀ s ∈ Y.all.sec ((d + 1) • h.1), ∃ b : _ → Y.flat.Fn, (∀ i, b i ∈ Y.wide.sec (d • h.1)) ∧ ∑ i, (y i).1 * b i = Y.seq fun _ => s := by
  obtain ⟨Q, q⟩ := X.exists_near c
  choose y N hy t span mem using fun n => 𝕋.exists_slow_chart (q.polytope n)
  obtain ⟨v, eq⟩ : ∃ v : _ → Subring.center 𝕋.base.flat.Ring, ∀ i, (v i).1 = fun n => Summit.Near.twice _ (𝕋.change.hom (Y.fn (y n i))) :=
    ⟨fun i => Tests.Tower.scalar (T := 𝕋.base.flat.tower) fun n => ⟨_, map_central (Summit.Near.twice _) (map_central 𝕋.change.hom (Subring.mem_center_iff.2
      ((UltraPower.mk_surjective late).forall.2 fun s => Commute.map (Subring.mem_center_iff.1 (y n i).2 s) Y.fn)))⟩, fun _ => rfl⟩
  have sec i : (v i).1 ∈ 𝕋.base.flat.all.sec h := eq i ▸ (Tests.Tower.mem_sec (T := 𝕋.base.flat.tower) q).2 (.of_mem (mem · i))
  have wide := EvenSiteBaseChange.seq_chart_mem_wideSec (H := ⟨h, c⟩) q hy
  refine ⟨fun i => ⟨_, seq_central fun q => (y q.1 i).2⟩, v, wide, sec, fun i a => congrArg (Matrix.map · regroupRingHom) ?_, fun s m => ?_⟩
  · exact (A.ready.action_eq_wide big.out (x := fun q => 𝕋.change.hom (Y.fn (y q.1 i))) (β := fun q => y q.1 i) (a := a) (b := a + h) (fun n => ⟨_, t n, fun _ => span n i⟩) q (sec i)
      (congrArg 𝕋.base.flat.fn (eq i)) (.of_forall fun _ => rfl) (wide i) le_rfl).trans (congrArg _ (Weak.Ready.ev_central fun q => (y q.1 i).2))
  obtain ⟨b, near, e⟩ := Summit.Near.exists_near_sum q hy m
  refine ⟨fun i => Y.seq fun q => b i q.1, fun i => (mem_wideSec (convex_nsmul c d)).2 ⟨_, (seq_apply _).symm, (near i).comp Summit.tendsto_stage⟩, ?_⟩
  simp only [← _root_.map_mul, ← map_sum]
  rw [seq_apply, seq_apply]
  exact mk₃_eq_iff.2 ((e.comp Summit.tendsto_stage).congr fun _ => by simp)

omit big [NeZero d] in
theorem same_wide (am : IsAmple (Y.wide.rich H) h) {y : Fin (d + 1) → Subring.center Y.flat.Fn} (mem : ∀ i, (y i).1 ∈ Y.wide.sec h)
    (gen : ∀ s ∈ Y.all.sec ((d + 1) • h.1), ∃ b : _ → Y.flat.Fn, (∀ i, b i ∈ Y.wide.sec (d • h.1)) ∧ ∑ i, (y i).1 * b i = Y.seq fun _ => s) : Same (Y.wide.axes H) (axesOf am y) := by
  have old : IsAmple (Y.all.rich H) ((d + 1) • h) := Nat.cast_smul_eq_nsmul ℝ (d + 1) h ▸ (show IsAmple (Y.all.rich H) h from am).smul (by positivity)
  have p := Y.isProper_constantSectionMap H
  refine IsAmple.same (𝔸' := axesOf am y) am fun j => Summit.Model.pow_mem_trans p.commute_x ((Y.wide.axes H).central j) (p.axes.noZero j) fun i =>
    ((inferInstance : Same (Y.all.axes H) old.axes).1 i).imp fun n m => ?_
  rw [← map_pow]
  refine (Ideal.span_le (I := Ideal.comap (Y.constantSectionMap H).alg (.span (.range (axesOf am y).x)))).2 (Set.range_subset_iff.2 fun k => ?_) m
  have sec := value_mem (old.axes.mem k)
  obtain ⟨b, m, e⟩ := gen _ sec
  have all i : (y i).1 * b i ∈ Y.wide.sec ↑((d + 1) • h) := by simpa only [succ_nsmul', Submodule.coe_add] using! Y.wide.mul (mem i) (m i)
  suffices (Y.constantSectionMap H).alg (old.axes.x k) = ∑ i, Y.wide.of (d • h) (b i) * Y.wide.of h (y i) from
    Ideal.mem_comap.2 (this ▸ sum_mem fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
  rw [← of_value ((Y.constantSectionMap H).alg_mem _ _ (old.axes.mem k)), ← of_value (x := ∑ _, _) (g := (d + 1) • h)
    (sum_mem fun i _ => succ_nsmul h d ▸ SetLike.mul_mem_graded (of_mem ..) (of_mem ..))]
  refine congrArg _ (.trans ?_ (e.symm.trans ?_))
  · conv_lhs => rw [← of_value (old.axes.mem k)]
    rw [(Y.constantSectionMap H).alg_of sec]
    exact value_of (Free.seq_mem (g := (d + 1) • h) (fun _ => sec) old.nef)
  rw [map_sum]; exact sum_congr rfl fun i _ => by rw [_root_.map_mul, value_of (g := d • h) (m i), value_of (mem i), Subring.mem_center_iff.1 (y i).2]

variable (d) in
def _root_.FormsAsCovers.Summit.Robustness.Values.conversionConstantCost : ℝ := Hodge.flawCostConstant d (d + 1) ^ 2 * (1 + 3 * 2 ^ (d + 1)) + 3 * 2 ^ (d + 1)

variable {A} in
theorem irregularity_new_axes_le {M} {F : 𝕋.base.flat.Mod H} [HasLengths M] [HasLengths F] (Z : Rel M A.R) (R : Rel F A.rows) {U} (k : A.R.Keeps U) (𝔸 : Axes (Y.all.deg H) d) (𝔸') [Same (𝕋.base.flat.all.axes H) 𝔸']
    (eq : 𝔸'.h = 𝔸.h) (am : IsAmple (Y.all.rich H) 𝔸.h) (g : ample H a) (pos : 0 ≤ η) (l : ∀ j ≤ 2 * Hodge.steps d + (d + 1), letI b := a + j • 𝔸.h
      submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : Products.GradedSubmodules M) b ≤ η ∧ Z.error (A.plus U) b ≤ η ∧ R.error (A.cl U) b ≤ η) : submoduleKoszulLength 𝔸'.cen 𝔸'.h (⊤ : Products.GradedSubmodules F) a ≤ conversionConstantCost d * η := by
  choose p i e using fun a => Mx.saturated_iff_img.1 (saturated_iff_fg.2 (fg_plus (A := A) (U := U) (a := a)))
  have i' a : (p a).map (values 𝕋) * (p a).map (values 𝕋) = (p a).map (values 𝕋) := by rw [← Matrix.map_mul, i]
  have k₀ := keeps_plus k
  obtain ⟨k₁, k₂⟩ := keeps_cl k
  rw [show A.cl U = _ from funext fun a => by rw [cl, e, grow_img]] at k₁ k₂ l
  rw [funext e] at k₀ l
  obtain ⟨y, v, my, mv, same, gen⟩ := A.exists_slow (h := 𝔸.h) am.nef
  have := same_wide (Y := Y) (h := 𝔸.h) am my gen
  have old {a b : Deg H} (z : Subring.center Y.Ring) (m : z.1 ∈ Y.all.sec ↑(b - a)) : (quotRows i' k₂).act a b (Y.seq fun _ => z) = ((quotRows i k₀).act a b z).map (values 𝕋) := by
    simp only [quotRows, A.wide_steady z m, Matrix.map_mul, Matrix.map_sub _ (map_sub _), Matrix.map_one _ (values 𝕋).map_zero (values 𝕋).map_one]
  have h₁ j (m : j ≤ 2 * Hodge.steps d) : fault (quotRows i' k₂) (fun i => Y.seq fun _ => scalars 𝔸 i) 𝔸.h (a + j • 𝔸.h) ≤ η + 3 * 2 ^ (d + 1) * η := by
    rw [fault_eq (R := quotRows i k₀) (values 𝕋) (fun a => (congrArg _ (map_one Y.seq).symm).trans (old 1 (A.R.one a))) fun i a => old _ (mem_step (value_mem (𝔸.mem i)) a)]
    linarith only [(l j (by omega)).1, abs_le.1 (Z.abs_le i k₀ 𝔸 (ample_ray g am.nef j) am.nef fun n _ => by rw [add_assoc, ← add_smul]; exact (l _ (by omega)).2.1)]
  have h₂ j (m : j ≤ Hodge.steps d) : fault (quotRows i' k₁) (v ·) 𝔸.h (a + j • 𝔸.h) ≤ Hodge.flawCostConstant d (d + 1) * (η + 3 * 2 ^ (d + 1) * η) := by
    rw [fault_eq (R := quotRows i' k₂) (x := (y ·)) (.id _) (fun a => congrArg (_ * ·) ((rows_one le_rfl).trans ((A.wide_steady 1 (A.R.one a)).symm.trans (congrArg _ (map_one Y.seq)))))
      fun i a => congrArg (_ * ·) (same i a)]
    refine le_of_eq_of_le (congrArg (fault _ · _ _) (funext fun i => (value_of (my i)).symm)) (fault_change (F := Y.wide) (quotRows i' k₂)
      (axesOf (h := 𝔸.h) am fun i => ⟨_, seq_central fun _ => (scalars 𝔸 i).2⟩) (axesOf (h := 𝔸.h) am y) rfl (ample_ray g am.nef j) am.nef (by positivity) fun n _ => le_trans (le_of_eq ?_) (h₁ (j + n) (by omega)))
    rw [add_smul, ← add_assoc]
    exact congrArg (fault _ · _ _) (funext fun i => value_of (Free.seq_mem (g := 𝔸.h) (fun _ => value_mem (𝔸.mem i)) am.nef))
  have h₃ := fault_change (F := 𝕋.base.flat.all) (quotRows i' k₁) (axesOf (h := 𝔸.h) am v) 𝔸' eq g am.nef (by positivity) fun j m =>
    le_of_eq_of_le (congrArg (fault _ · _ _) (funext fun i => value_of (mv i))) (h₂ j m)
  have h₄ := R.abs_le i' k₁ 𝔸' g (eq ▸ am.nef) fun j _ => eq ▸ (l j (by omega)).2.2
  change fault _ _ 𝔸.h a ≤ _ at h₃
  rw [eq] at h₄ ⊢
  rw [conversionConstantCost]; linarith only [h₃, abs_le.1 h₄]

end Space

end FormsAsCovers.Summit.Robustness.Values
