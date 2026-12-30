import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.ChangeOfAxes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.IteratedConeKoszul
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.KoszulHomologyLength

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Hodge
open CategoryTheory RamanujanBound RamanujanBound.Axes Finset Grand FormsAsCovers.Language Transport Transport.Frame GenericFibreTheory.Rational
open Ranks (koszulHomologyLength₃ koszulHomologyLength_nonneg₂ abs_koszulHomologyLength_sub_le_sum_isoError)
open scoped ENNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 𝔸' 𝔸₁ 𝔸₂ : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {M : GrMod 𝒜 (Spaces R)} {a b c g : G} {s t : B} {η : ℝ} {m : ℕ} {e : Form 𝒜}

theorem gauge_range (M : GrMod 𝒜 (Spaces R)) (a b s) : ParametrisedFamilies.gauge R (((rowModuleFunctor R 𝒜).obj M).act a b s).hom.range ⊥ = .ofReal (rank (M.act a b s)) :=
  (erank_eq _).symm.trans (erank_gradedPoints_act ..)

theorem gauge_top (M : GrMod 𝒜 (Spaces R)) (a) : ParametrisedFamilies.gauge R (⊤ : Submodule R (((rowModuleFunctor R 𝒜).obj M).obj a)) ⊥ = .ofReal (len (M.obj a)) := by
  have := gauge_range M a a 1
  rwa [GrMod.act_one, GrMod.act_one, ModuleCat.hom_id, LinearMap.range_id, rank_of_mono] at this

theorem eq_ofReal_sub {x : ℝ≥0∞} {u v : ℝ} (p : 0 ≤ u) (e : .ofReal u + x = .ofReal v) : x = .ofReal (v - u) := by
  rw [ENNReal.ofReal_sub _ p, ← e, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]

theorem shiftDefect_rowModule_eq_isoError : kernelCokernelLength₂ ((rowModuleFunctor R 𝒜).obj M) a b s = .ofReal (isoError (M.act a b s)) := by
  have x := (ParametrisedFamilies.gauge R).range_add_ker (((rowModuleFunctor R 𝒜).obj M).act a b s).hom
  have y := (add_comm ..).trans ((ParametrisedFamilies.gauge R).add_of_le (Y := (((rowModuleFunctor R 𝒜).obj M).act a b s).hom.range) le_top bot_le)
  rw [gauge_range, gauge_top] at x y
  rw [kernelCokernelLength₂, eq_ofReal_sub (rank_nonneg _) x, eq_ofReal_sub (rank_nonneg _) y, isoError, ENNReal.ofReal_add (len_nonneg _) (len_nonneg _), len_kernel, len_cokernel]

theorem koszulHomologyLength_eq_sum_homology (𝔸 : Axes 𝒜 r) (M : GrMod 𝒜 (Spaces R)) (c) : .ofReal (koszulHomologyLength₃ 𝔸 M c) = ∑ p ∈ range (r + 2), homol 𝔸 ((rowModuleFunctor R 𝒜).obj M) p (c + p • 𝔸.h) := by
  obtain ⟨_, h⟩ := presents_single (𝔸 := 𝔸) (M := (rowModuleFunctor R 𝒜).obj M) (c := c) (y := (space r).cen) (N := (Thick.twistRestrictFunctor₂ 𝔸 R c).obj ((rowModuleFunctor R 𝒜).obj M))
    (fun _ => .refl ..) fun i a v => congr($(((((rowModuleFunctor R 𝒜).obj M).twist c).restrict_act _ _ 𝔸.toSpace.mem (a := a) (b := a + 1)
      ((add_sub_cancel_left a 1).symm ▸ (space r).mem i)).trans (congrArg _ (𝔸.toSpace.ring_x i))) v)
  have fin p b : homol 𝔸 ((rowModuleFunctor R 𝒜).obj M) p b ≠ ∞ := ne_top_of_le_ne_top (by finiteness) <|
    gauge_le_idx _ (X' := ⊤) (Y' := ⊥) (fun T : Idx r p => .proj T) (by simp) (fun v m => (funext m : v = 0) ▸ zero_mem _) fun _ => (gauge_top M b).le
  refine .trans (congrArg (fun x : ℝ≥0∞ => ENNReal.ofReal x.toReal) ?_) (ENNReal.ofReal_toReal (ENNReal.sum_ne_top.2 fun _ _ => fin _ _))
  rw [tsum_eq_sum (s := (range (r + 2)).image fun p : ℕ => (p - (r + 1) : ℤ)) fun j n => ?_, sum_image fun _ _ _ _ _ => by simp_all]
  · exact sum_congr rfl fun p _ => h.kl_eq (by omega) (by module)
  have : IsEmpty (Idx r (j + (r + 1))) := ⟨fun ⟨T, _⟩ => n (mem_image.2 ⟨#T, mem_range_succ_iff.2 (by simpa using T.card_le_univ), by omega⟩)⟩
  exact (h.kl_eq rfl rfl).trans (QuaternionForms.Gauge.eq_zero _ (Subsingleton.elim ..).le)

theorem homology_le_koszulDefect (p : ℕ) : homol 𝔸 ((rowModuleFunctor R 𝒜).obj M) p (c + p • 𝔸.h) ≤ .ofReal (koszulHomologyLength₃ 𝔸 M c) := by
  obtain _ | ⟨⟨T, e⟩⟩ := isEmpty_or_nonempty (Idx r p)
  · exact (QuaternionForms.Gauge.eq_zero _ (Subsingleton.elim ..).le).trans_le zero_le
  obtain rfl := Nat.cast_injective e
  rw [koszulHomologyLength_eq_sum_homology]
  exact single_le_sum (f := fun p : ℕ => homol 𝔸 ((rowModuleFunctor R 𝒜).obj M) p (c + p • 𝔸.h)) (fun _ _ => zero_le) (mem_range_succ_iff.2 (by simpa using T.card_le_univ))

theorem koszulHomologyLength_twist : koszulHomologyLength₃ 𝔸 (M.twist g) c = koszulHomologyLength₃ 𝔸 M (c + g) := by
  rw [← ENNReal.ofReal_eq_ofReal_iff koszulHomologyLength_nonneg₂ koszulHomologyLength_nonneg₂, koszulHomologyLength_eq_sum_homology, koszulHomologyLength_eq_sum_homology]
  exact sum_congr rfl fun p _ => (homol_twist (M := (rowModuleFunctor R 𝒜).obj M) g).trans (congrArg _ (add_right_comm ..))

theorem abs_koszulHomologyLength_sub_le_of_scalar (y : Subring.center B) (l : ∀ k ≤ r + 1, isoError (M.act (a + k • 𝔸.h) (b + k • 𝔸.h) y) ≤ η) :
    |koszulHomologyLength₃ 𝔸 M a - koszulHomologyLength₃ 𝔸 M b| ≤ 2 ^ (r + 1) * ((r + 2) * η) := by
  obtain ⟨g, rfl⟩ := add_left_surjective a b
  dsimp only at l ⊢
  grw [← koszulHomologyLength_twist, abs_koszulHomologyLength_sub_le_sum_isoError (M := M) (N := M.twist g) ((toTwistF 𝒜 _ y g).app M)]
  exact mul_le_mul_of_nonneg_left ((sum_le_card_nsmul _ _ η fun k m => add_right_comm a g _ ▸ l k (mem_range_succ_iff.1 m) :
    ∑ k ∈ range (r + 2), isoError (M.act (a + k • 𝔸.h) (a + k • 𝔸.h + g) y) ≤ _).trans (by simp)) (by simp)

irreducible_def flawCostConstant (r m : ℕ) : ℕ := (r + 2) * ((r + 2) ^ m * axesCostRecursionConstant r m (r + 2))

theorem koszulDefect_change_axes (mem : ∀ w ∈ 𝒜 (m • 𝔸.h), s * w ∈ Ideal.span (.range 𝔸'.x))
    (h : ∀ k ≤ (r + 2) * (m + 2), ∀ l ≤ r + 1, letI a := c + k • 𝔸.h + l • 𝔸'.h; koszulHomologyLength₃ 𝔸 M a ≤ η ∧ isoError (M.act (a + m • 𝔸.h) (a + m • 𝔸.h + g) s) ≤ η) :
    koszulHomologyLength₃ 𝔸' M c ≤ flawCostConstant r m * η := by
  have := koszulHomologyLength_nonneg₂.trans (h 0 zero_le 0 zero_le).1
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), koszulHomologyLength_eq_sum_homology, ENNReal.ofReal_mul' this, ENNReal.ofReal_natCast, flawCostConstant_def]
  refine (sum_le_card_nsmul _ _ ((r + 2) ^ m * (axesCostRecursionConstant r m (r + 2) * ENNReal.ofReal η) : ℝ≥0∞) fun p n => ?_).trans_eq (by simp [mul_assoc])
  have n : p + 1 ≤ r + 2 := mem_range.1 n
  replace h k (x : k ≤ (p + 1) * (m + 2)) l (y : l ≤ p) := h k (by grw [x, n]) l (by omega)
  grw [← axesCostRecursionConstant_mono r m n]
  refine homol_le (fun k q l x y => (homology_le_koszulDefect q).trans (ENNReal.ofReal_le_ofReal (h k x l y).1)) fun k x l y => ?_
  have slip l y := shiftDefect_rowModule_eq_isoError.trans_le (ENNReal.ofReal_le_ofReal (h k x l y).2)
  refine reached_le _ (fun w m => ⟨_, mem w m, act_act m rfl⟩) (le_self_add.trans (slip l y)) fun _ => ?_
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.2 (show 0 < l by omega)
  refine ⟨_, _, ?_, ?_, _, le_add_self.trans (slip l (by omega)), fun i v => (act_act (𝔸'.mem i) ?_ v).trans ?_⟩
  any_goals module
  rw [← 𝔸'.central i s, ← GrMod.act_comp' _ (show 𝔸'.x i ∈ 𝒜 (_ - (c + k • 𝔸.h + l • 𝔸'.h + m • 𝔸.h + g)) by convert 𝔸'.mem i; module)]; rfl

def steps (r : ℕ) : ℕ := (r + 2) * (r + 1 + 2) + (r + 1)

variable (r) in
def Joins (M : GrMod 𝒜 (Spaces R)) (e : Form 𝒜) (c h₁ h₂ : G) (η : ℝ) : Prop :=
  ∀ k ≤ 2 * steps r, ∀ l ≤ 2 * steps r, ∀ j ≤ r + 1, isoError (M.act (c + k • h₁ + l • h₂ + j • h₁) (c + k • h₁ + l • h₂ + j • h₂) (e.x ^ j)) ≤ η

theorem koszulDefect_larger_polarisation_le [Module ℝ G] {A : Rich 𝔸} [Same 𝔸 𝔸₂] (nef : 𝔸₂.h ∈ A.nef) (deg : 𝔸₁.h + e.g = 𝔸₂.h) (join : Joins r M e c 𝔸₁.h 𝔸₂.h η)
    (reg : ∀ k ≤ steps r, koszulHomologyLength₃ 𝔸₁ M (c + k • 𝔸₁.h) ≤ η) : koszulHomologyLength₃ 𝔸₂ M c ≤ flawCostConstant r (r + 1) * (η + 2 ^ (r + 1) * ((r + 2) * η)) := by
  have := koszulHomologyLength_nonneg₂.trans (reg 0 zero_le)
  unfold Joins steps at *
  refine koszulDefect_change_axes (𝔸 := 𝔸₁) (m := r + 1) (s := e.x ^ (r + 1)) (g := (r + 1) • e.g) (fun w m => mem_span (a := (r + 1) • e.g + (r + 1) • 𝔸₁.h) nef
    (by rw [← smul_add, add_comm e.g, deg, sub_self]; exact zero_mem _)
    (SetLike.mul_mem_graded (e.pow_mem _ rfl) m)) fun k _ l _ => ⟨?_, le_add_of_le_of_nonneg ?_ (by positivity)⟩
  · have := abs_koszulHomologyLength_sub_le_of_scalar (𝔸 := 𝔸₁) (M := M) (η := η) (a := c + (k + l) • 𝔸₁.h) (b := c + k • 𝔸₁.h + l • 𝔸₂.h) (e.cen ^ l) fun j _ =>
      le_of_eq_of_le (congrArg₂ (fun a b => isoError (M.act a b (e.x ^ l))) (by module) (by module)) (join (k + j) (by omega) 0 zero_le l ‹_›)
    linarith [abs_le.1 this, reg (k + l) (by omega)]
  rw [add_assoc _ _ ((r + 1) • e.g), ← smul_add, deg]
  exact join k (by omega) l (by omega) (r + 1) le_rfl

theorem koszulDefect_smaller_polarisation_le (mem : ∀ w ∈ 𝒜 ((r + 1) • 𝔸₂.h), s * w ∈ Ideal.span (.range 𝔸₁.x)) (join : Joins r M e c 𝔸₁.h 𝔸₂.h η)
    (inv : ∀ k ≤ steps r, ∀ l ≤ steps r, isoError (M.act (c + k • 𝔸₁.h + l • 𝔸₂.h) (c + k • 𝔸₁.h + l • 𝔸₂.h + g) s) ≤ η)
    (reg : ∀ k ≤ steps r, koszulHomologyLength₃ 𝔸₂ M (c + k • 𝔸₂.h) ≤ η) : koszulHomologyLength₃ 𝔸₁ M c ≤ flawCostConstant r (r + 1) * (η + 2 ^ (r + 1) * ((r + 2) * η)) := by
  have := koszulHomologyLength_nonneg₂.trans (reg 0 zero_le)
  unfold Joins steps at *
  refine koszulDefect_change_axes (g := g) mem fun k _ l _ => ⟨?_, le_add_of_le_of_nonneg ?_ (by positivity)⟩
  · have := abs_koszulHomologyLength_sub_le_of_scalar (𝔸 := 𝔸₂) (M := M) (η := η) (b := c + (k + l) • 𝔸₂.h) (a := c + k • 𝔸₂.h + l • 𝔸₁.h) (e.cen ^ l) fun j _ =>
      le_of_eq_of_le (congrArg₂ (fun a b => isoError (M.act a b (e.x ^ l))) (by module) (by module)) (join 0 zero_le (k + j) (by omega) l ‹_›)
    linarith [abs_le.1 this, reg (k + l) (by omega)]
  exact le_of_eq_of_le (congrArg (fun a => isoError (M.act a (a + g) s)) (by module)) (inv l (by omega) (k + (r + 1)) (by omega))

theorem gauge_next_row_le {N : GrMod 𝒜 (ModuleCat.{0} R)} {W W'} (l : ∀ i, W ≤ Submodule.comap (N.act a (a + 𝔸.h) (𝔸.x i)).hom W') :
    ParametrisedFamilies.gauge R ⊤ W' ≤ (r + 1) * ParametrisedFamilies.gauge R ⊤ W + homol 𝔸 N (r + 1) (a + 𝔸.h) := by
  refine ((ParametrisedFamilies.gauge R).triangle _ (⨆ i, .map (N.act a (a + 𝔸.h) (𝔸.x i)).hom ⊤) _).trans ((add_comm ..).trans_le (add_le_add (((ParametrisedFamilies.gauge R).iSup_le_sum ..).trans ?_) ?_))
  · exact (sum_le_card_nsmul _ _ _ fun i _ => ((ParametrisedFamilies.gauge R).map_left ..).trans_le ((ParametrisedFamilies.gauge R).anti_right (l i))).trans (by simp)
  have : IsEmpty (Idx r (r + 1 + 1)) := ⟨fun ⟨T, _⟩ => by have := T.card_le_univ; simp at this; omega⟩
  rw [homol, bounds_eq rfl rfl]
  refine le_trans ((ParametrisedFamilies.gauge R).mono ?_ ?_) ((ParametrisedFamilies.gauge R).map_le (.proj ⟨univ, by simp⟩) ..)
  · exact fun v _ => ⟨fun _ => v, LinearMap.mem_ker.2 (Subsingleton.elim ..), rfl⟩
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  obtain ⟨v, rfl⟩ := part_surjective _ _ v
  rw [delta_part rfl rfl, LinearMap.proj_apply, LinearMap.funLeft_apply, Sheaf.kos_apply]
  exact sum_mem fun i _ => zsmul_mem (Submodule.mem_iSup_of_mem i (Submodule.mem_map_of_mem Submodule.mem_top)) _

end FormsAsCovers.Summit.Robustness.Hodge
