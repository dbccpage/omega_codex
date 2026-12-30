import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HilbertFunctional.TranslationDirectImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FirstMoment.LiftedNorm

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.ExactTestTheory
open Filter Topology Transport Exact Fibres
open Grand.Limit (Divisors IsConvex)

variable {P Q I : Type} [Divisors P] [Divisors Q] {d m : ℕ} [NeZero d] {ζ : Class P} {V : P → ℝ} {U Z : P × ℝ → ℝ} {κ : TheoryConstantsCost} {B : ℝ} {σ : Q → P × ℝ}

theorem IsAlong.thickOn {X : Model Q d} {Y : X.Over} {H} {R : Type} [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R] {E : (Y.all.axes H).Mod R} (k : IsAlong E) {γ : Deg H}
    (z : 0 ≤ γ.1) : FormsAsCovers.Near.ThickOn (Y.all.cox H) γ E :=
  (k (h := (convex Q).polar H) H.2 z).congr' (eventually_nhdsWithin_of_forall fun δ p => .symm <| (size_polar _).symm.trans
    ((Hodge.size_res ..).trans (congrArg (loss _ _ · E) (ite_eq_left (smul_nonneg (le_of_lt p) z)))))

variable (d ζ V σ) in
noncomputable def exact (H : (convex Q).Convex) (N : ℝ) : Test H := N • hilbertTest H d (ζ.pull (σ · |>.1)) (point (V ∘ Prod.fst) Prod.snd ∘ σ)

theorem hasFull (k : ζ.IsExact V U Z κ m B) (pos : 0 < B) (le : modelConstantsCost d ≤ κ) (s : Pulls σ) (cU : IsConvex U) (cZ : IsConvex Z) : ∃ S ∈ polarisations Q,
    ∀ (X : Model Q d) {I : Type} {l : Filter I} {H : I → _} {p : ∀ i, Deg (H i)} {N : I → ℝ} {R : ℝ}, 1 ≤ R →
    (∀ᶠ i in l, H i ∈ S ∧ IsAmple (X.self.all.rich (H i)) (p i) ∧ 1 ≤ N i ∧ IsConvex (R • (p i).1 - U ∘ σ) ∧ IsConvex ((p i).1 - N i • Z ∘ σ)) →
      HasFull X l p (fun i => exact d ζ V σ (H i) (N i)) (B * R ^ (m + 1)) := by
  refine ⟨_, Near.eventually_hasNorm k le s cU cZ, fun X I l H p N R one good => good.mono ?_⟩
  rintro i ⟨⟨γ, z, norm⟩, am, big, dom, far⟩ S _ _ _ E along
  have slack : 0 < Near.slack d := by unfold Near.slack; generalize_proofs; exact div_pos (by simp) (one_pos.trans_le (RamanujanBound.Scale.one_le_C _))
  have eq := deg_polarOf am
  have same : SameDegrees (polarOf am) (H i) id := ⟨(p i).2, am⟩
  have c0 : 0 < Near.slack d / (B * R ^ (m + 1)) := by positivity
  replace norm := norm eq R one dom _ big far (Near.slack d / (B * R ^ (m + 1)) * N i) (by rw [abs_of_pos (by positivity)]; exact le_of_eq (by field_simp)) X.self S
    (((Model.Shift.refl X.self).cx same).obj E) (((Model.Shift.refl X.self).isAlong_cx same along).thickOn z)
  rw [← size_polar, Model.Shift.size_directImage, mul_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos c0, ← le_div_iff₀' c0] at norm
  refine le_of_eq_of_le (congrArg (|exact d ζ V σ (H i) (N i) ·|) (funext fun g => (congrFun ((Model.Shift.refl X.self).chi_directImage same E) (Submodule.inclusion eq.ge g)).symm))
    (norm.trans_eq ?_)
  change _ * size (p i) E / _ = _; field_simp

end FormsAsCovers.Summit.Robustness.ExactTestTheory
