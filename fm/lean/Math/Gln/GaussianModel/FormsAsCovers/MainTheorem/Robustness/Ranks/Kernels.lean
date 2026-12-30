import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.QuotientThickness
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.TorsionFreeSections

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Ranks
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw sec)
open Language.Thick (coh len_coh)
open Transport.Frame (irreg IsSharp)
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp nine)
open Real
open scoped ENNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {M N : GrMod 𝒜 (Spaces R)} {X : 𝔸.Mod R} {g c : G} {s : B}

def kernelLengthOnImage (g : G) (s : B) (φ : M ⟶ N) (c : G) : ℝ := rank (φ.app c) - rank (φ.app c ≫ N.act c (c + g) s)

theorem kernelLength_nonneg {φ : M ⟶ N} : 0 ≤ kernelLengthOnImage g s φ c := sub_nonneg.2 (rank_comp_le_left ..)

theorem kernelLengthOnImage_mono {M'} {ψ : M' ⟶ N} {φ : M ⟶ N} (l : ψ.app c ≫ cokernel.π (φ.app c) = 0) : kernelLengthOnImage g s ψ c ≤ kernelLengthOnImage g s φ c := by
  have := rank_frobenius (kernel.lift _ _ l) (Abelian.image.ι (φ.app c)) (N.act c (c + g) s)
  rw [kernel.lift_ι, kernel.lift_ι_assoc, ← rank_epi_comp (Abelian.factorThruImage (φ.app c)) (Abelian.image.ι _),
    ← rank_epi_comp (Abelian.factorThruImage (φ.app c)) (Abelian.image.ι _ ≫ _), ← Category.assoc, Abelian.image.fac] at this
  unfold kernelLengthOnImage; linarith only [this]

theorem kernelLength_le_mul_shift (𝔸' : Axes 𝒜 r) [Same 𝔸 𝔸'] (φ : M ⟶ coh 0 X) (neg : ∀ k < r + 2, ∀ j < 0, X.obj.hl (c + k • 𝔸'.h) j = 0) :
    kernelLengthOnImage g s φ c ≤ (r + 1) * kernelLengthOnImage g s φ (c + 𝔸'.h) := by
  let f := (onRay 𝔸' c).map φ
  let m : (onRay 𝔸' c).obj (coh 0 X) ⟶ (onRay 𝔸' (c + g)).obj (coh 0 X) := (Thick.twistRestrictMul 𝔸' R c (c + g) s).app ((Frame.rowModuleFunctor R 𝒜).obj (coh 0 X))
  have key (n : ℤ) {a} (e : n • 𝔸'.h + c = a) : .ofReal (kernelLengthOnImage g s φ a) = erank ((kernel.ι (f ≫ m) ≫ f).app n) := by
    have h₁ : erank ((f ≫ m).app n) = .ofReal (rank (φ.app a ≫ (coh 0 X).act a (a + g) s)) := by
      rw [← e, add_assoc, ← Frame.erank_points]; exact congrArg erank ((Frame.points R).map_comp ..).symm
    have h₂ : erank ((kernel.ι (f ≫ m) ≫ f).app n) + erank ((f ≫ m).app n) = erank (f.app n) := by
      have k : ((kernel.ι (f ≫ m)).app n).hom.range = ((m.app n).hom.ker).comap (f.app n).hom :=
        ((GrMod.exact_iff _).1 (ShortComplex.exact_kernel (f ≫ m)) n).moduleCat_range_eq_ker
      change moduleLength R ((f.app n).hom ∘ₗ ((kernel.ι (f ≫ m)).app n).hom).range + moduleLength R ((m.app n).hom ∘ₗ (f.app n).hom).range = _
      rw [LinearMap.range_comp, LinearMap.range_comp, k, Submodule.map_comap_eq, add_comm]
      exact Blur.Letters.length_map_add_length_inf_ker ..
    rw [kernelLengthOnImage, ENNReal.ofReal_sub _ (rank_nonneg _), ← erank_onRay φ e, ← h₂, h₁, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  refine (le_step ?_ kernelLength_nonneg le_rfl).trans_eq (add_zero _)
  rw [key 0 (a := c) (by simp), key 1 (a := c + 𝔸'.h) (by module), ENNReal.ofReal_zero, ← socle_coh neg]
  exact erank_earlier _

variable [Algebra ℚ R] [Module ℝ G] {A : Rich 𝔸} {h : G} {a b n : ℕ} {C δ η m : ℝ} {σ : Stability (𝔸.Mod R)}

theorem kernelLengthOnImage_le (ample : IsAmple A h) (φ : M ⟶ coh 0 X) (x : Clean A ((b + 3 * (r + 1)) • h) 0 X.obj) (pos : 0 < δ) (le : δ ≤ 1) (d : Dom A (δ • h) g)
    {f : G → ℝ} (bound : ∀ k : ℕ, k * δ ≤ 1 → letI c := (b + 2) • h + k • g; 0 ≤ f c ∧ len (M.obj c) + f c ≤ m)
    (thick : ∀ k : ℕ, (k + 1 : ℕ) * δ ≤ 1 → letI c := (b + 2) • h + k • g; len (M.obj (c + g)) + f (c + g) ≤ rank (M.act c (c + g) s) + η + f c) :
    kernelLengthOnImage g s φ (b • h) ≤ (r + 1) * (η + 2 * δ * m) := by
  have nef := ample.nef
  obtain ⟨k, l, step⟩ := exists_step (d := fun k => rank (φ.app ((b + 2) • h + k • g)) + f ((b + 2) • h + k • g)) (m := m) pos le fun k l =>
    ⟨add_nonneg (rank_nonneg _) (bound k l).1, (add_le_add (rank_le_src _) le_rfl).trans (bound k l).2⟩
  have first := dom_nsmul (n := k) nef d (by push_cast at l; linarith only [l, pos])
  have e : (b + 2) • h + (k + 1) • g = (b + 2) • h + k • g + g := by module
  replace thick := thick k l
  refine (kernelLength_le_mul_shift (ample.add first.1).axes φ fun j l => x ?_).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · convert add_mem (nef_sub (m := j) (n := r + 1) (add_mem nef first.1)) (nsmul_mem first.2 (r + 1)) using 1; rw [IsAmple.axes_h]; module
  rw [IsAmple.axes_h, show b • h + (h + (h + k • g)) = (b + 2) • h + k • g by module, kernelLengthOnImage, ← φ.comm]
  rw [e] at step
  linarith only [step, thick, rank_sylvester (M.act ((b + 2) • h + k • g) ((b + 2) • h + k • g + g) s) (φ.app _)]

theorem IsWindow.loss_low {N} (w : IsWindow A h a b N C σ) {moves} (st : Steady moves σ) (x : Clean A ((N + 1) • h) 0 X.obj) (pos : 0 ≤ δ) (le : C * δ ≤ 1 / 10)
    (d : Dom A (δ • h) g) (small : ∀ n ∈ Icc 1 N, kernelLengthOnImage g s (𝟙 (coh 0 X)) (n • h) ≤ η) :
    loss h g s (σ.lo (1 / 5) X) ≤ 100 * C ^ 2 * Frame.slope r * (δ * size h (σ.lo (1 / 5) X)) + 408000 * C ^ 2 * η := by
  have := pi_gt_three; have one := w.one_le; have nef := w.ample.nef
  obtain ⟨s', same⟩ := exists_fresh (R := R) moves g s
  have on := w.turns_on st pos le d; have on₀ := turns_of_rk st.rk
  have c := σ.isCut (1 / 5) X
  obtain ⟨v, -, t⟩ := nine (c.1.map (moves.on 0)) (c.1.map (moves.on g)) (moves.mul_comm g s' _)
  have high : σ.above (-(1 / 5)) ((cone v)⟦(-1 : ℤ)⟧) := (ext_cone v).inv.above₁ (on₀.above c.3).mono (on.above c.3)
  have low : σ.below (0 + 7 / 5) (cone (moves.mul g s' (σ.lo (1 / 5) X))) := (ext_cone _).below₃ (on₀.below c.2) (on.below c.2).mono
  grw [loss_congr same, w.loss_le_off st pos le d s' 0, σ.mass_hi_eq_zero.2 low, lo_ext σ t.inv (-(1 / 5)) (0 - 7 / 5), σ.mass_lo_eq_zero.2 high,
    w.lo_le (η := η) fun n m => ?_]
  · linarith only
  have l := (mem_Icc.1 m).2
  have z₁ j p : len (cokernel ((coh j X).act (n • h) (n • h + g) s')) ≤ 0 := (len_le_of_epi (cokernel.π _)).trans_eq (len_eq_zero (x (by
    convert add_mem (nef_sub nef l) (d.of_le nef (show δ ≤ 1 by nlinarith only [one, le, pos])).2 using 1; module) j p))
  refine hasSum_le (fun j => ?_) (hasSum_side ..) (hasSum_ite_eq (-1) η)
  rw [Set.indicator_apply, len_cone_mul]; split_ifs with p q q
  · have k := small n m
    rw [kernelLengthOnImage, ← same, GrMod.id_app, Category.id_comp, rank_id, ← len_kernel] at k
    subst q; exact (add_le_add (z₁ _ p) k).trans_eq (zero_add _)
  · exact add_nonpos (z₁ j p) ((len_le_of_mono (kernel.ι _)).trans_eq (len_eq_zero (x (nef_sub nef) _ (by rw [Set.mem_Iio] at p; omega))))
  · simp [q] at p
  · rfl

end FormsAsCovers.Summit.Robustness.Ranks
