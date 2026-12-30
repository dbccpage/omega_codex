import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.ValuationDetermination
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.PolynomialLengths

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound RamanujanBound.Axes Finset Filter Topology FormsAsCovers.Summit.Transport
open Transport.Frame (rowsOf irreg IsSharp)
open FormsAsCovers.Shear (tw)
open Grand (PolyFun)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (sec natural_sec)

variable {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] [Algebra ℚ Kᵐᵒᵖ] {r : ℕ}
  {𝔹 : Axes 𝒜 r} {A : Language.Rich 𝔹} {σ : Stability (𝔹.Mod Kᵐᵒᵖ)} {X Y Z E P Q : 𝔹.Mod Kᵐᵒᵖ} {x : Subring.center B} {g h : G} {θ : ℝ}

theorem sec_of_times {N : 𝔹.Large Kᵐᵒᵖ} (i : X.obj ≅ N) (e : N.times x g = 0) : sec x g X = 0 :=
  ObjectProperty.hom_ext _ (zero_of_comp_mono ((𝔹.twist _ g).map i.hom) ((Large.comp_times (x := x) i.hom).symm.trans (by rw [e, comp_zero])))

theorem sec_shifted (e : sec x g X = 0) (n : ℤ) : sec x g (X⟦n⟧) = 0 :=
  sec_of_times (((isFin _).ι.commShiftIso n).app X) ((Large.times_shift (E := X.obj) n).trans (by
    rw [show X.obj.times x g = 0 from congrArg (·.hom) e, Functor.map_zero, zero_comp]))

theorem sec_twisted (e : sec x g X = 0) (a : G) : sec x g ((tw _ _ a).obj X) = 0 := by
  have := (𝔹.toTwist_twist Kᵐᵒᵖ x X.obj (add_comm a g)).trans (𝔹.twist_map_toTwist Kᵐᵒᵖ x X.obj rfl).symm
  rw [show (𝔹.toTwist Kᵐᵒᵖ x g).app X.obj = 0 from congrArg (·.hom) e, Functor.map_zero, zero_comp] at this
  exact ObjectProperty.hom_ext _ (zero_of_comp_mono _ this)

theorem sec_square (deg : x.1 ∈ 𝒜 g) (a : sec x g X = 0) (b : sec x g Z = 0) (t : IsExt X Y Z) : sec (x * x) (g + g) Y = 0 := by
  obtain ⟨f, q, t⟩ := t
  obtain ⟨v, e⟩ := (t.map (tw _ _ g)).lift (sec x g Y) (by rw [← natural_sec, b, comp_zero])
  have : sec x g Y ≫ (tw _ _ g).map (sec x g Y) = 0 := by
    nth_rw 1 [← e]; rw [Category.assoc, ← Functor.map_comp, natural_sec, a, zero_comp, Functor.map_zero, comp_zero]
  exact ObjectProperty.hom_ext _ ((Descent.times_mul deg x rfl Y.obj).trans ((Category.assoc ..).symm.trans ((congrArg (·.hom ≫ _) this).trans zero_comp)))

theorem sec_sub {i : X ⟶ Y} {q : Y ⟶ Z} (t : IsTri i q) (lo : σ.below θ X) (hi : σ.above (θ - 3) ((tw _ _ g).obj Z)) (e : i ≫ sec x g Y = 0) : sec x g X = 0 :=
  (t.map (tw _ _ g)).cancel_left (lo.perp (hi.shift (-1) (θ := θ) (by push_cast; linarith [Real.pi_gt_three]))) (by rw [← natural_sec, e]; simp)

theorem Moved.sec (m : Moved ⟨A, ⟨Kᵐᵒᵖ⟩⟩ h P E Q X) (t : IsExt P E Q) (deg : x.1 ∈ 𝒜 g) (one : Dom A h g) (two : Dom A h (g + g)) (e : sec x g P = 0) :
    sec (x * x) (g + g) X = 0 := by
  obtain z | ⟨τ, O, turn, high, ext, rfl⟩ := m
  · exact z.eq_of_src ..
  have low {x g θ} {Y : 𝔹.Mod Kᵐᵒᵖ} (d : Dom A h g) (k : ∀ i : τ.lo θ Y ⟶ Y, i ≫ Shear.sec x g Y = 0) : Shear.sec (𝔸 := 𝔹) x g (τ.lo θ Y) = 0 :=
    let ⟨_, _, t⟩ := τ.isExt θ Y; sec_sub (σ := τ) t (τ.below_lo θ Y) (turn g d _ _ (τ.above_hi θ Y).mono) (k _)
  refine low two fun _ => (congrArg _ (sec_square deg e (low one fun i => ?_) ext)).trans comp_zero
  obtain ⟨f, q, t⟩ := t
  obtain ⟨k, t⟩ := t.rot
  obtain ⟨v, e⟩ := (t.map (tw 𝔹 _ g)).lift (i ≫ Shear.sec x g Q) (by rw [Category.assoc, ← natural_sec, sec_shifted e, comp_zero, comp_zero])
  rw [← e, (τ.below_lo ..).perp (turn g one (-(1 / 5)) _ high.mono) le_rfl v, zero_comp]

theorem Spanned.sec {c : G} {U : GradedSubmodules (rowsOf E)} (z : Spanned σ c U) (turn : σ.Turns σ.toSlicing (tw 𝔹 _ g).obj 1) (high : σ.above (-(1 / 10)) E)
    (kills : ∀ v ∈ U.1 c, (rowsOf E).act c (c + g) x v = 0) : sec x g z.T.A = 0 := by
  refine sec_sub z.T.tri z.T.below (turn.above z.T.above).mono (z.eq_zero (turn.above high).mono _ (Rk.real_eq_zero fun v m => ?_).le)
  obtain ⟨e, k⟩ := Rate.Roof.exists_row_twist E.obj c g 0
  rw [Functor.map_comp]
  have := congr($((Transport.Frame.points Kᵐᵒᵖ).congr_map ((Iso.eq_comp_inv e).2 (k x)) |>.trans (Functor.map_comp ..)) (((rows K 𝔹).map z.T.i).app c v))
  exact this.trans ((congrArg ((Transport.Frame.points Kᵐᵒᵖ).map e.inv) (kills _ m)).trans (map_zero _))

end FormsAsCovers.Summit.Products.Rough
