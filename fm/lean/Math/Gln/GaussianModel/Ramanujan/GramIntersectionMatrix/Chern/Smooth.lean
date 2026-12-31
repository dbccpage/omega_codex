import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Chern.Ring
import Gln.GaussianModel.Ramanujan.Cycles.Tor.Pullback
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.HilbertPolynomial
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularAlong
import Gln.GaussianModel.Ramanujan.Variety.Dimension.IntegralVarieties

noncomputable section
namespace RamanujanBound.Chern
open Function CategoryTheory Variety Variety.Test
variable {k : Type} [Field k] {X Y W : Variety k} [X.Projective] [Y.Projective] [W.Projective] {E : X.Mod}

theorem additive_euler (l : List X.G) (g : X.G) : IsAdditive .univ fun V : X.Mod => l.foldr fwdDiff V.euler g := by
  induction l generalizing g with
  | nil => exact ⟨fun n => Mod.euler_of_null n g, fun u v o i e s =>
      ShortExact.euler (f := u) (g := v) (.of_exact i e s) o.coherent g⟩
  | cons h l ih => exact (ih _).sub (ih _)

theorem integral_cls (h : X.Bundle E) : integral (cls E) = E.euler 0 := by
  have := h.finite
  rw [integral, LinearMap.comp_apply, toTest_cls h]
  exact linear_test' ((additive_euler [] 0).map (Int.castAddHom ℂ)) E

theorem test_notMem_below [X.Integral] [Module.Finite X.A E] (m : X.generic ∈ X.supp E) : test E ∉ (plain X).below 1 X.dim := fun b => by
  obtain ⟨h, a⟩ := Projective.exists_polarises (X := X)
  have A := (additive_euler (.replicate X.dim h) 0).map (Int.castAddHom ℂ)
  refine (Coherent.fwdDiff_euler_pos (M := E) .of_finite (.replicate X.dim h) (by simp [a.ample]) (by simp [Point.dim_le]) ⟨_, m, by simp⟩ 0).ne'
    (Int.cast_eq_zero.1 ((linear_test' A E).symm.trans (Covering.below_le (H := LinearMap.ker _) (fun x _ d z => ?_) b)))
  rw [← mul_one z, ← smul_eq_mul, map_smul, Covering.gen, ← test_eq_symbol x.over]
  refine Submodule.smul_mem _ _ ((linear_test' A _).trans ?_)
  rw [Coherent.fwdDiff_euler .of_finite _ fun y s => by simpa using (Point.dim_anti (x.over.on.supp s)).trans_lt d]
  simp

theorem exists_leading [X.Integral] (a : MvPolynomial (Bundles X) ℂ) :
    ∃ r : ℂ, ∀ j, ∀ t ∈ (plain X).below 1 (j + 1), act a t - r • t ∈ (plain X).below 1 j := by
  induction a using MvPolynomial.induction_on with
  | C z => exact ⟨z, by simp⟩
  | add a b ha hb =>
    obtain ⟨r, hr⟩ := ha
    obtain ⟨s, hs⟩ := hb
    exact ⟨r + s, fun j t m => by simpa [add_smul, add_sub_add_comm] using add_mem (hr j t m) (hs j t m)⟩
  | mul_X a E h =>
    obtain ⟨r, hr⟩ := h
    obtain ⟨e, he⟩ := E.2.exists_rank
    have := E.2.finite
    refine ⟨r * e, fun j t m => ?_⟩
    simpa [smul_sub, mul_smul, Nat.cast_smul_eq_nsmul] using add_mem (hr j _ (times_mem_below (coherent E.2) (flatOn E.2) m))
      (Submodule.smul_mem _ r (times_sub_mem (flatOn E.2) (fun x _ => he.rank x) m))

theorem Kills.eq_zero [X.Integral] {a : MvPolynomial (Bundles X) ℂ} (h : Kills a X.generic) (s : Surjective (toTest (X := X))) : mk a = 0 := by
  obtain ⟨V, _, m, z⟩ := h
  obtain ⟨b, e⟩ := mk_surjective.exists.1 (s (test V))
  obtain ⟨r, hr⟩ := exists_leading b
  have n : r ≠ 0 := fun z => test_notMem_below m <| by simpa [z, ← e] using hr X.dim (test X.O) (by simp [Covering.below_eq_top])
  have nil : IsNilpotent (mk (b - algebraMap ℂ _ r)) := ⟨X.dim + 1, by
    rw [← map_pow, mk_eq_zero, map_pow, pow_eq_zero_of_lowers (by simpa using hr) (lt_add_one _)]; rfl⟩
  have u : IsUnit (mk b) := by simpa using nil.isUnit_add_right_of_commute (n.isUnit.map (algebraMap ℂ _)) (.all ..)
  exact u.mul_left_eq_zero.1 (toTest_injective (by rw [toTest_mk_mul, e, z, map_zero]))

def hom (f : Map Y X) : (plain Y).Hom (plain X) := ⟨f, by simp, fun _ _ => rfl⟩

variable [(plain X).Smooth]

theorem mem_of_bundles {S : Submodule ℂ (KGroup X)} (h : ∀ E : X.Mod, X.Bundle E → test E ∈ S) (t : KGroup X) : t ∈ S := by
  have (n : ℕ) : ∀ V : X.Mod, Module.Finite X.A V → X.ProjDimLE .univ V n → test V ∈ S := by
    induction n with intro V _ d
    | zero => exact h V ⟨‹_›, projDimLE_zero_iff.1 d⟩
    | succ n ih =>
      obtain ⟨m, g, u, s⟩ := V.exists_finite_free
      have F : X.Bundle (X.free g) := bundle_of_flat
      have e := u.hom.exact_subtype_ker_map
      rw [← S.add_mem_iff_right (ih (Mod.ker u) inferInstance (.kernel (.of_injective u.hom.ker.injective_subtype) (.of_exact e) (.of_surjective s)
        ((projDimLE_zero_iff.2 F.flat).mono le_rfl n.zero_le) d)), ← additive.exact (Mod.incl ..) u (on_univ _) Subtype.val_injective e s]
      exact h _ F
  refine (Submodule.Quotient.mk_eq_zero S).1 (LinearMap.congr_fun (test_ext (φ := S.mkQ) (ψ := 0) fun V f => ?_) t)
  exact (Submodule.Quotient.mk_eq_zero S).2 (this _ V f (((Covering.Smooth.out (C := plain X)).regular.projDimLE V).mono (by simp) le_rfl))

theorem toTest_surjective : Surjective (toTest (X := X)) := mem_of_bundles (S := toTest.range) fun _ h => ⟨_, toTest_cls h⟩

variable (f : Map Y X)

theorem pull_test (h : X.Bundle E) : (hom f).pull (test E) = test (f.pull E) :=
  (hom f).pull_of_acyclic (on_plain (coherent h) 1) (RightExact.acyclic_of_flatOn h.flat fun _ _ => trivial)

theorem pull_act (a : MvPolynomial (Bundles X) ℂ) (t : KGroup X) : (hom f).pull (act a t) = act (pullPoly f a) ((hom f).pull t) := by
  have (E : Bundles X) (t : KGroup X) : (hom f).pull (times E.1 t) = times (f.pull E.1) ((hom f).pull t) := by
    refine mem_of_bundles (S := LinearMap.eqLocus ((hom f).pull ∘ₗ times E.1) (times (f.pull E.1) ∘ₗ (hom f).pull)) (fun F h => ?_) t
    have := h.finite
    have := E.2.finite
    rw [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.comp_apply, times_test E.2 .of_finite, pull_test f h, pull_test f (h.tensor E.2),
      times_test (E.2.pull f) .of_finite]
    exact additive.of_bijective (on_univ _) _ (Mod.equiv (f.pullTensor F E.1)).bijective
  induction a using MvPolynomial.induction_on generalizing t <;> simp [*]

theorem toTest_pullPoly (a : MvPolynomial (Bundles X) ℂ) : toTest (mk (pullPoly f a)) = (hom f).pull (toTest (mk a)) := by
  rw [toTest_mk, toTest_mk, pull_act, pull_test f bundle_of_flat, additive.of_bijective (on_univ _) _ (Mod.equiv f.pullStructureSheafIso).bijective]

def pull : BundleGrothendieckRing X →ₐ[ℂ] BundleGrothendieckRing Y := Ideal.Quotient.liftₐ _ (mk.comp (pullPoly f)) fun a h =>
  toTest_injective ((toTest_pullPoly f a).trans (by simp only [mk_eq_zero.2 h, map_zero]))

theorem pull_mk (a : MvPolynomial (Bundles X) ℂ) : pull f (mk a) = mk (pullPoly f a) := rfl

theorem toTest_pull : ∀ a, toTest (pull f a) = (hom f).pull (toTest a) := mk_surjective.forall.2 (toTest_pullPoly f)

theorem pull_cls (h : X.Bundle E) : pull f (cls E) = cls (f.pull E) := by simpa using pull_mk f (.X ⟨E, h⟩)

theorem pull_line (g : X.G) : pull f (line g) = line (f.deg g) := (pull_cls f bundle_of_flat).trans (cls_iso (f.pullLine g))

theorem pull_comp [(plain Y).Smooth] (g : Map W Y) (a : BundleGrothendieckRing X) : pull g (pull f a) = pull (f.comp g) a :=
  toTest_injective (by simp only [toTest_pull]; exact ((hom f).pull_comp _ (hom g)).symm)

end RamanujanBound.Chern
