import Gln.GaussianModel.RankTwo.SignComparison.NearClasses.LawAgreement
import Gln.GaussianModel.RankTwo.Lift.NearModule.Limit.FixedPointLaw
import Gln.GaussianModel.RankTwo.Points.RandomPoints.MirrorSymmetry.Defs

noncomputable section
namespace RankTwoForms.Same.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Finset Planes Points ValuedField Lattices
open Stable hiding gain

variable {Ω K K' : Lin} [Tensor Ω] [Tensor K] [Tensor K'] {S : GenericSurface Ω} {ι : Type} [Finite ι] {k n : ℕ} {θ : ℝ} (w : Word n)

namespace Word

abbrev mirror : Word n := ⟨w.α, fun a b => (w.u a b).mirror⟩

def mat : Mat (Σ _ : w.α × Fin n, Unit) (Σ _ : w.α, Unit) := .of fun x a => ∑ b, x ⟨(a.1, b), ()⟩

theorem sigma_sup {L : Lin} (A : w.α → Fin n → L.Sub Unit) :
    (Lin.Sub.sigma fun a => univ.sup (A a)) = (Lin.Sub.sigma fun b : w.α × Fin n => A b.1 b.2).map w.mat := by
  ext y
  simp only [sup_eq_map_sum, Lin.Sub.mem_sigma, Lin.Sub.mem_map, Classical.skolem, sumMat, mat, Mat.of_app]
  exact ⟨fun ⟨z, h⟩ => ⟨fun b => z b.1.1 ⟨b.1.2, b.2⟩, fun b => (h b.1).1 b.2, funext fun a => by simpa using congrFun (h a.1).2 a.2⟩,
    fun ⟨z, h, e⟩ => ⟨fun a b => z ⟨(a, b.1), b.2⟩, fun a => ⟨fun b => h (a, b), by simp [← e]⟩⟩⟩

theorem ker_eq (p) (x : Pt K S) : w.ker p x = (blockOf x.value (fun b : w.α × Fin n => p b.1 * place S b.2) fun b => w.u b.1 b.2).map w.mat := by
  simp only [ker, prodKer, Hom.map_finsetSup, sigma_sup, blockOf, perm_mul]

theorem redMod_ker [ValuedField K] (o : 0 < θ) (p) (x : Pt K S) :
    redMod θ (w.ker p x) = (redMod θ (blockOf x.value (fun b : w.α × Fin n => p b.1 * place S b.2) fun b => w.u b.1 b.2)).map w.mat := by
  have (u : Fin n → _) : redMod θ (x.ker u) = univ.sup fun b => perm (place S b) (redMod θ (x.value (u b))) := by
    unfold Pt.ker prodKer
    induction (univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => simp
    | cons i s h ih => rw [sup_cons, sup_cons, (Descent.redMod_indep o (On.image (x.on_value _) _) (on_others S h fun _ => x.on_value _)).2, ih, Point.map_perm]
  simp only [ker, Lax.map_sigma, Point.map_perm, this, Hom.map_finsetSup, sigma_sup, blockOf, perm_mul]

end Word

theorem excess_inf_redMod [ValuedField K] (p : 0 < θ) (B : K.Sub ι) (Z : Fin k → K.Sub ι) :
    exc (redMod θ B) (univ.inf fun a => redMod θ (Z a)) = test θ ((Mat.pull Sigma.snd).comp .fst + .snd) (B.prod (.sigma Z)) - ∑ a, rk (Z a) := by
  have (A : Fin k → (K.Red θ).Sub ι) : univ.inf A = (Lin.Sub.sigma A).comap (.pull Sigma.snd) := by ext; simp
  rw [this, ← excess_map_eq_comap, test_eq_rk _ _ p, Lax.map_prod, map_prod_comp_add, exc]
  simp [rk_sigma]

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Complete Ω] {Y : Coordinate W} (R : S.Realises Y) (F : Far W)

abbrev pt (z : F.Pt) : Pt F.K S := ⟨F.value Y.toRules z, fun _ => R.sites_eq ▸ F.on_member .., fun _ => F.rk_member ..⟩

abbrev dual (g : G) : G := g * fricke

abbrev fixed (g : G) : Pt F.K S := pt R F fun _ => (g, 0)

variable {R F}

theorem value_fixed {f} (e : F.Embeds R f) (g m) : F.value Y.toRules (fun _ => (g, 0)) m = f (S.const.toLin (S.value g m)) := by
  simp only [e.value, Far.value, Points.far_zero]

theorem const_value (g m) : (Symmetry.mirror S).const (S.const.toLin (S.value g m)) = S.const.toLin (S.value (dual g) m.mirror) :=
  S.const.incl.eq_iff.1 (by simp [S.const.incl_toLin (S.const_value ..)])

omit [Complete Ω] in
theorem value_dual_dual (g m) : S.value (dual (dual g)) m = S.value g m := by simpa using S.mirror_mirror (S.value g m)

theorem fixed_dual_dual {f} (e : F.Embeds R f) (g) : fixed R F (dual (dual g)) = fixed R F g := by
  unfold fixed pt; congr 1; funext m; simp only [value_fixed e, value_dual_dual]

variable (sym : Symmetries R)
include sym

theorem typical_expr (Z : Fin k → S.const.lin.Sub ι) (e : PointExpr S.const.lin ι 1) :
    ∀ᶠ F in typicalFar W, ∀ f, F.Embeds R f → ∀ θ > 0, ∀ U, MeasurableSet U → ∀ φ : ℝ → ℝ, Continuous φ →
      (F.w.restrict (F.plane ⁻¹' U) fun z =>
        φ (exc (redMod θ (F.evalBy Y.toRules f e (.mirror S) fun _ => z)) (univ.inf fun a => redMod θ (f ((Symmetry.mirror S).const (Z a)))))) =
      F.w.restrict (F.plane ⁻¹' U) fun z => φ (exc (redMod θ (F.eval Y.toRules f e fun _ => z)) (univ.inf fun a => redMod θ (f (Z a)))) := by
  classical
  filter_upwards [sym.typical (e.prod (.const (.sigma Z)))] with F h f emb θ p U m φ c
  have := (h f emb).mirror (fun l t => if l 0 ∈ U then φ (t - ∑ a, rk (Z a)) else 0) (.test ((Mat.pull Sigma.snd).comp .fst + .snd) p)
    (.ite (m.preimage (by fun_prop)) (by fun_prop) (by fun_prop)) (by
      obtain ⟨C, b⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Nat.card (Σ _ : Fin k, ι))).exists_bound_of_continuousOn (f := fun t => φ (t - ∑ a, rk (Z a))) (by fun_prop)
      refine ⟨C ⊔ 0, fun x => ?_⟩
      simp only [test_eq_rk _ _ p]; split
      exacts [le_sup_of_le_left (b _ ⟨rk_nonneg _, (rk_mono le_top).trans rk_top.le⟩), by simp])
  simp only [Lift.Near.pow_of_one _ rfl, Far.evalBy, Far.eval, PointExpr.value_prod, PointExpr.value_const, Lax.map_sigma, SitedFieldEmbedding.comp_apply] at this
  simp only [excess_inf_redMod p, Emb.rk_eq, Weight.restrict_apply]
  exact this

theorem typical_gain (g : Fin k → G) (y : G) : ∀ᶠ F in typicalFar W, ∀ f, F.Embeds R f → ∀ θ > 0,
    letI a := w.mirror.gain θ fun a => fixed R F (dual (g a)); letI b := w.gain θ fun a => fixed R F (g a)
    a (fixed R F y) = b (fixed R F (dual y)) ∧ ∀ U c, MeasurableSet U →
      (F.w.restrict (F.plane ⁻¹' U) fun z => a (pt R F z) ⊓ c) = F.w.restrict (F.plane ⁻¹' U) fun z => b (pt R F z) ⊓ c := by
  let Z g := w.ker 1 (fixedPt (.id S.const.lin) g)
  have t := typical_expr sym fun a => Z (g a)
  filter_upwards [t (.const ⊤), t (.const (Z (dual y))), t ⟨w.α × Fin n, fun b => (place S b.2, 0, w.u b.1 b.2), relOfMat w.mat, trivial⟩] with F top a b f emb θ p
  have x g : f (Z g) = w.ker 1 (fixed R F g) := by simp only [Z, Word.ker, Lax.map_sigma, SitedFieldEmbedding.map_perm, map_prodKer]; simp [← value_fixed emb]
  have x' g : f ((Symmetry.mirror S).const (Z g)) = w.mirror.ker 1 (fixed R F (dual g)) := by
    simp [Z, Word.ker_eq, blockOf, const_value, value_fixed emb, Word.mat]
  replace top := top f emb θ p .univ .univ id continuous_id
  replace a := a f emb θ p .univ .univ id continuous_id
  simp only [x, x', Far.evalBy, Far.eval, PointExpr.value_const, SitedFieldEmbedding.comp_apply, Set.preimage_univ, Weight.restrict_univ, Weight.const, Weight.IsMean.mass_eq,
    one_mul, id, Lax.map_top, excess_of_ge₂ le_top, sub_right_inj, fixed_dual_dual emb] at top a
  have swap (w : Word n) (z : Fin k → Pt F.K S) y := (w.gain_eq θ z y 1).trans (congrArg (· / _) (excess_swap₂ ..))
  have rank : w.mirror.rank = w.rank := rfl
  simp only [swap, common, Spec.rk_eq, Word.rk_ker, top, a, rank, true_and]
  intro U c m
  generalize rk (univ.inf fun a => redMod θ (w.ker 1 (fixed R F (g a)))) = r
  convert b f emb θ p U m (fun t => (t + r - (Fintype.card w.α - w.rank)) / w.rank ⊓ c) (by fun_prop) using 8 <;>
    simp [x, x', PointExpr.value_eq, Word.ker_eq, blockOf, Word.mat]

end RankTwoForms.Same.Near
