import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.PolynomialLengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.ValuationDetermination

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound RamanujanBound.Axes Finset Transport
open Transport.Frame (rowsOf IsSharp)
open Robustness.Ranks (IsWindow Band)

variable {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {M N : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {a h : G} {σ : Stability (𝔸.Mod Kᵐᵒᵖ)} {m : isFin _ ((𝔸.of Kᵐᵒᵖ).obj M)} {n : isFin _ ((𝔸.of Kᵐᵒᵖ).obj N)}

theorem ex_of_null [HasLengths M] [HasLengths N] {f : M ⟶ N} (z : kerLen f a = 0) (U V) : ex (Submodule.map (f.app a).hom U) (Submodule.map (f.app a).hom V) = ex U V := by
  have e (U) : dm (Submodule.map (f.app a).hom U) = dm U := (dim_map_eq_sub_dim_inf_ker ..).trans (sub_eq_self.2 (((dim_submodule_mono inf_le_right).trans z.le).antisymm (ex_nonneg ..)))
  rw [ex_eq', ← Submodule.map_sup, e, e, ← ex_eq']

theorem chi_pow (X : 𝔸.Mod Kᵐᵒᵖ) (a) : ∀ k, (Hall.Angles.Regular.pow X k).obj.chi a = k * X.obj.chi a
  | 0 => ((additive_chi a).zero (isZero_zero _)).trans (by simp)
  | k + 1 => (additive_chi a (.biprod (Hall.Angles.Regular.pow X k) X)).trans (by simp [chi_pow X a k, add_mul])

theorem chi_sum {F F' : 𝔸.Mod Kᵐᵒᵖ} {Z : GradedSubmodules (rowsOf F)} {V : GradedSubmodules (rowsOf F')} (z : Spanned σ a Z) (w : Spanned σ a V) {k} (i : Fin k → (F ⟶ F'))
    (π : Fin k → (F' ⟶ F)) (e : ∀ j l, i j ≫ π l = if j = l then 𝟙 F else 0) (sum : ∑ j, π j ≫ i j = 𝟙 F') (into : ∀ j, Z ≤ pre ((rows K 𝔸).map (i j)) V)
    (out : ∀ j, V ≤ pre ((rows K 𝔸).map (π j)) Z) : w.T.A.obj.chi = (k : ℝ) • z.T.A.obj.chi := by
  choose u hu using fun j => z.exists_hom w _ (into j)
  choose v hv using fun j => w.exists_hom z _ (out j)
  have cancel {F : 𝔸.Mod Kᵐᵒᵖ} {Z : GradedSubmodules (rowsOf F)} (z : Spanned σ a Z) {f g : z.T.A ⟶ z.T.A} (e : f ≫ z.T.i = g ≫ z.T.i) : f = g :=
    z.T.tri.cancel_left (z.T.below.perp (z.T.above.shift (-1) (by push_cast; linarith only [Real.pi_gt_three]) : σ.above 1 _)) e
  replace e (j l) : u j ≫ v l = if j = l then 𝟙 _ else 0 := cancel z (by rw [Category.assoc, hv, reassoc_of% hu, e]; split <;> simp)
  replace sum : ∑ j, v j ≫ u j = 𝟙 _ := cancel w <| by
    simp only [Preadditive.sum_comp, Category.assoc, hu, reassoc_of% hv, ← Preadditive.comp_sum, Category.id_comp, sum, Category.comp_id]
  obtain ⟨u', v', e', sum'⟩ := exists_summands z.T.A k
  refine funext fun a => ((additive_chi a).iso ⟨∑ j, v j ≫ u' j, ∑ j, v' j ≫ u j, ?_, ?_⟩).trans (chi_pow z.T.A a k)
  · simpa [Preadditive.sum_comp, Preadditive.comp_sum, reassoc_of% e', ite_comp, comp_ite] using sum
  · simpa [Preadditive.sum_comp, Preadditive.comp_sum, reassoc_of% e, ite_comp, comp_ite] using sum'

variable (m n) in
def homToComplexHom : (M ⟶ N) →+ ((⟨_, m⟩ : 𝔸.Mod Kᵐᵒᵖ) ⟶ ⟨_, n⟩) := .mk' (fun f => ObjectProperty.homMk ((𝔸.of _).map f)) fun _ _ => ObjectProperty.hom_ext _ (𝔸.of _).map_add

theorem map_inducedComplexMap_map_toRowsOf (f : M ⟶ N) (Z) : GradedSubmodules.map ((rows K 𝔸).map (homToComplexHom m n f)) (GradedSubmodules.map (toRowsOf m) Z) = GradedSubmodules.map (toRowsOf n) (GradedSubmodules.map f Z) := by
  rw [← map_comp', ← map_comp']; exact congrArg (GradedSubmodules.map · Z) (toRowsOf_comm f m n).symm

theorem map_toRowsOf_le_preimage_inducedComplexMap (f : M ⟶ N) {Z V} (l : Z ≤ pre f V) : GradedSubmodules.map (toRowsOf m) Z ≤ pre ((rows K 𝔸).map (homToComplexHom m n f)) (GradedSubmodules.map (toRowsOf n) V) :=
  (gc _).le_u ((map_inducedComplexMap_map_toRowsOf ..).trans_le ((gc _).monotone_l ((gc _).l_le l)))

theorem chi_span_sum {Z V} (z : Spanned σ a (GradedSubmodules.map (toRowsOf m) Z)) (w : Spanned σ a (GradedSubmodules.map (toRowsOf n) V)) {k} (i : Fin k → (M ⟶ N)) (π : Fin k → (N ⟶ M))
    (e : ∀ j l, i j ≫ π l = if j = l then 𝟙 _ else 0) (sum : ∑ j, π j ≫ i j = 𝟙 _) (into : ∀ j, Z ≤ pre (i j) V) (out : ∀ j, V ≤ pre (π j) Z) :
    w.T.A.obj.chi = (k : ℝ) • z.T.A.obj.chi := by
  have comp {A B C : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} (a b c) (f : A ⟶ B) (g : B ⟶ C) : homToComplexHom (𝔸 := 𝔸) a b f ≫ homToComplexHom b c g = homToComplexHom a c (f ≫ g) :=
    ObjectProperty.hom_ext _ ((𝔸.of _).map_comp f g).symm
  have one {A : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} (a) : homToComplexHom (𝔸 := 𝔸) a a (𝟙 A) = 𝟙 _ := ObjectProperty.hom_ext _ ((𝔸.of _).map_id A)
  exact chi_sum _ _ (homToComplexHom m n <| i ·) (homToComplexHom n m <| π ·) (fun j l => by rw [comp, e, apply_ite (homToComplexHom m m), one, map_zero]) (by simp only [comp, ← map_sum, sum, one])
    (fun j => map_toRowsOf_le_preimage_inducedComplexMap _ (into j)) fun j => map_toRowsOf_le_preimage_inducedComplexMap _ (out j)

variable [Algebra ℚ Kᵐᵒᵖ] [Module ℝ G] {A : Language.Rich 𝔸}

theorem exists_step' [HasLengths M] [HasLengths N] {a b q C} (w : IsWindow A h a b q C σ) {U Z V V'} (u : Spanned σ (a • h) (GradedSubmodules.map (toRowsOf m) U))
    (z : Spanned σ (a • h) (GradedSubmodules.map (toRowsOf m) Z)) (v : Spanned σ (a • h) (GradedSubmodules.map (toRowsOf n) V)) (v' : Spanned σ (a • h) (GradedSubmodules.map (toRowsOf n) V'))
    (f : M ⟶ N) (good : 𝔸.Good N (b • h)) (l : U ≤ Z) (l' : V ≤ V') (left : GradedSubmodules.map f U ≤ V) (right : GradedSubmodules.map f Z ≤ V') :
    ∃ W X T, IsExt u.T.A z.T.A W ∧ IsExt v.T.A v'.T.A X ∧ IsExt W X T ∧ Band σ W ∧ Band σ X ∧ σ.mass T ≤ -(50 * σ.proj 0 T) + 10 ^ 17 * (σ.mass (σ.lo (-(1 / 2)) u.T.Z) +
      C * (ex (V'.1 (b • h)) ((V ⊔ GradedSubmodules.map f Z).1 _) + z.escape (b • h) + v.escape (b • h) - v'.escape (b • h))) := by
  have := exists_step w u z v v' (homToComplexHom m n f) ((gc _).monotone_l l) ((gc _).monotone_l l') (map_toRowsOf_le_preimage_inducedComplexMap f ((gc _).le_u left)) (map_toRowsOf_le_preimage_inducedComplexMap f ((gc _).le_u right))
  rwa [map_inducedComplexMap_map_toRowsOf, ← (gc _).l_sup, map_apply, map_apply (toRowsOf n), ex_of_null (lens_toRowsOf n good).1] at this

theorem proj_eq {C z o} {u q : Polynomial ℝ} (f : IsSharp A h C z σ) (deg : u.natDegree < r + 1)
    (eq : u * 1 - ∑ j, (z j).re • .X ^ (j.1 + o) = (.X - .C 1) ^ (r + 1) * q) (T : 𝔸.Mod Kᵐᵒᵖ) :
    (σ.comap (Shear.tw 𝔸 _ (o • h))).proj 0 T = ∑ j ∈ range (r + 1), u.coeff j * T.obj.chi (j • h) := by
  have := congr(twisting ℝ h $eq T.obj.chi 0)
  rw [mul_one, mul_comm _ q, map_mul, Module.End.mul_apply, twisting_chi f.ample.nef, map_zero, map_sub, LinearMap.sub_apply, Pi.sub_apply, twisting_eq deg, Pi.zero_apply, sub_eq_zero] at this
  simp only [zero_add, smul_eq_mul] at this
  rw [this, Stability.proj, show (σ.comap (Shear.tw 𝔸 _ (o • h))).Z T = _ from f.charge _]; simp [-map_pow, twisting_pow, Large.chi, add_smul]

end FormsAsCovers.Summit.Products.Rough
