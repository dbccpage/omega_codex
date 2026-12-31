import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.ProductSector
import Gln.GaussianModel.Ramanujan.LengthCategory.LargeCoefficients.Main
import Gln.GaussianModel.Ramanujan.LengthCategory.Freyd.SmallValues
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
import Mathlib.Algebra.Category.ModuleCat.Free

noncomputable section

namespace SteinbergForms.Lifting
open CategoryTheory Limits RamanujanBound Axes Large RamanujanBound.Lines RamanujanBound.Symmetric Slicing Preadditive poly
open Finset hiding sum_comp
open scoped ENNReal

section
variable {C : Type*} [Category* C] [Abelian C] [Linear ℚ C] {r : ℕ}

def poly.charge [SemiLength C] (w : ℕ) (c : ℕ → ℂ) (P : (poly r).Mod C) : ℂ := ∑ j ∈ range w, c j * len (P.obj j)

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
def Sector.Line.Rounds [SemiLength C] {S : Sector D r} {M : ℝ} (L : S.Line C M) (w : ℕ) (K : ℝ) (c : ℕ → ℂ) : Prop := ∀ P : (poly r).Mod C,
  M ^ 4 * miss (syzygy.obj ((poly.shift r).obj P)) 2 ≤ K * defect w P ∧
    ∃ (X : D) (φ : _ ⟶ X), L.Near ((poly.shift r).obj P) (poly.charge w c P) (K * defect w P) φ

namespace OnLines
open Monomial

variable {R : Type} [Ring R] (F : C ⥤ ModuleCat.{0} R) [F.Additive] {V W : C} {a : ℕ}

variable (r) in
abbrev orthant : Shape r := signs univ univᶜ

open Classical in
def single (W : ModuleCat.{0} R) (a : ℤ) (m : Fin (r + 1) →₀ ℕ) : W ⟶ (series (orthant r) W).obj a := ModuleCat.ofHom
  { toFun w := ⟨fun e => if e ∈ (orthant r).set ∧ ∑ i, e i = a then if e = exp m then w else 0 else 0, fun _ h => ite_eq_right h⟩
    map_add' _ _ := Subtype.ext <| funext fun _ => by dsimp; split_ifs <;> simp
    map_smul' _ _ := Subtype.ext <| funext fun _ => by dsimp; split_ifs <;> simp }

theorem single_apply {W : ModuleCat.{0} R} {a : ℤ} {e} (x : e ∈ (orthant r).set) (y : ∑ i, e i = a) (m w) :
    (single W a m w).1 e = if e = exp m then w else 0 := ite_eq_left ⟨x, y⟩

variable (r W) in
def toSeries (a : ℕ) (b : ℤ) : F.obj (((free (r + 1)).obj W).obj a) ⟶ (series (orthant r) (F.obj W)).obj b :=
  ∑ m, F.map (biproduct.π _ m) ≫ single _ b m.1

@[reassoc] theorem gen_toSeries {m : Fin (r + 1) →₀ ℕ} (h : m.degree = a) (b) : F.map (gen W a (.monomial m 1)) ≫ toSeries r F W a b = single _ b m := by
  simp [Sector.Line.gen_monomial W ⟨m, mem_monomials.2 h⟩, toSeries, comp_sum, ← Functor.map_comp_assoc, biproduct.ι_π, apply_ite F.map, ite_comp]

theorem monomial_ext {Y} {f g : F.obj (((free (r + 1)).obj W).obj a) ⟶ Y}
    (h : ∀ m : Fin (r + 1) →₀ ℕ, m.degree = a → F.map (gen W a (.monomial m 1)) ≫ f = F.map (gen W a (.monomial m 1)) ≫ g) : f = g := by
  rw [← cancel_epi (F.map (𝟙 (⨁ _))), ← biproduct.total]
  simp only [Functor.map_sum, sum_comp, F.map_comp_assoc, ← Sector.Line.gen_monomial]
  exact sum_congr rfl fun m _ => _ ≫= h _ (mem_monomials.1 m.2)

theorem isIso_toSeries {b : ℤ} (h : a = b) : IsIso (toSeries r F W a b) := by
  let ev (m : monomials (r + 1) a) : (series (orthant r) (F.obj W)).obj b ⟶ F.obj W := ModuleCat.ofHom (.proj (exp m.1) ∘ₗ Submodule.subtype _)
  have k m n : single _ b n ≫ ev m = if m.1 = n then 𝟙 _ else 0 := by
    ext w
    refine (single_apply (by simp) (by simp [← h, ← mem_monomials.1 m.2, Finsupp.degree_eq_sum]) n w).trans ?_
    have : exp m.1 = exp n ↔ m.1 = n := by simp [funext_iff, Finsupp.ext_iff]
    simp only [this]; split <;> rfl
  have l m : toSeries r F W a b ≫ ev m = F.map (biproduct.π _ m) := by simp [toSeries, sum_comp, k, comp_ite, Subtype.val_inj]
  refine ⟨∑ m, ev m ≫ F.map (biproduct.ι (fun _ => W) m), ?_, ?_⟩
  · simp only [comp_sum, reassoc_of% l, ← F.map_comp, ← F.map_sum, biproduct.total, F.map_id]
  have all m : ((∑ m, ev m ≫ F.map (biproduct.ι (fun _ => W) m)) ≫ toSeries r F W a b) ≫ ev m = ev m := by
    rw [Category.assoc, l]; simp [sum_comp, ← F.map_comp, biproduct.ι_π, apply_ite F.map, comp_ite]
  ext f e x y
  obtain ⟨m, rfl⟩ : ∃ m, exp m = e := ⟨Finsupp.equivFunOnFinite.symm (e · |>.toNat), funext fun i => by simpa using x.1 i⟩
  exact congr($(all ⟨m, mem_monomials.2 (by rw [Finsupp.degree_eq_sum]; zify; exact y.trans h.symm)⟩) f)

variable [NeZero r] [BigLength R] [SemiLength C] [PreservesFiniteLimits F] [PreservesFiniteColimits F] (hF : ∀ W, elen (F.obj W) = .ofReal (len W))

omit [NeZero r] in
theorem good (W : ModuleCat.{0} R) (a : ℕ) : (space r).Good (series (orthant r) W) a := (good_series (by simp) _).1

include hF

omit [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
theorem series_orthant_eq_sum_length {e} (m : e ∈ box r 0) (W a j) : ((sheaf r R).obj (series (orthant r) (F.obj W))).hl (place e a) j =
    .ofReal (if j = 0 then ∑ b : Descent e, len (((free (r + 1)).obj W).obj (a + b.deg.toNat)) else 0) := by
  rw [homologyLength_sheaf (good _) m, apply_ite ENNReal.ofReal, ENNReal.ofReal_zero, ENNReal.ofReal_sum_of_nonneg fun _ _ => len_nonneg _]
  congr! 2 with _ b
  have := isIso_toSeries (r := r) (W := W) (a := a + b.deg.toNat) F rfl
  exact (objectLength_congr (asIso (toSeries r F W (a + b.deg.toNat) (a + b.deg.toNat : ℕ)))).symm.trans (hF _)

theorem le_hrank {e} (m : e ∈ box r 0) (δ : V ⟶ ⨁ fun _ : Fin (r + 1) => W) (a) : ∑ b : Descent e, .ofReal (RamanujanBound.rank (lin δ (a + b.deg.toNat))) ≤
    hrank (∑ i, (sheaf r R).map ((functor R (orthant r)).map (F.map (δ ≫ biproduct.π _ i))) ≫ Large.times _ ((lines r).cen i) (lines r).h) (place e a) 0 := by
  obtain ⟨β, k⟩ := exists_times (series (orthant r) (F.obj W))
  refine le_trans ?_ (hrank_comp_le_left _ β ..)
  simp only [sum_comp, Category.assoc, k, ← Functor.map_comp, ← Functor.map_sum]
  rw [hrank_sheaf _ m]; gcongr with b; generalize a + b.deg.toNat = a
  have := ((space r).good_iff.1 (good (F.obj V) a)).1
  have := ((space r).good_iff.1 (good_series (W := F.obj W) (Int.natCast_nonneg a) univ).2).1
  have := isIso_toSeries (r := r) (W := V) (a := a) F rfl
  have := isIso_toSeries (r := r) (W := W) (a := 1 + a) (b := a + 1) F (by omega)
  rw [hrank_of_map_eq_imageLength, ← len_image, ← hF, ← erank_eq_objectLength (F.map (factorThruImage _)) (F.map (image.ι (lin δ a)) ≫ toSeries r F W _ (a + 1)) rfl,
    ← F.map_comp_assoc, image.fac]
  refine (Eq.trans (congrArg erank (monomial_ext F fun m h => ?_)) (imageLength_epi_comp (toSeries r F V a a) _)).le
  rw [← F.map_comp_assoc, lin, comp_sum, F.map_sum, sum_comp]
  refine .trans ?_ ((gen_toSeries_assoc F h ..).trans rfl).symm
  have sum {M N : GrMod (spaceDeg r) (ModuleCat.{0} R)} (f : Fin (r + 1) → (M ⟶ N)) : (∑ i, f i).app a = ∑ i, (f i).app a :=
    map_sum (AddMonoidHom.mk' (fun f : M ⟶ N => f.app a) fun _ _ => rfl) ..
  rw [sum]
  refine (sum_congr rfl fun i _ => ?_).trans (comp_sum ..).symm
  generalize δ ≫ biproduct.π _ i = u
  rw [gen_map_assoc, gen_op (MvPolynomial.isHomogeneous_monomial _ h), LinearMap.mulLeft_apply, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
    F.map_comp_assoc, gen_toSeries F (by simp [h])]
  refine ModuleCat.hom_ext (LinearMap.ext fun w => Monomial.ext fun e x y => (single_apply x y ..).trans ?_)
  show _ = ((series (orthant r) _).act a (a + 1) (.X i) _).1 e
  rw [series_act (by simpa using (space r).mem i), act_X, move_apply x y]
  show _ = F.map u (ite ..)
  simp only [sub_eq_iff_eq_add' (a := e), map_add, exp_single, Nat.cast_one]
  split <;> simp_all [Finsupp.degree_eq_sum, ← Nat.cast_sum]
  rfl

omit hF in
variable (r) in
theorem exists_finite : ∃ K ≥ (0 : ℝ), ∀ {R : Type} [Ring R] [BigLength R] {N} {x : ℝ}, 0 ≤ x → (∀ a : ℕ, (space r).Good N a) →
    (∀ a ≤ 2 * r + 1, elen (N.obj (a : ℕ)) ≤ .ofReal x) → ∃ f, ((scale r).lines R).mass ⟨(sheaf r R).obj N, f⟩ ≤ K * x := by
  obtain ⟨K, _, l⟩ := exists_bound r 0
  obtain ⟨B, hb⟩ := ((box r 0).image fun e => Fintype.card (Descent e)).exists_le
  refine ⟨K * B, by positivity, fun {R _ _ N x} pos g h => ?_⟩
  refine (l (X := (sheaf r R).obj N) (k := 0) (η := B * x) (by positivity) fun a m j => ?_).imp fun _ l => l.trans (by simp [mul_assoc])
  obtain ⟨e, k, rfl⟩ := exists_place le_rfl m
  obtain rfl | n := eq_or_ne j 0
  · grw [homologyLength_sheaf g k, ite_eq_left rfl, sum_le_sum fun b _ => h _ (by have := b.mem.2; omega), sum_const, card_univ, forall_mem_image.1 hb k]; simp
  · simp [homologyLength_sheaf g k, n]

omit hF in
instance instSemiLengthFGModuleCatRat : SemiLength (FGModuleCat.{0} ℚ) where
  len V := Module.finrank ℚ V
  len_nonneg _ := by simp
  len_add T h := by
    have : Module.Finite ℚ (T.map (forget₂ _ (ModuleCat ℚ))).X₁ := T.X₁.2
    have : Module.Finite ℚ (T.map (forget₂ _ (ModuleCat ℚ))).X₃ := T.X₃.2
    exact_mod_cast ModuleCat.free_shortExact_finrank_add (h.map_of_exact (forget₂ _ (ModuleCat ℚ))) rfl rfl

omit hF in
variable (r) in
theorem point_pos : 0 < (∑ e ∈ box r 0, weight (fun _ => (scale r).point) e * Fintype.card (Descent e)).re := by
  obtain ⟨C, ⟨G⟩⟩ := exists_lenCat ℚ (FGModuleCat.{0} ℚ)
  obtain ⟨R, _, _, W, l⟩ : ∃ (R : Type) (_ : Ring R) (_ : BigLength R) (W : ModuleCat.{0} R), elen W = 1 :=
    ⟨_, _, _, _, (C.enlarge.elen_obj (G.obj (.of ℚ ℚ))).trans (by
      simp [Scales.len_obj (F := G.toFunctor) (c := 1), show len (FGModuleCat.of ℚ ℚ) = 1 from Nat.cast_eq_one.2 (Module.finrank_self ℚ)])⟩
  let N : GrMod (spaceDeg r) _ := .mk' (fun _ => W) (fun _ _ p _ => MvPolynomial.eval 1 p • 𝟙 W) (by simp [add_smul]) (by simp) (by simp [mul_smul])
  have g (a : ℕ) : (space r).Good N a := good_of_inverts ⟨1, .X 0, (space r).mem 0, fun _ => .all ..⟩ ⟨1, Ideal.subset_span ⟨0, by simp⟩⟩
    (fun a b (h : 1 + a = b) => by rw [GrMod.mk'_act (by simpa [← h] using (space r).mem 0)]; simpa using IsIso.id W) _
  obtain ⟨f, -⟩ := (exists_finite r).choose_spec.2 zero_le_one g fun _ _ => by simp [N, l]
  have chi e (m : e ∈ box r 0) : ((sheaf r R).obj N).chi e = Fintype.card (Descent e) := by
    simpa [sub_eq_zero] using abs_chi_sub_le (X := (sheaf r R).obj N) (a := e) (x := Fintype.card (Descent e)) (k := 0) (η := 0) fun j => by
      have := homologyLength_sheaf g m (r + 1) j
      rw [show place e (r + 1) = e by ext; simp [place]] at this
      by_cases j = 0 <;> simp_all [N]
  have b := between_sheaf g f
  have := ((scale r).lines R).proj_pos (θ := 0) (b := 1) b.mono (fun z => by
    have := cohomologyLength_le_up (((space r).twist R (r + 1)).obj (((space r).of R).obj N)) 0 0
    rw [cohomologyLength_twist₂, cohomologyLength_of_good₂ (by simpa using g (r + 1))] at this
    simpa [N, l] using this.trans ((congrArg (hrank · _ 0) (((isFin _).ι.map_isZero z).eq_of_src (𝟙 _) 0)).trans (hrank_zero ..)).le) (by angles)
  simpa +contextual [Stability.proj, Scale.lines, stab_Z, hilb, chi] using this

end OnLines
end
end SteinbergForms.Lifting
