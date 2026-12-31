import Gln.GaussianModel.FormsAsCovers.Sheaf.FreeMatrices
import Gln.GaussianModel.Ramanujan.LengthCategory.Ultraproduct
import Gln.GaussianModel.Ramanujan.LengthCategory.Freyd.UniversalProperty
import Gln.GaussianModel.AllRanks.Complexes.RegularityCriteria

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Sheaf

open CategoryTheory Limits RamanujanBound Filter Topology

variable {P C D I : Type*} [Category P] [Preadditive P] [HasFiniteBiproducts P] [Category C] [Abelian C] [SemiLength C] [Category D] [Abelian D]

theorem exists_kernels (A : Formula P) : ∃ f : Fin 3 → Arrow P, ∀ ν : Formula P → ℝ, IsAdditive ν →
    ν A = ∑ j, (-1) ^ j.1 * ν (kernel ((Formula.of P).map (f j).hom)) := by
  obtain ⟨_, _, _, i, d, p, a, b, ⟨_, _, f₂, ⟨e₂⟩⟩, ⟨_, _, f₁, ⟨e₁⟩⟩, ⟨_, _, f₀, ⟨e₀⟩⟩, m, x, y, e⟩ := Formula.exists_resolution A
  refine ⟨![f₀, f₁, f₂], fun ν h => ?_⟩
  have u := h.congr ((kernelIsKernel d).conePointUniqueUpToIso x.fIsKernel)
  have v := h.congr ((cokernelIsCokernel d).coconePointUniqueUpToIso y.gIsCokernel)
  change ν (kernel d) = _ at u
  change ν (cokernel d) = ν A at v
  rw [Fin.sum_univ_three]
  change _ = _ * ν (kernel ((Formula.of P).map f₀)) + _ * ν (kernel ((Formula.of P).map f₁)) + _ * ν (kernel ((Formula.of P).map f₂))
  rw [← h.congr e₀, ← h.congr e₁, ← h.congr e₂]
  have := h.kernel d
  have := h.cokernel d
  simp at u ⊢
  linarith

theorem isAdditive_lift (W : P ⥤ C) [W.Additive] : IsAdditive fun A => len ((Formula.lift W).obj A) :=
  fun _ h => len_add _ (h.map_of_exact (Formula.lift W))

@[simp] theorem len_lift_of (W : P ⥤ C) [W.Additive] (V : P) : len ((Formula.lift W).obj ((Formula.of P).obj V)) = len (W.obj V) :=
  len_congr ((Formula.liftIso W).app V)

@[simp] theorem rank_lift_of (W : P ⥤ C) [W.Additive] {U V : P} (f : U ⟶ V) : rank ((Formula.lift W).map ((Formula.of P).map f)) = rank (W.map f) := by
  rw [← NatIso.naturality_1 (Formula.liftIso W) f, rank_epi_comp, rank_comp_mono]; rfl

theorem len_lift_kernel (W : P ⥤ C) [W.Additive] {U V : P} (f : U ⟶ V) :
    len ((Formula.lift W).obj (kernel ((Formula.of P).map f))) = rank (W.map (𝟙 U)) - rank (W.map f) := by
  rw [len_congr (PreservesKernel.iso (Formula.lift W) _), len_kernel]; simp

theorem tendsto_len_lift {l : Filter I} {E : I → Type*} [∀ i, Category (E i)] [∀ i, Abelian (E i)] [∀ i, SemiLength (E i)] {W : ∀ i, P ⥤ E i}
    [∀ i, (W i).Additive] {Γ : P ⥤ C} [Γ.Additive] {c : I → ℝ}
    (h : ∀ ⦃U V : P⦄ (f : U ⟶ V), Tendsto (fun i => c i * rank ((W i).map f)) l (𝓝 (rank (Γ.map f)))) (A : Formula P) :
    Tendsto (fun i => c i * len ((Formula.lift (W i)).obj A)) l (𝓝 (len ((Formula.lift Γ).obj A))) := by
  obtain ⟨f, e⟩ := exists_kernels A
  simp only [fun i => e _ (isAdditive_lift (W i)), e _ (isAdditive_lift Γ), len_lift_kernel, Finset.mul_sum]
  exact tendsto_finsetSum _ fun j _ => (((h _).sub (h _)).const_mul _).congr fun i => by ring

theorem len_lift_eq [SemiLength D] {W : P ⥤ D} {Γ : P ⥤ C} [W.Additive] [Γ.Additive] {c : ℝ}
    (h : ∀ ⦃U V : P⦄ (f : U ⟶ V), rank (W.map f) = c * rank (Γ.map f)) (A : Formula P) :
    len ((Formula.lift W).obj A) = c * len ((Formula.lift Γ).obj A) :=
  tendsto_nhds_unique (tendsto_len_lift (l := pure ()) (W := fun _ => Γ) (c := fun _ => c) (fun _ _ f => h f ▸ tendsto_const_nhds) A) tendsto_const_nhds

section
variable {W W' W'' : P ⥤ D} [W.Additive] [W'.Additive] [W''.Additive]

def liftNat (u : W ⟶ W') : Formula.lift W ⟶ Formula.lift W' := (Formula.exists_extend ((Formula.liftIso W).hom ≫ u ≫ (Formula.liftIso W').inv)).choose

theorem liftNat_of (u : W ⟶ W') (V : P) :
    (liftNat u).app ((Formula.of P).obj V) = (Formula.liftIso W).hom.app V ≫ u.app V ≫ (Formula.liftIso W').inv.app V :=
  (Formula.exists_extend ((Formula.liftIso W).hom ≫ u ≫ (Formula.liftIso W').inv)).choose_spec V

@[simp] theorem liftNat_id : liftNat (𝟙 W) = 𝟙 _ := Formula.natTrans_ext (by simp [liftNat_of])
@[simp] theorem liftNat_comp (u : W ⟶ W') (v : W' ⟶ W'') : liftNat (u ≫ v) = liftNat u ≫ liftNat v := Formula.natTrans_ext (by simp [liftNat_of])
@[simp] theorem liftNat_add (u v : W ⟶ W') : liftNat (u + v) = liftNat u + liftNat v := Formula.natTrans_ext (by simp [liftNat_of])

variable (W W') in
@[simps!] def liftNatHom : (W ⟶ W') →+ (Formula.lift W ⟶ Formula.lift W') := .mk' liftNat liftNat_add

end

def Formulas (_ : P ⥤ C) := Formula P

variable (𝒰 : Ultrafilter I) (Γ : P ⥤ C) [Γ.Additive]

instance : Category (Formulas Γ) := inferInstanceAs (Category (Formula P))
instance : Abelian (Formulas Γ) := inferInstanceAs (Abelian (Formula P))

instance : SemiLength (Formulas Γ) where
  len A := len ((Formula.lift Γ).obj A)
  len_nonneg _ := len_nonneg _
  len_add := isAdditive_lift Γ

def Formulas.eval (W : P ⥤ D) [W.Additive] : Formulas Γ ⥤ D := Formula.lift W

section
variable (W : P ⥤ D) [W.Additive]
instance : (Formulas.eval Γ W).Additive := inferInstanceAs (Formula.lift W).Additive
instance : PreservesFiniteLimits (Formulas.eval Γ W) := inferInstanceAs (PreservesFiniteLimits (Formula.lift W))
instance : PreservesFiniteColimits (Formulas.eval Γ W) := inferInstanceAs (PreservesFiniteColimits (Formula.lift W))
end

def Formulas.of : P ⥤ Formulas Γ := Formula.of P

instance : (Formulas.of Γ).Additive := inferInstanceAs (Formula.of P).Additive

abbrev Values := Ultra 𝒰 fun _ => Formulas Γ

variable (C) in
abbrev const : C ⥤ Ultra 𝒰 fun _ => C := Ultra.lim 𝒰 (fun _ => 𝟭 C) fun X => isBdd_of_le (c := len X) fun _ => le_rfl

instance : Scales (const C 𝒰) 1 := ⟨fun X => (tendsto_nhds_unique (Ultra.len_lim 𝒰 (fun _ => 𝟭 C) _ X) tendsto_const_nhds).trans (one_mul _).symm⟩

abbrev Values.of : P ⥤ Values 𝒰 Γ := Formulas.of Γ ⋙ const _ 𝒰

variable [SemiLength D] (W : P ⥤ D) [W.Additive]

class Dominates : Prop where
  out : ∃ c ≥ 0, ∀ A, len ((Formula.lift W).obj A) ≤ c * len ((Formula.lift Γ).obj A)

class Alike (c : outParam ℝ) : Prop where
  out ⦃U V : P⦄ (f : U ⟶ V) : rank (W.map f) = c * rank (Γ.map f)

instance : Alike Γ Γ 1 := ⟨by simp⟩

instance {c} [h : Alike Γ W c] : Dominates Γ W :=
  ⟨|c|, abs_nonneg c, fun A => (len_lift_eq h.out A).trans_le (mul_le_mul_of_nonneg_right (le_abs_self c) (len_nonneg _))⟩

variable {Γ} in
theorem Dominates.of_retract {W : P ⥤ C} [W.Additive] (h : Retract W Γ) : Dominates Γ W := ⟨1, zero_le_one, fun A =>
  have : Mono ((liftNat h.i).app A) := mono_of_mono_fac (f := (liftNat h.r).app A) (h := 𝟙 _) (by rw [← NatTrans.comp_app, ← liftNat_comp]; simp)
  (len_le_of_mono ((liftNat h.i).app A)).trans (one_mul _).ge⟩

variable {Γ W} in
theorem Dominates.trans {E : Type*} [Category E] [Abelian E] [SemiLength E] {W' : P ⥤ E} [W'.Additive] :
    Dominates Γ W → Dominates W W' → Dominates Γ W' :=
  fun ⟨c, p, h⟩ ⟨d, q, k⟩ => ⟨d * c, by positivity, fun A => by grw [k, h, mul_assoc]⟩

namespace Values

variable [Dominates Γ W]

theorem isBdd_eval (X : BddFamily 𝒰 fun _ => Formulas Γ) : isBdd 𝒰 (fun _ => D) fun i => (Formulas.eval Γ W).obj (X.obj i) :=
  let ⟨c, p, h⟩ := Dominates.out (Γ := Γ) (W := W)
  let ⟨b, k⟩ := X.2
  ⟨c * b, k.mono fun _ l => (h _).trans (mul_le_mul_of_nonneg_left l p)⟩

abbrev terms : (BddFamily 𝒰 fun _ => Formulas Γ) ⥤ Ultra 𝒰 fun _ => D :=
  Ultra.lim 𝒰 (fun i => BddFamily.eval 𝒰 _ i ⋙ Formulas.eval Γ W) (isBdd_eval 𝒰 Γ W)

instance (i) : PreservesFiniteLimits (BddFamily.eval 𝒰 (fun _ => Formulas Γ) i ⋙ Formulas.eval Γ W) := comp_preservesFiniteLimits ..
instance (i) : PreservesFiniteColimits (BddFamily.eval 𝒰 (fun _ => Formulas Γ) i ⋙ Formulas.eval Γ W) := comp_preservesFiniteColimits ..

theorem tendsto_terms (X) : Tendsto (fun i => len ((Formula.lift W).obj (X.obj i))) 𝒰 (𝓝 (len ((terms 𝒰 Γ W).obj X))) := Ultra.len_lim 𝒰 _ (isBdd_eval 𝒰 Γ W) X

abbrev eval : Values 𝒰 Γ ⥤ Ultra 𝒰 fun _ => D := NullSerreQuotient.lift (terms 𝒰 Γ W) fun X z => isZero_of_len <| le_antisymm (by
  obtain ⟨c, -, h⟩ := Dominates.out (Γ := Γ) (W := W)
  exact (le_of_tendsto_of_tendsto' (tendsto_terms 𝒰 Γ W X) (X.tendsto_len.const_mul c) fun _ => h _).trans (by simp [z])) (len_nonneg _)

example : PreservesFiniteLimits (eval 𝒰 Γ W) := inferInstance

instance {c} [h : Alike Γ W c] : Scales (terms 𝒰 Γ W) c :=
  ⟨fun X => tendsto_nhds_unique (tendsto_terms 𝒰 Γ W X) ((X.tendsto_len.const_mul c).congr fun _ => (len_lift_eq h.out _).symm)⟩

example {c} [Alike Γ W c] : Scales (eval 𝒰 Γ W) c := inferInstance

def evalOf : of 𝒰 Γ ⋙ eval 𝒰 Γ W ≅ W ⋙ const D 𝒰 :=
  NatIso.ofComponents (fun V => (const D 𝒰).mapIso ((Formula.liftIso W).app V)) fun f =>
    (Functor.isoWhiskerRight (Formula.liftIso W) (const D 𝒰)).hom.naturality f

variable {W} {W' W'' : P ⥤ D} [W'.Additive] [W''.Additive] [Dominates Γ W'] [Dominates Γ W'']

abbrev termsNat (u : I → (W ⟶ W')) (X) : (⟨_, isBdd_eval 𝒰 Γ W X⟩ : BddFamily 𝒰 fun _ => D) ⟶ ⟨_, isBdd_eval 𝒰 Γ W' X⟩ :=
  BddFamily.homMk fun i => (liftNat (u i)).app (X.obj i)

def evalNat (u : I → (W ⟶ W')) : eval 𝒰 Γ W ⟶ eval 𝒰 Γ W' := NullSerreQuotient.natTrans
  { app X := (NullSerreQuotient.Q _).map (termsNat 𝒰 Γ u X)
    naturality X Y f := by
      simp only [Functor.comp_map, NullSerreQuotient.lift_map]
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg _ (BddFamily.hom_ext fun i => (liftNat (u i)).naturality (f.hom i)) }

theorem evalNat_app (u : I → (W ⟶ W')) (X) : (evalNat 𝒰 Γ u).app ((NullSerreQuotient.Q _).obj X) = (NullSerreQuotient.Q _).map (termsNat 𝒰 Γ u X) := NullSerreQuotient.natTrans_app ..

theorem evalNat_id : (evalNat 𝒰 Γ fun _ => 𝟙 W) = 𝟙 _ := by
  ext X; obtain ⟨X, rfl⟩ := NullSerreQuotient.obj_surjective X
  rw [evalNat_app, termsNat, liftNat_id]; exact (NullSerreQuotient.Q _).map_id _

theorem evalNat_comp (u : I → (W ⟶ W')) (v : I → (W' ⟶ W'')) : (evalNat 𝒰 Γ fun i => u i ≫ v i) = evalNat 𝒰 Γ u ≫ evalNat 𝒰 Γ v := by
  ext X; obtain ⟨X, rfl⟩ := NullSerreQuotient.obj_surjective X
  rw [NatTrans.comp_app, evalNat_app, evalNat_app, evalNat_app, ← Functor.map_comp]
  exact congrArg _ (BddFamily.hom_ext fun _ => NatTrans.congr_app (liftNat_comp ..) _)

theorem evalNat_add (u v : I → (W ⟶ W')) : (evalNat 𝒰 Γ fun i => u i + v i) = evalNat 𝒰 Γ u + evalNat 𝒰 Γ v := by
  ext X; obtain ⟨X, rfl⟩ := NullSerreQuotient.obj_surjective X
  rw [NatTrans.app_add, evalNat_app, evalNat_app, evalNat_app, ← Functor.map_add]
  exact congrArg _ (BddFamily.hom_ext fun _ => NatTrans.congr_app (liftNat_add ..) _)

variable (W) in
@[simps!] def act : End W →+* End (eval 𝒰 Γ W) :=
  .mk' ⟨⟨fun u => evalNat 𝒰 Γ fun _ => u, evalNat_id 𝒰 Γ⟩, fun _ _ => evalNat_comp ..⟩ fun _ _ => evalNat_add ..

end Values

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒴 : G → σ} [GradedRing 𝒴] {r : ℕ}

variable (𝒴) in
abbrev Rational := GrMod 𝒴 (Values 𝒰 Γ)

def Regular {C : Type*} [Category C] [Abelian C] (𝔸 : Axes 𝒴 r) (M : GrMod 𝒴 C) (g : G) : Prop :=
  ∀ (R : Type) [Ring R] (U : C ⥤ ModuleCat.{0} R) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U] (n : ℕ), 𝔸.Good (M.map U) (g + n • 𝔸.h)

section
variable {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D] {𝔸 : Axes 𝒴 r} {M : GrMod 𝒴 C} {g : G}

theorem Regular.map (h : Regular 𝔸 M g) (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T] : Regular 𝔸 (M.map T) g :=
  fun R _ U _ _ _ => have := comp_preservesFiniteLimits T U; have := comp_preservesFiniteColimits T U; h R (T ⋙ U)

theorem Regular.of_faithful {R : Type} [Ring R] (U : C ⥤ ModuleCat.{0} R) [U.Additive] [U.Faithful] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    (h : ∀ n : ℕ, 𝔸.Good (M.map U) (g + n • 𝔸.h)) : Regular 𝔸 M g := fun _ _ U' _ _ _ => Grand.good_transfer h U'

end

end FormsAsCovers.Sheaf
