import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.LieDeterminantKernel
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel
open IwahoriModel.LieDeterminantCokernel IwahoriModel.IwahoriLevelModel₂ Polynomial TrivSqZeroExt

abbrev opMod (R : Type) [CommRing R] (Mod : Type) [AddCommGroup Mod] [Module R Mod] : Module Rᵐᵒᵖ Mod :=
  Module.compHom Mod ((RingHom.id R).fromOpposite fun x y => Commute.all x y)

theorem opMod_central (R : Type) [CommRing R] (Mod : Type) [AddCommGroup Mod] [Module R Mod] :
    @IsCentralScalar R Mod _ (opMod R Mod).toSMul :=
  @IsCentralScalar.mk R Mod _ (opMod R Mod).toSMul fun _ _ => rfl

section
variable {R : Type} [CommRing R] {Mod : Type} [AddCommGroup Mod] [Module R Mod] [Module Rᵐᵒᵖ Mod]
  [IsCentralScalar R Mod]

theorem aeval_inr (f : R[X]) (m : Mod) :
    aeval (inr m : TrivSqZeroExt R Mod) f = algebraMap R _ (f.eval 0) + inr ((f.derivative.eval 0) • m) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, derivative_add, eval_add, add_smul, inr_add]; abel
  | monomial n a =>
    rcases n with _ | _ | n
    · simp
    · simp [← Algebra.smul_def]
    · have h2 : (inr m : TrivSqZeroExt R Mod) ^ (n + 2) = 0 := by
        rw [pow_add, pow_two, inr_mul_inr, mul_zero]
      simp [h2]

theorem aeval_inr_eq_zero (f : R[X]) (h0 : f.eval 0 = 0) (m : Mod) :
    aeval (inr m : TrivSqZeroExt R Mod) f = 0 ↔ (f.derivative.eval 0) • m = 0 := by
  rw [aeval_inr, h0, map_zero, zero_add]
  exact ⟨fun h => by simpa using congrArg snd h, fun h => by rw [h, inr_zero]⟩
end

section
variable {R : Type} [CommRing R]

theorem polyWithZeroRoot_derivative_eval_zero (s : Multiset R) : (polyWithZeroRoot s).derivative.eval 0 = (s.map fun a => -a).prod := by
  simp only [polyWithZeroRoot, Multiset.map_cons, Multiset.prod_cons, derivative_mul, eval_add, eval_mul, map_zero, sub_zero,
    derivative_X, eval_one, one_mul, eval_X, zero_mul, add_zero, eval_multiset_prod, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro a _
  simp

variable {Mod : Type} [AddCommGroup Mod] [Module R Mod] [Module Rᵐᵒᵖ Mod] [IsCentralScalar R Mod]

def monoPts (f : R[X]) (h0 : f.eval 0 = 0) :
    {t : TrivSqZeroExt R Mod // t.fst = 0 ∧ aeval t f = 0} ≃ Tors (f.derivative.eval 0) Mod where
  toFun t := ⟨t.1.snd, by
    have ht : t.1 = inr t.1.snd := TrivSqZeroExt.ext t.2.1 rfl
    exact (aeval_inr_eq_zero f h0 _).1 (ht ▸ t.2.2)⟩
  invFun m := ⟨inr m.1, rfl, (aeval_inr_eq_zero f h0 _).2 m.2⟩
  left_inv t := Subtype.ext (TrivSqZeroExt.ext t.2.1.symm rfl)
  right_inv m := rfl

def monoHom (f : R[X]) :
    {u : AdjoinRoot f →ₐ[R] TrivSqZeroExt R Mod // (u (AdjoinRoot.root f)).fst = 0} ≃
      {t : TrivSqZeroExt R Mod // t.fst = 0 ∧ aeval t f = 0} where
  toFun u := ⟨u.1 (AdjoinRoot.root f), u.2, by
    rw [Polynomial.aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]⟩
  invFun t := ⟨AdjoinRoot.liftAlgHom f (Algebra.ofId R _) t.1 (by simpa [aeval_def] using t.2.2), by
    simpa using t.2.1⟩
  left_inv u := Subtype.ext (AdjoinRoot.algHom_ext (by simp))
  right_inv t := Subtype.ext (by simp)

theorem monoPts_nat (f : R[X]) (h0 : f.eval 0 = 0) {Mod' : Type} [AddCommGroup Mod'] [Module R Mod']
    [Module Rᵐᵒᵖ Mod'] [IsCentralScalar R Mod'] (h : Mod →ₗ[R] Mod') (m : Tors (f.derivative.eval 0) Mod) :
    ((monoPts f h0).symm (Tors.map _ h m)).1 = inr (h m.1) := rfl
end
end IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel
end
end
section
set_option linter.unusedSectionVars false
open UnitaryShimuraModels UnitaryShimuraModels.AbS
open scoped TensorProduct
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel
open IwahoriModel.IwahoriLevelModel₂

section
variable {R : Type} [CommRing R] {g g' : ℕ} {X : AbS R g} {Y : AbS R g'} (d : X.Lie) (d' : Y.Lie)
  (T : Type) [CommRing T] [Algebra R T] (I : Ideal T) (h : I * I = ⊥)

theorem map_tau (σ : T →ₐ[R] T) (c0 : R) (hσ : ∀ a : I, σ a = ((c0 • a : I) : T)) (s : I ⊗[R] d.V) :
    P.map X σ (d.τ T I h s) = d.τ T I h (c0 • s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => rw [TensorProduct.smul_tmul']; exact d.nat T T σ I I h h a (c0 • a) v (hσ a)
  | add a b ha hb => rw [map_add, map_add, ha, hb, smul_add, map_add]

theorem plus_iff (b : End X) (Db : d.V →ₗ[R] d.V) (hb : Lie.IsDifferentialOf d d (End.h b) Db) (σ : T →ₐ[R] T) (c0 : R)
    (hσ : ∀ a : I, σ a = ((c0 • a : I) : T)) (s : I ⊗[R] d.V) :
    Hom.app (End.h b) _ (d.τ T I h s) = P.map X σ (d.τ T I h s) ↔
      (Db - c0 • (1 : Module.End R d.V)).lTensor I s = 0 := by
  rw [(infKer_holds R g g X X d d (End.h b) Db hb T I h).1 s, map_tau d T I h σ c0 hσ]
  rw [LinearMap.lTensor_sub, LinearMap.sub_apply, LinearMap.lTensor_smul, LinearMap.smul_apply,
    Module.End.one_eq_id, LinearMap.lTensor_id, LinearMap.id_apply, sub_eq_zero]
  exact (d.inj T I h).eq_iff

theorem ker_iff (φ : Hom X Y) (Dφ : d.V →ₗ[R] d'.V) (hφ : Lie.IsDifferentialOf d d' φ Dφ) (s : I ⊗[R] d.V) :
    Hom.app φ _ (d.τ T I h s) = 0 ↔ Dφ.lTensor I s = 0 := by
  rw [(infKer_holds R g g' X Y d d' φ Dφ hφ T I h).1 s, ← map_zero (d'.τ T I h)]
  exact (d'.inj T I h).eq_iff

def PtsPlus (φ : Hom X Y) (b : End X) (σ : T →ₐ[R] T) : Type :=
  {x : X.P T // P.map X (Ideal.Quotient.mkₐ R I) x = 0 ∧ Hom.app φ _ x = 0 ∧ Hom.app (End.h b) _ x = P.map X σ x}

def ptsPlusEquiv (φ : Hom X Y) (Dφ : d.V →ₗ[R] d'.V) (hφ : Lie.IsDifferentialOf d d' φ Dφ) (b : End X) (Db : d.V →ₗ[R] d.V)
    (hb : Lie.IsDifferentialOf d d (End.h b) Db) (σ : T →ₐ[R] T) (c0 : R) (hσ : ∀ a : I, σ a = ((c0 • a : I) : T)) :
    ↥(LinearMap.ker (Dφ.lTensor I) ⊓ LinearMap.ker ((Db - c0 • (1 : Module.End R d.V)).lTensor I)) ≃
      PtsPlus T I φ b σ :=
  Equiv.ofBijective (fun s => ⟨d.τ T I h s.1, (d.range T I h _).1 ⟨s.1, rfl⟩,
      (ker_iff d d' T I h φ Dφ hφ s.1).2 (Submodule.mem_inf.1 s.2).1,
      (plus_iff d T I h b Db hb σ c0 hσ s.1).2 (Submodule.mem_inf.1 s.2).2⟩)
    ⟨fun s t hst => Subtype.ext (d.inj T I h (congrArg Subtype.val hst)), fun x => by
      obtain ⟨s, hs⟩ := AddMonoidHom.mem_range.1 ((d.range T I h x.1).2 x.2.1)
      refine ⟨⟨s, Submodule.mem_inf.2 ⟨(ker_iff d d' T I h φ Dφ hφ s).1 (hs ▸ x.2.2.1),
        (plus_iff d T I h b Db hb σ c0 hσ s).1 (hs ▸ x.2.2.2)⟩⟩, Subtype.ext hs⟩⟩

theorem ptsPlusEquiv_apply (φ : Hom X Y) (Dφ : d.V →ₗ[R] d'.V) (hφ : Lie.IsDifferentialOf d d' φ Dφ) (b : End X)
    (Db : d.V →ₗ[R] d.V) (hb : Lie.IsDifferentialOf d d (End.h b) Db) (σ : T →ₐ[R] T) (c0 : R)
    (hσ : ∀ a : I, σ a = ((c0 • a : I) : T)) (s) :
    (ptsPlusEquiv d d' T I h φ Dφ hφ b Db hb σ c0 hσ s).1 = d.τ T I h s.1 := rfl
end
end IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel
end
end
section
set_option linter.unusedSectionVars false
open UnitaryShimuraModels UnitaryShimuraModels.AbS
open scoped TensorProduct
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel
open IwahoriModel.IwahoriLevelModel₂ TrivSqZeroExt

attribute [local instance] opMod opMod_central

section
variable {S R : Type} [CommRing S] [CommRing R] (ι : S →+* R) (Mod : Type) [AddCommGroup Mod] [Module R Mod]

abbrev sqZeroExtAlgebraAlong : Algebra S (TrivSqZeroExt R Mod) := ((inlHom R Mod).comp ι).toAlgebra

def IZ (R : Type) [CommRing R] (Mod : Type) [AddCommGroup Mod] [Module R Mod] : Ideal (TrivSqZeroExt R Mod) :=
  RingHom.ker (fstHom R R Mod)

theorem mem_sqZeroIdeal_iff (x : TrivSqZeroExt R Mod) : x ∈ IZ R Mod ↔ x.fst = 0 := RingHom.mem_ker

theorem iz_mul_self_eq_bot : IZ R Mod * IZ R Mod = ⊥ := by
  rw [eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  rw [mem_sqZeroIdeal_iff] at hx hy
  rw [Ideal.mem_bot]
  ext
  · simp [hx]
  · simp [hx, hy]

def eZ : letI := sqZeroExtAlgebraAlong ι Mod; letI := Module.compHom Mod ι; IZ R Mod ≃ₗ[S] Mod :=
  letI := sqZeroExtAlgebraAlong ι Mod; letI := Module.compHom Mod ι
  { toFun := fun x => x.1.snd
    invFun := fun m => ⟨inr m, (mem_sqZeroIdeal_iff (R := R) Mod _).2 rfl⟩
    map_add' := fun x y => rfl
    map_smul' := fun s x => by
      have hx := (mem_sqZeroIdeal_iff (R := R) Mod _).1 x.2
      show (algebraMap S (TrivSqZeroExt R Mod) s * x.1).snd = ι s • x.1.snd
      simp [RingHom.algebraMap_toAlgebra, hx]
    left_inv := fun x => Subtype.ext (TrivSqZeroExt.ext ((mem_sqZeroIdeal_iff (R := R) Mod _).1 x.2).symm rfl)
    right_inv := fun m => rfl }

theorem squareZeroIdealEquiv_symm_apply (m : Mod) : letI := sqZeroExtAlgebraAlong ι Mod; letI := Module.compHom Mod ι;
    (((eZ ι Mod).symm m : IZ R Mod) : TrivSqZeroExt R Mod) = inr m := rfl

def restrictSqZeroAlgHom {Mod' : Type} [AddCommGroup Mod'] [Module R Mod'] (u : TrivSqZeroExt R Mod →ₐ[R] TrivSqZeroExt R Mod') :
    letI := sqZeroExtAlgebraAlong ι Mod; letI := sqZeroExtAlgebraAlong ι Mod'; TrivSqZeroExt R Mod →ₐ[S] TrivSqZeroExt R Mod' :=
  letI := sqZeroExtAlgebraAlong ι Mod; letI := sqZeroExtAlgebraAlong ι Mod'
  { u.toRingHom with commutes' := fun s => u.commutes (ι s) }

def σZ (c : R) : letI := sqZeroExtAlgebraAlong ι Mod; TrivSqZeroExt R Mod →ₐ[S] TrivSqZeroExt R Mod :=
  restrictSqZeroAlgHom ι Mod (map (c • LinearMap.id))

def mapZ {Mod' : Type} [AddCommGroup Mod'] [Module R Mod'] (h : Mod →ₗ[R] Mod') :
    letI := sqZeroExtAlgebraAlong ι Mod; letI := sqZeroExtAlgebraAlong ι Mod'; TrivSqZeroExt R Mod →ₐ[S] TrivSqZeroExt R Mod' :=
  restrictSqZeroAlgHom ι Mod (map h)

theorem σZ_I (c0 : S) : letI := sqZeroExtAlgebraAlong ι Mod;
    ∀ a : IZ R Mod, σZ ι Mod (ι c0) a = ((c0 • a : IZ R Mod) : TrivSqZeroExt R Mod) := by
  letI := sqZeroExtAlgebraAlong ι Mod
  intro a
  have ha := (mem_sqZeroIdeal_iff (R := R) Mod _).1 a.2
  show map (ι c0 • LinearMap.id) a.1 = algebraMap S (TrivSqZeroExt R Mod) c0 * a.1
  ext
  · simp [RingHom.algebraMap_toAlgebra, ha]
  · simp [RingHom.algebraMap_toAlgebra, ha]
end
end IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel
end
end
section
set_option linter.unusedSectionVars false
open UnitaryShimuraModels UnitaryShimuraModels.AbS
open scoped TensorProduct
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel
open IwahoriModel.IwahoriLevelModel₂ TrivSqZeroExt

attribute [local instance] opMod opMod_central

section
variable {S R : Type} [CommRing S] [CommRing R] (ι : S →+* R) (Mod : Type) [AddCommGroup Mod] [Module R Mod]
  {V V' : Type} [AddCommGroup V] [Module S V] [AddCommGroup V'] [Module S V']

def tensorSquareZeroIdealEquiv (V : Type) [AddCommGroup V] [Module S V] : letI := sqZeroExtAlgebraAlong ι Mod; letI := Module.compHom Mod ι;
    Mod ⊗[S] V ≃ₗ[S] IZ R Mod ⊗[S] V :=
  letI := sqZeroExtAlgebraAlong ι Mod; letI := Module.compHom Mod ι
  TensorProduct.congr (eZ ι Mod).symm (LinearEquiv.refl S V)

theorem eZT_lTensor (f : V →ₗ[S] V') : letI := sqZeroExtAlgebraAlong ι Mod; letI := Module.compHom Mod ι;
    ∀ t : Mod ⊗[S] V, f.lTensor (IZ R Mod) (tensorSquareZeroIdealEquiv ι Mod V t) = tensorSquareZeroIdealEquiv ι Mod V' (f.lTensor Mod t) := by
  letI := sqZeroExtAlgebraAlong ι Mod; letI := Module.compHom Mod ι
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m v => rfl
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

theorem eZT_ker (f : V →ₗ[S] V') : letI := sqZeroExtAlgebraAlong ι Mod; letI := Module.compHom Mod ι;
    ∀ t : Mod ⊗[S] V, f.lTensor (IZ R Mod) (tensorSquareZeroIdealEquiv ι Mod V t) = 0 ↔ f.lTensor Mod t = 0 := by
  letI := sqZeroExtAlgebraAlong ι Mod; letI := Module.compHom Mod ι
  intro t
  rw [eZT_lTensor, LinearEquiv.map_eq_zero_iff]

def plusEquivZ (f : V →ₗ[S] V') (A : Module.End S V) (c0 : S) : letI := sqZeroExtAlgebraAlong ι Mod;
    PlusKer ι f A c0 Mod ≃
      ↥(LinearMap.ker (f.lTensor (IZ R Mod)) ⊓ LinearMap.ker ((A - c0 • (1 : Module.End S V)).lTensor (IZ R Mod))) :=
  letI := sqZeroExtAlgebraAlong ι Mod; letI := Module.compHom Mod ι
  { toFun := fun t => ⟨tensorSquareZeroIdealEquiv ι Mod V t.1, Submodule.mem_inf.2 ⟨(eZT_ker ι Mod f t.1).2 (Submodule.mem_inf.1 t.2).1,
      (eZT_ker ι Mod _ t.1).2 (Submodule.mem_inf.1 t.2).2⟩⟩
    invFun := fun s => ⟨(tensorSquareZeroIdealEquiv ι Mod V).symm s.1, by
      have h1 := (eZT_ker ι Mod f ((tensorSquareZeroIdealEquiv ι Mod V).symm s.1)).1
      have h2 := (eZT_ker ι Mod (A - c0 • (1 : Module.End S V)) ((tensorSquareZeroIdealEquiv ι Mod V).symm s.1)).1
      rw [LinearEquiv.apply_symm_apply] at h1 h2
      exact Submodule.mem_inf.2 ⟨h1 (Submodule.mem_inf.1 s.2).1, h2 (Submodule.mem_inf.1 s.2).2⟩⟩
    left_inv := fun t => Subtype.ext (LinearEquiv.symm_apply_apply _ _)
    right_inv := fun s => Subtype.ext (LinearEquiv.apply_symm_apply _ _) }
end

section
variable {S R : Type} [CommRing S] [CommRing R] (ι : S →+* R) (Mod : Type) [AddCommGroup Mod] [Module R Mod]
  {g g' : ℕ} {X : AbS S g} {Y : AbS S g'} (d : X.Lie) (d' : Y.Lie)

theorem tau_map {T T' : Type} [CommRing T] [Algebra S T] [CommRing T'] [Algebra S T'] (u : T →ₐ[S] T')
    (I : Ideal T) (I' : Ideal T') (h : I * I = ⊥) (h' : I' * I' = ⊥) (uI : I →ₗ[S] I')
    (hu : ∀ a : I, u a = (uI a : T')) (s : I ⊗[S] d.V) :
    P.map X u (d.τ T I h s) = d.τ T' I' h' (uI.rTensor d.V s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => exact d.nat T T' u I I' h h' a (uI a) v (hu a)
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

def FirstOrderKernelPoints (φ : Hom X Y) (b : End X) (c0 : S) : Type :=
  letI := sqZeroExtAlgebraAlong ι Mod; PtsPlus (TrivSqZeroExt R Mod) (IZ R Mod) φ b (σZ ι Mod (ι c0))

def ptsZEquiv (φ : Hom X Y) (Dφ : d.V →ₗ[S] d'.V) (hφ : Lie.IsDifferentialOf d d' φ Dφ) (b : End X) (Db : d.V →ₗ[S] d.V)
    (hb : Lie.IsDifferentialOf d d (End.h b) Db) (c0 : S) : PlusKer ι Dφ Db c0 Mod ≃ FirstOrderKernelPoints ι Mod φ b c0 :=
  letI := sqZeroExtAlgebraAlong ι Mod
  (plusEquivZ ι Mod Dφ Db c0).trans (ptsPlusEquiv d d' _ (IZ R Mod) (iz_mul_self_eq_bot Mod) φ Dφ hφ b Db hb
    (σZ ι Mod (ι c0)) c0 (σZ_I ι Mod c0))

theorem ptsZEquiv_apply (φ : Hom X Y) (Dφ : d.V →ₗ[S] d'.V) (hφ : Lie.IsDifferentialOf d d' φ Dφ) (b : End X)
    (Db : d.V →ₗ[S] d.V) (hb : Lie.IsDifferentialOf d d (End.h b) Db) (c0 : S) (a : PlusKer ι Dφ Db c0 Mod) :
    letI := sqZeroExtAlgebraAlong ι Mod
    (ptsZEquiv ι Mod d d' φ Dφ hφ b Db hb c0 a).1 = d.τ _ (IZ R Mod) (iz_mul_self_eq_bot Mod) (tensorSquareZeroIdealEquiv ι Mod d.V a.1) := rfl

theorem ptsZEquiv_nat (φ : Hom X Y) (Dφ : d.V →ₗ[S] d'.V) (hφ : Lie.IsDifferentialOf d d' φ Dφ) (b : End X)
    (Db : d.V →ₗ[S] d.V) (hb : Lie.IsDifferentialOf d d (End.h b) Db) (c0 : S) {Mod' : Type} [AddCommGroup Mod']
    [Module R Mod'] (h : Mod →ₗ[R] Mod') (a : PlusKer ι Dφ Db c0 Mod) (a' : PlusKer ι Dφ Db c0 Mod')
    (hab : letI := Module.compHom Mod ι; letI := Module.compHom Mod' ι; a'.1 = (restrictLinearAlong ι h).rTensor d.V a.1) :
    letI := sqZeroExtAlgebraAlong ι Mod; letI := sqZeroExtAlgebraAlong ι Mod'
    (ptsZEquiv ι Mod' d d' φ Dφ hφ b Db hb c0 a').1 = P.map X (mapZ ι Mod h) (ptsZEquiv ι Mod d d' φ Dφ hφ b Db hb c0 a).1 := by
  letI := sqZeroExtAlgebraAlong ι Mod; letI := sqZeroExtAlgebraAlong ι Mod'; letI := Module.compHom Mod ι; letI := Module.compHom Mod' ι
  rw [ptsZEquiv_apply, ptsZEquiv_apply,
    tau_map d (mapZ ι Mod h) _ _ (iz_mul_self_eq_bot Mod) (iz_mul_self_eq_bot Mod') (((eZ ι Mod').symm.toLinearMap ∘ₗ restrictLinearAlong ι h) ∘ₗ (eZ ι Mod).toLinearMap) ?_]
  · congr 1
    rw [hab]
    induction a.1 using TensorProduct.induction_on with
    | zero => simp
    | tmul m v => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  · intro x
    have hx := (mem_sqZeroIdeal_iff (R := R) Mod _).1 x.2
    show map h x.1 = inr (h x.1.snd)
    ext
    · simp [hx]
    · simp
end
end IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open UnitaryShimuraModels UnitaryShimuraModels.AbS
open scoped Classical TensorProduct
noncomputable section
variable [Rank]
namespace IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel
open IwahoriModel.LieDeterminantCokernel IwahoriModel.IwahoriLevelModel₂

attribute [local instance] opMod opMod_central

section
variable {S R : Type} [CommRing S] [CommRing R] (ι : S →+* R) {g g' : ℕ} {X : AbS S g} {Y : AbS S g'}

def NatPts {S R : Type} [CommRing S] [CommRing R] (ι : S →+* R) {g g' : ℕ} {X : AbS S g} {Y : AbS S g'} (φ : Hom X Y) (b : End X) (c0 : S) (N : ℕ) (f : R) : Prop :=
  ∃ Φ : ∀ (Mod : Type) [AddCommGroup Mod] [Module R Mod], FirstOrderKernelPoints ι Mod φ b c0 ≃ (Fin N → Tors f Mod),
    ∀ (Mod Mod' : Type) [AddCommGroup Mod] [Module R Mod] [AddCommGroup Mod'] [Module R Mod']
      (h : Mod →ₗ[R] Mod') (a : FirstOrderKernelPoints ι Mod φ b c0) (a' : FirstOrderKernelPoints ι Mod' φ b c0),
      (letI := sqZeroExtAlgebraAlong ι Mod; letI := sqZeroExtAlgebraAlong ι Mod'; a'.1 = P.map X (mapZ ι Mod h) a.1) →
      Φ Mod' a' = fun i => Tors.map f h (Φ Mod a i)

theorem natPlus_of_pts (d : X.Lie) (d' : Y.Lie) (φ : Hom X Y) (Dφ : d.V →ₗ[S] d'.V) (hφ : Lie.IsDifferentialOf d d' φ Dφ)
    (b : End X) (Db : d.V →ₗ[S] d.V) (hb : Lie.IsDifferentialOf d d (End.h b) Db) (c0 : S) (N : ℕ) (f : R)
    (hn : NatPts ι φ b c0 N f) : NatPlus ι Dφ Db c0 N f := by
  obtain ⟨Φ, hΦ⟩ := hn
  refine ⟨fun Mod _ _ => (ptsZEquiv ι Mod d d' φ Dφ hφ b Db hb c0).trans (Φ Mod), ?_⟩
  intro Mod Mod' _ _ _ _ h a a' hab
  exact hΦ Mod Mod' h _ _ (ptsZEquiv_nat ι Mod d d' φ Dφ hφ b Db hb c0 h a a' hab)
end

def KerCotPts : Prop := ∀ (c : Ctx) (ν : c.Ω → ℝ) (B : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B p')
  (φ : Hom M.u.X M'.u.X) (d : M.u.X.Lie) (d' : M'.u.X.Lie) (Dv : c.D.O →+* Module.End B.O d.V)
  (Dv' : c.D.O →+* Module.End B.O d'.V) (Dφ : d.V →ₗ[B.O] d'.V)
  (e : Module.Basis (Fin c.D.N) B.O (LinearMap.ker (Dv c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d.V))))
  (e' : Module.Basis (Fin c.D.N) B.O (LinearMap.ker (Dv' c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d'.V))))
  (hmap : ∀ x ∈ LinearMap.ker (Dv c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d.V)),
    Dφ x ∈ LinearMap.ker (Dv' c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d'.V)))
  (F : Finset (Fin c.D.N → Kw c.w)),
  IsNormalisedRealValuation c ν → (∀ b, Lie.IsDifferentialOf d d (End.h (M.u.i b)) (Dv b)) → (∀ b, Lie.IsDifferentialOf d' d' (End.h (M'.u.i b)) (Dv' b)) →
  Lie.IsDifferentialOf d d' φ Dφ → IsOrderLinearHom M.u.i M'.u.i φ → HasQuasiInverse φ →
  (∀ y ∈ F, ∀ z, IsIntegralExtensionPoint c M (c.l.col y) z → Hom.app φ _ z = 0) →
  (∀ y ∈ F, ∀ y' ∈ F, IntV (y - y') → y = y') →
  (∀ y, (∀ z, IsIntegralExtensionPoint c M (c.l.col y) z → Hom.app φ _ z = 0) → ∃ y' ∈ F, IntV (y - y')) →
  ∃ x : (Fin c.D.N → Kw c.w) → c.𝒪,
    (∀ y ∈ F, 0 < zv c ν M (c.l.col y) → x y ≠ 0 ∧ ν (x y : c.Ω) = zv c ν M (c.l.col y)) ∧
    NatPts B.inc φ (M.u.i c.D.a) (B.s₀ (c.D.τ c.D.a)) c.D.N
      ((polyWithZeroRoot ((F.filter fun y => 0 < zv c ν M (c.l.col y)).val.map x)).derivative.eval 0)

theorem kerCotPlus_of_pts (kp : KerCotPts) : KerCotPlus := by
  intro c ν B p p' M M' φ d d' Dv Dv' Dφ e e' hmap F hν h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨x, hx, hn⟩ := kp c ν B p p' M M' φ d d' Dv Dv' Dφ e e' hmap F hν h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨x, hx, natPlus_of_pts B.inc d d' φ Dφ h3 (M.u.i c.D.a) (Dv c.D.a) (h1 c.D.a) _ _ _ hn⟩

theorem lieDetKer_of_pts (kp : KerCotPts) : LieDetKer := lieDetKer_of_plus' (kerCotPlus_of_pts kp)
end IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open UnitaryShimuraModels UnitaryShimuraModels.AbS
open scoped Classical TensorProduct
noncomputable section
variable [Rank]
namespace IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel
open IwahoriModel.LieDeterminantCokernel IwahoriModel.IwahoriLevelModel₂ TrivSqZeroExt

attribute [local instance] opMod opMod_central

section
variable {R : Type} [CommRing R] (f : Polynomial R)

abbrev MonoPts (Mod : Type) [AddCommGroup Mod] [Module R Mod] : Type :=
  {m : Mod // Polynomial.aeval (inr m : TrivSqZeroExt R Mod) f = 0}

variable (Mod : Type) [AddCommGroup Mod] [Module R Mod]

theorem aeval_inr_mono (m : Mod) : Polynomial.aeval (inr m : TrivSqZeroExt R Mod) f =
    inl (f.eval 0) + inr (f.derivative.eval 0 • m) := by
  have hsq : (inr m : TrivSqZeroExt R Mod) ^ 2 = 0 := by rw [sq, inr_mul_inr]
  have h := Polynomial.aeval_add_of_sq_eq_zero f (0 : TrivSqZeroExt R Mod) (inr m) hsq
  rw [zero_add] at h
  rw [h, ← map_zero (algebraMap R (TrivSqZeroExt R Mod)), Polynomial.aeval_algebraMap_apply,
    Polynomial.aeval_algebraMap_apply]
  simp only [algebraMap_eq_inl, inl_mul_inr, Polynomial.coe_aeval_eq_eval]

theorem monoPts_iff (h0 : f.eval 0 = 0) (m : Mod) :
    Polynomial.aeval (inr m : TrivSqZeroExt R Mod) f = 0 ↔ f.derivative.eval 0 • m = 0 := by
  rw [aeval_inr_mono, h0, inl_zero, zero_add]
  constructor
  · intro h; simpa using congrArg snd h
  · intro h; rw [h, inr_zero]

def MonoPts.map {Mod' : Type} [AddCommGroup Mod'] [Module R Mod'] (h : Mod →ₗ[R] Mod') (m : MonoPts f Mod) :
    MonoPts f Mod' :=
  ⟨h m.1, by
    have := Polynomial.aeval_algHom_apply (TrivSqZeroExt.map h) (inr m.1 : TrivSqZeroExt R Mod) f
    rw [map_inr] at this
    rw [this, m.2, map_zero]⟩

def monoEquiv (h0 : f.eval 0 = 0) : MonoPts f Mod ≃ Tors (f.derivative.eval 0) Mod :=
  Equiv.subtypeEquivRight (monoPts_iff f Mod h0)

theorem monoEquiv_nat (h0 : f.eval 0 = 0) {Mod' : Type} [AddCommGroup Mod'] [Module R Mod'] (h : Mod →ₗ[R] Mod')
    (m : MonoPts f Mod) : monoEquiv f Mod' h0 (MonoPts.map f Mod h m) = Tors.map _ h (monoEquiv f Mod h0 m) := rfl
end

section
variable {S R : Type} [CommRing S] [CommRing R] (ι : S →+* R) {g g' : ℕ} {X : AbS S g} {Y : AbS S g'}

def NatMono (φ : Hom X Y) (b : End X) (c0 : S) (N : ℕ) (f : Polynomial R) : Prop :=
  ∃ Φ : ∀ (Mod : Type) [AddCommGroup Mod] [Module R Mod], FirstOrderKernelPoints ι Mod φ b c0 ≃ (Fin N → MonoPts f Mod),
    ∀ (Mod Mod' : Type) [AddCommGroup Mod] [Module R Mod] [AddCommGroup Mod'] [Module R Mod']
      (h : Mod →ₗ[R] Mod') (a : FirstOrderKernelPoints ι Mod φ b c0) (a' : FirstOrderKernelPoints ι Mod' φ b c0),
      (letI := sqZeroExtAlgebraAlong ι Mod; letI := sqZeroExtAlgebraAlong ι Mod'; a'.1 = P.map X (mapZ ι Mod h) a.1) →
      Φ Mod' a' = fun i => MonoPts.map f Mod h (Φ Mod a i)

theorem natPts_of_mono (φ : Hom X Y) (b : End X) (c0 : S) (N : ℕ) (f : Polynomial R) (h0 : f.eval 0 = 0)
    (hn : NatMono ι φ b c0 N f) : NatPts ι φ b c0 N (f.derivative.eval 0) := by
  obtain ⟨Φ, hΦ⟩ := hn
  refine ⟨fun Mod _ _ => (Φ Mod).trans (Equiv.arrowCongr (Equiv.refl _) (monoEquiv f Mod h0)), ?_⟩
  intro Mod Mod' _ _ _ _ h a a' hab
  funext i
  simp only [Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, Equiv.refl_symm,
    id_eq, hΦ Mod Mod' h a a' hab]
  rfl
end

def KerMonoPts : Prop := ∀ (c : Ctx) (ν : c.Ω → ℝ) (B : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B p')
  (φ : Hom M.u.X M'.u.X) (d : M.u.X.Lie) (d' : M'.u.X.Lie) (Dv : c.D.O →+* Module.End B.O d.V)
  (Dv' : c.D.O →+* Module.End B.O d'.V) (Dφ : d.V →ₗ[B.O] d'.V)
  (e : Module.Basis (Fin c.D.N) B.O (LinearMap.ker (Dv c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d.V))))
  (e' : Module.Basis (Fin c.D.N) B.O (LinearMap.ker (Dv' c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d'.V))))
  (hmap : ∀ x ∈ LinearMap.ker (Dv c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d.V)),
    Dφ x ∈ LinearMap.ker (Dv' c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d'.V)))
  (F : Finset (Fin c.D.N → Kw c.w)),
  IsNormalisedRealValuation c ν → (∀ b, Lie.IsDifferentialOf d d (End.h (M.u.i b)) (Dv b)) → (∀ b, Lie.IsDifferentialOf d' d' (End.h (M'.u.i b)) (Dv' b)) →
  Lie.IsDifferentialOf d d' φ Dφ → IsOrderLinearHom M.u.i M'.u.i φ → HasQuasiInverse φ →
  (∀ y ∈ F, ∀ z, IsIntegralExtensionPoint c M (c.l.col y) z → Hom.app φ _ z = 0) →
  (∀ y ∈ F, ∀ y' ∈ F, IntV (y - y') → y = y') →
  (∀ y, (∀ z, IsIntegralExtensionPoint c M (c.l.col y) z → Hom.app φ _ z = 0) → ∃ y' ∈ F, IntV (y - y')) →
  ∃ x : (Fin c.D.N → Kw c.w) → c.𝒪,
    (∀ y ∈ F, 0 < zv c ν M (c.l.col y) → x y ≠ 0 ∧ ν (x y : c.Ω) = zv c ν M (c.l.col y)) ∧
    NatMono B.inc φ (M.u.i c.D.a) (B.s₀ (c.D.τ c.D.a)) c.D.N
      (polyWithZeroRoot ((F.filter fun y => 0 < zv c ν M (c.l.col y)).val.map x))

theorem kerCotPts_of_mono (km : KerMonoPts) : KerCotPts := by
  intro c ν B p p' M M' φ d d' Dv Dv' Dφ e e' hmap F hν h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨x, hx, hn⟩ := km c ν B p p' M M' φ d d' Dv Dv' Dφ e e' hmap F hν h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨x, hx, natPts_of_mono B.inc φ _ _ _ _ (polyWithZeroRoot_eval_zero _) hn⟩

theorem lieDetKer_of_mono (km : KerMonoPts) : LieDetKer := lieDetKer_of_pts (kerCotPts_of_mono km)
end IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open UnitaryShimuraModels UnitaryShimuraModels.AbS
open scoped Classical TensorProduct
noncomputable section
variable [Rank]
namespace IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel
open IwahoriModel.LieDeterminantCokernel IwahoriModel.IwahoriLevelModel₂ TrivSqZeroExt

attribute [local instance] opMod opMod_central

section
variable {R : Type} [CommRing R] (f : Polynomial R)

abbrev SpecPts (Mod : Type) [AddCommGroup Mod] [Module R Mod] : Type :=
  {u : AdjoinRoot f →ₐ[R] TrivSqZeroExt R Mod // (u (AdjoinRoot.root f)).fst = 0}

variable (Mod : Type) [AddCommGroup Mod] [Module R Mod]

def SpecPts.map {Mod' : Type} [AddCommGroup Mod'] [Module R Mod'] (h : Mod →ₗ[R] Mod') (u : SpecPts f Mod) :
    SpecPts f Mod' :=
  ⟨(TrivSqZeroExt.map h).comp u.1, by simpa using u.2⟩

theorem specPts_eq (u : SpecPts f Mod) : u.1 (AdjoinRoot.root f) = inr (u.1 (AdjoinRoot.root f)).snd :=
  TrivSqZeroExt.ext u.2 rfl

def specEquiv : SpecPts f Mod ≃ MonoPts f Mod where
  toFun u := ⟨(u.1 (AdjoinRoot.root f)).snd, by
    rw [← specPts_eq]; exact AdjoinRoot.aeval_algHom_eq_zero f u.1⟩
  invFun m := ⟨AdjoinRoot.liftAlgHom f (Algebra.ofId R _) (inr m.1)
    (by
      convert m.2 using 1
      rfl), by rw [AdjoinRoot.liftAlgHom_root]; rfl⟩
  left_inv u := Subtype.ext (AdjoinRoot.algHom_ext (by rw [AdjoinRoot.liftAlgHom_root]; exact (specPts_eq f Mod u).symm))
  right_inv m := Subtype.ext (by simp only [AdjoinRoot.liftAlgHom_root]; rfl)

theorem specEquiv_nat {Mod' : Type} [AddCommGroup Mod'] [Module R Mod'] (h : Mod →ₗ[R] Mod') (u : SpecPts f Mod) :
    specEquiv f Mod' (SpecPts.map f Mod h u) = MonoPts.map f Mod h (specEquiv f Mod u) :=
  Subtype.ext (by simp [specEquiv, SpecPts.map, MonoPts.map])
end

section
variable {S R : Type} [CommRing S] [CommRing R] (ι : S →+* R) {g g' : ℕ} {X : AbS S g} {Y : AbS S g'}

def NatSpec (φ : Hom X Y) (b : End X) (c0 : S) (N : ℕ) (f : Polynomial R) : Prop :=
  ∃ Φ : ∀ (Mod : Type) [AddCommGroup Mod] [Module R Mod], FirstOrderKernelPoints ι Mod φ b c0 ≃ (Fin N → SpecPts f Mod),
    ∀ (Mod Mod' : Type) [AddCommGroup Mod] [Module R Mod] [AddCommGroup Mod'] [Module R Mod']
      (h : Mod →ₗ[R] Mod') (a : FirstOrderKernelPoints ι Mod φ b c0) (a' : FirstOrderKernelPoints ι Mod' φ b c0),
      (letI := sqZeroExtAlgebraAlong ι Mod; letI := sqZeroExtAlgebraAlong ι Mod'; a'.1 = P.map X (mapZ ι Mod h) a.1) →
      Φ Mod' a' = fun i => SpecPts.map f Mod h (Φ Mod a i)

theorem natMono_of_spec (φ : Hom X Y) (b : End X) (c0 : S) (N : ℕ) (f : Polynomial R)
    (hn : NatSpec ι φ b c0 N f) : NatMono ι φ b c0 N f := by
  obtain ⟨Φ, hΦ⟩ := hn
  refine ⟨fun Mod _ _ => (Φ Mod).trans (Equiv.arrowCongr (Equiv.refl _) (specEquiv f Mod)), ?_⟩
  intro Mod Mod' _ _ _ _ h a a' hab
  funext i
  simp only [Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, Equiv.refl_symm,
    id_eq, hΦ Mod Mod' h a a' hab]
  exact specEquiv_nat f Mod h _
end

def KerSpecPts : Prop := ∀ (c : Ctx) (ν : c.Ω → ℝ) (B : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B p')
  (φ : Hom M.u.X M'.u.X) (d : M.u.X.Lie) (d' : M'.u.X.Lie) (Dv : c.D.O →+* Module.End B.O d.V)
  (Dv' : c.D.O →+* Module.End B.O d'.V) (Dφ : d.V →ₗ[B.O] d'.V)
  (e : Module.Basis (Fin c.D.N) B.O (LinearMap.ker (Dv c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d.V))))
  (e' : Module.Basis (Fin c.D.N) B.O (LinearMap.ker (Dv' c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d'.V))))
  (hmap : ∀ x ∈ LinearMap.ker (Dv c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d.V)),
    Dφ x ∈ LinearMap.ker (Dv' c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d'.V)))
  (F : Finset (Fin c.D.N → Kw c.w)),
  IsNormalisedRealValuation c ν → (∀ b, Lie.IsDifferentialOf d d (End.h (M.u.i b)) (Dv b)) → (∀ b, Lie.IsDifferentialOf d' d' (End.h (M'.u.i b)) (Dv' b)) →
  Lie.IsDifferentialOf d d' φ Dφ → IsOrderLinearHom M.u.i M'.u.i φ → HasQuasiInverse φ →
  (∀ y ∈ F, ∀ z, IsIntegralExtensionPoint c M (c.l.col y) z → Hom.app φ _ z = 0) →
  (∀ y ∈ F, ∀ y' ∈ F, IntV (y - y') → y = y') →
  (∀ y, (∀ z, IsIntegralExtensionPoint c M (c.l.col y) z → Hom.app φ _ z = 0) → ∃ y' ∈ F, IntV (y - y')) →
  ∃ x : (Fin c.D.N → Kw c.w) → c.𝒪,
    (∀ y ∈ F, 0 < zv c ν M (c.l.col y) → x y ≠ 0 ∧ ν (x y : c.Ω) = zv c ν M (c.l.col y)) ∧
    NatSpec B.inc φ (M.u.i c.D.a) (B.s₀ (c.D.τ c.D.a)) c.D.N
      (polyWithZeroRoot ((F.filter fun y => 0 < zv c ν M (c.l.col y)).val.map x))

theorem kerMonoPts_of_spec (ks : KerSpecPts) : KerMonoPts := by
  intro c ν B p p' M M' φ d d' Dv Dv' Dφ e e' hmap F hν h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨x, hx, hn⟩ := ks c ν B p p' M M' φ d d' Dv Dv' Dφ e e' hmap F hν h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨x, hx, natMono_of_spec B.inc φ _ _ _ _ hn⟩

theorem lieDetKer_of_spec (ks : KerSpecPts) : LieDetKer := lieDetKer_of_mono (kerMonoPts_of_spec ks)
end IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
noncomputable section
variable [Rank]
namespace IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel
open TrivSqZeroExt IwahoriModel.LieDeterminantCokernel

attribute [local instance] opMod opMod_central

section
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

theorem cotPow_le (M : Ideal A) (x : A) (Q : Ideal A) (hM : M ≤ Ideal.span {x} ⊔ Q) (j : ℕ) :
    M ^ j ≤ Ideal.span {x ^ j} ⊔ Q := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc M ^ (j + 1) = M ^ j * M := pow_succ _ _
      _ ≤ (Ideal.span {x ^ j} ⊔ Q) * (Ideal.span {x} ⊔ Q) := Ideal.mul_mono ih hM
      _ ≤ Ideal.span {x ^ (j + 1)} ⊔ Q := by
        rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton, ← pow_succ]
        have h1 : Ideal.span {x ^ j} * Q ≤ Q := Ideal.mul_le_right
        have h2 : Q * Ideal.span {x} ≤ Q := Ideal.mul_le_left
        have h3 : Q * Q ≤ Q := Ideal.mul_le_left
        exact sup_le (sup_le le_sup_left (h1.trans le_sup_right)) (sup_le (h2.trans le_sup_right) (h3.trans le_sup_right))

theorem cot_of_sq (M : Ideal A) (x : A) (Q : Ideal A) (k : ℕ) (hM : M ≤ Ideal.span {x} ⊔ Q ⊔ M ^ 2)
    (hk : M ^ k ≤ Q) : M ≤ Ideal.span {x} ⊔ Q := by
  have step : ∀ j : ℕ, M ≤ Ideal.span {x} ⊔ Q ⊔ M ^ (j + 2) := by
    intro j
    induction j with
    | zero => exact hM
    | succ j ih =>
      refine ih.trans (sup_le le_sup_left ?_)
      calc M ^ (j + 2) = M ^ (j + 1) * M := pow_succ _ _
        _ ≤ M ^ (j + 1) * (Ideal.span {x} ⊔ Q ⊔ M ^ 2) := Ideal.mul_mono_right hM
        _ ≤ Ideal.span {x} ⊔ Q ⊔ M ^ (j + 1 + 2) := by
          rw [Ideal.mul_sup, Ideal.mul_sup, ← pow_add]
          have h1 : M ^ (j + 1) * Ideal.span {x} ≤ Ideal.span {x} := Ideal.mul_le_right
          have h2 : M ^ (j + 1) * Q ≤ Q := Ideal.mul_le_right
          exact sup_le (sup_le (h1.trans (le_sup_of_le_left le_sup_left))
            (h2.trans (le_sup_of_le_left le_sup_right))) le_sup_right
  refine (step k).trans (sup_le le_rfl ((Ideal.pow_le_pow_right (by omega)).trans (hk.trans le_sup_right)))

theorem adjoin_eq_top_of_cot [IsLocalRing R] [Module.Finite R A] (M : Ideal A) (x : A) (hx : x ∈ M) (k : ℕ)
    (hA : ∀ a : A, ∃ r : R, a - algebraMap R A r ∈ M)
    (hM : M ≤ Ideal.span {x} ⊔ (IsLocalRing.maximalIdeal R).map (algebraMap R A))
    (hk : M ^ k ≤ (IsLocalRing.maximalIdeal R).map (algebraMap R A)) :
    Algebra.adjoin R {x} = ⊤ := by
  rw [← Algebra.toSubmodule_eq_top, ← top_le_iff]
  obtain ⟨B, hB⟩ : ∃ B, B = Subalgebra.toSubmodule (Algebra.adjoin R {x}) := ⟨_, rfl⟩
  rw [← hB]
  have hxB : ∀ (r : R) (j : ℕ), algebraMap R A r * x ^ j ∈ B := fun r j => by
    rw [hB, Subalgebra.mem_toSubmodule]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ r)
      (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton R x) j)
  generalize hQ : (IsLocalRing.maximalIdeal R).map (algebraMap R A) = Q at hM hk
  have step : ∀ j : ℕ, ∀ a : A, a ∈ B ⊔ Q.restrictScalars R ⊔ (M ^ j).restrictScalars R := by
    intro j
    induction j with
    | zero => intro a; exact Submodule.mem_sup_right (by simp)
    | succ j ih =>
      intro a
      obtain ⟨b, hb, q, hq, rfl⟩ := Submodule.mem_sup.1 (ih a)
      have hq' : q ∈ Ideal.span {x ^ j} ⊔ Q := cotPow_le M x Q hM j hq
      obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.1 hq'
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hs
      obtain ⟨r, hr⟩ := hA c
      have hm : (c - algebraMap R A r) * x ^ j ∈ M ^ (j + 1) := by
        rw [pow_succ, mul_comm (c - _)]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hx j) hr
      obtain ⟨b1, hb1, b2, hb2, rfl⟩ := Submodule.mem_sup.1 hb
      have e : b1 + b2 + (c * x ^ j + t) =
          (b1 + algebraMap R A r * x ^ j) + (b2 + t) + (c - algebraMap R A r) * x ^ j := by ring
      rw [e]
      exact Submodule.add_mem_sup (Submodule.add_mem_sup (B.add_mem hb1 (hxB r j))
        ((Q.restrictScalars R).add_mem hb2 ht)) hm
  have htop : (⊤ : Submodule R A) ≤ B ⊔ (IsLocalRing.maximalIdeal R) • ⊤ := by
    intro a _
    rw [Ideal.smul_top_eq_map, hQ]
    exact (sup_le le_rfl (fun y hy => Submodule.mem_sup_right (hk hy)) : B ⊔ Q.restrictScalars R ⊔ (M ^ k).restrictScalars R ≤
      B ⊔ Q.restrictScalars R) (step k a)
  exact Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (IsLocalRing.maximalIdeal_le_jacobson ⊥) htop

theorem lift_surj (f : Polynomial R) (x : A) (hx : Polynomial.aeval x f = 0) (hadj : Algebra.adjoin R {x} = ⊤) :
    Function.Surjective (AdjoinRoot.liftAlgHom f (Algebra.ofId R A) x hx) := by
  intro a
  have h : Algebra.adjoin R {x} ≤ (AdjoinRoot.liftAlgHom f (Algebra.ofId R A) x hx).range :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 ⟨AdjoinRoot.root f, AdjoinRoot.liftAlgHom_root _ _ _ _⟩)
  rw [hadj] at h
  exact (AlgHom.mem_range _).1 (h Algebra.mem_top)

theorem lift_bij [Nontrivial R] [Module.Free R A] [Module.Finite R A] (f : Polynomial R) (hf : f.Monic) (x : A)
    (hx : Polynomial.aeval x f = 0) (hadj : Algebra.adjoin R {x} = ⊤) (hrk : Module.finrank R A = f.natDegree) :
    Function.Bijective (AdjoinRoot.liftAlgHom f (Algebra.ofId R A) x hx) := by
  refine ⟨?_, lift_surj f x hx hadj⟩
  let pb := AdjoinRoot.powerBasis' hf
  let bA := Module.Free.chooseBasis R A
  have hc : Fintype.card (Module.Free.ChooseBasisIndex R A) = Fintype.card (Fin pb.dim) := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, hrk, Fintype.card_fin]; rfl
  let e : A ≃ₗ[R] AdjoinRoot f := bA.equiv pb.basis (Fintype.equivOfCardEq hc)
  let g : AdjoinRoot f →ₗ[R] AdjoinRoot f := e.toLinearMap ∘ₗ (AdjoinRoot.liftAlgHom f (Algebra.ofId R A) x hx).toLinearMap
  have hg : Function.Surjective g := e.surjective.comp (lift_surj f x hx hadj)
  have : Module.Finite R (AdjoinRoot f) := pb.finite
  have hi := OrzechProperty.injective_of_surjective_endomorphism g hg
  intro a b hab
  exact hi (by simp only [g, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hab])

def rootEquiv [Nontrivial R] [Module.Free R A] [Module.Finite R A] (f : Polynomial R) (hf : f.Monic) (x : A)
    (hx : Polynomial.aeval x f = 0) (hadj : Algebra.adjoin R {x} = ⊤) (hrk : Module.finrank R A = f.natDegree) :
    AdjoinRoot f ≃ₐ[R] A :=
  AlgEquiv.ofBijective _ (lift_bij f hf x hx hadj hrk)

def specPtsOf (f : Polynomial R) (e : AdjoinRoot f ≃ₐ[R] A) (Mod : Type) [AddCommGroup Mod] [Module R Mod] :
    {u : A →ₐ[R] TrivSqZeroExt R Mod // (u (e (AdjoinRoot.root f))).fst = 0} ≃ SpecPts f Mod where
  toFun u := ⟨u.1.comp e.toAlgHom, u.2⟩
  invFun v := ⟨v.1.comp e.symm.toAlgHom, by simpa using v.2⟩
  left_inv u := Subtype.ext (AlgHom.ext fun a => by simp)
  right_inv v := Subtype.ext (AlgHom.ext fun a => by simp)

theorem aeval_charpoly_lmul [Module.Free R A] [Module.Finite R A] (x : A) :
    Polynomial.aeval x (LinearMap.charpoly (Algebra.lmul R A x)) = 0 := by
  have h := LinearMap.aeval_self_charpoly (Algebra.lmul R A x)
  have h2 : Polynomial.aeval (Algebra.lmul R A x) (LinearMap.charpoly (Algebra.lmul R A x)) =
      Algebra.lmul R A (Polynomial.aeval x (LinearMap.charpoly (Algebra.lmul R A x))) :=
    Polynomial.aeval_algHom_apply (Algebra.lmul R A) x _
  rw [h2] at h
  simpa using congrArg (fun T : Module.End R A => T 1) h

def connEquiv [IsLocalRing R] [Module.Free R A] [Module.Finite R A] (M : Ideal A) (x : A) (hx : x ∈ M) (k : ℕ)
    (hA : ∀ a : A, ∃ r : R, a - algebraMap R A r ∈ M)
    (hM : M ≤ Ideal.span {x} ⊔ (IsLocalRing.maximalIdeal R).map (algebraMap R A) ⊔ M ^ 2)
    (hk : M ^ k ≤ (IsLocalRing.maximalIdeal R).map (algebraMap R A)) :
    AdjoinRoot (LinearMap.charpoly (Algebra.lmul R A x)) ≃ₐ[R] A :=
  rootEquiv _ (LinearMap.charpoly_monic _) x (aeval_charpoly_lmul x)
    (adjoin_eq_top_of_cot M x hx k hA (cot_of_sq M x _ k hM hk) hk) (LinearMap.charpoly_natDegree _).symm

theorem connEquiv_root [IsLocalRing R] [Module.Free R A] [Module.Finite R A] (M : Ideal A) (x : A) (hx : x ∈ M)
    (k : ℕ) (hA : ∀ a : A, ∃ r : R, a - algebraMap R A r ∈ M)
    (hM : M ≤ Ideal.span {x} ⊔ (IsLocalRing.maximalIdeal R).map (algebraMap R A) ⊔ M ^ 2)
    (hk : M ^ k ≤ (IsLocalRing.maximalIdeal R).map (algebraMap R A)) :
    connEquiv M x hx k hA hM hk (AdjoinRoot.root _) = x := by
  simp only [connEquiv, rootEquiv, AlgEquiv.ofBijective_apply]
  exact AdjoinRoot.liftAlgHom_root _ _ _ _
end

theorem eq_polyWithZeroRoot {R : Type} [CommRing R] [IsDomain R] (f : Polynomial R) (hf : f.Monic) (s : Multiset R)
    (hnd : s.Nodup) (h0s : (0 : R) ∉ s) (hdeg : f.natDegree = Multiset.card s + 1) (h0 : f.eval 0 = 0)
    (hs : ∀ a ∈ s, f.eval a = 0) : f = polyWithZeroRoot s := by
  have hnd' : ((0 : R) ::ₘ s).Nodup := Multiset.nodup_cons.2 ⟨h0s, hnd⟩
  have hle : (0 : R) ::ₘ s ≤ f.roots := by
    refine (Multiset.le_iff_subset hnd').2 fun a ha => ?_
    rw [Polynomial.mem_roots hf.ne_zero, Polynomial.IsRoot.def]
    rcases Multiset.mem_cons.1 ha with rfl | ha
    · exact h0
    · exact hs a ha
  have hr : f.roots = (0 : R) ::ₘ s := (Multiset.eq_of_le_of_card_le hle (by
    rw [Multiset.card_cons, ← hdeg]; exact Polynomial.card_roots' f)).symm
  have hc : Multiset.card f.roots = f.natDegree := by rw [hr, Multiset.card_cons, hdeg]
  rw [polyWithZeroRoot, ← hr]
  exact (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf hc).symm
end IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel
end
end
