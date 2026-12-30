import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.WildTensorModule

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Near.Second

open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Matrix Finset MulOpposite
open Grand.Lift (Carrier vec)
open Model (mulVec_ext)

variable {K L R V V' V'' α β : Type} [OpField K] [OpField L] [Ring R] [BigLength R] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup V'] [Module Kᵐᵒᵖ V'] [AddCommGroup V'']
  [Module Kᵐᵒᵖ V''] [Fintype α] [Fintype β]

variable (K V) in
structure Frame where
  α : Type
  [fin : Fintype α]
  ι : V →ₗ[Kᵐᵒᵖ] α → K
  back : (α → K) →ₗ[Kᵐᵒᵖ] V
  back_ι (v) : back (ι v) = v

namespace Frame

attribute [instance] fin
attribute [simp] back_ι

variable (A : Frame K V) (B : Frame K V') (C : Frame K V'') (Θ : K →+* L) (u : V →ₗ[Kᵐᵒᵖ] V') (w : V' →ₗ[Kᵐᵒᵖ] V'')

def mat : (V →ₗ[Kᵐᵒᵖ] V') →+ Matrix B.α A.α K := .mk' (fun u => (Model.exists_lin (B.ι ∘ₗ u ∘ₗ A.back)).choose) fun _ _ =>
  mulVec_ext fun _ => by rw [add_mulVec, (Model.exists_lin _).choose_spec, (Model.exists_lin _).choose_spec, (Model.exists_lin _).choose_spec]; simp

@[simp] theorem mat_apply (ξ) : A.mat B u *ᵥ ξ = B.ι (u (A.back ξ)) := (Model.exists_lin (B.ι ∘ₗ u ∘ₗ A.back)).choose_spec ξ

attribute [irreducible] mat

def copy : (V →ₗ[Kᵐᵒᵖ] V') →+ Matrix B.α A.α L := Θ.toAddMonoidHom.mapMatrix.comp (A.mat B)

theorem copy_eq : A.copy B Θ u = (A.mat B u).map Θ := rfl

@[simp] theorem copy_mul : B.copy C Θ w * A.copy B Θ u = A.copy C Θ (w ∘ₗ u) :=
  (Matrix.map_mul (f := Θ)).symm.trans (congrArg (Matrix.map · Θ) (mulVec_ext (by simp [← mulVec_mulVec])))

theorem rk_copy : Mx.rk (A.copy B Θ u) = Rk.real u.range ⊥ := by
  rw [copy_eq, Mx.rk_map (φ := Θ) (RamanujanBound.norm_ringHom Θ), Mx.rk, Gauge.real, Gauge.real, ← Rk.map_eq (Function.LeftInverse.injective B.back_ι), Submodule.map_bot,
    ← LinearMap.range_comp, ← LinearMap.range_comp_of_range_eq_top (B.ι ∘ₗ u) (LinearMap.range_eq_top.2 (Function.LeftInverse.surjective A.back_ι)), Mx.img]
  congr 3; exact LinearMap.ext (A.mat_apply B u)

variable {W : α → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module Kᵐᵒᵖ (W i)] {W' : β → Type} [∀ i, AddCommGroup (W' i)] [∀ i, Module Kᵐᵒᵖ (W' i)]

abbrev pi (A : ∀ i, Frame K (W i)) : Frame K (∀ i, W i) :=
  ⟨Σ i, (A i).α, .pi fun p => LinearMap.proj (φ := fun _ => K) p.2 ∘ₗ (A p.1).ι ∘ₗ .proj p.1, .pi fun i => (A i).back ∘ₗ .funLeft Kᵐᵒᵖ K (⟨i, ·⟩), fun v => funext fun i => (A i).back_ι (v i)⟩

theorem mat_pi (A : ∀ i, Frame K (W i)) (B : ∀ j, Frame K (W' j)) {U} (u : ∀ j i, W i →ₗ[Kᵐᵒᵖ] W' j) (e : ∀ v j, (U : _ →ₗ[Kᵐᵒᵖ] ∀ j, W' j) v j = ∑ i, u j i (v i)) :
    (pi A).mat (pi B) U = .of fun p q => (A q.1).mat (B p.1) (u p.1 q.1) p.2 q.2 := mulVec_ext fun ξ => funext fun p => by
  rw [mat_apply]
  refine (congrArg ((B p.1).ι · p.2) (e ..)).trans (.trans ?_ (Fintype.sum_sigma _).symm)
  rw [map_sum, Finset.sum_apply]
  exact sum_congr rfl fun i _ => (congrFun ((A i).mat_apply (B p.1) (u p.1 i) fun q => ξ ⟨i, q⟩) p.2).symm

theorem copy_piMap [DecidableEq α] {W' : α → Type} [∀ i, AddCommGroup (W' i)] [∀ i, Module Kᵐᵒᵖ (W' i)] (A : ∀ i, Frame K (W i)) (B : ∀ j, Frame K (W' j))
    (u : ∀ i, W i →ₗ[Kᵐᵒᵖ] W' i) : (pi A).copy (pi B) Θ (.piMap u) = blockDiagonal' fun i => (A i).copy (B i) Θ (u i) := by
  refine .trans (congrArg (Matrix.map · Θ) (mulVec_ext fun ξ => funext fun p => ?_)) (blockDiagonal'_map (fun i => (A i).mat (B i) (u i)) Θ (map_zero Θ))
  rw [mat_apply]
  refine (congrFun ((A p.1).mat_apply (B p.1) (u p.1) fun q => ξ ⟨p.1, q⟩) p.2).symm.trans (.symm ?_)
  exact (Fintype.sum_sigma _).trans ((Fintype.sum_eq_single p.1 fun i e => by simp [blockDiagonal'_apply, e.symm]).trans (by simp [-mat_apply, blockDiagonal'_apply]; rfl))

theorem mat_vec (M : Carrier L R) (x : Matrix β α L) (ξ v) : Copy.mat M.φ x (vec M.φ ξ v) = vec M.φ (x *ᵥ ξ) v := by ext; simp [Copy.mat_apply, mulVec, dotProduct]

theorem copy_ι (v) : A.copy B Θ u *ᵥ (Θ ∘ A.ι v) = Θ ∘ B.ι (u v) := funext fun i => (Θ.map_mulVec (A.mat B u) ..).symm.trans (by simp)

def toWild (M : Carrier L R) : WildTensorProduct V (M.φ.comp Θ) →ₗ[R] A.α → M.V :=
  WildTensorProduct.lift (.mk' (fun v => vec M.φ (Θ ∘ A.ι v)) fun _ _ => by ext; simp) fun _ _ _ => by ext; simp

theorem toWild_map (M : Carrier L R) (x) : B.toWild Θ M (WildTensorProduct.map _ u x) = Copy.mat M.φ (A.copy B Θ u) (A.toWild Θ M x) :=
  WildTensorProduct.induction x (by simp [toWild, mat_vec, copy_ι]) (by simp +contextual)

open Classical in
def wildEquiv (M : Carrier L R) {e} (h : e = A.copy A Θ .id) : WildTensorProduct V (M.φ.comp Θ) ≃ₗ[R] (Copy.mat M.φ e).range :=
  .ofLinearMap ((A.toWild Θ M).codRestrict _ fun x => ⟨A.toWild Θ M x, by rw [h, ← toWild_map, show WildTensorProduct.map _ .id = .id by ext; simp]; rfl⟩)
    (WildTensorProduct.sum _ (fun j => A.back (Pi.single j 1)) ∘ₗ Submodule.subtype _) (LinearMap.ext fun ⟨y, w, k⟩ => Subtype.ext <| by
      refine .trans (b := Copy.mat M.φ e y) (funext fun i => ?_) (by simp [← k, h])
      simp [WildTensorProduct.sum_apply, toWild, Copy.mat_apply, h, copy_eq, show ∀ j, A.mat A .id i j = A.ι (A.back (Pi.single j 1)) i from fun j =>
        congrFun ((mulVec_single_one _ j).symm.trans (A.mat_apply A .id _)) i])
    (WildTensorProduct.ext fun a v => (congrArg (WildTensorProduct.sum (M.φ.comp Θ) fun j => A.back (Pi.single j 1)) (show A.toWild Θ M (WildTensorProduct.tm _ a v) = vec M.φ (Θ ∘ A.ι a) v by simp [toWild])).trans
      ((WildTensorProduct.sum_vec (φ := M.φ.comp Θ) _ (A.ι a) v).trans (by
      rw [WildTensorProduct.comb_apply]; simp only [← map_smul, ← map_sum, ← Pi.single_smul', op_smul_eq_mul, one_mul, univ_sum_single, back_ι]; rfl)))

end Frame

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {M N : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} (A : ∀ a, Frame K (M.obj a)) (A' : ∀ a, Frame K (N.obj a)) (Θ : K →+* L)

abbrev rowsOf : Copy.Rows L 𝒜 := ⟨(A · |>.α), fun a b x => (A a).copy (A b) Θ (M.act a b x).hom, fun _ _ => by simp,
  fun m _ => by rw [Frame.copy_mul, ← M.act_comp m]; rfl⟩

@[simps] def homOf (f : M ⟶ N) : (rowsOf A Θ).Hom (rowsOf A' Θ) := ⟨fun a => (A a).copy (A' a) Θ (f.app a).hom,
  fun _ => by simp only [Frame.copy_mul, ← ModuleCat.hom_comp, f.comm], by simp [Copy.Rows.one]⟩

theorem homOf_id : Copy.Rows.Hom.id (rowsOf A Θ) = homOf A A Θ (𝟙 M) := Copy.Rows.Hom.ext (funext fun a => congrArg ((A a).copy (A a) Θ) (congrArg ModuleCat.Hom.hom (M.act_one a)))

def wildIso (V : Carrier L R) : M.map (WildTensorProduct.functor (V.φ.comp Θ)) ≅ (rowsOf A Θ).wild V :=
  let e (a) := ((A a).wildEquiv Θ V (e := (rowsOf A Θ).one a) (by simp [Copy.Rows.one])).toModuleIso
  GrMod.isoMk e (GrMod.homMk (E := M.map (WildTensorProduct.functor (V.φ.comp Θ))) (F := (rowsOf A Θ).wild V) (e · |>.hom) fun a b x m => ModuleCat.hom_ext <| LinearMap.ext fun v =>
    Subtype.ext (((A a).toWild_map (A b) Θ (M.act a b x).hom V v).trans (Copy.Rows.val_act (E := rowsOf A Θ) (M := V) m ((e a).hom v)).symm)).comm

theorem wildIso_natural (V : Carrier L R) (f : M ⟶ N) : (GrMod.mapCoefficientsFunctor 𝒜 (WildTensorProduct.functor (V.φ.comp Θ))).map f ≫ (wildIso A' Θ V).hom = (wildIso A Θ V).hom ≫ (homOf A A' Θ f).wild V :=
  Copy.Rows.hom_ext fun a x => (A a).toWild_map (A' a) Θ (f.app a).hom V x

theorem splits_rowsOf [∀ a, IsLat K (M.obj a)] {a} (h : Function.Exact (Model.koszul 𝔸 M a) (Model.koszul 𝔸 M a)) : (rowsOf A Θ).Splits 𝔸 a := by
  obtain ⟨q, e⟩ := Grand.Lift.exists_quasi (Model.koszul 𝔸 M a)
  obtain ⟨k, sum⟩ : ∃ k : Module.End Kᵐᵒᵖ _, ∀ v, Model.koszul 𝔸 M a (q v) + k (Model.koszul 𝔸 M a v) = v := ⟨q - Model.koszul 𝔸 M a ∘ₗ q ∘ₗ q, fun v => by
    obtain ⟨w, k⟩ := (h (v - q (Model.koszul 𝔸 M a v))).1 (by rw [map_sub, e, sub_self])
    have := e w
    rw [k, map_sub, map_sub, sub_eq_sub_iff_add_eq_add] at this
    exact (add_sub ..).trans (sub_eq_of_eq_add this)⟩
  let part (f : Module.End Kᵐᵒᵖ (∀ T, M.obj (a T))) (T U) := (A (a U)).copy (A (a T)) Θ (.proj (φ := fun T => M.obj (a T)) T ∘ₗ f ∘ₗ .single _ (fun T => M.obj (a T)) U)
  refine ⟨part q, part k, fun T U => .trans (b := part .id T U) ?_ ?_⟩
  · simp only [part, Frame.copy_mul, ← map_add, ← map_sum]
    refine congrArg _ (LinearMap.ext fun v => .trans ?_ (congrFun (sum (Pi.single U v)) T))
    rw [← univ_sum_single (Model.koszul 𝔸 M a (Pi.single U v))]
    simp only [LinearMap.sum_apply, LinearMap.add_apply, sum_add_distrib, Pi.add_apply, Model.block_apply, map_sum k, Finset.sum_apply]
    congr 2 with W
    rw [Fintype.sum_eq_single U (by simp +contextual)]; simp
  split_ifs with z
  · subst z; exact congrArg ((A _).copy (A _) Θ) (by ext; simp)
  · exact .trans (congrArg ((A _).copy (A _) Θ) (by ext; simp [z])) (map_zero _)

end FormsAsCovers.Summit.Near.Second
