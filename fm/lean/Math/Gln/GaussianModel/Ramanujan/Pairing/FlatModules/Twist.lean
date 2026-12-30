import Gln.GaussianModel.Ramanujan.Pairing.DerivedProduct

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits Function TensorProduct Pairing Variety Axes

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] {M M' : GrMod 𝒜 (ModuleCat.{0} R)} {a b g : G}

namespace Pairing.Tot

theorem of_act_one (M : GrMod 𝒜 (ModuleCat.{0} R)) (e : a = b) (m) : of M b (M.act a b 1 m) = of M a m := by subst e; simp

variable (M g) in
def untwist : Tot (M.twist g) ≃ₗ[R] Tot M :=
  .ofLinearMap (desc (M.twist g) fun a => of M (a + g)) (desc M fun a => of (M.twist g) (a - g) ∘ₗ (M.act a (a - g + g) 1).hom)
    (hom_ext fun a m => by
      rw [LinearMap.comp_apply, desc_of]; exact (desc_of (M.twist g) ..).trans (of_act_one M (by simp) m))
    (hom_ext fun a m => by
      rw [LinearMap.comp_apply, desc_of]; exact (desc_of M ..).trans (of_act_one (M.twist g) (by simp) m))

theorem untwist_of (m) : untwist M g (of (M.twist g) a m) = of M (a + g) m := desc_of (M.twist g) ..

@[simp] theorem untwist_smul (x : B) (t) : untwist M g (x • t) = x • untwist M g t := by
  induction t using induction with
  | add _ _ a b => simp [a, b]
  | of a m =>
    induction x using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add _ _ a b => simp only [add_smul, map_add, a, b]
    | homogeneous x => rw [smul_of _ x.2 rfl, untwist_of, untwist_of, smul_of M x.2 (add_assoc ..).symm]

theorem untwist_map (f : M ⟶ M') (t) : untwist M' g (map ((GrMod.twistF 𝒜 _ g).map f) t) = map f (untwist M g t) := by
  induction t using induction with
  | add _ _ a b => simp only [map_add, a, b]
  | of a m => rw [map_of, untwist_of, untwist_of, map_of]

theorem untwist_toTwist {x : Subring.center B} (h : x.1 ∈ 𝒜 g) (t : Tot M) : untwist M g (map (M := M) ((toTwistF 𝒜 _ x g).app M) t) = x.1 • t := by
  induction t using induction with
  | add _ _ a b => simp only [map_add, smul_add, a, b]
  | of a m => rw [map_of, untwist_of, smul_of M h (add_comm ..)]; rfl

end Pairing.Tot

namespace Axes

variable {k : Type} [Field k] {X : Variety k} [Algebra X.A B] {Z : Set X.Point} {N : ℕ}

variable (X M g) in
def untwistLin : Tot (M.twist g) ≃ₗ[X.A] Tot M := { Tot.untwist M g with map_smul' x := Tot.untwist_smul (algebraMap X.A B x) }

theorem acyclic_twist (h : 𝔸.acyclic R Z N M) (g) : 𝔸.acyclic R Z N (M.twist g) := fun U _ _ u v i e s t w z hz l =>
  (h u v i e s t w ((untwistLin M g X).toLinearMap.rTensor U z) (by
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, hz, map_zero]) l).imp
    fun _ e => ((untwistLin M g X).rTensor U).map_eq_zero_iff.1 ((rTensor_smul (untwistLin M g X).toLinearMap Tot.untwist_smul ..).trans e)

namespace Base

variable (β : 𝔸.Base X) (V : X.Mod)

theorem exists_iso_twist (F : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod 𝒜 (ModuleCat.{0} R)) (g) (φ : ∀ M, Tot (F.obj M) →ₗ[R] Tot M ⊗[X.A] V)
    (bij : ∀ M, Bijective (φ M)) (smul : ∀ M (x : B) t, φ M (x • t) = x • φ M t) (mem : ∀ M a m, φ M (Tot.of _ a m) ∈ (β.graded M V).deg (a + g))
    (map : ∀ {M M'} (f : M ⟶ M') t, φ M' (Tot.map (F.map f) t) = (lin X f).rTensor V (φ M t)) :
    ∃ i : F ≅ β.times R V ⋙ GrMod.twistF 𝒜 _ g, ∀ M t, β.el M V (Tot.untwist _ g (Tot.map (i.hom.app M) t)) = φ M t := by
  let e (M : GrMod 𝒜 (ModuleCat.{0} R)) := Tot.untwist _ g ≪≫ₗ β.el M V
  have this M : ∃ i : F.obj M ≅ ((β.times R V).obj M).twist g, ∀ t, e M (Tot.map i.hom t) = φ M t := by
    obtain ⟨f, h⟩ := Tot.exists_hom ((e M).symm.toLinearMap ∘ₗ φ M) (fun x t => (e M).injective (by simp [e, smul])) fun a m =>
      let ⟨n, h⟩ := β.mem_range (t := (β.el M V).symm (φ M (Tot.of _ a m))) (by simpa using mem M a m)
      ⟨n, (Tot.untwist ..).eq_symm_apply.2 ((Tot.untwist_of n).trans h)⟩
    have := isIso_of_tot f (by simpa [h] using fun t => (map_eq_zero_iff _ (bij M).1).1) (h ▸ (e M).symm.surjective.comp (bij M).2)
    exact ⟨asIso f, by simp [h]⟩
  choose i h using this
  have nat {M M'} (f : M ⟶ M') : F.map f ≫ (i M').hom = (i M).hom ≫ (GrMod.twistF 𝒜 _ g).map ((β.times R V).map f) :=
    Tot.map_ext fun t => (e M').injective <| by
      rw [Tot.map_comp, Tot.map_comp, LinearMap.comp_apply, LinearMap.comp_apply, h, map, ← h]
      exact ((congrArg _ (Tot.untwist_map ..)).trans (β.elementMap_map ..)).symm
  exact ⟨NatIso.ofComponents i nat, h⟩

variable (R)

theorem nonempty_times_twist (g : X.G) : Nonempty (β.times R (V.twist g) ≅ β.times R V ⋙ GrMod.twistF 𝒜 _ (β.deg g)) :=
  (β.exists_iso_twist V _ (β.deg g) (fun M => (β.el M (V.twist g)).toLinearMap) (fun _ => LinearEquiv.bijective _) (fun _ => β.elementMap_smul)
    (fun M a m => β.graded_induction (V := V.twist g) (P := (· ∈ (β.graded M V).deg _)) (β.el_of_mem_deg m)
      (fun _ m _ _ h e => β.tmul_mem (V := V) ⟨m, rfl⟩ h (by rw [← e, map_add, add_assoc])) fun _ _ => add_mem) β.elementMap_map).nonempty

theorem exists_twist_times (g : G) : ∃ i : GrMod.twistF 𝒜 _ g ⋙ β.times R V ≅ β.times R V ⋙ GrMod.twistF 𝒜 _ g, ∀ x : Subring.center B,
    x.1 ∈ 𝒜 g → ∀ M, (β.times R V).map ((toTwistF 𝒜 _ x g).app M) ≫ i.hom.app M = (toTwistF 𝒜 _ x g).app ((β.times R V).obj M) := by
  let φ (M : GrMod 𝒜 (ModuleCat.{0} R)) : Tot (M.twist g) ⊗[X.A] V →ₗ[R] Tot M ⊗[X.A] V :=
    { (untwistLin M g X).toLinearMap.rTensor V with map_smul' := rTensor_smul _ (Tot.untwist M g).map_smul }
  have tmul M t v : φ M (t ⊗ₜ v) = Tot.untwist M g t ⊗ₜ v := rfl
  have map {M M'} (f : M ⟶ M') t : φ M' ((lin X ((GrMod.twistF 𝒜 _ g).map f)).rTensor V t) = (lin X f).rTensor V (φ M t) := by
    induction t with
    | add _ _ a b => simp only [map_add, a, b]
    | tmul t v => exact congrArg (· ⊗ₜ v) (Tot.untwist_map f t)
  obtain ⟨i, h⟩ := β.exists_iso_twist V (GrMod.twistF 𝒜 _ g ⋙ β.times R V) g (fun M => φ M ∘ₗ (β.el (M.twist g) V).toLinearMap)
    (fun M => ((untwistLin M g X).rTensor V).bijective.comp (β.el ..).bijective)
    (fun M x t => (congrArg (φ M) (β.elementMap_smul x t)).trans (rTensor_smul (untwistLin M g X).toLinearMap Tot.untwist_smul ..))
    (fun M a m => β.graded_induction (P := (φ M · ∈ (β.graded M V).deg _)) (β.el_of_mem_deg m)
      (fun _ m _ _ h e => β.tmul_mem ⟨m, (Tot.untwist_of m).symm⟩ h (by rw [← e, add_right_comm])) fun _ _ a b => by rw [map_add]; exact add_mem a b)
    fun f t => (congrArg (φ _) (β.elementMap_map _ t)).trans (map f _)
  refine ⟨i, fun x m M => Tot.map_ext fun t => (Tot.untwist _ g).injective ((β.el M V).injective ?_)⟩
  have key t : φ M ((lin X (M := M) ((toTwistF 𝒜 _ x g).app M)).rTensor V t) = x.1 • t := by
    induction t with
    | add _ _ a b => simp only [map_add, smul_add, a, b]
    | tmul t v => exact congrArg (· ⊗ₜ v) (Tot.untwist_toTwist m t)
  rw [Tot.map_comp]
  exact (h ..).trans <| (congrArg (φ M) (β.elementMap_map _ t)).trans <| (key _).trans ((congrArg _ (Tot.untwist_toTwist m t)).trans (β.elementMap_smul ..)).symm

end Base

theorem Setting.Presents.twist [BigLength R] {s : 𝔸.Setting X} {P : GradedComplex 𝒜 R} {E} (p : s.Presents P E) (g) :
    s.Presents ((twistComplex 𝒜 R g).obj P) ((𝔸.twist R g).obj E) :=
  ⟨fun n => acyclic_twist (p.acyclic n) g, ⟨((𝔸.twistQ R g).app P).symm ≪≫ (𝔸.twist R g).mapIso p.iso.some⟩⟩

end Axes
end RamanujanBound
