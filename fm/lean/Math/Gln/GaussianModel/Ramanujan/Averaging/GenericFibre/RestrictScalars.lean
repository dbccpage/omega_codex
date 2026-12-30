import Gln.GaussianModel.Ramanujan.Sheaf.FormalSections
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.ClosedSubscheme
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FiniteMaps

namespace RamanujanBound.Variety.Map
open CategoryTheory Limits Function TensorProduct GrMod
noncomputable section

variable {k K : Type} [Field k] [Field K] {P : Variety k} {Y : Variety K} {f : Map Y P} {T : Set P.Point} {Z : Set Y.Point}

theorem saturatedOn {M N : Type} [AddCommGroup M] [Module P.A M] [AddCommGroup N] [Module Y.A N] {r : M →ₛₗ[f.ring] N} (bij : Bijective r)
    (l : Set.MapsTo f.pt Z T) (S : Y.SaturatedOn Z N) : P.SaturatedOn T M := by
  refine ⟨fun h => (map_eq_zero_iff r bij.1).1 (S.eq_zero fun y z => ?_), fun s m av e => ?_⟩
  · obtain ⟨s, n, e⟩ := h _ (l z)
    exact ⟨f.form s, (f.mem_pt s.mem).not.1 n, by simpa using congrArg r e⟩
  obtain ⟨n, h⟩ := S.glue (fun i => f.form (s i)) (r ∘ m) (fun y z => (av _ (l z)).imp fun i => (f.mem_pt (s i).mem).not.1)
    fun i j => by simpa using congrArg r (e i j)
  obtain ⟨n, rfl⟩ := bij.2 n
  exact ⟨n, fun i => bij.1 (by simpa using h i)⟩

private theorem exists_tensor {A A' M N : Type} [CommRing A] [CommRing A'] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A' N] {φ : A →+* A'}
    {r : M →ₛₗ[φ] N} (bij : Bijective r) (V : Type) [AddCommGroup V] [Module A V] :
    ∃ (L : Type) (_ : AddCommGroup L) (_ : Module A' L) (u : V ⊗[A] M →ₛₗ[φ] L), Bijective u := by
  let _ := φ.toAlgebra
  let _ := Module.compHom N φ
  have : IsScalarTower A A' N := .of_algebraMap_smul fun _ _ => rfl
  have e : V ⊗[A] M ≃ₗ[A] N ⊗[A] V := (LinearEquiv.ofBijective (⟨r.toAddHom, r.map_smulₛₗ⟩ : M →ₗ[A] N) bij).lTensor V ≪≫ₗ TensorProduct.comm ..
  exact ⟨N ⊗[A] V, _, inferInstance, ⟨e.toAddHom, fun a t => (e.map_smul a t).trans (algebraMap_smul A' a _).symm⟩, e.bijective⟩

theorem saturatedOn_tensor [af : f.Affine] [IsNoetherianRing Y.A] {M N : Type} [AddCommGroup M] [Module P.A M] [AddCommGroup N] [Module Y.A N]
    {r : M →ₛₗ[f.ring] N} (bij : Bijective r) (V : P.Mod) [Module.Finite P.A V] (l : Set.MapsTo f.pt (f.pt ⁻¹' P.supp V) T) :
    P.SaturatedOn T (P.H 0 (V ⊗[P.A] M)) := by
  obtain ⟨L, _, _, u, bij⟩ := exists_tensor bij V
  have kill : (Module.annihilator P.A V).map f.ring ≤ Module.annihilator Y.A L :=
    Ideal.map_le_iff_le_comap.2 fun a h => Ideal.mem_comap.2 <| Module.mem_annihilator.2 <| bij.2.forall.2 fun t => by
      induction t with
      | add _ _ p q => rw [map_add, smul_add, p, q, add_zero]
      | tmul v m => rw [← u.map_smulₛₗ, smul_tmul', Module.mem_annihilator.1 h, zero_tmul, map_zero]
  exact f.saturatedOn (f.mapH_bijective af.out u bij 0) l <| (saturated_H L).of_killed ((Module.annihilator P.A V).map f.ring)
    (fun a h => smul_H_eq_zero (Module.mem_annihilator.1 (kill h))) (by rw [zeros_map, supp_eq_zeros])

variable (f) in
def Localises : Prop := ∀ (y : Y.Point) (c : Y.Form), c.val ∉ y.ideal → ∃ s : P.Form, s.val ∉ (f.pt y).ideal ∧ ∃ u, f.ring s.val = u * c.val

theorem Localises.isoNear (L : f.Localises) {C : Type} [SmallCategory C] [Abelian C] {N F : Y.Sheaf C} {g : N ⟶ F} (h : IsoNear Z g)
    (l : Set.SurjOn f.pt Z T) : IsoNear T ((restrictF C f.deg f.ring fun _ _ => f.map_mem).map g) := fun a x m => by
  obtain ⟨y, z, rfl⟩ := l m
  obtain ⟨c, n, p, q⟩ := h (f.deg a) y z
  obtain ⟨s, n, u, e⟩ := L y c n
  have key b (d : f.deg s.deg + f.deg a = b) :
      kernel.ι (g.app _) ≫ N.act (f.deg a) b (f.ring s.val) = 0 ∧ F.act (f.deg a) b (f.ring s.val) ≫ cokernel.π (g.app _) = 0 := by
    subst d
    refine ⟨(smul_ker_iff g (f.form s) _).1 fun m d z => ?_, (smul_coker_iff g (f.form s) _).1 fun n d => ?_⟩ <;> rw [form_val, e, mul_smul]
    · rw [p m d z, smul_zero]
    · obtain ⟨m, e⟩ := q n d; exact ⟨u • m, by rw [map_smul, e]⟩
  refine ⟨s, n, ?_⟩
  rw [smul_ker_iff, smul_coker_iff]
  simp only [AddMonoidHom.mk'_apply, DirectSum.decompose_of_mem_same P.deg (show s.val ∈ P.deg (s.deg + a - a) by simpa using s.mem)]
  exact key _ (map_add ..).symm

variable {M : P.Mod} {N : Y.Mod} {r : M →ₛₗ[f.ring] N} {I : Ideal P.A} {m : M} {y : Y.Point} {b : P.G} {n n' : ℕ}

structure Restricts (f : Map Y P) (r : M →ₛₗ[f.ring] N) : Prop where
  bijective : Bijective r
  mem {g m} : r m ∈ N.deg (f.deg g) ↔ m ∈ M.deg g

namespace Restricts
variable (R : f.Restricts r)
include R

theorem mem_smul : r m ∈ (I.map f.ring • ⊤ : Submodule Y.A N) ↔ m ∈ (I • ⊤ : Submodule P.A M) := by
  let _ := f.ring.toAlgebra
  let _ := Module.compHom N f.ring
  have : IsScalarTower P.A Y.A N := .of_algebraMap_smul fun _ _ => rfl
  let e := LinearEquiv.ofBijective (⟨r.toAddHom, r.map_smulₛₗ⟩ : M →ₗ[P.A] N) R.bijective
  have : (I.map (algebraMap P.A Y.A) • ⊤ : Submodule Y.A N).restrictScalars P.A = (I • ⊤ : Submodule P.A M).map e.toLinearMap := by
    rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range, Ideal.smul_restrictScalars, Submodule.restrictScalars_top]
  exact (SetLike.ext_iff.1 this (e m)).trans e.injective.mem_set_image

variable (L : f.Localises)
include L

theorem near : r m ∈ y.near (I.map f.ring ^ n • ⊤) ↔ m ∈ (f.pt y).near (I ^ n • ⊤) := by
  simp only [Point.mem_near, ← R.mem_smul, map_smulₛₗ, Ideal.map_pow]
  refine ⟨fun ⟨c, n, h⟩ => ?_, fun ⟨s, n, h⟩ => ⟨f.form s, (f.mem_pt s.mem).not.1 n, h⟩⟩
  obtain ⟨s, n, u, e⟩ := L y c n
  exact ⟨s, n, by rw [e, mul_smul]; exact Submodule.smul_mem _ u h⟩

theorem detects (h : N.Detects (f.deg b) y n) : M.Detects b (f.pt y) n := fun _ d z =>
  (map_eq_zero_iff r R.bijective.1).1 <| h _ (R.mem.2 d) <|
    Point.near_mono (Submodule.smul_mono_left (Ideal.pow_right_mono (f.le_pt.1 le_rfl) n)) ((R.near L).2 z)

theorem mendsOn (h : N.FractionsGlue (I.map f.ring) (f.deg b) n n') : M.FractionsGlueOn (f.pt '' Y.zeros (I.map f.ring)) I b n n' := fun t m av d e => by
  obtain ⟨p, d, e⟩ := h (fun i => f.form (t i)) (r ∘ m) (fun y z => (av _ ⟨y, z, rfl⟩).imp fun i => (f.mem_pt (t i).mem).not.1)
    (fun i => N.mem_of_eq (R.mem.2 (d i)) (map_add ..)) fun i j => Mod.mem_ofOrder.2 fun y z => by simpa using (R.near L).2 (e i j _ ⟨y, z, rfl⟩)
  obtain ⟨p, rfl⟩ := R.bijective.2 p
  exact ⟨p, R.mem.1 d, fun i => Set.forall_mem_image.2 fun y z => (R.near L).1 (by simpa using Mod.mem_ofOrder.1 (e i) y z)⟩

end Restricts
end
end RamanujanBound.Variety.Map
