import Gln.GaussianModel.Ramanujan.Pairing.FreeCovers
import Gln.GaussianModel.Ramanujan.Pairing.SectionsOnSubscheme
import Gln.GaussianModel.Ramanujan.Variety.Smooth.PerfectSheaves
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.Free

noncomputable section
namespace RamanujanBound.Axes
open CategoryTheory Limits Function TensorProduct Pairing Variety

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] {T T' T'' : Type} [AddCommGroup T] [Module B T] [AddCommGroup T'] [Module B T'] [AddCommGroup T'']
  [Module B T''] {M P : GrMod 𝒜 (ModuleCat.{0} R)}

theorem Irrelevant.zero : 𝔸.Irrelevant (0 : T) := fun _ => ⟨0, smul_zero _⟩

theorem Irrelevant.add {s t : T} (a : 𝔸.Irrelevant s) (b : 𝔸.Irrelevant t) : 𝔸.Irrelevant (s + t) := fun i => (tors ℤ T _).add_mem (a i) (b i)

theorem Irrelevant.map {t : T} (h : 𝔸.Irrelevant t) (f : T → T') (smul : ∀ (b : B) t, f (b • t) = b • f t) : 𝔸.Irrelevant (f t) :=
  fun i => (h i).imp fun _ e => by rw [← smul, e]; simpa using smul 0 0

theorem torsion_of_irrelevant (h : ∀ t : Tot M, 𝔸.Irrelevant t) : 𝔸.torsion R M := fun i a m => (h (Tot.of M a m) i).imp fun n z b => by
  have x := SetLike.pow_mem_graded n (𝔸.mem i)
  by_cases e : n • 𝔸.h + a = b
  · rwa [Tot.smul_of M x e, Tot.of_eq_zero] at z
  · simp [M.act_of_ne x e]

theorem torsion_kernel {f : M ⟶ P} (h : ∀ t, Tot.map f t = 0 → 𝔸.Irrelevant t) : 𝔸.torsion R (kernel f) :=
  torsion_of_irrelevant fun t i => (h (Tot.map (kernel.ι f) t) (by rw [← LinearMap.comp_apply, ← Tot.map_comp, kernel.condition]; simp) i).imp
    fun _ e => Tot.map_injective (kernel.ι f) (by simpa)

variable {k : Type} [Field k] {X : Variety k} [Algebra X.A B] {U V W : Type} [AddCommGroup U] [Module X.A U] [AddCommGroup V] [Module X.A V]
  [AddCommGroup W] [Module X.A W] [Module X.A T] [IsScalarTower X.A B T] [Module X.A T'] [IsScalarTower X.A B T'] [Module X.A T'']
  [IsScalarTower X.A B T''] (Z : Set X.Point) (N : ℕ)

theorem Base.irr_mem (β : 𝔸.Base X) (i) : ∃ n : ℕ, 𝔸.x i ^ n ∈ X.irr.map (algebraMap X.A B) :=
  (β.irr i).imp fun _ h => Submodule.smul_induction_on (p := (· ∈ X.irr.map (algebraMap X.A B))) h
    (fun a m b _ => by rw [Algebra.smul_def, Algebra.commutes]; exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ m)) fun _ _ => add_mem

theorem Base.irrelevant (β : 𝔸.Base X) {t : T} (h : t ∈ X.torsion T) : 𝔸.Irrelevant t := fun i =>
  exists_pow_smul_of_mem (Set.forall_mem_image.2 fun a _ => Algebra.commute_algebraMap_left a) (β.irr_mem i).choose_spec
    (Set.forall_mem_image.2 fun a m => (h a m).imp fun _ e => by rwa [← map_pow, algebraMap_smul])

variable (V) in
structure _root_.RamanujanBound.Pairing.Tame : Prop where
  flat : X.FlatOn Zᶜ V
  dim : X.ProjDimLE .univ V N

variable (𝔸 T) in
def Keeps (f : U →ₗ[X.A] V) : Prop := ∀ z, f.lTensor T z = 0 → 𝔸.Irrelevant z

variable (𝔸 R) in
def acyclic : ObjectProperty (GrMod 𝒜 (ModuleCat.{0} R)) := fun M =>
  ∀ ⦃U V W : X.Mod⦄ (f : U ⟶ V) (g : V ⟶ W), Injective f → Exact f g → Surjective g → Pairing.Tame U Z N → X.FlatOn Zᶜ W → 𝔸.Keeps (Tot M) f.hom

variable {Z N}

theorem _root_.RamanujanBound.Pairing.Tame.mono {N'} (h : Pairing.Tame V Z N) (l : N ≤ N') : Pairing.Tame V Z N' := ⟨h.flat, h.dim.mono le_rfl l⟩

theorem _root_.RamanujanBound.Pairing.Tame.ker (h : Pairing.Tame W Z (N + 1)) [Module.Projective X.A V] {g : V →ₗ[X.A] W} (s : Surjective g) : Pairing.Tame g.ker Z N :=
  ⟨flatOn_of_flat.ker h.flat (.of_surjective s), (ProjDimLE.succ_iff s).1 h.dim⟩

theorem _root_.RamanujanBound.Pairing.Tame.flatOn (h : Pairing.Tame V Z 0) : X.FlatOn .univ V := fun x m =>
  have : Module.Projective x.Ring (x.Stalk V) := (IsProjective.iff_projective _).2 ((projective_iff_hasProjectiveDimensionLE_zero _).2 (h.dim x m))
  inferInstance

theorem Base.irrelevant_of_associatedPoints (β : 𝔸.Base X) (f : M ⟶ P)
    (h : ∀ x : X.Point, (∀ t, Tot.map f t = 0 → ∃ a ∉ x.ideal, a • t = 0) ∨ ∃ a ∈ x.ideal, ∀ t : Tot M, a • t = 0 → t = 0) {t}
    (z : Tot.map f t = 0) : 𝔸.Irrelevant t := by
  classical
  have key g m (z : f.app g m = 0) : 𝔸.Irrelevant (Tot.of M g m) := by
    have e (a : X.A) b : X.O.proj b a • Tot.of M g m = Tot.of M _ (Tot.part M (β.deg b + g) (a • Tot.of M g m)) := by
      induction a using X.O.induction with
      | add _ _ u v => simp only [map_add, add_smul, u, v]
      | mem c a ha =>
        rw [← algebraMap_smul B a, Tot.smul_of M (β.mem ha) rfl, Tot.of_part_of, ← Tot.smul_of M (β.mem ha) rfl, X.O.proj_eq_ite ha]
        simp [β.injective.eq_iff]
    have : X.Homog (Ideal.torsionOf X.A _ (Tot.of M g m)) := .of_mod (X.O.homog_of_proj fun b a ha => by simp_all)
    exact β.irrelevant <| mem_torsion_iff_radical.2 <| zeros_eq_empty_iff.1 <| Set.eq_empty_of_forall_notMem fun x l => by
      obtain ⟨q, min, le⟩ := Ideal.exists_minimalPrimes_le l
      have := min.isPrime
      obtain h | ⟨a, n, i⟩ := h (.of q fun l => x.relevant (l.trans le))
      · obtain ⟨a, n, k⟩ := h (Tot.of M g m) (by simpa)
        exact n (le_core.2 min.le k)
      · obtain ⟨b, n, k⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes min (core_le n)
        exact n (i _ ((mul_smul a b _).symm.trans k))
  rw [show t = ∑ g ∈ DFinsupp.support t, Tot.of M g (Tot.part M g t) from (DirectSum.sum_support_of t).symm]
  exact Finset.sum_induction _ _ (fun _ _ => .add) .zero fun g _ => key g _ (by rw [← Tot.part_map, z, map_zero])

theorem Base.irrelevant_of_points (β : 𝔸.Base X) (f : M ⟶ P) (h : ∀ (x : X.Point) t, Tot.map f t = 0 → ∃ a ∉ x.ideal, a • t = 0) {t}
    (z : Tot.map f t = 0) : 𝔸.Irrelevant t := β.irrelevant_of_associatedPoints f (fun x => .inl (h x)) z

theorem Base.irrelevant_of_injOn (β : 𝔸.Base X) {U V : X.Mod} {f : Tot M ⊗[X.A] U →ₗ[X.A] Tot P ⊗[X.A] V} (h : X.InjOn .univ f) {φ}
    (e : ∀ t, β.el P V (Tot.map φ t) = f (β.el M U t)) (t) (z : f t = 0) : 𝔸.Irrelevant t := by
  obtain ⟨t, rfl⟩ := (β.el M U).surjective t
  refine (β.irrelevant_of_points φ (fun x t z => ?_) (by simpa [← e] using z)).map _ β.elementMap_smul
  obtain ⟨a, n, k⟩ := injOn_iff.1 h x trivial (β.el M U t) (by simp [← e, z])
  exact ⟨a, n, (β.el M U).injective (by rwa [← algebraMap_smul B, β.elementMap_smul, algebraMap_smul, map_zero])⟩

theorem Base.acyclic_of_flatOn (β : 𝔸.Base X) (h : X.FlatOn Z (Tot M)) : 𝔸.acyclic R Z N M := fun _ _ _ f g i e s _ w =>
  β.irrelevant_of_injOn (fun x _ => (em (x ∈ Z)).elim (h.injOn_lTensor (.of_injective (f := f.hom) i) x)
    (w.injOn_lTensor_of_coker (g := g.hom) (.of_injective i) (.of_exact e) (.of_surjective s) x)) (β.el_timesMap_eq_lTensor f)

theorem summable_acyclic : Summable (𝔸.acyclic R Z N) := fun M M' P p i q j id a b U V _ f g inj e s t w z h => by
  have key {M} (p : P ⟶ M) (i : M ⟶ P) (a : 𝔸.Keeps (Tot M) f.hom) : 𝔸.Irrelevant ((lin X i ∘ₗ lin X p).rTensor U z) := by
    rw [LinearMap.rTensor_comp_apply]
    refine (a _ ?_).map _ (rTensor_smul (lin X i) (Tot.map_smul i))
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, h, map_zero]
  convert (key p i (a f g inj e s t w)).add (key q j (b f g inj e s t w))
  rw [← LinearMap.add_apply, ← LinearMap.rTensor_add, show lin X i ∘ₗ lin X p + lin X j ∘ₗ lin X q = .id by ext t; simpa using congr(Tot.map $id t)]
  simp

theorem Keeps.irrelevant {f : U →ₗ[X.A] V} (h : 𝔸.Keeps T'' f) {g : V →ₗ[X.A] W} (e : Exact f g) (s : Surjective g) [Module.Flat X.A V]
    {i : T' →ₗ[X.A] T} {p : T →ₗ[X.A] T''} (hi : ∀ (b : B) t, i (b • t) = b • i t) (hp : ∀ (b : B) t, p (b • t) = b • p t) (inj : Injective i)
    (e' : Exact i p) (s' : Surjective p) {z} (w : i.rTensor W z = 0) : 𝔸.Irrelevant z := fun l => by
  obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective T' s z
  obtain ⟨u, hu⟩ := (lTensor_exact T e s (i.rTensor V y)).1 (by simpa [← LinearMap.comp_apply] using w)
  obtain ⟨n, hn⟩ := h (p.rTensor U u) (.trans (by rw [← hu]; simp [← LinearMap.comp_apply]) ((rTensor_exact V e' s').apply_apply_eq_zero y)) l
  obtain ⟨v, hv⟩ := (rTensor_exact U e' s' (𝔸.x l ^ n • u)).1 (by rwa [rTensor_smul p hp])
  have : f.lTensor T' v = 𝔸.x l ^ n • y := Module.Flat.rTensor_preserves_injective_linearMap i inj <| by
    rw [rTensor_smul i hi, ← hu, ← lTensor_smul, ← hv]; simp [← LinearMap.comp_apply]
  exact ⟨n, by rw [← lTensor_smul, ← this, (lTensor_exact T' e s).apply_apply_eq_zero]⟩

variable (𝔸 Z) in
def FlatAlong : Prop := ∀ {R : Type} [Ring R] {N : ℕ} (M : GrMod 𝒜 (ModuleCat.{0} R)), Module.Free B (Tot M) → 𝔸.acyclic R Z N M

open Classical in
theorem Base.flatAlong (β : 𝔸.Base X) (flat : X.FlatOn Z B) : 𝔸.FlatAlong Z := fun M _ => β.acyclic_of_flatOn <|
  (FlatOn.sum fun _ => flat).of_equiv (((Module.Free.chooseBasis B (Tot M)).repr ≪≫ₗ finsuppLEquivDirectSum ..).symm.restrictScalars X.A)

theorem Base.enough (β : 𝔸.Base X) (free : 𝔸.FlatAlong Z) (N : ℕ) : Enough (𝔸.acyclic R Z N) := by
  let _ : Algebra k B := .compHom B (algebraMap k X.A)
  have sub {N} {M F : GrMod 𝒜 (ModuleCat.{0} R)} (i : M ⟶ F) (a : 𝔸.acyclic R Z N F)
      (h : ∀ U : X.Mod, Pairing.Tame U Z N → ∀ z, (lin X i).rTensor U z = 0 → 𝔸.Irrelevant z) : 𝔸.acyclic R Z N M :=
    fun U _ _ f g inj e s t w z hz l => by
      obtain ⟨n, hn⟩ := a f g inj e s t w ((lin X i).rTensor U z)
        (by rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, hz, map_zero]) l
      obtain ⟨m, hm⟩ := h U t (𝔸.x l ^ n • z) (by rwa [rTensor_smul (lin X i) (Tot.map_smul i)]) l
      exact ⟨m + n, by rwa [pow_add, mul_smul]⟩
  refine ⟨summable_acyclic, fun K => ?_⟩
  induction N with
  | zero =>
    refine exists_better k summable_acyclic free K fun n M F i p _ s f => sub i (free _ f) fun U t => ?_
    have : Mono i := s.mono_f
    exact β.irrelevant_of_injOn (t.flatOn.injOn_rTensor (.of_injective (f := lin X i) (Tot.map_injective i))) (β.elementMap_map i)
  | succ N ih =>
    obtain ⟨P, u, _, a, le⟩ := ih
    obtain ⟨Q, v, _, b, le'⟩ := exists_better k (summable_acyclic (N := N + 1)) free P fun n M F i p _ s f => sub i (free _ f) fun U t z =>
      have : Mono i := s.mono_f
      have : Epi p := s.epi_g
      have ⟨_, _, q, o⟩ := U.exists_free
      have x := LinearMap.exact_subtype_ker_map q.hom
      (a n (Variety.Mod.incl _ q.hom.ker) q Subtype.val_injective x o (t.ker o) t.flat).irrelevant (g := q.hom) x o
        (i := lin X i) (p := lin X p) (Tot.map_smul i) (Tot.map_smul p) (Tot.map_injective i) (LinearMap.exact_iff.2 (Tot.map_exact s.exact) :)
        (Tot.map_surjective p)
    exact ⟨Q, v ≫ u, inferInstance, b, le' ∘ le⟩

end RamanujanBound.Axes
