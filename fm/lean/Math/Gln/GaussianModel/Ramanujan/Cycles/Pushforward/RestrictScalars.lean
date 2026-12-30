import Gln.GaussianModel.Ramanujan.Cycles.Pushforward.ClosedImmersion
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.Basic

noncomputable section
namespace RamanujanBound.Variety.Map
open Function
variable {k : Type} [CommRing k] {X Y : Variety k} (f : Map Y X) (V : Y.Mod) {U : Y.Mod} {N : X.Mod} {y : Y.Point}

def Direct (_ : Map Y X) (V : Y.Mod) : Type := V

instance : AddCommGroup (f.Direct V) := V.group
instance : Module k (f.Direct V) := V.base
instance : Module X.A (f.Direct V) := Module.compHom V f.ring

def ofDirect : f.Direct V →ₛₗ[f.ring] V := ⟨⟨id, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem ofDirect_bijective : Bijective (f.ofDirect V) := bijective_id

variable [h : f.Onto]

instance : IsScalarTower k X.A (f.Direct V) := .of_algebraMap_smul fun c (v : V) =>
  show f.ring _ • v = c • v by simp [Linear.commutes]

abbrev direct : X.Mod where
  carrier := f.Direct V
  deg g := V.deg (f.deg g)
  internal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (V.internal.submodule_iSupIndep.comp h.deg_bijective.1)
    ((h.deg_bijective.2.iSup_comp V.deg).trans V.iSup_deg)
  smul_mem ha hm := V.smul_mem' (f.map_mem ha) hm (map_add ..).symm

variable {V}

theorem mem_direct {g : X.G} {v : f.Direct V} : v ∈ (f.direct V).deg g ↔ f.ofDirect V v ∈ V.deg (f.deg g) := .rfl

def toDirect (u : N →ₛₗ[f.ring] V) (m : ∀ g, ∀ n ∈ N.deg g, u n ∈ V.deg (f.deg g)) : N ⟶ f.direct V :=
  ⟨⟨⟨u, u.map_add⟩, u.map_smulₛₗ⟩, m _ _⟩

@[simp] theorem ofDirect_toDirect (u : N →ₛₗ[f.ring] V) (m) (n : N) : f.ofDirect V (f.toDirect u m n) = u n := rfl

def directMap (u : U ⟶ V) : f.direct U ⟶ f.direct V := f.toDirect (u.hom ∘ₛₗ f.ofDirect U) fun _ _ => u.map_mem

@[simp] theorem ofDirect_directMap (u : U ⟶ V) (v : f.Direct U) : f.ofDirect V (f.directMap u v) = u (f.ofDirect U v) := rfl

variable (V) in
def directTwist (g : X.G) : f.direct (V.twist (f.deg g)) ≅ (f.direct V).twist g :=
  Mod.isoOf _ _ (.refl X.A (f.Direct V)) fun _ _ m => V.mem_of_eq m (map_add ..).symm

theorem fg_comap_ofDirect {S : Submodule Y.A V} (s : S.FG) : (S.comap (f.ofDirect V)).FG :=
  have : RingHomSurjective f.ring := ⟨h.surjective⟩
  Submodule.fg_of_fg_map_injective _ (f.ofDirect_bijective V).1 (by rwa [Submodule.map_comap_eq_of_surjective (f.ofDirect_bijective V).2])

instance [i : Module.Finite Y.A V] : Module.Finite X.A (f.Direct V) := ⟨f.fg_comap_ofDirect i.1⟩

theorem exists_pow_smul_mem {S : Submodule Y.A V} (n : Y.Null (V ⧸ S)) (v : V) {a : X.A} (ha : a ∈ X.irr) : ∃ i : ℕ, f.ring (a ^ i) • v ∈ S := by
  obtain ⟨i, hi⟩ := h.le_irr (Ideal.mem_map_of_mem _ ha)
  obtain ⟨j, hj⟩ := null_quotient.1 n v _ hi
  exact ⟨i * j, by simpa [pow_mul] using hj⟩

theorem coherent_direct (c : Y.Coherent V) : X.Coherent (f.Direct V) :=
  have ⟨_, s, n⟩ := c
  ⟨_, f.fg_comap_ofDirect s, null_quotient.2 fun v _ => f.exists_pow_smul_mem n v⟩

@[simp] theorem pt_mem_supp_direct : f.pt y ∈ X.supp (f.Direct V) ↔ y ∈ Y.supp V := by
  simp only [mem_supp, Onto.mem_pt, h.surjective.forall]; rfl

variable (V) in
theorem supp_direct : X.supp (f.Direct V) = f.pt '' Y.supp V := by
  refine subset_antisymm (fun x m => ?_) (Set.image_subset_iff.2 fun _ => f.pt_mem_supp_direct.2)
  obtain ⟨y, rfl⟩ := Onto.exists_pt f <| supp_subset_zeros (fun a (e : f.ring a = 0) => Module.mem_annihilator.2 fun v =>
    (f.ofDirect_bijective V).1 (by simp [e])) m
  exact ⟨y, f.pt_mem_supp_direct.1 m, rfl⟩

theorem null_direct (n : Y.Null V) : X.Null (f.Direct V) := (f.direct V).null_iff.2 (by simp [supp_direct, n.supp_eq])

end RamanujanBound.Variety.Map
