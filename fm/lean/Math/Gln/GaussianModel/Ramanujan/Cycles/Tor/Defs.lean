import Gln.GaussianModel.Ramanujan.Cycles.Tor.Syzygy
import Gln.GaussianModel.Ramanujan.Cycles.AdditiveFunctions
import Gln.GaussianModel.Ramanujan.Variety.Smooth.FlatOn
import Gln.GaussianModel.Ramanujan.Variety.Points.Pullback

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory Tor Filter TensorProduct

section
variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} {B : Type*} [AddCommGroup B]

def altSum (l : X.Mod → B) (H : ℕ → X.Mod) : B := ∑ᶠ n, (-1 : ℤ) ^ n • l (H n)

structure FinOn (S : Set X.Point) (H : ℕ → X.Mod) : Prop where
  each (n : ℕ) : (H n).IsCoherentSupportedIn S
  null : ∀ᶠ n in atTop, X.Null (H n)

def Mod.Like (U : Set X.Point) (V W : X.Mod) : Prop := ∃ (P : X.Mod) (u : P ⟶ V) (v : P ⟶ W), X.IsoOn U u.hom ∧ X.IsoOn U v.hom

variable (X) in
structure Chain where
  obj : ℕ → X.Mod
  d (n : ℕ) : obj (n + 1) ⟶ obj n
  dd (n : ℕ) (m) : d n (d (n + 1) m) = 0

namespace Chain
variable (K : X.Chain)

def cycles : ∀ n, Submodule X.A (K.obj n)
  | 0 => ⊤
  | n + 1 => (K.d n).hom.ker

instance (n : ℕ) : (K.obj n).Homog (K.cycles n) := by cases n <;> unfold cycles <;> infer_instance

theorem d_mem (n : ℕ) (m) : K.d n m ∈ K.cycles n := by cases n; exacts [trivial, K.dd _ m]
theorem d_comp (n : ℕ) : K.d (n + 1) ≫ K.d n = 0 := Mod.hom_ext (K.dd n)

def H (n : ℕ) : X.Mod := Mod.coker (Mod.lift (K.d n) (K.cycles n) (K.d_mem n))

def toH (n : ℕ) : (K.obj n).sub (K.cycles n) ⟶ K.H n := ⟨Submodule.mkQ _, fun h => ⟨_, h, rfl⟩⟩

theorem toH_surjective (n : ℕ) : Surjective (K.toH n).hom := Submodule.mkQ_surjective _

theorem toH_eq_zero {n : ℕ} {z : K.cycles n} : K.toH n z = 0 ↔ ∃ m, K.d n m = z :=
  (Submodule.Quotient.mk_eq_zero _).trans (exists_congr fun _ => Subtype.ext_iff)

structure Hom (K L : X.Chain) where
  app (n : ℕ) : K.obj n ⟶ L.obj n
  comm (n : ℕ) (m) : L.d n (app (n + 1) m) = app n (K.d n m)

structure Resolves {V : X.Mod} (e : K.obj 0 ⟶ V) (S : Set X.Point) : Prop where
  zero (m) : e (K.d 0 m) = 0
  surj : X.SurjOn S e.hom
  first : X.ExactOn S (K.d 0).hom e.hom
  exact (n : ℕ) : X.ExactOn S (K.d (n + 1)).hom (K.d n).hom

abbrev map (F : X.Mod ⥤ Y.Mod) [F.PreservesZeroMorphisms] : Y.Chain :=
  ⟨fun n => F.obj (K.obj n), fun n => F.map (K.d n), fun n m =>
    congr($(show F.map (K.d (n + 1)) ≫ F.map (K.d n) = 0 by rw [← F.map_comp, d_comp, F.map_zero]).hom m)⟩

abbrev twist (g : X.G) : X.Chain := ⟨fun n => (K.obj n).twist g, fun n => Mod.twistMap (K.d n) g, K.dd⟩

end Chain

variable (X Y) in
structure RightExact extends X.Mod ⥤ Y.Mod where
  pt : Y.Point → X.Point
  surj {V W : X.Mod} {v : V ⟶ W} : Surjective v.hom → Surjective (map v).hom
  exact {U V W : X.Mod} {u : U ⟶ V} {v : V ⟶ W} : Exact u.hom v.hom → Surjective v.hom → Exact (map u).hom (map v).hom
  inj {U V W : X.Mod} {u : U ⟶ V} {v : V ⟶ W} : Short u v → Module.Flat X.A W → Injective (map u).hom
  injOn {U V W : X.Mod} {u : U ⟶ V} {v : V ⟶ W} {S} : Short u v → X.FlatOn S W → Y.InjOn (pt ⁻¹' S) (map u).hom
  supp (V : X.Mod) : Y.supp (obj V) ⊆ pt ⁻¹' X.supp V

instance (T : X.RightExact Y) : T.PreservesZeroMorphisms where
  map_zero U V := Mod.hom_ext fun m => by
    simpa using (T.exact (u := (0 : U ⟶ V)) (v := 𝟙 V) (fun m => by simp [eq_comm]) surjective_id).apply_apply_eq_zero m

def Map.rightExact (f : Map Y X) : X.RightExact Y where
  obj := f.pull
  map := f.pullMap
  map_id V := Mod.hom_injective (letI := f.ring.toAlgebra; LinearMap.baseChange_id)
  map_comp u v := Mod.hom_injective (letI := f.ring.toAlgebra; LinearMap.baseChange_comp ..)
  pt := f.pt
  surj h := letI := f.ring.toAlgebra; LinearMap.lTensor_surjective Y.A h
  exact e h := letI := f.ring.toAlgebra; lTensor_exact Y.A e h
  inj h _ := letI := f.ring.toAlgebra; LinearMap.lTensor_injective_of_exact_of_flat _ h.surj _ h.inj h.exact Y.A
  injOn h a := a.injOn_pull (.of_injective h.inj) (.of_exact h.exact) (.of_surjective h.surj) f
  supp := f.supp_pull_subset

def Mod.rightExact (N : X.Mod) : X.RightExact X where
  obj V := V.tensor N
  map u := Mod.tensorMap u (𝟙 N)
  map_id V := Mod.hom_injective TensorProduct.map_id
  map_comp u v := Mod.hom_injective (LinearMap.rTensor_comp N v.hom u.hom)
  pt := id
  surj h := LinearMap.rTensor_surjective N h
  exact e h := rTensor_exact N e h
  inj h _ := (LinearMap.lTensor_inj_iff_rTensor_inj ..).1 (LinearMap.lTensor_injective_of_exact_of_flat _ h.surj _ h.inj h.exact N)
  injOn h a := a.injOn_rTensor_of_coker (Q := N) (.of_injective h.inj) (.of_exact h.exact) (.of_surjective h.surj)
  supp _ _ h := (supp_tensor_subset h).1

abbrev Chain.pull (K : X.Chain) (f : Map Y X) : Y.Chain := ⟨fun n => f.pull (K.obj n), fun n => f.pullMap (K.d n), (K.map f.rightExact.1).dd⟩

abbrev Chain.tensor (K : X.Chain) (N : X.Mod) : X.Chain :=
  ⟨fun n => (K.obj n).tensor N, fun n => Mod.tensorMap (K.d n) (𝟙 N), (K.map N.rightExact.1).dd⟩

end

variable {k k' : Type} [Field k] [CommRing k'] {X : Variety k} {Y : Variety k'}

def RightExact.tor (T : X.RightExact Y) : X.Mod → ℕ → Y.Mod
  | V, 0 => T.obj V
  | V, 1 => Mod.ker (T.map (toCover V))
  | V, i + 2 => T.tor (syz V) (i + 1)

def RightExact.Acyclic (T : X.RightExact Y) (U : Set Y.Point) (V : X.Mod) : Prop := ∀ i, Disjoint U (Y.supp (T.tor V (i + 1)))

abbrev Map.tor (f : Map Y X) : X.Mod → ℕ → Y.Mod := f.rightExact.tor
abbrev Map.Acyclic (f : Map Y X) (U : Set Y.Point) (V : X.Mod) : Prop := f.rightExact.Acyclic U V
abbrev Mod.tor (V N : X.Mod) : ℕ → X.Mod := N.rightExact.tor V

end RamanujanBound.Variety
