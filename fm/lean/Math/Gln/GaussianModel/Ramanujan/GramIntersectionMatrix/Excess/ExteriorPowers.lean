import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Excess.Contractions
import Gln.GaussianModel.Ramanujan.Cycles.Tor.EulerCharacteristic
import Gln.GaussianModel.Ramanujan.Cycles.Subquotients
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.GradedPieces
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.InverseImage
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Bundles.Rank

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory exteriorPower Excess TensorProduct
variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} {B : Type*} [AddCommGroup B] {E F : X.Mod} {e i : ℕ}
  {S : Set X.Point} {l : X.Mod → B} {g : X.G}

namespace Mod

def wedgeDeg (E : X.Mod) (i : ℕ) (g : X.G) : Submodule k (⋀[X.A]^i E) :=
  .span k {x | ∃ (s : X.Form) (d : Fin i → X.G) (v : Fin i → E), (∀ j, v j ∈ E.deg (d j)) ∧ s.deg + ∑ j, d j = g ∧ s.val • ιMulti X.A i v = x}

theorem ιMulti_mem {d : Fin i → X.G} {v : Fin i → E} (h : ∀ j, v j ∈ E.deg (d j)) : ιMulti X.A i v ∈ E.wedgeDeg i (∑ j, d j) :=
  Submodule.subset_span ⟨1, d, v, h, zero_add _, one_smul ..⟩

@[elab_as_elim] theorem wedge_induction {C : ⋀[X.A]^i E → Prop} {x} (hx : x ∈ E.wedgeDeg i g) (zero : C 0) (add : ∀ x y, C x → C y → C (x + y))
    (of : ∀ (s : X.Form) (d : Fin i → X.G) (v : Fin i → E), (∀ j, v j ∈ E.deg (d j)) → s.deg + ∑ j, d j = g → C (s.val • ιMulti X.A i v)) : C x := by
  refine Submodule.closure_induction (p := fun x _ => C x) zero (fun x y _ _ => add x y) ?_ hx
  rintro c _ ⟨s, d, v, a, b, rfl⟩
  rw [← smul_assoc]
  exact of ⟨_, _, Submodule.smul_mem _ c s.mem⟩ d v a b

theorem smul_mem_wedge {a : X.A} {h : X.G} {x} (ha : a ∈ X.deg g) (hx : x ∈ E.wedgeDeg i h) : a • x ∈ E.wedgeDeg i (g + h) :=
  wedge_induction hx (by simp) (fun x y a b => by simpa using add_mem a b) fun s d v hv e =>
    Submodule.subset_span ⟨⟨g, a, ha⟩ * s, d, v, hv, by simp [← e, add_assoc], mul_smul ..⟩

theorem iSup_wedgeDeg (E : X.Mod) (i : ℕ) : ⨆ g, E.wedgeDeg i g = ⊤ := by
  refine Submodule.eq_top_iff'.2 (pow_induction (fun v => ?_) (zero_mem _) (fun _ _ => add_mem) fun a x h => ?_)
  · rw [← funext fun j => E.sum_proj (v j), ← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum_finset]
    exact sum_mem fun d _ => Submodule.mem_iSup_of_mem _ (ιMulti_mem fun j => E.proj_mem (d j) (v j))
  · refine Submodule.iSup_induction _ (motive := fun x => a • x ∈ _) h (fun g x hx => ?_) (by simp) fun _ _ a b => by simpa using add_mem a b
    induction a using X.O.induction with
    | mem h a ha => exact Submodule.mem_iSup_of_mem _ (smul_mem_wedge ha hx)
    | add a b ha hb => rw [add_smul]; exact add_mem ha hb

theorem exists_wedge_proj (E : X.Mod) (i : ℕ) (g : X.G) : ∃ p : ⋀[X.A]^i E →+ ⋀[X.A]^i E, ∀ h, ∀ m ∈ E.wedgeDeg i h, p m = if h = g then m else 0 := by
  obtain ⟨S, _, _, t, c, t0, ta, hc⟩ : ∃ (S : Type) (_ : CommRing S) (_ : Algebra X.A S) (t : X.G → S) (c : S →ₗ[X.A] X.A), t 0 = 1 ∧
      (∀ a b, t (a + b) = t a * t b) ∧ ∀ h, c (t h) = if h = g then 1 else 0 :=
    ⟨_, _, _, AddMonoidAlgebra.basis X.G X.A, (AddMonoidAlgebra.basis X.G X.A).coord g, by simp [AddMonoidAlgebra.one_def], by simp,
      fun h => by rw [Module.Basis.coord_apply, Module.Basis.repr_self_apply]⟩
  have ts (s : Finset (Fin i)) (d : Fin i → X.G) : t (∑ j ∈ s, d j) = ∏ j ∈ s, t (d j) := by induction s using Finset.induction <;> simp [*]
  obtain ⟨σ, hσ⟩ : ∃ σ : X.A →+* S, ∀ g, ∀ a ∈ X.deg g, σ a = a • t g := by
    let σ := DirectSum.toSemiring (A := fun g => X.deg g) (fun g => .mk' (fun a => a.1 • t g) fun _ _ => add_smul ..) (by simp [t0])
      (by simp [ta, mul_comm, smul_smul])
    exact ⟨σ.comp (DirectSum.decomposeRingEquiv X.deg).toRingHom, fun g a h => (congrArg σ (DirectSum.decompose_of_mem _ h)).trans (by simp [σ])⟩
  let p := E.addOfParts fun g => (TensorProduct.mk X.A S E (t g)).toAddMonoidHom.comp (E.deg g).subtype.toAddMonoidHom
  obtain ⟨u, hu⟩ : ∃ u : E →ₛₗ[σ] S ⊗[X.A] E, ∀ g, ∀ m ∈ E.deg g, u m = t g • (1 ⊗ₜ m) := by
    refine ⟨E.linearOf σ p fun g h a ha m hm => ?_, fun g m h => (addOfParts_apply _ h).trans (by simp [smul_tmul'])⟩
    rw [addOfParts_apply _ hm, addOfParts_apply _ (E.smul_mem ha hm)]
    simp [hσ g a ha, ta, smul_tmul']
  let τ (M : Type) [AddCommGroup M] [Module X.A M] : M →ₛₗ[algebraMap X.A S] S ⊗[X.A] M :=
    ⟨⟨(1 ⊗ₜ ·), tmul_add _⟩, fun a m => (tmul_smul ..).trans (algebraMap_smul S a _).symm⟩
  have : Univ (τ E) := by
    refine ⟨Submodule.eq_top_iff'.2 fun x => ?_, fun {P} _ _ v => ?_⟩
    · induction x with
      | tmul s m => rw [tmul_eq_smul_one_tmul]; exact Submodule.smul_mem _ s (Submodule.subset_span ⟨m, rfl⟩)
      | add x y a b => exact add_mem a b
    let _ := Module.compHom P (algebraMap X.A S)
    have : IsScalarTower X.A S P := .of_algebraMap_smul fun _ _ => rfl
    exact ⟨_, (TensorProduct.isBaseChange X.A E S).lift_eq (⟨v.toAddHom, v.map_smulₛₗ⟩ : E →ₗ[X.A] P)⟩
  obtain ⟨w, hw⟩ := (this.univ_exteriorPower i).lift (τ _)
  let q : S ⊗[X.A] ⋀[X.A]^i E →ₗ[X.A] ⋀[X.A]^i E := TensorProduct.lift (LinearMap.lsmul X.A _ ∘ₗ c)
  refine ⟨.mk' (fun x => q (w (exteriorPowerSemilinearMap u i x))) (by simp), fun h m hm => wedge_induction hm (by simp) (fun x y a b => ?_) fun s d v hv e => ?_⟩
  · rw [map_add, a, b]; split_ifs <;> simp
  · have : exteriorPowerSemilinearMap u i (ιMulti X.A i v) = t (∑ j, d j) • exteriorPowerSemilinearMap (τ E) i (ιMulti X.A i v) := by
      rw [powerSemilinearMap_iotaMulti, powerSemilinearMap_iotaMulti, ts, ← AlternatingMap.map_smul_univ]
      exact congrArg _ (funext fun j => hu _ _ (hv j))
    rw [AddMonoidHom.mk'_apply, LinearMap.map_smulₛₗ, this, smul_smul, map_smul, hw, hσ _ _ s.mem, smul_mul_assoc, ← ta, e]
    simp [τ, q, smul_tmul', hc, apply_ite (LinearMap.lsmul X.A (⋀[X.A]^i E)), DFunLike.ite_apply]

abbrev wedge (E : X.Mod) (i : ℕ) : X.Mod where
  carrier := ⋀[X.A]^i E
  deg := E.wedgeDeg i
  internal := isInternal_of_proj (E.iSup_wedgeDeg i) (E.exists_wedge_proj i)
  smul_mem := smul_mem_wedge

theorem wedge_map_mem (F : X.Mod) (u : ⋀[X.A]^i E →ₗ[X.A] F)
    (h : ∀ (d : Fin i → X.G) (v : Fin i → E), (∀ j, v j ∈ E.deg (d j)) → u (ιMulti X.A i v) ∈ F.deg (∑ j, d j)) (g x) (hx : x ∈ E.wedgeDeg i g) :
    u x ∈ F.deg g :=
  wedge_induction hx (by simp) (fun x y a b => by simpa using add_mem a b) fun s d v hv e => by rw [map_smul]; exact F.smul_mem' s.mem (h d v hv) e

@[simps] def wedgeMap (u : E ⟶ F) (i : ℕ) : E.wedge i ⟶ F.wedge i :=
  ⟨map i u.hom, wedge_map_mem (F.wedge i) _ (fun _ _ h => by rw [map_apply_ιMulti]; exact ιMulti_mem fun j => u.map_mem (h j)) _ _⟩

def wedgeZero (E : X.Mod) : E.wedge 0 ≅ X.O :=
  isoOf _ _ (zeroEquiv X.A E) (wedge_map_mem X.O (zeroEquiv X.A E).toLinearMap fun _ _ _ => by simpa using X.one_mem)

def wedgeOne (E : X.Mod) : E.wedge 1 ≅ E := isoOf _ _ (oneEquiv X.A E) (wedge_map_mem E (oneEquiv X.A E).toLinearMap fun _ _ h => by simpa using h 0)

def eulerClass (E : X.Mod) (l : X.Mod → B) : B := altSum l E.wedge

end Mod

theorem Map.univ_toPull (f : Map Y X) (M : Type) [AddCommGroup M] [Module X.A M] : Univ (f.toPull M) := ⟨f.span_toPull, fun v => ⟨_, f.descLin_toPull v⟩⟩

def Map.pullWedge (f : Map Y X) (E : X.Mod) (i : ℕ) : f.pull (E.wedge i) ≅ (f.pull E).wedge i :=
  f.pullIsoOf (E.wedge i) _ (exteriorPowerSemilinearMap (f.toPull E) i)
    (fun _ _ h => Mod.wedge_induction h (by simp) (fun x y a b => by simpa using add_mem a b) fun s d v hv e => by
      rw [LinearMap.map_smulₛₗ, powerSemilinearMap_iotaMulti, ← e, map_add, map_sum]
      exact Mod.smul_mem_wedge (E := f.pull E) (f.map_mem s.mem) (Mod.ιMulti_mem (E := f.pull E) fun j => f.toPull_mem (hv j)))
    (fun U h => ((f.univ_toPull E).univ_exteriorPower i).induction h (fun _ _ => add_mem) fun b _ => U.smul_mem b) (((f.univ_toPull E).univ_exteriorPower i).lift _)

@[simp] theorem Map.pullWedge_toPull (f : Map Y X) (x : ⋀[X.A]^i E) : (f.pullWedge E i).hom.hom (f.toPull _ x) = exteriorPowerSemilinearMap (f.toPull E) i x :=
  f.descLin_toPull ..

theorem IsoOn.wedge {u : E ⟶ F} (h : X.IsoOn S u.hom) (i : ℕ) : X.IsoOn S (Mod.wedgeMap u i).hom := fun x hx => by
  refine ((locPow F x.ideal.primeCompl i).bijective.of_comp_iff' _).1 ?_
  convert Bijective.comp ⟨exteriorPower.map_injective (n := i) (f := x.stalkMap u.hom) (h.stalkEquiv hx).symm (h.stalkEquiv hx).symm_comp,
    exteriorPower.map_surjective (h x hx).2⟩ (locPow E x.ideal.primeCompl i).bijective using 1
  exact funext (locPow_map _ _)

theorem Bundle.wedge (h : X.Bundle E) (i : ℕ) : X.Bundle (E.wedge i) :=
  have := h.finite
  ⟨inferInstance, fun x hx => have := h.flat.free hx; .of_linearEquiv (locPow E x.ideal.primeCompl i)⟩

theorem BundleOfRank.wedge (h : X.BundleOfRank E e) (i : ℕ) : X.BundleOfRank (E.wedge i) (e.choose i) := by
  refine ⟨h.toBundle.wedge i, fun x => (locPow E x.ideal.primeCompl i).finrank_eq.trans ?_⟩
  have := h.finite
  have := h.flat.free (Set.mem_univ x)
  rw [finrank_eq, ← h.rank x]

theorem BundleOfRank.null_wedge (h : X.BundleOfRank E e) (hi : e < i) : X.Null (E.wedge i) :=
  have := h.finite
  (E.wedge i).null_iff.2 <| Set.eq_empty_of_forall_notMem fun x =>
    ((h.wedge i).flat.freeRank_eq_zero trivial).1 (((h.wedge i).rank x).trans (Nat.choose_eq_zero_of_lt hi))

theorem _root_.RamanujanBound.Excess.onAll (E : X.Mod) [Module.Finite X.A E] : E.IsCoherentSupportedIn .univ := .of_finite (Set.subset_univ _)

namespace IsAdditive
variable (hl : IsAdditive .univ l)
include hl

theorem eulerClass_eq_sum (h : X.BundleOfRank E e) {n : ℕ} (hn : e < n) : E.eulerClass l = ∑ i ∈ .range n, (-1 : ℤ) ^ i • l (E.wedge i) :=
  altSum_eq_sum fun _ hi => hl.null (h.null_wedge (hn.trans_le hi))

variable [IsNoetherianRing X.A]

theorem eulerClass_congr [Module.Finite X.A E] (u : E ⟶ F) (h : X.IsoOn .univ u.hom) : E.eulerClass l = F.eulerClass l :=
  altSum_congr fun i => hl.of_isoOn (onAll _) _ (h.wedge i)

theorem wedge_zero (E : X.Mod) : l (E.wedge 0) = l X.O := (hl.of_bijective (onAll _) E.wedgeZero.inv (Mod.equiv E.wedgeZero.symm).bijective).symm

theorem eulerClass_zero (h : X.BundleOfRank E 0) : E.eulerClass l = l X.O := by simp [hl.eulerClass_eq_sum h one_pos, hl.wedge_zero]

theorem eulerClass_pull (f : Map X Y) (E : Y.Mod) [Module.Finite Y.A E] : (f.pull E).eulerClass l = E.eulerClass fun V => l (f.pull V) :=
  altSum_congr fun i => (hl.of_bijective (onAll _) (f.pullWedge E i).hom (Mod.equiv (f.pullWedge E i)).bijective).symm

end IsAdditive
end RamanujanBound.Variety
