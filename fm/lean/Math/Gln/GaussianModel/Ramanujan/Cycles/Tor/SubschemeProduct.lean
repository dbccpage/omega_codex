import Gln.GaussianModel.Ramanujan.Cycles.Tor.Product
import Gln.GaussianModel.Ramanujan.Cycles.Pushforward.Basic
import Gln.GaussianModel.Ramanujan.Cycles.ChangeOfCovering

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory Test Covering RightExact TensorProduct
variable {k : Type} [Field k] {X Y : Variety k} {Γ Γ' M M' N : Type} [Group Γ] [Group Γ'] [AddCommGroup M] [Module ℂ M] [AddCommGroup M']
  [Module ℂ M'] [AddCommGroup N] [Module ℂ N] {C : X.Covering Γ} {D : Y.Covering Γ} {ρ : Representation ℂ Γ M} {ρ' : Representation ℂ Γ M'}
  {τ : Representation ℂ Γ N} {c : X.Point → M}

namespace Tor
variable (f : Map Y X) [f.Onto] (V : X.Mod)

def tensorDirect : V.tensor (f.direct Y.O) ≅ f.direct (f.pull V) :=
  Mod.tensorIsoOf V (f.direct Y.O) (f.direct (f.pull V)) (letI := f.ring.toAlgebra; TensorProduct.comm X.A V Y.A) fun a b m hm (r : Y.A) hr => by
    have e : r • f.toPull V m = (letI := f.ring.toAlgebra; r ⊗ₜ[X.A] m) :=
      letI := f.ring.toAlgebra; congrArg (· ⊗ₜ[X.A] m) (mul_one r)
    have := (f.pull V).smul_mem' (l := f.deg (a + b)) (a := r) hr (f.toPull_mem hm) (by rw [map_add, add_comm])
    rw [e] at this
    exact this

theorem like_direct (i : ℕ) : Mod.Like .univ (V.tor (f.direct Y.O) i) (f.direct (f.tor V i)) := by
  obtain ⟨K, e, fl, -, -, -, r⟩ := V.exists_flat_chain
  let F : Y.Mod ⥤ X.Mod := ⟨fun N => f.direct N, fun u => f.directMap u, fun _ => rfl, fun _ _ => rfl⟩
  have : F.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  have iso {P Q : Y.Mod} {u : P ⟶ Q} (h : Y.IsoOn .univ u.hom) : X.IsoOn .univ (f.directMap u).hom := by
    obtain ⟨a, b⟩ := (Mod.isoOn_univ u).1 h
    have z {N : Y.Mod} (n : Y.Null N) : Disjoint .univ (X.supp (f.direct N)) := Set.univ_disjoint.2 (f.null_direct n).supp_eq
    exact .mk (ExactOn.inj (f := (f.directMap (P.incl u.hom.ker)).hom) (.of_exact (LinearMap.exact_subtype_ker_map u.hom)) (z a))
      (ExactOn.surj (g := (f.directMap (Q.toQuot u.hom.range)).hom) (.of_exact (LinearMap.exact_map_mkQ_range u.hom)) (z b))
  obtain ⟨P, p, q, hp, hq⟩ := (r _).like_tor (T := f.rightExact) (Set.mapsTo_univ _ .univ) (fun n => acyclic_of_flat (fl n)) i
  have comm {V W : X.Mod} (u : V ⟶ W) :
      (tensorDirect f V).hom ≫ f.directMap (f.pullMap u) = Mod.tensorMap u (𝟙 _) ≫ (tensorDirect f W).hom :=
    Mod.hom_injective (TensorProduct.ext' fun _ _ => rfl)
  let u : (K.tensor (f.direct Y.O)).Hom ((K.pull f).map F) :=
    ⟨fun n => (tensorDirect f (K.obj n)).hom, fun n m => congrArg (fun u => u.hom m) (comm (K.d n))⟩
  exact ((r _).like_tor (Set.mapsTo_univ ..) (fun n => acyclic_of_flat (fl n)) i).trans <|
    (u.like (fun n => .of_bijective (Mod.equiv (tensorDirect f (K.obj n))).bijective) i).trans <|
    .trans (.of_iso ((K.pull f).nonempty_iso_map F (fun _ _ => id) i).some) ⟨_, f.directMap q, f.directMap p, iso hq, iso hp⟩

end Tor

@[simps] def Internal.along (β : Internal ρ ρ' τ) (C : X.Covering Γ) (c : X.Point → M) (h : C.Z ⊆ C.dom ρ c) : LocalSystemAddMap C ρ' C τ :=
  ⟨fun x => (β.map (c x)).toAddMonoidHom, le_rfl, fun m z l => by simp [β.equivariant, ← (h z).2 _ l]⟩

variable [X.Projective] [Y.Projective] [C.Smooth]

theorem Covering.Hom.pull_recolour {C' : X.Covering Γ'} {D' : Y.Covering Γ'} {ρ' : Representation ℂ Γ' M'} [C'.Smooth] (f : D.Hom C)
    (f' : D'.Hom C') (e : f'.toMap = f.toMap) (R : LocalSystemAddMap C ρ C' ρ') (R' : LocalSystemAddMap D ρ D' ρ')
    (h : ∀ y ∈ D.Z, ∀ m, R'.map y m = R.map (f.pt y) m) (t : C.Test ρ) : f'.pull (recolour R t) = recolour R' (f.pull t) := by
  induction t using Test.induction with
  | zero => simp only [map_zero]
  | add _ _ a b => simp only [map_add, a, b]
  | of c _ V _ _ o =>
    have fin := f'.finOn_tor (o.mono R.dom_subset)
    rw [recolour_of R o, f.pull_of o, f'.pull_of (o.mono R.dom_subset), map_altSum _ ((f.finOn_tor o).zero (isAdditive_of ..))]
    rw [e] at fin ⊢
    refine altSum_congr fun n => ?_
    rw [recolour_of R' ((f.finOn_tor o).each n)]
    exact (of_congr (fin.each n) fun y m => h y (((f.finOn_tor o).each n).supp m).1 _).symm

namespace Internal
variable (β : Internal ρ ρ' τ) (f : D.Hom C) [f.Onto]

theorem push_mul (h : ∀ y, y ∈ D.dom ρ (c ∘ f.pt)) (t : C.Test ρ') :
    β.mul (f.push (D.of ρ (c ∘ f.pt) Y.O)) t = f.push (recolour (β.along D (c ∘ f.pt) fun y _ => h y) (f.pull t)) := by
  have O : Y.O.IsCoherentSupportedIn (D.dom ρ (c ∘ f.pt)) := .of_finite fun y _ => h y
  induction t using Test.induction with
  | zero => simp only [map_zero]
  | add _ _ a b => simp only [map_add, a, b]
  | of c' _ V _ _ o =>
    have fin := f.finOn_tor o
    rw [f.push_of O, ← β.mul_comm, β.flip.mul_of o (f.on_direct O), f.pull_of o, map_altSum _ (fin.zero (isAdditive_of ..)),
      map_altSum f.push (fin.zero ((isAdditive_of ..).map _))]
    refine altSum_congr fun n => ?_
    rw [recolour_of _ (fin.each n), (Tor.like_direct f.toMap V n).apply_eq (isAdditive_of ..) ((β.flip.finOn_tor o (f.on_direct O)).each n)]
    exact (f.push_of (c := fun x => β.map (c x) (c' x)) ((fin.each n).mono fun y m => β.inter_dom ⟨h y, m⟩)).symm

theorem gen_mul {z : X.Point} (hz : z ∈ C.Z) (e : RingHom.ker f.ring = z.ideal) (m : M) (R : LocalSystemAddMap D ρ' D τ)
    (hR : ∀ y m', R.map y m' = β.map (C.spread ρ z m (f.pt y)) m') (t : C.Test ρ') : β.mul (C.gen ρ z m) t = f.push (recolour R (f.pull t)) := by
  have h (y) : y ∈ D.dom ρ (C.spread ρ z m ∘ f.pt) :=
    f.preimage_dom (isUpperSet_dom (Point.le_def.2 (e.ge.trans (Map.Onto.ker_le f.toMap y))) (mem_dom_spread hz m))
  obtain rfl : R = β.along D _ fun y _ => h y := by cases R; unfold along; congr; ext y m'; exact hR y m'
  rw [← β.push_mul f h, gen_eq_of hz, ← f.push_quot (J := ⊥) e.symm fun y _ => h y,
    (isAdditive_of ..).of_bijective (V := Y.O) (.of_finite fun y _ => h y) (Y.O.toQuot (⊥ : Ideal Y.A)) (Submodule.quotEquivOfEqBot _ rfl).symm.bijective]

end Internal
end RamanujanBound.Variety
