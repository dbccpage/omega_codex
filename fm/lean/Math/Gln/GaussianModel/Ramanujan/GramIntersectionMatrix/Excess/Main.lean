import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Excess.Tor
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.ClosedSubscheme
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.EulerCharacteristic
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.VarietyConstructions
import Gln.GaussianModel.Ramanujan.Variety.Smooth.PerfectSheaves

noncomputable section
namespace RamanujanBound
open Function CategoryTheory Variety Excess
variable {k : Type} [Field k] {X V W : Variety k} (f : Map V X) (J : Ideal X.A) [X.Homog J] {m c : ℕ}

theorem Excess.exists_form_retraction [IsNoetherianRing X.A] {N : X.Mod} [Module.Finite X.A N] {T : Submodule X.A N} [N.Homog T] {x : X.Point}
    (h : ∃ a ∉ x.ideal, ∃ r : N →ₗ[X.A] T, ∀ t : T, r t = a • t) : ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ r : N →ₗ[X.A] T, r ∘ₗ T.subtype = s.val • .id := by
  obtain ⟨a, ha, r, e⟩ := h
  obtain ⟨g, hg⟩ := not_forall.1 fun h => ha (X.O.mem_of_proj_mem (S := x.ideal) h)
  let H := (N.sub T).ihom (N.sub T)
  have one : LinearMap.id ∈ H.deg 0 := fun _ _ h => by rwa [add_zero]
  refine ⟨⟨g, _, X.O.proj_mem g a⟩, hg, (N.ihom (N.sub T)).proj g r, (Mod.proj_hom (Mod.ihomMap (N.incl T) (𝟙 (N.sub T))) g r).symm.trans ?_⟩
  refine (congrArg (H.proj g) (LinearMap.ext e : _ = a • LinearMap.id)).trans ((H.proj_smul_right one g a).trans ?_)
  rw [sub_zero]

variable {J} in
theorem Excess.bundle_ideal [X.Projective] (h : X.IsLocalCompleteIntersectionOf J m) (z : ∀ a ∈ J, f.ring a = 0) : V.BundleOfRank (f.pull (X.O.sub J)) m :=
  (h.conormal.pull (f.toCut J z)).of_equiv (Mod.equiv ((X.cutMap J).pullComp (X.O.sub J) (f.toCut J z) (f.cutMap_toCut J z))).symm

namespace Variety.Map

def toIdeal : f.pull (X.O.sub J) ⟶ V.O.sub (J.map f.ring) := Mod.lift (f.fromIdeal J) _ fun x => (f.range_fromIdeal J).le ⟨x, rfl⟩

@[simp] theorem toIdeal_toPull (a : J) : (f.toIdeal J (f.toPull _ a)).1 = f.ring a := f.fromIdeal_toPull J a
theorem toIdeal_surjective : Surjective (f.toIdeal J).hom := fun a => Exists.imp (fun _ => Subtype.ext) ((f.range_fromIdeal J).ge a.2)

theorem exact_toIdeal : Exact (f.fromIdeal J).hom.ker.subtype (f.toIdeal J).hom := fun x =>
  Subtype.ext_iff.trans ((f.fromIdeal J).hom.exact_subtype_ker_map x)

abbrev excess (w : Map W V) : W.Mod := Mod.ker (w.pullMap (f.toIdeal J))

def toExcess (w : Map W V) : w.pull (Mod.ker (f.fromIdeal J)) ⟶ f.excess J w :=
  Mod.lift (w.pullMap (Mod.incl ..)) _ (w.pullLin_exact (f.exact_toIdeal J) (f.toIdeal_surjective J)).apply_apply_eq_zero

variable {J} [X.Projective] [V.Projective]

theorem isoOn_toExcess (hV : V.IsLocalCompleteIntersectionOf (J.map f.ring) c) (w : Map W V) (z : ∀ a ∈ J.map f.ring, w.ring a = 0) :
    W.IsoOn .univ (f.toExcess J w).hom := by
  refine .mk (injOn_iff.2 fun y _ t e => ?_) (.of_surjective fun x =>
    Exists.imp (fun _ => Subtype.ext) ((w.pullLin_exact (f.exact_toIdeal J) (f.toIdeal_surjective J) x).1 x.2))
  have r : Reg (w.pt y).ideal (f.fromIdeal J).hom.range c :=
    f.range_fromIdeal J ▸ hV.reg (w.le_pt.2 (Ideal.map_le_iff_le_comap.2 fun a ha => by simp [z a ha]))
  obtain ⟨s, hs, r, h⟩ := exists_form_retraction (N := f.pull (X.O.sub J)) (r.exists_retraction (f.fromIdeal_comm J))
  have : w.pullLin r ∘ₗ w.pullLin (f.fromIdeal J).hom.ker.subtype = w.ring s.val • .id := by rw [← pullLin_comp, h]; ext; simp
  exact ⟨_, (w.mem_pt s.mem).not.1 hs, (LinearMap.congr_fun this t).symm.trans ((congrArg (w.pullLin r ·.1) e).trans (map_zero _))⟩

variable [W.Projective] (hX : X.IsLocalCompleteIntersectionOf J m) (hV : V.IsLocalCompleteIntersectionOf (J.map f.ring) c)
include hX hV

theorem bundle_excess (w : Map W V) (z : ∀ a ∈ J, w.ring (f.ring a) = 0) : W.BundleOfRank (f.excess J w) (m - c) :=
  .kernel (.of_injective (Submodule.subtype_injective _)) (.of_exact (w.pullMap (f.toIdeal J)).hom.exact_subtype_ker_map)
    (.of_surjective (w.pullLin_surjective (f.toIdeal_surjective J))) ((bundle_ideal (f.comp w) hX z).of_equiv (Mod.equiv (f.pullComp (X.O.sub J) w rfl)))
    (bundle_ideal w hV fun _ h => Ideal.map_le_iff_le_comap (K := RingHom.ker w.ring) |>.2 z h)

theorem isoOn_pull_excess (g : Map W (V.cut (J.map f.ring))) :
    ∃ u : g.pull (f.excess J (V.cutMap _)) ⟶ f.excess J ((V.cutMap _).comp g), W.IsoOn .univ u.hom := by
  have z (a) : a ∈ J.map f.ring → (V.cutMap (J.map f.ring)).ring a = 0 := Ideal.Quotient.eq_zero_iff_mem.2
  generalize V.cutMap (J.map f.ring) = w at z ⊢
  let e (M : V.Mod) := w.pullComp M g rfl
  have nat {M N : V.Mod} (u : M ⟶ N) : g.pullMap (w.pullMap u) ≫ (e N).inv = (e M).inv ≫ (w.comp g).pullMap u := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact pull_ext _ fun m => (congrArg (g.pullMap (w.pullMap u)).hom (w.pullComp_toPull M g rfl m)).trans (w.pullComp_toPull N g rfl (u m)).symm
  let u := g.pullMap (Mod.incl _ (w.pullMap (f.toIdeal J)).hom.ker) ≫ (e _).inv
  have zero : u ≫ (w.comp g).pullMap (f.toIdeal J) = 0 := by
    rw [Category.assoc, ← nat]
    exact g.pull_ext fun x => (congrArg ((e _).inv.hom.comp (g.toPull _)) x.2).trans (map_zero _)
  have i := (f.isoOn_toExcess hV w z).surj.pull g
  refine ⟨Mod.lift u _ fun x => congr(($zero).hom x), .of_comp_right ?_ i⟩
  convert (f.isoOn_toExcess hV (w.comp g) fun a h => by simp [z a h]).comp
    (.of_bijective (f := (e (Mod.ker (f.fromIdeal J))).inv.hom) (Mod.equiv (e _).symm).bijective) using 1
  refine LinearMap.ext fun x => Subtype.ext (Eq.trans ?_ congr($(nat (Mod.incl _ (f.fromIdeal J).hom.ker)).hom x))
  exact congrArg (e _).inv.hom (LinearMap.congr_fun (g.pullLin_comp (f.toExcess J w).hom (Submodule.subtype _)) x).symm

theorem euler_tor (d : V.G) :
    altSum (·.euler d) (f.tor (X.O.quot J)) = (f.excess J (V.cutMap (J.map f.ring))).eulerClass (·.euler d) := altSum_congr fun n => by
  obtain ⟨P, u, v, hu, hv⟩ := f.like_tor_wedge hX hV n
  let e := (V.cutMap (J.map f.ring)).pullWedge (Mod.ker (f.fromIdeal J)) n
  rw [← Mod.euler_congr v hv, Mod.euler_congr u hu,
    ← Mod.euler_congr _ ((f.isoOn_toExcess hV (V.cutMap (J.map f.ring)) fun _ => Ideal.Quotient.eq_zero_iff_mem.2).wedge n),
    ← Mod.euler_congr e.hom (.of_bijective (Mod.equiv e).bijective)]
  exact ((Mod.same_cut _ _).euler d).symm

end Variety.Map
end RamanujanBound
