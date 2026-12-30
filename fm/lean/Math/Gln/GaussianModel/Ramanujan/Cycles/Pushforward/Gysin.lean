import Gln.GaussianModel.Ramanujan.Cycles.Pushforward.ExcessIntersection
import Gln.GaussianModel.Ramanujan.Cycles.Pushforward.DerivedComparison
import Gln.GaussianModel.Ramanujan.Cycles.ChangeOfCovering
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.InverseImage

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory Test Gysin
variable {k : Type} [Field k] {X Y W Y' : Variety k} {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] {C : X.Covering Γ} {D : Y.Covering Γ}
  {E : W.Covering Γ} {D' : Y'.Covering Γ} {ρ : Representation ℂ Γ M} {s : X.Form}

def Map.directFunctor (f : Map Y X) [f.Onto] : Y.Mod ⥤ X.Mod where
  obj V := f.direct V
  map := f.directMap

theorem Map.isExact_direct (f : Map Y X) [f.Onto] : IsExact f.directFunctor := ⟨id, fun _ _ => id⟩

namespace Covering.Hom
variable [X.Projective] [W.Projective]

section
variable {f : D.Hom C} {f' : D'.Hom E} {g : E.Hom C} {g' : D'.Hom D}

theorem IsDivisor.acyclic_direct [i : f.Onto] (h : f.IsDivisor s) (r : W.InjOn E.Z (LinearMap.lsmul W.A W.A (g.ring s.val))) (F : Y.Mod)
    (fr : Module.Free Y.A F) : g.Acyclic E.Z (f.direct F) := by
  let u : X.O ⟶ f.direct Y.O := f.toDirect f.ring.toSemilinearMap fun _ _ => f.map_mem
  have key : g.Acyclic E.Z (f.direct Y.O) := by
    refine acyclic_of_exactOn (X.O.mulTwist s (-s.deg) 0 ≫ X.O.twistZero.hom) u h.injOn (fun x z => ?_) i.surjective (fun _ => g.mem_Z.1)
      (RightExact.acyclic_of_flat .self) (RightExact.acyclic_of_flat .self) ?_
    · obtain ⟨t, n, d⟩ := h.exists_form z
      refine Point.exact_iff.2 ⟨fun (a : X.A) => ⟨_, n, ?_⟩, fun a e => ⟨_, n, (d.dvd e).imp fun _ => .symm⟩⟩
      show f.ring t.val * f.ring (s.val * a) = 0
      rw [← map_mul, ← mul_assoc, map_mul, d.zero, zero_mul]
    · have e : g.pullStructureSheafIso.hom.hom ∘ₗ g.pullLin (LinearMap.lsmul X.A X.A s.val) = LinearMap.lsmul W.A W.A (g.ring s.val) ∘ₗ g.pullStructureSheafIso.hom.hom :=
        Map.Pull.ext _ fun a => (g.pullStructureSheafIso_toPull _).trans ((map_mul ..).trans (congrArg (_ * ·) (g.pullStructureSheafIso_toPull a).symm))
      exact .of_comp (g := g.pullStructureSheafIso.hom.hom) (f := g.pullLin (LinearMap.lsmul X.A X.A s.val)) (e ▸ r.comp (.of_injective (Mod.equiv g.pullStructureSheafIso).injective))
  classical
  let e := (Module.Free.chooseBasis Y.A F).repr ≪≫ₗ finsuppLEquivDirectSum Y.A Y.A _
  exact g.acyclic_of_sum (fun _ => key) { e.toAddEquiv with map_smul' a := e.map_smul (f.ring a) }

variable [Y.Projective] [Y'.Projective] [C.Smooth] [D.Smooth]

theorem IsDivisor.pull_push_square (h : f.IsDivisor s) (h' : f'.IsDivisor (g.form s)) (e : f.toMap.comp g'.toMap = g.toMap.comp f'.toMap)
    (t : D.Test ρ) : g.pull (f.push t) = f'.push (g'.pull t) := by
  have i := h.toOnto
  have i' := h'.toOnto
  have er (a) : g'.ring (f.ring a) = f'.ring (g.ring a) := congr(($e).ring a)
  let u (F : Y.Mod) : f.Direct F →ₛₗ[g.ring] f'.Direct (g'.toMap.pull F) :=
    ⟨(g'.toPull F).toAddHom, fun a v => ((g'.toPull F).map_smulₛₗ (f.ring a) v).trans (congrArg (· • _) (er a))⟩
  let θ (F : Y.Mod) := g.pullDesc (f.direct F) (f'.direct (g'.toMap.pull F)) (u F) fun d _ m =>
    (g'.toMap.pull F).mem_of_eq (g'.toPull_mem (M := F) m) congr(($e).deg d)
  have hθ (F : Y.Mod) (v) : θ F (g.toPull _ v) = u F v := g.descLin_toPull ..
  have iso (F : Y.Mod) : W.IsoOn E.Z (θ F).hom := by
    refine .mk (injOn_iff.2 fun x z m e => ?_) (.of_surjective fun v => ?_)
    · let v : F →ₛₗ[g'.ring] f'.Pull (g.Pull (f.Direct F)) :=
        ⟨(f'.toPull _).toAddHom.comp (g.toPull (f.Direct F)).toAddHom, i.surjective.forall.2 fun a (m : f.Direct F) => by
          rw [er]; exact (congrArg (f'.toPull _) ((g.toPull _).map_smulₛₗ a m)).trans ((f'.toPull _).map_smulₛₗ ..)⟩
      have inv : g'.descLin v (f'.ofDirect (g'.toMap.pull F) (θ F m)) = f'.toPull _ m := by
        clear e
        induction m using Map.Pull.induction with
        | of m => rw [hθ]; exact g'.descLin_toPull v m
        | add _ _ a b => simp only [map_add, a, b]
        | smul _ _ a => simp only [map_smulₛₗ, RingHom.id_apply, a]
      obtain ⟨t, n, d⟩ := h'.exists_form z
      obtain ⟨r, nr, dr⟩ := h.exists_form (g.mem_Z.1 z)
      obtain ⟨w, hw⟩ := d.exists_smul (m := m) (by rw [← inv, e, map_zero, map_zero])
      have : LinearMap.lsmul W.A (g.Pull (f.Direct F)) (g.ring (r.val * s.val)) = 0 := Map.Pull.ext _ fun m => by
        have : (r.val * s.val) • m = 0 := (f.ofDirect_bijective F).1 (by rw [map_smulₛₗ, dr.zero, zero_smul, map_zero])
        rw [LinearMap.lsmul_apply, ← map_smulₛₗ, this, map_zero, LinearMap.zero_apply]
      refine ⟨_, x.isPrime.mul_notMem (mt (g.mem_pt r.mem).2 nr) n, ?_⟩
      rw [mul_smul, hw, smul_smul, Map.form_val, ← map_mul]
      exact congr($this w)
    · exact Map.Pull.induction g'.toMap (M := F) (C := (· ∈ (θ F).hom.range)) (fun m => ⟨_, hθ F m⟩) (fun _ _ => add_mem)
        (i'.surjective.forall.2 fun b _ => (θ F).hom.range.smul_mem b) v
  have like := f.isExact_direct.like_tor (T := g.rightExact) (T' := g'.rightExact) f'.isExact_direct
    ⟨θ, fun F G w => g.pull_ext fun m => (hθ G _).trans (congrArg (f'.directMap (g'.pullMap w)).hom (hθ F m)).symm⟩ iso (h.acyclic_direct h'.injOn)
  induction t using f.push_induction with
  | of c V o =>
    have b := g'.finOn_tor o
    rw [f.push_of o, g.pull_of (f.on_direct o), g'.pull_of o, map_altSum _ (b.zero (D'.isAdditive_of ρ _))]
    rw [show (c ∘ f.pt) ∘ g'.pt = (c ∘ g.pt) ∘ f'.pt by ext; simp only [Function.comp_apply, ← Map.pt_comp, e]] at b ⊢
    refine altSum_congr fun n => ?_
    obtain ⟨N, l, l'⟩ := like V n
    have oN := l.on (b.each n)
    rw [l.apply_eq (D'.isAdditive_of ρ _) (b.each n), f'.push_of oN]
    exact l'.apply_near (E.isAdditive_of ρ _) (fun P o d => of_null (P.null_iff.2 (d.eq_bot_of_ge fun _ m => (o.supp m).1)))
      ((g.finOn_tor (f.on_direct o)).each n) (f'.on_direct oN)
  | _ => simp only [map_zero, map_add, *]

theorem IsDivisor.baseChange (h : f.IsDivisor s) (h' : f'.IsDivisor (g.form s)) (e : f.toMap.comp g'.toMap = g.toMap.comp f'.toMap) (t : D.Test ρ) :
    g.pull (f.gysin s.deg t) = f'.gysin (g.deg s.deg) (g'.pull t) :=
  (map_todd _ (g.pull_twist · _) _).trans (congrArg (todd _) (h.pull_push_square h' e t))

end

variable [Y.Projective] (f : D.Hom C) [f.Onto]

theorem pull_push_eq_zero [C.Smooth] (g : E.Hom C) (h : ∀ y ∈ D.Z, ∀ w, f.pt y ≠ g.pt w) (t : D.Test ρ) : g.pull (f.push t) = 0 := by
  induction t using f.push_induction with
  | of c V o =>
    rw [f.push_of o]
    refine g.pull_of_eq_zero (f.on_direct o) fun w m => ?_
    obtain ⟨y, m, e⟩ := (f.supp_direct V).le m
    exact h y (o.supp m).1 w e
  | _ => simp [*]

theorem pull_gysin_eq_zero [C.Smooth] (g : E.Hom C) (h : ∀ y ∈ D.Z, ∀ w, f.pt y ≠ g.pt w) (d : X.G) (t : D.Test ρ) : g.pull (f.gysin d t) = 0 := by
  rw [gysin_apply, map_todd _ (g.pull_twist · _), f.pull_push_eq_zero g h, map_zero]

variable {Γ' M' : Type} [Group Γ'] [AddCommGroup M'] [Module ℂ M'] {C' : X.Covering Γ'} {D' : Y.Covering Γ'} {ρ' : Representation ℂ Γ' M'}
  (f' : D'.Hom C') (R : LocalSystemAddMap C ρ C' ρ') (S : LocalSystemAddMap D ρ D' ρ')

theorem recolour_push (e : f'.toMap = f.toMap) (h : ∀ y ∈ D.Z, S.map y = R.map (f.pt y)) (t : D.Test ρ) :
    recolour R (f.push t) = f'.push (recolour S t) := by
  have : f'.Onto := e ▸ ‹_›
  obtain ⟨a, z, rfl⟩ := exists_sum_gen ((below_eq_top Y.dim.lt_succ_self).ge (Submodule.mem_top (x := t)))
  simp only [map_finsuppSum]
  refine Finsupp.sum_congr fun y m => ?_
  have z := (z y m).1
  rw [push_gen, recolour_gen _ z, recolour_gen _ (f.mem_Z.1 z), push_gen, e, h y z]

theorem recolour_gysin (e : f'.toMap = f.toMap) (h : ∀ y ∈ D.Z, S.map y = R.map (f.pt y)) (d : X.G) (t : D.Test ρ) :
    recolour R (f.gysin d t) = f'.gysin d (recolour S t) := by
  rw [gysin_apply, gysin_apply, recolour_todd, f.recolour_push f' R S e h]

end Covering.Hom
end RamanujanBound.Variety
