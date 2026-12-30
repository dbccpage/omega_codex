import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Frobenius.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Frobenius.DirectImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.WideRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.ModuleExtension
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.MixedModules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.BaseSections

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Tests.Filtration
open GaussianFoundations.Laurent (UltraPower)
open GenericFibreTheory.Rational (Spaces)
open Grand.Limit (Divisors)
open Language.Thick (coh)
open Diagonal (secs termwise)
open _root_.FormsAsCovers.Summit.Diagonal.Seeds (twice_mk)

variable {P P' ι R : Type} [Divisors P] [Divisors P'] [Fintype ι] [Ring R] [BigLength R] {d d' : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'}

section
variable {pull : (P → ℝ) → P' → ℝ} (g : X.Hom X' pull) {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} (dom : pull H.1 ∈ Deg H')

theorem up_mem_sections_pull {D s} (m : s ∈ secs X D) : g.up s ∈ secs X' (pull D) := by
  obtain e | ⟨E, c, l, h⟩ := m
  · rw [(map_eq_zero_iff _ (termwise X).injective).1 e, map_zero]; exact zero_mem _
  exact Diagonal.sections_mono₂ (g.isPull.monotone l) (g.up_mem c (.inr ⟨E, c, le_rfl, h⟩))

abbrev SecMod.restrict (M : SecMod R X' H') : SecMod R X H :=
  have mem {a b : Deg H} {s} (m : s ∈ secs X ↑(b - a)) : g.up s ∈ secs X' ↑(g.isPull.deg dom b - g.isPull.deg dom a) := by rw [← map_sub]; exact up_mem_sections_pull g m
  { obj a := M.obj (g.isPull.deg dom a)
    act _ _ s := M.act _ _ (g.up s)
    one _ := (congrArg _ (map_one g.up)).trans (M.one _)
    add u v := (congrArg _ (map_add g.up ..)).trans (M.add (mem u) (mem v))
    mul u v := (congrArg _ (map_mul g.up ..)).trans (M.mul (mem u) (mem v)) }

end

namespace Product.Frobenius
variable {f : Product ι X X'} {r : ℚ} (F : f.Frobenius r) {H H' : (Summit.convex P').Convex} (dom : H.1 ∘ f.stretch r ∈ Deg H')

theorem up_pull (s) : F.hom.up (f.pull s) = f.pull s := by
  obtain ⟨s, rfl⟩ := mk₂_surjective s
  have k : f.pull (mk₂ s) = _ := twice_mk f.hom.change.hom s
  rw [k]; exact (twice_mk ..).trans (congrArg _ (funext fun _ => F.old _))

theorem up_new (w) : F.hom.up (X'.self.embed (f.x w)) = X'.self.embed (f.x (r • w)) :=
  (twice_mk F.hom.change.hom fun _ => f.x w).trans (congrArg X'.self.embed (F.new w))

def self : F.hom.Extends X'.self.change X'.self.change := ⟨F.hom.change.hom, fun a => (F.hom.change.const a).trans (congrArg _ (F.const a)), fun _ => rfl⟩

theorem thin_eq [f.IsPerfect] (ne : r ≠ 0) {Y : X'.Over} {E : Y.Cx H'} {Q : (F.hom.under Y).Cx H} (k : (F.hom.same Y).IsDirect dom E Q) (h g) :
    thin (injective (F.hom.under Y) H) h g Q = thin (injective Y H') (F.hom.isPull.deg dom h) (F.hom.isPull.deg dom g) E := k.thin_eq h fun s m unit => by
  have G := f.frobenius (inv_ne_zero ne)
  let e : G.hom.Extends Y.change (F.hom.under Y).change := ⟨.id _, fun _ => rfl, fun a => congrArg Y.change.hom (F.cancel G (mul_inv_cancel₀ ne) a).symm⟩
  have same : e.ring s = s := funext fun n => by
    obtain ⟨t, e⟩ := UltraPower.mk_surjective _ (s n)
    change UltraPower.map _ _ (s n) = _
    rw [← e]; exact UltraPower.map_mk ..
  refine ⟨s, ?_, unit, same⟩
  have k : e.ring s ∈ (F.hom.under Y).all.sec ((g.1 ∘ f.stretch r) ∘ f.stretch r⁻¹) := e.mem_sec m
  rwa [same, show (g.1 ∘ f.stretch r) ∘ f.stretch r⁻¹ = g.1 from funext fun p => by simp [f.stretch_stretch, ne]] at k

variable (M : SecMod R X' H')

def groundIso : (F.self.map dom).res M.ground ≅ (M.restrict F.hom dom).ground := Axes.Hom.isoMk' (fun _ => .refl _) fun a b x m => by
  obtain ⟨s, n, rfl⟩ := exists_of m
  have k : F.self.ring s ∈ X'.self.all.sec ↑(F.hom.isPull.deg dom b - F.hom.isPull.deg dom a) := by rw [← map_sub]; exact F.self.mem_sec n
  have left : ((F.self.map dom).res M.ground).act a b (X'.self.all.of (b - a) s) = M.act _ _ (X'.self.fn (F.self.ring s)) :=
    ((F.self.map dom).res_act _ n).trans ((GrMod.mk'_act (of_mem ..)).trans (congrArg (M.act _ _ <| X'.self.fn ·) (value_of k)))
  have right : (M.restrict F.hom dom).ground.act a b (X'.self.all.of (b - a) s) = M.act _ _ (X'.self.fn (F.self.ring s)) :=
    (GrMod.mk'_act m).trans (congrArg (M.act _ _) ((congrArg (F.hom.up <| X'.self.fn ·) (value_of n)).trans (UltraPower.map_mk ..)))
  simp only [Iso.refl_hom]
  first
  | exact (Category.comp_id _).trans ((left.trans right.symm).trans (Category.id_comp _).symm)
  | exact (Category.id_comp _).trans ((right.trans left.symm).trans (Category.comp_id _).symm)

variable {M} in
theorem isNear {E Q h h' η} (n : IsNear M.ground E h' η (X'.self.all.rich H')) (k : F.self.IsDirect dom E Q) (le : Grand.Limit.IsConvex (h'.1 - h.1 ∘ f.stretch r)) :
    IsNear (M.restrict F.hom dom).ground Q h η (X'.self.all.rich H) := by
  obtain ⟨⟨Z, u, v, l⟩, ⟨i⟩⟩ := And.intro n (k.iso 0)
  let res {A B : GrMod (X'.self.all.deg H') (Spaces R)} (u : A ⟶ B) : (F.self.map dom).res A ⟶ (F.self.map dom).res B := ⟨fun _ => u.app _, fun _ _ _ => u.comm ..⟩
  have keep {A B C : GrMod (X'.self.all.deg H) (Spaces R)} (u : A ⟶ B) (i : B ≅ C) (a) : isoError ((u ≫ i.hom).app a) = isoError (u.app a) := by
    have : IsIso (i.hom.app a) := ((GrMod.eval _ _ a).mapIso i).isIso_hom
    rw [isoError_eq, isoError_eq, GrMod.comp_app, rank_comp_mono, len_congr (asIso (i.hom.app a))]
  refine ⟨_, res u ≫ (F.groundIso dom M).hom, res v ≫ i.symm.hom, fun a m => ?_⟩
  rw [keep, keep, k.irreg_eq]
  exact l _ (.mono (h := F.hom.isPull.deg dom h) (Model.Hom.Extends.dom_deg (f := F.hom) dom X'.self m) (by exact le))

end Product.Frobenius

example {r : ℚ} (ne : r ≠ 0) : X.line.line.Hom X.line.line (· ∘ fun p => ((p.1.1, r * p.1.2), r * p.2)) := ((Product.refl X).line.line.frobenius ne).hom

example : (Product.refl X).line.line.line.line.IsPerfect := inferInstance

end FormsAsCovers.Summit.Far.Line
