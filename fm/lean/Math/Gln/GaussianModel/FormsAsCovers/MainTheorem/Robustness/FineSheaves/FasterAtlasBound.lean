import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Polytope.DirectImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.DeepSheafBounds

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Fibres.Polytope
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Finset FormsAsCovers.Summit.Transport
open FormsAsCovers.Language.Thick (coh)
open FormsAsCovers.Summit.Transport.Frame (rowModuleFunctor rowsOf points pointsIso)
open Grand.Limit (Divisors IsConvex)

variable {P I : Type} [Divisors P] {d : ℕ} {X X' : Summit.Model P d} {H : (convex P).Convex} (f : X.Hom X' id)

set_option maxHeartbeats 800000 in
theorem exists_slower {Y : X'.Over} {E : Y.Cx H} {D} {h : Deg H} (fine : IsFine D h E) (am : IsAmple (X.self.all.rich H) h) (pos : ∀ Z ∈ D, 0 ≤ Z) :
    ∃ F : (f.under Y).Cx H, F.obj.chi = E.obj.chi ∧ IsFine D h F ∧ Transport.size h F = Transport.size h E ∧ ∀ θ, thinAt h θ F ≤ thinAt h θ E := by
  have dom : id H.1 ∈ Deg H := ((convex P).polar H).2
  replace am : IsAmple ((f.under Y).all.rich H) h := am
  let φ := (f.same Y).map dom
  obtain ⟨F, rows, iso⟩ : ∃ F : (f.under Y).Cx H, (∀ a, F.obj.hl a = E.obj.hl a) ∧ _ := exists_direct am ((f.same Y).isProper dom).axes E
  have up {a} (k : Dom ((f.under Y).all.rich H) h a) : Dom (Y.all.rich H) h (f.isPull.deg dom a) := k
  have thin (θ) : thinAt h θ F ≤ thinAt h θ E := thin_le_of (thin_nonneg ..) fun y ⟨g, s, m, unit, e⟩ mem => by
    refine le_of_eq_of_le ?_ (loss_le_thin (U := injective Y H) (g := θ • h) (s := φ.alg y) ⟨_, _, φ.mem m, unit.map _, e ▸ (φ.alg_of m).symm⟩ (φ.alg_mem _ _ mem))
    rw [loss_eq_sum, loss_eq_sum]
    refine Finset.sum_congr rfl fun n _ => (hasSum_lossAt ..).unique ((hasSum_lossAt ..).congr_fun fun j => ?_)
    exact (isoError_iso (iso j).some ..).trans (congrArg isoError (GrMod.restrict_act _ _ _ _ (by simpa using mem)))
  have lies : Transport.IsOver (Y := f.under Y) D {g | Dom ((f.under Y).all.rich H) h g} (coh 0 F) := by
    refine ⟨⟨rowsOf F, ⟨fun _ => (pointsIso _).inv.app _, fun _ _ _ => (pointsIso _).inv.naturality _⟩, fun a k => ⟨((pointsIso _).app _).isIso_inv.epi_of_iso, ?_⟩⟩, fun Z i a p b q e => ?_⟩
    swap
    · refine le_antisymm (le_of_le_of_eq (rank_le_of_mono (((GrMod.eval _ _ a).mapIso (iso 0).some).hom) ((GrMod.eval _ _ b).mapIso (iso 0).some).hom ((iso 0).some.hom.comm ..)) ?_) (rank_nonneg _)
      exact .trans (congrArg rank ((GrMod.restrict_act φ.deg φ.alg φ.alg_mem (coh 0 E) (Tests.Filtration.of_mem (F := (f.under Y).all) (b - a) _)).trans
        (congrArg _ ((φ.alg_of (g := b - a) ((f.under Y).all.one (by simpa [← e] using pos Z i))).trans (congrArg _ (map_one _)))))) (fine.lies.kills Z i a p b q e)
    have e := (rowModuleFunctor _ _).mapIso (iso 0).some
    have : IsIso (e.hom.app a) := ((GrMod.eval _ _ a).mapIso e).isIso_hom
    refine Model.Over.IsOver.sub ?_ e.hom ((Rate.elen_kernel_eq_Rk _).symm.trans (elength_zero (isZero_kernel_of_mono _)))
    refine (fine.lies.rows (up k)).imp fun n ⟨ι, null, act⟩ => ⟨ι, null, fun c v => .trans (congrArg (fun u => ι ((points _).map (InducedCategory.Hom.hom u) v)) ?_) (act c v)⟩
    exact (GrMod.restrict_act φ.deg φ.alg φ.alg_mem (coh 0 E) (Tests.Filtration.of_mem (F := (f.under Y).all) (a - a) _)).trans
      (congrArg _ ((φ.alg_of (Model.Over.const_mem_sub c a)).trans (congrArg₂ Y.all.of (map_sub ..) ((f.same Y).ring_const c))))
  exact ⟨F, funext fun a => by simp only [Large.chi, rows], ⟨fun a k j n => (congrFun (rows a) j).trans (fine.regular (up k) j n),
    (isThick_iff am).2 (squeeze_zero (fun _ => thin_nonneg ..) thin (fine.thick.tendsto am.nef)), lies⟩,
    (size_eq_sum ..).trans ((Finset.sum_congr rfl fun n _ => congrArg (fun x => (finiteSupportSum x).toReal) (rows _)).trans (size_eq_sum ..).symm), thin⟩

include f in
theorem deep_faster {l : Filter I} {t D a} {h : I → Deg H} (k : Deep X l t D h a) (good : ∀ᶠ i in l, IsAmple (X.self.all.rich H) (h i) ∧ ∀ Z ∈ D i, 0 ≤ Z) :
    Deep X' l t D h a := fun _ w ε z => by
  obtain ⟨J, _, b, θ, x, y, k⟩ := k w ε z
  refine ⟨J, _, b, θ, x, y, (k.and good).mono fun i k Y E fine => ?_⟩
  obtain ⟨F, chi, fine, size, thin⟩ := exists_slower f fine k.2.1 k.2.2
  refine (congrArg (|t i ·|) chi).ge.trans ((k.1 fine).trans ?_)
  simp only [gauges, Transport.gauge, size]
  gcongr with j; exacts [x.1 j, thin _]

end FormsAsCovers.Summit.Fibres.Polytope
