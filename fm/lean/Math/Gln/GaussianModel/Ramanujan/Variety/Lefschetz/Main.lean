import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.HigherDirectImages
import Gln.GaussianModel.Ramanujan.Variety.Dimension.Family
import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.FormalFunctions
import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.Product

noncomputable section
namespace RamanujanBound.Variety
open Function
variable {k K : Type} [Field k] [Field K] [Algebra k K] {X : Variety k} [X.Projective] {I : Ideal X.A} [X.Homog I]

theorem WeakLefschetz₃.comap [X.Integral] (w : X.WeakLefschetz₃ I) {Y : Variety k} [Y.Projective] [Y.Integral] (f : Map Y X) [f.Linear] (h : Surjective f.pt) :
    Y.WeakLefschetz₃ (I.map f.ring) := by
  refine weakLef_of_denominator (f.zeros_map (I := I) ▸ w.nonempty.preimage h) fun g => ?_
  have prime : Ideal.IsPrime (Y.torsion Y.A) := inferInstance
  have ne (s : X.Form) (hs : s.val ∉ X.torsion X.A) : f.ring s.val ∉ Y.torsion Y.A := by
    rwa [← generic_ideal, ← f.mem_pt s.mem, f.pt_generic h, generic_ideal]
  let N := Y.O.quot (Y.torsion Y.O)
  obtain ⟨d, pol, gen⟩ := Y.exists_polarises_generated
  obtain ⟨b, D⟩ := (Lefschetz₂.eventually_descends f (N := N) I torsion_quot_torsion pol gen g).exists
  obtain ⟨u, hu, u0⟩ := gen.nsmul b Y.generic
  let T := N.twist (g + b • d)
  have coh := (Coherent.push_H f (N := T) .of_finite 0).of_injective _ <|
    f.pushMap_injective (u := T.toH) (LinearMap.ker_eq_bot.1 (ker_toH.trans torsion_quot_torsion))
  have lef : (f.push T).LocalWeakLefschetz I := w.coherent coh fun s hs e m hm z => by
    obtain ⟨a, -, r⟩ := f.fromPush_mem hm
    have := congrArg (f.fromPush T) z
    rw [map_smulₛₗ, map_zero, ← r] at this
    have := (prime.mem_or_mem ((Submodule.Quotient.mk_eq_zero _).1 this)).resolve_left (ne s hs)
    rw [f.push_eq hm (zero_mem _) (by rw [map_zero, ← r]; exact (Submodule.Quotient.mk_eq_zero _).2 this)]
    exact zero_mem _
  obtain ⟨x, z⟩ := w.nonempty
  obtain ⟨s, hs, e⟩ := lef 0 x z
  refine ⟨f.ring s.val * u, prime.mul_notMem (ne s fun c => hs (generic_le x (X.generic_ideal.ge c))) (Y.generic_ideal ▸ u0), fun F hF => ?_⟩
  let q : Y.O ⟶ N := Y.O.toQuot _
  obtain ⟨G, hG, r⟩ := D.exists_formal (f.fromPush T) (f.bijOn_fromPush T) (add_comm (b • d) g ▸ Mod.mapFormal_mem q (Mod.smul_mem_formalDeg hu hF))
  obtain ⟨m, e⟩ := e G hG
  refine (Submodule.mkQ_surjective _ (f.fromPush T m)).imp fun a (ha : q a = _) =>
    (InjOn.formalEmbedding (f := q) (.of_null (Submodule.ker_mkQ _).le)).injective ?_
  rw [mul_smul, map_smul, ← r, ← map_smulₛₗ, e, Map.formal_toFormal, mapFormal_toFormal, ha]

theorem WeakLefschetz₃.fibre [(X.extend K).Integral] (w : X.WeakLefschetz₃ I) {P : Variety k} [P.Projective] {ι : Type} (F : P.Family ι) (a : ι → K)
    [(F.fibre a).Integral] (f : Map P X) [f.Linear] (h : Surjective (F.fibreTo a f).pt) :
    (F.fibre a).WeakLefschetz₃ ((I.map f.ring).map (F.fibreMap a).ring) :=
  ((w.extend K).comap (F.fibreTo a f) h).of_zeros_eq (by rw [Ideal.map_map, Ideal.map_map]; rfl)

end RamanujanBound.Variety
