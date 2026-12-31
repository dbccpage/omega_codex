import Gln.GaussianModel.Ramanujan.Averaging.Corner.Atlas
import Gln.GaussianModel.Ramanujan.Averaging.Corner.ThetaRestriction
import Gln.GaussianModel.Ramanujan.Averaging.Corner.ClassConvergence
import Gln.GaussianModel.Ramanujan.Pairing.FlatModules.FlatExtension
import Gln.GaussianModel.Ramanujan.Laminations.Theta.Main

namespace RamanujanBound.Average

open CategoryTheory Variety GrMod Corner Filter

variable {k K : Type} [Field k] [PerfectField k] [Field K] [Algebra k K] {P : Variety k} [P.Projective] [P.Integral] {Γ Ω : Type} [Group Γ]
  {π : P.Covering Γ} [π.Small] [MeasurableSpace Ω] [MulAction Γ Ω] {𝒞 : Colours Ω} [𝒞.Invariant Γ] {B : P.Params} [B.Good π.I] {β : B.generic.CMBound}
  {R : Roots B} {A : Type} [Fintype A] {D D' : LenCat K} (M : Mean A D D') {l : A → Lifted D R π 𝒞} {n : ℕ} (G : Graph (horizontal B π.I) n)
  (h : ∀ a, (l a).E.OnGeneric B β) {p : ℕ} [Fact p.Prime] [CharP k p] {𝔽 : Fld p} (L : π.Lamination 𝒞 𝔽) (hD : D'.Over 𝔽) (F : P.Frames p π.I)

theorem good_chart (Q : π.Patch) {b} (z : ∀ i, (((F.theta (R.toBase n) (L.scale hD)).obj (cornerChart M l G Q).M).el.H (i + 1)).deg b = ⊥) :
    ((F.theta (R.toBase n) (L.scale hD)).obj (cornerChart M l G Q).M).el.Good b :=
  good_of_saturated (F.saturated_theta _ _ (cornerChart M l G Q).saturated) z

abbrev Corner.patch {x : P.Point} (z : x ∈ π.Z) : π.Patch := ⟨π.closure x z 1, x.ideal, Covering.base_closure.ge⟩

theorem shows_corner (sm : P.SmoothAlong π.I) {x : P.Point} (z : x ∈ π.Z) :
    (L.operators p sm L.c_ne).Shows (L.action hD (cornerAtlas M G h) F) (L.action hD (cornerChart M l G (patch z)).atlas F)
      ((F.theta (R.toBase n) (L.scale hD)).map (cornerJet M l G (patch z)))
      (fun c => (F.theta (R.toBase n) (L.scale hD)).map ((cornerChart M l G (patch z)).e c)) z where
  comm := L.action_map hD F fun _ => (Category.comp_id (cornerJet M l G (patch z))).symm ▸ knows_cornerJet M G h (patch z)
  kills a b _ m := Stage.act_eq_zero (Module.mem_annihilator.2 (L.smul_theta hD (cornerChart M l G (patch z)) F m)) a b
  iso e := have := e.additive; have := e.leftExact; have := e.rightExact
    ((lies_corner M l G F (L.scale hD)).mod (𝟭 _) e.F).isoOn_modIdeal ((lies_chart M l G F (L.scale hD) (patch z)).mod (𝟭 _) e.F)
    (bijOn_incl e.F (R.toBase n) _) (bijOn_incl e.F (R.toBase n) _) (z.trans Ideal.le_radical) _ _ (incl_map e.F (R.toBase n) _)
    (Reduces.isoOn fun _ => reduces M l G F (patch z) (D'' := .ultra _ (L.cats hD)) _ (F.similar _ (L.scale hD)) h e.F)
  saturated := F.saturated_theta _ _ (cornerChart M l G (patch z)).saturated
  regular := let ⟨_, pol⟩ := Projective.exists_polarises (X := P); ⟨eventually_large.2 fun _ hh g => (eventually_H
    (chart_H M l G F (patch z) (D'' := .ultra _ (L.cats hD)) _ (F.similar _ (L.scale hD)) z (fun _ => L.smul_theta hD (cornerChart M l G (patch z)) F) pol) hh.ample g).mono
      fun _ => good_chart M G L hD F _⟩
  rules := SetRules.map (F := F.theta (R.toBase n) (L.scale hD)) (e := (cornerChart M l G (patch z)).e)
    ⟨hom_ext fun b => ((cornerChart M l G (patch z)).S.obj b).rules.top, fun c d => hom_ext fun b => ((cornerChart M l G (patch z)).S.obj b).rules.inf c d,
      fun d => hom_ext fun b => ((cornerChart M l G (patch z)).S.obj b).rules.sup d⟩
  acts := L.action_colour hD (cornerChart M l G (patch z)) F sm

include h in
theorem flat_corner {S : Type} [Ring S] (U : LenCat.ultra (hyperfilter ℕ) (L.cats hD) ⥤ ModuleCat.{0} S) [U.Additive] [Limits.PreservesFiniteLimits U]
    [Limits.PreservesFiniteColimits U] (x) (z : x ∈ π.Z) :
    (∀ b, P.FlatOn {x} ((R.res (((F.theta (R.toBase n) (L.scale hD)).obj (corner M l G)).twist b)).mod U)) ∨ ∃ s : P.Form, s.val ∈ x.ideal ∧
      Axes.Inverts ((R.toBase n).deg s.deg) ((R.toBase n).ring s.val) ((F.theta (R.toBase n) (L.scale hD)).obj (corner M l G)) := by
  have lies := lies_corner M l G F (L.scale hD)
  refine (em ((family B).Horizontal x)).imp (fun H b => ?_) fun H => (exists_vertical H).imp fun s ⟨m, o⟩ => ⟨m, fun a b e => ?_⟩
  · exact (reduces M l G F (patch z) (D'' := .ultra _ (L.cats hD)) _ (F.similar _ (L.scale hD)) h U ⟨z, H⟩).flat.of_equiv (.symm (Mod.equiv ⟨modMap U (lies.resTwist b).hom,
      modMap U (lies.resTwist b).inv, by simp [← modMap_comp], by simp [← modMap_comp]⟩ ≪≫ₗ .ofBijective _ (bijective_untwist U _ _)))
  · exact Stage.isIso_act (by simpa [← e] using (R.toBase n).map_mem s.mem) (Stage.bijective_smul lies.saturated ((R.toBase n).form s)
      fun w z m => (o _ z.2 (((R.toBase n).mem_pt s.mem).2 m)).elim)

open Classical in
theorem hasClass_corner (sm : P.SmoothAlong π.I) : (L.operators p sm L.c_ne).HasClass (L.action hD (cornerAtlas M G h) F)
    fun x V c => if x ∈ π.Z ∧ V.Over x then F.limit (∑ a, M.w a • (l a).col.cls) x V c else 0 := by
  have : π.Smooth := ⟨sm⟩
  obtain ⟨H, pol⟩ := Projective.exists_polarises (X := P)
  refine Covering.Operators.hasClass _ (isClass_limit F (isClass_sum _ fun a => (l a).col.isClass ((h a).flatOn π.I))
    (converges_sum F _ fun a => converges F _)) (fun _ _ n => funext fun _ => ite_eq_right n)
    (fun e => have := e.additive; have := e.leftExact; have := e.rightExact; flat_corner M G h L hD F e.F) pol.ample
    fun x z => ⟨_, _, _, _, shows_corner M G h L hD F sm z, fun g => ?_⟩
  filter_upwards [chart_H M l G F (patch z) (D'' := .ultra _ (L.cats hD)) _ (F.similar _ (L.scale hD)) z (fun _ => L.smul_theta hD (cornerChart M l G (patch z)) F) pol ((R.toBase n).deg g),
    eventually_all.2 fun a => eventually_large.1 (F.eventually_good (l a).E (onPatch (patch z))) H pol g] with m van good
  rw [← map_nsmul, ← map_add] at van
  generalize g + m • H = g at van good
  refine ⟨good_chart M G L hD F _ van, fun c => ?_⟩
  have o : x.sheaf.Over x := ⟨inferInstance, fun a m => Module.mem_annihilator.1 (Ideal.annihilator_quotient.ge m)⟩
  have tw {V : P.Mod} (o : V.Over x) : (V.twist g).Over x := ⟨o.finite, o.kills⟩
  rw [ite_eq_left ⟨z, tw o⟩]
  refine ((Corner.tendsto_rank M l G F (L.scale hD) (patch z) c g).congr fun e => ?_).limUnder_eq.symm
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine congrArg (· / _) (Finset.sum_congr rfl fun a _ => congrArg _ ?_)
  rw [class_congr ((l a).col.isClass ((h a).flatOn π.I)) z (tw (over_tensor o _)) (Mod.twistTensor ..), (l a).col.cls_twist z (over_tensor o _)]
  exact ((l a).col.euler_of_good c (good a e)).symm

end RamanujanBound.Average
