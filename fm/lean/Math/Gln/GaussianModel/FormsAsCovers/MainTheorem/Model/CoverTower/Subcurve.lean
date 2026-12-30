import Gln.GaussianModel.FormsAsCovers.FibrePowers.Bands.Main
import Gln.GaussianModel.Foundations.Motives.Reductions.Tower
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Covers
import Gln.GaussianModel.MaassForms.TwoLegs.Covers.LargeCovers

noncomputable section
namespace FormsAsCovers.Cover.Link
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Places Filter Topology MeasureTheory
open Maass.Legs (Restricts)
open Grand (Arith thetaCode)

variable {L L' : Lin} [World L] [Arith L] [World L'] [Sheaves L'] [Places L'] {Z Y : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} {M : Integers.Cover (thetaCode L) Y}

theorem exists_generator (M : Integers.Cover (thetaCode L) Y) : ∃ A : L.Sub Unit, M.field A ∧ Bdl A ∧ Function.Injective (M.act · A) ∧ M.field ≤ fieldOf (M.act · A) := by
  obtain ⟨_, _, _, _, R, -⟩ := Powers.Bands.exists_realisation_rich M
  obtain ⟨A, m, e⟩ := R.code
  have bdl z : Bdl (M.act z A) := R.ext.bdl_iff.1 (e z ▸ R.curve.bdl z)
  have inj : Function.Injective (M.act · A) := fun a b (h : M.act a A = M.act b A) => R.curve.injective (by rw [e, e, h])
  refine ⟨A, m, M.act.one_apply m ▸ bdl 1, inj, (M.fieldOf_eq m inj (Motives.GaloisCurveConstruction.le_fieldOf (N := M) m
    (R.curve.ht_le.imp fun _ h z => ⟨bdl z, by rw [← R.ext.ht_eq (bdl z), ← e]; exact h z⟩) fun n => ?_)).ge⟩
  simpa using congrArg Y.pos (@inj (Y.real 1) 1 (by simp only [M.act.const _ n]))

theorem exists_smaller (R : Realisation N L') {f} (r : Restricts N M f) :
    ∃ S : Realisation M L', S.ext = R.ext ∧ S.curve.C = R.curve.C := by
  obtain ⟨A, m, bdl, inj, gen⟩ := exists_generator M
  obtain ⟨g, off⟩ : ∃ g, On R.curve.σ.sitesᶜ (perm g A) :=
    let ⟨_, a, x⟩ := exists_on A; (Site.exists_disjoint a R.curve.σ.countable).imp fun g d => On.mono (On.image x g) d.subset_compl_left
  let c := R.curve
  obtain ⟨B, eq⟩ : ∃ B : Y → L'.Sub Unit, ∀ z, B z = perm g (R.ext (M.act z A)) := ⟨_, fun _ => rfl⟩
  have alg z : c.Alg (B z) := eq z ▸ c.alg_perm.2 (R.alg (r.le (M.act.mem z m)))
  have tr u z : c.tr u (B z) = B (z * f u) := by
    rw [eq, eq, c.tr_perm, R.tr_ext (r.le (M.act.mem z m)), ← r.act_eq u (M.act.mem z m), M.act.mul_apply _ _ m]
  replace bdl : Bdl (B 1) := by rw [eq, M.act.one_apply m]; exact Invariant.bdl_perm g (R.ext.bdl_iff.2 bdl)
  have size : ∀ z, Bdl (B z) ∧ ht (B z) ≤ ht (B 1) * Y.exp z := r.surjective.forall.2 fun u => by
    simpa only [tr, one_mul, Flow.exp, r.pos_eq, mul_comm] using (c.bundle_translate_and_height (alg 1) bdl u).imp_right le_of_eq
  have code z : B z = R.ext (M.act z (perm g A)) := by rw [eq, (M.act z).map_perm g m, R.ext.map_perm]
  have on : On c.σ.sitesᶜ (B 1) := by rw [code, M.act.one_apply (M.field.perm_mem g m)]; exact R.ext.toFieldEmbedding.on off
  obtain ⟨d, same, rfl, sites⟩ : ∃ d : Curve L' Y, d.C = c.C ∧ d.A = B ∧ d.σ.sites = c.σ.sites := by
    refine ⟨⟨c.C, B, (size · |>.1), ?_, ⟨_, (size · |>.2)⟩, fun a b e => inj (by simpa [eq] using e), r.surjective.forall.2 fun u n g z K k => ?_,
      c.σ.restrict fun z => c.reg_of_alg (alg z), r.surjective.forall.2 fun u => one_mul (f u) ▸ tr u 1 ▸ c.on_tr u on, fun D G l n n' => ?_⟩, rfl, rfl, rfl⟩
    · exact (Motives.Onto.isOpenQuotientMap ⟨f, r.surjective, r.pos_eq⟩).continuous_comp_iff.1 ((c.continuous_tr (B 1)).congr fun u => by rw [tr, one_mul]; rfl)
    · have a i := (c.alg_perm (g := g i)).2 (alg (z i))
      refine .trans ?_ (c.rk_tr u _)
      rw [(c.tr u).map_inf (c.Alg.pi a) (c.alg_of_const k), (c.tr u).map_pi a]; simp [k, tr]
    obtain ⟨y, pure, d, const, copy⟩ := (c.frequently_pure.and_eventually <| (c.eventually_dom (alg 1)).and <|
      .and (c.eventually_iff.2 ⟨D, fun _ _ _ h => c.alg_of_const (l h), n, fun _ => id⟩) <|
        (eventually_countable_ball n').2 fun g _ => c.eventually_dom ((c.alg_perm (g := g)).2 (alg 1))).exists
    refine ⟨fun z => y (B z), ⟨fun _ => y.const _, fun n g z K m k => ?_⟩, fun h => pure (measure_mono_null (by
      rintro v ⟨s, -, p⟩; exact ⟨f s, r.surjective.forall.2 fun u => by simpa only [tr, one_mul, map_mul] using p.val_tr u d⟩) h)⟩
    have a i : y.Dom (perm (g i) (B (z i))) := let ⟨u, e⟩ := r.surjective (z i); by simpa only [c.tr_perm, tr, one_mul, e] using y.dom_tr u (copy _ (m i))
    refine .trans ?_ (y.emb.rk_eq (y.Dom.inf (y.Dom.pi a) (const k)))
    rw [y.emb.map_inf (y.Dom.pi a) (const k), y.emb.map_pi a]; simp [l k]
  have const {ι : Type} [Finite ι] {X : L.Sub ι} (n : Neutral X) : d.C (R.ext X) := same ▸ R.const n
  let F : SubField L' := ⟨d.Alg, d.closed_alg, fun _ _ => d.alg_perm.2⟩
  have all : M.field ≤ F.preimage R.ext.toFieldEmbedding := gen.trans (fieldOf_le.2 ⟨fun _ _ _ n => d.alg_of_const (const n), fun z =>
    (d.alg_perm (g := g) (X := R.ext (M.act z A))).1 (eq z ▸ d.alg_code z)⟩)
  exact ⟨⟨R.ext, R.keeps, R.swaps, d, const, fun h => all h, ⟨_, M.field.perm_mem g m, code⟩, sites ▸ R.off, same ▸ R.rich, same ▸ R.generic⟩, rfl, same⟩

variable {R : Realisation N L'} {S : Realisation M L'} {f : Z →ₜ* Y} (r : Restricts N M f) (ext : S.ext = R.ext) (const : S.curve.C = R.curve.C)
include r ext const

theorem alg_le : S.curve.Alg ≤ R.curve.Alg := by
  obtain ⟨A, m, e⟩ := S.code
  rw [Curve.Alg, const]; exact Constants.algebraic_mono fun z => by rw [e, ext]; exact R.alg (r.le (M.act.mem z m))

theorem tr_eq {ι : Type} [Finite ι] {X : L'.Sub ι} (u) (h : S.curve.Alg X) : S.curve.tr (f u) X = R.curve.tr u X := by
  obtain ⟨A, m, e⟩ := S.code
  refine S.curve.alg_ext (S.curve.tr (f u)) ((R.curve.tr u).restrict (alg_le r ext const)) (fun _ h => (S.curve.tr_const h).trans (R.curve.tr_const (const ▸ h)).symm)
    (fun g z => show _ = R.curve.tr u _ from ?_) h
  rw [S.curve.tr_perm, S.curve.tr_code, R.curve.tr_perm, e, e, ext, R.tr_ext (r.le (M.act.mem z m)), ← r.act_eq u (M.act.mem z m), M.act.mul_apply _ _ m]

theorem map_stab {v u} (h : u ∈ R.curve.stab v) : f u ∈ S.curve.stab v := fun _ _ B m =>
  (congrArg (val v ·) (tr_eq r ext const u m)).trans (h B (alg_le r ext const m))

end FormsAsCovers.Cover.Link
