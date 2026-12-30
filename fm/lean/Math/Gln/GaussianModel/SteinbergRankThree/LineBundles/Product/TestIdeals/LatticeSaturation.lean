import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.CommonModule
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.BaseDegree

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Filter MeasureTheory MulOpposite Submodule
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

variable [TatePeriod]

variable {τ : Twist K} [τ.Sound] {T₀ : Framing K} {I : Finset (Curve T₀.source.sites)} [DecidableEq I] {a : Bop K}

private theorem mul_eq_of_commute {M : Type} [Monoid M] {a c s t x y : M} (h : x = t * (s * c)) (k : y = t * (s * (a * c))) (u : Commute a t) (v : Commute a s) :
    a * x = y := by rw [h, k, u.left_comm, v.left_comm]

omit [TatePeriod] in
private theorem within_trans {M : Curves.Weights} {V : Type} [AddCommGroup V] [Module (Bop K)ᵐᵒᵖ V] {φ : M.S →+* Module.End (UnitBallSubring₆ K) V} {A B : Pieces φ} {N : M.nef → _}
    (h : A.Within B) : (∃ t, ∀ b, deep t (N b) ≤ A.obj b) → ∃ t, ∀ b, deep t (N b) ≤ B.obj b := fun ⟨t, k⟩ => h.elim fun s h => ⟨s + t, fun a => by grw [← deep_deep, k, h]⟩

namespace Stand

variable (Z : Stand τ T₀ I)

omit [τ.Sound] in theorem allSites_subset : Z.row.pi.allSites ⊆ Z.sites ∪ Curve.sites I := by
  rw [Z.row.apart_all.allSites_pi, Set.iUnion_subset_iff]
  rintro (c | b) _ m
  exacts [.inr (copy_subset c (Framing.allSites_le _ m)), .inl (Z.image_copy_siteSet_subset_sites _ (Z.torus_subset b m))]

omit [τ.Sound] in theorem avoids (o : a.On (Z.sites ∪ Curve.sites I)ᶜ) : Z.row.pi.Avoids a := ⟨_, o, disjoint_compl_left.mono_right Z.allSites_subset⟩

theorem central (o : a.On (Z.sites ∪ Curve.sites I)ᶜ) : Z.toOver.setup.Central (Z.row.pi.left a) where
  mul m := LinearMap.ext fun s => ((Cuts.IsOwn.app m.isOper).left (o.mono (Set.compl_subset_compl.2 Z.allSites_subset)) s).symm
  left c u k := LinearMap.ext fun s => Jets.Fun.ext fun z => by
    simp [(Z.avoids o).off.left_apply, (Cuts.Avoids.off ⟨_, k, Z.toOver.avoid c⟩).left_apply,
      (o.commute k (disjoint_compl_left.mono_right fun _ m => .inl (Z.image_copy_siteSet_subset_sites c (Set.image_mono τ.sites_subset m)))).left_comm]

theorem commute_left (o : a.On (Z.sites ∪ Curve.sites I)ᶜ) (s) : Commute (restrictScalarsIntegral K _ (Z.row.pi.left a)) (Z.act s) :=
  (Z.toOver.commute_act (Z.central o) (fun s => (s.commute_left one_pos (Z.avoids o)).symm) s).map _

abbrev tori := Label.pi Z.torus (Z.row.apart_all.comp_of_injective Sum.inr_injective)

end Stand

namespace Grove

variable (D E : Grove T₀ I) {Z : Stand τ T₀ I} (d : Disjoint Z.sites D.T.source.sites) (e : Disjoint Z.sites E.T.source.sites)

omit [τ.Sound] in theorem kinds : IsProduct (Pt.kinds D.A (I × Fin 2)) (D.row d).pi D.T.label Z.tori := isProduct_kinds _ _ _ (fun _ => rfl) fun _ => rfl

omit [τ.Sound] in variable (Z) in
theorem sec_eq (x : I → Hs) (w) : D.T.source.sec (fun a => (D.parts.symm a).elim x w) = D.idle.source.sec w * Z.framings.source.sec x := by
  rw [D.T.sec_eq_prod, D.idle.sec_eq_prod, Z.framings.sec_eq_prod, Bop.prod_halves ((Equiv.sumComm ..).trans D.parts) D.T.disjoint fun a => (D.T a).source.on_sec _]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  exact congrArg _ (Bop.prod_congr fun b _ => congrArg (fun T : Framing K => T.source.sec (x b)) (D.eq_copy b))

theorem code_tens {t : Z.tori.Fun} (o : IsOff D.T.source.sites t) {c : Bop K} {s} (h : op c • D.T.source.sec = s) (z) :
    (D.coding d).code ((D.kinds d).tens t s) z = t z.y * (Z.framings.source.sec z.x * c) := by
  rw [← h]
  refine (congrArg (fun s : Z.row.pi.Fun => s z) (D.code_eq d _)).trans
    ((D.isProduct d).encode_eq (D.disjoint_auxiliary_sites_allSites d) D.source_proj_eq_one ((o z.y).mono (Set.compl_subset_compl.2 D.auxiliary_sites_subset_source_sites)) fun w => ?_)
  exact ((D.kinds d).tens_apply (fun y => (o y).mono (Set.compl_subset_compl.2 (Set.union_subset D.T.source.label_subset D.T.source.chart_subset))) ..).trans
    (congrArg (fun x => t z.y * (x * c)) (D.sec_eq Z z.x w))

variable {D E} {𝔉 : Finset (Finset D.κ)} {𝔊 : Finset (Finset E.κ)} (o : a.On (Z.sites ∪ Curve.sites I)ᶜ) (l : (Bop.val a).image (D.test 𝔉) ≤ E.test 𝔊)
include o l

set_option maxHeartbeats 800000 in
theorem margin_le_fit {F} (m : F ∈ 𝔉) :
    twistLattice (D.row d).pi (Sheaf.cocycle _ fun a => (D.T a).w) (Sheaf.weight _ (fun a => (D.T a).w) (D.woods.mono F)) (D.row d).toOver.margin ≤
      (D.coding d).genericFibrePreimage (E.coding e) a (E.woods.forestLattices (E.row e).pi (fun a => (E.T a).w) 𝔊 (E.row e).toOver.margin) := by
  obtain ⟨S, s, c, u⟩ := o.exists_countable
  obtain ⟨n, v, off, g⟩ := exists_torus_gens Z.tori ((D.T.source.countable.union E.T.source.countable).union c)
    (((d.union_right e).union_right (disjoint_compl_right.mono Set.subset_union_left s)).mono_left
      ((Lam.Apart.allSites_pi _).trans_subset (Set.iUnion_subset fun b => (Z.torus_subset b).trans (Z.image_copy_siteSet_subset_sites _)))) τ.margin
  refine (D.coding d).lattices_margin_le_fit_sup (E.coding e) (Z.avoids o) (((D.row d).lattices_margin_eq_lat ..).trans (g D.T (D.kinds d) (fun _ m => .inl (.inl m)) (D.wide F)))
    (fun G => ((E.row e).lattices_margin_eq_lat ..).trans (g E.T (E.kinds e) (fun _ m => .inl (.inr m)) (E.wide G))) ((E.row e).isTest E.wide 𝔊).le fun s n => ?_
  exact (smul_sec_mem l m n).elim fun c h => ⟨_, h.2, fun k z => mul_eq_of_commute (D.code_tens d (fun y => (off k y).mono fun _ n m => n (.inl (.inl m))) h.1 z)
    (E.code_tens e (fun y => (off k y).mono fun _ n m => n (.inl (.inr m))) rfl z) (u.commute (off k _) (disjoint_compl_right.mono_left Set.subset_union_right))
    (o.commute (Z.framings.source.on_sec _) (disjoint_compl_left.mono_right (Set.iUnion_subset fun c _ m => .inr (Stand.copy_subset c m))))⟩

set_option maxHeartbeats 800000 in
theorem left_within : ∃ t, ∀ b, deep t (((D.pieces d 𝔉).obj b).map (restrictScalarsIntegral K _ (Z.row.pi.left a))) ≤ (E.pieces e 𝔊).obj b :=
  within_trans (E.span_within e 𝔊) <| (D.coding d).left_le (E.coding e) (Z.avoids o) ((D.row d).isTest D.wide 𝔉) ((E.row e).isTest E.wide 𝔊) (Z.central o)
    (fun k => (Finset.sup_apply ..).trans_le (Finset.sup_le fun F m => (D.coding d).lattices_ample_le_fit (E.coding e) (Z.avoids o) ((E.row e).isTest E.wide 𝔊).family
      (Map.nef_sub_pull (I × Fin 2) D.active) ((D.wide F).isWide _) ((D.wide F).keeps _) (margin_le_fit d e o l m) k.cast_nonneg)) (Stand.wide.isGood _)

omit o l

theorem within (l : D.test 𝔉 ≤ E.test 𝔊) : (D.pieces d 𝔉).Within (E.pieces e 𝔊) :=
  .of_left (left_within d e .one (by rwa [Bop.val.map_one, Lin.Map.image_one]))

theorem rank_eq {Z : τ.Stage I} (d : Disjoint Z.sites D.T.source.sites) (e : Disjoint Z.sites E.T.source.sites) (h : D.test 𝔉 = E.test 𝔊) {n}
    (ρ : Curves.State _ _ n) : ((D.row d).sum D.wide 𝔉).rank ρ = ((E.row e).sum E.wide 𝔊).rank ρ :=
  let Z : Stand τ T₀ I := ⟨Z, D.apart, d.mono_right D.curves_subset⟩
  (D.rank_pieces (Z := Z) d 𝔉 ρ).symm.trans <|
    ((D.lattices ..).rank_eq ρ (E.lattices ..) (within (Z := Z) d e h.le) (within (Z := Z) e d h.ge)).trans (E.rank_pieces ..)

end Grove
end SteinbergRankThree.Bundles
