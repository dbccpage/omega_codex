import Gln.GaussianModel.Ramanujan.Module.Large.Defs
import Gln.GaussianModel.Ramanujan.Pairing.LocallyNull
import Mathlib.Algebra.Homology.SingleHomology

noncomputable section

namespace RamanujanBound.Descent

open CategoryTheory Limits Axes Axes.Large Pairing

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {u : B} {x : Subring.center B} {g a : G} {M : GrMod 𝒜 (ModuleCat.{0} R)}
  {X Y Z : 𝔸.Large R} {K L : GradedComplex 𝒜 R}

section

variable {W T : Type} [AddCommGroup W] [Module R W] [AddCommGroup T] [Module R T] {f f' : W →ₗ[R] Tot M}

def IsNullAfterInverting (u : B) (f : W →ₗ[R] Tot M) : Prop := moduleLength R ((tors R (Tot M) u).mkQ ∘ₗ f).range = 0

theorem IsNullAfterInverting.of_ker (k : W →ₗ[R] T) (z : moduleLength R k.range = 0) (h : ∀ m, k m = 0 → f m ∈ tors R _ u) : IsNullAfterInverting u f := by
  rw [IsNullAfterInverting, ← moduleLength_congr (LinearMap.quotKerEquivRange _), ← nonpos_iff_eq_zero, ← z]
  exact moduleLength_quotient_le_of_ker k.rangeRestrict fun m e => (Submodule.Quotient.mk_eq_zero _).2 (h m (congrArg Subtype.val e))

theorem IsNullAfterInverting.comp (h : IsNullAfterInverting u f) (k : T →ₗ[R] W) : IsNullAfterInverting u (f ∘ₗ k) :=
  nonpos_iff_eq_zero.1 ((moduleLength_mono (LinearMap.range_comp_le_range k (_ ∘ₗ f))).trans h.le)

theorem IsNullAfterInverting.mono (h : IsNullAfterInverting u f) (l : ∀ m, f m ∈ tors R _ u → f' m ∈ tors R _ u) : IsNullAfterInverting u f' :=
  .of_ker _ h fun m e => l m ((Submodule.Quotient.mk_eq_zero _).1 e)

theorem IsNullAfterInverting.add (h : IsNullAfterInverting u f) (h' : IsNullAfterInverting u f') : IsNullAfterInverting u (f + f') := by
  rw [IsNullAfterInverting, LinearMap.comp_add, ← nonpos_iff_eq_zero]
  exact ((moduleLength_mono (LinearMap.range_add_le ..)).trans (moduleLength_sup_le ..)).trans (add_nonpos h.le h'.le)

end

theorem center_commute (x : Subring.center B) (b : B) : Commute x.1 b := (Subring.mem_center_iff.1 x.2 b).symm

theorem faint_iff (i) : faint 𝒜 R (x * 𝔸.x i) M ↔ ∀ n : ℕ, IsNullAfterInverting (x * 𝔸.x i) (Tot.of M (n • 𝔸.h)) := by
  refine ⟨fun h _ => nonpos_iff_eq_zero.1 ((moduleLength_submodule_le _).trans (Eq.le h)), fun h => ?_⟩
  have cancel (k : ℕ) {t : Tot M} : 𝔸.x i ^ k • t ∈ tors R _ (x * 𝔸.x i) → t ∈ tors R _ (x * 𝔸.x i) := fun ⟨n, e⟩ => ⟨k + n, by
    rw [pow_add, (center_commute x _).mul_pow k, mul_assoc, ((𝔸.central i _).pow_left k).eq, mul_smul, mul_smul, e, smul_zero]⟩
  have all a : IsNullAfterInverting (x * 𝔸.x i) (Tot.of M a) := by
    obtain ⟨n, m⟩ := 𝔸.strong (-a) i
    refine IsNullAfterInverting.mono (f := 𝔸.x i ^ n • Tot.of M a) ?_ fun _ => cancel n
    generalize 𝔸.x i ^ n = b at m
    induction m using Submodule.span_induction with
    | zero => exact ((h 0).comp 0).mono (by simp)
    | add _ _ _ _ p q => rw [add_smul]; exact p.add q
    | smul c b _ p =>
      refine p.mono fun m => Exists.imp fun n e => ?_
      rw [LinearMap.smul_apply] at e ⊢
      rw [smul_assoc, ← mul_smul, (((center_commute x c).mul_left (𝔸.central i c)).pow_left n).eq, mul_smul, e, smul_zero]
    | mem b m =>
      obtain ⟨k, m⟩ := Set.mem_iUnion.1 m
      refine ((h k.toNat).comp (M.act a _ (𝔸.x i ^ (-k).toNat * b)).hom).mono fun t e => cancel (-k).toNat ?_
      rwa [LinearMap.smul_apply, ← mul_smul, Tot.smul_of M (b := k.toNat • 𝔸.h) (SetLike.mul_mem_graded (SetLike.pow_mem_graded _ (𝔸.mem i)) m)
        (by match_scalars <;> omega)]
  have : ⊤ ≤ ⨆ a, ((tors R (Tot M) (x * 𝔸.x i)).mkQ ∘ₗ Tot.of M a).range := (Submodule.mkQ_surjective _).forall.2 fun t _ => by
    induction t using Tot.induction with
    | of a m => exact Submodule.mem_iSup_of_mem a ⟨m, rfl⟩
    | add _ _ p q => rw [map_add]; exact add_mem (p trivial) (q trivial)
  exact nonpos_iff_eq_zero.1 (moduleLength_top.symm.trans_le ((moduleLength_mono this).trans ((moduleLength_iSup_le _).trans (ENNReal.tsum_eq_zero.2 all).le)))

theorem faint_of_negligible (h : 𝔸.negligible R M) (x : Subring.center B) (i) : faint 𝒜 R (x * 𝔸.x i) M := (faint_iff i).2 fun n =>
  .of_ker (Submodule.mkQ _) (nonpos_iff_eq_zero.1 ((moduleLength_submodule_le _).trans (negligible_iff.1 h i _).le)) fun m e => by
    refine (iSup_le (a := (tors R _ (x * 𝔸.x i)).comap (Tot.of M _)) fun k m e => ⟨k, ?_⟩) ((Submodule.Quotient.mk_eq_zero _).1 e)
    rw [(center_commute x _).mul_pow, mul_smul, Tot.smul_of M (SetLike.pow_mem_graded k (𝔸.mem i)) rfl, LinearMap.mem_ker.1 e, map_zero, smul_zero]

def Off (x : Subring.center B) (X : 𝔸.Large R) : Prop :=
  ∀ K : GradedComplex 𝒜 R, ((𝔸.Q R).obj K ≅ X) → ∀ i j, faint 𝒜 R (x * 𝔸.x i) (K.homology j)

theorem Off.of_iso (h : Off x X) (e : X ≅ Y) : Off x Y := fun K i => h K (i ≪≫ e.symm)

theorem Off.of_pow {n : ℕ} (h : Off (x ^ n) X) : Off x X := fun K e i j =>
  Faint.of_mem (S := {(x ^ n).1 * 𝔸.x i}) (n := n + 1) (fun _ m b => m ▸ (center_commute _ b).mul_left (𝔸.central i b)) (fun _ m => m ▸ h K e i j)
    (Ideal.mem_span_singleton'.2 ⟨_, congrArg Subtype.val (show x * 𝔸.cen i ^ n * (x ^ n * 𝔸.cen i) = (x * 𝔸.cen i) ^ (n + 1) by ring)⟩)

theorem off_Q (h : ∀ i j, faint 𝒜 R (x * 𝔸.x i) (K.homology j)) : Off x ((𝔸.Q R).obj K) := fun L e i j => by
  let P := faint 𝒜 R (x * 𝔸.x i)
  have k {K L : GradedComplex 𝒜 R} (f : K ⟶ L) (h : IsIso ((𝔸.Q R).map f)) : P (K.homology j) ↔ P (L.homology j) :=
    have ⟨a, b⟩ := (isIso_Q_iff f).1 h j
    ⟨fun p => P.prop_X₂_of_exact (ShortComplex.exact_cokernel _) p (faint_of_negligible b x i),
      P.prop_X₂_of_exact (ShortComplex.exact_kernel _) (faint_of_negligible a x i)⟩
  obtain ⟨_, u, s, _, c, -⟩ := exists_left_fraction e.hom
  exact (k u (c ▸ inferInstance)).2 ((k s ‹_›).1 (h i j))

theorem Off.ext (t : IsExt X Y Z) (h : Off x X) (h' : Off x Z) : Off x Y := by
  obtain ⟨K, rfl⟩ := exists_Q X
  obtain ⟨L, rfl⟩ := exists_Q Y
  obtain ⟨f, g, t⟩ := t
  obtain ⟨P, u, s, _, e⟩ := exists_right_fraction f
  obtain ⟨c, -⟩ := (𝔸.isTri_cone u).cone_unique (e ▸ t.iso_comp ((𝔸.Q R).map s))
  refine off_Q fun i j => ?_
  let F := faint 𝒜 R (x * 𝔸.x i)
  have k (K : GradedComplex 𝒜 R) := F.prop_iff_of_iso ((HomotopyCategory.homologyFunctorFactors _ _ j).app K)
  exact (k L).1 (F.prop_X₂_of_exact ((HomotopyCategory.homologyFunctor _ _ j).map_distinguished_exact _
    (HomotopyCategory.mappingCone_triangleh_distinguished u)) ((k P).2 (h P (asIso ((𝔸.Q R).map s)) i j)) ((k _).2 (h' _ c i j)))

theorem off_of (h : ∀ (n : ℕ) (m : M.obj (n • 𝔸.h)), ∃ k : ℕ, x.1 ^ k • Tot.of M _ m = 0) : Off x ((𝔸.of R).obj M) := off_Q fun i j => by
  let F := faint 𝒜 R (x * 𝔸.x i)
  obtain rfl | n := eq_or_ne j 0
  · refine F.prop_of_iso (HomologicalComplex.singleObjHomologySelfIso ..).symm ((faint_iff i).2 fun n =>
      .of_ker (0 : _ →ₗ[R] Unit) moduleLength_of_subsingleton fun m _ => (h n m).imp fun k e => ?_)
    rw [(center_commute x _).eq, (𝔸.central i _).mul_pow, mul_smul, e, smul_zero]
  · exact F.prop_of_isZero (HomologicalComplex.isZero_single_obj_homology _ _ _ _ n)

theorem off_of_hrank {k : ℕ} (m : x.1 ^ k ∈ 𝒜 g) (h : ∀ (n : ℕ) j, hrank ((𝔸.toTwist R (x ^ k) g).app X) (n • 𝔸.h) j = 0) : Off x X := by
  obtain ⟨L, rfl⟩ := exists_Q X
  obtain ⟨K, _, s, _, -, sat⟩ := exists_left_fraction (𝟙 ((𝔸.Q R).obj L))
  have e := asIso ((𝔸.Q R).map s)
  refine .of_iso (off_Q fun i j => (faint_iff i).2 fun n => ?_) e.symm
  have z := h n j
  rw [hrank_congr e ((𝔸.twist R g).mapIso e) ((𝔸.toTwist R (x ^ k) g).naturality e.hom).symm,
    hrank_congr (.refl _) ((𝔸.twistQ R g).app K) ((𝔸.toTwist_Q R _ K).trans (Category.id_comp _).symm),
    hrank_Q _ (sat _) (𝔸.saturated_twist.2 (sat _))] at z
  let τ : GrMod.eval 𝒜 (ModuleCat.{0} R) (n • 𝔸.h) ⟶ GrMod.eval 𝒜 _ (n • 𝔸.h + g) := ⟨fun M => M.act _ _ (x ^ k), fun _ _ f => (f.comm ..).symm⟩
  have : erank (τ.app (K.sc j).homology) ≤ 0 := by
    rw [NatTrans.app_homology]; exact ((imageLength_comp_le_right ..).trans (imageLength_comp_le_left ..)).trans z.le
  refine .of_ker ((K.homology j).act _ (_ + g) (x ^ k)).hom (nonpos_iff_eq_zero.1 this) fun t z => ⟨k, ?_⟩
  rw [(center_commute x _).eq, (𝔸.central i _).mul_pow, mul_smul, Tot.smul_of _ m (add_comm ..), z, map_zero, smul_zero]

variable {G' B' S' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜']
  {𝔸' : Axes 𝒜' r}

theorem Off.of_push (φ : Hom 𝔸' 𝔸) {y : Subring.center B'} {g : G'} (m : y.1 ∈ 𝒜' g) (e : φ.ring y = x) (h : Off y ((φ.push R).obj X)) : Off x X := by
  obtain ⟨K, rfl⟩ := exists_Q X
  refine off_Q fun i j => (faint_iff i).2 fun n => ?_
  have := (faint_iff i).1 ((faint 𝒜' R _).prop_of_iso ((K.sc j).mapHomologyIso (φ.res R)) (h _ ((φ.localisationCompPushIso R).app K).symm i j)) n
  rw [← φ.deg_h, ← map_nsmul]
  refine .of_ker _ this fun t z => ((Submodule.Quotient.mk_eq_zero _).1 z).imp fun k z => ?_
  have d := SetLike.pow_mem_graded k (SetLike.mul_mem_graded m (𝔸'.mem i))
  replace z := (Tot.of_eq_zero _).1 ((Tot.smul_of ((φ.res R).obj (K.homology j)) d rfl t).symm.trans z)
  rw [GrMod.restrict_act _ _ φ.mem _ (by rwa [add_sub_cancel_right])] at z
  rwa [← e, ← φ.ring_x, ← map_mul, ← map_pow, Tot.smul_of _ (φ.mem _ _ d) (map_add ..).symm, Tot.of_eq_zero]

end RamanujanBound.Descent
