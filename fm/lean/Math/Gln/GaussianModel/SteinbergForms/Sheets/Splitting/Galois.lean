import Gln.GaussianModel.SteinbergForms.Sheets.Reduction
import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.Galois
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields

noncomputable section

namespace SteinbergForms.Sheets
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField Filter Topology Lin.Sub MeasureTheory

variable {L Ω Ω' : Lin} [World L] [Tensor Ω] [Tensor Ω'] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z} {ι : Type} [Finite ι]
  {X : L.Sub ι} {φ : Z}

theorem HasFrobenius.of_red [ValuedField Ω] [ValuedField Ω'] {e : Maass.PPoint N.field Ω} {x : Maass.PPoint N.field Ω'} (h : HasFrobenius N e φ) (j : SitedFieldEmbedding Ω.Res Ω'.Res)
    (r : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N.field X → red (x X) = j (red (e X))) : HasFrobenius N x φ := by
  have f : Flat N x := fun _ _ _ _ f C n => by rw [r (N.act.constants_le n), ← Hom.map_map, j.rk_eq]; exact h.flat f n
  have : f.reduce.periods = h.flat.reduce.periods := Subgroup.ext fun u => forall₄_congr fun _ _ X m => by
    simp only [Flat.reduce_apply, r m, r (N.act.mem u m), Emb.eq_iff]
  exact ⟨f, this ▸ h.period, this ▸ h.length, fun u m => h.unramified u (this ▸ m)⟩

namespace Split

def limit {K : ℕ → Lin} [∀ i, Tensor (K i)] {F : SubField L} (𝒰 : Ultrafilter ℕ) (x : ∀ i, Maass.PPoint F (K i)) : Maass.PPoint F (FieldUltraproduct 𝒰 K) where
  toFun X := ulim 𝒰 (x · X)
  rk_eq m := tendsto_nhds_unique (tendsto_rk_ultralimit ..) (by simp only [fun i => (x i).rk_eq m, tendsto_const_nhds])
  le_comap a b l := by rw [← ultralimit_comap]; exact ultralimit_mono₄ (.of_forall fun i => (x i).le_comap a b l)
  map_perm g _ m := by simp only [fun i => (x i).map_perm g m, ultralimit_perm]

variable [HasCopies L]

theorem exists_conj (x y : Maass.PPoint N.field Ω) (h : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Θ.field X → y X = x X) :
    ∃ g, Z.pos g = 0 ∧ ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N.field X → y X = x (N.act g X) := by
  obtain ⟨g, c⟩ := ((Theory.out L).facts N.galExt (GaussianFoundations.Integers.rich Θ.constants_le)).conjugate N.field.toLin N.field.toLin x.toPoint y.toPoint fun _ _ X m => by
    simp only [Maass.PPoint.toPoint_apply, N.field.incl_toLin (N.le m), h m]
  exact ⟨g, g.2, fun m => by simpa only [Maass.PPoint.toPoint_apply, Cover.galExt_apply, N.field.incl_toLin m, N.field.incl_toLin (N.act.mem _ m)] using c m⟩

variable (N) in
theorem exists_mean (m : N.field X) {R : Set Site} (r : R.Countable) : ∃ (A : L.Sub ι) (μ : Measure Z.ker), Θ.field A ∧ IsProbabilityMeasure μ ∧ μ.IsOpenPosMeasure ∧
    ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] (x : PartialFieldEmb N.field Ω) Y, On R Y → exc (x A) Y = ∫ g, exc (x (N.act g.1 X)) Y ∂μ := by
  obtain ⟨T, t, o⟩ := exists_on X
  have rich := GaussianFoundations.Integers.rich Θ.constants_le
  obtain ⟨u, S, d, b⟩ := (Theory.out L).exists_normal N.galExt rich (r.union t)
  have f := (Theory.out L).normalFacts rich b
  rw [Set.disjoint_union_left] at d
  replace o := On.mono o d.2.subset_compl_right
  have := u.prob
  have : u.law.IsMulRightInvariant := ⟨fun g => Measure.ext fun V v => by
    rw [Measure.map_apply (by fun_prop) v, ← measureReal_eq_measureReal_iff, ← u.rk_eq v, ← (N.galExt g⁻¹).rk_eq (b.mem V), b.normal _ v, inv_inv,
      u.rk_eq (v.preimage (by fun_prop))]⟩
  have : u.law.inv.IsOpenPosMeasure := isOpenPosMeasure_of_mulLeftInvariant_of_compact _ isCompact_univ (by simp)
  have : u.law.IsOpenPosMeasure := u.law.inv_inv ▸ continuous_inv.isOpenPosMeasure_map inv_surjective
  refine ⟨_, u.law, f.direct_image m o, u.prob, inferInstance, fun {Ω} _ _ x Y oY => ?_⟩
  obtain ⟨v, rfl⟩ := u.exists_image N.field.incl.toEmb fun V => N.field.exists_incl (b.mem V)
  have ov (V) : On S (v V) := N.field.incl.on_iff.1 (b.on V)
  have oA (g : Z.ker) : On Sᶜ (N.field.toLin (N.act g.1 X)) := N.field.toLin.toPPoint.on (N.act.mem _ m) (N.act.on _ m o)
  have h := v.hasIntegral (N.field.toLin.continuous (fun g : Z.ker => N.act.mem g.1 m) ((N.act.continuous m).comp continuous_subtype_val)).stronglyMeasurable ov oA
  have one := h.of_emb N.field.incl.toEmb fun g V => (On.indep_compl (b.on V) (N.field.incl.on (oA g))).symm
  have two := (h.of_emb x.toSitedFieldEmbedding.toEmb fun g V => (On.indep_compl (x.toSitedFieldEmbedding.on (ov V)) (x.toSitedFieldEmbedding.on (oA g))).symm).exc_eq_integral
    (Label.hasIntegral_const fun V => On.indep oY (x.toSitedFieldEmbedding.on (ov V)) d.1)
  have e (g : Z) : N.field.incl (N.field.toLin (N.act g X)) = N.act g X := N.field.incl_toLin (N.act.mem _ m)
  simp only [e, PartialFieldEmb.toFEmb_apply] at one two
  have := (Label.hasIntegral ((N.act.continuous m).comp continuous_subtype_val).stronglyMeasurable b.on fun _ => N.act.on _ m o).dist_eq one
  exact (congrArg (fun A => exc (x A) Y) (dist_eq_zero.1 (this.trans (by simp)))).trans two

theorem excess_eq_of_forall_le [Complete Ω] [Complete Ω'] (x : PartialFieldEmb N.field Ω) (y : Maass.PPoint N.field Ω') {K : Lin} [Ranked K] (i : Spec K Ω) (j : Spec K Ω')
    (eq : ∀ {ι : Type} [Finite ι] {X : L.Sub ι} (Y), Θ.field X → exc (y X) (j Y) = exc (x X) (i Y))
    (Y : K.Sub ι) (le : ∀ X, N.field X → exc (y X) (j Y) ≤ exc (x X) (i Y)) (m : N.field X) : exc (y X) (j Y) = exc (x X) (i Y) := by
  let z := y.toPartialFieldEmb fun ι _ X Y p q => by
    rw [Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, ← y.map_prod p q]
    refine (Eigen.point_map N.galExt.isGaloisExt (GaussianFoundations.Integers.rich Θ.constants_le) y (fun _ _ _ _ f X m => ?_) _ (N.field.toClass.prod p q)).ge
    rw [← y.map_map_of_sups N.le (fun ι _ X Y p q => ?_) f m, y.rk_eq (N.field.map (N.le m))]
    have := eq (relOfMat (-1)) (Θ.field.toClass.prod p q)
    have k {Ω : Lin} [Ranked Ω] (X Y : Ω.Sub ι) : exc (X.prod Y) (relOfMat (-1)) = rk (X ⊔ Y) := by
      rw [Lin.Sub.sup_eq_map, show relOfMat (-1) = (.ker (.fst + .snd) : Ω.Sub (ι ⊕ ι)) by ext; simp [relOfMat, ← neg_add', -neg_add_rev], excess_eq_rank_sub_rank_inf₂]
      linarith [rk_exact (.fst + .snd) (X.prod Y)]
    rw [i.map_relOfMat, j.map_relOfMat, x.map_prod (N.le p) (N.le q), y.map_prod (N.le p) (N.le q), k, k, ← x.map_sup (N.le p) (N.le q),
      x.rk_eq (N.le (Class.sup _ p q))] at this
    exact this.ge
  obtain ⟨⟨S, s, a⟩, T, t, b⟩ := And.intro (exists_on (i Y)) (exists_on (j Y))
  obtain ⟨A, μ, k, _, _, h⟩ := exists_mean N m (s.union t)
  have cont {Ω : Lin} [Tensor Ω] (x : PartialFieldEmb N.field Ω) (Y) : Continuous fun g : Z.ker => exc (x (N.act g.1 X)) Y := by
    have := x.continuous (fun g : Z.ker => N.act.mem g.1 m) ((N.act.continuous m).comp continuous_subtype_val); fun_prop
  have int {Ω : Lin} [Tensor Ω] (x : PartialFieldEmb N.field Ω) (Y) := (cont x Y).integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have := (integral_eq_iff_of_ae_le (int z (j Y)) (int x (i Y)) (.of_forall fun g => le _ (N.act.mem _ m))).1
    ((h z _ (On.inr b)).symm.trans ((eq Y k).trans (h x _ (On.inl a))))
  simpa [z, N.act.one_apply m] using congrFun (((cont z _).ae_eq_iff_eq μ (cont x _)).1 this) 1

end Split
end SteinbergForms.Sheets
