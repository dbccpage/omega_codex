import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.ValuedFields.Ring

namespace SteinbergForms.Absolute.Valued
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub
open GaussianFoundations.Laurent (Op)
open Maass.Adic.Scalars (val)
open Maass.Reduction.ValuationRanks.Valuations (HasValue)
variable {F k : Lin} [Tensor F] [Complete F] [Tensor k] [Complete k] [IsRich k] (v : Prevaluation F) {e : PartialFieldEmb v.const k}

theorem exists_join (h : AbsoluteOver e) : ∃ (L : Lin) (_ : Tensor L) (_ : Complete L) (w : Prevaluation L) (x : Galois.Point F L) (j : SitedFieldEmbedding k L),
    w.const = j.range ∧ (∀ ⦃θ : ℝ⦄, 0 < θ → ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) (X : F.Sub ι), w.test θ f (x X) = v.test θ f X) ∧
    (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : F.Sub ι⦄, v.const X → x X = j (e X)) ∧ ∀ s, x (val (v s)).graph = (val (w s)).graph := by
  obtain ⟨R, _, _, f, a, b, ⟨P⟩⟩ := exists_place h
  obtain ⟨x, gx⟩ := (hasBases v.constants).exists_point (P.act.comp f.old) (by simp [a, P.act_smul])
  obtain ⟨y, gy⟩ := hasBases_id.exists_point ((P.act.comp f.new).comp (Subring.subtype _)) fun g a => (congrArg P.act (b g a.1)).trans (P.act_smul ..)
  replace gy (b) : y (Op.graph b) = (P.act (f.new b)).graph := gy ⟨b, mem_integralOperators_id b⟩
  let j := y.toSitedFieldEmbedding fun _ _ X Y => (rk_sup_eq_of_forall_integral (fun b => mem_integralOperators_iff_graph.2 ⟨_, gy b⟩) X Y).ge
  have const ⦃ι : Type⦄ [Finite ι] ⦃X : F.Sub ι⦄ (c : v.const X) : x X = j (e X) := by
    have : IsRich v.const.lin := ⟨(Laurent.rich_lin_of_rich v.constants.rich).out⟩
    let i := e.after v.const.incl fun _ _ => v.const.incl_mem
    have q (b : Op v.const.lin) : y (i b.graph) = (P.act (f.new (b.map i.toHom))).graph := by rw [← gy, Op.graph_map]
    obtain ⟨X, rfl⟩ := v.const.exists_incl c
    refine (hasBases_id.ext (y := (y.comp i.toPoint).toSpec) (z := (x.comp v.const.incl.toPoint).toSpec) (fun b _ => mem_integralOperators_iff_graph.2 ⟨_, q b⟩) (fun b _ => ?_) X).symm
    have c : v.const (b.map v.const.incl.toHom).graph := by simp
    have := gx ⟨_, const_mem v c⟩
    rwa [RingHom.comp_apply, f.const (a := ⟨_, const_mem v c⟩) (b := b.map i.toHom) c (by simp [i]), ← q, Op.graph_map] at this
  have sup {ι : Type} [Finite ι] (X Y : k.Sub ι) : rk (P.point (j X) ⊔ P.point (j Y)) = rk (X ⊔ Y) :=
    rk_sup_eq_of_forall_integral (y := (P.point.comp y).toSpec) (fun b => mem_integralOperators.2 (by simpa only [← gy] using! P.integral (f.new b))) X Y
  let O := old j.range
  have mem ⦃ι : Type⦄ [Finite ι] (X : F.Sub ι) : O (x X) :=
    v.constants.rich.value_mem_overfield (y := x.toPPoint ⊤) (σ := (j.toPartialFieldEmb ⊤).comp e fun _ _ _ _ => trivial) ⟨le_top, fun c => const c⟩
      (fun _ _ _ _ => j.range_self _) trivial (v.constants.old X)
  let x' := (O.toLin.toPPoint.comp (x.toPPoint ⊤) fun _ _ X _ => mem X).total
  let j' := j.codRestrict O fun _ _ X => Nullstellensatz.Constants.le_baseConstantPart (j.range_self X)
  let z := P.point.comp O.incl.toPoint
  have ix {ι : Type} [Finite ι] (X : F.Sub ι) : O.incl (x' X) = x X := O.incl_toLin (mem X)
  have ij {ι : Type} [Finite ι] (X : k.Sub ι) : O.incl (j' X) = j X := j.incl_codRestrict ..
  have zx {ι : Type} [Finite ι] (X : F.Sub ι) : z.comp x' X = P.point (x X) := congrArg _ (ix X)
  have zj {ι : Type} [Finite ι] (X : k.Sub ι) : z (j' X) = P.point (j X) := congrArg _ (ij X)
  have const' ⦃ι : Type⦄ [Finite ι] ⦃X : F.Sub ι⦄ (c : v.const X) : x' X = j' (e X) := O.incl.eq_iff.1 (by rw [ix, ij, const c])
  have one : x (val (v 1)).graph = (P.act (f.old (uniformiser v))).graph := toMap_uniformiser v ▸ gx _
  obtain ⟨w, c, s, t⟩ := exists_prevaluation (v := v) (x := x') (z := z) (C := j'.range)
    ⟨j'.rich_range, fun X => (j'.rich_range.exchangeable_image_iff O.incl).1 (by rw [show j'.range.image O.incl = j.range by ext; simp [ij]]; exact O.incl_mem X),
      by rintro _ _ _ _ ⟨X, -, rfl⟩ ⟨Y, -, rfl⟩; rw [zj, zj, sup, ← Hom.map_sup, Emb.rk_eq]⟩
    (fun _ _ X Y a b => by rw [const' a, const' b, zj, zj, sup, ← e.map_sup a b, e.rk_eq (v.const.sup a b)])
    (fun a m => mem_integralOperators.2 (O.incl.eq_iff.1 (by simp [ix, gx ⟨a, m⟩])))
    (fun a m => mem_integralOperators.2 (by rw [zx, gx ⟨a, m⟩]; exact P.integral _))
    (.of_le fun u w r => by rw [zx, one] at r; simpa [eq_comm] using P.zero r)
    fun h => P.ne_zero (Op.graph_inj.1 (by rw [← one, ← ix, h, Hom.map_graph]; exact congrArg Lin.Map.graph (Eq.trans (by simp) toMap_zero.symm)))
  exact ⟨O.lin, _, inferInstance, w, x', j', c, t, const', s⟩

theorem exists_valued (h : AbsoluteOver e) : ∃ (K : Lin) (_ : Tensor K) (_ : ValuedField K) (x : Galois.Point F K) (j : SitedFieldEmbedding k K),
    j.range ≤ Data.const ∧ IsTrivialValuationOn j ∧
    (∀ ⦃θ : ℝ⦄, 0 < θ → ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) (X : F.Sub ι), test θ f (x X) = v.test θ f X) ∧
    (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : F.Sub ι⦄, v.const X → x X = j (e X)) ∧ ∀ s, scalarGraph s = x (val (v s)).graph := by
  obtain ⟨L, _, _, w, x, j, c, t, const, s⟩ := exists_join v h
  obtain ⟨K, _, _, y, t', c', s'⟩ := exists_valuedField w
  have u ⦃θ : ℝ⦄ (p : 0 < θ) ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) (X) : test θ f (y (j X)) = rk (X.map f) := by
    rw [t' p, test_const w f (c.ge (j.range_self X)) p, ← Hom.map_map, Emb.rk_eq]
  obtain ⟨i, q⟩ : ∃ i : SitedFieldEmbedding k K, ∀ {ι : Type} [Finite ι] (X : k.Sub ι), i X = y (j X) := ⟨(y.comp j.toPoint).toSitedFieldEmbedding fun _ _ X Y => by
    rw [Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, ← Lax.map_prod, ← u one_pos]; exact test_le_rk_map .., fun _ => rfl⟩
  exact ⟨K, inferInstance, inferInstance, y.comp x, i, i.range_le.2 fun _ _ X => q X ▸ c' (c.ge (j.range_self X)), by simpa only [IsTrivialValuationOn, q] using u,
    fun θ p _ _ _ _ f X => (t' p f _).trans (t p f X), fun _ _ X m => (congrArg (y ·) (const m)).trans (q _).symm, fun r => (s' r).trans (congrArg (y ·) (s r).symm)⟩

end SteinbergForms.Absolute.Valued
