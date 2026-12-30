import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.AlgebraicGerms
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.Defs

noncomputable section
namespace RankTwoForms.Hybrid.EigenvalueCorrelation
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Descent Arithmetic ArithmeticSynthesis Filter Topology

variable {L Ω : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {τ : Scale} {W : AllFields τ L}
  {Y : Planes.Coordinate W} (R : S.Realises Y) {I J ι : Type} [Finite ι] {𝒰 : Ultrafilter I} {σ : I → LogLeg}

abbrev whole (big : Tendsto σ 𝒰 remote) : Coeff S := ⟨FieldUltrapower 𝒰 L, (R.atLegs (Legs.generic big)).toSitedFieldEmbedding⟩

@[simps] def reindex (big : Tendsto σ 𝒰 remote) {𝒳 : Ultrafilter J} {u} (t : Tendsto u 𝒳.toFilter 𝒰.toFilter) : (whole R big).Hom (whole R (big.comp t)) where
  emb := FieldUltraproduct.reindex (fun _ => L) t
  comm := SitedFieldEmbedding.ext fun _ _ X => R.ext_const ((FieldUltraproduct.reindex (fun _ => L) t).compPartialFieldEmb _) _ (fun X h => by simp [R.atLegs_base _ h])
    (fun g m _ => by rw [SitedFieldEmbedding.compPartialFieldEmb_apply, R.atLegs_value, R.atLegs_value]; simp) (S.const.incl_mem X)

theorem tendsto_legs {𝒳 : I → Ultrafilter J} {σ : I → J → LogLeg} (big : ∀ i, Tendsto (σ i) (𝒳 i) remote) : Tendsto (fun p => σ p.1 p.2) (uiter 𝒰 𝒳).toFilter remote :=
  tendsto_remote.2 <| tendsto_atTop.2 fun r => eventually_uiter.2 (.of_forall fun i => (tendsto_remote.1 (big i)).eventually_ge_atTop r)

variable (𝒰) in
@[simps] def flatten {𝒳 : I → Ultrafilter J} {σ : I → J → LogLeg} (big : ∀ i, Tendsto (σ i) (𝒳 i) remote) :
    (uprod 𝒰 fun i => whole R (big i)).Hom (whole R (tendsto_legs (𝒰 := 𝒰) big)) where
  emb := FieldUltraproduct.flatten 𝒰 𝒳 fun _ _ => L
  comm := SitedFieldEmbedding.ext fun _ _ X => by
    refine R.ext_const ((FieldUltraproduct.flatten 𝒰 𝒳 fun _ _ => L).compPartialFieldEmb (.ulim 𝒰 fun i => R.atLegs (Legs.generic (big i)))) _ (fun X h => ?_) (fun g m _ => ?_) (S.const.incl_mem X)
    · simp only [SitedFieldEmbedding.compPartialFieldEmb_apply, PartialFieldEmb.ultralimit_apply, R.atLegs_base _ h]; exact FieldUltraproduct.flatten_ultralimit (M := fun _ _ => L) fun _ _ => R.emb X
    · simp only [SitedFieldEmbedding.compPartialFieldEmb_apply, PartialFieldEmb.ultralimit_apply, R.atLegs_value]; exact FieldUltraproduct.flatten_ultralimit (M := fun _ _ => L) _

variable {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings] [Q.Taylor] [Q.Rationals] [Q.HasMembers Y] (C : Arithmetic.Closure Θ) (Λ : Arithmetic.Legs)

@[simps] def toWhole {P} (l : Λ.base Q Θ.field ≤ P) : (ArithmeticSynthesis.coeff R Q Λ l).Hom (whole R Λ.tendsto_legs) := ⟨P.incl, SitedFieldEmbedding.ext fun _ _ => incl_f R Q Λ l⟩

theorem ratField_sub_over_ofBase_range ⦃ι : Type⦄ [Finite ι] (X : (ratField R Q Λ).k.Sub ι) : old (ofBase R Q Λ inf_le_left).emb.range X :=
  ((ofBase R Q Λ inf_le_left).emb.rich_range.exchangeable_image_iff (Λ.rational Q Θ.field).incl).1 (auxiliaryOperator_mono ((Legs.constants_le_base (Q := Q) le_rfl).trans fun _ _ Z z => by
    exact ⟨_, SitedFieldEmbedding.range_self _ (SubField.toLin _ Z), (SubField.incl_inclusion inf_le_left _).trans (SubField.incl_toLin z)⟩) (ArithmeticSynthesis.ultrapower_constants_condition _))

theorem rational_le : Λ.rational Q Θ.field ≤ Θ.field.upow Λ.𝒰 := fun _ _ X m => by
  obtain ⟨A, a, rfl⟩ := (Legs.rational_iff le_rfl).1 m
  refine SubField.uprod_ultralimit_iff.2 fun ε p => ?_
  obtain ⟨δ, q, l⟩ := exists_between (lt_min one_pos (half_pos p))
  rw [lt_min_iff] at l
  filter_upwards [a.near δ q, (tendsto_remote.1 Λ.tendsto_legs).eventually_ge_atTop 0] with n ⟨B, s, d⟩ z
  obtain ⟨Z, m, -, k, -⟩ := s.low (t := posn (Λ.σ n)) (Real.exp_le_exp.2 (mul_le_of_le_one_left z l.1.le))
  exact ⟨Z, m, (dist_triangle_right _ _ (B (posn (Λ.σ n)))).trans_lt (by linarith [d (posn (Λ.σ n)) le_rfl])⟩

structure Frame where
  (F E M : Coeff S)
  e : (baseField R Q Λ).Hom F
  i : (baseField R Q Λ).Hom E
  j : F.Hom M
  κ : E.Hom M
  comm : κ.comp i = j.comp e
  gal : IsGal j
  gal' : IsGal i
  closed : IsClosure (⊤ : SubField E.k) ⊤
  incl : M.Hom (whole R Λ.tendsto_legs)
  base : incl.comp (j.comp e) = toWhole R Q Λ le_rfl
  mem {ι : Type} [Finite ι] (X : M.k.Sub ι) : C.field.upow Λ.𝒰 (incl.emb X)
  range : (incl.comp j).emb.range = Λ.far L ⊓ Θ.field.upow Λ.𝒰
  value : (alg R Q C).Hom M
  incl_value {ι : Type} [Finite ι] (X : (alg R Q C).k.Sub ι) : incl.emb (value.emb X) = C.eval Λ.tendsto_legs 1 (SubField.incl _ X)

variable {R Q C Λ} in
abbrev Frame.fields (T : Frame R Q C Λ) : Fields S := ⟨_, _, _, _, T.e, T.i, T.j, T.κ, T.comm, T.gal, T.closed⟩

theorem eval_far {a : LogLeg → C.G → L.Sub ι} (h : C.IsFunction C.field a) : Λ.far L (ulim Λ.𝒰 fun n => a (Λ.σ n) 1) := by
  refine ((Λ.far L).closed ι).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨c, k⟩ := h.exists_ht (half_pos p)
  have : Nonempty {X : L.Sub ι // Bdl X} := ⟨⊤, by simp⟩
  obtain ⟨X, k⟩ := Eventually.choice (r := fun n (X : {X : L.Sub ι // Bdl X}) => ht X.1 ≤ c * (Λ.σ n).1.exp ∧ dist (a (Λ.σ n) 1) X ≤ ε / 2)
    ((Λ.tendsto_legs.eventually k).mono fun _ k => let ⟨X, _, b, k⟩ := k 1; ⟨⟨X, b⟩, k⟩)
  refine ⟨ulim Λ.𝒰 (X ·), Legs.IsFar.mem ⟨fun n => (X n).2, fun δ q => ?_⟩, (dist_ultralimit_le (k.mono fun _ => And.right)).trans_lt (half_lt_self p)⟩
  filter_upwards [k, (Λ.tendsto.const_mul_atTop q).eventually_ge_atTop c] with n k l
  grw [k.1, l, mul_assoc]

instance : Nonempty (Frame R Q C Λ) := by
  have le : Λ.base Q Θ.field ≤ Λ.far L ⊓ Θ.field.upow Λ.𝒰 := le_inf inf_le_right (inf_le_left.trans (rational_le Q Λ))
  have rich {P} (l : Λ.base Q Θ.field ≤ P) : P.Rich := ArithmeticSynthesis.rich_of_ultrapower_le ((Legs.constants_le_base le_rfl).trans l)
  have r := Integers.rich Θ.constants_le
  obtain ⟨M, l, m⟩ := ((C.isClosure.self r).isClosure_ultrapower (Integers.rich (Θ.constants_le.trans C.le)) Λ.𝒰).exists_closure_le (rich le)
    (inf_le_right.trans (SubField.ultrapower_mono C.le))
  have low := le.trans m.1.le
  obtain ⟨E, k, e⟩ := (m.self (rich le)).exists_closure_le (rich le_rfl) low
  have := (rich e.1.le).isRich_lin
  have lift {P} (h : Λ.base Q Θ.field ≤ P) (l : P ≤ M) := exists_lift (toWhole R Q Λ low) (toWhole R Q Λ h) fun _ _ X => M.range_incl.ge (l (P.incl_mem X))
  obtain ⟨j, ej⟩ := lift le m.1.le; obtain ⟨κ, eκ⟩ := lift e.1.le k
  have base {P} (h : Λ.base Q Θ.field ≤ P) : (toWhole R Q Λ h).comp (ofBase R Q Λ h) = toWhole R Q Λ le_rfl := hom_ext fun _ _ => SubField.incl_inclusion h
  have key (u : PartialFieldEmb C.field _) (g : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, C.field X → C.germs C.field (u X))
      (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, Θ.field X → ∃ a, C.IsFunction C.field a ∧ u X = C.germ a ∧ ∀ t, Θ.field (a t 1))
      ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄ (x : C.field X) : (M.preimage (C.eval Λ.tendsto_legs 1).toSitedFieldEmbedding).image (SubField.incl _) (u X) := by
    refine ⟨SubField.toLin _ (u X), ?_, SubField.incl_toLin (g x)⟩
    change M (C.eval Λ.tendsto_legs 1 (SubField.incl _ _))
    rw [SubField.incl_toLin (g x)]
    refine C.isClosure.1.mem_closed r ((C.eval Λ.tendsto_legs 1).comp u g) (m.self (rich le)) (rich low).1 (fun _ _ X x => ⟨C.le x, m.1.le ?_⟩) x x
    obtain ⟨a, f, e, k⟩ := h x
    rw [PartialFieldEmb.comp_apply, e, C.eval_germ _ _ f]
    exact ⟨eval_far C Λ f, SubField.uprod_ultralimit (.of_forall fun _ => k _)⟩
  have mem := (C.germs_le (F := C.field)).2 ⟨key ((udiag infinity L).toPartialFieldEmb _) (fun _ _ _ => C.udiag_mem) fun _ _ X x => ⟨_, .const (C.le x), rfl, fun _ => x⟩,
    key C.far (fun _ _ _ => C.far_mem) fun _ _ X x => ⟨_, .move (C.le x), rfl, fun t => by
      rw [C.move_base t 1 x, C.act_base t x]; exact Θ.cover.act.mem _ x⟩⟩
  obtain ⟨v, ev⟩ := exists_lift (E := alg R Q C) (toWhole R Q Λ low) ⟨(C.eval Λ.tendsto_legs 1).toSitedFieldEmbedding, SitedFieldEmbedding.ext fun _ _ => eval_alg R Q C Λ.tendsto_legs⟩ fun _ _ X => by
    obtain ⟨Z, z, e⟩ := mem (SubField.incl_mem _ X)
    exact M.range_incl.ge ((Emb.eq_iff _).1 e ▸ z)
  have b : (toWhole R Q Λ low).comp (j.comp (ofBase R Q Λ le)) = toWhole R Q Λ le_rfl := by rw [← comp_assoc, ej, base]
  have c : (toWhole R Q Λ low).comp (κ.comp (ofBase R Q Λ e.1.le)) = toWhole R Q Λ le_rfl := by rw [← comp_assoc, eκ, base]
  exact ⟨⟨_, _, _, ofBase R Q Λ le, ofBase R Q Λ e.1.le, j, κ,
    hom_ext fun _ _ X => M.incl.eq_iff.1 congr($(c.trans b.symm).emb X),
    isGal j (toWhole R Q Λ low) (by simpa only [ej, toWhole_emb, SubField.range_incl] using m.1),
    isGal _ (toWhole R Q Λ e.1.le) (by simpa only [base, toWhole_emb, SubField.range_incl] using e.1),
    .of_closed_range (rich_top (Ω := E.lin)) (E.incl.toPartialFieldEmb ⊤) (by change IsClosure E.incl.range E.incl.range; simpa only [SubField.range_incl] using e.self (rich le_rfl)),
    _, b, fun X => l (M.incl_mem X), by rw [ej]; exact SubField.range_incl _, v, fun X => congr($(ev).emb X)⟩⟩

end RankTwoForms.Hybrid.EigenvalueCorrelation
