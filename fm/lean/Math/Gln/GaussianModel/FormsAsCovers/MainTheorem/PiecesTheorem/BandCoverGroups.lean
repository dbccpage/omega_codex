import Gln.GaussianModel.FormsAsCovers.Correspondence.WeilSubgroupLabels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.UnitsOnBand.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.ProfileMeans

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Laurent Filter Topology Powers Closed MeasureTheory
open Grand (Arith thetaCode HasField Fld)
open FormsAsCovers.Close (flow)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n))] [Graph.IsGauss (Fld n)] {Z : GaussianFoundations.Flow} {W : Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)} {f : flow Λ → ℝ}

variable (W) in
def toCover : Motives.Onto (Weil L) Z := let q := (exists_restriction (M := W) (absolute L) (CoverField.of W).le_closure).choose; ⟨q.1, q.onto, q.pos⟩

theorem act_toCover (u) {ι : Type} [Finite ι] {X : L.Sub ι} : W.field X → (absolute L).act u X = W.act ((toCover W).hom u) X :=
  (exists_restriction (M := W) (absolute L) (CoverField.of W).le_closure).choose_spec u X

def padded (f : flow Λ → ℝ) : Z → ℝ := Function.extend (Subtype.val : Λ.group → Z) f 0

theorem padded_of (z : flow Λ) : padded f z.1 = f z := Subtype.val_injective.extend_apply ..
theorem padded_off {z} (h : z ∉ Λ.group) : padded f z = 0 := Function.extend_apply' _ _ _ fun ⟨x, e⟩ => h (e ▸ x.2)

theorem padded_compact (c : Continuous f) (k : HasCompactSupport f) : Continuous (padded f) ∧ HasCompactSupport (padded f) :=
  ⟨HasCompactSupport.continuous_extend_zero Λ.isOpen c k, k.extend_zero continuous_subtype_val⟩

variable (Λ) in
theorem exists_index : ∃ a : NNReal, ∀ {f : flow Λ → ℝ}, Continuous f → HasCompactSupport f → a * ∫ z, padded f z = ∫ z, f z := by
  let q : flow Λ →* Z := Λ.group.subtype
  have o : IsOpenEmbedding q := Λ.isOpen.isOpenEmbedding_subtypeVal
  have := Measure.IsHaarMeasure.comap (mH := inferInstance) (volume : Measure Z) o
  refine ⟨Measure.haarScalarFactor volume (.comap q volume), fun {f} c k => ?_⟩
  rw [Measure.integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport volume (.comap q volume) c k, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := .range q)
    fun z h => padded_off fun m => h ⟨⟨z, m⟩, rfl⟩, ← o.measurableEmbedding.map_comap, o.measurableEmbedding.integral_map]
  simp [show ∀ x, padded f (q x) = f x from padded_of, NNReal.smul_def]

theorem integral_padded (c : Continuous f) (k : HasCompactSupport f) : ∫ u, (exists_index Λ).choose * padded f ((toCover W).hom u⁻¹) = ∫ z, f z := by
  rw [integral_const_mul, integral_inv_eq_self (padded f <| (toCover W).hom ·), Fibres.integral_onto _ (padded_compact c k).1 (padded_compact c k).2, (exists_index Λ).choose_spec c k]

def _root_.FormsAsCovers.Summit.LieCover.Fixed (C : LieCover Λ) (u : Weil L) : Prop := ∃ z : flow Λ, z.1 = (toCover W).hom u ∧ C.q z = 1

theorem fixed_iff (C : LieCover Λ) {u} (flat : (Weil L).pos u = 0) : C.Fixed u ↔ ∀ (ι : Type) [Finite ι] (X : L.Sub ι), C.cover.field X → (absolute L).act u X = X := by
  obtain ⟨f, r, e⟩ := C.restricts
  have act {ι : Type} [Finite ι] {X : L.Sub ι} (m : C.cover.field X) : (absolute L).act u X = C.cover.act (f ((toCover W).hom u)) X := by rw [act_toCover u (r.1 m), r.4 _ m]
  refine ⟨fun ⟨z, p, q⟩ _ _ X m => by rw [act m, ← p, ← show _ = f z.1 from e z, q, _root_.map_one]; exact C.cover.act.one_apply m, fun h => ?_⟩
  have one := C.cover.faithful (f ((toCover W).hom u)) (by rw [r.3, (toCover W).3, flat]) fun ι _ X m => (act m).symm.trans (h ι X m)
  have : Λ.group.FiniteIndex := ⟨Λ.index ▸ Module.finrank_pos.ne'⟩
  have le : Λ.group ≤ C.labels.group.comap f.1 := fun z m => show f (Period.Fast.incl Λ ⟨z, m⟩) ∈ C.labels.group from e _ ▸ (C.q _).2
  have eq := le.eq_of_not_lt fun l => (Subgroup.index_strictAnti l).ne ((Subgroup.index_comap_of_surjective _ r.surjective).trans (C.labels.index.trans Λ.index.symm))
  exact ⟨⟨_, eq.ge (show f ((toCover W).hom u) ∈ C.labels.group from one ▸ one_mem _)⟩, rfl, Subtype.ext ((e _).trans one)⟩

variable (Λ) in
structure Weight where
  ψ : flow Λ → ℝ
  continuous : Continuous ψ
  compact : HasCompactSupport ψ
  nonneg : 0 ≤ ψ
  total : ∫ z, ψ z = 1

namespace Weight
variable (p : Weight Λ)

def lifted (u : Weil L) : ℝ := (exists_index Λ).choose * padded p.ψ ((toCover W).hom u⁻¹)

@[fun_prop] theorem continuous_lifted : Continuous p.lifted := continuous_const.mul ((padded_compact p.2 p.3).1.comp ((toCover W).hom.2.comp continuous_inv))

def symmetries : Subgroup ((Weil L).ker × (Weil L).ker) where
  carrier := {g | ∀ σ, p.lifted (g.1 * σ * g.2.1⁻¹) = p.lifted σ}
  one_mem' := by simp
  mul_mem' a b σ := by simpa [mul_assoc] using (a _).trans (b σ)
  inv_mem' a σ := (a _).symm.trans (by simp [mul_assoc])

instance : CompactSpace p.symmetries := isCompact_iff_compactSpace.1 <| IsClosed.isCompact <| by
  change IsClosed {g | ∀ _, _}; rw [Set.setOf_forall]; exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)

def zone : Zone (Weil L) p.symmetries where
  ψ := p.lifted
  profile :=
    have k : HasCompactSupport p.lifted := ((Fibres.compact_comp (toCover W) (padded_compact p.2 p.3).2).comp_homeomorph (.inv _)).mul_left
    ⟨fun u => mul_nonneg (by simp) (Function.extend_nonneg p.nonneg le_rfl _), p.continuous_lifted.integrable_of_hasCompactSupport k, k⟩
  continuous := p.continuous_lifted
  mass_eq := (integral_padded p.2 p.3).trans p.total
  π b := .comp (.comp ⟨(Weil L).ker.subtype, continuous_subtype_val⟩ (cond b (.fst ..) (.snd ..))) ⟨p.symmetries.subtype, continuous_subtype_val⟩
  flat _ _ := (show ∀ g : (Weil L).ker, (Weil L).pos g = 0 from fun g => by simpa using g.2) _
  invariant g := g.2

def graph : C(p.zone.Space, flow Λ) :=
  ⟨fun σ => ⟨(toCover W).hom σ.1⁻¹, closure_minimal (s := p.lifted.support) (fun u m => by_contra fun h => m (mul_eq_zero_of_right _ (padded_off h)))
    ((Λ.group.isClosed_of_isOpen Λ.isOpen).preimage ((toCover W).hom.2.comp continuous_inv)) σ.2⟩, ((toCover W).hom.2.comp continuous_subtype_val.inv).subtype_mk _⟩

theorem integral_graph (c : Continuous f) : integral p.zone.μ (f <| p.graph ·) = ∫ z, p.ψ z * f z := by
  rw [← integral_padded (f := fun z => p.ψ z * f z) (p.2.mul c) p.3.mul_right]
  refine ((congrArg _ (funext fun σ => (padded_of (p.graph σ)).symm)).trans (p.zone.integral_μ (padded f <| (toCover W).hom ·⁻¹))).trans (congrArg _ (funext fun u =>
    (mul_assoc ..).trans (congrArg _ ?_)))
  generalize (toCover W).hom u⁻¹ = z; by_cases m : z ∈ Λ.group
  exacts [by simp only [fun f => padded_of (f := f) ⟨_, m⟩], by simp [padded_off m]]

theorem graph_mem {S : Set (flow Λ)} (c : IsClosed S) (h : ∀ z, p.ψ z ≠ 0 → z ∈ S) (σ) : p.graph σ ∈ S := by
  obtain ⟨z, m, e⟩ : (toCover W).hom σ.1⁻¹ ∈ (Subtype.val : Λ.group → Z) '' S := closure_minimal (s := p.lifted.support)
    (t := (fun u : Weil L => (toCover W).hom u⁻¹) ⁻¹' ((Subtype.val : Λ.group → Z) '' S)) (fun u m =>
    have i := not_imp_comm.1 padded_off (right_ne_zero_of_mul m); ⟨⟨_, i⟩, h _ ((padded_of ⟨_, i⟩).symm.trans_ne (right_ne_zero_of_mul m)), rfl⟩)
    (((Λ.group.isClosed_of_isOpen Λ.isOpen).isClosedMap_subtype_val S c).preimage ((toCover W).hom.2.comp continuous_inv)) σ.2
  exact (Subtype.ext e : z = p.graph σ) ▸ m

variable {L' Ω : Lin} [World L'] [GaussianFoundations.Sheaves L'] [Places L'] [Tensor Ω] [Complete Ω] [Products Ω] {R : Realisation (absolute L) L'} {k : SubField Ω}
  {σ : SitedFieldEmbedding (CoverField.closure L).Sq Ω} (H : ContainsCurveConstants R k σ) {C D : LieCover Λ}

theorem fixes_iff {g} : (∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), square (.of C.cover) k σ X → H.galExt g X = X) ↔ ∀ b, C.Fixed (cond b g.1 g.2).1 := by
  simp only [fun u : (Weil L).ker => fixed_iff C (u := u) (by simpa using u.2)]
  have key b {ι : Type} [Finite ι] (A : (CoverField.closure L).lin.Sub ι) :
      H.galExt g (σ (leg _ b A)) = σ (leg _ b A) ↔ (absolute L).act (cond b g.1 g.2).1 (CoverField.incl _ A) = CoverField.incl _ A := by
    exact (H.galExt_leg g b A).congr_left.trans <| σ.eq_iff.trans <| (leg _ b).eq_iff.trans <|
      (CoverField.closure L).incl.eq_iff.symm.trans ((absolute L).galExt.incl_action _ A).congr_left
  have e {ι : Type} [Finite ι] (A : (CoverField.of C.cover).lin.Sub ι) : (CoverField.closure L).incl (intoClosure _ A) = (CoverField.of C.cover).field.incl A :=
    SubField.incl_inclusion (CoverField.of C.cover).le_closure A
  refine ⟨fun h b ι _ X m => ?_, fun h _ _ X m => (show square (.of C.cover) k σ ≤ .equalizer ((H.galExt g).after (.id Ω) fun _ _ _ => H.gen.ge trivial) (.id Ω) from sup_le
    (fun _ _ _ x => (H.galExt.fixed_iff.1 (SubField.sup_left x)).2 _) (range_le_of_legs fun b _ _ A => ?_)) m⟩
  · obtain ⟨A, rfl⟩ := (CoverField.of C.cover).field.exists_incl m
    simpa only [e] using (key b (intoClosure _ A)).1 (h _ _ (toClosure_leg (F := .of C.cover) b A ▸ SubField.sup_right ((σ.comp _).range_self _)))
  exact (congrArg (fun X => H.galExt g (σ X) = σ X) (toClosure_leg b A)).mpr ((key b (intoClosure _ A)).2 (by simpa only [e] using h b _ _ ((CoverField.of C.cover).field.incl_mem A)))

variable (C) in
def group : Subgroup p.symmetries := (H.action p.zone).fixing (square (.of C.cover) k σ)

theorem mem_group {g} : g ∈ p.group H C ↔ ∀ b, C.Fixed (cond b g.1.1 g.1.2).1 := fixes_iff H (g := g.1)

theorem group_anti (l : ∀ z, D.q z = 1 → C.q z = 1) : p.group H D ≤ p.group H C := fun _ m => (p.mem_group H).2 fun b => ((p.mem_group H).1 m b).imp fun _ h => ⟨h.1, l _ h.2⟩

theorem isClosed_group : IsClosed (p.group H C : Set p.symmetries) := (H.action p.zone).isClosed_fixing _

theorem graph_smul {g} (m : g ∈ p.group H C) (σ) : C.q (p.graph (g • σ)) = C.q (p.graph σ) := by
  choose z e one using (p.mem_group H).1 m
  rw [show p.graph (g • σ) = z false * p.graph σ * (z true)⁻¹ from Subtype.ext
    (show (toCover W).hom (g.1.1 * σ.1 * g.1.2.1⁻¹)⁻¹ = (z false).1 * (toCover W).hom σ.1⁻¹ * (z true).1⁻¹ by simp [e, mul_assoc])]
  simp [one]

theorem fixedBy_above {Ψ : _ → ℝ} (level : p.ψ = Ψ ∘ C.q) {A : CoverField L} (le : square (.of C.cover) k σ ≤ square A k σ) :
    (H.action p.zone).fixedBy ((H.action p.zone).fixing (square A k σ)) = square A k σ := by
  refine ge_antisymm ?_ ?_ <;> intro ι _ X m
  · rw [Action.fixedBy_apply]; exact fun _ h => h m
  refine (H.galExt.facts (H.isGeneric.restrict (smallest L)).sup_property_of_left).intermediate (sup_le_sup_left ((SitedFieldEmbedding.range_le _).2 ?_) _) (square_le A k σ) (show (k ⊔ σ.range) X from H.gen.ge trivial) fun g h => ?_
  · intro _ _ _; rw [← toClosure_finer (F := smallest L) A.int_le]; exact (σ.comp (toClosure _)).range_self _
  choose z e one using (fixes_iff (C := C) H).1 fun _ _ _ m => h _ _ (le m)
  refine (Action.fixedBy_apply _).1 m ⟨g, fun u => congrArg (_ * ·) ?_⟩ fun _ _ _ m => h _ _ m
  rw [show (toCover W).hom (g.1 * u * g.2.1⁻¹)⁻¹ = (z false).1 * (toCover W).hom u⁻¹ * (z true).1⁻¹ by simp [e, mul_assoc]]
  by_cases m : (toCover W).hom u⁻¹ ∈ Λ.group
  · obtain ⟨x, e⟩ : ∃ x : flow Λ, x.1 = (toCover W).hom u⁻¹ := ⟨⟨_, m⟩, rfl⟩
    rw [← e, padded_of]; exact (padded_of (z false * x * (z true)⁻¹)).trans (by simp [level, one])
  rw [padded_off m, padded_off (by rwa [mul_mem_cancel_right (inv_mem (z _).2), mul_mem_cancel_left (z _).2])]

theorem fixedBy_group {Ψ : _ → ℝ} (level : p.ψ = Ψ ∘ C.q) : (H.action p.zone).fixedBy (p.group H C) = square (.of C.cover) k σ := p.fixedBy_above H level le_rfl

end Weight
end FormsAsCovers.Summit.Prime
