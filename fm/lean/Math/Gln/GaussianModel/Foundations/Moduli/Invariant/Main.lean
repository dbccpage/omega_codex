import Gln.GaussianModel.Foundations.Moduli.Invariant.FlowAction
import Gln.GaussianModel.Foundations.Moduli.Invariant.Points
import Gln.GaussianModel.Foundations.Moduli.Tangent

noncomputable section
namespace GaussianFoundations.Moduli.SmoothCurve
open Lin.Sub Filter Topology Galois Set Tripod Integers
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] (c : SmoothCurve L) (c' : SmoothCurve L')
  [Tripod.Theory] [Converges]

variable {c c'} in
theorem SameTangent.isTangent {Ω : Lin} [Tensor Ω] [Complete Ω] {x : c.Valued Ω} {x' : c'.Valued Ω} {A} (h : c.SameTangent c' 1 x x')
    (m : Moved c x) (m' : Moved c' x') (a : c.IsTangent x A) : c'.IsTangent x' A := by
  obtain ⟨l, a⟩ := m.isTangent_iff.1 a
  simp only [sameTangent_iff_same, Rough.rescale_one] at h
  exact m'.isTangent_iff.2 ⟨l, Same.trans (Tripod.hasPackings x) m'.cauchy m.cauchy (cauchy_truncate A) h.symm a⟩

theorem exists_common [Meeting] (e : PartialFieldEmb c.consts L') (le : e.range ≤ c'.consts) (inf : {p | c.HasChar p ∧ c'.HasChar p}.Infinite) :
    ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (σ : PartialFieldEmb c.field Ω) (σ' : PartialFieldEmb c'.field Ω) (A : Lines.Flags Ω), (⊤ : SubField Ω).Rich ∧ A.unit = 1 ∧
      (∀ {ι : Type} [Finite ι] {X : L.Sub ι}, c.C X → σ' (e X) = σ X) ∧ c.SameTangent c' 1 (c.embed σ) (c'.embed σ') ∧ c.IsTangent (c.embed σ) A := by
  obtain ⟨K, _, _, j, σ, σ', k, k', rich, same⟩ := Meeting.out c c' (c'.consts.toLin.comp e fun _ _ X m => le ⟨X, m, rfl⟩) c'.consts.toLin inf
  obtain ⟨Ω, t, cp, i, A, isRich_field₂, unit, a⟩ := (Moved.embed σ).exists_isTangent_rich
  have e₁ : c.embed (i.compPartialFieldEmb σ) = c.extend i (c.embed σ) := rfl
  have e₂ : c'.embed (i.compPartialFieldEmb σ') = c'.extend i (c'.embed σ') := rfl
  refine ⟨Ω, t, cp, i.compPartialFieldEmb σ, i.compPartialFieldEmb σ', A, isRich_field₂ (rich (Regular.rich_constants₄ c')), unit,
    fun m => congrArg (i ·) ((k' (le ⟨_, m, rfl⟩)).trans (k m).symm), ?_⟩
  rw [e₁, e₂, sameTangent_extend]; exact ⟨same, a⟩

theorem theorem92 [Meeting] : CurvesEmbedWithCommonTangent c c' := by
  intro M M' e h h' le inf
  obtain rfl := c.isModuli_iff.1 h; obtain rfl := c'.isModuli_iff.1 h'
  obtain ⟨Ω, _, _, σ, σ', A, rich, unit, k, same, tangent⟩ := c.exists_common c' e le inf
  have tangent' := same.isTangent (Moved.embed σ) (Moved.embed σ') tangent
  have second (N : SubField Ω) (a : σ.range ≤ N) (b : (σ'.restrict c'.consts_le).range ≤ N) : (σ'.restrict c'.moduli_le).range ≤ N := by
    rw [range_moduli, ← same.type_eq_one]
    exact ((c.takes σ).right.mono a).field_le ((SpecZ.hasPackings_range (σ'.restrict c'.consts_le) c'.C.ample.packing).mono b) b
  have const {ι : Type} [Finite ι] {X : L.Sub ι} (m : c.C X) : c'.C (e X) := le ⟨X, m, rfl⟩
  obtain ⟨τ, t⟩ := SpecZ.exists_factor (σ.restrict c.moduli_le) (σ'.restrict c'.moduli_le) <| by
    rw [range_moduli, range_moduli, same.type_eq_one]
    exact TripodRankType.field_mono fun _ _ _ ⟨X, m, x⟩ => ⟨e X, const m, (k m).trans x⟩
  have iff {ι : Type} [Finite ι] {X : L.Sub ι} {Y} (m : c.moduli X) (a : c'.Alg Y) (h : σ' Y = σ X) : τ X = Y :=
    (σ'.eq_iff (c'.moduli_le (t m).1) a).1 ((t m).2.trans h.symm)
  have ext : Extends τ e := fun _ _ X m => iff (c.consts_le_moduli m) (c'.alg_of_const (const m)) (k m)
  have inv {ι : Type} [Finite ι] (r : InvariantExpression L ι) (m : c.C r.rel) (s) : τ (r.shadow (c.tangentType c.self) s) = (r.map e).shadow (c'.tangentType c'.self) s := by
    obtain ⟨a, b⟩ := (c'.takes σ').shadow c'.packings_field (r.map e) (c'.alg_of_const (const m)) s
    refine iff (TripodRankType.shadow_mem r m s) a ?_
    rw [b, ((c.takes σ).shadow c.packings_field r (c.alg_of_const m) s).2, same.type_eq_one]; simp only [InvariantExpression.map, k m]
  have sub : τ.range ≤ c'.moduli := fun _ _ _ ⟨_, m, e⟩ => e ▸ (t m).1
  refine ⟨τ, ext, fun ι _ X ξ m => ?_, sub, fun o => le_antisymm ?_ (sup_le c'.consts_le_moduli sub),
    Ω, _, ‹_›, σ, σ', A, rich, unit, tangent, tangent', fun _ _ => ⟨fun _ m => (t m).2, fun X m => second _ le_sup_left le_sup_right ⟨X, m, rfl⟩⟩⟩
  · have mem ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄ : c.moduli X → c.moduli ((c.translation ξ).restrict c.moduli_le X) := c.moduli_flow ξ
    refine (TripodRankType.field_le (k := c.consts) (M := agree (τ.comp _ mem)
      ((c'.translation ξ).comp τ fun _ _ _ m => c'.moduli_le (t m).1)) (fun _ _ X (m : c.C X) => ?_) (fun _ _ r (m : c.C r.rel) s => ?_) m).2
    · simp [c.consts_le_moduli m, m, ext m, const m]
    · refine agree_apply.2 ⟨and_self_iff.2 (TripodRankType.shadow_mem r m s), ?_⟩
      simp only [PartialFieldEmb.comp_apply, PartialFieldEmb.restrict_apply, translation_apply, inv r m, c.flow_shadow r m, inv (r.rescale _) m, c'.flow_shadow (r.map e) (const m)]
  have l := (sup_le c'.consts_le_moduli sub).trans c'.moduli_le
  have a : (σ.restrict c.moduli_le).range ≤ (σ'.restrict l).range := fun _ _ _ ⟨X, m, e⟩ => ⟨τ X, SubField.sup_right ⟨X, m, rfl⟩, (t m).2.trans e⟩
  suffices (σ'.restrict c'.moduli_le).range ≤ (σ'.restrict l).range from fun _ _ X m =>
    let ⟨Y, y, e⟩ := this ⟨X, m, rfl⟩; (σ'.eq_iff (l y) (c'.moduli_le m)).1 e ▸ y
  rcases o with o | o
  · rw [range_moduli, ← same.type_eq_one]
    refine le_trans (TripodRankType.field_mono ?_) (c.range_moduli σ ▸ a)
    rintro _ _ _ ⟨_, n, rfl⟩
    obtain ⟨X, m, rfl⟩ := o.ge n
    exact ⟨X, m, (k m).symm⟩
  · exact second _ (fun _ _ _ ⟨X, m, e⟩ => a ⟨X, o.ge m, e⟩) fun _ _ _ ⟨X, m, e⟩ => ⟨X, SubField.sup_left m, e⟩

theorem type_shift {Ω : Lin} [Tensor Ω] [Complete Ω] {x : c.Valued Ω} (m : Moved c x) (ξ) :
    c.tangentType (c.shift ξ x) = (c.tangentType x).rescale (inv_pos.2 (Real.exp_pos ξ)) := ((m.sameTangent_shift ξ).symm (Real.exp_pos ξ)).type_eq _

theorem rigid [Regularity c] (h : c.moduli = c.field) : c.Rigid := by
  intro ι _ X a ε e
  by_contra! n
  obtain ⟨I, 𝒰, _, ℓ, generic⟩ := c.exists_generic_shifts c
  choose K _ _ x x' const r r' f f' same far using fun i => n (max (ℓ i) 1)
  obtain ⟨ξ, g, g'⟩ := generic (x := x) (x' := x') (fun i => (f i).mono (le_max_left ..)) fun i => (f' i).mono (le_max_left ..)
  obtain ⟨Ω, _, _, Λ, _⟩ := Nullstellensatz.exists_fUltra 𝒰 K
  have m i : Moved c (x i) := ⟨r i, max (ℓ i) 1, by positivity, f i⟩
  have m' i : Moved c (x' i) := ⟨r' i, max (ℓ i) 1, by positivity, f' i⟩
  replace same i : c.tangentType (c.shift (ξ i) (x i)) = c.tangentType (c.shift (ξ i) (x' i)) := by
    rw [c.type_shift (m i), c.type_shift (m' i), (same i).type_eq_one]
  have s : c.tangentType (c.limit Λ fun i => c.shift (ξ i) (x i)) = c.tangentType (c.limit Λ fun i => c.shift (ξ i) (x' i)) := by
    ext α _ p Y; obtain ⟨Y, y, rfl⟩ := Λ.surjective Y
    exact tendsto_nhds_unique (c.tendsto_tangentType Λ (fun i => (m i).shift (ξ i)) (.embed (g.sameType Λ).emb) p y)
      (by simpa only [same] using c.tendsto_tangentType Λ (fun i => (m' i).shift (ξ i)) (.embed (g'.sameType Λ).emb) p y)
  have t := c.takes (g.sameType Λ).emb; have t' := c.takes (g'.sameType Λ).emb
  rw [SameType.embed_emb] at t t'; rw [s] at t
  have eq := (agree_apply.1 (t.agree t' c.packings_field (k := c.consts) (fun _ _ C (k : c.C C) => agree_apply.2 ⟨and_self_iff.2 (c.alg_of_const k), by
    simp only [SameType.emb_apply, limit_apply, shift_apply, c.tr_const k, const _ C k]⟩) (h.ge a))).2
  rw [SameType.emb_apply, SameType.emb_apply, limit_apply, limit_apply, Λ.lim_eq_iff (c.supported_values _ a) (c.supported_values _ a)] at eq
  obtain ⟨i, l⟩ := (eq.eventually_le_const e).exists
  exact (far i (ξ i)).not_ge l

namespace IsModuli
variable {c} {M : SubField L} (h : c.IsModuli M)
include h

theorem flow {ι : Type} [Finite ι] (ξ) {X : L.Sub ι} : M X → M (c.flow ξ X) := c.isModuli_iff.1 h ▸ c.moduli_flow ξ

theorem flowing_of_regularity [Regularity c] : c.Flowing M := c.isModuli_iff.1 h ▸ c.flowing_moduli

end IsModuli
end GaussianFoundations.Moduli.SmoothCurve
