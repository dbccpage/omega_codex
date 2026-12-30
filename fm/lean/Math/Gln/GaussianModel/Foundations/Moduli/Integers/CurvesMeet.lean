import Gln.GaussianModel.Foundations.Moduli.Integers.Defs
import Gln.GaussianModel.Foundations.Moduli.Integers.TripodFamilies
import Gln.GaussianModel.Foundations.Moduli.Integers.CauchyFamilies
import Gln.GaussianModel.Foundations.Moduli.Germ.Convergence.Basic
import Gln.GaussianModel.Foundations.Moduli.Regular.Main
import Gln.GaussianModel.Foundations.Moduli.Regular.Flat
import Gln.GaussianModel.Foundations.Nullstellensatz.CocycleCorrection.Complements

noncomputable section
namespace GaussianFoundations.Moduli.SpecZ
open Filter Topology Galois Set Tripod SmoothCurve GaussianFoundations.Flow
open Nullstellensatz (Extension FlatTheory exists_fUltra)
variable {L L' K : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] [Tensor K] {I J : Type} {ι : I → Type} {κ : J → Type}
  [∀ i, Finite (ι i)] [∀ i, Finite (κ i)] (c : SmoothCurve L) {c' : SmoothCurve L'}

def tripodFamilyAtStage (s : Stage) : TripodQuotientFamily L (Fin s.n × Fin s.k × Fin s.k) := ⟨{ c.raw s with zero := c.lower s }, c.upper s⟩

theorem slab_value_eq_tripod (s) (x : c.Valued K) : (tripodFamilyAtStage c s).value (x ·) = c.tripod s x := by simp [tripod_eq, tripodFamilyAtStage, TripodQuotientFamily.value, Rough.map, raw]

theorem slab_over_of_tame {s : Stage} (t : c.Tame s.χ) : (tripodFamilyAtStage c s).Over c.Alg where
  mem := ⟨(c.onLegs_lower s).1, fun t => ((c.raw_in_onLegs s).2 t).imp (·.1) (.imp (·.1) (·.1))⟩
  top := (c.onLegs_upper s).1
  mono _ _ l := Lin.Sub.pi_mono fun _ => Lin.Sub.right_mono ((perm _).mono (c.antitone_germ s (sub_le_sub_left l _)))
  anti_x _ _ l := Lin.Sub.pi_mono fun _ => Lin.Sub.left_mono (c.antitone_germ s l)
  anti_m _ _ l := Lin.Sub.pi_mono fun _ => c.antitone_diagonal s t l

structure Orbits (l : Filter I) (S : ∀ i, TripodQuotientFamily L (ι i)) where
  Has {Ω : Lin} [Tensor Ω] (x : c.Valued Ω) : Prop
  «over» : ∀ᶠ i in l, (S i).Over c.Alg
  shift {Ω : Lin} [Tensor Ω] {x : c.Valued Ω} (ξ) : Has x → Has (c.shift ξ x)
  uniform {ε : ℝ} : 0 < ε → ∀ᶠ i in l ×ˢ l, ∀ ⦃Ω : Lin⦄ [Tensor Ω] [Complete Ω] ⦃x : c.Valued Ω⦄, Has x → ((S i.1).value (x ·)).Close ε ((S i.2).value (x ·))
  rescale {Ω : Lin} [Tensor Ω] [Complete Ω] {x : c.Valued Ω} (ξ) : Has x →
    Same l l (fun i => (S i).value (x ·)) fun i => ((S i).value (c.shift ξ x ·)).rescale (Real.exp ξ)

variable {c} {l : Filter I} {l' : Filter J} {S : ∀ i, TripodQuotientFamily L (ι i)} {S' : ∀ i, TripodQuotientFamily L' (κ i)} [Complete K] {p : ℕ} {ℓ : ℝ}

theorem exists_rich_amalgam {k F : Lin} [Tensor k] [Tensor F] {j : SitedFieldEmbedding k F} (e : SitedFieldEmbedding k K) (flat : Nullstellensatz.FlatExt j) :
    ∃ (E : Extension K) (τ : SitedFieldEmbedding F E.Ω), τ.comp j = E.j.comp e ∧ ((⊤ : SubField K).Rich → (⊤ : SubField E.Ω).Rich) := by
  obtain ⟨E, τ, comm, flat⟩ := FlatTheory.amalgam e flat
  by_cases r : (⊤ : SubField K).Rich
  · obtain ⟨E', -, rich⟩ := Nullstellensatz.Correction.exists_flatExt_topHasPackingsAndExchange r (flat r)
    exact ⟨⟨E'.Ω, E'.j.comp E.j⟩, E'.j.comp τ, congrArg E'.j.comp comm, fun _ => rich⟩
  · exact ⟨E, τ, comm, (absurd · r)⟩

theorem exists_values (e : PartialFieldEmb c.consts K) (v : L.Place) : ∃ (E : Extension K) (x : c.Valued E.Ω),
    ((⊤ : SubField K).Rich → (⊤ : SubField E.Ω).Rich) ∧ c.SameType x (c.place v) ∧ ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, c.C X → x X = E.j (e X) := by
  obtain ⟨F, x, flat, same, const⟩ := PlacesAreFlat.out c v
  obtain ⟨E, τ, comm, rich⟩ := exists_rich_amalgam e.toSitedFieldEmbedding flat
  refine ⟨E, c.extend τ x, rich, (c.sameType_extend τ x).trans same, fun ι _ X m => ?_⟩
  obtain ⟨X, rfl⟩ := c.consts.exists_incl m
  exact (congrArg (τ ·) (const X)).trans congr($comm X)

namespace Orbits
variable (O : Orbits c l S) (O' : Orbits c' l' S') {x : c.Valued K} {x' : c'.Valued K}

def HasChar (p : ℕ) : Prop := p.Prime ∧ ∃ (v : L.Place) (n : ℕ), line.HasLength (c.stab v) (Real.log (p ^ n)) ∧
  ∀ ⦃Ω : Lin⦄ [Tensor Ω] ⦃x : c.Valued Ω⦄, c.SameType x (c.place v) → O.Has x

theorem cauchy (h : O.Has x) : Same l l (fun i => (S i).value (x ·)) fun i => (S i).value (x ·) := fun _ e => (O.uniform e).mono fun _ k => k h

theorem tied (h : O.Has x) (ξ) : Tied l l (fun i => (S i).value (x ·)) fun i => ((S i).value (c.shift ξ x ·)).rescale (Real.exp ξ) :=
  ⟨Tripod.hasPackings x, O.cauchy h, (O.cauchy (O.shift ξ h)).rescale (Real.exp_pos ξ), O.rescale ξ h⟩

theorem of_length (h : O.Has x) (prime : p.Prime) {n : ℕ} (k : line.HasLength (c.periods x) (Real.log (p ^ n))) (long : ℓ < Real.log p) :
    c.Free ℓ x ∧ 1 < (p : ℝ) ^ n ∧ Tied l l (fun i => (S i).value (x ·)) fun i => ((S i).value (x ·)).rescale (p ^ n) := by
  have one : 1 < (p : ℝ) ^ n := (Real.log_pos_iff (by positivity)).1 k.pos
  refine ⟨fun ξ m per => ?_, one, Tripod.hasPackings x, O.cauchy h, (O.cauchy h).rescale (one_pos.trans one), fun ε e => ?_⟩
  · obtain ⟨a, e⟩ := k.dvd _ per
    rw [line.pos_real] at e
    have : (1 : ℝ) ≤ a := Int.cast_one_le_of_pos (Int.cast_pos.1 (pos_of_mul_pos_left (e ▸ m.1) k.pos.le))
    have : Real.log p ≤ Real.log (p ^ n) := Real.log_le_log (mod_cast prime.pos) (le_self_pow₀ (mod_cast prime.one_le) (by rintro rfl; simp at one))
    nlinarith [m.2, k.pos]
  obtain ⟨u, per, pos⟩ := k.mem
  filter_upwards [O.rescale (line.pos u) h ε e, O.over.prod_inr l] with i close alg
  rwa [← alg.map_value (.id ⊤) (f := (x ·)) (g := (c.shift (line.pos u) x ·)) fun X m => ⟨trivial, (per X m).symm⟩, pos,
    Real.exp_log (one_pos.trans one)] at close

variable [l.NeBot] [l'.NeBot] [Tripod.Theory] (e : PartialFieldEmb c.consts K) (e' : PartialFieldEmb c'.consts K)

theorem exists_pair (h : O.HasChar p) (h' : O'.HasChar p) (long : ℓ < Real.log p) : ∃ (E : Extension K) (x : c.Valued E.Ω) (x' : c'.Valued E.Ω),
    (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, c.C X → x X = E.j (e X)) ∧ (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L'.Sub ι⦄, c'.C X → x' X = E.j (e' X)) ∧
    ((⊤ : SubField K).Rich → (⊤ : SubField E.Ω).Rich) ∧
    O.Has x ∧ O'.Has x' ∧ c.Free ℓ x ∧ c'.Free ℓ x' ∧ ∀ ξ, Tied l l' (fun i => (S i).value (c.shift ξ x ·)) fun i => (S' i).value (c'.shift ξ x' ·) := by
  obtain ⟨prime, v, n, len, has⟩ := h
  obtain ⟨-, v', n', len', has'⟩ := h'
  obtain ⟨E, x, rich, same, const⟩ := exists_values e v
  obtain ⟨E', x', isRich_field₂, same', const'⟩ := exists_values (E.j.compPartialFieldEmb e') v'
  replace same := (c.sameType_extend E'.j x).trans same
  obtain ⟨free, one, per⟩ := O.of_length (has same) prime (n := n) (by rwa [same.periods]) long
  obtain ⟨free', one', per'⟩ := O'.of_length (has' same') prime (n := n') (by rwa [same'.periods]) long
  obtain ⟨q, pos, tied⟩ := Tied.exists_rescale prime one one' per per'
  have k := (O'.tied (has' same') (-Real.log q)).rescale pos
  simp only [Rough.rescale_rescale, Real.exp_neg, Real.exp_log pos, inv_mul_cancel₀ pos.ne', Rough.rescale_one] at k
  have good := O'.shift (-Real.log q) (has' same')
  exact ⟨⟨E'.Ω, E'.j.comp E.j⟩, _, _, fun _ _ _ m => congrArg (E'.j ·) (const m), fun _ _ _ m => (congrArg (x' ·) (c'.tr_const m)).trans (const' m),
    isRich_field₂ ∘ rich, has same, good, free, free'.shift _, fun ξ => ((O.tied (has same) ξ).swap (Real.exp_pos _)).trans
      (((tied.trans k).rescale (by positivity)).trans ((O'.tied good ξ).swap (Real.exp_pos _)).symm)⟩

theorem meet (h : ∃ᶠ p in atTop, O.HasChar p ∧ O'.HasChar p) :
    ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (j : SitedFieldEmbedding K Ω) (σ : PartialFieldEmb c.field Ω) (σ' : PartialFieldEmb c'.field Ω),
      (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, c.C X → σ X = j (e X)) ∧ (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L'.Sub ι⦄, c'.C X → σ' X = j (e' X)) ∧
        ((⊤ : SubField K).Rich → (⊤ : SubField Ω).Rich) ∧ Same l l' (fun i => (S i).value (σ ·)) fun i => (S' i).value (σ' ·) := by
  obtain ⟨T, 𝒰, _, ℓ, generic⟩ := c.exists_generic_shifts c'
  choose p char long using fun t =>
    (h.and_eventually ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (ℓ t))).exists
  choose E x x' const const' rich has has' free free' tied using fun t => O.exists_pair O' e e' (char t).1 (char t).2 (long t)
  obtain ⟨ξ, g, g'⟩ := generic free free'
  obtain ⟨Ω, _, _, Λ, _⟩ := exists_fUltra 𝒰 fun t => (E t).Ω
  refine ⟨Ω, _, ‹_›, Λ.into fun t => (E t).j, (g.sameType Λ).emb, (g'.sameType Λ).emb, fun _ _ X m => ?_, fun _ _ X m => ?_,
    fun r => Λ.rich (rich · r), fun ε pos => ?_⟩
  · simp [limit_apply, Λ.into_apply, m, const _ m]
  · simp [limit_apply, Λ.into_apply, m, const' _ m]
  obtain ⟨δ, d, lim⟩ := close_lim pos
  obtain ⟨η, n, chain⟩ := Tied.exists_close d
  filter_upwards [(O.over.and ((O.uniform n).curry.and (O.uniform n).diag_of_prod)).prod_mk
    (O'.over.and ((O'.uniform n).curry.and (O'.uniform n).diag_of_prod))] with i ⟨⟨o, a, b⟩, o', a', b'⟩
  refine lim (o.tends Λ _) (o'.tends Λ _) fun t => ?_
  have m := O.shift (ξ t) (has t)
  have m' := O'.shift (ξ t) (has' t)
  exact chain (tied t (ξ t)) (b m) (b' m') (a.mono fun _ h => h m) (a'.mono fun _ h => h m')

end Orbits

variable [Converges] [Tripod.Theory]

variable (c) in
def allOrbits : Orbits c c.stages (tripodFamilyAtStage c) where
  Has := Moved c
  «over» := c.eventually_validStage.mono fun _ v => slab_over_of_tame c v.tame
  shift ξ m := m.shift ξ
  uniform e := (Converges.out c 0 (half_pos (Real.log_pos one_lt_two)) e).mono fun _ h Ω _ _ x m => by
    have := h Ω x m.regular (m.free (half_lt_self (Real.log_pos one_lt_two)))
    simpa [← slab_value_eq_tripod, flow] using this
  rescale ξ m := by simp only [slab_value_eq_tripod]; exact m.sameTangent_shift ξ

theorem hasChar_all : c.HasChar p → (allOrbits c).HasChar p :=
  .imp_right fun ⟨v, n, h⟩ => ⟨v, n, h, fun _ _ _ s => .of_hasLength (s.isRegular (c.isRegular_place v)) (by rw [s.periods]; exact h)⟩

instance meeting : Meeting := by
  refine ⟨fun c c' e e' h => ?_⟩
  obtain ⟨Ω, _, _, j, σ, σ', a, b, r, s⟩ := (allOrbits c).meet (allOrbits c') e e'
    ((Nat.frequently_atTop_iff_infinite.2 h).mono fun _ => .imp hasChar_all hasChar_all)
  exact ⟨Ω, _, _, j, σ, σ', a, b, r, by simp only [sameTangent_iff_same, ← slab_value_eq_tripod, Rough.rescale_one]; exact s⟩

end GaussianFoundations.Moduli.SpecZ
