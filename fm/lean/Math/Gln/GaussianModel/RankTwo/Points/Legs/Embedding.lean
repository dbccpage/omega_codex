import Gln.GaussianModel.RankTwo.Points.Legs.Defs
import Gln.GaussianModel.RankTwo.Points.Legs.TaylorSeries
import Gln.GaussianModel.RankTwo.Square.FixedPointFunctions.Defs

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} {F : Far W} (Q : Square Θ) [Q.Crossings]
  [Q.Taylor] [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W} [H : Q.HasMembers Y] (R : S.Realises Y) {c : ℝ}

variable {Q} in
theorem Far.HasUnit.exists_embeds (u : F.HasUnit Q c) : ∃ f, F.Embeds R f := by
  have t : Tendsto (fun i => (F.p i).frob) F.𝒰 (cocompact _) :=
    ((tendsto_comap_iff (f := fun i => (F.p i).frob) (g := Prod.fst)).2 ((Real.tendsto_log_atTop.comp F.tendsto_real).mono_right atTop_le_cocompact)).mono_right (comap_cocompact_le continuous_fst)
  have key {ι : Type} [Finite ι] {A : Posn → L.Sub ι} {X : Ω.Sub ι} (a : Q.IsFn Θ.field A) (x : R.base X) :
      Tendsto (fun i => exc (A (F.p i).frob) (R.emb X)) F.𝒰 (𝓝 (exc (F.limit.lim fun i => A (F.p i).frob) (F.limit.lim fun _ => R.emb X))) := by
    have b : Q.IsFn Θ.field _ := .const (Θ.neutral_mem (R.neutral x))
    rw [u.exc_lim_eq_genericExcess (ξ := 0) (σ := fun i => (F.p i).frob) (Legs.isGaloisExt_self _) a b (by simp)]
    exact (a.tendsto_excess₂ b).comp t
  obtain ⟨j, eq⟩ : ∃ j : PartialFieldEmb R.base F.K, ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), j X = F.limit.lim fun _ => R.emb X := by
    refine ⟨(((F.limit.point.comp (udiag F.𝒰 L).toPoint).toPPoint ⊤).comp R.emb.toPPoint fun _ _ _ _ => trivial).toPartialFieldEmb fun _ _ X Z x z => ?_, fun _ => rfl⟩
    have := tendsto_const_nhds_iff.1 (key (.const (Θ.neutral_mem (R.neutral x))) z)
    rw [R.emb.exc_apply_apply x z, exc, exc, F.limit.rk_lim_eq (X := fun _ => R.emb Z) tendsto_const_nhds, R.emb.rk_eq z, sub_left_inj] at this
    exact this.le
  have type : SameType j (fun x : Anchor × Member => S.value x.1.g x.2 x.1.sheet) fun x => F.member Y.toRules (fun i => .ofPoint x.1.g 1 (F.p i).leg x.1.sheet) x.2 := by
    intro α _ p g K k
    have a := key (A := fun t => blockOf (fun x : Anchor × Member => Y.fn x.1 x.2 t) p g) (.sigma fun _ => (H.isFn ..).toIsFn.perm _) k
    simp only [Rules.fn, RayPrime.lift_frob, Leg.exp_log] at a
    have b := (F.limit.tendsto_rk fun i => blockOf (fun x : Anchor × Member => Y.member (.ofPoint x.1.g 1 (F.p i).leg x.1.sheet) x.2) p g).sub a
    simp only [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, sub_sub_cancel, blockOf, ValuedLimit.lim_sigma, ValuedLimit.lim_perm] at b
    have c := (R.fixed p g K k).comp F.isFar_one.generic'
    simp only [Function.comp_def, blockOf] at c
    rw [eq]; exact (tendsto_nhds_unique b c :)
  obtain ⟨σ, base, value⟩ := type.exists_emb
  have e : F.EmbedsAt R (σ.restrict R.const_eq.le).toSitedFieldEmbedding (fun _ => 1) fun i => (F.p i).leg :=
    ⟨fun x => by rw [PartialFieldEmb.toFEmb_apply, S.const.incl_toLin (R.base_le x)]; exact (base _ x).trans (eq _),
      fun g m e => by rw [PartialFieldEmb.toFEmb_apply, S.const.incl_toLin (S.const_value g m)]; exact value (⟨g, e⟩, m)⟩
  exact e.exists_mirror.imp fun _ => embeds_iff.2

include H in
theorem typical_embeds (same : ∀ p, Θ.primes.div p = W.primes.div p) : ∀ᶠ F in typicalFar W, ∃ f, F.Embeds R f :=
  (typical_hasUnit Q same).mono fun _ ⟨_, u⟩ => u.exists_embeds R

end RankTwoForms.Points
