import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.NearScales.FineBox
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.GenericHullInvariance
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.NearLegRotation
import Gln.GaussianModel.RankTwo.MainComponent.Ruzsa.Defs

namespace RankTwoForms.Heights.Complete
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Points Filter Topology

variable {Ω K : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {𝓢 : Surface K Q.P} {𝓕 : Frames 𝓢} {s : Multiset Member} {σ : ℝ} {O : Samp K Q.P} {t : LegTurn}

theorem piece_turn : 𝓢.Piece (Q := Q.turn t) s σ O ↔ 𝓢.Piece (Q := Q) (s.map (· * nearTurn t)) σ O := by
  have e (C : S.const.lin.Sub Unit) : turnEmb t S f ((Symmetry.act S (nearTurn t)⁻¹).const C) = f C := by
    rw [SitedFieldEmbedding.comp_apply]; exact congrArg (f ·) (S.const.incl.eq_iff.1 (by simp))
  refine ⟨fun ⟨⟨A, B, _, _, a, b, p, h, i, l⟩, o, r⟩ => ⟨⟨A, B, _, _, a, b, p.trans (Q.plain_twist ..), h, i, (Symmetry.const _).mono l⟩, o, by simpa using r⟩,
    fun ⟨⟨A, B, C, C', a, b, p, h, i, l⟩, o, r⟩ => ⟨⟨A, B, _, _, a, b, p.trans (Q.plain_twist (.act S _) s).symm, ?_, ?_,
      (Symmetry.act S (nearTurn t)⁻¹).const.mono l⟩, o, by simpa using r⟩⟩ <;> simpa only [e]

theorem degree_turn (i) : Member.degree (s.map (· * nearTurn t)) i = Member.degree s i := by rw [Member.degree_mul, nearTurn_scale, mul_one]

theorem plain_nearTurn : (Q.turn t).plain s = Q.plain (s.map (· * nearTurn t)) := Q.plain_twist ..

theorem iso_turn {M} (i : (O * (Q.turn t).plain s).Iso M) : (O * Q.plain (s.map (· * nearTurn t))).Iso M := by rwa [← plain_nearTurn]

namespace Near.Rules
variable (R : Rules Q 𝓢) (t)
include R

theorem member_turn (m : Member) (u) : (Q.turn t).member (m.turn u) = Q.member (m.turn (u + t)) :=
  congrArg (sampledSystem₂ ⊤) (funext fun z => (R.value_turn ..).trans (congrArg _ (by ext : 1 <;> simp [funext_iff, mul_assoc, ← Leg.exp_add])))

theorem fits_turn : 𝓢.Fits (Q.turn t) := by
  have F := R.fits
  have pairs (m : Member × Member) u j k : (Q.turn t).plain (pair (m.1.turn u, m.2.turn u) j k) = Q.plain (pair (m.1.turn (u + t), m.2.turn (u + t)) j k) := by
    simp only [pair, Sample.plain_add, Sample.plain_replicate, R.member_turn]
  refine ⟨F.generic.twist _, F.gauss.twist _, fun U ε m e => ?_, fun _ => by rw [plain_nearTurn]; exact F.shallow _, fun p i => ?_, fun p i => ?_, (F.steady <| piece_turn.1 ·),
    fun s => by simpa only [plain_nearTurn, degree_turn] using F.columns (s.map (· * nearTurn t)),
    fun r η p => (F.fillsRow_turn r η p).mono fun _ h u => by simpa only [R.member_turn] using h _,
    fun e => (F.slight_turn e).imp fun η => .imp_right fun h σ p => (h σ p).mono fun m h u M ⟨s, σ', O, j, k, p, a, b, c, d, i⟩ => ?_⟩
  · obtain ⟨s, l, h⟩ := F.separate m e
    refine ⟨s.map (· * (nearTurn t)⁻¹), by simpa [Member.total, Function.comp_def, Member.size, Member.skew] using! l, ?_⟩
    simpa only [plain_nearTurn, Multiset.map_map, Function.comp_def, inv_mul_cancel_right, Multiset.map_id', Multiset.card_map] using h
  · simpa only [degree_turn] using F.rows (piece_turn.1 p) (iso_turn i)
  · simpa only [degree_turn] using F.sees (piece_turn.1 p) (iso_turn i)
  have h := h (u + t) M ⟨_, σ', O, j, k, piece_turn.1 p, a, by simpa only [degree_turn], by simpa using c, by simpa using d, pairs .. ▸ i⟩
  exact ⟨by simpa using h.fst, by simpa using h.snd, by simpa only [pairs, Member.turn_scale] using @h.obeys⟩

theorem turn : Rules (Q.turn t) 𝓢 where
  fits := R.fits_turn t
  maximum s := by
    have e r : ((Q.turn t).near r).plain s = (Q.near r).plain (s.map (· * nearTurn t)) := by
      simp only [Sample.plain_twist, Multiset.map_map, Function.comp_def, Symmetry.act_member, mul_assoc, Member.comm_of_g (u := .of 1 r) rfl (nearTurn t)]
    simpa only [e] using R.maximum _
  hulls := R.hulls.twist R.fits.gauss _
  steady p := R.steady (piece_turn.1 p)
  fills_turn γ g := (R.fills_turn γ g).mono fun _ h => h.mono fun _ h δ d l u => R.member_turn .. ▸ h δ d l _
  wears_turn γ g := (R.wears_turn γ g).mono fun _ h δ d => (h δ d).mono fun _ h u _ _ _ _ _ p i => by
    simpa only [degree_turn, R.member_turn] using h _ (piece_turn.1 p) (iso_turn i)
  value_turn z m u := by
    convert R.value_turn z (m * nearTurn t) u using 1 <;> refine congrArg (Q.value z) ?_ <;>
      simp only [Symmetry.act_member, Member.turn, mul_assoc, Member.comm_of_g (nearTurn_g t) (.ofLegs ..)]

end Near.Rules

namespace Frames

theorem Algebraic.turn (h : 𝓕.Algebraic Q) (F : 𝓢.Fits Q) (t) : 𝓕.Algebraic (Q.turn t) where
  absorbs {a b Λ ε Z v Y} p q l e z m y := by
    have g : Q.IsGeneric v := by obtain rfl | rfl := m; exacts [F.generic, F.gauss]
    have := h.absorbs p q l e (S.over_act.2 z) m ((g.evaluates_twist (.act S (nearTurn t)) z).1 y)
    rwa [Pads.hull_turn (nearTurn_scale t) z (by simp [p, q]) l.le, SitedFieldEmbedding.rank_sysMap] at this
  fibre p q e := (h.fibre p q e).mono fun X => .imp_right <| .imp_right fun ⟨s, σ, O, r, p, i, l⟩ => by
    have k (s : Multiset Member) : (s.map (· * (nearTurn t)⁻¹)).map (· * nearTurn t) = s := by simp
    rw [← k s] at p l; rw [← k r] at i l
    exact ⟨_, σ, O, _, piece_turn.2 p, by rwa [plain_nearTurn], by simpa only [degree_turn] using l⟩

theorem AbsorbsBoth.turn (h : 𝓕.AbsorbsBoth Q) (F : 𝓢.Fits Q) (t) : 𝓕.AbsorbsBoth (Q.turn t) := fun a b Λ ε Z Y p q l e z y => by
  have := h p q l e ((S.over_act (m := nearTurn t)).2 z) (Y := Y) <| by
    obtain ⟨N, A, rfl⟩ := Z.exists_rep
    have n := (Sys.over_sys.1 z).1
    rw [sysOver_sys, fnOver_const _ _ n] at y
    obtain ⟨B, _, v, rfl⟩ := Sample.evaluates_iff.1 y
    rw [SitedFieldEmbedding.sysMap_sys, sysOver_sys, show fnOver S f (S.act _ N) = _ from (Symmetry.act S (nearTurn t)).fnOver_emb n]
    have both : (𝓢.w + 𝓢.g).ae = 𝓢.w.ae ⊔ 𝓢.g.ae := Filter.ext fun _ => Weight.ae_add_iff ..
    have type : TendsToType (𝓢.w + 𝓢.g).ae (fun _ => (Fun.const K).invOn) Q.value fun m => fnOver S f (S.member m) :=
      fun _ _ p u C c => both ▸ (F.generic.type p u C c).sup (F.gauss.type p u C c)
    obtain ⟨B', v'⟩ := type.exists_values (fnOver_mem S f (S.act (nearTurn t) A))
    have near {w} (g : Q.IsGeneric w) (l : w.ae ≤ (𝓢.w + 𝓢.g).ae) := g.type.tendsto_dist ((g.values_twist (.act S (nearTurn t))).1 (v.of_le l)) (v'.of_le l)
    simp only [Symmetry.act_emb, dist_self, both] at near
    exact Sample.evaluates_sys (v'.of_dist (both ▸ (near F.generic le_sup_left).sup (near F.gauss le_sup_right))) _
  rwa [Pads.hull_turn (nearTurn_scale t) z (by simp [p, q]) (by positivity), SitedFieldEmbedding.rank_sysMap] at this

end Frames
end RankTwoForms.Heights.Complete
