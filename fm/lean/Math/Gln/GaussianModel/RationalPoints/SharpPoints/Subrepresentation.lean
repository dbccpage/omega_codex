import Gln.GaussianModel.RationalPoints.SharpPoints.MainTheorem
import Gln.GaussianModel.RationalPoints.SharpPoints.Continuity
import Gln.GaussianModel.RationalPoints.SharpPoints.Existence

noncomputable section
namespace GaussianFoundations.Points
open Filter Topology Point Integers
open scoped InnerProductSpace
variable {k : Type} [Field k] [Ground k] {L L' : Lin} [World L] [World L'] [Module k L.M] [Scalars k L] [Module k L'.M] [Scalars k L']
  {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (h : H1 k N H)
  (C : CurveOf k N) (Λ : Flat C.c L') [Λ.emb.KeepsScalars k] {P : Point k L}

abbrev CurveOf.up (P : Point k L) : Point k L' := (P.hom C.φ.toHom).hom Λ.emb.toHom

theorem CurveOf.over_alg (p : P ∈ rational k N) : (P.hom C.φ.toHom).Over C.c.Alg := over_iff.2 (by simpa [C.φ.bdl_iff] using ⟨C.alg (p.mem _), p.bdl⟩)

theorem CurveOf.continuous_up (p : P ∈ rational k N) : Λ.Continuous (C.up Λ P) := Λ.continuous_emb (C.over_alg p)

theorem CurveOf.pairing_hom {Q} (p : P ∈ rational k N) (q : Q ∈ rational k N) : (P.hom C.φ.toHom).pairing (Q.hom C.φ.toHom) = P.pairing Q :=
  (C.φ.dilates.pairing trivial p.bdl trivial q.bdl).trans (one_mul _)

theorem CurveOf.pairing_up {Q} (p : P ∈ rational k N) (q : Q ∈ rational k N) : (C.up Λ P).pairing (C.up Λ Q) = P.pairing Q :=
  ((Λ.emb.dilates.pairing trivial (C.over_alg p).bdl trivial (C.over_alg q).bdl).trans (one_mul _)).trans (C.pairing_hom p q)

namespace H1

theorem exists_embed : ∃ f : H →ₗᵢ[ℂ] Λ.H k, ∀ P ∈ rational k N, f (h.cls P) = Λ.cls (C.up Λ P) :=
  h.exists_isometry fun p q => (Λ.inner_cls (C.continuous_up Λ p).bdl (C.continuous_up Λ q)).trans (C.pairing_up Λ p q)

def embed : H →ₗᵢ[ℂ] Λ.H k := (h.exists_embed C Λ).choose

theorem embed_cls (p : P ∈ rational k N) : h.embed C Λ (h.cls P) = Λ.cls (C.up Λ P) := (h.exists_embed C Λ).choose_spec P p

theorem embed_U (z v) : h.embed C Λ (h.U z v) = (Λ.rep k).U z (h.embed C Λ v) :=
  isometry_ext h.dense_range ((h.embed C Λ).comp (h.U z).toLinearIsometry) (((Λ.rep k).U z).toLinearIsometry.comp (h.embed C Λ)) (fun ⟨P, p⟩ => by
    refine smul_right_injective _ (sqrt_exp_pos z).ne' (show _ • h.embed C Λ (h.U z (h.cls P)) = _ • (Λ.rep k).U z (h.embed C Λ (h.cls P)) from ?_)
    rw [← isometry_real, ← h.translate z p (push_apply _ (p.mem _)), h.embed_cls C Λ p, h.embed_cls C Λ (C.rational_act p z)]
    refine .trans (congrArg Λ.cls (Point.ext ?_)) (Λ.cls_move (.const z) (C.continuous_up Λ p).1)
    simp [Λ.move_apply (C.continuous_up Λ p).1, push_apply _ (p.mem _), Λ.tr_emb _ (C.alg (p.mem _)), C.tr_φ (p.mem _)]) v

theorem exists_sharp (d : (Λ.rep k).Discrete) (u : H) : ∃ P, h.Sharp P u :=
  h.exists_sharp_point_of_returns C (fun v _ p => by simpa only [← embed_U, ← map_sub, LinearIsometry.norm_map] using d.hasRecurrence_of_discrete (h.embed C Λ v) p) u

variable {h} {P : ℕ → Point k L} {u : H}

theorem Sharp.seq_hom (s : h.Sharp P u) : SharpSeq (hyperfilter ℕ) fun r => (P r).hom C.φ.toHom :=
  s.seq.push (fun _ => C.φ.dilates) tendsto_const_nhds fun _ => trivial

theorem Sharp.exists_limit (s : h.Sharp P u) :
    ∃ Q : Point k L', Λ.To (fun r => (P r).hom C.φ.toHom line) (Q line) ∧ Q.Sharp ∧ Λ.Continuous Q ∧ Λ.cls Q = h.embed C Λ u := by
  have q := s.seq_hom C
  obtain ⟨Q, t⟩ := q.exists_to Λ.toPower
  have b := (q.sharp_lim t).1
  obtain ⟨a, e⟩ := sharp_of_inner b (tendsto_subtype_rng.1 (((h.embed C Λ).continuous.tendsto u).comp s.cls)) (fun n => by
    have c := C.continuous_up Λ (s.mem n)
    rw [Function.comp, ← Submodule.coe_inner, LinearIsometry.inner_map_map, h.embed_cls C Λ (s.mem n), c.coe_cls, Point.inner_cls b c.bdl]
    exact tendsto_nhds_unique (q.tendsto_pairing_const t (q.1 n)) ((s.cls.inner tendsto_const_nhds).congr fun r =>
      (h.inner_cls (s.mem r) (s.mem n)).trans (C.pairing_hom (s.mem r) (s.mem n)).symm)) (by
    rw [Submodule.norm_coe, LinearIsometry.norm_map]
    exact le_of_tendsto_of_tendsto' (q.tendsto_naive t) s.naive fun r => (C.φ.dilates.naive trivial (s.mem r).bdl).trans_le (one_mul _).le)
  exact ⟨Q, t, a, Λ.continuous_of_cls (over_iff.2 ⟨⟨_, t, fun r => (C.over_alg (s.mem r)).mem _⟩, b⟩) e⟩

end H1
end GaussianFoundations.Points
