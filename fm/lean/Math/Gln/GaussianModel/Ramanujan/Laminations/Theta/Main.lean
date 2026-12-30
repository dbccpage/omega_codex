import Gln.GaussianModel.Ramanujan.Laminations.Theta.Action
import Gln.GaussianModel.Ramanujan.Laminations.Operators.Main

namespace RamanujanBound.Variety.Covering.Lamination

open CategoryTheory GrMod Theta LeafTransversalData

variable {k K : Type} [Field k] [PerfectField k] [Field K] [Algebra k K] {X Y : Variety k} [X.Projective] [X.Integral] [IsNoetherianRing Y.A] {Γ : Type}
  [Group Γ] {C : X.Covering Γ} {Ω : Type} [MeasurableSpace Ω] {𝒞 : Colours Ω} [MulAction Γ Ω] [𝒞.Invariant Γ] {f : Map Y X} {D : LenCat K} {p : ℕ}
  [Fact p.Prime] [CharP k p] {𝔽 : Fld p} (L : C.Lamination 𝒞 𝔽) (hD : D.Over 𝔽) (c : C.ColChart 𝒞 f D) (F : X.Frames p C.I)

theorem smul_theta {j : X.A} (h : j ∈ c.P.J) (m : ((F.theta f (L.scale hD)).obj c.M).el) : f.ring j • m = 0 := smul_element_eq_zero (m := m) fun a b => by
  have := F.theta_act f (L.scale hD) (M := c.M) {()} (fun _ => 1) (fun _ => f.ring j) (a := a) (b := b)
  simp only [Finset.sum_singleton, one_smul] at this
  exact this fun _ => c.kills _ _ j h

theorem action_eq_zero {z} (h : C.toGerms z ∈ C.vanish _ c.P.T c.P.J) (m) : (L.action hD c.atlas F).ρ z m = 0 := by
  refine (F.saturated_theta f (L.scale hD) c.saturated).eq_of_base f fun x =>
    (mem_torsion_iff_forms.1 ((toGerms_mem_vanish_iff c.P.base).1 h) x).imp fun t ⟨o, e⟩ => ⟨o, ?_⟩
  rw [← Alg.Action.ρ_smul, smul_zero]
  refine Submodule.smul_induction_on (x := t.val • z) ((Submodule.Quotient.mk_eq_zero _).1 e) (fun j i z _ => ?_) (by simp +contextual)
  rw [Alg.Action.ρ_smul, L.smul_theta hD c F i]

theorem action_colour [C.Small] (sm : X.SmoothAlong C.I) {B : 𝒞} {s : X.A} {z}
    (h : s • (L.operators p sm L.c_ne).colour B - C.toGerms z ∈ C.vanish _ c.P.T c.P.J) (m) :
    (L.action hD c.atlas F).ρ z m = f.ring s • ((F.theta f (L.scale hD)).map (c.e B)).el m := by
  obtain ⟨N, H⟩ := L.exists_colour p sm L.c_ne c.P.base
  refine (F.saturated_theta f (L.scale hD) c.saturated).eq_of_base f fun x => ?_
  obtain ⟨t, i, o⟩ := exists_form (I := X.irr ^ N) (J := x.ideal) fun l => x.relevant (Ideal.IsPrime.le_of_pow_le l)
  obtain ⟨w, v, fr, -, V, W⟩ := H t i B
  have e := L.action_eq_zero hD c F (z := s • w - t.val • z) (m := m) <| by
    have := sub_mem (Submodule.smul_mem _ t.val h) (Submodule.smul_mem _ s W)
    rwa [smul_sub, smul_sub, smul_comm, sub_sub_sub_cancel_left, ← map_smul, ← map_smul, ← map_sub] at this
  rw [map_sub, LinearMap.sub_apply, Alg.Action.ρ_smul, Alg.Action.ρ_smul, sub_eq_zero] at e
  refine ⟨t, o, ?_⟩
  have := (L.levels hD c.atlas F).smul_action (E := L.toCoordinates) (c := L.c) (F.termMap f (L.scale hD) (c.e B) 0) 1 fr fun n b y =>
    congrArg _ ((L.word_colour hD n c F (V n) _).trans (congrArg _ (incl_map (F.level n) (saturated_mod c.atlas.saturated _ _) ..).symm))
  simp only [Form.val_one, one_smul] at this
  rw [← e, smul_comm (f.ring t.val)]; exact congrArg _ (this m)

end RamanujanBound.Variety.Covering.Lamination
