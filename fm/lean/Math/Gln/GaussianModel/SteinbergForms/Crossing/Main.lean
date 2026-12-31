import Gln.GaussianModel.SteinbergForms.Crossing.FarClassesAgree
import Gln.GaussianModel.SteinbergForms.Crossing.Eigenform.Bounded

noncomputable section
namespace SteinbergForms.Crossing
open GaussianFoundations GaussianFoundations.Ideles Maass Filter Topology Fibres

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {a : Place F → ℂ} {φ : (Full D)ˣ → ℂ}

set_option maxHeartbeats 400000 in
theorem IsForm.coefficientIn (f : IsForm a φ) (ne : φ 1 ≠ 0) (ramanujan : ∀ᶠ v in cofinite, ‖a v‖ ≤ n) (fin : ∀ t, RankTwoForms.finitary (O.codes.Θ.A t)) :
    CoefficientIn O.codes.Θ a := by
  obtain ⟨C, _, abs, Λ, isTrue, eq⟩ := (SteinbergForms.eventually_large.and (Descent.eventually_isAbsolute.and (eventually_labels (O := O)))).exists
  obtain ⟨s⟩ := f.nonempty_setup abs fin
  obtain ⟨Fn, _, _, _, 𝓕, 𝓜, X, U, lifts, count, basis⟩ := s.exists_base
  obtain ⟨size, basis⟩ := basis.exists
  have := X.smooth; have := X.generating
  obtain ⟨ρ, rep⟩ := s.B.exists_represents s.e.integrable s.e.symm (φ := toSym s.𝔰 s.N) (Continuous.subtype_mk (by fun_prop) _) (fun _ => rfl)
    (fun u g => by simpa using! s.e.keeps g (inv_mem u.2.2)) fun u k => Port.supp_app_subset fun g m => by simpa using! (s.small k g m).1 _ (inv_mem u.2.2)
  obtain ⟨b, bound⟩ := f.bounded s.e s.T
  obtain ⟨V, nhd, ending⟩ := Crossing.coefficientIn (H := classes rep) s.pos s.sees f ne eq
  obtain ⟨_, near, still⟩ := eventually_still s.B s.e.integrable s.e.symm
  obtain ⟨W, near, sub⟩ := (mem_nhds_subtype ..).1 near
  obtain ⟨q, sees, ker⟩ := exists_quot Λ (inter_mem nhd near)
  refine ending q.f.1.1.ker inferInstance (fun g m => (ker g m).1) (fun p i 𝔭 z A => (∃ (h : _) (x : NormOneGroup D FullAdeleRing), φ (x * h) ≠ φ h) ∧
    ∃ P : Port X q U, P.prime = p ∧ P.frob = z ∧ P.Gives f b A.far) (fun l => nearFrobenius s.B.toTower q isTrue sees fun γ mem zero => ?_) ?_
  · obtain ⟨top, all⟩ := ((eventually_cofinite.1 (f.trace.and ramanujan)).image pnorm).bddAbove
    filter_upwards [eventually_gt_atTop top, eventually_gt_atTop l, eventually_gt_atTop addrLevel, eventually_gt_atTop CM.torusBound, eventually_ge_atTop ((10 * n) ^ 6),
      eventually_ge_atTop ((2 * n) ^ 2)]
    rintro _ lt new level large big wide datum rfl S
    have small : s.𝔰.Small := ⟨s.countable, s.finitary, (Nat.coprime_of_lt_prime one_lt_addrLevel.ne_bot level Fact.out).symm⟩
    filter_upwards [eventually_harbour s.B.toTower q S _ small small.nonempty_marks.some big count] with 𝔊 H G
    obtain ⟨trace, bounded⟩ := not_not.1 fun no => lt.not_ge (all ⟨G.c.𝔭.place, no, CM.pnorm_place G.c.𝔭⟩)
    replace trace := trace _ G.c.𝔭 rfl G.c.integral
    obtain ⟨z, conjugate⟩ := CM.exists_conjugation (inv_mem mem) (by simpa)
    obtain ⟨stop, kind⟩ := exists_middle γ (H G).some
    let P : Port X q U := ⟨G, γ, mem, conjugate, stop, fun j => (nonempty_route_of_hasKind Nat.hyperfilter_le_atTop (kind j j.is_le)).some,
      stop.tubular X conjugate (by simp) fun i m => kind i (by grind), large, trace⟩
    obtain ⟨A, gives⟩ := P.exists_classes f rep ⟨X.comm, count, fun k => ⟨_, _, basis k⟩⟩ fun j => bound _ (inv_mem (pow_mem (gl_mem_units _ _) _))
    exact ⟨new, A, f.exists_ne bound ne trace bounded wide, P, rfl, rfl, gives⟩
  · rintro _ _ _ _ _ _ _ _ A B ⟨wild, P, rfl, rfl, p⟩ ⟨-, Q, rfl, rfl, q⟩ ne i j t m u v x y
    exact Port.agree f rep wild count (fun k => ⟨_, basis k⟩) lifts (still _ fun g m => sub (ker g m).2) (s.T.unit m) (fun k g l => (s.small k g l).imp_right (· t m))
      (cond · P Q) ne (cond · A.far B.far) (Bool.rec q p) (cond · i j) (cond · u v) (Bool.rec y x)

end SteinbergForms.Crossing
