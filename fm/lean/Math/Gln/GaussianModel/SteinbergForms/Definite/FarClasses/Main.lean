import Gln.GaussianModel.SteinbergForms.Definite.FarClasses.TwoPrimeAgreement
import Gln.GaussianModel.SteinbergForms.Definite.FarClasses.Parameters
import Gln.GaussianModel.SteinbergForms.Definite.FarClasses.Frobenius

noncomputable section
namespace SteinbergForms.Definite.Far
open GaussianFoundations GaussianFoundations.Ideles Maass Filter Topology Crossing Crossing.Fibres MeasureTheory
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {N : Wide} {𝓘 : Pool N} {e : LeafGroup → ℝ} {c : NNReal}
  (seen : 𝓘.Seen e) (test : IsTest N e) (zero : ∫ u, e u = 0) (pos : c ≠ 0) (map : volume.map Full.toGc = c • volume)
include seen test zero map

theorem Pool.Seen.wild : ∃ (x : _) (h : _) (g : NormOneGroup D FullAdeleRing), 𝓘.φ x (g * h) ≠ 𝓘.φ x h := by
  obtain ⟨x, y, ne⟩ := seen.ne
  contrapose! ne with same
  have k (h) (g : NormOneGroup D FullAdeleRing) : 𝓘.φ y (h * g) = 𝓘.φ y h := by simpa using same y h (G.conj h g)
  have : ∫ g, e (Full.toGc g) = 0 := by
    rw [← integral_map Full.isOpenQuotientMap_toGc.continuous.aemeasurable test.continuous.aestronglyMeasurable, map, integral_smul_nnreal_measure, zero, smul_zero]
  simp only [Pool.gram, corr, act, k (_ * 1), integral_mul_const, integral_complex_ofReal, this]; simp

include pos in
set_option maxHeartbeats 600000 in
theorem Pool.Seen.exists_traces (fin : ∀ t, RankTwoForms.finitary (O.codes.Θ.A t)) : ∃ (C : TrueCover O) (Λ : LanglandsGroupTheory.Labels C.N F) (H : Classes N C) (V : Vectors H 𝓘),
    LanglandsGroupTheory.IsAbsolute C.N ∧ Λ.group = weil C ∧ H.r ≤ n ^ 2 * Module.finrank ℝ (steinberg e) ∧ V.Traces e Λ := by
  obtain ⟨C, _, abs, Λ, isTrue, eq⟩ := (SteinbergForms.eventually_large.and (Descent.eventually_isAbsolute.and (eventually_labels (O := O)))).exists
  obtain ⟨s⟩ := nonempty_setup test zero abs fin
  obtain ⟨Fn, _, _, _, 𝓕, 𝓜, X, U, lifts, count, basis⟩ := s.exists_base
  obtain ⟨size, basis⟩ := basis.exists
  have := X.smooth; have := X.generating
  obtain ⟨ρ, rep⟩ := s.B.exists_represents test.isFinite.integrable test.symm (φ := toSym s.𝔰 N) (Continuous.subtype_mk (by fun_prop) _) (fun _ => rfl)
    (fun u g => by simpa using! test.keeps g (inv_mem u.2.2)) fun u k => Port.supp_app_subset fun g m => by simpa using! s.small k g m _ (inv_mem u.2.2)
  obtain ⟨b, bound⟩ := 𝓘.bounded
  obtain ⟨V, nhd, ending⟩ := Far.exists_traces (classes rep) seen eq
  obtain ⟨_, near, still⟩ := eventually_still s.B test.isFinite.integrable test.symm
  obtain ⟨W, near, sub⟩ := (mem_nhds_subtype ..).1 near
  obtain ⟨q, sees, ker⟩ := exists_quot Λ (inter_mem nhd near)
  refine ⟨C, Λ, classes rep, .imp (fun _ h => ⟨abs, eq, s.count, h⟩) ?_⟩
  refine ending q.f.1.1.ker inferInstance (fun g m => (ker g m).1) (fun p i 𝔭 z A =>
    ∃ P : Port 𝓘 X q U, P.prime = p ∧ P.frob = z ∧ P.Gives b A.far) (fun l => nearFrobenius s.B.toTower q isTrue sees fun γ mem zero => ?_) ?_
  · obtain ⟨top, all⟩ := ((eventually_cofinite.1 ((eventually_all.2 fun x => (𝓘.isForm x).trace).and test.support)).image pnorm).bddAbove
    filter_upwards [eventually_gt_atTop top, eventually_gt_atTop l, eventually_gt_atTop addrLevel, eventually_gt_atTop CM.torusBound, eventually_ge_atTop ((10 * n) ^ 6)]
    rintro _ lt new level large big datum rfl S
    have small : s.𝔰.Small := ⟨s.countable, s.finitary, (Nat.coprime_of_lt_prime one_lt_addrLevel.ne_bot level Fact.out).symm⟩
    filter_upwards [eventually_harbour s.B.toTower q S _ small small.nonempty_marks.some big count] with 𝔊 H G
    obtain ⟨trace, support⟩ := not_not.1 fun no => lt.not_ge (all ⟨G.c.𝔭.place, no, CM.pnorm_place G.c.𝔭⟩)
    replace trace (x) := trace x _ G.c.𝔭 rfl G.c.integral
    obtain ⟨z, conjugate⟩ := CM.exists_conjugation (inv_mem mem) (by simpa)
    obtain ⟨stop, kind⟩ := exists_middle γ (H G).some
    let P : Port 𝓘 X q U := ⟨G, γ, mem, conjugate, stop, fun j => (nonempty_route_of_hasKind Nat.hyperfilter_le_atTop (kind j j.is_le)).some,
      stop.tubular X conjugate (by simp) fun i m => kind i (by grind), large, trace, support _ G.c.𝔭 rfl G.c.integral⟩
    obtain ⟨A, gives⟩ := P.exists_classes rep test pos map ⟨X.comm, count, fun k => ⟨_, _, basis k⟩⟩ bound
    exact ⟨new, A, P, rfl, rfl, gives⟩
  · rintro _ _ _ _ _ _ _ _ A B ⟨P, rfl, rfl, p⟩ ⟨Q, rfl, rfl, q⟩ ne j u eq
    obtain ⟨x, wild⟩ := seen.wild test zero map
    obtain ⟨t, pos, h⟩ := Port.agree x rep test wild count (fun k => ⟨_, basis k⟩) lifts (still _ fun g m => sub (ker g m).2) s.small
      (cond · P Q) ne (cond · A.far B.far) (Bool.rec q p) (cond · j 0) (cond · u 1) (Bool.rec (by simp) eq)
    refine ⟨t, pos, fun x => (h (cond · x (toGroup u • x)) (toGroup u • x) (Bool.rec (by simp) rfl)).mono fun w h => h.trans ?_⟩
    simp only [Bool.cond_false, map_one, Matrix.one_mulVec]

end SteinbergForms.Definite.Far
