import Gln.GaussianModel.SteinbergForms.Definite.FarClasses.Main
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Rank
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Model.Main
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Embeddings.Main

noncomputable section
namespace SteinbergForms.Definite.Far
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Ideles Maass Filter Topology Crossing Crossing.Fibres MeasureTheory
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {N : Wide} {𝓘 : Pool N} {e : LeafGroup → ℝ} {c : NNReal} (𝒬 : Wang.Turns N)

theorem det_turn {h} (t : Wang.IsTurn h) : CM.det h = 1 := by
  obtain ⟨a, e, -⟩ := t.norm
  have z : a ≠ 0 := fun z => (unitReducedNorm h).ne_zero (by simp [e, z])
  exact (QuotientGroup.eq_one_iff _).2 ⟨.mk0 a z, Units.ext (by
    rw [MonoidHom.comp_apply, Away.val_idele, val_unitNrd, e, show algebraMap F FullAdeleRing a = Away.proj ∅ (algebraMap F _ a) from ((Away.projₐ ∅).commutes a).symm, Away.adele_proj]
    simp [Away.idem, Away.adele_one])⟩

theorem exists_setup {C : TrueCover O} [C.Large] (test : IsTest N e) (zero : ∫ u, e u = 0) (abs : LanglandsGroupTheory.IsAbsolute C.N) (fin : ∀ t, RankTwoForms.finitary (O.codes.Θ.A t)) : 
    ∃ s : Setup C N e, ∀ i, Wang.Respects s.modelIsLimit (𝒬.h i) := by
  obtain ⟨E, _, _, _, 𝔰, hasSpecialPoints, part, countable, separates, finitary, -⟩ := C.exists_hasSpecialPoints 
    ⟨Empty, inferInstance, fun _ => Unit, inferInstance, nofun, nofun, rfl⟩ Set.countable_empty nofun
  obtain ⟨S⟩ : Nonempty O.Stretch := inferInstance
  obtain ⟨𝔊, X, 𝓜, join, kept, -, generates, apt, modelIsLimit, respects⟩ := Wang.exists_model 𝔰 S 𝒬.isTurn part countable separates Nat.hyperfilter_le_atTop (S.countable_stretchRankTests C.N)
    (Q := fun 𝔊 F => ∀ X : SteinbergForms.Variety 𝔊.K 𝔾 Lam.Point, X.toFrames = F → 𝔊.AbsoluteConstantsInExtension → SteinbergRankThree.KeepsRanks (fun A => 𝔊.point A) (S.stretchRankTests C.N) → Minors.IsApt C X)
    (Minors.eventually_isApt (C := C))
  replace apt := apt X rfl join kept
  have := Variety.Smooth.of_scalars apt.scalars
  have := modelIsLimit.like.smooth
  have rank := flatRankLe modelIsLimit apt test.isFinite test.symm zero
  rw [show e ∘ realFactor.extend modelIsLimit.α = e from funext (test.twist · modelIsLimit.keeps)] at rank
  obtain ⟨B, small, ⟨cut⟩⟩ := Fibres.exists_cut abs fin test.isFinite.integrable test.symm ⟨_, rank⟩ part (eventually_conj_mem (U := N) 𝓜.S.nhd_mem)
  refine ⟨{ E, 𝔰, hasSpecialPoints, part, countable, separates, finitary, 𝓜, modelIsLimit, apt, generates, B, cut, small, count := ?_ }, respects⟩
  exact le_of_minors B.det_ne fun u v => rank B.toTower (SteinbergRankThree.Descent.flatExt_udiag _ B.𝒰) (B.y <| u ·) (B.y <| v ·) _ (fun _ => B.isBundle _) fun _ => B.isBundle _

set_option maxHeartbeats 600000 in
theorem Pool.Seen.exists_turned (seen : 𝓘.Seen e) (test : IsTest N e) (zero : ∫ u, e u = 0) (pos : c ≠ 0) (map : volume.map Full.toGc = c • volume)
    (fin : ∀ t, RankTwoForms.finitary (O.codes.Θ.A t)) : ∃ (C : TrueCover O) (Λ : LanglandsGroupTheory.Labels C.N F) (H : Classes N C) (k : 𝒬.ι → pairs N C) (V : Vectors H 𝓘),
      LanglandsGroupTheory.IsAbsolute C.N ∧ Λ.group = weil C ∧ (∀ i, (k i).1 = (1, 𝒬.h i)) ∧ (∑ i, H.ρ (k i)).rank ≤ n ^ 2 * Module.finrank ℝ (𝒬.steinberg e) ∧ V.Traces e Λ := by
  obtain ⟨C, _, abs, Λ, isTrue, eq⟩ := (SteinbergForms.eventually_large.and (Descent.eventually_isAbsolute.and (eventually_labels (O := O)))).exists
  obtain ⟨s, respects⟩ := exists_setup 𝒬 test zero abs fin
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
  let k (i) : pairs N C := ⟨(1, 𝒬.h i), C.mem_pairs.2 (by simp only [det_turn (𝒬.isTurn i)]; exact one_mem _), 𝒬.mem i⟩
  have rank : (∑ i, (classes rep).ρ (k i)).rank ≤ n ^ 2 * Module.finrank ℝ (𝒬.steinberg e) := le_of_eq_of_le (congrArg Matrix.rank (by
    ext; simp [Matrix.sum_apply, shrink, k])) ((rank_ofReal_le _).trans (𝒬.rank_le s.modelIsLimit s.apt respects test zero rep (u := k) fun _ => rfl))
  refine ⟨C, Λ, classes rep, k, .imp (fun _ h => ⟨abs, eq, fun _ => rfl, rank, h⟩) ?_⟩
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
