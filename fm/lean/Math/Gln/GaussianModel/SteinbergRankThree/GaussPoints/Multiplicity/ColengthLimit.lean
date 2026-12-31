import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.StableMultiplicity
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.PermutationInvariance

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Hodge Finset

variable {F : Lin} [Tensor F] [Complete F] {V : Hodge.Variety F} {N A : F.Sub Unit} {T : Set Site}

variable (V N A T) in
structure Sections where
  finite : V.Finite (sys N A)
  on_N : On T N
  on_A : On T A
  layout (s : Stage F) : Layout (s.pad.1 * s.extra) T

namespace Sections

def of (x : V.Finite (sys N A)) (c : T.Countable) (n : On T N) (a : On T A) : Sections V N A T := ⟨x, n, a, fun _ => (Layout.nonempty _ c).some⟩

variable (Γ : Sections V N A T) (s : Stage F) {B : Fibre V.const} {I : B.κ.Sub Unit} {Λ : ℝ}

abbrev source : F.Sub Unit := (Γ.layout s).source s.m N

abbrev kernel : F.Sub Unit := (Γ.layout s).kernel s.m A

def relations : F.Sub Unit := minimiser V.const (s.unit * (V.cls (sys N A) ⬝ V.cls (sys N A) + 1)) (Γ.source s) (Γ.kernel s)

abbrev words (I : B.κ.Sub Unit) (ε : ℝ) : B.κ.Sub Unit := (Γ.layout s).words s.m B N I ⌈(1 - ε) * s.m⌉₊

abbrev sum (L : Finset (B.κ.Sub Unit × ℝ)) : B.κ.Sub Unit := L.sup fun p => Γ.words s p.1 p.2

def corank (I : B.κ.Sub Unit) : ℝ := exc (B.c (Γ.source s)) (I ⊔ B.c (Γ.relations s)) / exc (Γ.source s) (Γ.kernel s) / s.unit

structure Late : Prop where
  unit : 0 < s.unit
  rank : 0 < exc (Γ.source s) (Γ.kernel s)
  pad : V.const (Γ.layout s).N
  min : IsMinimiser V.const (s.unit * (V.cls (sys N A) ⬝ V.cls (sys N A) + 1)) (Γ.source s) (Γ.kernel s) (Γ.relations s)

theorem eventually : ∀ᶠ s in late V, Γ.Late s := (eventually_pad_extra_over V).mono fun s ⟨p, z, u⟩ => by
  have o := (p.mul z).mul (Γ.finite.over.pow s.m)
  have := Variety.cls_dot_nonneg (V := V) (sys N A) (sys N A)
  rw [← (Γ.layout s).sys_source Γ.on_N Γ.on_A] at o
  exact ⟨u, by simpa using o.pos, Sys.source_mem_sys.1 ((Γ.layout s).sys_eq.symm ▸ p.mul z).source,
    isMinimiser (Sys.source_mem_sys.1 o.source) (by positivity) _⟩

theorem tendsto_rawHull (l : 0 ≤ Λ) : Tendsto (fun s => rawHull V.const (s.unit * Λ) (Γ.source s) (Γ.kernel s) / exc (Γ.source s) (Γ.kernel s) / s.unit)
    (late V) (𝓝 (min (V.cls (sys N A) ⬝ V.cls (sys N A)) Λ)) := (tendsto_hull Γ.finite 0 (f := id) (fun _ => id) l).congr fun s => by
  simp [← (Γ.layout s).sys_source Γ.on_N Γ.on_A, Sys.hull_eq_div]

theorem tendsto_share : Tendsto (fun s => exc (Γ.relations s) (Γ.kernel s) / exc (Γ.source s) (Γ.kernel s)) (late V) (𝓝 0) := by
  have v := Variety.cls_dot_nonneg (V := V) (sys N A) (sys N A)
  have := (Γ.tendsto_rawHull (add_nonneg v zero_le_one)).sub (Γ.tendsto_rawHull v)
  rw [min_self, min_eq_left (by simp), sub_self] at this
  refine squeeze_zero' (.of_forall fun _ => div_nonneg (exc_nonneg ..) (exc_nonneg ..)) (Γ.eventually.mono fun s ⟨u, r, _, m⟩ => ?_) this
  have := m.tangent (mul_nonneg u.le v)
  rw [← sub_div, ← sub_div, le_div_iff₀ u, div_mul_eq_mul_div]; gcongr; linarith

theorem eventually_corank {c} (h : V.cls (sys N A) ⬝ V.cls (sys N A) < c) : ∀ᶠ s in late V, ∀ I : B.κ.Sub Unit, Γ.corank s I ∈ Set.Icc 0 c := by
  filter_upwards [Γ.eventually, (Γ.tendsto_rawHull (add_nonneg (Variety.cls_dot_nonneg (V := V) (sys N A) (sys N A)) zero_le_one)).eventually_le_const
    (min_lt_of_left_lt h)] with s ⟨u, r, _, m⟩ h I
  refine ⟨div_nonneg (div_nonneg (exc_nonneg ..) r.le) u.le, ?_⟩
  grw [corank, ← le_sup_right, Fibre.excess_c_le_excess m.source m.mem, m.corank_le_unnormalisedHull, h]

theorem tendsto {L : Finset (B.κ.Sub Unit × ℝ)} (i : ∀ p ∈ L, On T p.1) :
    Tendsto (fun s => Γ.corank s (Γ.sum s L)) (Ultrafilter.of (late V)) (𝓝 (B.colengths N A L)) := by
  have le := Ultrafilter.of_le (late V)
  have lim {f : Stage F → ℝ} {c} (h : ∀ᶠ s in Ultrafilter.of (late V), f s ∈ Set.Icc 0 c) : ∃ c, Tendsto f (Ultrafilter.of (late V)) (𝓝 c) :=
    (isCompact_Icc.ultrafilter_le_nhds' (.map f _) h).imp fun _ h => h.2
  obtain ⟨c, t⟩ := lim (le ((Γ.eventually_corank (lt_add_one _)).mono fun s h => h (Γ.sum s L)))
  have key (Λ : ℕ) : ∃ d, Tendsto (B.colengthAtCost N A L Λ) (Ultrafilter.of (late V)) (𝓝 d) ∧ d ≤ c := by
    have t := t.add ((Γ.tendsto_share.mono_left le).const_mul (Λ : ℝ))
    have h : ∀ᶠ s in Ultrafilter.of (late V), B.colengthAtCost N A L Λ s ∈
        Set.Icc 0 (Γ.corank s (Γ.sum s L) + Λ * (exc (Γ.relations s) (Γ.kernel s) / exc (Γ.source s) (Γ.kernel s))) :=
      le <| Γ.eventually.mono fun s ⟨u, r, _, m⟩ => by
        rw [Fibre.cost_value_at_stage_eq_words_div_unit (Γ.layout s) m.source Γ.on_N Γ.on_A i]
        refine ⟨div_nonneg (Fibre.cost_infExcessRatio_nonneg (by positivity)) u.le, ?_⟩
        grw [Fibre.cost_colength_le_div (by positivity) m.mem m.le]; exact le_of_eq (by unfold corank; field_simp)
    obtain ⟨d, u⟩ := lim ((h.and (t.eventually_le_const (lt_add_one _))).mono fun _ h => ⟨h.1.1, h.1.2.trans h.2⟩)
    exact ⟨d, u, by simpa using le_of_tendsto_of_tendsto u t (h.mono fun _ h => h.2)⟩
  choose d u l using key
  obtain ⟨Λ, big⟩ := exists_nat_ge (V.cls (sys N A) ⬝ V.cls (sys N A) + 1)
  convert t
  simp only [Fibre.colengths, (u _).limUnder_eq]
  refine (ciSup_le l).antisymm (le_ciSup_of_le ⟨c, Set.forall_mem_range.2 l⟩ Λ (le_of_tendsto_of_tendsto t (u Λ) (le ?_)))
  filter_upwards [Γ.eventually] with s ⟨u, r, _, m⟩
  grw [Fibre.cost_value_at_stage_eq_words_div_unit (Γ.layout s) m.source Γ.on_N Γ.on_A i, ← Fibre.cost_excess_div_excess_le_of_isMinimiser m (by gcongr) r]; rfl

theorem colengths_le_add [DecidableEq (B.κ.Sub Unit × ℝ)] {K : B.κ.Sub Unit} {ε d : ℝ} {L : Finset (B.κ.Sub Unit × ℝ)} (o : ∀ p ∈ insert (K, ε) L, On T p.1)
    (h : ∀ c > d, ∀ᶠ s in late V, exc (Γ.words s K ε) (Γ.sum s L ⊔ B.c (Γ.relations s)) / exc (Γ.source s) (Γ.kernel s) / s.unit ≤ c) :
    B.colengths N A L ≤ B.colengths N A (insert (K, ε) L) + d := by
  refine le_add_of_sub_left_le (le_of_forall_gt_imp_ge_of_dense fun c l => le_of_tendsto ((Γ.tendsto fun p m => o p (mem_insert_of_mem m)).sub (Γ.tendsto o)) (Ultrafilter.of_le _ ?_))
  filter_upwards [h c l, Γ.eventually] with s h ⟨_, _, _, _⟩
  grw [← h]; simp only [Sections.corank, ← sub_div]
  gcongr ?_ / _ / _
  grw [excess_triangle₄ _ (Γ.sum s (insert (K, ε) L) ⊔ B.c (Γ.relations s)) (Γ.sum s L ⊔ _)]
  simp [Sections.sum, sup_assoc, exc]

end Sections
end SteinbergRankThree.Gauss
