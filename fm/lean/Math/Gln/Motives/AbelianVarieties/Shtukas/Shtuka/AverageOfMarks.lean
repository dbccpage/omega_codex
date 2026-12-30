import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Marks
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Frames
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AlmostAllPlaces
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false

noncomputable section
namespace ShtukaTheory
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology TensorProduct Shtuka GalRep

variable {I : Index} {R O M M' : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {W : HeightedPlaceSystem}

namespace GalRep
variable {V : GalRep R O} {A : Set GalQ} {k n : ℕ} {x : ℝ}

theorem stable_frame (V : GalRep R O) : V.Stable (V.expo + 1) V.frame := V.stable_iUnion _ _

theorem marks_frob {w : Weight} (h : ∀ v, w.d v ≠ 0 → v.p.Prime ∧ v.p ∉ V.S ∧ v.frob ∈ V.G) (n : ℕ) :
    w.Marks fun v => Res.mk R n (V.ρ v.frob) :=
  ⟨⟨V.ker n, V.isOpen_ker n⟩, fun _ hg v d => Res.mk_eq_mk.2 (V.frob_smul_sub (h v d).1 (h v d).2.1 hg (h v d).2.2)⟩

theorem Stable.good_of_weight (h : V.Stable k A) (pos : 0 < ∫ v, V.raw A x v) (v : AlgebraicPrime) (d : (V.weight A x).d v ≠ 0) :
    v.p.Prime ∧ v.p ∉ V.S ∧ v.frob ∈ V.G :=
  have ⟨a, b⟩ := (h.weight_ne_zero pos).1 d
  ⟨(Galois.mem_window.1 a).1, (Galois.mem_window.1 a).2.1, h.sub _ b⟩

theorem Stable.spread_eq (h : V.Stable k A) (pos : 0 < ∫ v, V.raw A x v) (s : ℝ) (y : W.Flag (Res R M n)) :
    V.spread W A x s y = W.avg (V.weight A x) s fun v => ((Module.finrank R O : ℝ) • mark W (V.ρ v.frob) y) := by
  simp only [spread, Preworld.avg, h.weight_d pos]

theorem Stable.size_spread_le [HeightAverageLaws] [Module.Free R O] [Module.Finite R O] [Nontrivial O] [Module.Free R M]
    [Module.Finite R M] (h : V.Stable k A) (x s : ℝ) (y : W.Flag (Res R M n)) :
    ‖V.spread W A x s y‖ ≤ Module.finrank R O * ‖y‖ := by
  rcases (integral_nonneg (μ := volume) (f := V.raw A x) (V.unnormalised_nonneg A x)).eq_or_lt with e | pos
  · have z := W.avg_zero (Ω := Res R (O ⊗[R] M) n) (w := V.weight A x) (s := s)
    simp only [Preworld.avg, GaussianFoundations.Flag.smul_zero] at z
    simp only [spread, ← e, div_zero, mul_zero, dil_nonpos le_rfl]
    rw [z, FiniteCoverTheory.Flags.norm_eq_dist, dist_self]
    exact mul_nonneg (Nat.cast_nonneg _) (GaussianFoundations.Flag.norm_nonneg _)
  · rw [h.spread_eq pos]
    exact size_avg_mark_le (marks_frob (h.good_of_weight pos) n) (fun v d => V.isUnit (h.good_of_weight pos v d).2.2) s
      (Nat.cast_nonneg _) y

end GalRep

namespace Shtuka
variable {V : I → GalRep R O} {tr : O →ₗ[R] R} {A : I → Set GalQ} {x s : I → ℝ} {n n' : I → ℕ} {B : I → Set ℕ}
  {y z : ∀ i, W.Flag (Res R M (n i))} {y' : ∀ i, W.Flag (Res R M' (n' i))}
  {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] {Y : ∀ i, W.Flag (X i)}

theorem Small.same_average_zero [HeightAverageLaws] [Module.Free R M] [Module.Finite R M] (hV : Small V tr)
    (hA : ∀ᶠ i in I.𝒰, ∃ k, (V i).Stable k (A i)) (e : (W.generic I).Same y fun _ => 0) (x s : I → ℝ) :
    (W.generic I).Same (spreadFlag W V A x s y) fun _ => 0 := by
  have := hV.free; have := hV.finite; have := hV.nontrivial
  have r : (0 : ℝ) < Module.finrank R O := Nat.cast_pos.2 hV.rank_pos
  refine .of_dist fun ε hε => ?_
  obtain ⟨c, e⟩ := (e _ (div_pos hε r)).exists
  filter_upwards [hA, e] with i ⟨k, h⟩ e
  rw [System.Hom.flag_zero, ← FiniteCoverTheory.Flags.norm_eq_dist, System.Hom.size_flag, div_mul_eq_mul_div, le_div_iff₀' r] at e
  exact (FiniteCoverTheory.Flags.dist_origin _).trans_le ((h.size_spread_le _ _ _).trans e)

namespace Frames
variable [Chebotarev] (h : Frames V A) (hV : Small V tr) (hx : Large x)
include h hV hx

theorem spread_eq (W : HeightedPlaceSystem) : ∀ᶠ i in I.𝒰, ∀ (s : ℝ) (n : ℕ) (y : W.Flag (Res R M n)), (V i).spread W (A i) (x i) s y =
    W.avg ((V i).weight (A i) (x i)) s fun v => ((Module.finrank R O : ℝ) • mark W ((V i).ρ v.frob) y) := by
  obtain ⟨k, st⟩ := h.stable
  filter_upwards [st, h.integral_pos hV hx] with i st pos s n y using st.spread_eq pos s y

theorem same_average_avgMarks (φ : W.Fibre I) (s : I → ℝ) (y : ∀ i, W.Flag (Res R M (n i))) : φ.Same (spreadFlag W V A x s y)
    (avgMarks W (fun i => (V i).weight (A i) (x i)) s (Module.finrank R O) (fun i v => (V i).ρ v.frob) y) :=
  .of_eq ((h.spread_eq (M := M) hV hx W).mono fun _ e => e _ _ _)

theorem unitMarks (n : I → ℕ) : UnitMarks R (fun i => (V i).weight (A i) (x i)) (fun i v => (V i).ρ v.frob) n := by
  obtain ⟨k, st⟩ := h.stable
  have g := (st.and (h.integral_pos hV hx)).mono fun i e => e.1.good_of_weight e.2
  exact ⟨g.mono fun i g v d => (V i).isUnit (g v d).2.2, g.mono fun i g => marks_frob g _⟩

theorem nearly_of_at (r : I.Rare x B) {q : I → W.Place → Prop}
    (hq : ∀ p : I → ℕ, (∀ᶠ i in I.𝒰, p i ∈ Galois.window (V i).S (x i) ∧ p i ∉ B i) →
      HoldsAtPlacesOverPrimeSequence W V p fun ω => ∀ᶠ i in I.𝒰, q i (ω i)) :
    ∀ᶠ ω in I.nearly fun i => W.weighted ((V i).weight (A i) (x i)), ∀ᶠ i in I.𝒰, q i (ω i) := by
  obtain ⟨c, hc, le⟩ := h.le_integral hV hx
  have nn (p : ℕ) : 0 ≤ Real.log p / p := div_nonneg (Real.log_natCast_nonneg p) p.cast_nonneg
  have key := W.nearly_weighted_of_above (I := I) (w := fun i => (V i).weight (A i) (x i))
    (q := fun i ω => W.char ω ∉ B i → W.frob ω ∈ (V i).G → q i ω) (S := fun i => Galois.window (V i).S (x i))
    (c := fun _ p => Real.log p / p / c) (C := 1 / c) ?_ ?_ ?_
  · filter_upwards [key, (W.tendsto_prime_weighted _).eventually (h.nearly hV hx r)] with ω a b
    filter_upwards [a, b, h.sub] with i a ⟨b, nb, m⟩ sub
    rw [W.underlyingPrime_p_eq_char] at b nb
    rw [Galois.mem_window] at b
    exact a nb (((V i).place_mem b.1 b.2.1).1 (sub _ m))
  · filter_upwards [(hx.tendsto_window hV.ramified).eventually_le_const (show (1 / 2 : ℝ) < 1 by norm_num)] with i e
    refine ⟨fun p _ => div_nonneg (nn p) hc.le, ?_⟩
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right e hc.le
  · filter_upwards [le, h.weight_d hV hx, h.weight_ne_zero hV hx] with i le eq ne v d
    obtain ⟨a, b⟩ := (ne v).1 d
    refine ⟨a, ?_⟩
    rw [eq, (V i).primeWeight_eq a b]
    exact div_le_div_of_nonneg_left (nn _) hc le.1
  · intro p hp
    rcases I.𝒰.em fun i => p i ∈ B i with b | b
    · filter_upwards [W.nearly_char p] with ω e
      filter_upwards [e, b] with i e b nb using (nb (e ▸ b)).elim
    · refine Eventually.mono (hq p (hp.and b)) fun ω e => ?_
      exact (Ultrafilter.eventually_imp.2 e).mono fun _ e _ => e

variable [HeightAverageLaws] [Module.Free R M] [Module.Finite R M] [Module.Free R M'] [Module.Finite R M']

theorem marking (t : I.Tame y) (c : ℝ) :
    W.Marking (fun i => (V i).weight (A i) (x i)) fun i v => ((c : ℝ) • mark W ((V i).ρ v.frob) (y i)) :=
  have := hV.free; have := hV.finite; have := hV.nontrivial
  (h.unitMarks hV hx n).marking t c

theorem tame_average_of_tame (t : I.Tame y) (s : I → ℝ) : I.Tame (spreadFlag W V A x s y) := fun ε hε => by
  have := hV.finite
  obtain ⟨b, hb, e⟩ := (h.marking hV hx t (Module.finrank R O)).tame_avg (s := s) ε hε
  refine ⟨b, hb, ?_⟩
  filter_upwards [e, h.spread_eq (M := M) hV hx W] with i e eq
  rwa [spreadFlag, eq]

theorem light_average_of_tame (t : I.Tame y) (hs : ∀ᶠ i in I.𝒰, 0 < s i) : W.Light (spreadFlag W V A x s y) fun i => s i * I.U i :=
  have := hV.finite
  ((h.marking hV hx t _).light_avg hs).congr (h.same_average_avgMarks hV hx _ s y).symm

theorem same_spreadFlag (e : (W.generic I).Same y z) (hs : ∀ᶠ i in I.𝒰, 0 < s i) :
    (W.generic I).Same (spreadFlag W V A x s y) (spreadFlag W V A x s z) := by
  have := hV.free; have := hV.finite; have := hV.nontrivial
  have r : (0 : ℝ) < Module.finrank R O := Nat.cast_pos.2 hV.rank_pos
  have u := h.unitMarks hV hx n
  refine .of_dist fun ε hε => ?_
  obtain ⟨c, e⟩ := (e _ (div_pos hε r)).exists
  filter_upwards [h.spread_eq (M := M) hV hx W, e, u.unit, u.marks, hs] with i eq e un m hs
  have d : dist (y i) (z i) ≤ ε / Module.finrank R O * √(I.U i) :=
    (congrArg₂ dist (FiniteCoverTheory.Flags.push_id (y i)) (FiniteCoverTheory.Flags.push_id (z i))).ge.trans e
  rw [spreadFlag, spreadFlag, eq, eq]
  refine W.dist_avg_le hs ((marks_mark m _).comp _) ((marks_mark m _).comp _) fun v hv => ?_
  rwa [dist_dil r.le, dist_mark (un v hv), ← le_div_iff₀' r, ← div_mul_eq_mul_div]

variable [StateTheory] (hs : ∀ᶠ i in I.𝒰, 0 < s i) (hn : I.Modulus n) (hy : (W.generic I).State y)
include hs hn hy

theorem state_spreadFlag : (W.generic I).State (spreadFlag W V A x s y) :=
  have := hV.free; have := hV.finite; have := hV.nontrivial
  ((h.unitMarks hV hx n).state hy hn hs (Nat.cast_pos.2 hV.rank_pos)).congr (h.same_average_avgMarks hV hx _ s y).symm

theorem rk_average_eq_finrank_mul : (W.generic I).rk (spreadFlag W V A x s y) (fun _ => .id _) =
    Module.finrank R O * (W.generic I).rk y fun _ => .id _ :=
  have := hV.free; have := hV.finite; have := hV.nontrivial
  ((h.state_spreadFlag hV hx hs hn hy).rk_congr (h.same_average_avgMarks hV hx _ s y) _).trans
    ((h.unitMarks hV hx n).rk_id hy hn hs (Nat.cast_nonneg _))

theorem mor_spreadFlag (hn' : I.Modulus n') (hy' : (W.generic I).State y') {g} (m : (W.generic I).Mor y y' g)
    {f : ∀ i, Res R (O ⊗[R] M) (n i) →+ Res R (O ⊗[R] M') (n' i)}
    (e : ∀ᶠ i in I.𝒰, ∀ z : O, (f i).comp (markHom R M (n i) z) = (markHom R M' (n' i) z).comp (g i)) :
    (W.generic I).Mor (spreadFlag W V A x s y) (spreadFlag W V A x s y') f :=
  have := hV.free; have := hV.finite; have := hV.nontrivial
  ((h.unitMarks hV hx n).mor (h.unitMarks hV hx n') hy hy' hn hn' hs m (e.mono fun _ e _ _ => e _)).congr
    (h.same_average_avgMarks hV hx _ s y).symm (h.same_average_avgMarks hV hx _ s y').symm

theorem mor_average_map_lTensor {y' : ∀ i, W.Flag (Res R M' (n i))} (hy' : (W.generic I).State y') {f : I → M →ₗ[R] M'}
    (m : (W.generic I).Mor y y' fun i => Res.map (n i) (f i)) :
    (W.generic I).Mor (spreadFlag W V A x s y) (spreadFlag W V A x s y') fun i => Res.map (n i) ((f i).lTensor O) :=
  h.mor_spreadFlag hV hx hs hn hy hn hy' m (.of_forall fun _ => lTensor_comp_markHom _ _)

theorem mor_average_down {y' : ∀ i, W.Flag (Res R M (n' i))} (hn' : I.Modulus n') (hy' : (W.generic I).State y')
    (m : (W.generic I).Mor y y' fun i => Res.down R M (n i) (n' i)) :
    (W.generic I).Mor (spreadFlag W V A x s y) (spreadFlag W V A x s y') fun i => Res.down R (O ⊗[R] M) (n i) (n' i) :=
  h.mor_spreadFlag hV hx hs hn hy hn' hy' m (.of_forall fun _ _ => Res.down_comp_map _)

theorem mor_average_finrank_smul (hY : (W.generic I).State Y) (l : W.Light Y s) (r : I.Rare x B) {f : ∀ i, Res R (O ⊗[R] M) (n i) →+ X i}
    (m : ∀ v : I → AlgebraicPrime, (∀ᶠ i in I.𝒰, (v i).p ∈ Galois.window (V i).S (x i) ∧ (v i).p ∉ B i ∧ (v i).frob ∈ (V i).G) →
      (W.generic I).Mor y Y fun i => (f i).comp (markHom R M (n i) ((V i).ρ (v i).frob))) :
    (W.generic I).Mor (spreadFlag W V A x s y) (fun i => ((Module.finrank R O : ℝ) • Y i)) f :=
  have := hV.free; have := hV.finite; have := hV.nontrivial
  ((h.unitMarks hV hx n).mor_const hy hY hn hs l ((h.nearly hV hx r).mono fun v e =>
    m v ((e.and h.sub).mono fun _ e => ⟨e.1.1, e.1.2.1, e.2 _ e.1.2.2⟩))).congr (h.same_average_avgMarks hV hx _ s y).symm (.refl _)

end Frames
end Shtuka
end ShtukaTheory
