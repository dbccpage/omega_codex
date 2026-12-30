import Gln.GaussianModel.RationalPoints.SharpPoints.Points

noncomputable section
namespace GaussianFoundations.Points
open Filter Topology Point
open scoped InnerProductSpace
variable {k : Type} [Field k] [Ground k] {L L' : Lin} [World L] [World L'] [Module k L.M] [Scalars k L] [Module k L'.M] [Scalars k L']
  {σ : Type} [Fintype σ] {I J : Type*} {l : Filter I} {a b r : ℝ}

variable (k) in
def combFormula (u : σ → GaussianInt) : Formula k (Fin 4) σ := formula fun p : σ → M k => line (M.row u p)

theorem Point.OnDistinctSites.comb_line {P : σ → Point k L} (d : OnDistinctSites P) (u) : comb u P line = (combFormula k u).eval ⊤ (P · line) :=
  (comb_apply P u .line).trans (d.joint.pi_eq_eval _)

variable (k) in
def Below (l : Filter I) (X : I → σ → L.Sub (Fin 4)) (Y : σ → L'.Sub (Fin 4)) : Prop :=
  ∀ u C, (∀ᶠ i in l, ht ((combFormula k u).eval ⊤ (X i)) ≤ C) → ht ((combFormula k u).eval ⊤ Y) ≤ C

namespace Point

structure Steady (l : Filter I) (P : I → Point k L) (a : ℝ) : Prop where
  isBundleLineIndex (i) : Bdl (P i line)
  canonical : Tendsto (fun i => (P i).canonical) l (𝓝 a)
  tate : ∀ ε > 0, ∀ᶠ r in atTop, ∀ᶠ i in l, (P i).tateHeightQuotient r - (P i).canonical ≤ ε

theorem steady_const {P : Point k L} (p : Bdl (P line)) (l : Filter I) : Steady l (fun _ => P) P.canonical :=
  ⟨fun _ => p, tendsto_const_nhds, fun _ e => ((tendsto_sub_nhds_zero_iff.2 (tendsto_tate p)).eventually_le_const e).mono fun _ h => .of_forall fun _ => h⟩

theorem SharpSeq.steady {P : I → Point k L} (h : SharpSeq l P) (t : Tendsto (fun i => (P i).naive) l (𝓝 a)) : Steady l P a :=
  ⟨h.1, by simpa [slack] using t.sub h.tight.3, fun _ e => .of_forall fun r =>
    (h.tight.3.eventually_le_const (half_pos e)).mono fun i _ => by linarith [tate_le (h.1 i) r]⟩

namespace Steady
variable {P Q : I → Point k L} {P' Q' : Point k L'}

theorem comp {l' : Filter J} (h : Steady l P a) {u : J → I} (t : Tendsto u l' l) : Steady l' (fun j => P (u j)) a :=
  ⟨fun _ => h.1 _, h.2.comp t, fun ε e => (h.3 ε e).mono fun _ => t.eventually⟩

protected theorem copy (h : Steady l P a) (g) : Steady l (fun i => (P i).copy g) a :=
  ⟨fun i => bundle_copy_line (h.1 i) g, by simpa only [canonical_copy (h.1 _)] using h.2,
    by simpa only [canonical_copy (h.1 _), Point.tateHeightQuotient, hom_apply, ht_perm g (mem (h.1 _) _)] using h.3⟩

protected theorem push (h : Steady l P a) {K : Class L} {φ : I → PHom K L'} [s : ∀ i, (φ i).KeepsScalars k] {c : I → ℝ}
    (d : ∀ i, ScalesHeights (φ i) (c i)) (t : Tendsto c l (𝓝 r)) (m : ∀ i, K (P i line)) : Steady l (fun i => (P i).push (φ i)) (r * a) := by
  refine ⟨fun i => (d i).bundle_push_line (m i) (h.1 i), by simpa only [(d _).canonical (m _) (h.1 _)] using t.mul h.2,
    fun ε e => (h.3 (ε / (|r| + 1)) (by positivity)).mono fun n b => ?_⟩
  filter_upwards [b, t.eventually_le_const ((le_abs_self r).trans_lt (lt_add_one _))] with i p q
  have := (s i).hasScalars
  rw [tate_eq, ← push_nsmul _ (m i), (d i).naive (smul_mem _ (m i)) (smul_mem _ (h.1 i)), mul_div_assoc, ← tate_eq, (d i).canonical (m i) (h.1 i), ← mul_sub]
  exact (mul_le_mul q p (sub_nonneg.2 (canonical_le_tate (h.1 i) n)) (by positivity)).trans_eq (by field_simp)

theorem canonical_le {P : I → σ → Point k L} {P' : σ → Point k L'} (h : ∀ j, ∃ a, Steady l (P · j) a) (d : ∀ i, OnDistinctSites (P i))
    (b : ∀ j, Bdl (P' j line)) (d' : OnDistinctSites P') (le : Below k l (P · · line) (P' · line)) {u}
    (t : Tendsto (fun i => (comb u (P i)).canonical) l (𝓝 r)) : (comb u P').canonical ≤ r := le_of_forall_pos_le_add fun δ pos => by
  choose a h using h
  obtain ⟨C, s⟩ := slack_comb_le k L u
  obtain ⟨ε, e, rfl⟩ : ∃ ε > 0, δ = (1 + C * Fintype.card σ) * ε := ⟨δ / (1 + C * Fintype.card σ), by positivity, by field_simp⟩
  obtain ⟨n, H⟩ := (eventually_all.2 fun j => (h j).3 ε e).exists
  refine (canonical_le_tate (d'.joint.comb_mem b u) n).trans ?_
  rw [tate_eq, ← comb_nsmul, naive, d'.comb_line, div_div, div_le_iff₀ (by positivity)]
  refine le _ _ ?_
  filter_upwards [eventually_all.2 H, t.eventually_le_const (lt_add_of_pos_right r e)] with i p q
  rw [← div_le_iff₀ (by positivity), ← div_div, ← (d i).comb_line, ← naive, comb_nsmul, ← tate_eq]
  have := s (fun j => 2 ^ n • P i j) (fun j => smul_mem _ ((h j).1 i)) fun j l ne => by simpa only [nsmul_apply _ _ .line] using indep (d i ne) _ _
  simp only [(d i).joint.comb_nsmul, slack_two_pow ((h _).1 i), slack_two_pow ((d i).joint.comb_mem (fun j => (h j).1 i) u), ← Finset.mul_sum] at this
  rw [mul_left_comm, mul_le_mul_iff_right₀ (by positivity)] at this
  have v := mul_le_mul_of_nonneg_left (Finset.univ.sum_le_card_nsmul _ _ fun j _ => p j) C.cast_nonneg
  rw [nsmul_eq_mul, Finset.card_univ] at v; linarith

variable {g : Equiv.Perm Site}

theorem pairing_eq (p : Steady l P a) (q : Steady l Q b) (p' : Bdl (P' line) ∧ a ≤ P'.canonical) (q' : Bdl (Q' line) ∧ b ≤ Q'.canonical)
    (d : ∀ i, Indep (P i line) (perm g (Q i line))) (d' : Indep (P' line) (perm g (Q' line)))
    (le : Below k l (fun i => ![P i line, perm g (Q i line)]) ![P' line, perm g (Q' line)]) {x}
    (t : Tendsto (fun i => (P i).pairing (Q i)) l (𝓝 x)) : P'.pairing Q' = x := by
  have e {L : Lin} [World L] [Module k L.M] [Scalars k L] {P Q : Point k L} (p : Bdl (P line)) (q : Bdl (Q line)) (d : Indep (P line) (perm g (Q line))) :
      OnDistinctSites ![P, Q.copy g] ∧ (![P, Q.copy g] · line) = ![P line, perm g (Q line)] ∧
        ∀ u : GaussianInt, (comb ![1, u] ![P, Q.copy g]).canonical = P.canonical + ‖(u : ℂ)‖ ^ 2 * Q.canonical + 2 * (u * P.pairing Q).re := by
    have d : Indep (P line) (Q.copy g line) := by simpa
    refine ⟨on_distinct_sites_pair.2 d, by simp [funext_iff], fun u => ?_⟩
    rw [(joint_of_indep d).comb_pair, one_smul, canonical_add_smul p (bundle_copy_line q g) d, canonical_copy q, pairing_copy_right p q]
  have f i := e (p.1 i) (q.1 i) (d i); have f' := e p'.1 q'.1 d'
  have h (u : GaussianInt) : (u * P'.pairing Q').re ≤ (u * x).re := by
    have := canonical_le (P := fun i => ![P i, (Q i).copy g]) (u := ![1, u]) (Fin.forall_fin_two.2 ⟨⟨a, p⟩, b, q.copy g⟩)
      (fun i => (f i).1) (Fin.forall_fin_two.2 ⟨p'.1, bundle_copy_line q'.1 g⟩) f'.1 (by rwa [f'.2.1, funext fun i => (f i).2.1])
      (((p.2.add (q.2.const_mul _)).add (((Complex.continuous_re.tendsto _).comp (t.const_mul _)).const_mul 2)).congr fun i => ((f i).2.2 u).symm)
    nlinarith [f'.2.2 u, p'.2, q'.2, sq_nonneg ‖(u : ℂ)‖]
  exact Complex.ext (le_antisymm (by simpa using h 1) (by simpa using h (-1)))
    (le_antisymm (by simpa [GaussianInt.toComplex_def'] using h ⟨0, -1⟩) (by simpa [GaussianInt.toComplex_def'] using h ⟨0, 1⟩))

theorem tendsto_pairing {𝒰 : Ultrafilter I} (p : Steady 𝒰 P a) (q : Steady 𝒰 Q b) (p' : Bdl (P' line) ∧ a ≤ P'.canonical)
    (q' : Bdl (Q' line) ∧ b ≤ Q'.canonical) (d : ∀ i, Indep (P i line) (perm g (Q i line))) (d' : Indep (P' line) (perm g (Q' line)))
    (le : Below k 𝒰 (fun i => ![P i line, perm g (Q i line)]) ![P' line, perm g (Q' line)]) :
    Tendsto (fun i => (P i).pairing (Q i)) 𝒰 (𝓝 (P'.pairing Q')) := by
  obtain ⟨x, -, t⟩ := (isCompact_closedBall (0 : ℂ) (a + b + 1)).ultrafilter_le_nhds (𝒰.map fun i => (P i).pairing (Q i)) <|
    tendsto_principal.2 <| ((p.2.add q.2).eventually_le_const (lt_add_one _)).mono fun i h => by
      rw [mem_closedBall_zero_iff, ← inner_cls (p.1 i) (q.1 i)]
      exact (norm_inner_le_norm ..).trans (by nlinarith [norm_cls_le (p.1 i), norm_cls_le (q.1 i), sq_nonneg (‖(P i).cls‖ - ‖(Q i).cls‖)])
  exact p.pairing_eq q p' q' d d' le t ▸ t

end Steady

variable {K : Class L} {φ : I → PHom K L} [∀ i, (φ i).KeepsScalars k] {c : I → ℝ} {P : Point k L}
  (d : ∀ i, ScalesHeights (φ i) (c i)) (t : Tendsto c l (𝓝 1)) (m : K (P line)) (p : Bdl (P line))
include d t m p

theorem tendsto_cls_of_pairing (h : Tendsto (fun i => (P.push (φ i)).pairing P) l (𝓝 (P.pairing P))) :
    Tendsto (fun i => (P.push (φ i)).cls) l (𝓝 P.cls) := by
  have s := (((t.mul_const (P.pairing P).re).sub (((Complex.continuous_re.tendsto _).comp h).const_mul 2)).add_const (P.pairing P).re).sqrt
  rw [show ∀ x : ℝ, 1 * x - 2 * x + x = 0 by intro; ring, Real.sqrt_zero] at s
  refine tendsto_iff_norm_sub_tendsto_zero.2 (s.congr fun i => ?_)
  have q := (d i).bundle_push_line m p
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq (𝕜 := ℂ), norm_cls_sq p, norm_cls_sq q, inner_cls q p, (d i).pairing m p m p]; simp

theorem tendsto_cls_push (h : Tendsto (φ · (P line)) l (𝓝 (P line))) : Tendsto (fun i => (P.push (φ i)).cls) l (𝓝 P.cls) := by
  obtain ⟨g, S, o, o'⟩ := exists_indep (P line) (P line)
  refine tendsto_cls_of_pairing d t m p ((tendsto_iff_ultrafilter ..).2 fun 𝒰 le => ((steady_const p _).push d (t.mono_left le) fun _ => m).tendsto_pairing
    (steady_const p _) ⟨p, (one_mul _).le⟩ ⟨p, le_rfl⟩ (fun i => ⟨S, ?_, o'⟩) ⟨S, o, o'⟩ fun u C e => ?_)
  · exact o.imp fun T h => ⟨h.1, h.2.1, fun g e => by rw [push_apply _ m, ← (d i).map_perm g m, h.2.2 g e]⟩
  · refine (bdl_and_height_le_of_tendsto ((combFormula k u).tendsto (A := fun i => ![P.push (φ i) line, perm g (P line)]) (B := ![P line, perm g (P line)])
      (tendsto_const_nhds (f := (𝒰 : Filter I)) (x := ⊤)) (Fin.forall_fin_two.2 ⟨?_, tendsto_const_nhds⟩)) tendsto_const_nhds
      (e.frequently.mono fun i e => ⟨Formula.mem _ Bdl.top (Fin.forall_fin_two.2 ⟨(d i).bundle_push_line m p, (subbundle_perm_iff g).2 p⟩), e⟩)).2
    simpa [push_apply _ m] using h.mono_left le

end Point
end GaussianFoundations.Points
