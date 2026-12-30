import Gln.GaussianModel.RationalPoints.SharpPoints.Slopes
import Gln.GaussianModel.RationalPoints.SharpPoints.DiagonalSequences
import Gln.GaussianModel.RationalPoints.SharpPoints.HeightSemicontinuity

noncomputable section
namespace GaussianFoundations.Points.Point
open Filter Topology Limit
variable {k : Type} [Field k] [Ground k] {L L' : Lin} [World L] [World L'] [Module k L.M] [Scalars k L] [Module k L'.M] [Scalars k L']
  {ι σ : Type} [Finite ι] [Fintype σ] {I : Type*} {l : Filter I} {a b : ℝ}

theorem SharpSeq.stable_pi {P : I → σ → Point k L} (h : ∀ j, SharpSeq l (P · j)) (d : ∀ i, OnDistinctSites (P i)) (E : (σ → M k) → Submodule k (ι → k)) :
    ∃ w > 0, ∀ ε > 0, ∀ᶠ i in l, Stable w ε (pi (P i) E) := by
  by_cases b : Subbundle E
  · obtain ⟨w, p, s, t⟩ := ((eventually_gt_atTop 0).and ((tame h d (.sub b)).and (tame h d (.quot b)))).exists
    refine ⟨w, p, fun ε e => ((s.2.add t.1).eventually_le_const (u := ε) (by simpa)).mono fun i le V v => ?_⟩
    have x := ((d i).joint.pi_in fun j => (h j).1 i).mem E
    have le : h1 ⊥ (pi (P i) E) w + h0 (pi (P i) E) ⊤ (-w) ≤ ε := by simpa using le
    rw [dist_eq_rk]
    linarith [ht_sup_add_inf v x, le_h1 (isSubbundlePair_bot x) (Bdl.inf v x) bot_le inf_le_right w, le_h0 (isSubbundlePair_top x) (Bdl.sup v x) le_sup_right le_top (-w)]
  · exact ⟨1, one_pos, fun ε e => .of_forall fun i V v => by have := ht_nonneg v; rw [LPoint.junk _ b, ht_bot]; positivity⟩

theorem SharpSeq.stable {P : I → Point k L} (h : SharpSeq l P) (E : M k → Submodule k (ι → k)) : ∃ w > 0, ∀ ε > 0, ∀ᶠ i in l, Stable w ε (P i E) := by
  have d i : OnDistinctSites fun _ : Unit => P i := Subsingleton.pairwise
  by_cases b : Subbundle E
  · simpa only [(d _).joint.pi_apply () b] using stable_pi (fun _ => h) d fun p => E (p ())
  · simpa [Point.junk _ (mt isBundle_iff.1 b)] using stable_pi (ι := ι) (fun _ => h) d fun _ => ⊥

structure Regular (l : Filter I) (P : I → Point k L) (a : ℝ) : Prop extends Steady l P a where
  bounded : ∃ B, ∀ᶠ i in l, (P i).naive ≤ B
  limitHeightLowerBound₂ (r : ℕ) : LimitHeightLowerBound l (fun i => P i fun p => line (2 ^ r • p)) (a * 4 ^ r * 2)

theorem le_canonical {P : Point k L} (p : Bdl (P line)) (h : ∀ r : ℕ, a * 4 ^ r * 2 ≤ ht (P fun p => line (2 ^ r • p))) : a ≤ P.canonical :=
  ge_of_tendsto' (tendsto_tate p) fun r => (le_div_iff₀ (by positivity)).2 ((le_div_iff₀ two_pos).2 (h r))

theorem regular_const {P : Point k L} (p : Bdl (P line)) (l : Filter I) : Regular l (fun _ => P) P.canonical :=
  ⟨steady_const p l, ⟨_, .of_forall fun _ => le_rfl⟩, fun r => (firm_const_height _).mono ((le_div_iff₀ two_pos).1 ((le_div_iff₀ (by positivity)).1 (canonical_le_tate p r)))⟩

theorem SharpSeq.regular {P : I → Point k L} (h : SharpSeq l P) (t : Tendsto (fun i => (P i).naive) l (𝓝 a)) : Regular l P a := by
  refine ⟨h.steady t, h.2, fun r => (h.stable _).elim fun w s => firm_of_tendsto_height_of_stable ?_ s.1 s.2⟩
  have c := (h.steady t).2
  have := c.squeeze (by simpa using c.add (h.tight.3.const_mul 2)) (fun i => canonical_le_tate (h.1 i) r) fun i => tate_le (h.1 i) r
  exact ((this.mul_const (4 ^ r)).mul_const 2).congr fun i => by unfold tateHeightQuotient; field_simp

variable {Λ : Power L L'} [Λ.emb.KeepsScalars k] {P Q : ℕ → Point k L} {P' Q' : Point k L'}

theorem Regular.le_lim (h : Regular (hyperfilter ℕ) P a) (t : Λ.To (P · line) (P' line)) : Bdl (P' line) ∧ a ≤ P'.canonical := by
  have := Λ.keepsScalars (k := k)
  obtain ⟨B, b⟩ := h.bounded
  have p := (t.ht_le (C := B * 2) (b.mono fun n b => ⟨h.isBundleLineIndex n, by simpa [naive, div_le_iff₀] using b⟩)).1
  exact ⟨p, le_canonical p fun r => (h.limitHeightLowerBound₂ r).le_ht (to_apply t _) (mem p _)⟩

theorem Regular.tendsto_pairing (p : Regular (hyperfilter ℕ) P a) (q : Regular (hyperfilter ℕ) Q b) (s : Λ.To (P · line) (P' line))
    (t : Λ.To (Q · line) (Q' line)) : Tendsto (fun n => (P n).pairing (Q n)) (hyperfilter ℕ) (𝓝 (P'.pairing Q')) := by
  have := Λ.keepsScalars (k := k)
  obtain ⟨S, cS, o⟩ := exists_on_family (P · line); obtain ⟨T, cT, o'⟩ := exists_on_family (Q · line)
  obtain ⟨g, d⟩ := Site.exists_disjoint cT cS
  refine p.1.tendsto_pairing q.1 (p.le_lim s) (q.le_lim t) (fun n => On.indep (o n) (On.image (o' n) g) d)
    (On.indep (Λ.on_of_to s o) (On.image (Λ.on_of_to t o') g) d) fun u C e => ?_
  exact ((Formula.to_eval _ (A := fun n => ![P n line, perm g (Q n line)]) (B := ![P' line, perm g (Q' line)])
    Λ.to_top (Fin.forall_fin_two.2 ⟨s, Λ.to_perm g t⟩)).ht_le
    (e.mono fun n e => ⟨Formula.mem _ Bdl.top (Fin.forall_fin_two.2 ⟨p.isBundleLineIndex n, (subbundle_perm_iff g).2 (q.isBundleLineIndex n)⟩), by simpa using e⟩)).2

namespace SharpSeq

variable (Λ) in
theorem exists_to (h : SharpSeq (hyperfilter ℕ) P) : ∃ P' : Point k L', Λ.To (P · line) (P' line) := by
  have := Λ.keepsScalars (k := k)
  obtain ⟨B, b⟩ := h.2
  obtain ⟨_, t, -⟩ := Λ.exists_lim_of_ht (b.mono fun n b => ⟨h.1 n, (div_le_iff₀ two_pos).1 b⟩)
  obtain ⟨P', rfl⟩ := Point.exists_to t
  exact ⟨P', t⟩

theorem best_pi {P : ℕ → σ → Point k L} {P' : σ → Point k L'} (h : ∀ j, SharpSeq (hyperfilter ℕ) (P · j)) (d : ∀ n, OnDistinctSites (P n))
    (t : ∀ j, Λ.To (P · j line) (P' j line)) (E : (σ → M k) → Submodule k (ι → k)) : Λ.Best (fun n => pi (P n) E) (pi P' E) :=
  have := Λ.keepsScalars (k := k); let ⟨w, p, s⟩ := stable_pi h d E
  (to_pi (fun n => (d n).joint) t E).best_of_stable (fun n => ((d n).joint.pi_in fun j => (h j).1 n).mem E) fun ε e => ⟨w, p.le, by simpa using s ε e⟩

variable (h : SharpSeq (hyperfilter ℕ) P) (t : Λ.To (P · line) (P' line))
include h t

theorem best (E : M k → Submodule k (ι → k)) : Λ.Best (P · E) (P' E) :=
  have := Λ.keepsScalars (k := k); let ⟨w, p, s⟩ := h.stable E
  (to_apply t E).best_of_stable (fun n => mem (h.1 n) E) fun ε e => ⟨w, p.le, by simpa using s ε e⟩

theorem tendsto_naive : Tendsto (fun n => (P n).naive) (hyperfilter ℕ) (𝓝 P'.naive) := by simpa [naive] using (h.best t line).tendsto_ht.div_const 2

theorem tendsto_pairing (h' : SharpSeq (hyperfilter ℕ) Q) (t' : Λ.To (Q · line) (Q' line)) :
    Tendsto (fun n => (P n).pairing (Q n)) (hyperfilter ℕ) (𝓝 (P'.pairing Q')) :=
  (h.regular (h.tendsto_naive t)).tendsto_pairing (h'.regular (h'.tendsto_naive t')) t t'

theorem sharp_lim : P'.Sharp :=
  have p := (h.best t line).finiteHeight_of_best
  ⟨p, tendsto_nhds_unique (by
    simpa only [Point.blur, norm_cls_sq p, norm_cls_sq (h.1 _), Function.comp_def] using
      (h.tendsto_naive t).sub ((Complex.continuous_re.tendsto _).comp (h.tendsto_pairing t h t))) h.3⟩

theorem tendsto_pairing_const {Q : Point k L} (q : Bdl (Q line)) :
    Tendsto (fun n => (P n).pairing Q) (hyperfilter ℕ) (𝓝 (P'.pairing (Q.hom Λ.emb.toHom))) :=
  (h.regular (h.tendsto_naive t)).tendsto_pairing (regular_const q _) t (by simpa using Λ.to_emb (Q line))

end SharpSeq
end GaussianFoundations.Points.Point
