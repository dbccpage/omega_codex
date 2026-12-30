import Gln.GaussianModel.RationalPoints.Height.HilbertSpace
import Gln.GaussianModel.RationalPoints.Height.TightExactPoints

noncomputable section
namespace GaussianFoundations.Points.Point
open Filter Topology
variable {k : Type} [Field k] [Ground k] {L L' : Lin} [World L] [World L'] [Module k L.M] [Scalars k L] [Module k L'.M] [Scalars k L']
  {σ : Type} [Fintype σ] {I J : Type*} {l : Filter I} {P Q : Point k L} {K : Class L} {φ : PHom K L'} [φ.KeepsScalars k] {r : ℝ}

def blur (P : Point k L) : ℝ := P.naive - ‖P.cls‖ ^ 2

structure Sharp (P : Point k L) : Prop where
  isBundleLine : Bdl (P line)
  blur : P.blur = 0

structure SharpSeq (l : Filter I) (P : I → Point k L) : Prop where
  isBundleLineSequence (i) : Bdl (P i line)
  bounded : ∃ B, ∀ᶠ i in l, (P i).naive ≤ B
  blur : Tendsto (fun i => (P i).blur) l (𝓝 0)

section
variable (p : Bdl (P line))
include p

theorem blur_eq : P.blur = P.slack + P.variance := by simp [blur, slack, variance_eq p]
theorem slack_le_blur : P.slack ≤ P.blur := by simp [blur_eq p, variance_nonneg p]
theorem variance_le_blur : P.variance ≤ P.blur := by simp [blur_eq p, slack_nonneg p]
theorem blur_nonneg : 0 ≤ P.blur := (slack_nonneg p).trans (slack_le_blur p)
theorem blur_copy (g) : (P.copy g).blur = P.blur := by simp only [blur, naive_copy p, cls_copy p]

theorem _root_.GaussianFoundations.Points.ScalesHeights.blur (d : ScalesHeights φ r) (m : K (P line)) : (P.push φ).blur = r * P.blur := by
  simp [Point.blur, norm_cls_sq p, norm_cls_sq (d.bundle_push_line m p), d.naive m p, d.pairing m p m p, mul_sub]

end

theorem bdl_comb_of_onDistinctSites {P : σ → Point k L} (h : ∀ j, Bdl (P j line)) (d : OnDistinctSites P) (a) : Bdl (comb a P line) := d.joint.comb_mem h a

theorem blur_comb {P : σ → Point k L} (h : ∀ j, Bdl (P j line)) (d : OnDistinctSites P) (a) :
    (comb a P).blur = (comb a P).slack + ∑ j, ‖(a j : ℂ)‖ ^ 2 * (P j).variance := by
  rw [blur, slack, canonical_comb_eq h d, cls_comb h d]; ring

namespace SharpSeq
variable {P Q : I → Point k L}

theorem of_norm {a : ℝ} (b : ∀ i, Bdl (P i line)) (n : Tendsto (fun i => ‖(P i).cls‖) l (𝓝 a)) (t : Tendsto (fun i => (P i).blur) l (𝓝 0)) : SharpSeq l P :=
  ⟨b, ⟨_, ((t.add (n.pow 2)).eventually_le_const (lt_add_one _)).mono fun _ => (sub_add_cancel ..).ge.trans⟩, t⟩

theorem tight (h : SharpSeq l P) : Tight l P := ⟨h.1, h.2, squeeze_zero (fun i => slack_nonneg (h.1 i)) (fun i => slack_le_blur (h.1 i)) h.3⟩

protected theorem variance (h : SharpSeq l P) : Tendsto (fun i => (P i).variance) l (𝓝 0) :=
  squeeze_zero (fun i => variance_nonneg (h.1 i)) (fun i => variance_le_blur (h.1 i)) h.3

theorem comp {l' : Filter J} (h : SharpSeq l P) {u : J → I} (t : Tendsto u l' l) : SharpSeq l' fun j => P (u j) :=
  ⟨fun _ => h.1 _, h.2.imp fun _ => t.eventually, h.3.comp t⟩

protected theorem copy (h : SharpSeq l P) (g : I → Equiv.Perm Site) : SharpSeq l fun i => (P i).copy (g i) :=
  ⟨fun i => bundle_copy_line (h.1 i) _, by simpa only [naive_copy (h.1 _)] using h.2, by simpa only [blur_copy (h.1 _)] using h.3⟩

protected theorem push (h : SharpSeq l P) {K : I → Class L} {φ : ∀ i, PHom (K i) L'} [∀ i, (φ i).KeepsScalars k] {c : I → ℝ}
    (d : ∀ i, ScalesHeights (φ i) (c i)) (t : Tendsto c l (𝓝 r)) (m : ∀ i, K i (P i line)) : SharpSeq l fun i => (P i).push (φ i) := by
  obtain ⟨B, b⟩ := h.2
  refine ⟨fun i => (d i).bundle_push_line (m i) (h.1 i), ⟨(|r| + 1) * B, ?_⟩, by simpa [(d _).blur (h.1 _) (m _)] using t.mul h.3⟩
  filter_upwards [b, t.eventually_le_const ((le_abs_self r).trans_lt (lt_add_one _))] with i p q
  exact ((d i).naive (m i) (h.1 i)).trans_le (mul_le_mul q p (naive_nonneg (h.1 i)) (by positivity))

protected theorem comb {P : I → σ → Point k L} (h : ∀ j, SharpSeq l (P · j)) (d : ∀ i, OnDistinctSites (P i)) (a) : SharpSeq l fun i => comb a (P i) :=
  have t := Tight.comb (fun j => (h j).tight) d a
  ⟨t.1, t.2, by simpa [blur_comb (fun j => (h j).1 _) (d _)] using t.3.add (tendsto_finsetSum .univ fun j _ => (h j).variance.const_mul (‖(a j : ℂ)‖ ^ 2))⟩

end SharpSeq

theorem Sharp.seq (h : P.Sharp) (l : Filter I) : SharpSeq l fun _ => P := ⟨fun _ => h.1, ⟨_, .of_forall fun _ => le_rfl⟩, h.2 ▸ tendsto_const_nhds⟩
theorem SharpSeq.sharp [l.NeBot] (h : SharpSeq l fun _ => P) : P.Sharp := ⟨h.1 (nonempty_of_neBot l).some, tendsto_const_nhds_iff.1 h.3⟩

theorem sharp_of_neutral (h : Neutral (P line)) : P.Sharp := ⟨h.1, by simp [blur, naive, h.2, cls_of_neutral h]⟩

namespace Sharp

theorem naive_eq (h : P.Sharp) : P.naive = ‖P.cls‖ ^ 2 := sub_eq_zero.1 h.2
theorem slack_eq (h : P.Sharp) : P.slack = 0 := ((slack_le_blur h.1).trans_eq h.2).antisymm (slack_nonneg h.1)
theorem variance_eq (h : P.Sharp) : P.variance = 0 := ((variance_le_blur h.1).trans_eq h.2).antisymm (variance_nonneg h.1)
theorem canonical_eq (h : P.Sharp) : P.canonical = ‖P.cls‖ ^ 2 := (sub_eq_zero.1 h.slack_eq).symm.trans h.naive_eq
theorem exact (h : P.Sharp) : P.toL.Exact := exact_of_slack h.1 h.slack_eq
protected theorem copy (h : P.Sharp) (g) : (P.copy g).Sharp := ⟨bundle_copy_line h.1 g, (blur_copy h.1 g).trans h.2⟩

protected theorem push (h : P.Sharp) (d : ScalesHeights φ r) (m : K (P line)) : (P.push φ).Sharp := ⟨d.bundle_push_line m h.1, by simp [d.blur h.1 m, h.2]⟩

protected theorem comb {P : σ → Point k L} (h : ∀ j, (P j).Sharp) (d : OnDistinctSites P) (a) : (comb a P).Sharp :=
  (SharpSeq.comb (fun j => (h j).seq (⊤ : Filter Unit)) (fun _ => d) a).sharp

protected theorem smul (h : P.Sharp) (a : GaussianInt) : (a • P).Sharp := comb_unit P a ▸ Sharp.comb (fun _ => h) Subsingleton.pairwise _

protected theorem add (p : P.Sharp) (q : Q.Sharp) (i : Indep (P line) (Q line)) : (P + Q).Sharp := by
  simpa [(joint_of_indep i).comb_pair] using Sharp.comb (by simp [p, q]) (on_distinct_sites_pair.2 i) ![1, 1]

variable {P : σ → Point k L} (h : ∀ j, (P j).Sharp)
include h

theorem exact_pi (d : OnDistinctSites P) : (pi P).Exact := Point.exact_pi (fun j => (h j).1) d fun j => (h j).slack_eq

theorem degree_eq (N) : degree P N = (∑ j, ∑ l, N j l * (P j).pairing (P l)).re := by simp [Point.degree_eq, (h _).variance_eq]

end Sharp
end GaussianFoundations.Points.Point
