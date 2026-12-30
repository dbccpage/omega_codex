import Gln.GaussianModel.RankTwo.MainComponent.Basic.Dimension
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.BalancedLattices
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.SampledSystems

noncomputable section
namespace RankTwoForms.Component.Surface
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Filter Topology MeasureTheory

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {𝓢 : Surface K P} {𝒰 : Ultrafilter I} {κ : I → ℝ} {N : Fam K P I}
  {Y Z J J' : I → K.Mod Unit} {m m' : Level} {a b c k k' s ε : ℝ}

theorem Sized.dim_twist (e : 𝓢.Sized 𝒰 κ N) (l : Y ≤ N.lat) (p : 0 ≤ s) (m : Level) (k) :
    𝓢.dim 𝒰 κ N (fun i => twist s (Y i)) (m + s) (k + s) = 𝓢.dim 𝒰 κ N Y m k := by
  refine (e.dim_le ((e.has_largest m k).twist p) ((e.lengthLe_dim l m k).twist s)).antisymm ?_
  obtain ⟨J, j, h, n, -⟩ := e.exists_dim (Y := fun i => twist s (Y i)) (fun i => (twist_le _ p).trans (l i)) (m + s) (k + s)
  have := h.twist_of_le (s := -s) fun i => (le_twist_iff.1 (j i)).trans (l i)
  exact e.dim_le (this.mono e.toEven le_rfl (fun _ => by simp) (by simp)) (by simpa [twist_twist, twist_zero] using n.twist (-s))

theorem Rect.has_const [Maximum 𝓢 𝒰] (h : 𝓢.Rect 𝒰 N.familySample a b) (y : 𝓢.Has 𝒰 N Y s k) : 𝓢.Has 𝒰 N Y s s := by
  rcases le_total s 0 with p | p
  · exact ⟨y.le, y.points, gaussShare_of_nonpos y.le p⟩
  · exact .of_le_zero h.toEven y.le y.points.le (by simpa [y.points] using Maximum.gaussShare_le (m := s) h y.le fun _ => p)

namespace Flat
variable (h : 𝓢.Flat 𝒰 N.familySample κ a b)
include h

theorem le_length (p : 0 ≤ m) (l : J ≤ N.lat) (n : 𝓢.LengthLe 𝒰 κ N N.lat J c) : a * b * ((∫ Λ, m Λ) - 𝓢.share 𝒰 N J m) ≤ c := by
  obtain ⟨s, q, o, -⟩ := exists_bound m 0
  rw [← h.share_lat (𝒰 := 𝒰) p]
  refine le_of_forall_pos_le_add fun ε p => le_of_tendsto (((h.tendsto_share le_rfl m).sub (h.tendsto_share l m)).const_mul _) ?_
  filter_upwards [n _ (half_pos p), h.le_hull s q (ε / 2 / s) (by positivity)] with i ⟨w, n⟩ u
  have := h.fst_pos; have := h.snd_pos; have := h.unit_pos i; have := h.rank_pos i; have := N.lat_le_ball i
  have x := 𝓢.w.lengthDeficit_vanish_le (m := fun z => m (𝓢.plane z)) (a * b * κ i) (N.lat i) (N.kernel i) (le_refl s) fun _ => o _
  have y := 𝓢.w.lenHull_le (a * b * κ i) (vanish (N.lat i) (N.kernel i) fun z => m (𝓢.plane z)) (l i) w
  have r : 𝓢.w.share (N.kernel i) (N.source i) = 𝓢.w (N.familySample i).rank := (Samp.mean_rank_sampled ..).symm
  rw [show (N.familySample i).hullAt 𝓢.w s _ = 𝓢.w.hullAt s _ (N.lat i) (N.kernel i) from Samp.hullAt_sampled ..] at u
  rw [𝓢.w.deficitAt_eq .., N.span_lat, r, Weight.lengthDeficit] at x
  grw [y, n, ← u] at x
  rw [← sub_div, mul_div, div_le_iff₀ ‹_›]
  refine le_of_mul_le_mul_left ?_ (h.unit_pos i)
  field_simp at x ⊢; linarith

variable [Unbounded (𝒰 : Filter I)]

theorem exists_const (p : 0 < s) : ∃ J, 𝓢.Has 𝒰 N J s 0 ∧ 𝓢.LengthLe 𝒰 κ N N.lat J (a * b * s) := by
  refine (h.scaled.exists_has le_rfl fun Λ q ε o => (h.hull_le s p Λ q (ε / s) (by positivity)).mono fun i u => ?_).imp fun _ h => ⟨h.2.1, h.2.2.1⟩
  rw [show (N.familySample i).hullAt 𝓢.w s _ = 𝓢.w.hullAt s _ (N.lat i) (N.kernel i) from Samp.hullAt_sampled .., Weight.hullAt, div_le_iff₀ p] at u
  exact (lenHull_cond_points le_rfl _).trans_le (u.trans_eq (by field_simp))

variable [Maximum 𝓢 𝒰]

theorem sized : 𝓢.Sized 𝒰 κ N := ⟨h.scaled, ‹_›, fun _ p => (h.exists_const p).imp fun _ j => ⟨_, h.has_const j.1, j.2⟩⟩

theorem dim_add_le (l : Y ≤ N.lat) (p : 0 ≤ m) (k) : 𝓢.dim 𝒰 κ N Y m k + a * b * ((∫ Λ, m Λ) - 𝓢.share 𝒰 N Y m) ≤ 𝓢.dim 𝒰 κ N N.lat m k := by
  have e := h.sized
  have j := e.has_largest m k
  rw [← le_sub_iff_add_le', ← j.share_sup h.toEven l]
  refine h.le_length p (sup_le l j.le) <| .of_tendsto h.scaled (fun i => (e.within_largest m k i).trans_le le_sup_right) <|
    ((e.tendsto_dim le_rfl m k).sub (e.tendsto_dim l m k)).congr fun i => ?_
  rw [← len_add le_sup_right (sup_le (l i) (j.le i)) (e.within_largest m k i), len_sup, ← sub_div, Pi.sup_apply, add_sub_cancel_right]

theorem le_dim_lat (p : 0 ≤ m) (k) : a * b * ∫ Λ, m Λ ≤ 𝓢.dim 𝒰 κ N N.lat m k := by
  simpa [(h.sized.has_largest m k).points] using h.le_length p (h.sized.largest_le m k) (h.sized.lengthLe_dim le_rfl m k)

theorem dim_const (p : 0 ≤ s) (o : k ≤ s) : 𝓢.dim 𝒰 κ N N.lat s k = a * b * s := by
  refine le_antisymm ?_ (by simpa using h.le_dim_lat (m := s) (fun _ => p) k)
  obtain rfl | p := p.eq_or_lt
  · rw [h.scaled.dim_eq_zero (m := (0 : ℝ)) ((has_zero le_rfl).mono h.toEven le_rfl (fun _ => le_rfl) o), mul_zero]
  · obtain ⟨J, j, n⟩ := h.exists_const p
    exact h.scaled.dim_le ((h.has_const j).mono h.toEven le_rfl le_rfl o) n

theorem dim_le_share (l : Y ≤ N.lat) (p : 0 ≤ s) (o : k ≤ s) : 𝓢.dim 𝒰 κ N Y s k ≤ a * b * 𝓢.share 𝒰 N Y s := by
  have := h.dim_add_le (m := s) l (fun _ => p) k
  simp [h.dim_const p o] at this; linarith

theorem dim_le_const (l : Y ≤ N.lat) (p : 0 ≤ s) (u : m ≤ s) (o : k ≤ s) : 𝓢.dim 𝒰 κ N Y m k ≤ a * b * s :=
  (h.sized.dim_mono l le_rfl u le_rfl).trans (h.dim_const p o).le

theorem lengthLe_twist (p : 0 ≤ s) (y : 𝓢.Has 𝒰 N Y s k') (j : 𝓢.IsLargest 𝒰 κ N J m k) : 𝓢.LengthLe 𝒰 κ N Y ((fun i => twist s (N.lat i)) ⊔ J) 0 := by
  have e := h.sized
  obtain ⟨t, q, u, v⟩ := exists_bound m k
  have z := e.has_largest (t + s : ℝ) (t + s)
  have w := e.within_largest (t + s : ℝ) (t + s)
  have x : 𝓢.Has 𝒰 N (fun i => twist s (N.lat i)) s s := has_twist_lat p (fun _ => le_rfl) le_rfl
  have x' := x.sup h.toEven (z.mono h.toEven le_rfl (fun _ => by simp [q.le]) (by linarith))
  have y' := (h.has_const y).sup h.toEven x'
  have t₁ := e.tendsto_dim le_rfl (t + s : ℝ) (t + s)
  have t₂ := e.tendsto_dim x.le (t + s : ℝ) (t + s)
  rw [h.dim_const (by positivity) le_rfl] at t₁
  rw [show 𝓢.dim 𝒰 κ N _ (t + s : ℝ) _ = _ from e.dim_twist le_rfl p t t, h.dim_const q.le le_rfl] at t₂
  obtain ⟨c, -, t₃⟩ := ((e.lengthLe_dim le_rfl (t + s : ℝ) (t + s)).mono le_rfl
    (le_sup_of_le_right (a := Y) (le_sup_right (a := fun i => twist s (N.lat i))))).exists_tendsto h.scaled
  have n := e.dim_le y' (.of_tendsto h.scaled (fun i => (w i).trans_le (le_sup_of_le_right le_sup_right)) t₃)
  rw [h.dim_const p le_rfl] at n
  have g := j.ge (z.mono h.toEven le_rfl (fun Λ => (u Λ).trans (by simpa)) (by linarith))
  generalize e.largest (t + s : ℝ) (t + s) = Z at *
  have : 𝓢.LengthLe 𝒰 κ N Y ((fun i => twist s (N.lat i)) ⊔ Z) _ := .of_tendsto h.scaled (fun i => (y.le i).trans_within ((w i).trans_le le_sup_right)) <|
    ((t₁.sub t₂).sub t₃).congr fun i => by
      have a := len_add le_sup_right (x'.le i) (w i)
      have b := len_add le_sup_right (y'.le i) ((w i).trans_le le_sup_right)
      simp only [Pi.sup_apply, len_sup] at a b ⊢; rw [← a, ← b]; ring
  exact (this.trans ((LengthLe.of_le h.scaled le_sup_left).sup (g.mono le_rfl le_sup_right))).weaken h.scaled (by linarith)

theorem dim_add_const (p : 0 ≤ m) (q : 0 ≤ k) (o : 0 ≤ s) : 𝓢.dim 𝒰 κ N N.lat (m + s) (k + s) = 𝓢.dim 𝒰 κ N N.lat m k + a * b * s := by
  have e := h.sized
  have x : 𝓢.Has 𝒰 N (fun i => twist s (N.lat i)) s s := has_twist_lat o (fun _ => le_rfl) le_rfl
  have j := e.isLargest (m + s) (k + s)
  have u := e.dim_le_add_length (sup_le x.le j.le) (h.lengthLe_twist o (e.has_largest s s) j) (m + s) (k + s)
  have v := e.dim_le_add_length (e.largest_le s s) ((e.isLargest s s).ge x) (m + s) (k + s)
  rw [e.dim_sup_has x.le j.toHas] at u
  rw [e.dim_twist le_rfl o, e.dim_largest (fun Λ => by simpa using p Λ) (by simpa), h.dim_const o le_rfl] at u v
  linarith

end Flat

theorem IsFrame.sized [Unbounded (𝒰 : Filter I)] [Maximum 𝓢 𝒰] (h : 𝓢.IsFrame 𝒰 N.familySample κ a b) : 𝓢.Sized 𝒰 κ N := h.flat.sized

end RankTwoForms.Component.Surface
