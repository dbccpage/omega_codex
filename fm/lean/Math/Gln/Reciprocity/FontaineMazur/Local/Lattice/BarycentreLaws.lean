import Gln.Reciprocity.FontaineMazur.Local.Lattice.NormalisedBarycentre
import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.Shear

noncomputable section

open Real Finset CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Registers
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Lattice

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {V A B : Type} [Fintype V] [Finite A] [Nonempty A] [Finite B] [Nonempty B]
  {d : V → Λ} (h : Depth.Apart univ d) {z z' : V → G.points.Point A} {e : ℝ}

theorem sum_share (pos : 0 < totalSize d) : ∑ k, share d k = 1 := by simp only [share, ← sum_div]; exact div_self pos.ne'

theorem sum_share_le_one : ∑ k, share d k ≤ 1 := by simp only [share, ← sum_div]; exact div_self_le_one _

theorem htLE_whole : HtLE (G.points.whole A).filt 0 := htLE_point _

theorem htLE_neg : HtLE (G.points.neg A).filt 0 := htLE_point _

theorem htLE_zero : HtLE (0 : G.points.Point A).filt 0 := by
  have : HtLE (G.points.whole A ∔ G.points.neg A).filt (0 + 0) := htLE_whole.coneAdd htLE_neg
  rwa [G.points.whole_coneAdd_neg, add_zero] at this

theorem htLE_info {α : Type} (f : A → α) : HtLE (G.points.info f).filt 0 := by
  by_cases u : IsUniform f
  · obtain ⟨n, e, -, -, eq⟩ := G.points.exists_info_eq u
    have : HtLE (Point.sum (G.points.whole (Set.range f)) (0 : G.points.Point (Fin (n + 1)))).filt 0 := by
      simpa [Point.filt_sum] using (tensorAt G _).htLE_sum (htLE_whole (A := Set.range f)) (htLE_zero (A := Fin (n + 1)))
    rw [eq]; exact this.filt (G.perm _)
  · rw [G.points.info_of_not_isUniform u]; exact htLE_zero

theorem noise_htLE_infoSubWhole {α : Type} (f : A → α) : HtLE (G.points.noise f).filt 0 :=
  ((htLE_info f).coneAdd htLE_neg).mono (by simp)

theorem htLE_datum {x : G.points.Point A} (hx : HtLE x.filt 0) (s : ℕ) : ∀ kind, HtLE (datum G.points s kind x).filt 0
  | true => (hx.smul s).mono (by simp)
  | false => (((hx.coneAdd htLE_whole).smul s).coneAdd htLE_neg).mono (by simp)

section
include h

theorem totalSize_nonneg : 0 ≤ totalSize d := sum_nonneg fun k m => size_nonneg (h.nonneg k m)

theorem share_nonneg (k : V) : 0 ≤ share d k := div_nonneg (size_nonneg (h.nonneg k (mem_univ k))) (totalSize_nonneg h)

theorem sum_share_mul_le {f : V → ℝ} (pos : 0 ≤ e) (le : ∀ k, f k ≤ e) : ∑ k, share d k * f k ≤ e :=
  (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (le k) (share_nonneg h k)).trans
    (by rw [← sum_mul]; exact mul_le_of_le_one_left pos sum_share_le_one)

theorem inv_mul_sum (f : V → ℝ) : ((totalSize d)⁻¹.toNNReal : ℝ) * ∑ k, size (d k) * f k = ∑ k, share d k * f k := by
  rw [coe_toNNReal _ (inv_nonneg.2 (totalSize_nonneg h)), mul_sum]
  exact sum_congr rfl fun _ _ => by rw [share]; ring

end

theorem dist_bary_le (pos : 0 ≤ e) (le : ∀ k, dist (z k) (z' k) ≤ e) : dist (bary h z) (bary h z') ≤ e := by
  have : dist (Point.gradient h z) (Point.gradient h z') ≤ ∑ k, size (d k) * dist (z k) (z' k) := dist_barycentre_le h _ _
  refine le_trans ?_ (sum_share_mul_le h pos le)
  rw [← inv_mul_sum h, bary, bary, EuclideanCone.dist_smul_smul]
  gcongr

theorem bary_zero : bary h (fun _ => (0 : G.points.Point A)) = 0 := by
  have : Point.gradient h (fun _ => (0 : G.points.Point A)) = 0 := Subtype.ext (barycentre_zero h)
  simp [bary, this]

theorem relabel_bary (w : A ≃ B) (z : V → G.points.Point A) : G.points.relabel w (bary h z) = bary h fun k => G.points.relabel w (z k) := by
  rw [bary, G.points.relabel_smul, bary]
  congr 1
  exact Subtype.ext (Ground.perm_barycentre h _ _)

theorem sum_bary (z : V → G.points.Point A) (z' : V → G.points.Point B) :
    G.points.sum (bary h z) (bary h z') = bary h fun k => G.points.sum (z k) (z' k) := by
  rw [bary, bary, ← G.points.smul_sum, bary]
  congr 1
  exact (Point.gradient_sum h z z').symm

theorem le_inner_bary (pos : 0 < totalSize d) {u : G.points.Point A} (hu : HtLE u.filt 0) (le : ∀ k, d k ≠ 0 → e ≤ ⟪u, z k⟫) :
    e ≤ ⟪u, bary h z⟫ := by
  have : ∑ k, size (d k) * ⟪u, z k⟫ ≤ ⟪u, Point.gradient h z⟫ + 0 := sum_inner_le_inner_barycentre h _ hu
  rw [add_zero] at this
  rw [bary, EuclideanCone.inner_smul_right]
  grw [← this, inv_mul_sum h, ← one_mul e, ← sum_share pos, sum_mul]
  refine sum_le_sum fun k _ => ?_
  by_cases zero : d k = 0
  · simp [share, zero]
  · exact mul_le_mul_of_nonneg_left (le k zero) (share_nonneg h k)

theorem abs_mass_bary_le (pos : 0 < totalSize d) {m : ℝ} (le : ∀ k, |G.points.mass (z k) + m| ≤ e) : |G.points.mass (bary h z) + m| ≤ e := by
  have a := le_inner_bary h (z := z) (e := -e - m) pos htLE_whole fun k _ => by rw [G.points.whole_inner]; linarith [abs_le.1 (le k)]
  have b := le_inner_bary h (z := z) (e := -e + m) pos htLE_neg fun k _ => by rw [G.points.neg_inner]; linarith [abs_le.1 (le k)]
  rw [G.points.whole_inner] at a
  rw [G.points.neg_inner] at b
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem htLE_filt_barycentre (pos : 0 < totalSize d) (he : 0 ≤ e) (le : ∀ k, ‖z k‖ ^ 2 ≤ e) : HtLE (bary h z).filt (totalSize d * e) := by
  have k : HtLE (Point.gradient h z).filt ((∑ k, size (d k) * ‖z k‖) ^ 2 / 4) := htLE_barycentre h _
  have each k := size_nonneg (h.nonneg k (mem_univ k))
  have : (∑ k, size (d k) * ‖z k‖) ^ 2 ≤ (totalSize d * √e) ^ 2 := by
    rw [totalSize, sum_mul]
    exact pow_le_pow_left₀ (sum_nonneg fun k _ => mul_nonneg (each k) (EuclideanCone.norm_nonneg _))
      (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le (le k)) (each k)) 2
  refine (k.smul _).mono ?_
  rw [mul_pow, sq_sqrt he] at this
  rw [coe_toNNReal _ (inv_nonneg.2 pos.le), inv_mul_le_iff₀ pos]
  nlinarith [mul_nonneg (sq_nonneg (totalSize d)) he]

theorem shearDist_bary_le {B : Type} [AddCommGroup B] [Finite B] {θ : A → B} {z' : V → G.points.Point B} (pos : 0 ≤ e)
    (le : ∀ k, G.points.shearDist θ (z k) (z' k) ≤ e) : G.points.shearDist θ (bary h z) (bary h z') ≤ e := by
  rw [Points.shearDist_eq, sum_bary, relabel_bary]; exact dist_bary_le h pos le

variable (P : Points) (s : ℕ) (kind : Bool) (x y : P.Point A)

theorem dist_datum : dist (datum P s kind x) (datum P s kind y) = s * dist x y := by
  cases kind <;> simp [datum, P.dist_coneAdd_neg, P.dist_coneAdd_whole, EuclideanCone.dist_smul_smul]

theorem shearDist_datum {B : Type} [AddCommGroup B] [Finite B] (θ : A → B) (y : P.Point B) :
    P.shearDist θ (datum P s kind x) (datum P s kind y) = s * P.shearDist θ x y := by
  cases kind <;> simp [datum]

theorem inner_datum (f g : A → ℕ) : ⟪datum P s true (P.noise f), datum P s false (P.noise g)⟫ =
    s ^ 2 * ⟪P.noise f, P.info g⟫ - P.mass (datum P s true (P.noise f)) := by
  simp only [datum, P.noise_infoSubWhole_coneAdd_whole, P.inner_coneAdd_neg]
  rw [EuclideanCone.inner_smul_right, EuclideanCone.inner_smul_left]; push_cast; ring

theorem norm_datum_sq_le (pos : 0 < s) (f : A → ℕ) : ‖datum P s kind (P.noise f)‖ ^ 2 ≤ (2 * s) ^ 2 * log (Nat.card A) := by
  have a := P.mass_info_eq_norm_sq f
  have each (c : ℝ≥0) : ‖c • P.info f ∔ P.neg A‖ ^ 2 = (c ^ 2 - 2 * c) * ‖P.info f‖ ^ 2 + log (Nat.card A) := by
    rw [← EuclideanCone.inner_self, P.inner_coneAdd_neg, P.coneAdd_neg_inner, P.mass_coneAdd, P.mass_smul, P.mass_neg, a,
      EuclideanCone.inner_self, EuclideanCone.norm_smul]
    ring
  have one : ‖P.noise f‖ ^ 2 = log (Nat.card A) - ‖P.info f‖ ^ 2 := by
    have := each 1
    rw [one_smul] at this
    rw [Points.noise, this]; push_cast; ring
  have le : (1 : ℝ) ≤ s := by exact_mod_cast pos
  have b := sq_nonneg ‖P.noise f‖
  have c := sq_nonneg ‖P.info f‖
  have le' : (1 : ℝ) ≤ s ^ 2 := by nlinarith
  cases kind
  · rw [datum, P.noise_infoSubWhole_coneAdd_whole, each]; push_cast; nlinarith
  · rw [datum, EuclideanCone.norm_smul, mul_pow]; push_cast; nlinarith

end FontaineMazurTheory.Local.Lattice
