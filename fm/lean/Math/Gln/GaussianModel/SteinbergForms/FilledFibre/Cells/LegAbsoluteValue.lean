import Gln.GaussianModel.SteinbergForms.Local.ChartDefs

noncomputable section
namespace SteinbergForms.Filling.Cells
open SteinbergRankThree SteinbergRankThree.Half Filter Set Topology Matrix SteinbergForms.Leaf SteinbergForms.Leaf.Roots SteinbergForms.Local
open SteinbergRankThree.Datum (ℓ)
variable [SteinbergRankThree.Datum] {n : ℕ} {S : Type} {R c ε : ℝ}

variable (n) in
abbrev LeafAmbientSpace := Fin n → Fin n → Roots ℂ_[ℓ]

def LeafAmbientSpace.mat (x : LeafAmbientSpace n) : Matrix (Fin n) (Fin n) Curve := .of fun i j => fn (x i j)

variable (n) in
def entries : Subalgebra Curve (LeafAmbientSpace n → Curve) := Algebra.adjoin _ (range fun (p : Fin n × Fin n) x => x.mat p.1 p.2)

theorem mat_mem (i j : Fin n) : (LeafAmbientSpace.mat · i j) ∈ entries n := Algebra.subset_adjoin ⟨(i, j), rfl⟩
theorem det_mem_entries : (fun x : LeafAmbientSpace n => x.mat.det) ∈ entries n := det_mem (entries n).toSubring mat_mem
theorem adjugate_mem_entries (i j) : (fun x : LeafAmbientSpace n => x.mat.adjugate i j) ∈ entries n := adjugate_mem (entries n).toSubring mat_mem i j

theorem form_mem_entries (j : ℕ) : (fun x : LeafAmbientSpace n => form x.mat.adjugate j) ∈ entries n := by
  have c (k : ℕ) := pow_mem (natCast_mem (entries n) j) k
  convert sum_mem fun (i : Fin n) (_ : i ∈ Finset.univ) => sum_mem fun (k : Fin n) (_ : k ∈ Finset.univ) =>
    mul_mem (mul_mem (c i) (adjugate_mem_entries i k)) (c k) using 1
  funext x; simp [form]

private def steady [PseudoMetricSpace S] (Y : Set S) : Subalgebra ℂ_[ℓ] (S → ℂ_[ℓ]) where
  carrier := {f | (∃ M > 0, ∀ s ∈ Y, ‖f s‖ ≤ M) ∧ ∀ ε > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ s ∈ Y, ∀ t ∈ Y, dist s t ≤ δ → ‖f s - f t‖ ≤ ε}
  algebraMap_mem' c := ⟨⟨‖c‖ + 1, by positivity, by simp⟩, fun ε p => by simp [p.le]⟩
  add_mem' := fun ⟨⟨M, p, a⟩, h⟩ ⟨⟨N, q, b⟩, k⟩ => ⟨⟨M + N, by positivity, fun s m => norm_add_le_of_le (a s m) (b s m)⟩, fun ε p => by
    filter_upwards [h ε p, k ε p] with δ h k s i t j d
    simpa [add_sub_add_comm] using add_le (h s i t j d) (k s i t j d)⟩
  mul_mem' {f g} := fun ⟨⟨M, p, a⟩, h⟩ ⟨⟨N, q, b⟩, k⟩ => ⟨⟨M * N, by positivity, fun s m => norm_mul_le_of_le (a s m) (b s m)⟩, fun ε o => by
    filter_upwards [h _ (div_pos o q), k _ (div_pos o p)] with δ h k s i t j d
    rw [show (f * g) s - (f * g) t = (f s - f t) * g s + (g s - g t) * f t by simp; ring]
    exact add_le (by grw [norm_mul, h s i t j d, b s i, div_mul_cancel₀ _ q.ne']) (by grw [norm_mul, k s i t j d, a t j, div_mul_cancel₀ _ p.ne'])⟩

variable {f : LeafAmbientSpace n → Curve} (m : f ∈ entries n) (l : R < 1) (p : 0 < c)
include m l p

private theorem exists_steady (e : 0 < ε) : ∃ g ∈ steady {s : LeafAmbientSpace n × Roots ℂ_[ℓ] | ‖s.1‖ ≤ R ∧ ‖s.2‖ ∈ Icc c R}, ∃ k : ℕ,
    ∀ x y, ‖x‖ ≤ R → ‖y‖ ∈ Icc c R → max (‖g (x, y)‖ / ‖y‖ ^ k) ε = max (y.leg (f x) : ℝ) ε := by
  set Y := {s : LeafAmbientSpace n × Roots ℂ_[ℓ] | ‖s.1‖ ≤ R ∧ ‖s.2‖ ∈ Icc c R}
  have F (x : LeafAmbientSpace n × Roots ℂ_[ℓ] → Roots ℂ_[ℓ]) (b : ∀ s ∈ Y, ‖x s‖ ≤ R) (d : ∀ s t, dist (x s) (x t) ≤ dist s t) : Family (steady Y) Y x := by
    refine ⟨⟨R, l, b⟩, fun a ε e => ⟨(x · a), ⟨⟨1, one_pos, by simp⟩, fun ε e => ?_⟩, by simp [e.le]⟩⟩
    obtain ⟨δ, o, H⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((tendsto_value ℂ_[ℓ] a).eventually_le_const e)
    filter_upwards [Ioo_mem_nhdsGT o] with η k s _ t _ i
    rw [← Roots.norm_sub_apply]; exact H (mem_closedBall_zero_iff.2 (by grw [← dist_eq_norm, d, i, k.2]))
  have M : (fun s => f s.1) ∈ families (steady Y) Y := by
    induction m using Algebra.adjoin_induction with
    | mem f m =>
      obtain ⟨⟨i, j⟩, rfl⟩ := m
      exact fn_mem (F (·.1 i j) (fun s m => by grw [norm_le_pi_norm, norm_le_pi_norm, m.1]) fun s t => by
        grw [dist_le_pi_dist, dist_le_pi_dist]; exact le_max_left ..)
    | algebraMap r => exact const_mem_families r
    | add _ _ _ _ a b => exact add_mem a b
    | mul _ _ _ _ a b => exact mul_mem a b
  obtain ⟨g, i, d, -, k, H⟩ := (F (·.2) (fun _ m => m.2.2) fun _ _ => le_max_right ..).approx p (fun _ m => m.2.1) M (Real.toNNReal_pos.2 e)
  refine ⟨g, i, k, fun x y a b => ?_⟩
  obtain ⟨D, H⟩ := H (x, y) ⟨a, b⟩
  have := H.trans_lt (mul_lt_of_lt_one_left (lt_max_of_lt_left (Real.toNNReal_pos.2 e)) (blur_lt_one (norm_pos_iff.1 (p.trans_le b.1))))
  simp only [toC_self, ← NNReal.coe_lt_coe, NNReal.coe_max, Real.coe_toNNReal _ e.le, ← nnnorm_sharp, coe_nnnorm] at this D ⊢
  rw [← D, ← norm_div]
  generalize g (x, y) / d (x, y) = u at this ⊢; generalize y.sharp (f x) = v at this ⊢
  obtain k | k := lt_max_iff.1 this
  exacts [max_of_near k.le, by rw [norm_eq_of_near k]]

theorem leg_bdd : ∀ᶠ B in atTop, ∀ x y, ‖x‖ ≤ R → ‖y‖ ∈ Icc c R → (leg y (f x) : ℝ) ≤ B := by
  obtain ⟨g, ⟨⟨M, o, b⟩, -⟩, k, H⟩ := exists_steady m l p one_pos
  filter_upwards [eventually_ge_atTop (max (M / c ^ k) 1)] with B a x y i j
  refine (le_max_left _ 1).trans ?_
  grw [← H x y i j, b (x, y) ⟨i, j⟩, ← j.1, a]

theorem leg_near (e : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ x y x' y', ‖x‖ ≤ R → ‖y‖ ∈ Icc c R → ‖x' - x‖ ≤ δ → ‖y' - y‖ ≤ δ →
    max (leg y' (f x') : ℝ) ε = max (leg y (f x) : ℝ) ε := by
  obtain ⟨g, ⟨-, b⟩, k, H⟩ := exists_steady m l p e
  filter_upwards [b (ε * c ^ k) (by positivity), Ioo_mem_nhdsGT p] with δ b o x y x' y' i j u v
  have E := norm_eq_of_near (v.trans_lt (o.2.trans_le j.1))
  have i' : ‖x'‖ ≤ R := by simpa using add_le (u.trans (o.2.le.trans (j.1.trans j.2))) i
  have := b (x', y') ⟨i', E ▸ j⟩ (x, y) ⟨i, j⟩ (max_le (by rwa [dist_eq_norm]) (by rwa [dist_eq_norm]))
  have q := pow_pos (p.trans_le j.1) k
  replace this := congr($(max_of_near (ε := ε * ‖y‖ ^ k) (this.trans (by grw [j.1]))) / ‖y‖ ^ k)
  rwa [← max_div_div_right q.le, ← max_div_div_right q.le, mul_div_cancel_right₀ _ q.ne', H x y i j, ← E, H x' y' i' (E ▸ j)] at this

end SteinbergForms.Filling.Cells
