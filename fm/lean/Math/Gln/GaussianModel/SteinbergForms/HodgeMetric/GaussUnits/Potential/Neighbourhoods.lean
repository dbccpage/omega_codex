import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.Main

noncomputable section
namespace SteinbergForms.Leaf.Potential
open Filter Topology Set Matrix
open SteinbergRankThree.Datum (ℓ)
open scoped MatrixGroups NNReal
variable [SteinbergRankThree.Datum] {m : ℕ} {M : Axes m} {B D : Set (Pt (m + 1))}

theorem form_le_iff {z : Pt (m + 1)} {k a f} {R δ c : ℝ≥0} (p : 0 < ‖z.form k (M k 0)‖₊) (h : ∀ j, ‖gap M j (a j) z‖₊ ≤ δ) (l : ∀ i, (z.side k).leg (coeffs M k a f i) ≤ R)
    (small : R * δ ≤ c) : ‖z.form k f‖₊ ≤ c * ‖z.form k (M k 0)‖₊ ↔ (z.side k).leg (coeffs M k a f 0) ≤ c := by
  have : (z.side k).leg (f ⬝ᵥ z.vector k - coeffs M k a f 0 * M k 0 ⬝ᵥ z.vector k) ≤ c * ‖z.form k (M k 0)‖₊ := by
    rw [← sum_coeffs M k a f, Fin.sum_univ_succ, rows, cons_val_zero, add_sub_cancel_left]
    refine Valuation.map_sum_le _ fun j _ => ?_
    grw [map_mul, l, ← small, mul_assoc, ← h (k, j), gap, nnnorm_div, div_mul_cancel₀ _ p.ne', nn_form, cons_val_succ]
  rw [← mul_le_mul_iff_left₀ p (c := c)]
  simp only [nn_form, ← map_mul] at this ⊢
  exact ⟨Curve.val_le _ _ (by rwa [Valuation.map_sub_swap]), Curve.val_le _ _ this⟩

theorem eventually_wall (b : Bounded B) (C f) : ∀ᶠ δ in 𝓝 0, ∀ x ∈ B, ∀ a, Centred M x δ C a → ∀ z : Pt (m + 1), (∀ j, ‖gap M j (a j) z‖₊ ≤ δ) →
    0 < ‖x.form 0 (M 0 0)‖₊ → 0 < ‖z.form 0 (M 0 0)‖₊ → ‖z.form 0 f‖₊ ≤ 2⁻¹ * ‖z.form 0 (M 0 0)‖₊ → ‖x.form 0 f‖₊ ≤ 2⁻¹ * ‖x.form 0 (M 0 0)‖₊ := by
  obtain ⟨R, l⟩ := (eventually_all.2 fun i => leg_bdd b (coeffs_mem_boundedFamilies (M := M) (f := fun _ => f) (centres_mem_boundedFamilies (C := C)) (fun j => const_mem_boundedFamilies (f j)) 0 i) 0).exists
  filter_upwards [((continuous_const_mul R).tendsto' 0 0 (mul_zero R)).eventually_le_const (u := 2⁻¹) (by simp)] with δ small x hx a c z near p q
  replace l (i) : (x.side 0).leg (coeffs M 0 a f i) ≤ R := l i ⟨a, fun j => (c j).1⟩ x hx
  have e : z.side 0 = x.side 0 := by simp only [Shtuka.side, ↓reduceIte]
  rw [form_le_iff p (fun j => (c j).2.2) l small, form_le_iff q near (by rw [e]; exact l) small, e]; exact id

theorem polydisc_near (b : Bounded B) (A : Affine M B) (st : Steady D) (aff : Affine M D) (C) {r : ℝ} (p : 0 < r) :
    ∃ net : Finset (Fin (m + 1) → ℚ_[ℓ]), (∀ l ∈ net, ‖l‖ = 1) ∧ ∀ᶠ δ in 𝓝 0, ∀ x ∈ B, (∀ l ∈ net, 2⁻¹ * ‖x.form 0 (M 0 0)‖₊ < x.wall 0 l) → ∀ a, Centred M x δ C a →
      ∀ z ∈ D, ‖z.base - x.base‖₊ ≤ δ → (∀ j, ‖gap M j (a j) z‖₊ ≤ δ) → ∃ γ : SL(m + 1, ℚ_[ℓ]), ‖(γ • z).entry - x.entry‖ ≤ r := by
  obtain ⟨c, c0, low⟩ := aff 0
  obtain ⟨net, unit, E, sub, bE, co⟩ := exists_net st (show 0 < 2⁻¹ * c by positivity)
  obtain ⟨η, η0, _, contact⟩ := eventually_contact (M := M) (b.union bE) (fun k => let ⟨_, p, a⟩ := A k; let ⟨_, q, b⟩ := aff k
    ⟨_, lt_min p q, fun z => Or.rec (inf_le_of_left_le <| a z ·) (inf_le_of_right_le <| b z <| sub ·)⟩) C (preimage_mem_comap (Metric.closedBall_mem_nhds _ p))
  use net, unit
  filter_upwards [eventually_le_nhds η0, net.eventually_all.2 fun f _ => eventually_wall (M := M) b C (algebraMap _ _ ∘ f)] with δ le H x hx far a centre z hz base near
  obtain ⟨γ, k⟩ := co z hz 0 fun f i => (mul_le_mul_right (low z hz) _).trans <| le_of_not_ge fun h => (far f i).not_ge <| by
    rw [z.wall_eq (st.log_ne hz)] at h; rw [x.wall_eq (b.log_ne hx)]; exact H f i x hx a centre z near ((A 0).pos hx) ((aff 0).pos hz) h
  obtain ⟨g, -, h⟩ := contact _ (.inr k) x (.inl hx) (by rw [← nnnorm_neg]; simpa using base.trans le) a fun j =>
    ⟨(centre j).1, by simpa using (near j).trans le, (centre j).2.2.trans le⟩
  exact ⟨g * γ, by rw [mul_smul, norm_sub_rev]; exact mem_closedBall_zero_iff.1 h⟩

end SteinbergForms.Leaf.Potential
