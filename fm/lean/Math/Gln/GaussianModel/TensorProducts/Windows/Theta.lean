import Gln.GaussianModel.TensorProducts.Windows.Descent

noncomputable section
namespace GaussianTensorProducts.Window
open Grand Grand.𝔸 MeasureTheory Filter Topology FormsAsCovers.Boundary Set
open Chain.Blocks (decay decay_pos)
open scoped RealInnerProductSpace

variable {n j : ℕ} {c : Chain n} {δ ε x s d D θ : ℝ} {v l : Fin n → Euc (Fin n)} {t : Fin n → Fin n → 𝔸} {i : Fin n} {φ : Test (Fin n) ℝ} {u : Fin n → 𝔸}
  {w : Euc (Fin n)} {μ : Measure (Fin n → 𝔸)}

variable (n) in
theorem exists_sum_decay : ∃ C ≥ 0, ∀ L : AddSubgroup (Euc (Fin n)), (∀ z ∈ L, ‖z‖ ≤ 2 / 3 → z = 0) → ∀ s : Finset L, ∑ z ∈ s, decay (n + 1) z.1 ≤ C := by
  classical
  obtain ⟨A, ne, h⟩ := Chain.Blocks.exists_lintegral_decay_le (Fin n) (r := 1 / 3) (by simp) 0
  refine ⟨A.toReal, by simp, fun L far s => (ENNReal.ofReal_le_iff_le_toReal ne).1 ?_⟩
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => (decay_pos ..).le]
  simpa using h (∑ z ∈ s, .dirac (vec z.1 0)) 1 fun a => by
    suffices {z ∈ s | ‖z.1 - a‖ ≤ 3⁻¹}.card ≤ 1 by
      rw [pow_zero, ENNReal.ofReal_one, mul_one, Measure.finsetSum_apply]
      refine (Finset.sum_congr rfl fun z _ => ?_).trans_le ((Finset.sum_boole (R := ENNReal) _ _).trans_le (Nat.cast_le_one.2 this))
      rw [Measure.dirac_apply, one_div]; split_ifs with e
      exacts [indicator_of_mem (by exact e) _, indicator_of_notMem (by exact e) _]
    exact Finset.card_le_one.2 fun y p z q => Subtype.ext (sub_eq_zero.1 (far _ (sub_mem y.2 z.2) (by
      linarith [(Finset.mem_filter.1 p).2, (Finset.mem_filter.1 q).2, norm_sub_le_norm_sub_add_norm_sub y.1 a z, norm_sub_rev a z])))

theorem apply_int (lev : φ.level ∣ 1) (m : u ∈ integralVectors₃ n) : φ u = φ (vec (real u) 0) :=
  (Test.hasLevel_iff.2 ⟨one_ne_zero, lev⟩).periodic rfl (by simpa using Bars.mem_integers_iff₂.1 m)

theorem int_of_ne (lev : φ.level ∣ 1) (z : φ u ≠ 0) : u ∈ integralVectors₃ n := Bars.mem_integers_iff₂.2 (by simpa using (Test.hasLevel_iff.2 ⟨one_ne_zero, lev⟩).support z)

namespace Framed
variable (h : Framed j c δ ε x s d D v l t)

def plane : Set (Fin n → 𝔸) := {u | u ∈ integralVectors₃ n ∧ ∀ i : Fin n, j ≤ i → h.co (real u) i = 0}

theorem isClosed_plane : IsClosed h.plane := Bars.isClopen_integralPoints.1.inter (s₂ := {u | _}) <| by
  simp only [ofPred_forall]; exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const

theorem span_iff : w ∈ span j t ↔ (∀ i : Fin n, j ≤ i → h.co w i = 0) ∧ ∀ i, ∃ m : ℤ, h.co w i = m := by
  refine ⟨fun m => ?_, fun ⟨z, int⟩ => h.sum_co w ▸ sum_mem fun i _ => (le_or_gt j i).elim (fun l => by simp [z i l]) fun l => ?_⟩
  · induction m using AddSubgroup.closure_induction with
    | mem _ m =>
      obtain ⟨k, (l : k.1 < j), rfl⟩ := m
      simp only [← h.first k l, h.co_self, Pi.single_apply]
      exact ⟨fun i _ => ite_eq_right (by omega), fun i => ⟨if i = k then 1 else 0, by simp⟩⟩
    | zero => exact ⟨by simp, fun _ => ⟨0, by simp⟩⟩
    | add _ _ _ _ a b => exact ⟨fun i l => by simp [a.1 i l, b.1 i l], fun i => let ⟨m, e⟩ := a.2 i; let ⟨k, f⟩ := b.2 i; ⟨m + k, by simp [e, f]⟩⟩
    | neg _ _ a => exact ⟨fun i l => by simp [a.1 i l], fun i => let ⟨m, e⟩ := a.2 i; ⟨-m, by simp [e]⟩⟩
  obtain ⟨d, e⟩ := int i
  rw [e, Int.cast_smul_eq_zsmul, h.first i l]
  exact (span j t).zsmul_mem (AddSubgroup.subset_closure ⟨i, l, rfl⟩) _

theorem fold {G : AddSubgroup (Fin n → 𝔸)} (inv : ∀ u ∈ G, μ.map (u + ·) = μ) (lift : ∀ z ∈ span j t, ∃ u ∈ G, u ∈ integralVectors₃ n ∧ real u = z) (lev : φ.level ∣ 1)
    (int : Integrable φ μ) (e : ∀ᵐ u ∂μ, u ∈ cell v j → ∑' z : span j t, φ (vec (z + real u) 0) = θ) : ∫ u in h.plane, φ u ∂μ = θ * μ.real (cell v j) := by
  choose γ mem ints val using fun z : span j t => lift z z.2
  choose m co using fun z : span j t => (h.span_iff.1 z.2).2
  have inj : m.Injective := fun y z e => Subtype.ext (h.co.injective (funext fun i => by rw [co, co, e]))
  have := inj.countable
  let P (z) := (-γ z + ·) ⁻¹' cell v j
  have piece {z u} : u ∈ P z ↔ u ∈ h.plane ∧ ∀ i, ⌊h.co (real u) i⌋ = m z i := by
    refine h.mem_cell.trans (.trans ?_ and_assoc.symm)
    simp only [map_add, map_neg, val, Pi.add_apply, Pi.neg_apply]
    exact and_congr (add_mem_cancel_left (neg_mem (ints z))) (and_comm.trans (and_congr (forall₂_congr fun i l => by simp [(h.span_iff.1 z.2).1 i l])
      (forall_congr' fun i => by simp [co, Int.floor_eq_iff])))
  have union : ⋃ z, P z = h.plane := Set.ext fun u => mem_iUnion.trans ⟨fun ⟨_, m⟩ => (piece.1 m).1, fun p =>
    ⟨⟨∑ i, (⌊h.co (real u) i⌋ : ℝ) • v i, h.span_iff.2 (by rw [h.co_sum]; exact ⟨fun i l => by simp [p.2 i l], fun _ => ⟨_, rfl⟩⟩)⟩,
      piece.2 ⟨p, fun i => Int.cast_injective (α := ℝ) (by rw [← co, h.co_sum])⟩⟩⟩
  have keep (z) : MeasurePreserving (γ z + ·) μ μ := ⟨measurable_const_add _, inv _ (mem z)⟩
  have sum {f : _ → ℝ} (i : Integrable f μ) : HasSum (fun z => ∫ u in cell v j, f (γ z + u) ∂μ) (∫ u in h.plane, f u ∂μ) := by
    rw [← union]
    refine (hasSum_integral_iUnion (s := P) (fun z => measurable_const_add _ (h.measurableSet_cell j)) (fun y z ne => disjoint_left.2 fun u a b =>
      ne (inj (funext fun i => ((piece.1 a).2 i).symm.trans ((piece.1 b).2 i)))) i.integrableOn).congr_fun fun z => ?_
    rw [← (keep z).setIntegral_preimage_emb (measurableEmbedding_addLeft _) f (P z)]
    simp only [P, preimage_preimage, neg_add_cancel_left, preimage_id']
  rw [(sum int).unique (hasSum_integral_of_summable_integral_norm (fun z => ((keep z).integrable_comp_of_integrable int).integrableOn) (sum int.norm).summable),
    setIntegral_congr_ae (g := fun _ => θ) (h.measurableSet_cell j) (e.mono fun u e k => (tsum_congr fun z => ?_).trans (e k)), setIntegral_const, smul_eq_mul, mul_comm]
  exact (apply_int lev (add_mem (ints z) k.1)).trans (by rw [map_add, val])

include h

theorem spaced (z) (m : z ∈ span j t) (b : ‖z‖ ≤ 2 / 3) : z = 0 := h.co.map_eq_zero_iff.1 <| funext <|
  h.rows.eq_zero h.small (h.span_iff.1 m).1 (fun i _ => (h.span_iff.1 m).2 i) fun k => by rw [h.sum_co]; exact (abs_le_norm z k).trans b

theorem coset (aims : Aims c j t i 1 φ) (even : ∀ u, φ (-u) = φ u) (z : ∀ i : Fin n, j ≤ i → h.co w i = 0) {m : ℤ} (int : h.co w i = m) :
    ∑' z : span j t, φ (vec (z + w) 0) = theta j t φ := by
  let H := integralVectors₃ n ⊓ (span j t).comap real.toAddMonoidHom
  obtain ⟨μ, haar⟩ := Chain.Blocks.exists_isHaar (H := H) (Bars.isClopen_integralPoints.1.inter (IsClosed.preimage 𝔸.continuous_real
    (Metric.isClosed_of_pairwise_le_dist (ε := 2 / 3) (by simp) fun a p b q ne => not_lt.1 fun l => ne (sub_eq_zero.1
      (h.spaced _ ((span j t).sub_mem p q) (dist_eq_norm a b ▸ l.le))))))
  obtain ⟨ν, tr, dual⟩ := haar.poisson
  have sum {ψ : Test (Fin n) ℝ} (lev : ψ.level ∣ 1) : ∫ u, ψ u ∂μ = theta j t ψ * μ.real (cell v j) := by
    rw [← h.fold haar.map_add (fun z m => ⟨vec z 0, ⟨zero_mem (lattice _ 1), m⟩, zero_mem (lattice _ 1), rfl⟩) lev (haar.bounded.integrates ψ)
      (haar.ae_mem.mono fun u m k => ?_), Measure.restrict_eq_self_of_ae_mem (s := h.plane) (haar.ae_mem.mono fun u m => ⟨m.1, (h.span_iff.1 m.2).1⟩)]
    have : real u = 0 := h.co.map_eq_zero_iff.1 <| funext fun i => by
      obtain ⟨d, (e : h.co (real u) i = d)⟩ := (h.span_iff.1 m.2).2 i
      rw [← Int.fract_eq_self.2 ((h.mem_cell.1 k).2.1 i), e, Int.fract_intCast]; rfl
    simp [this, theta]
  have := haar.finite
  have pos : 0 < μ.real (cell v j) := ENNReal.toReal_pos ((haar.pos (zero_mem _) (Chain.box_mem_nhds (show (0 : ℝ) < 2 / 3 by simp) one_ne_zero)).trans_le
    (measure_mono_ae (haar.ae_mem.mono fun u m k => show u ∈ cell v j from ⟨m.1, 0, by simp [h.spaced (real u) m.2 k.1]⟩))).ne'
      (measure_ne_top_of_subset (h.cell_subset j) (Chain.isCompact_box ..).measure_ne_top)
  have lev : (Test.translate (-vec w 0) φ).level ∣ 1 := Test.level_translate_dvd aims.1 (by simp)
  refine Eq.trans (tsum_congr fun z => by simp [← vec_add]) (mul_right_cancel₀ pos.ne' ((sum lev).symm.trans (.trans ?_ (sum aims.1))))
  rw [← tr.symm.eq, ← tr.symm.eq]
  refine integral_congr_ae (dual.ae_mem.mono fun ξ p => (Bars.mirror_translate_even even _ ξ).trans ?_)
  by_cases ne : Test.mirror φ ξ = 0
  · simp [ne]
  obtain ⟨k, -, b⟩ := aims.2 ξ ne
  have mem := int_of_ne ((Test.level_mirror_dvd φ).trans aims.1) ne
  have := h.inner_eq (i := i) (ξ := real ξ) (m := k) (fun e l => exists_inner (u := vec (v e) 0) mem (zero_mem (lattice _ 1))
    (p _ ⟨zero_mem (lattice _ 1), AddSubgroup.subset_closure ⟨e, l, (h.first e l).symm⟩⟩)) (by simpa using b) z
  rw [h.sum_co, int] at this
  rw [FormsAsCovers.Tube.psi_integral mem (by simp), FormsAsCovers.Tube.fourierChar_eq_one.2 ⟨-(m * k), by simp [this]⟩]; simp

end Framed
end GaussianTensorProducts.Window
