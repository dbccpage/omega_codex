import Gln.Reciprocity.FontaineMazur.Local.Transport.Defs
import Gln.Reciprocity.FontaineMazur.Local.Fibres.RegularFamilyOperations
import Gln.Reciprocity.FontaineMazur.Local.Fibres.SharpCells.MarkingValues

noncomputable section

open MeasureTheory Set Real Filter Topology Function FontaineMazurTheory.Fine
open scoped NNReal

namespace FontaineMazurTheory.Local.Tower

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ} [Registers G] {T : Tower K Ω G} {N N' : ℕ → Level Ω} {M M' : ℕ → ℝ≥0}
  {V W : ℕ → Type} [∀ k, Finite (V k)] [∀ k, Nonempty (V k)] [∀ k, Finite (W k)] [∀ k, Nonempty (W k)]
  {y : ∀ k, Pt K → G.points.Point (V k)} {z : ∀ k, Pt K → G.points.Point (W k)}

theorem IsRegularFamily.mono (h : T.IsRegularFamily N M y) (hN : ∀ k, N' k ≤ N k) (hM : ∀ k, M k ≤ M' k) :
    T.IsRegularFamily N' M' y := by
  obtain ⟨ε, C, h⟩ := h
  refine ⟨ε, C, h.mono fun k h => h.finer fun x => ?_⟩
  have := T.lieDist_nonneg x.sheet 1
  have le : (M k : ℝ) ≤ M' k := hM k
  refine add_le_add (by gcongr ((1 + ?_) * _ + ?_ * _)) ?_
  split_ifs with _ _ a
  exacts [le_rfl, zero_le_one, absurd (hN k a) ‹_›, le_rfl]

theorem IsRegularFamily.sum (hy : T.IsRegularFamily N M y) (hz : T.IsRegularFamily N M z) :
    T.IsRegularFamily N M fun k x => G.points.sum (y k x) (z k x) := by
  obtain ⟨ε, C, hy⟩ := hy
  obtain ⟨ε', C', hz⟩ := hz
  refine ⟨2 * max ε ε', max C C' + 1, ?_⟩
  filter_upwards [hy, hz, tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 : ℝ)] with k hy hz hk
  have one := one_le_two.trans hk
  have := (hy.mono (le_max_left ε ε') (pow_le_pow_right₀ one (le_max_left C C'))).sum
    (hz.mono (le_max_right ..) (pow_le_pow_right₀ one (le_max_right ..))) (fun _ => Registers.Point.mean_filt _)
    (Registers.tensorAt G (.std (V k × W k) 0))
  convert this.mono le_rfl (M' := k ^ (max C C' + 1)) (by rw [pow_succ']; gcongr) using 2
  exact Registers.Point.filt_sum ..

theorem IsRegularFamily.relabel (h : T.IsRegularFamily N M y) (e : ∀ k, V k ≃ W k) :
    T.IsRegularFamily N M fun k x => G.points.relabel (e k) (y k x) := by
  obtain ⟨ε, C, h⟩ := h
  refine ⟨ε, C, h.mono fun k h => ?_⟩
  exact (congrArg (T.IsRegular _ _ _) (funext fun x => Registers.Point.filt_relabel (e k) (y k x))).mpr (h.embed _)

variable (T N M) in
theorem isRegularFamily_subgroupPointNoise {A : ℕ → Type} [∀ k, AddCommGroup (A k)] [∀ k, Finite (A k)]
    (H : ∀ k, AddSubgroup (A k)) (C : ℝ) (h : ∀ k : ℕ, log (Nat.card (A k)) ≤ C * (k + 1)) :
    T.IsRegularFamily N M fun k _ => G.points.subgroupPointNoise (H k) := by
  have ge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
  have := one_le_tailConstant
  refine ⟨1⁻¹, 3, ?_⟩
  filter_upwards [ge 1, ge (C + 1), ge (8 * tailConstant ^ 2)] with k one hC large
  have tails := hasTails_infoSubWhole_for_noise G (L := k) (by positivity) ((h k).trans (by nlinarith)) (QuotientAddGroup.mk : A k → A k ⧸ H k)
  exact .const (by positivity) (one_le_pow₀ one) <| (tails.exists_near (by positivity) one_pos).imp fun _ w =>
    ⟨w.1, w.2.1.mono (by linear_combination (k : ℝ) ^ 2 * large), w.2.2⟩

end FontaineMazurTheory.Local.Tower
