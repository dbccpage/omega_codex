import Gln.GaussianModel.AllRanks.CuspForms.RapidDecay
import Gln.GaussianModel.Ramanujan.Automorphic.Spectrum.CongruenceSubgroups

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Tests.Cusp

open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Cusp RamanujanBound.Cusp.Spectrum Grand.Cusp Filter Topology mixedEmbedding
open Bounded (IsBump IsKernel conv)
open scoped Matrix.Norms.Operator Classical Pointwise

section

variable {R X Y : Type} [NormedRing R] [NormedAddCommGroup X] [NormedAddCommGroup Y] {f : Rˣ → X} {g : Rˣ → Y}

def IsLip (f : Rˣ → X) : Prop := ∀ C, IsCompact C → ∃ L, ∀ a ∈ C, ∀ b ∈ C, ‖f a - f b‖ ≤ L * ‖a.1 - b.1‖

theorem IsLip.prod (h : IsLip f) (k : IsLip g) : IsLip fun a => (f a, g a) := fun C c =>
  let ⟨L, h⟩ := h C c; let ⟨M, k⟩ := k C c
  ⟨max L M, fun a p b q => (max_le_max (h a p b q) (k a p b q)).trans (max_mul_of_nonneg _ _ (norm_nonneg _)).ge⟩

theorem IsLip.comp [ProperSpace X] {F : X → Y} (h : IsLip f) (l : LocallyLipschitz F) : IsLip fun a => F (f a) := fun C c => by
  obtain ⟨L, h⟩ := h _ (c.insert 1)
  obtain ⟨r, le⟩ := c.bddAbove_image (f := fun a => L * ‖a.1 - 1‖) (by fun_prop)
  obtain ⟨M, l⟩ := l.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall (f 1) r)
  have m {a} (p : a ∈ C) := mem_closedBall_iff_norm.2 ((h a (.inr p) 1 (.inl rfl)).trans (le ⟨a, p, rfl⟩))
  exact ⟨M * L, fun a p b q => by grw [l.norm_sub_le (m p) (m q), h a (.inr p) b (.inr q), mul_assoc]⟩

theorem isLip_smooth [NormedSpace ℝ R] [NormedSpace ℝ X] {F : R → X} (h : ∀ a : Rˣ, ContDiffAt ℝ 1 F a) (e : ∀ a, f a = F a) : IsLip f := fun C c => by
  obtain ⟨L, h⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (f := F) (c.image Units.continuous_val) <| Set.forall_mem_image.2 fun a _ =>
    let ⟨L, U, m, h⟩ := (h a).exists_lipschitzOnWith; ⟨L, U, nhdsWithin_le_nhds m, h⟩
  exact ⟨L, fun a p b q => by rw [e, e]; exact h.norm_sub_le ⟨a, p, rfl⟩ ⟨b, q, rfl⟩⟩

end

variable {E : Type} [Field E] [NumberField E] {k N M : ℕ} {φ : GA k E → ℂ}

structure IsTame (N : ℕ) (φ : GA k E → ℂ) : Prop where
  left (γ g) : φ (global γ * g) = φ g
  level : ∀ h ∈ Spectrum.principal k N E, ∀ g, φ (g * h) = φ g
  lipschitz (g) : IsLip fun a => φ (g * archGL a)⁻¹
  decays : Decays φ

theorem IsTame.mono (t : IsTame N φ) (d : N ∣ M) : IsTame M φ := ⟨t.1, fun h m => t.2 h (principal_le d m), t.3, t.4⟩

open ComplexConjugate in
theorem IsTame.conjugate (t : IsTame N φ) : IsTame N fun g => conj (φ g) :=
  ⟨by simp only [t.1, implies_true], fun h m g => by rw [t.2 h m], by simpa only [IsLip, ← map_sub, Complex.norm_conj] using t.3, t.4.conjugate⟩

theorem IsTame.of_contDiff (left : ∀ γ g, φ (global γ * g) = φ g) (level : ∀ h ∈ Spectrum.principal k N E, ∀ g, φ (g * h) = φ g) (d : Decays φ)
    (s : ∀ g, ∃ F : (Fin k → Fin k → mixedSpace E) → ℂ, ∀ a, ContDiffAt ℝ 1 F (Matrix.of.symm a.1) ∧ φ (g * archGL a) = F (Matrix.of.symm a.1)) :
    IsTame N φ := by
  refine ⟨left, level, fun g => ?_, d⟩
  obtain ⟨F, s⟩ := s (g⁻¹ * archGL (compArch g))
  let l := (Matrix.ofLinearEquiv ℝ (m := Fin k) (n := Fin k) (α := mixedSpace E)).symm.toLinearMap.toContinuousLinearMap
  refine isLip_smooth (F := fun a => F (l (Ring.inverse ((compArch g).1 * a)))) (fun a => ?_) fun a => ?_
  · refine ContDiffAt.comp (g := F) a.1 ?_ (l.contDiff.contDiffAt.comp a.1
      (ContDiffAt.comp (f := ((compArch g).1 * ·)) a.1 (contDiffAt_ringInverse ℝ (compArch g * a)) (contDiffAt_const.mul contDiffAt_id)))
    simp only [← Units.val_mul, Ring.inverse_unit]
    exact (s (compArch g * a)⁻¹).1
  · rw [← Units.val_mul, Ring.inverse_unit]
    refine .trans (congrArg φ ?_) (s (compArch g * a)⁻¹).2
    exact GA.ext (by simp) (by simp)

variable {V : Set (GA k E)} {β : GA k E → ℝ}

theorem exists_kernel (m : V ∈ 𝓝 1) : ∃ N ≠ 0, ∃ β : GA k E → ℝ, Continuous β ∧ 0 ≤ β ∧ β 1 ≠ 0 ∧ (∀ g, β g ≠ 0 → g ∈ V) ∧
    (∀ h ∈ Spectrum.principal k N E, ∀ g, β (h * g) = β g) ∧
    ∀ g h, (∀ v, comp v g = comp v h) → |β g - β h| ≤ ‖(compArch g).1 - (compArch h).1‖ := by
  obtain ⟨W, m, mul⟩ := exists_nhds_one_split m
  obtain ⟨N, ne, sub⟩ := exists_principal_subset m
  obtain ⟨ε, pos, ball⟩ := Metric.mem_nhds_iff.1 ((Units.isOpenMap_val (R := Matrix (Fin k) (Fin k) (mixedSpace E))).image_mem_nhds
    (continuous_archGL.tendsto' 1 1 (map_one _) m))
  let p := MonoidHom.pi fun v : Place E => comp (n := k) v
  obtain ⟨H, mem⟩ : ∃ H : Subgroup (GA k E), ∀ g, g ∈ H ↔ ∃ h ∈ Spectrum.principal k N E, ∀ v, comp v h = comp v g :=
    ⟨((Spectrum.principal k N E).map p).comap p, fun _ => exists_congr fun _ => and_congr_right' funext_iff⟩
  have op : IsOpen (H : Set (GA k E)) := H.isOpen_of_mem_nhds (g := 1) ((eventually_principal ne).mono fun g m => (mem g).2 ⟨_, m, by simp⟩)
  refine ⟨N, ne, fun g => if g ∈ H then max (ε - ‖(compArch g).1 - 1‖) 0 else 0, ?_, fun g => by dsimp; positivity, by simpa, fun g z => ?_,
    fun h m g => ?_, fun g h e => ?_⟩
  · exact .if (fun g m => ((IsClopen.frontier_eq ⟨H.isClosed_of_isOpen op, op⟩).subset m).elim)
      ((continuous_const.sub ((Units.continuous_val.comp continuous_compArch).sub continuous_const).norm).max continuous_const) continuous_const
  · obtain ⟨m, z⟩ := ite_ne_right_iff.1 z
    obtain ⟨h, m, e⟩ := (mem g).1 m
    obtain ⟨a, w, o⟩ := ball (mem_ball_iff_norm.2 (show ‖(compArch g).1 - 1‖ < ε by simpa using z))
    convert mul _ w _ (sub m)
    exact GA.ext (by simp [(Spectrum.mem_principal.1 m).1, Units.ext o]) (by simp [e])
  · simp only [mul_mem_cancel_left ((mem h).2 ⟨h, m, fun _ => rfl⟩), map_mul, (Spectrum.mem_principal.1 m).1, one_mul]
  · simp only [show g ∈ H ↔ h ∈ H by simp only [mem, e]]
    split_ifs
    · grw [abs_max_sub_max_le_abs, sub_sub_sub_cancel_left, abs_norm_sub_norm_le, sub_sub_sub_cancel_right, norm_sub_rev]
    · simp

theorem decays_conv (d : Decays φ) (c : Continuous φ) (b : IsBump V β) (v : IsCompact V) : Decays (conv β φ) := fun j => by
  obtain ⟨C, d⟩ := d j
  obtain ⟨B, l, p⟩ := ((height_compact v).and (eventually_ge_atTop 0)).exists
  refine ⟨B ^ j * C, fun g => ?_⟩
  have := height_pos g
  rw [← le_div_iff₀' (by positivity), ← sub_zero (conv β φ g)]
  refine b.norm_sub_le c.locallyIntegrable fun h m => ?_
  grw [sub_zero, le_div_iff₀' (by positivity), l g h m, mul_pow, mul_assoc, d]

theorem exists_tame {S α g} (c : IsForm S α φ) (ne : φ g ≠ 0) : ∃ N ≠ 0, ∃ ψ, IsForm S α ψ ∧ IsTame N ψ ∧ ψ g ≠ 0 := by
  obtain ⟨φ, c, d, one⟩ := c.exists_decays_at ne
  obtain ⟨V, m, near⟩ := Bounded.exists_conv_near c.continuous g one_half_pos
  obtain ⟨W, m, sub, w⟩ := local_compact_nhds (inter_mem m ((isOpen_unitsOff (S := ∅)).mem_nhds (one_mem _)))
  obtain ⟨N, ne, β, cont, pos, nz, supp, level, lip⟩ := exists_kernel m
  have b := IsKernel.isBump ⟨cont, .intro w fun g => not_imp_comm.1 (supp g)⟩ pos nz supp
  generalize (∫ h, β h ∂Measure.haar)⁻¹ = r at b
  have form := c.conv b (sub.trans Set.inter_subset_right)
  refine ⟨N, ne, _, form, ⟨form.left, fun h m g => by simp only [Bounded.conv_mul, level _ (inv_mem m)], fun g C cpt => ?_,
    decays_conv d c.continuous b w⟩, fun z => ?_⟩
  · have K : IsCompact (((g * archGL ·) '' C)⁻¹ * W) := (cpt.image (continuous_archGL.const_mul g)).inv.mul w
    obtain ⟨R, le⟩ := K.exists_bound_of_continuousOn (f := fun h => (compArch h).1) (Units.continuous_val.comp continuous_compArch).continuousOn
    obtain ⟨B, bd⟩ := c.bounded
    have i (y) := c.continuous.locallyIntegrable (μ := .haar) |>.integrable_smul_left_of_hasCompactSupport (b.translate y).1 (b.translate y).2
    refine ⟨|r| * ‖(compArch g).1‖ * |R| * B * Measure.haar.real (((g * archGL ·) '' C)⁻¹ * W), fun a p a' q => ?_⟩
    beta_reduce
    rw [Bounded.conv_eq, Bounded.conv_eq, inv_inv, inv_inv, ← integral_sub (i _) (i _),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ((g * archGL ·) '' C)⁻¹ * W) fun h o => ?_]
    · refine (norm_setIntegral_le_of_norm_le_const (C := |r| * (‖(compArch g).1‖ * ‖a.1 - a'.1‖ * |R|) * B) K.measure_lt_top fun h m => ?_).trans_eq (by ring)
      rw [← sub_smul, ← mul_sub, _root_.norm_smul, Real.norm_eq_abs, abs_mul]
      gcongr
      · refine (lip _ _ (by simp)).trans ?_
        simpa [mul_sub, sub_mul] using norm_mul_le_of_le (norm_mul_le (compArch g).1 (a.1 - a'.1)) ((le h m).trans (le_abs_self R))
      · exact bd h
    · have {a} (p : a ∈ C) : β (g * archGL a * h) = 0 :=
        by_contra fun z => o ⟨_, Set.inv_mem_inv.2 ⟨a, p, rfl⟩, _, supp _ z, inv_mul_cancel_left ..⟩
      rw [this p, this q, sub_self]
  · have := near _ ⟨b.1, b.2, b.3, fun h z => (sub (b.4 h z)).1⟩
    norm_num [z, one] at this

end FormsAsCovers.Tests.Cusp
