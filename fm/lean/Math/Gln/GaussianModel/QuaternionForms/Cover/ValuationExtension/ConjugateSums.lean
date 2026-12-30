import Gln.GaussianModel.QuaternionForms.Galois.Theorems

noncomputable section
namespace QuaternionForms.Extend
open GaussianFoundations GaussianFoundations.Laurent Set Function Filter Topology

variable {F L N Δ G : Type} [OpField F] [OpField L] [OpField N] [Group Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ] [CompactSpace Δ]
  [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] {x y : L} {ε : ℝ}

def sub (x : L) : (lin L).Sub Unit := (toOp L x).range

@[simp] theorem rk_sub : rk (sub x) = ‖x‖ := by simp [sub]

@[simp] theorem sub_le_sub : sub x ≤ sub y ↔ y ∣ x := by
  have m (x : L) (w : Unit → (lin L).M) : w ∈ sub x ↔ ∃ a : L, x * a = w () := Op.mem_range
  refine ⟨fun h => ((m y fun _ => x).1 (h ((m x _).2 ⟨1, mul_one x⟩))).imp fun _ => Eq.symm, ?_⟩
  rintro ⟨c, rfl⟩ w h
  obtain ⟨a, e⟩ := (m _ _).1 h
  exact (m _ _).2 ⟨c * a, (mul_assoc ..).symm.trans e⟩

theorem sub_surjective : Surjective (sub (L := L)) := fun X => by
  obtain ⟨Y, c⟩ := exists_isCompl_of_richOperatorField (Products.out (L := lin L)).rich X
  obtain ⟨e, -, r, -⟩ := Op.exists_proj c
  exact ⟨ofOp L e, by simpa [sub]⟩

@[simp] theorem toLin_sub (φ : L →ₒ N) : φ.toLin (sub x) = sub (φ x) := by simp [sub, OpHom.toLin]

theorem exists_steady (ρ : OpAction Δ L) (x : L) (p : 0 < ε) :
    ∃ a y, ‖x‖ - ε ≤ ‖a‖ ∧ ‖y‖ ≤ ‖x‖ + ε ∧ y ∣ x ∧ ∀ᶠ g in 𝓝 1, y ∣ ρ g a := by
  obtain ⟨A, t, -, d⟩ := ρ.toAction.exists_tame (on_univ (sub x)) (half_pos p)
  obtain ⟨Y, r, e⟩ := t _ (half_pos p)
  have l : A ≤ Y := by simpa only [Galois.Action.one_apply] using e.self_of_nhds
  have b : rk (sub x ⊔ Y) - rk Y ≤ exc (sub x) A := excess_mono₃ le_rfl l
  have c := rk_le_rk_add_excess A (sub x)
  have k := (abs_le.1 (abs_rk_sub_le (sub x) A)).2
  have := dist_eq_excess_add_excess (sub x) A
  obtain ⟨y, h⟩ := sub_surjective (sub x ⊔ Y)
  obtain ⟨a, rfl⟩ := sub_surjective A
  simp only [← h, rk_sub] at b c k r
  refine ⟨a, y, by linarith, by linarith, sub_le_sub.1 (h ▸ le_sup_left), ((continuous_inv.tendsto' 1 1 inv_one).eventually e).mono fun g m => ?_⟩
  exact sub_le_sub.1 (h ▸ le_sup_of_le_right (by simpa using m))

theorem exists_ball {M : Lin} [Sited M] [Complete M] (σ : Galois.Action G M) (U : Ultrafilter ℕ) {A : ℕ → M.Sub Unit} (p : ∀ m, 0 < rk (A m))
    {O : Set G} (o : O ∈ 𝓝 1) : ∃ V ⊆ O, 1 ∈ V ∧ ∀ ε > 0, ∃ W ∈ 𝓝 1, ∀ᶠ m in U,
      ∃ Y, rk Y ≤ (1 + ε) * rk (σ.span V (A m)) ∧ ∀ g ∈ W, σ g (σ.span V (A m)) ≤ Y := by
  let _ := TopologicalSpace.metrizableSpaceMetric G
  have pos m : 0 < rk (σ.span univ (A m)) := (p m).trans_le (rk_mono (σ.self_le_span (mem_univ _)))
  have lim (r : ℝ) : ∃ f, Tendsto (fun m => rk (σ.span (Metric.ball 1 r) (A m)) / rk (σ.span univ (A m))) U (𝓝 f) :=
    ((isCompact_Icc (a := 0) (b := 1)).ultrafilter_le_nhds' (U.map fun m => rk (σ.span (Metric.ball 1 r) (A m)) / rk (σ.span univ (A m))) <|
      univ_mem' (f := (U : Filter ℕ)) fun m => ⟨div_nonneg (rk_nonneg _) (pos m).le, (div_le_one (pos m)).2 (by gcongr; simp)⟩).imp fun _ h => h.2
  choose f t using lim
  have mono : Monotone f := fun r s l => le_of_tendsto_of_tendsto' (t r) (t s) fun m => by have := pos m; gcongr
  obtain ⟨R, q, l⟩ := Metric.mem_nhds_iff.1 o
  obtain ⟨r, c, r0, rR⟩ := (mono.countable_not_continuousAt.dense_compl ℝ).exists_between q
  have f0 : 0 < f r := by
    obtain ⟨s, cover⟩ := CompactSpace.elim_nhds_subcover (fun h : G => (· * h⁻¹) ⁻¹' Metric.ball 1 r) fun h =>
      Continuous.tendsto' (f := (· * h⁻¹)) (by fun_prop) h 1 (by simp) (Metric.ball_mem_nhds _ r0)
    refine pos_of_mul_pos_right (one_pos.trans_le (ge_of_tendsto' ((t r).const_mul (s.card : ℝ)) fun m => ?_)) (Nat.cast_nonneg _)
    rw [← mul_div_assoc, one_le_div (pos m)]
    have : σ.span univ (A m) ≤ s.sup fun h => σ h (σ.span (Metric.ball 1 r) (A m)) := σ.span_le_iff.2 fun g n => by
      obtain ⟨h, i, j⟩ := mem_iUnion₂.1 (cover.ge n)
      exact Finset.le_sup_of_le i (by simpa [σ.mul_apply] using (σ h).mono (σ.le_span (A := A m) (mem_preimage.1 j)))
    simpa using (rk_mono this).trans (Finset.apply_sup_le_sum (f := rk) rk_bot (rk_sup_le _ _) s)
  refine ⟨Metric.ball 1 r, (Metric.ball_subset_ball rR.le).trans l, by simpa, fun ε e => ?_⟩
  obtain ⟨s, rs, h⟩ := ((not_not.1 c).eventually_lt_const (show f r < (1 + ε) * f r by nlinarith)).exists_gt
  refine ⟨_, isCompact_univ.eventually_forall_of_forall_eventually (P := fun h g : G => dist (g * h) 1 < dist g 1 + (s - r)) fun g _ =>
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa), ((t s).eventually_lt ((t r).const_mul _) h).mono fun m k => ?_⟩
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right (pos m)] at k
  refine ⟨_, k.le, fun h w => ?_⟩
  rw [← (σ h⁻¹).le_iff, σ.inv_apply_apply, σ.span_le_iff]
  intro g n
  simpa [σ.mul_apply] using (σ h⁻¹).mono (σ.le_span (A := A m) (g := g * h) (V := Metric.ball 1 s)
    (by rw [Metric.mem_ball] at *; linarith [w g trivial]))

theorem exists_spans (ρ : OpAction G L) (U : Ultrafilter ℕ) {a y : ℕ → L} (p : ∀ m, 0 < ‖a m‖) (h : ∀ᶠ g in 𝓝 1, ∀ m, y m ∣ ρ g (a m)) :
    ∃ b : ℕ → L, (∀ m, ‖a m‖ ≤ ‖b m‖ ∧ y m ∣ b m) ∧ ∀ ε > 0, ∃ W ∈ 𝓝 1, ∀ᶠ m in U, ∃ c, ‖c‖ ≤ (1 + ε) * ‖b m‖ ∧ ∀ g ∈ W, c ∣ ρ g⁻¹ (b m) := by
  obtain ⟨V, l, i, e⟩ := exists_ball ρ.toAction U (A := fun m => sub (a m)) (by simpa only [rk_sub]) ((continuous_inv.tendsto' 1 1 inv_one).eventually h)
  choose b k using fun m => sub_surjective (ρ.toAction.span V (sub (a m)))
  refine ⟨b, fun m => ⟨by simpa [← k] using rk_mono (ρ.toAction.self_le_span (A := sub (a m)) i), ?_⟩, ?_⟩
  · rw [← sub_le_sub, k, Galois.Action.span_le_iff]; exact fun g n => by simpa using l n m
  · simpa [← k, sub_surjective.exists] using e

theorem exists_small {ρ : OpAction Δ L} {φ : F →ₒ L} (o : ρ.Over φ) (x : L) :
    ∃ (N G : Type) (_ : OpField N) (_ : Group G) (_ : TopologicalSpace G) (_ : MeasurableSpace G) (_ : CGroup G) (σ : OpAction G N)
      (i : F →ₒ N) (j : N →ₒ L), σ.Over i ∧ σ.Faithful ∧ j.comp i = φ ∧ x ∈ range j := by
  obtain ⟨G, _, _, _, _, π, s, k⟩ := ρ.exists_metrisable (countable_singleton x)
  obtain ⟨N, _, i, j, σ, rfl, o, -, m⟩ := o.exists_quotient π s
  obtain ⟨x, rfl⟩ := (m x).2 fun d e => k d e x rfl
  let H : Subgroup G := ⟨⟨⟨{g | ∀ x, σ g x = x}, fun h k x => by rw [σ.mul_apply, k, h]⟩, σ.one_apply⟩,
    fun {g} h x => (h _).symm.trans (σ.apply_inv_apply g)⟩
  have : H.Normal := ⟨fun n h g x => by simp [σ.mul_apply, h _]⟩
  have : IsClosed (H : Set G) := show IsClosed {g | ∀ x, σ g x = x} by
    rw [ofPred_forall]; exact isClosed_iInter fun x => isClosed_eq (σ.continuous x) continuous_const
  have onto x : x ∈ range (o.ofFixed H) := (o.mem_range_ofFixed H).2 fun _ h => h x
  refine ⟨o.Fixed H, G ⧸ H, _, _, _, inferInstance, inferInstance, _, _, j.comp (o.ofFixed H), o.over_toFixed H, ?_, by ext; simp,
    (onto x).imp fun _ e => congrArg j e⟩
  refine QuotientGroup.forall_mk.2 fun g e => (QuotientGroup.eq_one_iff g).2 fun y => ?_
  obtain ⟨y, rfl⟩ := onto y
  rw [← o.ofFixed_quotAction, e]

end QuaternionForms.Extend
