import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.CellDependence
import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.Plateau

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory

variable {G : HaarGroup} {n : ℕ} {E : Profile G} {ψ : Fin n → Profile G} {g : Fin n → G} {ε : ℝ}

structure IsTiling (E : Profile G) (ψ : Fin n → Profile G) (g : Fin n → G) : Prop where
  disjoint : Pairwise fun i j => Disjoint ((ψ i).about (g i)) ((ψ j).about (g j))
  le : ∑ i, (ψ i).about (g i) ≤ E

theorem IsTiling.area_sum (h : IsTiling E ψ g) : (∑ i, (ψ i).about (g i)).area = ∑ i, (ψ i).area := by
  simpa using Divisor.area_sum (s := .univ) (h.disjoint.set_pairwise _)

theorem IsTiling.sum_le (h : IsTiling E ψ g) : ∑ i, (ψ i).area ≤ E.area := h.area_sum ▸ Divisor.area_mono h.le

theorem IsTiling.about_le (h : IsTiling E ψ g) (i) : (ψ i).about (g i) ≤ E :=
  (Finset.single_le_sum (f := fun i => (ψ i).about (g i)) (fun _ _ => zero_le) (Finset.mem_univ i)).trans h.le

theorem exists_plateau_subset {t : ℝ} {p : Profile G → Prop} (q : 0 < t) (h : ∀ᶠ ψ in plateau G t, p ψ) :
    ∃ V ∈ 𝓝 (1 : G), ∀ O ⊆ V, IsOpen O → O.Nonempty → ∀ δ : ENNReal, δ ≠ 0 →
      ∃ ψ : Profile G, p ψ ∧ tsupport ψ ⊆ O ∧ (∀ u, ψ u ≤ t) ∧ volume (O \ {u | ψ u = t}) ≤ δ := by
  obtain ⟨⟨V, η⟩, ⟨n, e⟩, h⟩ := ((((𝓝 (1 : G)).basis_sets.smallSets.comap _).inf_principal _).inf ((nhds_basis_Icc_pos 1).comap _)).eventually_iff.1 h
  obtain ⟨W, k, w⟩ := exists_compact_mem_nhds (1 : G)
  refine ⟨V ∩ W, inter_mem n w, fun O l o z δ d => ?_⟩
  have fin : volume O ≠ ⊤ := ne_top_of_le_ne_top k.measure_ne_top (measure_mono fun _ m => (l m).2)
  have pos : 0 < volume.real O := ENNReal.toReal_pos (o.measure_ne_zero _ z) fin
  obtain ⟨K, s, c, m⟩ := o.measurableSet.exists_isCompact_sdiff_lt fin (ε := min δ (.ofReal (η * volume.real O))) (by simp [d, mul_pos e pos])
  obtain ⟨x, z⟩ := z
  obtain ⟨χ, -, u, one, b⟩ := (⊥ : Level G).exists_cutoff (c.insert x) (fun _ m _ h => by rwa [Level.mem_bot.1 h, mul_one])
    (o.mem_nhdsSet.2 (Set.insert_subset z s))
  replace u := (χ.tsupport_smul_subset t).trans u
  replace b (u) : (t • χ) u ≤ t := by simpa [q, q.le] using b u
  replace one : insert x K ⊆ {u | (t • χ) u = t} := fun u m => by simp [one u m, q.le]
  generalize t • χ = ψ at u b one
  have sub : {u | ψ u = t} ⊆ tsupport ψ := fun _ h => subset_tsupport _ (h.trans_ne q.ne')
  have nz : ψ ≠ 0 := DFunLike.ne_iff.2 ⟨x, (one (.inl rfl)).trans_ne q.ne'⟩
  replace m := le_min_iff.1 ((measure_mono (Set.sdiff_subset_sdiff_right ((Set.subset_insert ..).trans one))).trans m.le)
  have r : 0 < volume.real (tsupport ψ) := pos_of_mul_pos_right ((Divisor.area_pos.2 nz).trans_le ψ.area_le) (sq_nonneg _)
  refine ⟨ψ, h ⟨⟨fun _ m => (l (u m)).1, nz, b⟩, ?_,
    le_add_of_le_of_nonneg (div_le_one_of_le₀ (measureReal_mono sub ψ.hasCompactSupport.measure_ne_top) r.le) e.le⟩, u, b, m.1⟩
  have i : volume.real _ ≤ _ := ENNReal.toReal_le_of_le_ofReal (mul_pos e pos).le m.2
  rw [measureReal_sdiff (sub.trans u) (isClosed_eq ψ.continuous continuous_const).measurableSet fin] at i
  exact ((le_div_iff₀ pos).2 (by linarith)).trans (div_le_div_of_nonneg_left measureReal_nonneg r (measureReal_mono u fin))

theorem exists_tiling_near (E : Profile G) {p : G → Profile G → Prop} (h : ∀ g, ∀ t > 0, ∀ᶠ ψ in plateau G t, p g ψ) (e : 0 < ε) {δ : ENNReal}
    (d : δ ≠ 0) : ∃ (n : ℕ) (ψ : Fin n → Profile G) (g : Fin n → G), IsTiling E ψ g ∧ (∀ i, p (g i) (ψ i)) ∧
      volume {u | (∑ i, (ψ i).about (g i)) u + 2 * ε < E u} ≤ δ := by
  let Tiled (F) := ∃ (n : ℕ) (ψ : Fin n → Profile G) (g : Fin n → G), IsTiling E ψ g ∧ (∀ i, p (g i) (ψ i)) ∧ ∑ i, (ψ i).about (g i) = F
  let bad (F : Profile G) := {u | F u + 2 * ε < E u}
  have step (x) : ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ F, Tiled F → ∀ δ ≠ 0, ∃ χ : Profile G, Tiled (χ + F) ∧ tsupport χ ⊆ U ∧
      volume (U \ tsupport F ∩ bad χ) ≤ δ := by
    obtain l | l := le_or_gt (E x) ε
    · refine ⟨{u | E u < 2 * ε}, isOpen_lt E.continuous continuous_const, by simp; linarith, fun F f δ _ => ⟨0, by rwa [zero_add], by simp [tsupport, Function.support], ?_⟩⟩
      exact (measure_mono (t := ∅) fun u m => m.1.1.not_gt (by simpa [bad] using m.2)).trans (by simp)
    obtain ⟨V, v, k⟩ := exists_plateau_subset (sub_pos.2 l) (h x _ (sub_pos.2 l))
    obtain ⟨U, s, o, m⟩ := eventually_nhds_iff.1 ((((continuous_mul_const x⁻¹).tendsto' x 1 (by simp)).eventually v).and
      (Metric.tendsto_nhds.1 (E.continuous.tendsto x) ε e))
    simp only [Real.dist_eq, abs_lt] at s
    refine ⟨U, o, m, fun F f δ d => ?_⟩
    obtain z | ⟨y, z⟩ := (U \ tsupport F).eq_empty_or_nonempty
    · exact ⟨0, by rwa [zero_add], by simp [tsupport, Function.support], by simp [z]⟩
    obtain ⟨α, a, u, b, r⟩ := k ((· * x) ⁻¹' (U \ tsupport F)) (fun u m => by simpa using show _ ∈ V from (s _ m.1).1)
      ((o.sdiff (isClosed_tsupport _)).preimage (continuous_mul_const x)) ⟨y * x⁻¹, by simpa using z⟩ δ d
    replace u : tsupport (α.about x) ⊆ U \ tsupport F := fun y m => by rw [Divisor.tsupport_about_eq] at m; simpa using u m
    refine ⟨α.about x, ?_, u.trans Set.sdiff_subset, ?_⟩
    · have j : Disjoint (α.about x) F := Divisor.disjoint_def.2 fun y => or_iff_not_imp_left.2 fun n =>
        image_eq_zero_of_notMem_tsupport (u (subset_tsupport _ n)).2
      have le : α.about x ≤ E := Divisor.le_def.2 fun y => by
        obtain n | n := eq_or_ne (α.about x y) 0
        · exact n.trans_le (E.nonneg y)
        rw [Divisor.about_group_apply]; linarith [b (y * x⁻¹), (s y (u (subset_tsupport _ n)).1).2.1]
      obtain ⟨n, ψ, g, t, q, rfl⟩ := f
      have j' (i) := Divisor.disjoint_sum_right.1 j i (Finset.mem_univ i)
      refine ⟨n + 1, Fin.cons α ψ, Fin.cons x g, ⟨pairwise_fin_succ_iff.2 ⟨fun i => (j' i).symm, j', t.disjoint⟩, ?_⟩, Fin.cases a q, Fin.sum_univ_succ _⟩
      exact (Fin.sum_univ_succ _).trans_le ((Divisor.sup_eq_add j).ge.trans (sup_le le t.le))
    · rw [← measure_preimage_mul_right volume x]
      refine (measure_mono fun y m => ?_).trans r
      exact ⟨m.1, fun (i : α y = _) => by linarith [show α y + 2 * ε < E (y * x) by simpa [bad] using m.2, (s _ m.1.1).2.2]⟩
  choose U o m step using step
  have key (s : Finset G) : ∀ δ ≠ 0, ∃ F, Tiled F ∧ volume ((tsupport F ∪ ⋃ x ∈ s, U x) ∩ bad F) ≤ δ := by
    induction s using Finset.cons_induction with
    | empty => exact fun δ _ => ⟨0, ⟨0, 0, 1, ⟨fun i => i.elim0, by simp⟩, by simp, by simp⟩, by simp [tsupport, Function.support]⟩
    | cons x s _ ih =>
      intro δ d
      obtain ⟨F, f, a⟩ := ih (δ / 2) (by simpa)
      obtain ⟨χ, f, u, b⟩ := step x F f (δ / 2) (by simpa)
      refine ⟨_, f, (measure_mono fun y m => ?_).trans ((measure_union_le ..).trans ((add_le_add a b).trans δ.add_halves.le))⟩
      obtain ⟨m, k⟩ := m
      change χ y + F y + _ < _ at k
      have a : y ∈ bad F := by simp only [bad, Set.mem_ofPred_eq]; linarith [χ.nonneg y]
      have b : y ∈ bad χ := by simp only [bad, Set.mem_ofPred_eq]; linarith [F.nonneg y]
      have u := @u y
      rw [Divisor.tsupport_add_eq] at m
      simp [a, b] at m ⊢; clear * - m u; grind
  obtain ⟨s, c⟩ := E.hasCompactSupport.isCompact.elim_finite_subcover U o fun x _ => Set.mem_iUnion.2 ⟨x, m x⟩
  obtain ⟨F, ⟨n, ψ, g, t, q, f⟩, l⟩ := key s δ d
  refine ⟨n, ψ, g, t, q, f ▸ (measure_mono fun y (m : F y + _ < _) => ?_).trans l⟩
  exact ⟨.inr (c (subset_tsupport _ fun (z : E y = 0) => by linarith [F.nonneg y])), m⟩

theorem exists_tiling (E : Profile G) {p : G → Profile G → Prop} (h : ∀ g, ∀ t > 0, ∀ᶠ ψ in plateau G t, p g ψ) (e : 0 < ε) :
    ∃ (n : ℕ) (ψ : Fin n → Profile G) (g : Fin n → G), IsTiling E ψ g ∧ (∀ i, p (g i) (ψ i)) ∧ E.area ≤ ∑ i, (ψ i).area + ε := by
  obtain ⟨η, q, l⟩ := exists_pos_mul_lt e (2 * E.peak * (2 * volume.real (tsupport E) + E.peak))
  obtain ⟨n, ψ, g, t, a, b⟩ := exists_tiling_near E h q (ENNReal.ofReal_pos.2 q).ne'
  refine ⟨n, ψ, g, t, a, ?_⟩
  have k := Divisor.area_sub_le t.le
  rw [t.area_sum] at k
  generalize ∑ i, (ψ i).about (g i) = F at k b
  have m : MeasurableSet {u | F u + 2 * η < E u} := (isOpen_lt (F.continuous.add continuous_const) E.continuous).measurableSet
  have m' := (isClosed_tsupport E).measurableSet
  have i := (integrableOn_const (C := E.peak) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top b)).integrable_indicator m
  have i' := (integrableOn_const (C := 2 * η) (E.hasCompactSupport.measure_ne_top (μ := volume))).integrable_indicator m'
  have r := integral_mono (E.integrable.sub F.integrable) (i.add i') fun u => by
    classical
    simp only [Pi.sub_apply, Pi.add_apply, Set.indicator_apply, Set.mem_ofPred_eq]
    have := E.le_peak u
    have := F.nonneg u
    have := image_eq_zero_of_notMem_tsupport (f := E) (x := u)
    split_ifs <;> grind
  rw [integral_sub' E.integrable F.integrable, integral_add' i i', integral_indicator_const _ m, integral_indicator_const _ m', smul_eq_mul, smul_eq_mul,
    ← E.mass_eq_integral, ← F.mass_eq_integral] at r
  have b : volume.real _ ≤ _ := ENNReal.toReal_le_of_le_ofReal q.le b
  have := E.peak_nonneg
  grw [r, b] at k; linarith

theorem IsTiling.app (h : IsTiling E ψ g) (τ : Scaling G) : IsTiling (τ.app E) (fun i => τ.app (ψ i)) fun i => τ.aut (g i) where
  disjoint i j n := Divisor.disjoint_def.2 fun u => by simpa [τ.scale_pos.ne'] using Divisor.disjoint_def.1 (h.disjoint n) (τ.aut.symm u)
  le := Divisor.le_def.2 fun u => by simpa [← Finset.mul_sum, τ.scale_pos] using Divisor.le_def.1 h.le (τ.aut.symm u)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {ι : Type} [Finite ι]
  {Y A : Ω.Sub ι}

theorem IsTiling.abs_acts (h : IsTiling E ψ g) (e : S.IsCell E) (c : ∀ i, S.IsCell (ψ i)) (y : v.field Y) (a : v.field A) :
    |E.area * v.acts E Y A - ∑ i, (ψ i).area * v.acts (ψ i) (v.act (g i)⁻¹ Y) A| ≤ (E.area - ∑ i, (ψ i).area) * exc ⊤ A := by
  have s (i) := (Divisor.tsupport_subset (h.about_le i)).trans e.small
  have r (i) : v.acts ((ψ i).about (g i)) Y A = v.acts (ψ i) (v.act (g i)⁻¹ Y) A := by
    rw [← v.acts_act (c i) a (s i) (v.act.mem _ y), v.act.apply_inv_apply _ y]
  have k := v.area_mul_acts_sum (s := .univ) (fun i _ => s i) (h.disjoint.set_pairwise _) a Y
  have u := v.area_mul_acts_le e a h.le (Class.top _) (le_top (a := Y))
  have l := v.area_mul_acts_mono e a h.le Y
  simp only [r, Divisor.area_about] at k
  rw [k] at u l
  rw [h.area_sum] at u
  rw [abs_of_nonneg (sub_nonneg.2 l)]; linarith

end SteinbergRankThree
