import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Chart
import Gln.Reciprocity.FontaineMazur.Ground.Limit.Depth

noncomputable section

open Set Filter Topology MeasureTheory

namespace FontaineMazurTheory

variable {Λ : DepthSpace} {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}

theorem Depth.norm_sub_eq (δ η : Λ) : ‖δ - η‖ = size δ + size η - 2 * size (δ ⊓ η) := by
  rw [norm_eq_size_abs, abs_sub_comm, ← sup_sub_inf_eq_abs_sub, size_sub]
  linarith [size_sup_add_size_inf δ η]

namespace Chart

@[simps] def ofApart [Fintype X] [MeasurableSingletonClass X] {d : X → Λ} (h : Depth.Apart .univ d)
    (size_eq : ∀ x, size (d x) = μ.real {x}) : Chart Λ μ where
  toFun f := ∑ x, f x • d x
  map_add _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul _ _ _ := by simp [Finset.smul_sum, mul_smul]
  map_inf _ _ := (h.sum_inf_sum _ _).symm
  size_eq hf := by simp [integral_countable hf, size_eq, mul_comm]

theorem dist_toL1 (hf : Integrable f μ) (hg : Integrable g μ) : dist (hf.toL1 f) (hg.toL1 g) = ∫ x, |f x - g x| ∂μ := by
  rw [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]; rfl

theorem exists_of_dense {A : Set (X → ℝ)} (int : ∀ f ∈ A, Integrable f μ)
    (dense : ∀ f, Integrable f μ → ∀ ε > 0, ∃ g ∈ A, ∫ x, |f x - g x| ∂μ ≤ ε) (φ : (X → ℝ) → Λ)
    (add : ∀ f ∈ A, ∀ g ∈ A, f + g ∈ A ∧ φ (f + g) = φ f + φ g)
    (smul : ∀ a : ℝ, ∀ f ∈ A, a • f ∈ A ∧ φ (a • f) = a • φ f)
    (inf : ∀ f ∈ A, ∀ g ∈ A, f ⊓ g ∈ A ∧ φ (f ⊓ g) = φ f ⊓ φ g)
    (size_eq : ∀ f ∈ A, size (φ f) = ∫ x, f x ∂μ) : ∃ c : Chart Λ μ, ∀ f ∈ A, c f = φ f := by
  classical
  let e (f : A) : X →₁[μ] ℝ := (int f f.2).toL1 f
  have he : DenseRange e := Metric.denseRange_iff.2 fun u ε pos => by
    obtain ⟨g, hg, le⟩ := dense u (L1.integrable_coeFn u) _ (half_pos pos)
    rw [← dist_toL1 (L1.integrable_coeFn u) (int g hg), Integrable.toL1_coeFn] at le
    exact ⟨⟨g, hg⟩, le.trans_lt (half_lt_self pos)⟩
  obtain ⟨Φ, lip, eq⟩ := he.exists_lipschitzWith_extension (b := fun f : A => φ f) (C := 1) fun ⟨f, hf⟩ ⟨g, hg⟩ => by
    obtain ⟨m, h⟩ := inf f hf g hg
    rw [dist_toL1, dist_eq_norm, Depth.norm_sub_eq, ← h, size_eq f hf, size_eq g hg, size_eq _ m, NNReal.coe_one, one_mul,
      ← integral_add' (int f hf) (int g hg), ← integral_const_mul,
      ← integral_sub ((int f hf).add (int g hg)) ((int _ m).const_mul 2)]
    refine (integral_congr_ae (.of_forall fun x => ?_)).le
    simp only [Pi.add_apply, Pi.inf_apply]
    linarith [max_sub_min_eq_abs' (f x) (g x), min_add_max (f x) (g x)]
  have cont := lip.continuous
  have add' : ∀ u v, Φ (u + v) = Φ u + Φ v := he.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) fun f g => by
    rw [eq, eq, ← (add f f.2 g g.2).2]; exact eq ⟨_, (add f f.2 g g.2).1⟩
  have inf' : ∀ u v, Φ (u ⊓ v) = Φ u ⊓ Φ v := he.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) fun f g => by
    rw [eq, eq, ← (inf f f.2 g g.2).2]; exact eq ⟨_, (inf f f.2 g g.2).1⟩
  have smul' (a : ℝ) (u : X →₁[μ] ℝ) : Φ (a • u) = a • Φ u := by
    refine he.induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_
    rw [eq, ← (smul a f f.2).2]; exact eq ⟨_, (smul a f f.2).1⟩
  have size' (u : X →₁[μ] ℝ) : size (Φ u) = ∫ x, u x ∂μ := by
    refine he.induction_on u (isClosed_eq (by fun_prop) continuous_integral) fun f => ?_
    rw [eq, size_eq f f.2, L1.integral_of_fun_eq_integral]
  refine ⟨⟨fun f => if h : Integrable f μ then Φ (h.toL1 f) else 0, fun hf hg => ?_, fun a _ hf => ?_, fun hf hg => ?_,
    fun hf => ?_⟩, fun f hf => (dif_pos (int f hf)).trans (eq ⟨f, hf⟩)⟩
  · rw [dif_pos hf, dif_pos hg, dif_pos (hf.add hg), ← add']; rfl
  · rw [dif_pos hf, dif_pos (hf.smul a), ← smul']; rfl
  · rw [dif_pos hf, dif_pos hg, dif_pos (hf.inf hg), ← inf']; rfl
  · rw [dif_pos hf, size', L1.integral_of_fun_eq_integral]

variable [TopologicalSpace X]

structure IsLatticeMap (φ : (X → ℝ) → Λ) : Prop where
  add : ∀ {f g}, Continuous f → HasCompactSupport f → Continuous g → HasCompactSupport g → φ (f + g) = φ f + φ g
  smul : ∀ (a : ℝ) {f}, Continuous f → HasCompactSupport f → φ (a • f) = a • φ f
  inf : ∀ {f g}, Continuous f → HasCompactSupport f → Continuous g → HasCompactSupport g → φ (f ⊓ g) = φ f ⊓ φ g

omit [MeasurableSpace X] in
theorem IsLatticeMap.zero {φ : (X → ℝ) → Λ} (h : IsLatticeMap φ) : φ 0 = 0 := by
  have := h.smul 0 continuous_zero .zero
  rwa [zero_smul, zero_smul] at this

variable [BorelSpace X] [NormalSpace X] [R1Space X] [WeaklyLocallyCompactSpace X] [μ.Regular]

theorem IsLatticeMap.exists_chart {φ : (X → ℝ) → Λ} (h : IsLatticeMap φ)
    (size_eq : ∀ f, Continuous f → HasCompactSupport f → size (φ f) = ∫ x, f x ∂μ) :
    ∃ c : Chart Λ μ, ∀ f, Continuous f → HasCompactSupport f → c f = φ f := by
  obtain ⟨c, eq⟩ := exists_of_dense (μ := μ) (A := {f | Continuous f ∧ HasCompactSupport f})
    (fun f hf => hf.1.integrable_of_hasCompactSupport hf.2)
    (fun f hf ε pos => (hf.exists_hasCompactSupport_integral_sub_le pos).imp fun g h => ⟨⟨h.2.2.1, h.1⟩, h.2.1⟩) φ
    (fun f hf g hg => ⟨⟨hf.1.add hg.1, hf.2.add hg.2⟩, h.add hf.1 hf.2 hg.1 hg.2⟩)
    (fun a f hf => ⟨⟨hf.1.const_smul a, hf.2.mul_left (f := fun _ => a)⟩, h.smul a hf.1 hf.2⟩)
    (fun f hf g hg => ⟨⟨hf.1.inf hg.1, hf.2.inf hg.2⟩, h.inf hf.1 hf.2 hg.1 hg.2⟩) fun f hf => size_eq f hf.1 hf.2
  exact ⟨c, fun f h h' => eq f ⟨h, h'⟩⟩

theorem eq_of_continuous {c c' : Chart Λ μ} (h : ∀ f, Continuous f → HasCompactSupport f → c f = c' f)
    (hf : Integrable f μ) : c f = c' f := by
  refine eq_of_forall_dist_le fun ε pos => ?_
  obtain ⟨g, supp, le, cont, hg⟩ := hf.exists_hasCompactSupport_integral_sub_le (half_pos pos)
  have near (c : Chart Λ μ) : dist (c f) (c g) ≤ ε / 2 := by rwa [dist_eq_norm, c.norm_sub_eq hf hg]
  linarith [dist_triangle_right (c f) (c' f) (c' g), h g cont supp ▸ near c, near c']

theorem _root_.FontaineMazurTheory.Scales.DepthLimit.exists_chart {ι : Type} {c : Scales ι} {Λs : ι → DepthSpace} (D : c.DepthLimit Λs Λ)
    {φ : ∀ i, (X → ℝ) → Λs i} (h : ∀ i, IsLatticeMap (φ i))
    (lim : ∀ f, Continuous f → HasCompactSupport f →
      Tendsto (fun i => size (φ i f) / c.factor i) c.filter (𝓝 (∫ x, f x ∂μ))) :
    ∃ χ : Chart Λ μ, ∀ f, Continuous f → HasCompactSupport f → D.Lim (fun i => φ i f) (χ f) := by
  have ex (f : X → ℝ) (cont : Continuous f) (supp : HasCompactSupport f) : ∃ δ, D.Lim (fun i => φ i f) δ := by
    obtain ⟨C, hC⟩ := ((lim f cont supp).sub ((lim (f ⊓ 0) (cont.inf continuous_zero) (supp.inf .zero)).const_mul 2)).isBoundedUnder_le
    refine D.exists_lim (C := C) ((eventually_map.1 hC).mono fun i le => ?_)
    have := Depth.norm_sub_eq (φ i f) 0
    rw [sub_zero, size_zero, add_zero] at this
    rwa [(h i).inf cont supp continuous_zero .zero, (h i).zero, ← mul_div_assoc, ← sub_div, ← this,
      div_le_iff₀ (c.factor_pos i)] at le
  choose! ψ hψ using ex
  have : IsLatticeMap ψ :=
    ⟨fun cf sf cg sg => ((hψ _ (cf.add cg) (sf.add sg)).congr (.of_forall fun i => (h i).add cf sf cg sg)).unique
      (D.add (hψ _ cf sf) (hψ _ cg sg)),
    fun a f cf sf => ((hψ (a • f) (cf.const_smul a) (sf.mul_left (f := fun _ => a))).congr
      (.of_forall fun i => (h i).smul a cf sf)).unique (D.smul a (hψ _ cf sf)),
    fun {f g} cf sf cg sg => ((hψ (f ⊓ g) (cf.inf cg) (sf.inf sg)).congr (.of_forall fun i => (h i).inf cf sf cg sg)).unique
      (D.inf (hψ _ cf sf) (hψ _ cg sg))⟩
  obtain ⟨χ, eq⟩ := this.exists_chart fun f cf sf => tendsto_nhds_unique (D.tendsto_size (hψ f cf sf)) (lim f cf sf)
  exact ⟨χ, fun f cf sf => eq f cf sf ▸ hψ f cf sf⟩

end Chart

end FontaineMazurTheory
