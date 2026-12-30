import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.PassiveFactor.Semicontinuity
import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Lemmas

namespace SteinbergForms.Factor.Koszul

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam MeasureTheory Filter Topology MulOpposite
open SteinbergRankThree (AdicField ℓ Bop)
open scoped NNReal

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {P Γ H ι κ : Type} [Fintype ι] [Fintype κ]

theorem almost_of_closure {A B : Submodule (Bop K)ᵐᵒᵖ (ι → Bop K)} (h : ↑A ⊆ closure (B : Set (ι → Bop K))) : Almost A B :=
  almost_iff_le.2 fun v m => by
    obtain ⟨x, b, t⟩ := mem_closure_iff_seq_limit.1 (h m)
    have := dim_columns_le_of_tendsto (M := B.prod ⊤) (d := dim B) (Φ := .coprod .id (.toSpanSingleton _ _ v))
      (Ψ := fun n => .coprod .id (.toSpanSingleton _ _ (x n))) (fun s _ u => ((tendsto_pi_nhds.1 t u).mul_const s.2.unop).const_add (s.1 u))
      fun n => dim_mono (Submodule.map_le_iff_le_comap.2 fun s (m : s ∈ B.prod ⊤) => B.add_mem m.1 (B.smul_mem _ (b n)))
    rw [LinearMap.coprod_map_prod, Submodule.map_id] at this
    exact almost_iff_le.1 (Almost.of_dim_le (by simp [dim_eq_rk_colSpan]) (this.trans (by simp))) (Submodule.mem_sup_right ⟨1, by simp⟩)

variable [AdicField σ K] [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsLamination P Γ H]
  {L : Label K P Γ H} {j : Cocycle σ P Γ} {ρ : σ → H → P → ℝ≥0}

variable (L) in
theorem exists_points (w : IsMetric ρ) (k : j.Keeps ρ) : ∃ S : Finset P, ∀ s ∈ L.sections j, (∀ z : S, s z = 0) → s = 0 := by
  obtain ⟨S, C, h⟩ := L.exists_jets_control w k isOpen_univ (by simpa using L.nonempty)
  exact ⟨S, fun s m e => Cuts.eq_zero_of_le w.1 fun t => by simpa using h s m (t - C) fun z m => by rw [e ⟨z, m⟩, mul_zero, norm_zero]; positivity⟩

theorem dim_ne_top (w : IsMetric ρ) (k : j.Keeps ρ) {A} (l : A ≤ L.sections j) : dim A ≠ ⊤ := by
  obtain ⟨S, h⟩ := exists_points L w k
  simp [← dim_map_eq (A := A) (f := .pi fun z : S => L.jetAt z) fun s m e => h s (l m) (congrFun e), dim_eq_rk_colSpan]

theorem sum_dim_le (w : IsMetric ρ) (k : j.Keeps ρ) {A N : ι → L.Sub} {M : L.Sub} (θ : κ → L.End) (l : ∀ i, A i ⊔ N i ≤ L.sections j)
    (h : ∀ G : ι → L.Fun, (∀ i, G i ∈ A i) → G ∈ closure {G | ∃ F : κ → L.Fun, (∀ c, F c ∈ M) ∧ ∀ i, G i - ∑ c, θ c (F c) ∈ N i}) :
    ∑ i, dim ((A i).map (N i).mkQ) ≤ Fintype.card κ * dim M := by
  obtain ⟨S, z⟩ := exists_points L w k
  let f : (ι → L.Fun) →ₗ[(Bop K)ᵐᵒᵖ] ι × S → Bop K := .pi fun p => L.jetAt p.2 ∘ₗ .proj p.1
  let B := (Submodule.pi .univ fun _ : κ => M).map (.pi fun _ : ι => ∑ c, θ c ∘ₗ .proj c) ⊔ .pi .univ N
  have c : Submodule.pi .univ (fun i => A i ⊔ N i) ≤ B.topologicalClosure := fun G m => by
    choose x a y b e using fun i => Submodule.mem_sup.1 (m i trivial)
    refine (funext e : x + y = G) ▸ add_mem (closure_mono ?_ (h x a)) (B.le_topologicalClosure (Submodule.mem_sup_right fun i _ => b i))
    exact fun G ⟨F, a, b⟩ => Submodule.mem_sup.2 ⟨_, ⟨F, fun c _ => a c, rfl⟩, _, fun i _ => b i, by ext1; simp⟩
  have := (almost_of_closure (A := .map f _) (B := B.map f) ((Set.image_mono c).trans (image_closure_subset_closure_image
    (continuous_pi fun p => (Jets.continuous_eval _).comp (continuous_apply _))))).dim_le
  grw [dim_map_eq (A := .pi .univ fun i => A i ⊔ N i) (f := f) fun G m e => funext fun i => z _ (l i (m i trivial)) fun z => congrFun e (i, z), dim_map_le f B, dim_sup_le, dim_map_le] at this
  simp only [dim_pi, ← dim_quot_add_eq_sup, Finset.sum_add_distrib] at this
  simpa using ENNReal.le_of_add_le_add_right (ENNReal.sum_ne_top.2 fun i _ => dim_ne_top w k (le_sup_right.trans (l i))) this

end SteinbergForms.Factor.Koszul
