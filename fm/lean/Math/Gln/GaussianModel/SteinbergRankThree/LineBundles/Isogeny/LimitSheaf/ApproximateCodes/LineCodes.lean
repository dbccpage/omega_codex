import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.ApproximateCodes.CosetSums
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit.Average
open Function Finset
open LinearMap (funLeft ker)
open scoped UpperHalfPlane BigOperators
variable {R V ι α β Ω : Type} [Ring R] [AddCommGroup V] [Module R V] [Module ℂ V] [EmbedsInFiniteFree R V] [HasDim R] [Algebra ℂ R] [IsScalarTower ℂ R V]
  {τ : Bool → ℍ} {ν : ℕ} {W : Presheaf R V τ ι} {P : Submodule ℚ ℂ} {r ε : ℝ} (w : Window ι τ ν P) (rank : Even W P r)
include rank

theorem Window.excess_top_le [Finite α] [AddCommGroup Ω] [Fintype Ω] {h : Ω → Bool → ι → ℂ} (cyc : Cycle τ ν h) {o : α → Bool → ι → ℂ}
    (holds : ∀ j, w.Holds (o j)) (pos : α → Ω → Bool → ι → ℂ) (eq : ∀ j ω, pos j ω = (ν : ℂ)⁻¹ • o j + h ω) (σ : α × Ω ≃ β)
    (μ : α → Ω → ℂ) (nz : ∀ j ω, μ j ω ≠ 0) {Y : Submodule R (α → vectors W w.Φ)} (U : w.A → Submodule R (β → V))
    (fibre : ∀ x, ∀ u ∈ U x, ∀ j ω, u (σ (j, ω)) ∈ W.fibre (x.1.lift + pos j ω))
    (write : ∀ x, ∀ u ∈ U x, ∀ v : α → vectors W w.Φ, (∀ j, (v j).1 = ∑ ω, (μ j ω)⁻¹ • delta τ (x.1.lift + pos j ω) (u (σ (j, ω)))) → v ∈ Y)
    (bound : 𝔼 x, (r * Nat.card β - realDim (U x)) ≤ r * Fintype.card Ω * ε) : excess ⊤ Y ≤ (Nat.card α * w.gap + ε) * realDim (vectors W w.Φ) := by
  have := Finite.of_equiv _ σ
  have := Fintype.ofFinite β
  refine w.excess_le rank cyc holds pos eq σ μ nz (fun x => .pi .univ fun p => W.fibre (pt τ (x.1.lift + uncurry pos (σ.symm p))).lift) U
    (fun x v _ => ⟨fun p => uncurry μ (σ.symm p) • (v (σ.symm p).1).1 _, fun p _ => Submodule.smul_of_tower_mem _ _ ((v _).2.1 _), by simp⟩)
    fibre write (bound.trans_eq' (expect_congr rfl fun x _ => ?_))
  rw [excess_of_ge, realDim_pi, sum_congr rfl fun p _ => rank _ (w.lies _)]
  · simp [mul_comm]
  · intro p _
    simpa [uncurry, eq, add_assoc, add_comm (pt τ (h _))] using holds (σ.symm p).1 _ (w.torsion x.2 (cyc.torsion (σ.symm p).2))
  · intro u m p _
    simp only [SetLike.mem_coe, W.fibre_eq (same_iff.2 (pt_lift (pt τ _)))]
    simpa [uncurry] using fibre x u m (σ.symm p).1 (σ.symm p).2

variable [NeZero ν] {f : Bool} {s : ι → ℤ} {i : ι} {d : ℕ} (c : ℂ) {y : α → ℂ} {k : Fin d → α} (cop : IsCoprime (ν : ℤ) (s i))
  (flat : W.NearlyFlat P r f s (r * ν ^ 2 * ε)) (apart : Apart (τ f) (y ∘ k)) (per : ∀ p, period (τ f) p ∈ P) (mem : ∀ j, y j ∈ P)
  (holds : ∀ j, w.Holds (along f s (y j)))
include cop flat apart per mem holds

theorem Window.kernel_le [Finite α] (p : 0 ≤ r * ν ^ 2 * ε) :
    realDim ((mean ν W).code (vectors W w.Φ) f s d c y ⊓ ker (funLeft R _ k)) ≤ (Nat.card α * w.gap + ε) * realDim (vectors W w.Φ) := by
  rw [← excess_bot]
  refine w.excess_le rank (cycle_line cop) holds _ (fun _ => along_spot) (.refl _) (fun j => weight (τ f) d c (y j)) (by simp)
    (fun x => (W.Γ f x.1.lift s (ν ^ 2 * d) (ν * c) ⊓ ker (funLeft R V fun p : _ × Fin ν × Fin ν => spot (τ f) (y (k p.1)) p.2)).map
      (funLeft R V fun p => spot (τ f) (y p.1) p.2)) ⊥ (fun x v m => ?_) (by simp) ?_ (expect_le univ_nonempty fun x _ => ?_)
  · obtain ⟨φ, h, e⟩ := (Invariant.mem_code ..).1 m.1
    obtain ⟨ψ, h, l⟩ := exists_read h x.1.lift
    have z j : v (k j) = 0 := congrFun m.2 j
    exact ⟨_, ⟨ψ, ⟨h, funext fun p => by simp [l, e, z]⟩, rfl⟩, by simp [l, e]⟩
  · rintro x _ (rfl : _ = 0) v e
    exact funext fun j => by simpa using e j
  · have := (flat (ν ^ 2 * d) (ν * c) (w.lies (w.subset x.2)) (fun p : _ × _ => div_mem (add_mem (mem (k p.1)) (per _))) (apart_spot (ν := ν) apart)).1
    simp only [Pi.bot_apply, excess_bot, Fintype.card_prod, Fintype.card_fin, ← sq, Nat.cast_pow]
    exact ENNReal.toReal_le_of_le_ofReal p ((dim_map_le ..).trans (this.trans (by simp [← sq, mul_comm (d : ℝ)])))

theorem Window.image_le :
    excess ⊤ (((mean ν W).code (vectors W w.Φ) f s d c y).map (funLeft R _ k)) ≤ (Nat.card (Fin d) * w.gap + ε) * realDim (vectors W w.Φ) := by
  refine w.excess_top_le rank (cycle_line cop) (fun j => holds (k j)) _ (fun _ => along_spot) (.refl _) (fun j => weight (τ f) d c (y (k j))) (by simp)
    (fun x => (W.Γ f x.1.lift s (ν ^ 2 * d) (ν * c)).map (funLeft R V fun p => spot (τ f) (y (k p.1)) p.2)) ?_ ?_ (expect_le univ_nonempty fun x _ => ?_)
  · rintro x _ ⟨ψ, h, rfl⟩ j ω
    exact W.mem_fibre _ h
  · rintro x _ ⟨ψ, h, rfl⟩ v e
    refine ⟨fun j => ⟨fibreMean (τ f) ν d c (fun y => delta τ (x.1.lift + along f s y) (ψ y)) (y j),
      sum_mem fun ω _ => Submodule.smul_of_tower_mem _ _ (delta_mem_vectors ?_ (W.mem_fibre (spot (τ f) (y j) ω) h))⟩,
      (Invariant.mem_code ..).2 ⟨_, write_mem h, fun _ => rfl⟩, funext fun j => Subtype.ext (e j).symm⟩
    rw [← spot, along_spot, ← add_assoc, add_right_comm, map_add, map_add, pt_lift]
    exact holds j _ (w.torsion x.2 (smul_pt_spot ω))
  · have := (flat (ν ^ 2 * d) (ν * c) (w.lies (w.subset x.2)) (fun p : _ × _ => div_mem (add_mem (mem (k p.1)) (per _))) (apart_spot (ν := ν) apart)).2
    exact sub_le_comm.1 (this.trans' (by simp [← sq, mul_comm (d : ℝ)]))
