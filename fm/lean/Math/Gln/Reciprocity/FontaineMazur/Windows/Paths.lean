import Gln.Reciprocity.FontaineMazur.Windows.Defs
import Gln.Reciprocity.FontaineMazur.Windows.TamePaths

open Filter Topology NumberField IsDedekindDomain Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open Real (exp log)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Window

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ α β : Type} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ} {V : FieldDepths P F}

namespace ReceivesPaths

variable (W : ReceivesPaths X G V) {x y : ℝ → X} {c s : ℝ} {Z : SampleSpace → α} (hx : IsTame x) (hy : IsTame y)

section
include hx

theorem tendsto_norm : Tendsto (fun u => ‖x u‖) W.filter (𝓝 ‖W.point x‖) := by
  simpa [EuclideanCone.inner_self, EuclideanCone.norm_nonneg] using (W.tendsto_inner hx hx).sqrt

theorem norm_eq (h : ∀ u, ‖x u‖ = c) : ‖W.point x‖ = c := tendsto_nhds_unique (W.tendsto_norm hx) (by simp [h])

theorem point_smul (t : ℝ≥0) : W.point (fun u => t • x u) = t • W.point x := by
  have eq {y} (hy : IsTame y) : ⟪W.point fun u => t • x u, W.point y⟫ = t * ⟪W.point x, W.point y⟫ :=
    tendsto_nhds_unique (W.tendsto_inner (hx.smul t) hy)
      (by simpa only [EuclideanCone.inner_smul_left] using (W.tendsto_inner hx hy).const_mul (t : ℝ))
  refine eq_of_norm_sq_add_norm_sq_le_two_mul_inner ?_
  rw [← EuclideanCone.inner_self, ← EuclideanCone.inner_self, eq (hx.smul t), inner_smul_smul,
    EuclideanCone.inner_smul_right, EuclideanCone.inner_comm, eq hx]
  linarith

theorem dependsOnVar (h : ∀ u, DependsOnVar (x u) Z) : DependsOnVar (W.point x) Z := fun g hg => by
  simp only [← W.point_perm hx, h _ g hg]

theorem htLE_point_of_heightLE (h : ∀ u, HeightLE (x u) (c * exp u)) : HtLE (W.point x) c := .of_approx fun ε pos => by
  simpa only [dist_comm (W.point x)] using W.exists_near hx h pos (lt_add_of_pos_right c pos)

include hy

theorem tendsto_dist : Tendsto (fun u => dist (x u) (y u)) W.filter (𝓝 (dist (W.point x) (W.point y))) := by
  simpa [← dist_sq_eq] using ((((W.tendsto_norm hx).pow 2).add ((W.tendsto_norm hy).pow 2)).sub
    ((W.tendsto_inner hx hy).const_mul 2)).sqrt

theorem dist_le (h : ∀ u, dist (x u) (y u) ≤ c) : dist (W.point x) (W.point y) ≤ c := le_of_tendsto' (W.tendsto_dist hx hy) h

theorem inner_le (h : ∀ u, ⟪x u, y u⟫ ≤ c) : ⟪W.point x, W.point y⟫ ≤ c := le_of_tendsto' (W.tendsto_inner hx hy) h

theorem le_inner (h : ∀ u, c ≤ ⟪x u, y u⟫) : c ≤ ⟪W.point x, W.point y⟫ := ge_of_tendsto' (W.tendsto_inner hx hy) h

theorem inner_eq (h : ∀ u, ⟪x u, y u⟫ = c) : ⟪W.point x, W.point y⟫ = c :=
  tendsto_nhds_unique (W.tendsto_inner hx hy) (by simp [h])

theorem point_coneAdd : W.point (fun u => x u ∔ y u) = W.point x ∔ W.point y := by
  have hs := hx.coneAdd hy
  have eq {z} (hz : IsTame z) (h : ∀ u, ⟪z u, x u ∔ y u⟫ = ⟪z u, x u⟫ + ⟪z u, y u⟫) :=
    tendsto_nhds_unique ((W.tendsto_inner hz hs).congr h) ((W.tendsto_inner hz hx).add (W.tendsto_inner hz hy))
  refine eq_coneAdd_of_inner_eq_add (eq hs fun u => ?_) (eq hx fun u => ?_) (eq hy fun u => ?_)
  · rw [EuclideanCone.inner_self, norm_coneAdd_sq_eq_inner_add_inner]
  · rw [inner_self_coneAdd, EuclideanCone.inner_self]
  · rw [coneAdd_comm, inner_self_coneAdd, EuclideanCone.inner_self, add_comm]

variable {𝔭 : HeightOneSpectrum (𝓞 F)} (hs : 0 ≤ s)
include hs

theorem pairing_le (h : ∀ u, conePairing 𝔭 (s * exp u) (x u) (y u) ≤ c * exp u) :
    pairing (s • V 𝔭) (W.point x) (W.point y) ≤ c :=
  le_of_tendsto' (W.tendsto_pairing hx hy 𝔭 hs) fun u => (div_le_iff₀ (Real.exp_pos u)).2 (h u)

theorem le_pairing (h : ∀ u, c * exp u ≤ conePairing 𝔭 (s * exp u) (x u) (y u)) :
    c ≤ pairing (s • V 𝔭) (W.point x) (W.point y) :=
  ge_of_tendsto' (W.tendsto_pairing hx hy 𝔭 hs) fun u => (le_div_iff₀ (Real.exp_pos u)).2 (h u)

theorem tendsto_pairing_prime {p : ℕ} (hp : p.Prime) :
    Tendsto (fun u => ∑ 𝔭 ∈ primeSupport (p : 𝓞 F), conePairing 𝔭 (s * 𝔭.ord (p : F) * exp u) (x u) (y u) / exp u)
      W.filter (𝓝 (pairing (s • P p) (W.point x) (W.point y))) := by
  have nonneg (𝔭 : HeightOneSpectrum (𝓞 F)) : 0 ≤ s * 𝔭.ord (p : F) := mul_nonneg hs (by simpa using 𝔭.ord_algebraMap_nonneg (K := F) p)
  simp only [← V.sum_eq hp, Finset.smul_sum, smul_smul]
  rw [pairing_sum_depth (fun 𝔭 _ => smul_nonneg (nonneg 𝔭) (V.nonneg 𝔭))
    fun 𝔭 _ 𝔮 _ ne => Depth.smul_inf_smul_eq_zero (V.disjoint ne) (nonneg 𝔭) (nonneg 𝔮)]
  exact tendsto_finsetSum _ fun 𝔭 _ => W.tendsto_pairing hx hy 𝔭 (nonneg 𝔭)

theorem congruentMod (h : ∀ u z, conePairing 𝔭 (s * exp u) z (x u) = conePairing 𝔭 (s * exp u) z (y u)) :
    CongruentMod (s • V 𝔭) (W.point x) (W.point y) := by
  have hδ := smul_nonneg hs (V.nonneg 𝔭)
  have eq {z} (hz : IsTame z) : pairing (s • V 𝔭) (W.point z) (W.point x) = pairing (s • V 𝔭) (W.point z) (W.point y) :=
    tendsto_nhds_unique (W.tendsto_pairing hz hx 𝔭 hs) (by simpa only [h] using W.tendsto_pairing hz hy 𝔭 hs)
  have := defect_nonneg hδ (W.point y) (W.point x)
  rw [defect, eq hy, pairing_self hδ] at this
  rw [congruentMod_iff_defect hδ, defect, ← eq hx, pairing_self hδ]
  linarith

end

theorem point_zero : W.point (fun _ => 0) = 0 := EuclideanCone.norm_eq_zero.1 (W.norm_eq isTame_zero (by simp))

omit [Fintype ι] [DecidableEq ι] in
theorem point_coneSum {x : ι → ℝ → X} (h : ∀ i, IsTame (x i)) (s : Finset ι) :
    W.point (fun u => coneSum s (x · u)) = coneSum s fun i => W.point (x i) := by
  simp only [coneSum]
  induction s.toList with
  | nil => exact W.point_zero
  | cons i l ih => exact (W.point_coneAdd (h i) (.foldr h l)).trans (congrArg _ ih)

theorem point_info (hZ : IsLocal Z) : W.point (fun _ => info X Z) = info _ Z := by
  obtain ⟨I, hI⟩ := id hZ
  have le := (W.dependsOnVar (isTame_info Z) fun _ => dependsOnVar_info hZ).inner_le_inner_condProj
    (EntropyCone.point _ (.block 1 I))
  rw [← info_eq_condProj hI, Registers.entropyCone_point, ← W.point_const,
    W.inner_eq (c := entropy Z) (isTame_point _) (isTame_info Z) fun _ => by
      rw [← norm_info_sq (X := X) hZ, info_eq_condProj hI, inner_condProj_self]] at le
  refine (eq_of_norm_sq_add_norm_sq_le_two_mul_inner ?_).symm
  rw [W.norm_eq (isTame_info Z) fun _ => rfl, norm_info_sq hZ, norm_info_sq hZ]
  linarith

theorem exists_opposite {o : RealFiltration G.Sub} (h : IsOppositeInfo Z o) :
    ∃ o' : X, IsOppositeInfo Z o' ∧ W.point (fun _ => o') = o := by
  obtain ⟨g, I, eq, rfl⟩ := h
  exact ⟨_, ⟨g, I, eq, rfl⟩, (W.point_perm (isTame_point _) g).trans (congrArg _ (W.point_const _))⟩

include W in
theorem htLE_info (hZ : IsLocal Z) : HtLE (info (RealFiltration G.Sub) Z) 0 :=
  W.point_info hZ ▸ W.htLE_point_of_heightLE (isTame_info Z) fun _ => by simpa using heightLE_info_zero Z

include W in
theorem htLE_opposite {o : RealFiltration G.Sub} (h : IsOppositeInfo Z o) : HtLE o 0 := by
  obtain ⟨o, ho, rfl⟩ := W.exists_opposite h
  exact W.htLE_point_of_heightLE (isTame_opposite ho) fun _ => by simpa using ho.heightLE

include hx in
theorem isCentered (hZ : IsLocal Z) (h : ∀ u, DependsOnVar (x u) Z) : IsCentered (W.point x) := by
  have dep : ∀ᶠ I in atTop, ∀ u, DependsOnVar (x u) (pattern I) :=
    hZ.eventually_comp_pattern.mono fun I eq u => (h u).mono (eq ▸ fun _ _ e => congrArg (Z ∘ ofPattern I) e)
  have := hx.centered
  refine ⟨W.onSites hx dep.exists.choose_spec, W.mean_eq hx, subset_closure (dep.mono fun I h => ?_)⟩
  rw [← W.point_const, ← W.point_const]
  exact tendsto_nhds_unique ((W.tendsto_inner hx (isTame_point _)).add (W.tendsto_inner hx (isTame_point _)))
    (tendsto_const_nhds.congr fun u => Eq.symm (by simpa only [info_pattern, Splits] using splits_oppositeInfo (h u)))

end ReceivesPaths

end FontaineMazurTheory.Window
