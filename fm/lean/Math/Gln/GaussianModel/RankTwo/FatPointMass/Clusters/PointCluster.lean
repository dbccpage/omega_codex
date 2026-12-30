import Gln.GaussianModel.RankTwo.FatPointMass.Clusters.LatticeCells
import Gln.GaussianModel.RankTwo.FatPointMass.Clusters.Digits
import Gln.GaussianModel.RankTwo.Points.Rows.DiscModule
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Hull

noncomputable section
namespace RankTwoForms.Mass.Discs
open GaussianFoundations Maass Points Lattices Finset Filter Topology Function
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W) {δ : ℝ} (c : Cells δ) (ρ : ℕ)

theorem crossing_injective (p : RayPrime) : Injective fun a : _ × _ × _ => crossing p a.1 a.2.1 a.2.2 := by
  rintro ⟨Λ, y, x⟩ ⟨Λ', y', x'⟩ e
  obtain ⟨a, b⟩ := Prod.ext_iff.1 e
  obtain rfl : Λ = Λ' := by simpa only [crossing, rowBasis, mk_mul_ofInt, mk_basis] using congrArg ((↑) : G → Lattices.Lat) a
  obtain rfl : y = y' := by simpa using congrArg (IntMat.mat · 0 1) (mul_right_cancel (ofInt_injective (mul_left_cancel a)))
  simpa [crossing, div_eq_mul_inv, intEmb] using b

theorem exists_cell (Λ : F.I → Lattices.Lat) : ∃ k, ∀ᶠ i in F.𝒰, c.cell (Λ i) = k := Ultrafilter.eventually_exists_iff.1 (by simp)

def cellOf (Λ : F.I → Lattices.Lat) : c.ι := (exists_cell F c Λ).choose

def clusterAt (k : c.ι) (x : F.I → ℕ) : Weight F.Pt :=
  ((given F.lattice {Λ | cellOf F c Λ = k}).prod (F.slope.prod F.slope)).map fun a => F.point a.1 a.2.1 (inDisc F ρ x a.2.2)

instance (k x) : (clusterAt F c ρ k x).IsMean := inferInstanceAs (Weight.map _ _).IsMean

def cluster (z : F.Pt) : Weight F.Pt :=
  clusterAt F c ρ (cellOf F c fun i => (z i).1) fun i => (invFun (fun a : _ × _ × _ => crossing (F.p i) a.1 a.2.1 a.2.2) (z i)).2.2

instance (z) : (cluster F c ρ z).IsMean := inferInstanceAs (clusterAt ..).IsMean

theorem cluster_point (Λ y x) : cluster F c ρ (F.point Λ y x) = clusterAt F c ρ (cellOf F c Λ) x := by
  unfold cluster; congr 2 <;> funext i
  · simp only [crossing, rowBasis, mk_mul_ofInt, mk_basis]
  · exact congrArg (·.2.2) (leftInverse_invFun (crossing_injective _) (Λ i, y i, x i))

theorem mean_clusterAt (x : c.ι → F.I → ℕ) {Φ : F.Pt → ℝ} (b : Bdd Φ) : (F.lattice fun Λ => clusterAt F c ρ (cellOf F c Λ) (x (cellOf F c Λ)) Φ) =
    F.lattice fun Λ => F.slope fun y => F.slope fun t => Φ (F.point Λ y (inDisc F ρ (x (cellOf F c Λ)) t)) :=
  mean_given _ _ (fun k Λ => F.slope fun y => F.slope fun t => Φ (F.point Λ y (inDisc F ρ (x k) t))) (by fun_prop)

theorem mean_cluster {Φ : c.ι → _ → _ → _ → ℝ} {φ : F.I → c.ι → Lattices.Lat → ℕ → ℕ → ℝ}
    (t : ∀ k (Λ : F.I → _) (y x : F.I → _), Tendsto (fun i => φ i k (Λ i) (y i) (x i)) F.𝒰 (𝓝 (Φ k Λ y x))) {C} (b : ∀ k Λ y x, |Φ k Λ y x| ≤ C) :
    (F.lattice fun Λ₀ => F.slope fun x => given F.lattice {Λ | cellOf F c Λ = cellOf F c Λ₀} fun Λ => F.slope fun y => F.slope fun t =>
      Φ (cellOf F c Λ₀) Λ y (inDisc F ρ x t)) = F.lattice fun Λ => F.slope fun y => F.slope (Φ (cellOf F c Λ) Λ y) := by
  have m {P} {w : Weight P} [w.IsMean] {f} := w.abs_le_const (f := f) (c := C)
  have t (Λ : F.I → _) (y x : F.I → _) : Tendsto (fun i => φ i (c.cell (Λ i)) (Λ i) (y i) (x i)) F.𝒰 (𝓝 (Φ (cellOf F c Λ) Λ y x)) :=
    (t ..).congr' ((exists_cell F c Λ).choose_spec.mono fun i e => by simp only [e]; rfl)
  refine (F.slope.comm (F.lattice.map (cellOf F c)) fun x k => given F.lattice {Λ | cellOf F c Λ = k} fun Λ => F.slope fun y => F.slope fun t =>
    Φ k Λ y (inDisc F ρ x t)).symm.trans ((F.slope.congr fun x =>
      mean_given _ _ (fun k Λ => F.slope fun y => F.slope fun t => Φ k Λ y (inDisc F ρ x t)) fun _ => ⟨C, fun _ => m fun _ => m fun _ => b ..⟩).trans ?_)
  have lim {f : F.I → _ → ℕ → ℕ → ℝ} {Φ : _ → _ → _ → ℝ} (t : ∀ (Λ : F.I → _) (y x : F.I → _), Tendsto (fun i => f i (Λ i) (y i) (x i)) F.𝒰 (𝓝 (Φ Λ y x)))
      (b : ∀ Λ y x, |Φ Λ y x| ≤ C) : Tendsto (fun i => haar fun Λ => slopes (F.p i) fun y => slopes (F.p i) (f i Λ y)) F.𝒰
        (𝓝 (F.lattice fun Λ => F.slope fun y => F.slope (Φ Λ y))) :=
    Weight.tendsto_ultralimit₃ _ (fun Λ => Weight.tendsto_ultralimit₃ _ (fun y => Weight.tendsto_ultralimit₃ _ (t Λ y) ⟨C, b Λ y⟩) ⟨C, fun _ => m (b _ _)⟩) ⟨C, fun _ => m fun _ => m (b _ _)⟩
  refine tendsto_nhds_unique_of_eventuallyEq (Weight.tendsto_ultralimit₃ (fun i => slopes (F.p i))
    (f := fun i x => haar fun Λ => slopes (F.p i) fun y => slopes (F.p i) fun t => φ i (c.cell Λ) Λ y (splice ((F.p i).1 ^ ρ) x t))
    (fun x => lim (fun Λ y s => t Λ y (inDisc F ρ x s)) fun _ _ _ => b ..) ⟨C, fun _ => m fun _ => m fun _ => m fun _ => b ..⟩)
    (lim (f := fun i Λ => φ i (c.cell Λ) Λ) t fun _ _ _ => b ..) ((F.tendsto.eventually_ge_atTop ρ).mono fun i l => ?_)
  exact (Weight.IsFinite.comm _ haar _).symm.trans (haar.congr fun Λ => (Weight.IsFinite.comm ..).trans (Weight.congr _ fun y => slopes_splice l _))

theorem hull_le_cluster {K : Lin} [Ranked K] {A : F.Pt → K.Sub Unit} (N) {n : ℕ} {r e M Λ : ℝ} (hn : 0 < n) (hM : 0 < M) (hΛ : 0 < Λ) (rank : ∀ z, exc N (A z) ≤ r)
    (h : ∀ X : _ → Fin n → F.I → ℕ, (∀ Λ, Pairwise fun a b => Differ F 0 (X Λ a) (X Λ b)) → ∀ J,
      F.w.share A J ≤ (∑ j, F.lattice fun Λ => F.slope fun y => F.slope fun t => exc J (A (F.point Λ y (inDisc F ρ (X Λ j) t)))) / n + e) :
    F.w.hull Λ N A / Λ ≤ (F.w fun z => (cluster F c ρ z).hull M N A) / M + (Fintype.card c.ι * n * M * r / Λ + e) := by
  refine le_of_forall_pos_le_add fun ε o => ?_
  obtain ⟨γ, g, small⟩ := exists_pos_mul_lt o (Fintype.card c.ι * n / Λ + 2 / M)
  let H k x := (clusterAt F c ρ k x).hull M N A
  choose X low d using fun k => exists_differ F (Fin n) 0 (F.slope.frequently_lt_const (f := H k) (lt_add_of_pos_right _ g)
    (.of_mem fun _ => ⟨Weight.hull_nonneg _ _ _, Weight.hull_le_rk ..⟩))
  choose J _ cost using fun k j => (clusterAt F c ρ k (X k j)).exists_lt_of_hull_lt (lt_add_of_pos_right (H k (X k j)) g)
  let I := univ.inf (uncurry J)
  have a : exc N I ≤ ∑ _a : c.ι × Fin n, (M * r + γ) := (Rows.exc_inf_le_sum₂ ..).trans <| sum_le_sum fun ⟨k, j⟩ _ => by
    have := (Weight.hull_le_mul (clusterAt F c ρ k (X k j)) M N A).trans (mul_le_mul_of_nonneg_left (Weight.le_const _ rank) hM.le)
    have := mul_nonneg hM.le ((clusterAt F c ρ k (X k j)).share_nonneg A (J k j))
    dsimp only [uncurry]; linarith [cost k j]
  have b j : (F.lattice fun Λ => F.slope fun y => F.slope fun t => exc I (A (F.point Λ y (inDisc F ρ (X (cellOf F c Λ) j) t)))) ≤
      F.lattice fun Λ => (F.slope (H (cellOf F c Λ)) + 2 * γ) / M := by
    rw [← mean_clusterAt F c ρ (X · j) (Φ := fun z => exc I (A z)) (by fun_prop)]
    refine (F.lattice.map (cellOf F c)).mono (f := fun k => (clusterAt F c ρ k (X k j)).share A I) (g := fun k => (F.slope (H k) + 2 * γ) / M)
      (fun k => (le_div_iff₀' hM).2 ?_) (.of_finite _) (.of_finite _)
    grw [show I ≤ J k j from inf_le (mem_univ (k, j))]
    linarith [cost k j, low k j, exc_nonneg N (J k j)]
  grw [F.w.hull_le Λ N A I, a, h (fun Λ => X (cellOf F c Λ)) (fun _ => d _) I, sum_le_sum fun j _ => b j, ← small]
  refine le_of_eq ?_
  simp [F.w_apply, cluster_point, H]; field_simp; ring

end RankTwoForms.Mass.Discs
