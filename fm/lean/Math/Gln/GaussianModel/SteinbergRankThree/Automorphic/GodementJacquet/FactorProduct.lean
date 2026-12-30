import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.FunctionalEquations
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.LocalTestFunctions
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.ProductKernels

noncomputable section

namespace SteinbergRankThree.Analysis.Standard

open Filter Topology Set Function MeasureTheory BoundedContinuousFunction Exchange

variable [Datum] {ι : Type} [Fintype ι]

theorem continuous_pair_twist {P : ι → Local} {A : ∀ i, (P i).G → ℂ} (a : ∀ i, Integrable (A i)) (F : (∀ i, (P i).G) →ᵇ ℂ) (x y) :
    Continuous fun t : ι → ℝ => pair (fun i g => A i g * (‖reducedNorm₂ g.1‖ : ℂ) ^ (t i * Complex.I)) fun g => F (x * g * y) := by
  have j := integrable_mul a (F.compContinuous ⟨(x * · * y), by fun_prop⟩)
  have c : Continuous fun z : (ι → ℝ) × ∀ i, (P i).G => ∏ i, (‖reducedNorm₂ (z.2 i).1‖ : ℂ) ^ (z.1 i * Complex.I) :=
    continuous_finsetProd _ fun i _ => .cpow (by fun_prop) (by fun_prop) (by simp)
  simp only [pair, Finset.prod_mul_distrib, mul_right_comm _ _ (F _)]
  exact continuous_of_dominated (fun t => j.1.mul (c.comp (.prodMk_right t)).aestronglyMeasurable)
    (by simp [Complex.norm_cpow_eq_rpow_re_of_pos]) j.norm (.of_forall fun g => (c.comp (.prodMk_left g)).const_mul _)

variable {P : ι → Local} (F : (∀ i, (P i).G) →ᵇ ℂ)

theorem acts_of_dense (int : ∀ i χ Φ, (P i).IsTest Φ → Integrable (dual (P i).e χ (-5) Φ)) {θ : ∀ i, Char (P i).K}
    (d : Dense {t : ι → ℝ | ∃ c, Acts F (fun i => twist (θ i) (t i)) c}) {Ψ : ∀ i, Alg (P i).K → ℂ} (T : ∀ i, (P i).IsTest (Ψ i))
    (n : pair (fun i => direct (θ i) (-5) (Ψ i)) F ≠ 0) : ∃ c, Acts F θ c := by
  refine ⟨pair (fun i => dual (P i).e (θ i) (-5) (Ψ i)) F / pair (fun i => direct (θ i) (-5) (Ψ i)) F, fun Φ U x y => ?_⟩
  have a {Φ : ∀ i, Alg (P i).K → ℂ} (T : ∀ i, (P i).IsTest (Φ i)) := continuous_pair_twist (fun i => (T i).integrable_direct (θ i) (-5)) F
  have b {Φ : ∀ i, Alg (P i).K → ℂ} (T : ∀ i, (P i).IsTest (Φ i)) := continuous_pair_twist (fun i => int i (θ i) _ (T i)) F
  simp only [← direct_add, ← dual_add, ← direct_twist, ← dual_twist] at a b
  rw [div_mul_eq_mul_div, eq_div_iff n]
  simpa [pair] using congrFun (((b U x y).fun_mul (a T 1 1)).ext_on d ((b T 1 1).fun_mul (a U x y)) fun t ⟨c, h⟩ => by
    simp only [pair, h _ U, h _ T]; ring) 0

theorem continuous_factor (int : ∀ i χ Φ, (P i).IsTest Φ → Integrable (dual (P i).e χ (-5) Φ)) {Γ : (∀ i, Char (P i).K) → ℂ}
    (h : ∀ θ, Acts F θ (Γ θ)) {θ : ∀ i, Char (P i).K}
    {Ψ : ∀ i, Alg (P i).K → ℂ} (T : ∀ i, (P i).IsTest (Ψ i)) {u : ι → ℝ} (n : pair (fun i => direct (twist (θ i) (u i)) (-5) (Ψ i)) F ≠ 0) :
    ContinuousAt (fun t : ι → ℝ => Γ fun i => twist (θ i) (t i)) u := by
  have a := continuous_pair_twist (fun i => (T i).integrable_direct (θ i) (-5)) F 1 1
  have b := continuous_pair_twist (fun i => int i (θ i) _ (T i)) F 1 1
  simp only [← direct_add, ← dual_add, ← direct_twist, ← dual_twist, one_mul, mul_one] at a b
  refine (b.continuousAt.div a.continuousAt n).congr ((a.continuousAt.eventually_ne n).mono fun t n => (div_eq_iff n).2 ?_)
  simpa [pair] using h (fun i => twist (θ i) (t i)) _ T 1 1

variable [DecidableEq ι]

theorem solves_update (int : ∀ i χ Φ, (P i).IsTest Φ → Integrable (dual (P i).e χ (-5) Φ)) {Γ : (∀ i, Char (P i).K) → ℂ}
    (h : ∀ θ, Acts F θ (Γ θ)) (y : ∀ i, Char (P i).K) {Ψ : ∀ i, Alg (P i).K → ℂ} (S : ∀ i, (P i).IsTest (Ψ i)) {b : ∀ i, (P i).G → ℝ}
    (e : ∀ i, direct (y i) (-5) (Ψ i) = fun g => (b i g : ℂ)) (p : 0 ≤ b) (o : ∀ i, ∫ g, b i g = 1) {U : ∀ i, Set (P i).G} (u : ∀ i, 1 ∈ U i)
    (s : ∀ {i g}, b i g ≠ 0 → g ∈ U i) (one : ∀ g : ∀ i, (P i).G, (∀ i, g i ∈ U i) → ‖F g - F 1‖ ≤ ‖F 1‖ / 2) (i)
    (ne : ∀ {z}, ‖z - F 1‖ ≤ ‖F 1‖ / 2 → z ≠ 0) : (P i).Solves fun χ => Γ (update y i χ) := by
  obtain ⟨F₁, f, n⟩ := exists_slice_near F p o (1 : (P i).G) fun g a b => one g fun j => by
    obtain rfl | n := eq_or_ne j i
    exacts [a ▸ u j, s (b j n)]
  obtain ⟨F₂, g, -⟩ := exists_slice F (fun j => int j (y j) _ (S j)) i
  refine ⟨F₁, F₂, ne n, fun χ Φ t => ?_⟩
  have t := (forall_update_iff Ψ fun j => (P j).IsTest).2 ⟨t, fun j _ => S j⟩
  replace f := f _ (fun j => (t j).integrable_direct (update y i χ j) (-5)) fun j n => by rw [update_of_ne n, update_of_ne n, e]
  replace g := g _ (fun j => int j (update y i χ j) _ (t j)) fun j n => by rw [update_of_ne n, update_of_ne n]
  simp only [update_self] at f g
  simpa only [← f, ← g, pair, one_mul, mul_one] using h (update y i χ) _ t 1 1

theorem double_near {b : ∀ i, (P i).G → ℝ} (p : 0 ≤ b) (o : ∀ i, ∫ g, b i g = 1) {z r}
    (near : ∀ g h : ∀ i, (P i).G, (∀ i, b i (g i) ≠ 0) → (∀ i, b i (h i) ≠ 0) → ‖F (g * h) - z‖ ≤ r) : ‖double F (b · ·) (b · ·) - z‖ ≤ r := by
  have a (i) : Integrable (b i · : _ → ℂ) := (integrable_of_integral_eq_one (o i)).ofReal
  obtain ⟨H, k⟩ := exists_bounded (A := (b · ·)) (.fintype_prod_dep a) (F.compContinuous ⟨fun z : (∀ i, (P i).G) × ∀ i, (P i).G => z.1 * z.2, continuous_mul⟩)
  have := pair_near p o H (z := z) (r := r) fun g x => by
    rw [k]; exact pair_near p o (F.compContinuous ⟨(g * ·), continuous_const_mul g⟩) fun h => near g h x
  have e := double_eq F ∅ a a
  simp only [Finset.piecewise_empty, mul_one] at e
  rw [funext k] at this
  rw [e]; exact this

theorem continuous_update (int : ∀ i χ Φ, (P i).IsTest Φ → Integrable (dual (P i).e χ (-5) Φ)) {Γ : (∀ i, Char (P i).K) → ℂ} (h : ∀ θ, Acts F θ (Γ θ))
    (n : ∀ θ : ∀ i, Char (P i).K, ∃ Ψ : ∀ i, Alg (P i).K → ℂ, (∀ i, (P i).IsTest (Ψ i)) ∧ pair (fun i => direct (θ i) (-5) (Ψ i)) F ≠ 0) (y i χ) :
    Continuous fun t => Γ (update y i (twist χ t)) := by
  have : Continuous fun t : ι → ℝ => Γ fun j => twist (update y i χ j) (t j) := continuous_iff_continuousAt.2 fun u => by
    obtain ⟨Ψ, T, n⟩ := n fun j => twist (update y i χ j) (u j)
    exact continuous_factor F int h T n
  refine (this.comp (_root_.continuous_single (A := fun _ => ℝ) i)).congr fun t => congrArg Γ (funext fun j => ?_)
  obtain rfl | n := eq_or_ne j i
  · simp
  · simp [n]

theorem exists_factors (int : ∀ i χ Φ, (P i).IsTest Φ → Integrable (dual (P i).e χ (-5) Φ))
    (bump : ∀ i, ∀ U ∈ 𝓝 (1 : (P i).G), ∃ b : Alg (P i).K → ℝ, (∀ χ, ∃ Ψ, (P i).IsTest Ψ ∧ direct χ (-5) Ψ = fun g : (P i).G => (b g : ℂ)) ∧
      0 ≤ b ∧ ∫ g : (P i).G, b g = 1 ∧ tsupport b ⊆ Units.val '' U) (n : F 1 ≠ 0)
    (d : ∀ θ : ∀ i, Char (P i).K, Dense {t : ι → ℝ | ∃ c, Acts F (fun i => twist (θ i) (t i)) c}) :
    ∃ (γ : ∀ i, Char (P i).K → ℂ) (a : ℂ), (∀ i, (P i).Solves (γ i)) ∧ (∀ i χ, Continuous fun t => γ i (twist χ t)) ∧
      ∀ θ c, Acts F θ c → c = a * ∏ i, γ i (θ i) := by
  have ne {z} (h : ‖z - F 1‖ ≤ ‖F 1‖ / 2) : z ≠ 0 := by rintro rfl; exact (half_lt_self (norm_pos_iff.2 n)).not_ge (by simpa using h)
  obtain ⟨V, m, near⟩ := exists_nhds_one_split (F.continuous.tendsto 1 (Metric.closedBall_mem_nhds _ (half_pos (norm_pos_iff.2 n))))
  rw [nhds_pi] at m
  obtain ⟨_, -, U, u, l⟩ := mem_pi.1 m
  choose b T p o s using fun i => bump i _ (u i)
  replace near (g h : ∀ i, (P i).G) (x : ∀ i, g i ∈ U i) (y : ∀ i, h i ∈ U i) := mem_closedBall_iff_norm.1 (near g (l fun i _ => x i) h (l fun i _ => y i))
  replace s {i} {g : (P i).G} (h : b i g ≠ 0) : g ∈ U i := Units.val_injective.mem_set_image.1 (s i (subset_tsupport _ h))
  have one (g) (h : ∀ i, g i ∈ U i) : ‖F g - F 1‖ ≤ ‖F 1‖ / 2 := by simpa using near g 1 h fun i => mem_of_mem_nhds (u i)
  let A (i) (g : (P i).G) : ℂ := b i g
  have a (i) : Integrable (A i) := (integrable_of_integral_eq_one (o i)).ofReal
  have z : pair A F ≠ 0 := ne (pair_near (fun i _ => p i _) o F fun g h => one g fun i => s (h i))
  choose Ψ S e using T
  choose Γ h using fun θ => acts_of_dense F int (d θ) (fun i => S i (θ i)) (by simpa only [e])
  obtain ⟨y, c, k⟩ := exists_product F (Γ := Γ) (A := fun i _ => A i) (fun i _ => a i) (fun i χ => int i χ _ (S i χ))
    (fun θ x y => by simpa only [e, pair] using h θ _ (fun i => S i (θ i)) x y)
    fun _ _ => ne (double_near F (b := fun i g => b i g) (fun i _ => p i _) o fun g h x y => near g h (fun i => s (x i)) fun i => s (y i))
  refine ⟨fun i χ => Γ (update y i χ), c, fun i => ?_, fun i χ => ?_, fun θ c r => k θ ▸ mul_right_cancel₀ z ?_⟩
  · exact solves_update F int h y (fun j => S j (y j)) (b := fun i g => b i g) (fun j => e j _) (fun i _ => p i _) o (fun i => mem_of_mem_nhds (u i)) s one i ne
  · exact continuous_update F int h (fun θ => ⟨_, fun j => S j (θ j), by simpa only [e]⟩) y i χ
  · simpa only [e, pair, A, one_mul, mul_one] using (r _ (fun i => S i (θ i)) 1 1).symm.trans (h θ _ (fun i => S i (θ i)) 1 1)

theorem exists_local [HasDense] [HasGlobal] {f : Statement.Eigenform E D} (st : f.Steinberg lam) :
    ∃ (T : Twists f.S f.α) (γ : ∀ p, Char (loc p).K → ℂ), (∀ p ∈ placesWithInfinite f.S, (loc p).Solves (γ p)) ∧ (∀ p χ, Continuous fun t => γ p (twist χ t)) ∧
      ∀ χ, ∃ c, ∀ t, T.ratio χ t = c * ∏ p ∈ placesWithInfinite f.S, γ p (twist ((loc p).comp χ) t) := by
  classical
  obtain ⟨T, F, n, h⟩ := HasGlobal.out st
  choose c z h using h
  obtain ⟨γ, a, s, k, e⟩ := exists_factors F (fun _ χ _ h => h.integrable_dual χ (by simp))
    (fun p _ u => (exists_bump p u).imp fun _ h => ⟨(h.1.exists_direct · _), h.2⟩) n fun θ => by
    refine (HasDense.out _ θ).mono ?_
    exact fun t ⟨χ, e⟩ => ⟨c χ * T.ratio χ 0, by simpa only [twist_zero, e] using h χ 0⟩
  refine ⟨T, fun p => if m : p ∈ placesWithInfinite f.S then γ ⟨p, m⟩ else 1, fun p m => by simpa only [m, ↓reduceDIte] using s ⟨p, m⟩, fun p χ => ?_, fun χ => ⟨a / c χ, fun t => ?_⟩⟩
  · dsimp only; split; exacts [k ⟨p, _⟩ χ, continuous_const]
  · rw [div_mul_eq_mul_div, eq_div_iff (z χ), mul_comm, e _ _ (h χ t), ← Finset.prod_coe_sort (placesWithInfinite f.S)]
    simp

end SteinbergRankThree.Analysis.Standard
