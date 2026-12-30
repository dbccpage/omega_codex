import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Separation.SeparatingFactors
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Cover.FunctionLattice

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace Separation

open Metric

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {K : Type} [Group K] [CompactGroup K] {V : Frobenius P K}
  {𝓠 : Filter ℕ} {e : ℝ → Λ} {A B A' B' : Set K} {y : K → ℝ → G.Sub} {p : ℕ} {ρ ε : ℝ}

structure IsSeparatingFunction (e : ℝ → Λ) (A B : Set K) (b : ℝ) (Y : K → ℝ → G.Sub) (T T' : ℝ → G.Sub) : Prop where
  left : ∀ κ ∈ A, ∀ u, relVal (Y κ u) (T u) ≤ b
  right : ∀ κ ∈ B, ∀ u, relVal (Y κ u) (T' u) ≤ b
  meet : ∀ u, ∀ t > (0 : ℝ), ∀ h : 0 < t • e u, meetDim h (T u) (T' u) ≤ b

variable (G V e A B) in
def HasSeparatingFunctions : Prop := ∀ τ > (0 : ℝ), ∃ (Y : K → ℝ → G.Sub) (T T' : ℝ → G.Sub), V.IsCoverFun Y ∧ 0 < val (Y 1 0) ∧
  IsSeparatingFunction e A B (τ * val (Y 1 0)) Y T T'

theorem HasSeparatingFunctions.mono (h : HasSeparatingFunctions G V e A B) (hA : A' ⊆ A) (hB : B' ⊆ B) : HasSeparatingFunctions G V e A' B' := fun τ pos =>
  have ⟨Y, T, T', hY, pos, h⟩ := h τ pos
  ⟨Y, T, T', hY, pos, fun κ m => h.left κ (hA m), fun κ m => h.right κ (hB m), h.meet⟩

theorem smul_depth_pos {t : ℝ} {δ : Λ} (ht : 0 < t) (h : 0 < δ) : 0 < t • δ :=
  (smul_nonneg ht.le h.le).lt_of_ne' (smul_ne_zero ht.ne' h.ne')

theorem isCoverFun_power (gen : V.Generates 𝓠) (hy : V.IsCoverFun y) (l : ℕ) : V.IsCoverFun fun κ u => power (y κ u) l := by
  induction l with
  | zero => exact Frobenius.isCoverFun_top
  | succ l ih => exact hy.left.inf gen ih.right

theorem meetDim_le_of_share {δ δ' : Λ} (h : 0 < δ) (h' : 0 < δ') (le : δ' ≤ δ) (hε : 0 ≤ ε) (share : (1 - ε) * size δ ≤ size δ')
    (S T : G.Sub) : meetDim h S T ≤ meetDim h' S T + ε * val S := by
  have e : lengthMod δ' S T = size δ' * (val S - meetDim h' S T) := by
    rw [meetDim_eq, sub_sub_cancel, mul_div_cancel₀ _ (size_pos h').ne']
  have : (1 - ε) * (val S - meetDim h' S T) ≤ lengthMod δ S T / size δ := by
    rw [le_div_iff₀ (size_pos h), mul_right_comm]
    exact (mul_le_mul_of_nonneg_right share (sub_nonneg.2 (meetDim_le h' S T))).trans (e.ge.trans (lengthMod_mono le le_rfl le_rfl))
  rw [meetDim_eq h]
  linarith [mul_nonneg hε (meetDim_nonneg h' S T)]

variable [G.SplitPlaces]

theorem exists_hasTests_ball (gen : V.Generates 𝓠) (hy : V.IsCoverFun y) (pos : 0 < e 0) {c : ℝ} (hc : 0 < c) {κ₁ κ₂ : K}
    (far : ∀ u, ∀ t > (0 : ℝ), ∀ d ∈ Icc 0 (e u), c * (t * size d) ≤ dist ((y 1 u).red (t • d)) ((y (κ₂ * κ₁⁻¹) u).red (t • d))) :
    ∃ r > (0 : ℝ), HasSeparatingFunctions G V e (ball κ₁ r) (ball κ₂ r) := by
  obtain ⟨α, hv⟩ : ∃ α, ∀ κ u, val (y κ u) = α := ⟨_, hy.val_eq gen⟩
  have thin (u t : ℝ) (ht : 0 < t) : MeetThinly (t • e u) (α - c / 2) (y 1 u) (y (κ₂ * κ₁⁻¹) u) := fun δ nonneg le => by
    have a := far u t ht (t⁻¹ • δ) ⟨smul_nonneg (inv_pos.2 ht).le nonneg, (inv_smul_le_iff_of_pos ht).2 le⟩
    have b := lengthMod_sub_lengthMod nonneg (y 1 u) (y (κ₂ * κ₁⁻¹) u)
    rw [← size_smul, smul_inv_smul₀ ht.ne', dist_red] at a
    simp only [hv] at b ⊢
    linarith
  have nonneg : 0 ≤ α - c / 2 := by
    have a := thin 0 1 one_pos (e 0) pos.le (one_smul ℝ _).ge
    have b := meetDim_nonneg pos (y 1 0) (y (κ₂ * κ₁⁻¹) 0)
    rw [meetDim_eq, sub_nonneg, div_le_iff₀ (size_pos pos)] at b
    exact nonneg_of_mul_nonneg_left (by linarith) (size_pos pos)
  obtain ⟨tol, htol, tests⟩ := exists_tolerance G (α := α) nonneg (by linarith)
  obtain ⟨r, hr, near⟩ := (hy.mul_right κ₁⁻¹).exists_modulus htol
  refine ⟨r, hr, fun τ hτ => ?_⟩
  obtain ⟨l, m, inside, meet⟩ := tests τ hτ
  refine ⟨fun κ u => power (y (κ * κ₁⁻¹) u) l, fun u => fewFactorsOutside (y 1 u) l m, fun u => fewFactorsOutside (y (κ₂ * κ₁⁻¹) u) l m,
    isCoverFun_power gen (hy.mul_right _) l, ?_⟩
  simp only [val_power, hv]
  refine ⟨pow_pos (by linarith) _, fun κ mem u => inside _ _ (hv _ _) ?_, fun κ mem u => inside _ _ (hv _ _) ?_,
    fun u t ht h => meet h (thin u t ht)⟩
  · simpa using (relVal_le_of_dist_le (near κ κ₁ mem u).le).1
  · exact (relVal_le_of_dist_le (near κ κ₂ mem u).le).1

theorem eventually_hasTests_closedBall (gen : V.Generates 𝓠) (hp : p.Prime) (sep : V.Separates G p {1}ᶜ) (hρ : 0 < ρ) (hε : ε ∈ Ioo 0 1) :
    ∃ e : ℝ → Λ, (∀ u, 0 < e u ∧ e u ≤ P p ∧ (1 - ε) * log p ≤ size (e u)) ∧
      ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ {x : K × K | ρ ≤ dist x.1 x.2}, HasSeparatingFunctions G V e (closedBall x.1 r) (closedBall x.2 r) := by
  obtain ⟨e, he, sep⟩ := sep ε hε.1
  have pos (u) : 0 < e u := Depth.pos_of_size_pos (he u).1.1 ((mul_pos (sub_pos.2 hε.2) (log_prime_pos hp)).trans_le (he u).2)
  refine ⟨e, fun u => ⟨pos u, (he u).1.2, (he u).2⟩,
    (isClosed_le continuous_const continuous_dist).isCompact.eventually_forall_of_forall_eventually fun x hx => ?_⟩
  obtain ⟨y, hy, c, hc, far⟩ := sep (x.2 * x.1⁻¹) fun h => dist_pos.1 (hρ.trans_le hx) (mul_inv_eq_one.1 h).symm
  obtain ⟨r, hr, h⟩ := exists_hasTests_ball gen hy (pos 0) hc far
  have a : Continuous fun z : ℝ × K × K => z.1 + dist z.2.1 x.1 := by fun_prop
  have b : Continuous fun z : ℝ × K × K => z.1 + dist z.2.2 x.2 := by fun_prop
  filter_upwards [(a.tendsto' (0, x) 0 (by simp)).eventually_lt_const hr, (b.tendsto' (0, x) 0 (by simp)).eventually_lt_const hr]
    with z a b using h.mono (closedBall_subset_ball' a) (closedBall_subset_ball' b)

variable (P) in
def Parts (p : ℕ) (ρ b : ℝ) (Y : K → ℝ → G.Sub) : Prop :=
  ∀ u, ∀ t > (0 : ℝ), ∀ (h : 0 < t • P p) (s s' : Finset K) (U U' : K → G.Sub), (∀ x ∈ s, ∀ x' ∈ s', ρ ≤ dist x x') →
    meetDim h (dirSum s U (Y · u)) (dirSum s' U' (Y · u)) ≤ b * (∑ x ∈ s, val (U x) + ∑ x ∈ s', val (U' x))

theorem exists_parts (gen : V.Generates 𝓠) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ V.Separates G p {1}ᶜ) (hρ : 0 < ρ)
    (hε : 0 < ε) (le_one : ε ≤ 1) :
    ∃ (Y : K → ℝ → G.Sub) (α : ℝ), V.IsCoverFun Y ∧ 0 < α ∧ (∀ κ u, val (Y κ u) = α) ∧ ∀ p ∈ S, Parts P p ρ (ε * α) Y := by
  classical
  choose e he tests using fun p : S =>
    eventually_hasTests_closedBall gen (hS p p.2).1 (hS p p.2).2 (half_pos hρ) (ε := ε / 2) ⟨half_pos hε, by linarith⟩
  obtain ⟨r, hr, tests, small⟩ := ((eventually_all.2 tests).and (eventually_lt_nhds (show 0 < ρ / 4 by positivity))).exists_gt
  obtain ⟨R, hR⟩ := exists_rounding K hr
  obtain ⟨τ, hτ, count⟩ := exists_pos_mul_lt (half_pos hε) ((Fintype.card R.range : ℝ) * (Fintype.card R.range + 1))
  have each (k : S × R.range × R.range) : ∃ (Y : K → ℝ → G.Sub) (T T' : ℝ → G.Sub), V.IsCoverFun Y ∧ 0 < val (Y 1 0) ∧
      (ρ / 2 ≤ dist k.2.1.1 k.2.2.1 → IsSeparatingFunction (e k.1) (closedBall k.2.1.1 r) (closedBall k.2.2.1 r) (τ * val (Y 1 0)) Y T T') := by
    by_cases far : ρ / 2 ≤ dist k.2.1.1 k.2.2.1
    · obtain ⟨Y, T, T', a, b, c⟩ := tests k.1 (k.2.1.1, k.2.2.1) far τ hτ
      exact ⟨Y, T, T', a, b, fun _ => c⟩
    · exact ⟨fun _ _ => ⊤, ⊤, ⊤, Frobenius.isCoverFun_top, by simp, fun h => (far h).elim⟩
  choose Y T T' cover pos are using each
  have hv (k κ u) := (cover k).val_eq gen κ u
  obtain ⟨α, hα, total⟩ : ∃ α > (0 : ℝ), ∀ κ u, val (product (Y · κ u)) = α :=
    ⟨_, Finset.prod_pos fun k _ => pos k, fun κ u => (val_product _).trans (Finset.prod_congr rfl fun k _ => hv k κ u)⟩
  refine ⟨fun κ u => product (Y · κ u), α, Frobenius.isCoverFun_finsetInf gen fun k _ => (cover k).map (G.copy k), hα, total,
    fun p mem u t ht h s s' U U' far => ?_⟩
  let q : S := ⟨p, mem⟩
  let cell (x : K) : R.range := ⟨R x, R.mem_range_self x⟩
  have h' : 0 < t • e q u := smul_depth_pos ht (he q u).1
  have are {x x'} (hx : x ∈ s) (hx' : x' ∈ s') := are (q, cell x, cell x') (show ρ / 2 ≤ dist (R x) (R x') by
    linarith [far x hx x' hx', dist_triangle4 x (R x) (R x') x', hR x, hR x', dist_comm x (R x)])
  have key := meetDim_sums_le h' (ι := Option (S × R.range × R.range)) ⟨fun k => some (q, k), fun _ _ h => by simpa using h⟩
    (fun i j => T (q, i, j) u) (fun i j => T' (q, i, j) u) (s.image cell) (s'.image cell) s s'
    (fun x k => k.elim (U x) (Y · x u)) (fun x k => k.elim (U' x) (Y · x u)) (τ := τ)
    (fun z _ => Finset.forall_mem_image.2 fun x hx => Finset.forall_mem_image.2 fun x' hx' =>
      ((are hx hx').meet u t ht h').trans_eq (congrArg (τ * ·) (hv _ z u).symm))
    (fun x hx => ⟨cell x, Finset.mem_image_of_mem _ hx, Finset.forall_mem_image.2 fun x' hx' =>
      ((are hx hx').left x (mem_closedBall'.2 (hR x)) u).trans_eq (congrArg (τ * ·) (hv _ x u).symm)⟩)
    (fun x' hx' => ⟨cell x', Finset.mem_image_of_mem _ hx', Finset.forall_mem_image.2 fun x hx =>
      ((are hx hx').right x' (mem_closedBall'.2 (hR x')) u).trans_eq (congrArg (τ * ·) (hv _ x' u).symm)⟩)
  obtain ⟨f, hf⟩ := exists_regroup G (S × R.range × R.range)
  have sums (s : Finset K) (U : K → G.Sub) : (s.sup fun x => product fun k : Option _ => k.elim (U x) (Y · x u)) =
      f.sub (dirSum s U fun x => product (Y · x u)) := by
    rw [dirSum, map_finset_sup]; exact Finset.sup_congr rfl fun x _ => (hf _ _).symm
  have vals (s : Finset K) (U : K → G.Sub) : ∑ x ∈ s, val (product fun k : Option _ => k.elim (U x) (Y · x u)) =
      (∑ x ∈ s, val (U x)) * α := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by rw [← hf, f.val_sub, G.tensor.val_inf, total]
  rw [sums, sums, vals, vals, meetDim_sub] at key
  have nonneg (s : Finset K) (U : K → G.Sub) : 0 ≤ (∑ x ∈ s, val (U x)) * α :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => CompleteMetricLattice.val_nonneg _) hα.le
  have card (I : Finset R.range) : (I.card : ℝ) ≤ Fintype.card R.range := Nat.cast_le.2 I.card_le_univ
  have c₁ : (s'.image cell).card * τ ≤ ε / 2 := count.le.trans'
    (mul_le_mul_of_nonneg_right ((card _).trans (le_mul_of_one_le_right (by positivity) (by simp))) hτ.le)
  have c₂ : (s.image cell).card * ((s'.image cell).card + 1) * τ ≤ ε / 2 := count.le.trans' (by grw [card, card])
  have dim := val_dirSum_le s U fun x => product (Y · x u)
  simp only [total, ← Finset.sum_mul] at dim
  refine (meetDim_le_of_share h h' (smul_le_smul_of_nonneg_left (he q u).2.1 ht.le) (half_pos hε).le ?_ _ _).trans ?_
  · rw [size_depth (hS p mem).1, size_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (he q u).2.2 ht.le
  · linarith [mul_le_mul_of_nonneg_right c₁ (nonneg s U), mul_le_mul_of_nonneg_right c₂ (nonneg s' U'),
      mul_le_mul_of_nonneg_left dim (half_pos hε).le, mul_nonneg hε.le (nonneg s' U')]

end Separation

end FontaineMazurTheory.Monodromy
