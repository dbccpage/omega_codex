import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Affine
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Shift
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.Square.Defs

noncomputable section
namespace FormsAsCovers.Blur.Diagonal.Square
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology MeasureTheory
open QuaternionForms hiding red ulim len
open Grand.Variety (late)
open scoped ENNReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {S : Square L n} {𝓖 : Setting L n} {V : Type} [AddCommGroup V] [Module ℚ V] {a b a' b' : ℝ} {y : Bool}

@[simp] theorem bidegree_add : bidegree y a b + bidegree y a' b' = bidegree y (a + a') (b + b') := by cases y <;> rfl
@[simp] theorem bidegree_neg : -bidegree y a b = bidegree y (-a) (-b) := by cases y <;> rfl
@[simp] theorem bidegree_smul (c : ℝ) : c • bidegree y a b = bidegree y (c * a) (c * b) := by cases y <;> rfl
@[simp] theorem bidegree_zero : bidegree y 0 0 = 0 := by cases y <;> rfl
theorem bidegree_nonneg (p : 0 ≤ a) (q : 0 ≤ b) : 0 ≤ bidegree y a b := by cases y; exacts [⟨q, p⟩, ⟨p, q⟩]

theorem exists_rounding {ι : Type} [Fintype ι] [Nonempty ι] (z : ι → V) {u : ℚ} (p : 0 ≤ u) {l : ι → ℚ} (pos : 0 ≤ l) (k : ℕ) (big : (k + Fintype.card ι) * u ≤ ∑ j, l j) :
    ∃ (f : Fin k → ι) (l' : ι → ℚ), 0 ≤ l' ∧ ∑ j, l j = k * u + ∑ j, l' j ∧ ∑ j, l j • z j = u • ∑ i, z (f i) + ∑ j, l' j • z j := by
  classical
  induction k with
  | zero => exact ⟨Fin.elim0, l, pos, by simp⟩
  | succ k i =>
    push_cast at big
    obtain ⟨f, l', pos', e, e'⟩ := i (by linarith)
    obtain ⟨j, -, le⟩ := Finset.exists_le_of_sum_le (f := fun _ => u) (g := l') Finset.univ_nonempty (by simp; linarith)
    refine ⟨Fin.cons j f, l' - Pi.single j u, sub_nonneg.2 (update_le_iff.2 ⟨le, fun i _ => pos' i⟩), by simp [e]; ring, ?_⟩
    simp [e', Fin.sum_univ_succ, sub_smul, Pi.single_apply]; abel

theorem zero_of_narrow {ι : Type} [Fintype ι] {X : Submodule S.Λ S.Amb} {s : ι → S.R} (p : 0 < a) (q : 0 < b)
    (h : ∀ δ > 0, S.G (X.map (S.act (S.theta (bidegree y 0 δ)))) (⨆ j, S.im (s j) (bidegree y a (δ + b))) = 0) : S.G X (⨆ j, S.im (s j) (bidegree y a b)) = 0 := by
  have len {b} (q : 0 < b) : (S.G (S.Γ (bidegree y a b)) ⊥).toReal = S.vol * (a * b) ^ S.d := by
    rw [show S.G _ ⊥ = .ofReal (S.vol * (a * b) ^ S.d) by cases y; exacts [mul_comm a b ▸ S.len_eq q p, S.len_eq p q], ENNReal.toReal_ofReal (by have := S.vol_pos; positivity)]
  have lim : Tendsto (fun δ => Fintype.card ι • (S.vol * (a * (δ + b)) ^ S.d - S.vol * (a * b) ^ S.d)) (𝓝 0) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine nonpos_iff_eq_zero.1 (ENNReal.ofReal_zero ▸ ge_of_tendsto (x := 𝓝[>] 0) (ENNReal.tendsto_ofReal (lim.mono_left nhdsWithin_le_nhds))
    (eventually_mem_nhdsWithin.mono fun δ (l : 0 < δ) => ?_))
  have le : S.im (S.theta (bidegree y 0 δ)) (bidegree y a b) ≤ S.Γ (bidegree y a (δ + b)) := by simpa using im_le (IsDenom.theta (S := S) (bidegree_nonneg (y := y) le_rfl l.le)).mem (bidegree y a b)
  grw [← len_theta (bidegree y 0 δ), S.G.triangle, h δ l, zero_add, S.G.iSup_le_sum, ENNReal.ofReal_nsmul, ← len q, ← len (add_pos l q),
    ← len_theta (bidegree y 0 δ) (S.Γ (bidegree y a b)), Submodule.map_bot, ← im, ← toReal_sub le le_rfl,
    ENNReal.ofReal_toReal (ne_top le_rfl)]
  refine Finset.sum_le_card_nsmul _ _ _ fun j _ => (S.G.anti_right ?_).trans (S.G.map_le ..)
  exact (im_mul ..).ge.trans (by rw [← (theta_comm ..).eq, im_mul]; exact Submodule.map_mono (le_iSup_of_le j le_rfl))

variable (S 𝓖) in
structure HasThetas (x : AddChar V S.R₁) (K : Set V) : Prop where
  convex : Convex ℚ K
  scalar (γ : 𝔖) (u : V) : γ • x u = x u
  mem {t : ℚ} {u : V} : 0 ≤ t → u ∈ K → x (t • u) ∈ S.sec₁ t
  root {k : ℕ} (y : Bool) (u : V) : k ≠ 0 → UltraPower.map late (S.root k) (S.side y (x u)) = S.side y (x ((k : ℚ)⁻¹ • u))
  tame {u : V} : u ∈ K → S.IsTame (x u)
  generate (y : Bool) {t : ℚ} {a b : ℝ} : 0 < t → 0 < a → 0 < b → S.G (S.Γ (bidegree y (a + t) b)) (⨆ u ∈ K, S.im (S.side y (x (t • u))) (bidegree y a b)) = 0
  row {c : ℚ} : 1 < c → ∃ Z : Finset V, Z.Nonempty ∧ ↑Z ⊆ K ∧ ∀ y (P : Skoda.Places S 𝓖), ∀ u ∈ K, ∀ t > (0 : ℚ), ∀ᵐ ω ∂P.μ, ∃ z ∈ Z,
    v (P.val ω (S.side y (S.Θ (-(c * t : ℚ)) * x ((c * t) • z)))) ≤ QuaternionForms.mean (P.val ω (S.side y (S.Θ (-t) * x (t • u))))

namespace HasThetas
variable {x : AddChar V S.R₁} {K : Set V} (h : S.HasThetas 𝓖 x K) (roots : S.HasRoots)

theorem side_theta : S.side y (S.Θ a) = S.theta (bidegree y a 0) := by cases y <;> simp [side, theta, bidegree]

include roots in
theorem isMonomial_theta (D) : S.IsMonomial (S.theta D) := ⟨fun _ => smul_theta _, fun {k} ne => by
  have pow (D) (k : ℕ) : S.theta D ^ k = S.theta ((k : ℝ) • D) := by induction k <;> simp [*, pow_succ, add_smul, theta_mul]
  rw [roots ne, pow, smul_inv_smul₀ (by simpa)]⟩

include h

theorem isMonomial (y u) : S.IsMonomial (S.side y (x u)) := ⟨fun γ => by rw [← map_smul, h.scalar], fun ne => by
  rw [h.root y u ne, ← map_pow, ← x.map_nsmul_eq_pow, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by simpa)]⟩

theorem sum_mem {ι : Type} (s : Finset ι) {z : ι → V} (m : ∀ j, z j ∈ K) {l : ι → ℚ} (p : 0 ≤ l) : S.side y (x (∑ j ∈ s, l j • z j)) ∈ S.sec (bidegree y (∑ j ∈ s, l j : ℚ) 0) := by
  induction s using Finset.cons_induction with
  | empty => simpa using S.one_mem
  | cons j s _ i => simpa [x.map_add_eq_mul] using S.mul_mem (side_mem (h.mem (p j) (m j)) y) i

variable (S x y) in
def powers {ι : Type} [Fintype ι] (z : ι → V) (N θ : ℝ) (D : ℝ × ℝ) : Set S.R :=
  {f | ∃ l : ι → ℚ, 0 ≤ l ∧ θ * N ≤ (∑ j, l j : ℚ) ∧ ∃ g ∈ S.sec (D - bidegree y (∑ j, l j : ℚ) 0), S.side y (x (∑ j, l j • z j)) * g = f}

theorem isFiltration {ι : Type} [Fintype ι] {z : ι → V} (m : ∀ j, z j ∈ K) {N : ℝ} (p : 0 ≤ N) : Skoda.IsFiltration S (powers S y x z N) where
  le := by rintro θ D _ ⟨l, q, -, g, k, rfl⟩; simpa only [add_sub_cancel, SetLike.mem_coe] using S.mul_mem (h.sum_mem (y := y) .univ m q) k
  zero D f m := ⟨0, le_rfl, by simp, f, by simpa using m, by simp⟩
  anti _ le _ := fun ⟨l, q, big, k⟩ => ⟨l, q, big.trans' (by gcongr), k⟩
  mul := by
    rintro θ θ' D D' _ _ ⟨l, q, big, g, k, rfl⟩ ⟨l', q', big', g', k', rfl⟩
    refine ⟨l + l', add_nonneg q q', ?_, g * g', ?_, ?_⟩ <;> simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Rat.cast_add]
    · linarith
    · simpa only [sub_add_sub_comm, bidegree_add, add_zero] using S.mul_mem k k'
    · rw [x.map_add_eq_mul, map_mul, ((h.isMonomial ..).comm g).mul_mul_mul_comm]
  root := by
    rintro k θ D _ ne ⟨l, q, big, g, m, rfl⟩
    refine ⟨(k : ℚ)⁻¹ • l, smul_nonneg (by positivity) q, ?_, UltraPower.map late (S.root k) g, ?_, ?_⟩ <;>
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, mul_smul, ← Finset.smul_sum]
    · rw [mul_assoc]; gcongr
    · simpa only [smul_sub, bidegree_smul, mul_zero] using S.root_mem ne m
    · rw [map_mul, h.root _ _ ne]

include roots in
theorem hasMonomials (decides : Skoda.Decides S 𝓖) : S.HasMonomials := by
  classical
  refine ⟨fun y => side_theta (S := S) ▸ isMonomial_theta roots _, fun {w} pw => ?_⟩
  obtain ⟨η, pη, small⟩ := exists_pos_rat_lt (show 0 < min (w / 5) (1 / 3) by positivity)
  obtain ⟨l₁, l₂⟩ := lt_min_iff.1 small
  have pη' : (0 : ℝ) < η := by positivity
  obtain ⟨Z, ne, sub, row⟩ := h.row (c := 1 + 3 * η) (by linarith)
  have := ne.to_subtype
  obtain ⟨m, lm, pm⟩ := (((tendsto_natCast_atTop_atTop.atTop_mul_const pη).eventually_ge_atTop (Fintype.card Z)).and (eventually_gt_atTop 0)).exists
  have mem (f : Fin m → Z) : (m : ℚ)⁻¹ • ∑ i, (f i).1 ∈ K := by
    rw [Finset.smul_sum]; exact h.convex.sum_mem (by simp) (by simp [pm.ne']) fun i _ => sub (f i).2
  refine ⟨.image (fun f : Fin m → Z => x ((m : ℚ)⁻¹ • ∑ i, (f i).1)) .univ,
    Finset.forall_mem_image.2 fun f _ => ⟨by simpa using h.mem zero_le_one (mem f), h.tame (mem f), fun _ => h.isMonomial ..⟩, fun y N a b pa pb => ?_⟩
  simp only [Finset.iSup_finset_image, Finset.mem_univ, iSup_true]
  obtain rfl | pN := N.eq_zero_or_pos
  · simp
  replace pa : 0 < a := lt_of_le_of_lt (by positivity) pa
  have pN' : (0 : ℝ) < N := by positivity
  refine S.G.zero_trans ((len_theta ..).trans (h.generate y (t := N) (by positivity) pa pb)) ?_
  simp only [Submodule.map_iSup, Gauge.iSup_eq_zero]
  refine fun u mu => zero_of_narrow (by positivity) pb fun δ pδ => ?_
  obtain ⟨M, pM, eM⟩ : ∃ M : ℚ, 0 < M ∧ (1 + 3 * η) * N = M := ⟨_, by positivity, rfl⟩
  have eM' : (1 + 3 * η : ℝ) * N = M := by exact_mod_cast eM
  obtain ⟨e, pe, rfl⟩ : ∃ e > (0 : ℝ), (1 + η) * e = δ := ⟨_, by positivity, mul_div_cancel₀ _ (by positivity)⟩
  have θ {a b} (p : 0 ≤ a) (q : 0 ≤ b) := (IsDenom.theta (S := S) (bidegree_nonneg (y := y) p q)).mem
  have unit (D u) : IsUnit (S.theta D * S.side y (x u)) := (IsUnit.of_mul_eq_one (S.theta (-D)) (by simp [theta_mul])).mul ((x.val_isUnit u).map _)
  have gen (z : Z) : S.theta (bidegree y 0 e) * S.side y (x (M • z.1)) ∈ powers S y x (fun z : Z => z.1) M 1 (bidegree y M e) :=
    ⟨Pi.single z M, Pi.single_nonneg.2 pM.le, by simp, S.theta (bidegree y 0 e), by simpa [sub_eq_add_neg] using θ le_rfl pe.le,
      by rw [(theta_comm ..).eq]; simp [Pi.single_apply]⟩
  have main := decides _ (h.isFiltration (y := y) (fun z : Z => sub z.2) (N := M) (by positivity)) (bidegree y M e) (by cases y <;> simpa [bidegree]) (by cases y <;> simpa [bidegree])
    ⟨_, gen this.some, unit ..⟩ _ (by simpa using S.mul_mem (θ (a := M - N) (by nlinarith) pe.le) (side_mem (h.mem N.cast_nonneg mu) y))
    (unit (bidegree y (M - N) e) ((N : ℚ) • u)) (fun P w _ below => by
      filter_upwards [row y P u mu N (by positivity), eventually_all.2 fun z => below 1 zero_le_one _ (by rw [one_smul]; exact gen z)] with ω ⟨z, mz, l⟩ low
      replace low := low ⟨z, mz⟩
      simp only [eM, map_mul, side_theta, Rat.cast_natCast] at l
      simp only [← mul_assoc, theta_mul, one_smul, one_mul, bidegree_neg, bidegree_add, add_zero, neg_add_cancel, sub_eq_add_neg, neg_add_cancel_left] at low ⊢
      exact EReal.coe_le_coe_iff.1 (low.trans l)) η pη' (bidegree y a b) (exists_frame ()).choose
  have mono := (isMonomial_theta roots (bidegree y (M - N) e)).mul (h.isMonomial y ((N : ℚ) • u))
  replace main := tendsto_nhds_unique tendsto_const_nhds (main.congr' ((eventually_ne_atTop 0).mono fun k ne =>
    congrArg (fun f => S.G (S.im (_ * f) _) _) ((map_tensorPower ..).symm.trans (.trans (by rw [mono.tensorPow_eq_pow, one_mul, Nat.floor_natCast, map_pow]) (mono.root ne)))))
  have slack : 0 ≤ w * N - (η * M + (M - N)) := by
    rw [← eM']; linarith [mul_lt_mul_of_pos_right l₁ pN', mul_lt_mul_of_pos_right l₂ (mul_pos pη' pN')]
  refine S.G.zero_trans (S.G.eq_zero ?_) (S.G.zero_trans ((len_theta (bidegree y (w * N - (η * M + (M - N))) 0) ..).trans main) (S.G.eq_zero ?_))
  · simp only [← im_mul, ← mul_assoc, theta_mul, bidegree_smul, bidegree_add]; exact le_of_eq (by congr 4 <;> ring)
  simp only [Submodule.map_iSup, iSup_le_iff, ← im_mul]
  rintro _ ⟨l, pl, big, g, mg, rfl⟩
  obtain ⟨f, l', pl', e₁, e₂⟩ := exists_rounding (fun z : Z => z.1) (u := N / m) (by positivity) pl m <| by
    grw [lm, show (m + m * η) * (N / m : ℚ) = (1 + η) * N by field_simp]
    rw [← Rat.cast_le (K := ℝ)]; refine le_trans ?_ big
    rw [← eM']; push_cast; linarith [mul_lt_mul_of_pos_right l₂ (mul_pos pη' pN')]
  refine le_iSup_of_le f ?_
  rw [e₂, x.map_add_eq_mul, map_mul, div_eq_mul_inv, mul_smul, Nat.cast_smul_eq_nsmul, x.map_nsmul_eq_pow, map_pow, mul_assoc, (theta_comm ..).left_comm, im_mul]
  refine Submodule.map_mono ((im_le (S.mul_mem (θ slack le_rfl) (S.mul_mem (h.sum_mem .univ (fun z : Z => sub z.2) pl') mg)) _).trans_eq (congrArg _ ?_))
  rw [e₁, mul_div_cancel₀ _ (by positivity)]
  simp only [sub_eq_add_neg, bidegree_smul, bidegree_neg, bidegree_add, Rat.cast_add, Rat.cast_natCast]; congr 1 <;> ring

end HasThetas
end FormsAsCovers.Blur.Diagonal.Square
