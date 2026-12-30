import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Pieces
import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Lagrange
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.CanonicalBundle

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Topology Function Set Cuts
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

theorem exists_disc_smul (γ : GL (Fin 3) ℚ_[ℓ]) (y : Hs) {r : ℝ≥0} (p : 0 < r) :
    ∃ r' > 0, r' * height y < 1 ∧ ∀ z ∈ disc y r', γ • z ∈ disc (γ • y) r := by
  let F (x : Fin 2 → Cl) (i : Fin 2) := (Hs.wall (γ 2) x)⁻¹ * Hs.wall (γ i.castSucc) x
  have e (z : Hs) : F (coord z) = coord (γ • z) := funext fun i => by simp only [F, Hs.wall_coord']; exact (Hs.vec_smul ..).symm
  have c (a) : Continuous (Hs.wall a) := by unfold Hs.wall; fun_prop
  have : ContinuousAt F (coord y) := continuousAt_pi.2 fun i =>
    ((c _).continuousAt.inv₀ (by rw [Hs.wall_coord']; exact Hs.factor_ne_zero γ y)).mul (c _).continuousAt
  obtain ⟨d, q, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (this.eventually (Metric.closedBall_mem_nhds _ (NNReal.coe_pos.2 p)))
  lift d to ℝ≥0 using q.le
  refine ⟨d ⊓ 2⁻¹ / height y, lt_min q (div_pos (by simp) (height_pos y)), ?_, fun z m => ?_⟩
  · grw [inf_le_right, div_mul_cancel₀ _ (height_pos y).ne']; norm_num
  · have : dist (F (coord z)) _ ≤ r := h ((dist_eq_norm ..).trans_le (NNReal.coe_le_coe.2 (pi_nnnorm_le_iff (x := coord z - coord y) |>.2
      fun i => (m i).trans inf_le_left)))
    rw [e, e, dist_eq_norm] at this; exact pi_nnnorm_le_iff (x := coord (γ • z) - coord (γ • y)) |>.1 this

theorem exists_peak_size : ∃ q : Hs → ℝ≥0, (∀ (γ : GL (Fin 3) ℚ_[ℓ]) (𝕜) (n : ℕ), ∃ θ : Hs → Cl, IsFn 𝕜 θ ∧ (IsFn 𝕜 fun z => (θ z)⁻¹) ∧
    (∀ z, θ z ≠ 0) ∧ ∀ z, ‖θ z‖₊ = (q (γ • z) * canon z ^ 2) ^ n) ∧ (∀ z, q z ≤ 1) ∧
    (∀ R, ∃ c > 0, ∀ z ∈ region Hs R, c ≤ q z) ∧ (∀ ε > 0, ∃ R, ∀ z ∉ region Hs R, q z ≤ ε) ∧ ∃ C ≥ 1, ∃ M ≥ 1, ∀ z, q z ^ C * (ℓ * height z) ≤ M := by
  obtain ⟨C, pk⟩ := isPeak_slash
  have h : IsPeak (canon ^ 2) C peak := by convert pk 1; ext; simp [slash]
  let q (z) := ‖peak z‖₊ / canon z ^ 2
  have o (z) : q z ≤ 1 := div_le_one_of_le₀ (h.le z) zero_le
  have p (z) : 0 < q z := div_pos (nnnorm_pos.2 (h.ne_zero z)) (pow_pos (canon_pos z) 2)
  obtain ⟨y, -⟩ := exists_vertex
  obtain ⟨M, m, k⟩ : ∃ M ≥ 1, ∀ z, q z ^ (C + 1) * (ℓ * height z) ≤ M := ⟨1 ⊔ ℓ * ((ℓ * height y) ^ C / q y ^ C), le_sup_left, fun z => by
    grw [← le_sup_right, ← h.decay y z, pow_le_pow_of_le_one zero_le (o z) C.le_succ]
    change _ ≤ ℓ * ((q y * q z) ^ C * _ / _)
    rw [mul_pow, mul_assoc, mul_div_cancel_left₀ _ (pow_pos (p y) C).ne', mul_left_comm]⟩
  refine ⟨q, fun γ 𝕜 n => ?_, o, fun R => ?_, fun ε e => ?_, C + 1, by simp, M, m, k⟩
  · obtain ⟨θ, a, b⟩ : ∃ θ, IsPeak (canon ^ 2) C θ ∧ ∀ z, ‖θ z‖₊ = q (γ • z) * canon z ^ 2 := ⟨_, pk γ, nnnorm_slash γ 2 peak⟩
    exact ⟨_, (a.isFn.mono bot_le).pow n, by simpa using (a.inv.mono bot_le).pow n, by simp [a.ne_zero], by simp [b]⟩
  · obtain ⟨c, a, b⟩ := (domain_region ⊥ R).exists_pos h.isFn.nefOn fun z _ => nnnorm_pos.2 (h.ne_zero z)
    refine ⟨c / ((ℓ ^ R) ^ 3) ^ 2, by have := ell_pos; positivity, fun z m => div_le_div₀ zero_le (b z m) (pow_pos (canon_pos z) 2) ?_⟩
    grw [canon_le, mem_region_iff_height.1 m]
  · obtain ⟨R, r⟩ := pow_unbounded_of_one_lt (M / ε ^ (C + 1)) one_lt_ell
    refine ⟨R, fun z n => le_of_not_ge fun l => n (mem_region_iff_height.2 ?_)⟩
    grw [← r, le_div_iff₀' (by positivity), ← k z, ← one_lt_ell, one_mul, l]

theorem taylorPoly_mul_smul {𝕜 : Coef} {θ f f' : Hs → Cl} {n y} (a : IsFn 𝕜 θ) (b : IsFn 𝕜 f) (c : IsFn 𝕜 f')
    (e : taylorPoly n y f = taylorPoly n y f') (γ : GL (Fin 3) ℚ_[ℓ]) :
    (taylorPoly n (γ • y) fun z => θ z * f (γ⁻¹ • z)) = taylorPoly n (γ • y) fun z => θ z * f' (γ⁻¹ • z) := by
  have d := Hs.isFn_smul (𝕜 := 𝕜) isFn_id γ⁻¹
  have k {f} (b : IsFn 𝕜 f) := taylorPoly_mul (f' := f ∘ (γ⁻¹ • ·)) a (b.comp d) n (γ • y)
  refine (k b).symm.trans (.trans ?_ (k c))
  rw [← taylorPoly_comp b d, ← taylorPoly_comp c d, inv_smul_smul, e]

def LeafSeparated (R R' : ℕ) (A : Set Gt) : Prop :=
  ∀ (u : Gt) (δ : Dˣ), u ∈ A → u * toGt δ ∈ A → ∀ z ∈ region Hs R, unitMat δ • z ∈ region Hs R' → δ = 1

theorem exists_leafSeparated (R R') : ∃ B, ∀ A, Sparse B A → LeafSeparated R R' A :=
  ⟨(ℓ ^ R' * ℓ ^ R) ^ 2 + 1, fun A s u δ a b z m m' => (s u 1).eq (by simpa) (by simpa) fun h => (h z).not_gt <| by
    grw [map_one, one_smul, spread_le_height, mem_region_iff_height.1 m, mem_region_iff_height.1 m']; exact lt_add_one _⟩

theorem Pieces.far {W A R R' z} (p : Pieces W A) (sp : LeafSeparated R R' A) {γ : Γ} {k k' g} (ne : k = k' → γ ≠ 1) (m : g ∈ p.Z k) (m' : γ • g ∈ p.Z k')
    (r : (unitMat (p.δ k'))⁻¹ • z ∈ region Hs R) : (unitMat (p.δ k))⁻¹ • γ⁻¹ • z ∉ region Hs R' := fun r' => by
  have o (k g) (m : g ∈ p.Z k) := p.cover.le (mem_iUnion_of_mem k (mem_image_of_mem _ m))
  have e : onLeaf (toGt (γ * p.δ k)) (γ • g) = onLeaf (toGt (p.δ k)) g := by simp [onLeaf, Γ.smul_G, mul_assoc]
  have h : γ * p.δ k = p.δ k' := inv_mul_eq_one.1 <| sp _ _ (o _ _ m)
    (by rw [← e, onLeaf, mul_assoc, ← map_mul, mul_inv_cancel_left, ← onLeaf]; exact o _ _ m') _ r (by simpa [mul_smul, Γ.smul_eq_unitMat] using r')
  obtain rfl : k = k' := p.disjoint.eq (not_disjoint_iff.2 ⟨_, mem_image_of_mem _ m, by rw [← e, h]; exact mem_image_of_mem _ m'⟩)
  exact ne rfl (by simpa using h)

variable (K) in
theorem exists_onto_pieces (R : ℕ) : ∃ R' : ℕ, ∃ C > (0 : ℝ), ∀ (L : Label K Hs Γ G) {ι : Type} [Finite ι] {y : ι → Hs} {Y d t w A},
    (∀ k, Y k ⊆ region Hs R ∧ ∃ r > 0, disc (y k) r = Y k) → Separates y Y d → 0 < d → 0 < t → C * (d * t) ≤ w → LeafSeparated R R' A →
    ∀ (p : Pieces L.window A) (u : Fin p.n × ι → L.Fun), ∃ s ∈ L.sections (canonical w),
      ∀ k, L.jetsOn (p.Z k.1) (unitMat (p.δ k.1) • y k.2) t s = L.jetsOn (p.Z k.1) (unitMat (p.δ k.1) • y k.2) t (u k) := by
  have ℓ0 := ell_pos
  have ℓ1 := inv_lt_one_of_one_lt₀ one_lt_ell
  obtain ⟨q, pk, q1, low, small, C, C1, M, M1, decay⟩ := exists_peak_size
  obtain ⟨c, c0, low⟩ := low R
  obtain ⟨R', far⟩ := small ((ℓ : ℝ≥0)⁻¹ * c ^ 2 / M) (by positivity)
  refine ⟨R', 4 * C, by positivity, fun L ι _ y Y d t w A hY sep d0 t0 wide sp p u => ?_⟩
  let a (k : Fin p.n × ι) := unitMat (p.δ k.1)
  let n := expo (σ := σ) (w / 4)
  have ge : ∀ᶠ i in σ.𝒰, C * (d * expo t i) ≤ n i := by
    filter_upwards [scaledExponent_mono (σ := σ) (show C * (d * t) ≤ w / 4 by linarith), eventually_exponent_nat_mul C (d * t), eventually_exponent_nat_mul d t] with i a b c
    rwa [← c, ← b]
  have tiny := inv_pow_exponent_le_size (σ := σ) (s := t) (t := -(t / 2)) (by linarith)
  let μ (k) (i : σ) (z) := (q ((a k)⁻¹ • z) ^ 2) ^ n i * canon z ^ expo w i
  let τ (k) (i : σ) (z) := (M * q ((a k)⁻¹ • z)) ^ n i * canon z ^ expo w i
  have weight {ω : Hs → ℝ≥0} {c} (h : ∀ z, ω z ≤ c) : IsWeight fun i (_ : G) z => ω z ^ n i * canon z ^ expo w i :=
    ((IsWeight.of_bounded fun _ => ⟨c, fun z _ => h z⟩).power (.expo _)).mul (isMetric_metric w).1
  have apart {γ : Γ} (k k' : Fin p.n × ι) (ne : k.1 = k'.1 → γ ≠ 1) : (∃ g ∈ p.Z k.1, γ • g ∈ p.Z k'.1) →
      ∀ᶠ i in σ.𝒰, ∀ z, (a k')⁻¹ • z ∈ Y k'.2 → ‖canonical w γ i z‖₊ * τ k i (γ⁻¹ • z) ≤ size (-(t / 2)) i * μ k' i z := by
    rintro ⟨g, o, o'⟩
    filter_upwards [keeps_metric w γ, ge, tiny] with i keep ge tiny z m
    have m := (hY _).1 m
    have : M * q ((a k)⁻¹ • γ⁻¹ • z) ≤ (ℓ : ℝ≥0)⁻¹ * q ((a k')⁻¹ • z) ^ 2 := by
      grw [← low _ m, ← le_div_iff₀' (by positivity)]
      exact far _ (p.far sp ne o o' m)
    unfold τ μ; unfold metric at keep
    grw [mul_left_comm, keep 1 z, this, mul_pow, mul_assoc, ← tiny]
    exact mul_le_mul_left (pow_le_pow_of_le_one zero_le ℓ1.le ((Nat.le_mul_of_pos_left _ d0).trans ((Nat.le_mul_of_pos_left _ C1).trans ge))) _
  have P : (canonical w).Patches (fun k => p.Z k.1) (fun k => {z | (a k)⁻¹ • z ∈ Y k.2}) μ τ (t / 2) := by
    have maps (k) := (Hs.isFn_smul (𝕜 := ⊥) isFn_id (a k)).exists_mapsTo
    refine ⟨half_pos t0, fun _ => p.measurable _, fun k => (maps k R).imp fun _ h z m => by simpa using h ((hY _).1 m), fun k => ?_, fun k => ?_,
      fun k k' n => apart k k' fun _ => n⟩
    · obtain ⟨R₁, r⟩ := maps k R
      refine ((((IsMetric.const (pow_pos c0 2)).power (.expo (w / 4))).mul (isMetric_metric w)).ge R₁ 1).imp fun _ h => h.mono fun i h z m => ?_
      grw [h z (by simpa using r ((hY _).1 m)), low _ ((hY _).1 m)]; rfl
    refine (keeps_metric w).decays_of_ratio (isMetric_metric w).1 (weight fun _ => mul_le_of_le_one_right' (q1 _)) fun s => ?_
    have w0 : 0 < w := wide.trans_lt' (by positivity)
    obtain ⟨m, l⟩ := exists_nat_gt (-s / (w / 4))
    obtain ⟨R₁, h⟩ := small ((ℓ : ℝ≥0)⁻¹ ^ m / M) (by positivity)
    refine (maps k R₁).imp fun R₂ r _ => ?_
    filter_upwards [inv_pow_exponent_le_size (σ := σ) (neg_lt.1 ((div_lt_iff₀ (by positivity)).1 l)), eventually_exponent_nat_mul m (w / 4)] with i b e g z m
    grw [← b, e, pow_mul, ← (le_div_iff₀' (by positivity)).1 (h ((a k)⁻¹ • z) fun o => m.2 (by simpa using r o))]; rfl
  refine P.onto_of_errors (A := fun k i => taylorPoly (expo t i) (a k • y k.2)) (fun _ => p.subset _) (fun _ => isOper_taylorPoly (.expo t) _)
    (fun k => .of_forall fun 𝕜 R₁ => ?_) (fun k => ?_) u
  · obtain ⟨r, r0, e⟩ := (hY k.2).2
    obtain ⟨r', r0, sm, sub⟩ := exists_disc_smul (a k)⁻¹ (a k • y k.2) r0
    rw [inv_smul_smul, e] at sub
    obtain ⟨R₂, b⟩ := P.bounded k
    obtain ⟨s, h⟩ := (weight fun z => pow_le_one' (q1 ((a k)⁻¹ • z)) 2).le R₂ 1
    obtain ⟨s', h'⟩ := (IsCount.expo (σ := σ) t).pow_le_size (1 ⊔ ((ℓ : ℝ≥0) ^ R₁ ⊔ height (a k • y k.2)) / r')
    refine ⟨s + s', ?_⟩
    filter_upwards [h, h'] with i h h' f m z o
    grw [size_add, ← h']
    refine taylorPoly_le_of_disc (Sec_mono sub (fun z m => h z (b (sub z m))) m) sm le_sup_left (fun v => ?_) _
    grw [← le_sup_right (a := (1 : ℝ≥0)), mul_div_cancel₀ _ r0.ne', sub_eq_add_neg, IsUltrametricDist.nnnorm_add_le_max, o.1 v, nnnorm_neg, coord_le_height]
  filter_upwards [sep, Coef.eventually_has (a k • y k.2)] with 𝕜 sep has R₁
  filter_upwards [ge, tiny, eventually_exponent_nat_mul 4 (w / 4), eventually_all.2 fun k' => eventually_imp_distrib_left.2 fun h =>
    eventually_imp_distrib_left.2 (apart (γ := 1) k k' h)] with i ge tiny four apart h m
  rw [show (4 : ℕ) * (w / 4) = w by ring] at four
  obtain ⟨θ, fn, inv, θ0, eq⟩ := pk (a k)⁻¹ 𝕜 (2 * n i)
  replace eq (z) : ‖θ z‖₊ = μ k i z := by simp only [eq, μ, four, n]; ring
  have U {f Y' ρ} (m : f ∈ Sec 𝕜 Y' ρ) : (fun z => θ z * f ((a k)⁻¹ • z)) ∈ Sec 𝕜 {z | (a k)⁻¹ • z ∈ Y'} fun z => ρ ((a k)⁻¹ • z) * μ k i z :=
    ⟨fn.mul (m.1.comp (Hs.isFn_smul isFn_id _)), fun z o => by grw [nnnorm_mul, m.2 _ o, eq, mul_comm]⟩
  have m' : (fun z => (θ (a k • z))⁻¹ * h (a k • z)) ∈ Sec 𝕜 (Y k.2) 1 :=
    ⟨(inv.mul m.1).comp (Hs.isFn_smul isFn_id (a k)), fun z o => by
      rw [nnnorm_mul, nnnorm_inv, eq]; exact inv_mul_le_one_of_le₀ (m.2 _ (by rwa [mem_ofPred, inv_smul_smul])) zero_le⟩
  obtain ⟨f, big, others, e, err, jet⟩ := sep k.2 (expo t i) _ m'
  have bound : (fun z => θ z * f ((a k)⁻¹ • z)) ∈ Sec 𝕜 univ (τ k i) := Sec_mono le_rfl (fun z _ => by
    unfold τ μ; rw [← mul_assoc]; gcongr; generalize (a k)⁻¹ • z = z
    rw [sq, mul_pow (q z), mul_pow M, ← mul_assoc]; gcongr ?_ * _
    grw [pow_le_pow_of_le_one zero_le (q1 z) ge, pow_mul (q z), ← mul_pow, mul_comm, decay]
    exact pow_le_pow_right₀ M1 ((Nat.le_mul_of_pos_left _ C1).trans ge)) (U big)
  refine ⟨_, Sec_mono (subset_univ _) (fun _ _ => le_rfl) bound, ⟨_, Sec_mono le_rfl (fun _ _ => mul_le_mul_left tiny _) (U err), ?_⟩,
    fun k' ne o => ⟨_, ?_, rfl⟩⟩
  · rw [taylorPoly_mul_smul fn big.1 (m'.1.add err.1) jet, ← (isLinear_taylorPoly has _).add m.1 (U err).1]
    congr 1; ext z; simp [mul_add, θ0]
  by_cases e : k'.1 = k.1
  · simp only [μ, show a k' = a k by simp only [a, e]]
    exact Sec_mono le_rfl (fun _ _ => mul_le_mul_left tiny _) (U (others k'.2 fun h => ne (Prod.ext e h)))
  · exact Sec_mono (subset_univ _) (by simpa [Cocycle.one] using apart k' (fun h => (e h.symm).elim) (by simpa [Set.Nonempty] using o)) bound

end SteinbergRankThree.Lam
