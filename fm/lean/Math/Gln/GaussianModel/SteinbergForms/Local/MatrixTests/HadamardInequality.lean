import Gln.GaussianModel.SteinbergForms.Local.MatrixTests.ZeroEstimate
import Gln.GaussianModel.SteinbergForms.Local.MatrixTests.SmallCorank
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.Bounded
import Mathlib.NumberTheory.Padics.ProperSpace

noncomputable section

namespace SteinbergForms.Local

open GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Matrix Topology Lengths
open SteinbergRankThree.Datum (ℓ)
open Set (Ioc)
open Function (update)
open scoped Polynomial

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {J S S' α : Type} {κ μ : σ → Type} {ρ : J → σ → Type} {t θ θ' ε T : ℝ}

theorem PolyMat.IsInt.eventually {a : PolyMat σ α μ κ} (h : a.IsInt) : ∀ᶠ 𝕜 : Coef in atTop, ∀ i u v d, (a i u v).coeff d ∈ 𝕜.int :=
  let ⟨𝕜, h⟩ := h; (eventually_ge_atTop 𝕜).mono fun _ l i u v d => int_mono l (h i u v d)

theorem PolyMat.IsInt.eval [Finite α] {a : PolyMat σ α μ κ} (h : a.IsInt) {w : α → Cl} (l : ∀ v, ‖w v‖ ≤ 1) : Local.IsInt (a.eval w) :=
  (h.eventually.and (eventually_all.2 fun v => Coef.eventually_mem (w v))).exists.imp fun _ h _ _ _ =>
    MvPolynomial.eval_mem (fun _ _ => h.1 ..) fun v => ⟨h.2 v, l v⟩

variable [∀ i, Fintype (κ i)]

theorem SlowAt.comp {a : S → ∀ i, Matrix (μ i) (κ i) Cl} {l l'} (h : SlowAt a l θ) {f : S' → S} (t : Tendsto f l' l) : SlowAt (fun y => a (f y)) l' θ :=
  fun ε p => let ⟨_, m, h⟩ := h ε p; ⟨_, t m, h.mono fun _ h _ m _ m' => h _ m _ m'⟩

theorem SlowAt.mono {a : S → ∀ i, Matrix (μ i) (κ i) Cl} {l} (h : SlowAt a l θ) (t : θ' ≤ θ) : SlowAt a l θ' :=
  fun ε p => let ⟨U, m, h⟩ := h ε p; ⟨U, m, h.mono fun _ h _ m _ m' => (h _ m _ m').imp fun _ h => ⟨h.1, fun s l => h.2 s (l.trans t)⟩⟩

theorem PolyMat.SlowOn.slowAt [Fintype α] [∀ i, Fintype (μ i)] {a : PolyMat σ α μ κ} {W o} (h : a.SlowOn W θ) (m : o ∈ W) : SlowAt a.eval (𝓝 o) θ := fun ε p => by
  obtain ⟨r, q, b, -, c, -, h⟩ := h ε p
  refine ⟨_, Metric.closedBall_mem_nhds o q, ?_⟩
  filter_upwards [h, mul_small_le c (neg_lt_zero.2 p)] with i ⟨E, e, h⟩ s y x y' x'
  obtain ⟨h, k⟩ := h o m y y' (mem_closedBall_iff_norm.1 x) (mem_closedBall_iff_norm.1 x')
  refine ⟨E, e, fun t l v n d u m => ?_⟩
  have : (a.eval y i *ᵥ v) u = v ⬝ᵥ (a.eval y i - b.eval (Sum.elim y y') i * a.eval y' i) u + (b.eval (Sum.elim y y') i *ᵥ a.eval y' i *ᵥ v) u := by
    rw [dotProduct_comm, mulVec_mulVec]; simp [mulVec, dotProduct, sub_mul]
  rw [this]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ((dot_le (small_gt ..).le (le_one_iff.1 n) (k u m)).trans (small_le_small (by linarith) i)) ?_)
  rw [← neg_add_eq_sub, ← Lengths.small_mul]
  exact Adic.norm_dotProduct_le (small_gt ..).le (small_gt ..).le (fun _ => (h ..).trans (by simpa [small] using s)) d

namespace Lengths

variable [Finite J] (Y : J → K.Sub Unit) {a : S → ∀ j i, Matrix (ρ j i) (κ i) Cl} {l : Filter S}

def Steady (a : S → ∀ j i, Matrix (ρ j i) (κ i) Cl) (θ : ℝ) (l : Filter S) (T : ℝ) : Prop :=
  ∀ ε > 0, ∃ U ∈ l, ∀ h (y : ℕ → S), (∀ k, y k ∈ U) → |thick Y h (fun k => a (y k)) θ - T| ≤ ε

variable {Y} in
theorem Steady.comp (h : Steady Y a θ l T) {f : S' → S} {l'} (t : Tendsto f l' l) : Steady Y (fun y => a (f y)) θ l' T :=
  fun ε p => let ⟨_, m, h⟩ := h ε p; ⟨_, t m, fun _ y => h _ (f <| y ·)⟩

theorem steady_of_slow [HasChart κ] {o : S} {𝕜 : Coef} (s : ∀ j, SlowAt (a · j) l θ) (m : pure o ≤ l) (k : ∀ᶠ y in l, ∀ j i, Entries 𝕜.int (a y j i)) (p : 0 < θ) :
    Steady Y a θ l (test (a o) Y θ) := fun ε q => by
  obtain ⟨e, z, b⟩ := exists_pos_mul_lt q (Nat.card J + θ⁻¹)
  choose U u s using fun j => s j (min e θ) (lt_min z p)
  have n := k.and (eventually_all.2 u)
  have key (h) {y y' : ℕ → S} (x : ∀ k, (∀ j i, Entries 𝕜.int (a (y k) j i)) ∧ ∀ j, y k ∈ U j) (x' : ∀ k, (∀ j i, Entries 𝕜.int (a (y' k) j i)) ∧ ∀ j, y' k ∈ U j) :
      thick Y h (fun k => a (y k)) θ - thick Y h (fun k => a (y' k)) θ ≤ ε := by
    have int {y : ℕ → S} (x : ∀ k, (∀ j i, Entries 𝕜.int (a (y k) j i)) ∧ ∀ j, y k ∈ U j) (j : J) : IsInt fun i => blocks fun k : Fin (many h i) => a (y k) j i :=
      ⟨𝕜, fun i => entries_blocks fun _ => (x _).1 j i⟩
    rw [sub_le_iff_le_add', thick, thick, test, test, div_le_iff₀ p, add_mul, div_mul_cancel₀ _ p.ne']
    grw [length_le_add _ Y (sub_le_self θ (lt_min z p).le), length_le_of_rows (θ := θ) (θ' := θ - min e θ) (ε := e)
      Y (int x') (int x) (by simp), ← b]
    · grw [sub_sub_cancel, sub_le_self θ (lt_min z p).le, min_le_left e θ]; field_simp; linarith
    refine fun j => (s j).mono fun i s => ?_
    choose E c s using fun k : Fin (many h i) => s _ ((x k).2 j) _ ((x' k).2 j)
    refine ⟨(Finset.univ.sigma E).map (Equiv.sigmaEquivProd ..).toEmbedding, ?_, fun v n d u m => ?_⟩
    · grw [Finset.card_map, Finset.card_sigma, Nat.cast_sum, Finset.sum_le_sum fun k _ => c k, min_le_left]; simp [mul_left_comm]
    · rw [blocks_mulVec]; exact s u.1 θ le_rfl _ (comp_le n _) (approxKernel_blocks_iff.1 d _) _ (by simpa using m)
  refine ⟨_, n, fun h y x => ?_⟩
  have : test (a o) Y θ = thick Y h (fun _ => a o) θ := by rw [thick, test, test, length_copies Y fun j => ⟨𝕜, (m n).1 j⟩]
  exact this ▸ abs_sub_le_iff.2 ⟨key h x fun _ => m n, key h (fun _ => m n) x⟩

theorem line_mem {𝕜 : Coef} {w η : Cl} (h : w ∈ 𝕜) (k : η ∈ 𝕜) (b : ℤ_[ℓ]) : Tendsto (fun b : ℤ_[ℓ] => w + (b : ℚ_[ℓ]) • η) (𝓝 b) (𝓝[𝕜] (w + (b : ℚ_[ℓ]) • η)) :=
  tendsto_nhdsWithin_iff.2 ⟨((continuous_subtype_val.smul continuous_const).const_add w).tendsto b, .of_forall fun _ => add_mem h (𝕜.field.smul_mem k)⟩

theorem line_lt {w η : Cl} (h : ‖w‖ < 1) (k : ‖η‖ < 1) (b : ℤ_[ℓ]) : ‖w + (b : ℚ_[ℓ]) • η‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt h ((norm_smul ..).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) b.2).trans_lt k)))

theorem exists_log {η : Cl} (l : ‖η‖ ≤ 1) (z : η ≠ 0) : ∃ A > (0 : ℝ), (ℓ : ℝ) ^ (-A) ≤ ‖η‖ / ℓ :=
  ((eventually_gt_atTop 0).and (((tendsto_rpow_atBot_of_base_gt_one _ ell_gt).comp tendsto_neg_atTop_atBot).eventually_le_const
    (div_pos (norm_pos_iff.2 z) ell_pos))).exists

theorem eventually_thick {a : Cl → ∀ j i, Matrix (ρ j i) (κ i) Cl} {𝕜 : Coef} {w η : Cl} {f : ℤ_[ℓ] → ℝ} (hw : w ∈ 𝕜) (hη : η ∈ 𝕜) (p : 0 < ε)
    (s : ∀ b : ℤ_[ℓ], ∃ T ≤ f b, Steady Y a θ (𝓝[𝕜] (w + (b : ℚ_[ℓ]) • η)) T) :
    ∀ᶠ m : ℕ in atTop, ∀ h (q : ℕ) c, thick Y h (fun k => a (w + η * (q + ℓ ^ m * k : ℕ))) θ ≤ f (q + ℓ ^ m * c) + ε := by
  choose T l s using s
  choose U u s using fun b => s b (ε / 3) (by positivity)
  obtain ⟨d, z, e⟩ := Metric.uniformity_basis_dist.lebesgue_number_lemma_nhds isCompact_univ fun b _ => line_mem hw hη b (u b)
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.2 ell_pos).le (inv_lt_one_of_one_lt₀ ell_gt)).eventually_lt_const z] with m n h q c
  obtain ⟨b, e⟩ := e q trivial
  replace e (k : ℤ_[ℓ]) := @e (q + ℓ ^ m * k) (by
    simpa [UniformSpace.ball] using (mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one k)).trans_lt n)
  linarith [l (q + ℓ ^ m * c), le_of_abs_le (s b h (fun k => w + η * (q + ℓ ^ m * k : ℕ)) fun k => by simpa [Algebra.smul_def, mul_comm η] using e k),
    neg_le_of_abs_le (s b h (fun _ => w + ((q + ℓ ^ m * c : ℤ_[ℓ]) : ℚ_[ℓ]) • η) fun _ => e c),
    le_of_abs_le (s (q + ℓ ^ m * c) h (fun _ => w + ((q + ℓ ^ m * c : ℤ_[ℓ]) : ℚ_[ℓ]) • η) fun _ => mem_of_mem_nhdsWithin (add_mem hw (𝕜.field.smul_mem hη)) (u _))]

theorem exists_thick_le [HasChart κ] {a : Cl → ∀ j i, Matrix (ρ j i) (κ i) Cl} {𝕜 : Coef} {x r w η c : 𝕜.int} {A B C γ δ e : ℝ} {M : ℕ} [NeZero M]
    (P : ∀ j i u v, ∃ F : 𝕜.int[X], ∀ y, (F.eval y).1 = a y j i u v) (A0 : 0 < A) (hA : (ℓ : ℝ) ^ (-A) ≤ ‖η.1‖ / ℓ) (C0 : 0 < C) (hC : (ℓ : ℝ) ^ (-C) ≤ ‖r.1‖ / ℓ)
    (γ0 : 0 < γ) (g : ‖c.1‖ ≤ (ℓ : ℝ) ^ (-γ)) (d : c ∣ x ∧ c ∣ r ∧ c ∣ w ∧ c ∣ η) (e0 : 0 < e) (e1 : e ≤ 1) (δ0 : 0 < δ) (δ1 : δ ≤ 1) (δ2 : δ ≤ γ * e ^ 2 / (2 * A))
    (θ0 : 0 < θ) (m₁ : 1 / M ≤ e) (m₂ : C * e / (A * δ) / M ≤ e) (s : ∀ h, ∑ q : Fin M, thick Y h (fun k => a (w + η * (q + M * k : ℕ))) θ ≤ M * B) :
    ∃ h, thick Y h (fun k => a (x + r * k)) (δ * θ) ≤ B + 4 * e := by
  choose P v using P
  have v (y j i) : valueAt (of (P j i)) y = a y j i := Matrix.ext fun _ _ => v ..
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have h0 : 0 < e * θ / (2 * A * M) := by positivity
  have l := le_merged Y (fun j i => of (P j i)) h0 C0.le hC γ0.le g d (Nat.sub_add_cancel (Nat.ceil_le.2 (mul_le_of_le_one_left M0.le e1))) (mul_pos δ0 θ0)
    (by grw [δ2, ← Nat.le_ceil]; field_simp; rfl)
  grw [test_mono _ Y (mul_pos δ0 θ0) (mul_le_of_le_one_left θ0.le δ1), merged_le (T := B) Y _ h0 A0.le hA θ0 (by simp only [v]; exact s _),
    Nat.ceil_lt_add_one (by positivity)] at l
  simp only [v] at l
  refine ⟨e * θ / (2 * A * M), l.le.trans ?_⟩
  have a : A * (2 * (e * θ / (2 * A * M)) * M) / θ = e := by field_simp
  have b : (e * M + 1) / M = e + 1 / M := by field_simp
  have c : C * (2 * (e * θ / (2 * A * M))) / (δ * θ) = C * e / (A * δ) / M := by field_simp
  linarith only [a, b, c, m₁, m₂]

variable (K) in
theorem hadamard_line {x w η : Cl} (hx : ‖x‖ < 1) (hw : ‖w‖ < 1) (hη : ‖η‖ < 1) (z : η ≠ 0) (p : 0 < ε) :
    ∃ δ ∈ Ioc 0 1, ∀ {J : Type} [Finite J] {κ : σ → Type} {ρ : J → σ → Type} [∀ i, Fintype (κ i)] [HasChart κ] {a : Cl → ∀ j i, Matrix (ρ j i) (κ i) Cl}
      {Y : J → K.Sub Unit} {𝕜 : Coef} {θ B T : ℝ} {f : ℤ_[ℓ] → ℝ}, x ∈ 𝕜 → w ∈ 𝕜 → η ∈ 𝕜 → 0 < θ → (∀ j i u v, ∃ F : 𝕜.int[X], ∀ y, (F.eval y).1 = a y j i u v) →
      Steady Y a (δ * θ) (𝓝[𝕜] x) T → (∀ b : ℤ_[ℓ], ∃ T ≤ f b, Steady Y a θ (𝓝[𝕜] (w + (b : ℚ_[ℓ]) • η)) T) →
      (∀ m, ∃ c : Fin (ℓ ^ m) → ℤ_[ℓ], ∑ q, f (q.1 + ℓ ^ m * c q) ≤ (ℓ ^ m : ℕ) * B) → T ≤ B + ε := by
  obtain ⟨c, m, cx, cw, cη⟩ : ∃ c, (c = x ∨ c = w ∨ c = η) ∧ ‖x‖ ≤ ‖c‖ ∧ ‖w‖ ≤ ‖c‖ ∧ ‖η‖ ≤ ‖c‖ :=
    (Set.exists_max_image {x, w, η} norm (Set.toFinite _) (by simp)).imp fun c h => by simpa using h
  have c0 := (norm_pos_iff.2 z).trans_le cη
  have c1 : ‖c‖ < 1 := by obtain rfl | rfl | rfl := m; exacts [hx, hw, hη]
  obtain ⟨γ, g⟩ := Bop.exists_rpow c0
  have γ0 : 0 < γ := neg_lt_zero.1 ((Real.rpow_lt_rpow_left_iff ell_gt).1 (by rwa [g, Real.rpow_zero]))
  obtain ⟨A, A0, hA⟩ := exists_log hη.le z
  obtain ⟨e, e0, e1, e2⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ e ≤ ε / 6 := ⟨min 1 (ε / 6), by positivity, by simp⟩
  obtain ⟨δ, δ0, δ1, δ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ γ * e ^ 2 / (2 * A) := ⟨min 1 _, lt_min one_pos (by positivity), min_le_left .., min_le_right ..⟩
  refine ⟨δ, ⟨δ0, δ1⟩, fun {J _ κ ρ _ _ a Y 𝕜 θ B T f} kx kw kη θ0 P sx sw mean => ?_⟩
  have kc : c ∈ 𝕜 := by obtain rfl | rfl | rfl := m; exacts [kx, kw, kη]
  obtain ⟨U, u, sx⟩ := sx e e0
  obtain ⟨d, d0, u⟩ := Metric.nhds_basis_closedBall.inf_principal _ |>.mem_iff.1 u
  obtain ⟨r, kr, r0, rd⟩ := 𝕜.exists_norm_le (lt_min d0 c0)
  rw [le_min_iff] at rd
  obtain ⟨C, C0, hC⟩ := exists_log (rd.2.trans c1.le) r0
  have t := tendsto_pow_atTop_atTop_of_one_lt ell_gt
  obtain ⟨m, sw, m₁, m₂⟩ := ((eventually_thick Y kw kη e0 sw).and (((t.const_div_atTop 1).eventually_le_const e0).and
    ((t.const_div_atTop (C * e / (A * δ))).eventually_le_const e0))).exists
  rw [← Nat.cast_pow] at m₁ m₂
  have dv (y : 𝕜.int) (l : ‖y.1‖ ≤ ‖c‖) : (⟨c, kc, c1.le⟩ : 𝕜.int) ∣ y :=
    ⟨⟨_, (Coef.inv_mul_mem_int kc (norm_pos_iff.1 c0)).2 ⟨y.2.1, l⟩⟩, Subtype.ext (mul_inv_cancel_left₀ (norm_pos_iff.1 c0) _).symm⟩
  obtain ⟨h, l⟩ := exists_thick_le (x := ⟨x, kx, hx.le⟩) (r := ⟨r, kr, rd.2.trans c1.le⟩) (w := ⟨w, kw, hw.le⟩) (η := ⟨η, kη, hη.le⟩) (c := ⟨c, kc, c1.le⟩)
    Y P A0 hA C0 hC γ0 g.ge ⟨dv _ cx, dv _ rd.2, dv _ cw, dv _ cη⟩ e0 e1 δ0 δ1 δ2 θ0 m₁ m₂
    (B := B + e) fun h => (mean m).elim fun c l => (Finset.sum_le_sum fun q _ => sw h q.1 (c q)).trans (by rw [Finset.sum_add_distrib, Fin.sum_const, nsmul_eq_mul]; linarith only [l])
  have s := sx h (fun k => x + r * k) fun k => u ⟨by
    simpa using norm_mul_le_of_le rd.1 (IsUltrametricDist.norm_natCast_le_one Cl k), add_mem kx (mul_mem kr (natCast_mem ..))⟩
  linarith only [(sub_le_of_abs_sub_le_left s).trans l, e2]

theorem exists_restrict [DecidableEq α] {𝕜 : Coef} {p : MvPolynomial α Cl} (h : ∀ d, p.coeff d ∈ 𝕜.int) {y : α → Cl} (k : ∀ v, y v ∈ 𝕜.int) (v : α) :
    ∃ F : 𝕜.int[X], ∀ u, (F.eval u).1 = p.eval (update y v u) := by
  refine ⟨∑ d ∈ p.support, .C ⟨_, h d⟩ * ∏ c ∈ d.support, (if c = v then .X else .C ⟨_, k c⟩) ^ d c, fun u => ?_⟩
  simp [MvPolynomial.eval_eq, Polynomial.eval_finsetSum, Polynomial.eval_prod, Function.update_apply, apply_ite]

variable (K) in
def IsTest (θ : ℝ) (T : (α → Cl) → ℝ → ℝ) : Prop :=
  ∃ (J : Type) (_ : Finite J) (κ : σ → Type) (ρ : J → σ → Type) (_ : ∀ i, Fintype (κ i)) (_ : HasChart κ) (a : ∀ j, PolyMat σ α (ρ j) κ) (Y : J → K.Sub Unit),
    (∀ j, (a j).IsInt) ∧ ∀ y, (∀ v, ‖y v‖ < 1) → ∀ t ∈ Ioc 0 θ, ∀ᶠ 𝕜 : Coef in atTop, Steady Y (fun y j => (a j).eval y) t (𝓝[{y | ∀ v, y v ∈ 𝕜}] y) (T y t)

variable (K) in
theorem hadamard_steady [Fintype α] {x w η : α → Cl} (hx : ∀ v, ‖x v‖ < 1) (hw : ∀ v, ‖w v‖ < 1) (hη : ∀ v, ‖η v‖ < 1) (z : ∀ v, η v ≠ 0) (p : 0 < ε) :
    ∃ δ ∈ Ioc 0 1, ∀ {T θ B}, 0 < θ → IsTest K θ T → (∀ b : α → ℤ_[ℓ], T (fun v => w v + (b v : ℚ_[ℓ]) • η v) θ ≤ B) → T x (δ * θ) ≤ B + ε := by
  classical
  suffices ∀ s : Finset α, ∃ δ ∈ Ioc 0 1, ∀ {T t θ B}, t ∈ Ioc 0 θ → IsTest K θ T →
      (∀ b : α → ℤ_[ℓ], T (fun v => if v ∈ s then w v + (b v : ℚ_[ℓ]) • η v else x v) t ≤ B) → T x (δ * t) ≤ B + ε from
    (this .univ).imp fun δ h => ⟨h.1, fun p t b => h.2 ⟨p, le_rfl⟩ t (by simpa using b)⟩
  intro s
  induction s using Finset.induction generalizing ε with
  | empty => exact ⟨1, by simp, fun _ _ h => by simpa using (h 0).trans (le_add_of_nonneg_right p.le)⟩
  | insert v s n ih =>
    obtain ⟨δ, d, ih⟩ := ih (half_pos p)
    obtain ⟨δ', d', key⟩ := hadamard_line K (hx v) (hw v) (hη v) (z v) (half_pos p)
    refine ⟨δ * δ', ⟨mul_pos d.1 d'.1, (mul_le_of_le_one_left d'.1.le d.2).trans d'.2⟩, fun {T t θ B} m h l => ?_⟩
    have m' : δ' * t ∈ Ioc 0 θ := ⟨mul_pos d'.1 m.1, (mul_le_of_le_one_left m.1.le d'.2).trans m.2⟩
    rw [mul_assoc, ← add_halves ε, ← add_assoc]
    refine ih m' h fun b => ?_
    obtain ⟨J, _, κ, ρ, _, _, a, Y, k, h⟩ := h
    set y := fun v => if v ∈ s then w v + (b v : ℚ_[ℓ]) • η v else x v with e
    have hy (c) : ‖y c‖ < 1 := by simp only [y]; split_ifs; exacts [line_lt (hw c) (hη c) _, hx c]
    obtain ⟨𝕜, k, ky, kx, kw, kη⟩ := ((eventually_all.2 fun j => (k j).eventually).and ((eventually_all.2 fun c => Coef.eventually_mem (y c)).and
      ((Coef.eventually_mem (x v)).and ((Coef.eventually_mem (w v)).and (Coef.eventually_mem (η v)))))).exists
    have o {u : Cl} (l : ‖u‖ < 1) {t} (m : t ∈ Ioc 0 θ) : Steady Y (fun u j => (a j).eval (update y v u)) t (𝓝[𝕜] u) (T (update y v u) t) := by
      obtain ⟨𝕜', h, g⟩ := ((h (update y v u) (by grind) t m).and (eventually_ge_atTop 𝕜)).exists
      exact h.comp (f := update y v) ((continuous_const.update v continuous_id).continuousWithinAt.tendsto_nhdsWithin fun u m c => g (by
        simp only [Function.update_apply]; split_ifs; exacts [m, ky c]))
    have := key kx kw kη m.1 (fun j i u c => exists_restrict (k j i u c) (fun c => ⟨ky c, (hy c).le⟩) v) (o (hx v) m') (B := B) (f := fun _ => B)
      (fun c => ⟨_, by convert l (update b v c); grind, o (line_lt (hw v) (hη v) c) m⟩) (by simp)
    rwa [Function.update_eq_self_iff.2 (by simp [y, n])] at this

theorem eventually_int [Finite α] {y : α → Cl} (l : ∀ v, ‖y v‖ < 1) (𝕜 : Coef) : ∀ᶠ w : α → Cl in 𝓝[{y | ∀ v, y v ∈ 𝕜}] y, ∀ v, w v ∈ 𝕜.int :=
  eventually_nhdsWithin_iff.2 ((eventually_all.2 fun v => ((continuous_apply v).norm.tendsto y).eventually_le_const (l v)).mono fun _ h m v => ⟨m v, h v⟩)

end Lengths

variable (K) in
theorem hadamard [Fintype α] {x w η : α → Cl} (hx : ∀ v, ‖x v‖ < 1) (hw : ∀ v, ‖w v‖ < 1) (hη : ∀ v, ‖η v‖ < 1) (z : ∀ v, η v ≠ 0) (p : 0 < ε) :
    ∃ δ > 0, ∀ {J : Type} [Finite J] {κ : σ → Type} {ρ : J → σ → Type} [∀ i, Fintype (κ i)] [HasChart κ] (a : ∀ j, PolyMat σ α (ρ j) κ)
      (Y : J → K.Sub Unit) {θ B : ℝ}, 0 < θ → (∀ j, (a j).IsInt) → (∀ j y, (∀ v, ‖y v‖ < 1) → SlowAt (a j).eval (𝓝 y) θ) →
      (∀ b : α → ℤ_[ℓ], test (fun j => (a j).eval fun v => w v + (b v : ℚ_[ℓ]) • η v) Y θ ≤ B) →
      test (fun j => (a j).eval x) Y (δ * θ) ≤ B + ε := by
  obtain ⟨δ, d, h⟩ := hadamard_steady K hx hw hη z p
  refine ⟨δ, d.1, fun {J i₁ κ ρ i₂ i₃} a Y θ B p k s => h (T := fun y => test (fun j => (a j).eval y) Y) p ⟨J, i₁, κ, ρ, i₂, i₃, a, Y, k, fun y l t m => ?_⟩⟩
  exact (eventually_all.2 fun j => (k j).eventually).mp <| (eventually_all.2 fun v => Coef.eventually_mem (y v)).mono fun 𝕜 o k =>
    steady_of_slow (𝕜 := 𝕜) (a := fun y j => (a j).eval y) Y (fun j => ((s j y l).mono m.2).comp (f := id) nhdsWithin_le_nhds) (pure_le_nhdsWithin o)
      ((eventually_int l 𝕜).mono fun _ h j i u v => MvPolynomial.eval_mem (fun _ _ => k ..) h) m.1

end SteinbergForms.Local
