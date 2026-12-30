import Gln.GaussianModel.SteinbergForms.FactorTheorem.Rotation.LeafFunctionRing
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.DensityTheorem
import Gln.GaussianModel.SteinbergForms.HalfSpace.CanonicalWeight
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.ThreeCircles
import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.HahnBanach

namespace SteinbergForms.Rotation
open Maass SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergForms.Lam Filter Topology Matrix IsUltrametricDist
open Length (MatrixEntryIndex₃ up rowAt)
open SteinbergRankThree (ℓ)
open scoped NNReal MatrixGroups Length

noncomputable section
variable [SteinbergRankThree.Datum] {σ : Scale} {m R J D : ℕ} {z : Hs m} {M N : MatrixEntryIndex₃ m}

def near (J : ℕ) : Set (MatrixEntryIndex₃ m) := {M | ∀ a b, ‖(M - 1) a b‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ J}
def dom (z : Hs m) : Set (MatrixEntryIndex₃ m) := {M | ∀ a ≠ 0, rowAt z M a ≠ 0}
def level (J : ℕ) : Set SL(m + 1, ℚ_[ℓ]) := {s | ∀ a b, ‖(s.1 - 1) a b‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ J}

abbrev Charts (m : ℕ) := Hs m × (Fin (m + 1) → Fin m → Cl)

def chart (z : Hs m) (p : Charts m) : MatrixEntryIndex₃ m := .of fun a => Fin.snoc (p.2 a) (p.1.vec a - ∑ b, p.2 a b * z.vec b.castSucc)
def wide (z : Hs m) (R : ℕ) : Set (MatrixEntryIndex₃ m) := {M | ∃ c : Cl, ‖c‖₊ = 1 ∧ ∃ p ∈ region (Charts m) R, c • chart z p = M}

theorem inv_pow_anti : Antitone ((ℓ : ℝ≥0)⁻¹ ^ · : ℕ → _) := fun _ _ => pow_le_pow_right_of_le_one' (inv_le_one_of_one_le₀ one_lt_ell.le)
theorem near_anti : Antitone (near (m := m)) := fun _ _ l _ h a b => (h a b).trans (inv_pow_anti l)
theorem one_mem_near : (1 : MatrixEntryIndex₃ m) ∈ near J := by simp [near]

theorem nnnorm_le_of_near (h : M ∈ near J) (a b) : ‖M a b‖₊ ≤ 1 := by
  rw [← sub_add_cancel M 1]
  exact (nnnorm_add_le_max ..).trans (max_le (by simpa using near_anti J.zero_le h a b) (by rw [one_apply]; split <;> simp))

theorem mul_mem_near (h : M ∈ near J) (k : N ∈ near J) : M * N ∈ near J := fun a b => by
  rw [show M * N - 1 = M * (N - 1) + (M - 1) by simp [mul_sub]]
  rw [Matrix.add_apply, mul_apply]
  exact (nnnorm_add_le_max ..).trans (max_le (nnnorm_sum_le_of_forall_le fun c _ =>
    (nnnorm_mul ..).trans_le (mul_le_of_le_one_of_le (nnnorm_le_of_near h ..) (k ..))) (h a b))

theorem up_mem_near {s : SL(m + 1, ℚ_[ℓ])} (h : s ∈ level J) : up s.toGL ∈ near J := fun a b =>
  le_of_eq_of_le (by rw [← nnnorm_algebraMap' Cl ((s.1 - 1) a b)]; simp [Length.up_apply, one_apply, -nnnorm_algebraMap']) (h a b)

theorem isCompact_level : IsCompact (level (m := m) J) := by
  refine (congrArg IsCompact ?_).mpr <| SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage (isCompact_univ_pi fun a => isCompact_univ_pi fun b =>
    isCompact_closedBall ((1 : Matrix (Fin (m + 1)) _ ℚ_[ℓ]) a b) ((ℓ : ℝ)⁻¹ ^ J))
  ext s
  refine Iff.trans ?_ (Set.mem_univ_pi.trans (forall_congr' fun _ => Set.mem_univ_pi)).symm
  simp [level, dist_eq_norm, ← NNReal.coe_le_coe]

@[simp] theorem chart_mulVec (p) : chart z p *ᵥ z.vec = p.1.vec := by ext; simp [chart, mulVec, dotProduct, Fin.sum_univ_castSucc, z.vec_last]
@[simp] theorem chart_castSucc (p a) (b : Fin m) : chart z p a b.castSucc = p.2 a b := by simp [chart]
@[simp] theorem rowAt_chart (p) : rowAt z (chart z p) = p.1.form := by rw [rowAt, chart_mulVec]; rfl
theorem chart_mem (p) : chart z p ∈ dom z := by simp [dom]

theorem mul_mem_dom (h : M ∈ dom z) (g) : up g * M ∈ dom z := fun a n => by
  rw [Length.rowAt_mul]; exact h _ fun e => n (vecMul_injective_of_isUnit g.isUnit (by simpa using e))

theorem ext_chart (h : M *ᵥ z.vec = N *ᵥ z.vec) (k : ∀ a (b : Fin m), M a b.castSucc = N a b.castSucc) : M = N :=
  Matrix.ext fun a => Fin.lastCases (by simpa [mulVec, dotProduct, Fin.sum_univ_castSucc, k, z.vec_last] using congrFun h a) (k a)

theorem chart_one : chart z (z, fun a b => (1 : MatrixEntryIndex₃ m) a b.castSucc) = 1 := ext_chart (z := z) (by simp) (by simp)

theorem up_mulVec (g) (y : Hs m) : up g *ᵥ y.vec = y.factor g • (g • y).vec := by
  ext; simp [Hs.vec_smul, Hs.form_apply, mulVec, dotProduct, Length.up_apply, Algebra.smul_def]

theorem nnnorm_mulVec_le {r} (v : z ∈ region (Hs m) R) (h : ∀ a b, ‖M a b‖₊ ≤ r) (a) : ‖(M *ᵥ z.vec) a‖₊ ≤ r * ℓ ^ R :=
  nnnorm_sum_le_of_forall_le (s := .univ) (f := fun b => M a b * z.vec b) fun b _ => by grw [nnnorm_mul, h, z.vec_le_height, mem_region_iff_height.1 v]

theorem nnnorm_rowAt (v : z ∈ region (Hs m) R) (h : M ∈ near (2 * R + 1)) (a) : ‖rowAt z M a‖₊ = ‖z.form a‖₊ := by
  obtain rfl | n := eq_or_ne a 0
  · simp
  have pos := ell_pos
  have : ‖rowAt z (M - 1) a‖₊ < ‖z.form a‖₊ := by
    rw [Length.rowAt_apply]
    refine lt_of_le_of_lt (nnnorm_sum_le_of_forall_le fun b _ => ?_) (mul_lt_of_lt_one_left (by simpa) (inv_lt_one_of_one_lt₀ one_lt_ell))
    grw [nnnorm_smul, nnnorm_mulVec_le v h, nnnorm_le_pi_nnnorm a b, z.le_height_mul_form, mem_region_iff_height.1 v]
    apply le_of_eq; rw [inv_pow]; field
  simpa using (nnnorm_add_eq_max_of_nnnorm_ne_nnnorm this.ne).trans (max_eq_right this.le)

theorem near_subset_dom (v : z ∈ region (Hs m) R) : near (2 * R + 1) ⊆ dom z := fun M h a n => by
  rw [← nnnorm_ne_zero_iff, nnnorm_rowAt v h]; simpa

theorem near_subset_wide (v : z ∈ region (Hs m) R) : near (2 * R + 1) ⊆ wide z R := fun M h => by
  have e : ‖(M *ᵥ z.vec) (.last m)‖₊ = 1 := by simpa [rowAt, z.vec_last] using nnnorm_rowAt v h (Pi.single (.last m) 1)
  have n : (M *ᵥ z.vec) (.last m) ≠ 0 := fun k => by simp [k] at e
  let y : Hs m := .of (M *ᵥ z.vec) (Fintype.linearIndependent_iff.2 fun a k => congrFun (not_imp_not.1 (near_subset_dom v h a) k))
  have k (a) : y.form a = ((M *ᵥ z.vec) (.last m))⁻¹ * rowAt z M a := by simp [y, Hs.of, Hs.form_apply, Length.rowAt_apply, Finset.mul_sum]
  refine ⟨_, e, (y, fun a b => ((M *ᵥ z.vec) (.last m))⁻¹ * M a b.castSucc), mem_region_prod.2 ⟨?_, ?_⟩,
    ext_chart (z := z) (by simp [smul_mulVec, y, Hs.of, n]) (by simp [n])⟩
  · rwa [mem_region_iff_height, height_congr (z := z) (spread_eq_one.2 (by simp [k, e, nnnorm_rowAt v h])), ← mem_region_iff_height]
  · simpa [e] using fun a (b : Fin m) => (nnnorm_le_of_near h a b.castSucc).trans (one_le_pow₀ one_lt_ell.le)

theorem chart_mem_near (v : z ∈ region (Hs m) R) {p : Charts m} (h : p ∈ disc (z, fun a b => (1 : MatrixEntryIndex₃ m) a b.castSucc) ((ℓ : ℝ≥0)⁻¹ ^ (J + R))) :
    chart z p ∈ near J := fun a => by
  have l := inv_pow_anti (J.le_add_right R)
  refine Fin.lastCases ?_ fun b => by simpa using! (h (.inr ⟨a, b, ()⟩)).trans l
  rw [← chart_one (z := z)]
  simp only [Matrix.sub_apply, chart, of_apply, Fin.snoc_last]
  rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib]
  refine nnnorm_sub_le_of_le (a.lastCases (by simp [Hs.vec_last]) fun a => (h (.inl a)).trans l) (nnnorm_sum_le_of_forall_le fun b _ => ?_)
  rw [← sub_mul, nnnorm_mul]
  refine (mul_le_mul' (h (.inr ⟨a, b, ()⟩)) ((z.vec_le_height _).trans (mem_region_iff_height.1 v))).trans ?_
  simp [pow_add, ell_pos.ne']

variable (m) in
theorem exists_special : ∃ r > (0 : ℝ≥0), ∀ k : Var (MatrixEntryIndex₃ m) → ℚ_[ℓ], ‖k‖₊ ≤ r → ∃ c : Cl, ‖c‖₊ = 1 ∧ ∃ s ∈ level 0,
    c • up s.toGL = 1 + .of fun a b => algebraMap _ Cl (k (a, b)) := by
  have det : ∀ᶠ k : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[ℓ] in 𝓝 1, k.det ∈ Metric.sphere 0 1 :=
    continuous_id.matrix_det.continuousAt.eventually_mem ((IsUltrametricDist.isOpen_sphere _ one_ne_zero).mem_nhds (by simp))
  obtain ⟨r, p, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((Continuous.tendsto' (f := fun k : Var (MatrixEntryIndex₃ m) → ℚ_[ℓ] => 1 + of fun a b => k (a, b))
    (continuous_const.add (continuous_matrix fun _ _ => continuous_apply _)) 0 1 (add_zero _)).eventually (det.and (Length.eventually_special m)))
  lift r to ℝ≥0 using p.le
  refine ⟨r ⊓ 1, lt_min p one_pos, fun k l => ?_⟩
  obtain ⟨d, c, s, e⟩ := h (mem_closedBall_zero_iff.2 (l.trans inf_le_left))
  replace e : c.1 • s.1 = 1 + of fun a b => k (a, b) := by rw [← e]; ext; simp
  have u : ‖c.1‖₊ = 1 := NNReal.eq (by simpa [← e, pow_eq_one_iff_of_nonneg] using d)
  have one (a b : Fin (m + 1)) : ‖(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[ℓ]) a b‖₊ ≤ 1 := by rw [one_apply]; split <;> simp
  refine ⟨algebraMap _ _ c.1, by simpa, s, fun a b => ?_, Matrix.ext fun a b => by
    simpa [one_apply, Length.up_apply, -algebraMap_smul] using congr(algebraMap _ Cl ($e a b))⟩
  have : ‖(c.1 • s.1) a b‖₊ ≤ 1 := e ▸ (nnnorm_add_le_max ..).trans (max_le (one a b) ((nnnorm_le_pi_nnnorm k _).trans (l.trans inf_le_right)))
  rw [sub_eq_add_neg]; exact (nnnorm_add_le_max ..).trans (by simpa [u, one] using this)

theorem exists_eventually_pow_expo_le_size (c : ℝ≥0) : ∃ C > 0, ∀ σ : Scale, ∀ t > 0, ∀ᶠ i : σ in σ.𝒰, c ^ expo t i ≤ size (C * t) i := by
  obtain ⟨n, l⟩ := pow_unbounded_of_one_lt c one_lt_ell
  refine ⟨n + 1, by positivity, fun σ t p => ?_⟩
  filter_upwards [eventually_exponent_nat_mul n t, pow_exponent_le_size (s := n * t) (t := (n + 1) * t) (by positivity) (by linarith)] with i e k
  grw [l, ← pow_mul, ← e, k]

theorem of_circles {P : Type} [Leaf P] {A I O : Set P} {C : ℕ} (h : ∀ 𝕜 (n : ℕ), ∀ f ∈ Integral 𝕜 O, (∀ y ∈ I, ‖f y‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ (C * n)) →
    ∀ y ∈ A, ‖f y‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ n) {δ : ℝ} (p : 0 < δ) (b) : ∀ᶠ i : σ in σ.𝒰, ∀ f ∈ Reg P, (∀ y ∈ O, ‖f y‖₊ ≤ size b i) →
      (∀ y ∈ I, ‖f y‖₊ ≤ size (b - (2 * C + 2) * δ) i) → ∀ y ∈ A, ‖f y‖₊ ≤ size (b - δ) i := by
  filter_upwards [eventually_exponent_nat_mul C (2 * δ), size_le_inv_pow_exponent (s := -((2 * C + 2) * δ)) (t := C * (2 * δ)) (neg_neg_of_pos (by positivity)) (by linarith),
    inv_pow_exponent_le_size (s := 2 * δ) (t := -(3 / 2 * δ)) (by linarith), mul_size_le ℓ (s := -(3 / 2 * δ)) (t := -δ) (by linarith)] with i e lo hi l f r o k y a
  obtain ⟨𝕜, r⟩ := Eventually.exists r
  obtain ⟨c, m, -, u, v⟩ := exists_norm_near (size_pos (-b) i)
  have := h 𝕜 (expo (2 * δ) i) (c * f ·) ⟨(isFn_const (m _)).mul r, fun y a => by grw [nnnorm_mul, u, o y a, ← size_add]; simp⟩
    (fun y a => by grw [nnnorm_mul, u, k y a, ← size_add, ← e, ← lo]; simp) y a
  rw [← mul_le_mul_iff_right₀ (size_pos (-b) i), ← size_add]
  grw [v, mul_right_comm, ← nnnorm_mul, this, hi, mul_comm, l]; simp

theorem exists_circles (P : Type) [Leaf P] (R) {r : ℝ≥0} (p : 0 < r) : ∃ C > (1 : ℝ), ∀ z ∈ region P R, ∀ (σ : Scale) (b), ∀ δ > 0, ∀ᶠ i : σ in σ.𝒰, ∀ f ∈ Reg P,
    (∀ y ∈ region P (R + 1), ‖f y‖₊ ≤ size b i) → (∀ y, (∃ a : Var P → ℚ_[ℓ], ‖a‖₊ ≤ r ∧ ∀ v, coord y v - coord z v = algebraMap _ Cl (a v)) →
      ‖f y‖₊ ≤ size (b - C * δ) i) → ∀ y ∈ region P R, ‖f y‖₊ ≤ size (b - δ) i :=
  let ⟨C, h⟩ := small_of_translates P R p
  ⟨2 * C + 2, by linarith [C.cast_nonneg (α := ℝ)], fun z v _ b _ d => of_circles (I := {y | ∃ _, _})
    (fun 𝕜 n f a k => h z v 𝕜 n f a fun a l y _ e => k y ⟨a, l, e⟩) d b⟩

structure Tame (z : Hs m) (R D : ℕ) (G : MatrixEntryIndex₃ m → Cl) : Prop where
  near : ∃ p ∈ Reg (MatrixEntryIndex₃ m), ∀ M ∈ near (2 * R + 1), ‖G M‖₊ = ‖p M‖₊
  reg : (fun p => G (chart z p)) ∈ Reg _
  smul : ∃ k ≤ D, ∀ c ≠ (0 : Cl), ∀ M ∈ dom z, G (c • M) = c⁻¹ ^ k * G M
  poly (y B) : (fun c : Cl => G (chart z (y, c • B))) ∈ polys D

theorem Tame.unit {G} (h : Tame z R D G) {c : Cl} (u : ‖c‖₊ = 1) (d : M ∈ dom z) : ‖G (c • M)‖₊ = ‖G M‖₊ := by
  obtain ⟨k, -, e⟩ := h.smul
  rw [e c (by rintro rfl; simp at u) M d]; simp [u]

structure IsFamily (z : Hs m) (R : ℕ) (w : ℝ) (𝔉 : Filter (σ × (MatrixEntryIndex₃ m → Cl))) : Prop where
  mem : z ∈ region (Hs m) R
  pos : 0 < w
  scale : Tendsto Prod.fst 𝔉 σ.𝒰
  tame : ∀ᶠ x in 𝔉, Tame z R (expo w x.1) x.2
  move {K : Set SL(m + 1, ℚ_[ℓ])} {p} : IsCompact K → Filter.Eventually p 𝔉 → ∀ᶠ x in 𝔉, ∀ s ∈ K, p (x.1, fun M => x.2 (up s.toGL * M))

def Bd (𝔉 : Filter (σ × (MatrixEntryIndex₃ m → Cl))) (A : Set (MatrixEntryIndex₃ m)) (c : ℝ) : Prop := ∀ᶠ x in 𝔉, ∀ M ∈ A, ‖x.2 M‖₊ ≤ size c x.1

theorem Bd.mono {𝔉 : Filter (σ × (MatrixEntryIndex₃ m → Cl))} {A B a b} (h : Bd 𝔉 A a) (s : B ⊆ A) (l : a ≤ b) : Bd 𝔉 B b :=
  Eventually.mono h fun _ h M k => (h M (s k)).trans (size_mono l)

variable (m)

theorem exists_near : ∃ C > (1 : ℝ), ∀ {σ : Scale} {z : Hs m} {R J w b δ 𝔉}, IsFamily (σ := σ) z R w 𝔉 → 2 * R + 1 ≤ J → 0 < δ →
    Bd 𝔉 (near J) b → Bd 𝔉 {1} (b - C * δ) → Bd 𝔉 (near (J + 1)) (b - δ) := by
  obtain ⟨r, p, special⟩ := exists_special m
  obtain ⟨C, l, h⟩ := exists_circles (MatrixEntryIndex₃ m) 0 (lt_min p one_pos)
  have reg {M : MatrixEntryIndex₃ m} {R} : M ∈ region (MatrixEntryIndex₃ m) R ↔ ∀ a b, ‖M a b‖₊ ≤ ℓ ^ R := ⟨fun h a b => h.1 (a, b), fun h => ⟨fun _ => h _ _, nofun⟩⟩
  have pos := ell_pos
  have ne : (ℓ : Cl) ≠ 0 := nnnorm_ne_zero_iff.1 (by simpa using pos.ne')
  refine ⟨C, l, fun {σ z R J w b δ 𝔉} F le d out rat => ?_⟩
  filter_upwards [out, F.move (isCompact_level (J := 0)) rat, F.tame, F.scale.eventually (h 0 (reg.2 (by simp)) σ b δ d)] with x out rat tame h M k
  obtain ⟨p, m, e⟩ := tame.near
  have mem {N} (k : N ∈ region (MatrixEntryIndex₃ _) 1) : 1 + (ℓ : Cl) ^ (J + 1) • N ∈ near J := fun a b => by
    grw [add_sub_cancel_left, Matrix.smul_apply, nnnorm_smul, reg.1 k]; simp [pow_succ, pos.ne']
  have := h (fun N => p (1 + (ℓ : Cl) ^ (J + 1) • N)) (IsReg.comp m (isReg_of_coord rfl fun v =>
    (Reg _).add_mem (isReg_const _) ((Reg _).mul_mem (isReg_const _) (co v).2))) (fun N k => e _ (near_anti le (mem k)) ▸ out _ (mem k)) ?_
    (((ℓ : Cl) ^ (J + 1))⁻¹ • (M - 1)) (reg.2 fun a b => by grw [Matrix.smul_apply, nnnorm_smul, k a b]; simp [pos.ne'])
  · simpa [ne, e M (near_anti (by omega) k)] using this
  rintro N ⟨a, l, q⟩
  obtain ⟨c, u, s, k, eq⟩ := special ((ℓ : ℚ_[ℓ]) ^ (J + 1) • a) (by
    rw [nnnorm_smul, ← Nat.cast_pow]; exact mul_le_of_le_one_of_le (IsUltrametricDist.nnnorm_natCast_le_one ..) (l.trans inf_le_left))
  replace q (i j) : N i j = algebraMap _ Cl (a (i, j)) := by simpa using q (i, j)
  rw [← e _ (near_anti le (mem (reg.2 fun i j => by grw [q, nnnorm_algebraMap', nnnorm_le_pi_nnnorm a, l, inf_le_right, pow_one, one_lt_ell.le]))),
    show 1 + _ • N = c • up s.toGL by rw [eq]; ext; simp [q], ← mul_one (up _), tame.unit u (mul_mem_dom (by simp [dom]) _)]
  exact rat s k 1 rfl

theorem exists_wide (R J) : ∃ C > (1 : ℝ), ∀ {σ : Scale} {z : Hs m} {w b δ 𝔉}, IsFamily (σ := σ) z R w 𝔉 → 0 < δ →
    Bd 𝔉 (wide z (R + 1)) b → Bd 𝔉 (near J) (b - C * δ) → Bd 𝔉 (wide z R) (b - δ) := by
  obtain ⟨C, l, h⟩ := exists_circles (Charts m) R (pow_pos (inv_pos.2 ell_pos) (J + R))
  refine ⟨C, l, fun {σ z w b δ 𝔉} F d out rat => ?_⟩
  filter_upwards [out, rat, F.tame, F.scale.eventually (h (z, fun a b => (1 : MatrixEntryIndex₃ m) a b.castSucc) (mem_region_prod.2 ⟨F.mem, by
    simpa using fun a (b : Fin m) => (nnnorm_le_of_near (J := 0) one_mem_near a b.castSucc).trans (one_le_pow₀ one_lt_ell.le)⟩) σ b δ d)] with x out rat tame h
  rintro _ ⟨c, u, p, k, rfl⟩
  rw [tame.unit u (chart_mem p)]
  exact h _ tame.reg (fun p k => out _ ⟨1, by simp, p, k, by simp⟩)
    (fun p ⟨a, l, e⟩ => rat _ (chart_mem_near F.mem fun v => by grw [e, nnnorm_algebraMap', nnnorm_le_pi_nnnorm a, l])) p k

theorem exists_grow (p : 1 ≤ R) : ∃ C > (0 : ℝ), ∀ {σ : Scale} {z : Hs m} {w b 𝔉}, IsFamily (σ := σ) z R w 𝔉 →
    Bd 𝔉 (wide z R) b → Bd 𝔉 (wide z (R + 1)) (b + C * w) := by
  obtain ⟨K, cK, mem⟩ := exists_isCompact (m := m) (R + 1)
  obtain ⟨J, big⟩ : ∃ J : ℕ, ∀ s ∈ K, ∀ a, ‖s.1 a‖₊ ≤ ℓ ^ J := by
    obtain ⟨B, l⟩ := cK.bddAbove_image (f := fun s => ‖fun a b => s.1 a b‖₊) (by fun_prop)
    obtain ⟨J, k⟩ := pow_unbounded_of_one_lt B one_lt_ell
    exact ⟨J, fun s m => pi_nnnorm_le_iff.1 ((l ⟨s, m, rfl⟩).trans k.le)⟩
  obtain ⟨C, c, pow⟩ := exists_eventually_pow_expo_le_size (ℓ ^ 1 * ℓ ^ J * ℓ ^ (2 + J + J))
  refine ⟨C, c, fun {σ z w b 𝔉} F h => ?_⟩
  filter_upwards [F.move cK h, F.tame, F.scale.eventually (pow σ w F.pos)] with x h tame pow
  rintro _ ⟨c, u, ⟨y, B⟩, k, rfl⟩
  obtain ⟨v, k⟩ := mem_region_prod.1 k
  obtain ⟨s, ch⟩ := exists_smul_mem_chamber y
  replace ch := chamber_subset ch
  have m₁ := mem s y v (region_mono (by omega) ch)
  have m₂ := mem s⁻¹ _ (region_mono (by omega) ch) (by simpa using v)
  have small : ‖(y.factor s.toGL)⁻¹‖₊ ≤ ℓ ^ 1 * ℓ ^ J := by
    rw [inv_eq_of_mul_eq_one_left ((Hs.factor_mul s⁻¹.toGL s.toGL y).symm.trans (by simp))]
    exact (Hs.form_le_height ..).trans (mul_le_mul' (mem_region_iff_height.1 ch) (big _ m₂ _))
  have pos := ell_pos
  have one := one_lt_ell.le
  grw [tame.unit u (chart_mem _), size_add, ← pow, mul_pow, ← mul_assoc, ← one_smul Cl B]
  refine bernstein (tame.poly y B) _ fun c l => ?_
  obtain ⟨n, le, e⟩ := tame.smul
  let q : Charts m := (s • y, fun a b => (y.factor s.toGL)⁻¹ * ∑ j, up s.toGL a j * (c * B j b))
  have eq : up s.toGL * chart z (y, c • B) = y.factor s.toGL • chart z q :=
    ext_chart (z := z) (by simp [← mulVec_mulVec, smul_mulVec, up_mulVec, q, Hs.sl_smul]) (by simp [q, mul_apply])
  rw [show chart z (y, c • B) = y.factor s.toGL • (up s⁻¹.toGL * chart z q) by rw [← mul_smul_comm, ← eq, ← mul_assoc, ← map_mul]; simp,
    e _ (by simp) _ (mul_mem_dom (chart_mem q) _), nnnorm_mul, nnnorm_pow, mul_comm]
  refine mul_le_mul' (h _ m₂ _ ⟨1, by simp, q, mem_region_prod.2 ⟨region_mono p ch, ?_⟩, by simp⟩) (pow_le_pow small (one_le_mul (one_le_pow₀ one) (one_le_pow₀ one)) le)
  simp only [mem_region_pi, mem_region_line, q, Finset.mul_sum] at k ⊢
  refine fun a b => nnnorm_sum_le_of_forall_le fun j _ => ?_
  have : ‖up s.toGL a j‖₊ ≤ ℓ ^ J := (nnnorm_algebraMap' ..).trans_le (pi_nnnorm_le_iff.1 (big s m₁ a) j)
  grw [nnnorm_mul, nnnorm_mul, nnnorm_mul, small, this, l, k]
  apply le_of_eq; rw [inv_pow]; field

theorem exists_side (p : 1 ≤ R) : ∃ C > (0 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ {σ : Scale} {z : Hs m} {w a b 𝔉}, IsFamily (σ := σ) z R w 𝔉 →
    Bd 𝔉 (wide z R) b → Bd 𝔉 {1} a → ∀ J : ℕ, Bd 𝔉 (near (2 * R + 1 + J)) (a + θ ^ J * (C * w)) := by
  obtain ⟨A, a₁, hA⟩ := exists_near m
  obtain ⟨B, b₁, hB⟩ := exists_wide m R (2 * R + 1 + 1)
  obtain ⟨C, c₀, hC⟩ := exists_grow m p
  have θ₀ := sub_pos.2 (inv_lt_one_of_one_lt₀ a₁)
  refine ⟨A * (B * (C + 1)), by positivity, 1 - A⁻¹, ⟨θ₀, sub_lt_self _ (by positivity)⟩, fun {σ z w a b 𝔉} F out rat J => ?_⟩
  have := F.pos
  induction J with
  | succ J ih =>
    exact (hA (δ := (1 - A⁻¹) ^ J * (B * (C + 1) * w)) F (by omega) (by positivity) ih (rat.mono le_rfl (by linarith))).mono le_rfl (le_of_eq (by rw [pow_succ]; field))
  | zero =>
    obtain ⟨n, l⟩ := exists_lt_nsmul this (b - (a + A * (B * (C + 1)) * w))
    replace out : Bd 𝔉 (wide z R) (a + A * (B * (C + 1)) * w + n * w) := out.mono le_rfl (by rw [nsmul_eq_mul] at l; linarith)
    clear l
    induction n with
    | zero => exact out.mono (near_subset_wide F.mem) (by simp)
    | succ n ih =>
      have x : 0 ≤ n * w := by positivity
      push_cast at out
      exact ih ((hB (δ := (C + 1) * w) F (by positivity) (hC F out) ((hA (δ := B * (C + 1) * w) F le_rfl (by positivity)
        (out.mono (near_subset_wide F.mem) le_rfl) (rat.mono le_rfl (by linarith))).mono le_rfl (by linarith [mul_pos c₀ this]))).mono le_rfl (by linarith))

end
end SteinbergForms.Rotation
