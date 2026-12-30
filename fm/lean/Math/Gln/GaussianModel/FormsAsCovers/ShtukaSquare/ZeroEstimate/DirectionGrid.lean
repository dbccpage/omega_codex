import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ZeroEstimate.ShortBases
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ZeroEstimate.Schwarz

noncomputable section
namespace FormsAsCovers.Blur.Zero
open Finset Function Matrix NumberField Filter Topology
open scoped nonZeroDivisors

variable {F K R ι κ P : Type} [Field F] [NumberField F] [Field K] [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype P]
  {N : ℕ} {T ρ : ℝ}

local notation "m" => Fintype.card ι
local notation "e" => Module.finrank ℚ F

def dir (φ : R →+* K) (t : ι → ι ⊕ Unit → R) (i : ι) : K := φ (wedge t (Pi.single (.inl i) 1)) / φ (wedge t (Pi.single (.inr ()) 1))

theorem isSimple_dir {φ : R →+* K} {t : P → ι → ι ⊕ Unit → R} {M} (inj : Injective t) (few : ∀ j, (Set.range (t · j)).ncard ≤ M)
    (chart : ∀ p, φ (wedge (t p) (Pi.single (.inr ()) 1)) ≠ 0) (sep : ∀ p q j, φ (wedge (t p) (t q j)) = 0 → t q j = t p j) : IsSimple M (dir φ <| t ·) := by
  let form (x : ι ⊕ Unit → R) := (fun i => φ (x (.inl i)), φ (x (.inr ())))
  have val (p x) : (form x).1 ⬝ᵥ dir φ (t p) + (form x).2 = 0 ↔ φ (wedge (t p) x) = 0 := by
    rw [← mul_eq_zero_iff_right (chart p)]
    conv_rhs => rw [pi_eq_sum_univ' x]
    simp [form, dir, dotProduct, add_mul, sum_mul, mul_assoc, chart]
  refine ⟨fun p j => form (t p j), fun q p h => inj <| funext fun j => sep p q j ((val ..).1 ?_), fun j => le_trans ?_ (few j),
    fun p => ⟨?_, fun j => ⟨(val ..).2 (by simp), fun q n => Ne.isUnit fun z => n (congrArg form (sep _ _ _ ((val ..).1 z)))⟩⟩⟩
  · rw [show form (t q j) = _ from congrFun h j, val]; simp
  · rw [Set.range_comp' form (t · j)]; exact Set.ncard_image_le
  · have := chart p
    rw [map_wedge, show φ ∘ Pi.single (M := fun _ : ι ⊕ Unit => R) (.inr ()) 1 = Pi.single (.inr ()) 1 by ext; simp [Pi.single_apply], wedge_last] at this
    exact (isUnit_iff_isUnit_det _).2 this.isUnit

theorem eq_zero_of_norm_lt {x : 𝓞 F} (h : ∀ σ : F →+* ℂ, ‖σ x‖ ≤ ρ) (l : ρ < 1) : x = 0 := by
  have := (natAbs_norm_le h).trans_lt (pow_lt_one₀ ((norm_nonneg _).trans (h Classical.ofNonempty)) l Module.finrank_pos.ne')
  simpa using Nat.cast_lt_one.1 this

theorem eq_zero_of_near {A : (F →+* ℂ) → κ → κ → ℂ} {c : κ → 𝓞 F} (near : ∀ σ a b, ‖A σ a b - if a = b then 1 else 0‖ ≤ ρ) (small : Fintype.card κ * ρ ≤ 1 / 2)
    (lt : 4 * ρ < 1) (h : ∀ σ a, ‖∑ b, A σ a b * σ (c b)‖ ≤ 2 * ρ) (b) : c b = 0 := by
  refine eq_zero_of_norm_lt (fun σ => ?_) lt
  obtain ⟨a, -, max⟩ := exists_max_image univ (‖σ <| c ·‖) ⟨b, mem_univ _⟩
  have := norm_sub_le_of_le (h σ a) (norm_sum_le_of_le univ fun b k => norm_mul_le_of_le (near σ a b) (max b k))
  simp only [sub_mul, sum_sub_distrib, sub_sub_cancel, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul] at this
  nlinarith [max b (mem_univ _), norm_nonneg (σ (c a))]

def label (T : ℝ) (t : ι → ι ⊕ Unit → 𝓞 F) (w : ι ⊕ Unit → 𝓞 F) (π : ι → F) (σ : F →+* ℂ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ :=
  rows (fun j a => σ (t j a) / T) fun a => T ^ m * σ (w a + ∑ j, π j * t j a)

def slide (T : ℝ) (π : ι → ℂ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ := fromBlocks ((T : ℂ) • 1) 0 (.of fun _ j => T * π j) (((T : ℂ) ^ m)⁻¹ • 1)

variable {t t' : ι → ι ⊕ Unit → 𝓞 F} {w w' : ι ⊕ Unit → 𝓞 F}

omit [NumberField F] in
theorem slide_mul_label (T0 : T ≠ 0) (π) (σ : F →+* ℂ) : slide T (fun j => -σ (π j)) * label T t w π σ = (rows t w).map (σ ·) := by
  have n : (T : ℂ) ≠ 0 := mod_cast T0
  have c (x y : ℂ) : T * x * (y / T) = x * y := by field_simp
  ext (j | j) a <;> simp [slide, label, rows, Matrix.mul_apply, one_apply, n, c, mul_div_cancel₀]

theorem IsShort.eq_of_wedge (h : IsShort T ρ t) (h' : IsShort T ρ t') (one : wedge t w = 1) (small : m * ρ ≤ 1 / 2) (lt : 4 * ρ < 1) {j}
    (z : wedge t (t' j) = 0) : t' j = t j := by
  obtain ⟨c, eq⟩ := vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det (rows t w)).2 (by simp [← wedge_apply, one])) (t' j - t j)
  replace eq : ∑ i, c (.inl i) • t i + c (.inr ()) • w = t' j - t j := by rw [← eq]; funext a; simp [vecMul, dotProduct, rows]
  have last : c (.inr ()) = 0 := by simpa [one, z] using congrArg (wedge t) eq
  rw [last, zero_smul, add_zero] at eq
  have := eq_zero_of_near (F := F) (A := fun σ a b => σ (t b (.inl a)) / T) (c := (c <| .inl ·)) (fun σ a b => by simpa [eq_comm] using h σ b (.inl a)) small lt fun σ a => by
    have := norm_sub_le_of_le (h' σ j (.inl a)) (h σ j (.inl a))
    rw [sub_sub_sub_cancel_right, sub_eq_iff_eq_add.1 eq.symm] at this
    simpa [add_div, sum_div, mul_div_assoc, mul_comm (_ / _), two_mul] using this
  simpa [this, sub_eq_zero] using eq.symm

theorem exists_centre {β : Set (Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ)} (cell : β ∈ 𝓝 1) : ∀ᶠ ρ in 𝓝[>] 0, ∀ {T} {t : ι → ι ⊕ Unit → 𝓞 F} {w}, 0 < T → IsShort T ρ t →
    wedge t w = 1 → wedge t (Pi.single (.inr ()) 1) ≠ 0 ∧ ∃ x : ι → F, ∀ (π : ι → F) (σ : F →+* ℂ), (∀ j, ‖σ (π j - x j)‖ ≤ ρ / T ^ (m + 1)) → label T t w π σ ∈ β := by
  let Δ (A : ι → ι ⊕ Unit → ℂ) := (Matrix.of fun i j => A i (.inl j)).det
  let A₀ (j : ι) (a : ι ⊕ Unit) : ℂ := if .inl j = a then 1 else 0
  let Ψ (p : (ι → ι ⊕ Unit → ℂ) × (ι → ℂ)) := rows p.1 fun a => (Δ p.1)⁻¹ * (if a = .inr () then 1 else 0) + ∑ j, p.2 j * p.1 j a
  have one : Δ A₀ = 1 := by simp only [Δ, A₀, Sum.inl.injEq]; exact det_one
  have cΔ : Continuous Δ := Continuous.matrix_det (continuous_matrix fun _ _ => by simp only [of_apply]; fun_prop)
  have cΨ : ContinuousAt Ψ (A₀, 0) := continuousAt_pi.2 fun i => continuousAt_pi.2 fun a => by
    cases i <;> simp only [Ψ, rows, of_apply, Sum.elim_inl, Sum.elim_inr] <;> fun_prop (disch := simp [one])
  rw [show 1 = Ψ (A₀, 0) by simp only [Ψ, one]; ext (i | i) (j | j) <;> simp [rows, A₀, one_apply]] at cell
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 (((cΔ.fst'.continuousAt (x := (A₀, (0 : ι → ℂ)))).eventually_ne (y := 0) (by simp [one])).and (cΨ cell))
  filter_upwards [Ioo_mem_nhdsGT ε0] with ρ ⟨ρ0, lt⟩ T t w T0 short unit
  have n : (T : ℂ) ≠ 0 := mod_cast T0.ne'
  have near (σ : F →+* ℂ) (c : ι → ℂ) (h : ∀ j, ‖c j‖ ≤ ρ) := @hε (fun j a => σ (t j a) / T, c) <| lt_of_le_of_lt (max_le
    ((dist_pi_le_iff ρ0.le).2 fun j => (dist_pi_le_iff ρ0.le).2 fun a => by rw [dist_eq_norm]; exact short σ j a) ((dist_pi_le_iff ρ0.le).2 (by simpa using h))) lt
  let B : Matrix ι ι F := .of fun i j => t i (.inl j)
  have det (σ : F →+* ℂ) : (Δ fun j a => σ (t j a) / T) = (T : ℂ)⁻¹ ^ m * σ B.det := by
    rw [σ.map_det, ← det_smul]; exact congrArg Matrix.det (by ext; simp [B, div_eq_inv_mul])
  have B0 : B.det ≠ 0 := fun z => (near Classical.ofNonempty 0 (by simp [ρ0.le])).1 (by simp [det, z])
  obtain ⟨x, hx⟩ := vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det B).2 B0.isUnit) fun j => -w (.inl j)
  refine ⟨fun z => B0 ?_, x, fun π σ h => ?_⟩
  · rw [wedge_last] at z
    exact ((algebraMap (𝓞 F) F).map_det (.of fun i j => t i (.inl j))).symm.trans (by rw [z, map_zero])
  obtain ⟨y, hy⟩ : ∃ y : F, algebraMap _ F ∘ w + ∑ j, x j • algebraMap _ F ∘ t j = y • (Pi.single (.inr ()) 1 : ι ⊕ Unit → F) := ⟨w (.inr ()) + ∑ j, x j * t j (.inr ()), by
    ext (i | i)
    · rw [add_comm]; simpa [vecMul, dotProduct, B, eq_neg_iff_add_eq_zero] using congrFun hx i
    · simp⟩
  obtain rfl : y = B.det⁻¹ := eq_inv_of_mul_eq_one_left <| by
    have := congrArg (wedge (algebraMap _ F ∘ t ·)) hy.symm
    simp only [map_add, map_sum, map_smul, ← map_wedge, unit, wedge_self, wedge_last] at this
    exact this.trans (by simp)
  convert (near σ (fun j => T ^ (m + 1) * σ (π j - x j)) fun j => by
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg T0.le]; exact (le_div_iff₀' (by positivity)).1 (h j)).2 using 0
  refine iff_of_eq (congrArg (rows _ · ∈ β) (funext fun a => ?_))
  have : (w a : F) = B.det⁻¹ * (if a = .inr () then 1 else 0) - ∑ j, x j * t j a := eq_sub_of_add_eq (by have := congrFun hy a; cases a <;> simpa using this)
  have c (u v : ℂ) : (T : ℂ) ^ (m + 1) * u * (v / T) = T ^ m * (u * v) := by field_simp; ring
  simp only [det, this, c, ← mul_sum]
  cases a <;> simp [sub_mul, -mul_eq_mul_left_iff] <;> ring

omit [NumberField F] in
theorem exists_last (one : wedge t w = 1) (h : ∀ j a, (N : 𝓞 F) ∣ t j a - base j a) :
    ∃ w, wedge t w = 1 ∧ ∀ a b, (N : 𝓞 F) ∣ rows t w a b - rows base (Pi.single (.inr ()) 1) a b := by
  have unit : wedge t (w - ∑ j, w (.inl j) • t j) = 1 := by simp [one]
  refine ⟨_, unit, Sum.forall.2 ⟨h, fun _ b => ?_⟩⟩
  simp only [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq] at h ⊢
  generalize Ideal.Quotient.mk (Ideal.span {(N : 𝓞 F)}) = φ at h ⊢
  obtain ⟨y, hy⟩ : ∃ y : 𝓞 F ⧸ Ideal.span {(N : 𝓞 F)}, φ ∘ (w - ∑ j, w (.inl j) • t j) = y • (Pi.single (.inr ()) 1 : ι ⊕ Unit → 𝓞 F ⧸ Ideal.span {(N : 𝓞 F)}) :=
    ⟨φ ((w - ∑ j, w (.inl j) • t j) (.inr ())), by funext a; cases a <;> simp [h, base, Pi.single_apply]⟩
  have := congrArg φ unit
  rw [map_wedge, hy, show (φ ∘ t ·) = base by funext j a; simp [h, base, Pi.single_apply], map_smul, wedge_base] at this
  obtain rfl : y = 1 := by simpa using this
  exact (congrFun hy b).trans (by simp [rows, Pi.single_apply])

variable (F) in
theorem exists_grid {β : Set (Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ)} (cell : β ∈ 𝓝 1) (N0 : 0 < N) : ∀ᶠ C : ℝ in atTop, ∀ᶠ T : ℝ in atTop,
    ∃ (P : Type) (_ : Fintype P) (t : P → ι → ι ⊕ Unit → 𝓞 F) (w : P → ι ⊕ Unit → 𝓞 F), (T ^ ((m + 1) * e)) ^ m ≤ C * Fintype.card P ∧
      (∀ p, (rows (t p) (w p)).det = 1 ∧ ∀ a b, (N : 𝓞 F) ∣ rows (t p) (w p) a b - rows base (Pi.single (.inr ()) 1) a b) ∧
      ∀ (𝔩 : Ideal (𝓞 F)) {U : ℕ}, 0 < U → C * U ^ e * T ^ ((m + 1) * e) ≤ Ideal.absNorm 𝔩 →
        (∀ {K : Type} [Field K] {ψ : 𝓞 F →+* K}, RingHom.ker ψ ≤ 𝔩 → IsSimple ⌊T ^ ((m + 1) * e)⌋₊ (dir ψ <| t ·)) ∧
        ∃ π : P → ι → (Digit F → Fin U) → F,
          (∀ p j u, π p j u ∈ (𝔩 : FractionalIdeal (𝓞 F)⁰ F)⁻¹) ∧ (∀ p (c : ι → _) σ, label T (t p) (w p) (fun j => π p j (c j)) σ ∈ β) ∧
          ∀ p q (c d : ι → _), (∀ j, ∃ o : 𝓞 F, π q j (d j) = π p j (c j) + o) → p = q ∧ c = d := by
  have small (a : ℝ) {b : ℝ} (h : 0 < b) : ∀ᶠ ρ in 𝓝[>] 0, a * ρ < b := nhdsWithin_le_nhds ((tendsto_id.const_mul a).eventually_lt_const (by simpa))
  obtain ⟨δ, δ0, δm, δ4⟩ := (eventually_mem_nhdsWithin.and ((small (Fintype.card (ι ⊕ Unit)) one_half_pos).and (small 4 one_pos))).exists
  have ball : ∀ᶠ A : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ in 𝓝 1, ∀ a b, ‖A a b - if a = b then 1 else 0‖ ≤ δ := eventually_all.2 fun a => eventually_all.2 fun b =>
    (((continuous_id.matrix_elem a b).sub continuous_const).norm.tendsto 1).eventually_le_const (by simpa [one_apply] using δ0)
  obtain ⟨ρ, ρ0 : 0 < ρ, ρm, ρ4, centre⟩ := (eventually_mem_nhdsWithin.and ((small m one_half_pos).and ((small 4 one_pos).and
    (exists_centre (F := F) (inter_mem cell ball))))).exists
  obtain ⟨C₁, bases⟩ := exists_bases F ι N0 ρ0
  obtain ⟨C₂, C0, box⟩ := exists_box F
  filter_upwards [eventually_ge_atTop C₁, eventually_ge_atTop (C₂ / ρ ^ e), eventually_gt_atTop (((m + 1).factorial * (ρ + 1) ^ (m + 1)) ^ e)] with C l₁ l₂ l₃
  filter_upwards [bases, eventually_ge_atTop 1] with T ⟨P, _, t, inj, many, few, h⟩ T1
  have T0 : 0 < T := by positivity
  choose w one cong using fun p => exists_last (h p).1.choose_spec (h p).2.1
  choose chart x hx using fun p => centre T0 (h p).2.2 (one p)
  refine ⟨P, ‹_›, t, w, many.trans (by gcongr), fun p => ⟨wedge_apply (t p) _ ▸ one p, cong p⟩, fun 𝔩 U U0 big => ⟨fun {K _ ψ} ker => ?_, ?_⟩⟩
  · have zero (p) {y : _ → 𝓞 F} (l : ∀ (σ : F →+* ℂ) a, ‖σ (y a)‖ ≤ (ρ + 1) * T) (z : ψ (wedge (t p) y) = 0) : wedge (t p) y = 0 := by
      have lt : ((Algebra.norm ℤ (wedge (t p) y)).natAbs : ℝ) < Ideal.absNorm 𝔩 := (norm_wedge_le ((h p).2.2.norm_le T0) l).trans_lt <| lt_of_lt_of_le (by
        rw [mul_pow (ρ + 1), ← mul_assoc, mul_pow, ← pow_mul]
        exact mul_lt_mul_of_pos_right (l₃.trans_le (le_mul_of_one_le_right (le_trans (by positivity) l₂) (one_le_pow₀ (mod_cast U0)))) (by positivity)) big
      simpa using Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd.1 (Ideal.absNorm_dvd_norm_of_mem (ker z))) (Nat.cast_lt.1 lt)
    exact isSimple_dir inj (fun j => Nat.le_floor (few j)) (fun p => mt (zero p fun σ a => le_trans (b := 1) (by rw [Pi.single_apply]; split_ifs <;> simp) (by nlinarith)) (chart p))
      fun p q j z => (h p).2.2.eq_of_wedge (h q).2.2 (one p) ρm.le ρ4 (zero p ((h q).2.2.norm_le T0 · j) z)
  have ℓ0 : (0 : ℝ) < Ideal.absNorm 𝔩 := lt_of_lt_of_le (by have : 0 < C := lt_of_lt_of_le (by positivity) l₂; positivity) big
  choose π πinj mem close using fun p j => box (.mk0 (𝔩 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ (by simp; rintro rfl; simp at ℓ0)) (X := ρ / T ^ (m + 1)) U0 (by positivity) (by
    rw [Units.val_mk0, map_inv₀, FractionalIdeal.coeIdeal_absNorm, div_pow, ← pow_mul]
    have : C₂ / ρ ^ e * U ^ e * T ^ ((m + 1) * e) ≤ Ideal.absNorm 𝔩 := le_trans (by gcongr) big
    push_cast
    field_simp at this ⊢
    linarith) (x p j)
  have lab (p) (c : ι → _) (σ) := hx p (fun j => π p j (c j)) σ fun j => close ..
  refine ⟨π, mem, fun p c σ => (lab p c σ).1, fun p q c d int => ?_⟩
  choose o ho using int
  obtain rfl : p = q := by
    let γ := rows (t q) (w q + ∑ j, o j • t q j)
    obtain ⟨k, hk⟩ : ∃ k, rows (t p) (w p) * k = γ - rows (t p) (w p) := ⟨_, mul_nonsing_inv_cancel_left _ _ (by simp [← wedge_apply, one])⟩
    have z (a b) : k a b = 0 := eq_zero_of_near (c := (k · b)) (fun σ => (lab p c σ).2) δm.le δ4 (fun σ a => by
      refine le_trans (le_of_eq (congrArg norm ?_)) ((norm_sub_le_of_le ((lab q d σ).2 a b) ((lab p c σ).2 a b)).trans_eq (two_mul _).symm)
      have r (a) : ∑ i, σ (rows (t p) (w p) a i : 𝓞 F) * σ (k i b) = σ (γ a b) - σ (rows (t p) (w p) a b : 𝓞 F) := by
        simpa [Matrix.mul_apply, -Fintype.sum_sum_type] using congrArg (fun A : Matrix _ _ (𝓞 F) => σ (A a b)) hk
      have r₁ (j) : ∑ i, σ (t p j i) * σ (k i b) = σ (t q j b) - σ (t p j b) := r (.inl j)
      have r₂ : ∑ i, σ (w p i) * σ (k i b) = σ ((w q + ∑ j, o j • t q j) b) - σ (w p b) := r (.inr ())
      rw [sub_sub_sub_cancel_right]
      cases a <;> simp only [label, rows, of_apply, Sum.elim_inl, Sum.elim_inr]
      · simp only [div_mul_eq_mul_div, ← sum_div, r₁, sub_div]
      · simp only [mul_assoc, ← mul_sum, map_add, map_sum, map_mul, add_mul, sum_add_distrib, sum_mul, r₂, ho]
        rw [sum_comm]
        simp only [← mul_sum, r₁]
        simp [mul_sub]; ring) a
    exact inj (funext₂ fun j a => (sub_eq_zero.1 ((congrFun₂ hk (.inl j) a).symm.trans (by simp [Matrix.mul_apply, z]))).symm)
  refine ⟨rfl, funext fun j => πinj p j ?_⟩
  have le := div_le_self ρ0.le (one_le_pow₀ (n := m + 1) T1)
  have : o j = 0 := eq_zero_of_norm_lt (ρ := ρ + ρ) (fun σ => by
    simpa [ho] using norm_sub_le_of_le ((close p j (d j) σ).trans le) ((close p j (c j) σ).trans le)) (by linarith)
  simp [ho, this]

end FormsAsCovers.Blur.Zero
