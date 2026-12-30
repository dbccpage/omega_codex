import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.Toric

noncomputable section

namespace FormsAsCovers.Blur.Long
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand.Count Filter Topology Finset
open Grand.Volume (Exact)
open Maass.Varieties.Volume (exists_root exists_chord tangent)
open Multiset (replicate replicate_succ cons_add add_cons)

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {I : Type} {𝒰 : Ultrafilter I} {W X Y X' Y' G J M B : I → Sys Ω} {𝓑 : Submonoid (I → Sys Ω)} {d : ℕ} {μ μ' Λ Λ' : ℝ}

namespace Volumes

section
variable {hull : (I → Sys Ω) → ℝ → ℝ} (𝓥 : Volumes k 𝒰 hull W 𝓑 d)

theorem pow (x : X ∈ 𝓑) (a : ℕ) (L) : 𝓥.inter (X ^ a ::ₘ L) = a * 𝓥.inter (X ::ₘ L) := by
  induction a with
  | zero => simpa using 𝓥.mul (L := L) (one_mem _) (one_mem _)
  | succ a e => rw [pow_succ, 𝓥.mul (pow_mem x a) x, e]; push_cast; ring

theorem replicate_pow (x : X ∈ 𝓑) (a n : ℕ) (L) : 𝓥.inter (replicate n (X ^ a) + L) = a ^ n * 𝓥.inter (replicate n X + L) := by
  induction n generalizing L with
  | zero => simp
  | succ n e => rw [replicate_succ, cons_add, 𝓥.pow x, ← add_cons, e, replicate_succ, cons_add, add_cons]; ring

theorem replicate_mul (x : X ∈ 𝓑) (y : Y ∈ 𝓑) (n : ℕ) (L) :
    𝓥.inter (replicate n (X * Y) + L) = ∑ p ∈ antidiagonal n, n.choose p.1 * 𝓥.inter (replicate p.1 X + (replicate p.2 Y + L)) := by
  induction n generalizing L with
  | zero => simp
  | succ n e =>
    rw [sum_antidiagonal_choose_succ_mul fun i j => 𝓥.inter (replicate i X + (replicate j Y + L)), replicate_succ, cons_add, 𝓥.mul x y, ← add_cons, ← add_cons, e, e, add_comm]
    simp only [replicate_succ, cons_add, add_cons]
    exact congrArg _ (sum_congr rfl fun p m => by rw [Nat.choose_symm_of_eq_add (mem_antidiagonal.1 m).symm])

theorem vol_mul (x : X ∈ 𝓑) (y : Y ∈ 𝓑) (a b : ℕ) :
    𝓥.vol (X ^ a * Y ^ b) = ∑ p ∈ antidiagonal d, d.choose p.1 * (a ^ p.1 * b ^ p.2) * (𝓥.inter (replicate p.1 X + replicate p.2 Y) / d.factorial) := by
  rw [vol, ← add_zero (replicate d _), 𝓥.replicate_mul (pow_mem x a) (pow_mem y b), sum_div]
  exact sum_congr rfl fun p _ => by rw [𝓥.replicate_pow x, add_zero, add_comm, 𝓥.replicate_pow y, add_comm]; ring

theorem vol_pow (x : X ∈ 𝓑) (a : ℕ) : 𝓥.vol (X ^ a) = a ^ d * 𝓥.vol X := by simpa [vol, mul_div_assoc] using congrArg (· / (d.factorial : ℝ)) (𝓥.replicate_pow x a d 0)
theorem vol_nonneg (X) : 0 ≤ 𝓥.vol X := div_nonneg (𝓥.nonneg _) (by positivity)

structure InterNumberLe (X Y : I → Sys Ω) : Prop where
  left : X ∈ 𝓑
  right : Y ∈ 𝓑
  le (L) : 𝓥.inter (X ::ₘ L) ≤ 𝓥.inter (Y ::ₘ L)

def colength (G M : I → Sys Ω) (t : ℕ) : ℝ := 𝓥.vol (G * G ^ t) - 𝓥.vol (M * G ^ t)

variable {𝓥}

namespace InterNumberLe
theorem of_longLe (x : X ∈ 𝓑) (y : Y ∈ 𝓑) (h : LongLe k 𝒰 hull W X Y) : 𝓥.InterNumberLe X Y := ⟨x, y, fun _ => 𝓥.mono x y h⟩
theorem refl (x : X ∈ 𝓑) : 𝓥.InterNumberLe X X := ⟨x, x, fun _ => le_rfl⟩
theorem trans (h : 𝓥.InterNumberLe X Y) (h' : 𝓥.InterNumberLe Y X') : 𝓥.InterNumberLe X X' := ⟨h.1, h'.2, fun L => (h.3 L).trans (h'.3 L)⟩

theorem mul (h : 𝓥.InterNumberLe X Y) (h' : 𝓥.InterNumberLe X' Y') : 𝓥.InterNumberLe (X * X') (Y * Y') :=
  ⟨mul_mem h.1 h'.1, mul_mem h.2 h'.2, fun L => by rw [𝓥.mul h.1 h'.1, 𝓥.mul h.2 h'.2]; exact add_le_add (h.3 L) (h'.3 L)⟩

theorem inter (h : 𝓥.InterNumberLe X Y) (n L) : 𝓥.inter (replicate n X + L) ≤ 𝓥.inter (replicate n Y + L) := by
  induction n generalizing L with
  | zero => rfl
  | succ n e => grw [replicate_succ, cons_add, h.3, ← add_cons, e, replicate_succ, cons_add, add_cons]

theorem vol (h : 𝓥.InterNumberLe X Y) : 𝓥.vol X ≤ 𝓥.vol Y := div_le_div_of_nonneg_right (by simpa using h.inter d 0) (by positivity)

theorem inter_eq (h : 𝓥.InterNumberLe M G) (fin : ∀ t, 𝓥.colength G M t ≤ μ) {i j} (e : i + j = d) (z : j ≠ 0) : 𝓥.inter (replicate i M + replicate j G) / d.factorial = 𝓥.vol G := by
  have le p (m : p ∈ antidiagonal d) : 𝓥.inter (replicate p.1 M + replicate p.2 G) / d.factorial ≤ 𝓥.inter (replicate p.1 G + replicate p.2 G) / d.factorial := by grw [h.inter]
  have m : (i, j) ∈ antidiagonal d := by simpa
  rw [Volumes.vol, show replicate d G = _ from e ▸ Multiset.replicate_add i j G]
  refine (le _ m).antisymm (not_lt.1 fun lt => ?_)
  obtain ⟨t, o⟩ := (((((tendsto_pow_atTop z).comp tendsto_natCast_atTop_atTop).const_mul_atTop (Nat.cast_pos.2 (Nat.choose_pos (show i ≤ d by omega)))).atTop_mul_const
    (sub_pos.2 lt)).eventually_gt_atTop μ).exists
  have a := 𝓥.vol_mul h.1 h.2 1 t
  have b := 𝓥.vol_mul h.2 h.2 1 t
  simp only [pow_one, Nat.cast_one, one_pow, one_mul] at a b
  refine o.not_ge ((fin t).trans' ?_)
  simp only [colength, a, b, ← sum_sub_distrib, ← mul_sub]
  exact (single_le_sum (fun p m => mul_nonneg (show (0 : ℝ) ≤ d.choose p.1 * t ^ p.2 by positivity) (sub_nonneg.2 (le p m))) m :)
end InterNumberLe

theorem sum_binomial (a b : ℝ) : ∑ p ∈ antidiagonal d, d.choose p.1 * (a ^ p.1 * b ^ p.2) = (a + b) ^ d := by simp [(Commute.all a b).add_pow']

theorem vol_mul_pow (h : 𝓥.InterNumberLe M G) (fin : ∀ t, 𝓥.colength G M t ≤ μ) {n : ℕ} (lo : 𝓥.InterNumberLe (M ^ n) Y) (hi : 𝓥.InterNumberLe Y (G ^ n)) (t : ℕ) :
    (n + t) ^ d * 𝓥.vol G - 𝓥.vol (Y * G ^ t) = n ^ d * 𝓥.vol G - 𝓥.vol Y := by
  nth_rw 1 [← pow_one Y]
  rw [𝓥.vol_mul lo.2 h.2, ← sum_binomial, sum_mul, ← sum_sub_distrib, sum_eq_single_of_mem (d, 0) (by simp)]
  · simp [vol]
  rintro ⟨i, j⟩ m z
  replace m : i + j = d := mem_antidiagonal.1 m
  have : 𝓥.inter (replicate i Y + replicate j G) / d.factorial = n ^ i * 𝓥.vol G := le_antisymm
    (by grw [hi.inter, 𝓥.replicate_pow h.2, ← Multiset.replicate_add, m, mul_div_assoc]; rfl)
    (by grw [← lo.inter, 𝓥.replicate_pow h.1, mul_div_assoc, h.inter_eq fin m (by grind)])
  simp only [this]; push_cast; ring

theorem vol_layer (mj : 𝓥.InterNumberLe M J) (jg : 𝓥.InterNumberLe J G) (hi : ∀ t, 𝓥.colength G M t ≤ μ') {s} (lo : μ ≤ 𝓥.colength G J s) {θ δ δ' t t' : ℕ} (deg : δ + t = δ' + t') :
    𝓥.vol (M ^ θ * J ^ δ' * G ^ t') - 𝓥.vol (M ^ (θ + δ) * G ^ t) ≤ μ' * ((θ + δ) ^ d - θ ^ d) - μ * ((θ + δ') ^ d - θ ^ d) := by
  have mg := mj.trans jg
  have pow {X Y} (h : 𝓥.InterNumberLe X Y) (a : ℕ) : 𝓥.InterNumberLe (X ^ a) (Y ^ a) := ⟨pow_mem h.1 a, pow_mem h.2 a, fun L => by grw [𝓥.pow h.1, 𝓥.pow h.2, h.3]⟩
  have e₁ := vol_mul_pow mg hi (pow_add M θ δ' ▸ (pow (.refl mj.1) θ).mul (pow mj δ')) (pow_add G θ δ' ▸ (pow mg θ).mul (pow jg δ')) t'
  have e₂ := vol_mul_pow mg hi (pow (.refl mj.1) (θ + δ)) (pow mg _) t
  have e₃ := vol_mul_pow mg hi (pow mj 1) (pow jg 1) s
  replace hi := hi 0
  simp only [colength, ← pow_succ', 𝓥.vol_pow mg.2, 𝓥.vol_pow mg.1, pow_zero, pow_one, mul_one] at hi lo e₂ e₃
  replace deg : (θ + δ + t : ℝ) = θ + δ' + t' := mod_cast (by omega : θ + δ + t = θ + δ' + t')
  push_cast at *
  rw [deg] at e₂
  have key := single_le_sum (f := fun p : ℕ × ℕ => d.choose p.1 * (θ ^ p.1 * δ' ^ p.2) * (𝓥.vol J - 𝓥.inter (replicate p.1 M + replicate p.2 J) / d.factorial))
    (fun p m => mul_nonneg (by positivity) (by grw [mj.inter, ← Multiset.replicate_add, mem_antidiagonal.1 m]; simp [vol])) (show (d, 0) ∈ antidiagonal d by simp)
  simp only [mul_sub, sum_sub_distrib, ← 𝓥.vol_mul mj.1 mj.2, ← sum_mul, sum_binomial, Nat.choose_self, Multiset.replicate_zero, add_zero, ← vol.eq_1] at key
  push_cast at key
  linear_combination key - e₁ + e₂ + mul_le_mul_of_nonneg_left hi (show (0 : ℝ) ≤ (θ + δ) ^ d - θ ^ d by rw [sub_nonneg]; gcongr; simp) +
    mul_le_mul_of_nonneg_left lo (show (0 : ℝ) ≤ (θ + δ') ^ d - θ ^ d by rw [sub_nonneg]; gcongr; simp) + ((θ + δ') ^ d - θ ^ d) * e₃

end

variable [Complete Ω] [Products Ω] [Exact k] {𝓢 : Counting k 𝒰} (𝓥 : Volumes k 𝒰 𝓢.hull W 𝓑 d) (pos : 0 < d)
include pos

theorem hull_sub_le_add {η} (x : X ∈ 𝓑) (s : Systems k 𝒰 X) (l : 0 < Λ) (o : Λ < Λ') (full : Λ - η ≤ 𝓢.hull X Λ) :
    𝓢.hull X Λ' - 𝓢.hull X Λ ≤ Λ' / Λ * (𝓥.vol X - Λ + d * η) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
  have le : 0 ≤ 𝓢.hull X Λ' - 𝓢.hull X Λ := sub_nonneg.2 (𝓢.meter.mono ⟨X, s⟩ l.le o.le)
  have z : 0 ≤ 𝓢.hull X Λ := 𝓢.meter.nonneg ⟨X, s⟩ l.le
  have z' := z.trans (sub_nonneg.1 le)
  obtain ⟨a, a0, rfl⟩ := exists_root d l
  obtain ⟨b, b0, rfl⟩ := exists_root d (l.trans o)
  have lt := lt_of_pow_lt_pow_left₀ _ b0.le o
  obtain ⟨c, e, c0, e0, u, sum, -, -, slope⟩ := exists_chord d a0.le lt
  replace sum : (c + e) * a ^ d = 1 := mul_left_cancel₀ a0.ne' (by linear_combination sum)
  have := 𝓥.bogomolov x u.1 u.2
  simp only [Fin.sum_univ_two, Matrix.cons_val] at this
  replace := (tangent d a0.le (by positivity)).trans this
  replace : (d + 1) * a ^ d * e * (𝓢.hull X (b ^ (d + 1)) - 𝓢.hull X (a ^ (d + 1))) ≤ 𝓥.vol X - a ^ (d + 1) + (d + 1) * η := by
    rw [vol]; linear_combination this + (d + 1) * full - (d + 1) * 𝓢.hull X (a ^ (d + 1)) * sum
  rw [div_mul_eq_mul_div, le_div_iff₀ l, Nat.cast_succ]
  generalize 𝓢.hull X (b ^ (d + 1)) - 𝓢.hull X (a ^ (d + 1)) = r at *
  linear_combination b ^ (d + 1) * this + r * a ^ d * b * slope + r * a ^ d * lt

theorem hull_sub_le (x : X ∈ 𝓑) (s : Systems k 𝒰 X) (l : 0 < Λ) (o : Λ < Λ') (full : Λ ≤ 𝓢.hull X Λ) : 𝓢.hull X Λ' - Λ ≤ Λ' / Λ * (𝓥.vol X - Λ) := by
  simpa [← full.antisymm (𝓢.meter.le ⟨X, s⟩ l.le)] using 𝓥.hull_sub_le_add (η := 0) pos x s l o (by simpa)

theorem hull_eq_of_pow_le (x : X ∈ 𝓑) (s : Systems k 𝒰 (X * W)) (h : ∀ Λ ≥ 0, ∃ᶠ m : ℕ in atTop, 𝓢.hull ((X * W) ^ m) (Λ * m ^ d) / m ^ d ≤ 𝓢.hull (X * W) Λ)
    (l : 0 ≤ Λ) : 𝓢.hull (X * W) Λ = min (𝓥.vol (X * W)) Λ := by
  have z := 𝓥.vol_nonneg (X * W)
  have lo := isClosed_Iic.mem_of_frequently_of_tendsto (h _ z) (𝓥.tendsto x z)
  obtain ⟨r, p, e⟩ : ∃ r ≥ 0, r ^ d = 𝓥.vol (X * W) := ⟨_, by positivity, Real.rpow_inv_natCast_pow z pos.ne'⟩
  rw [← vol, min_self, ← e] at lo
  exact e ▸ 𝓢.meter.eq_min (X := ⟨_, s⟩) pos p lo (fun _ _ u => le_of_pow_le_pow_left₀ pos.ne' p ((𝓥.bogomolov (mul_mem x 𝓥.pad) u.1 u.2).trans e.ge)) l

theorem layer (mj : 𝓥.InterNumberLe M J) (jg : 𝓥.InterNumberLe J G) (hi : ∀ t, 𝓥.colength G M t ≤ μ') {s θ δ δ' c t t' : ℕ} (lo : μ ≤ 𝓥.colength G J s) (row : 𝓥.InterNumberLe B (J ^ δ' * G ^ c))
    (deg : δ + t = δ' + (c + t')) (sys : Systems k 𝒰 (M ^ θ * B * G ^ t')) (e : 𝓥.vol (M ^ (θ + δ) * G ^ t) = Λ) (l : 0 < Λ) (o : Λ < Λ')
    (full : Λ ≤ 𝓢.hull (M ^ θ * B * G ^ t') Λ) :
    𝓢.hull (M ^ θ * B * G ^ t') Λ' - Λ ≤ Λ' / Λ * (μ' * ((θ + δ) ^ d - θ ^ d) - μ * ((θ + δ') ^ d - θ ^ d)) := by
  have le := ((InterNumberLe.refl (pow_mem mj.1 θ)).mul row).mul (.refl (pow_mem jg.2 t'))
  have := l.trans o
  grw [𝓥.hull_sub_le pos le.1 sys l o full, le.vol, ← vol_layer mj jg hi lo deg, e]
  simp only [pow_add, mul_assoc, le_rfl]

end Volumes

theorem LongLe.of_le [Complete Ω] [Products Ω] [Exact k] {𝓢 : Counting k 𝒰} {X Y : Fam k 𝒰} (W : Fam k 𝒰) (h : 𝓢.meter.HullLe₂ X Y) : LongLe k 𝒰 𝓢.hull W X Y :=
  fun ε e => .of_forall fun m M s _ l => ((h.pow m).trans (.of_dvd (dvd_mul_right _ (W ^ ⌈ε * m⌉₊)))).cov e.le ⟨M, s⟩ l

end FormsAsCovers.Blur.Long
