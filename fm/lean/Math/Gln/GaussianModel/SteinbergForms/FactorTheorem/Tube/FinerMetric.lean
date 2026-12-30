import Gln.GaussianModel.SteinbergForms.FactorTheorem.Koszul.PeakPower
import Gln.GaussianModel.SteinbergForms.HalfSpace.CanonicalWeight

namespace SteinbergForms.Lam.Tube

open SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergForms.Lam SteinbergForms.Hs Factor Factor.Koszul Filter Set MeasureTheory
open scoped NNReal

variable [SteinbergRankThree.Datum] {P : Type} [Leaf P]

def Fine (ω : P → ℝ≥0) (N : P → P → Prop) : Prop := ∀ᶠ C in atTop, ∀ R, ∃ s : Set (P → Cl), s.Finite ∧
  (∀ θ ∈ s, IsPeak ω C θ ∧ ∀ y z, (ℓ : ℝ≥0)⁻¹ < ‖θ y‖₊ / ω y → (ℓ : ℝ≥0)⁻¹ < ‖θ z‖₊ / ω z → N y z) ∧ ∀ z ∈ region P R, ∃ θ ∈ s, ‖θ z‖₊ = ω z

theorem Fine.ample {ω : P → ℝ≥0} {N} (h : Fine ω N) : Ample ω :=
  ample_iff.2 (Eventually.mono h fun _ h R => (h R).imp fun _ h => ⟨h.1, fun θ m => (h.2.1 θ m).1, h.2.2⟩)

theorem Fine.pi {ω : P → ℝ≥0} {N} (h : Fine ω N) (ι : Type) [Fintype ι] :
    Fine (fun z : ι → P => ∏ i, ω (z i)) fun y z => ∀ i, N (y i) (z i) := Eventually.mono h fun C h R => by
  obtain ⟨s, f, p, e⟩ := h R
  refine ⟨_, (Finite.pi' fun _ : ι => f).image fun θ (z : ι → P) => ∏ i, θ i (z i), forall_mem_image.2 fun θ m =>
    ⟨.pi (ω := fun _ => ω) fun i => (p _ (m i)).1, fun y z a b i => ?_⟩, fun z m => ?_⟩
  · have (z : ι → P) : ‖∏ i, θ i (z i)‖₊ / ∏ i, ω (z i) ≤ ‖θ i (z i)‖₊ / ω (z i) := by
      simpa using Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ {i}) (f := fun i => ‖θ i (z i)‖₊ / ω (z i))
        fun i _ _ => div_le_one_of_le₀ ((p _ (m i)).1.le _) (by simp)
    exact (p _ (m i)).2 _ _ (a.trans_le (this y)) (b.trans_le (this z))
  choose θ m e using fun i => e _ (mem_region_pi.1 m i)
  exact ⟨_, ⟨θ, m, rfl⟩, by simp [e]⟩

variable (P) in
theorem exists_fine_colouring (Γ : Type) {H : Type} [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]
    [IsLamination P Γ H] {W : Set H} (o : IsOpen W) (n : W.Nonempty) (b : IsCompact (closure W)) : ∃ R₀, ∀ (p : Polarisation P Γ) (N), Fine p.ω N →
      ∃ M R, ∀ B, MeasurableSet B → ∃ C : Colouring p W, C.m = M ∧ ∀ c, (C.Z c ⊆ B ∨ C.Z c ⊆ Bᶜ) ∧
        ∃ y ∈ region P R₀, ∀ z, (ℓ : ℝ≥0)⁻¹ < rel C c z → z ∈ region P R ∧ N y z := by
  lamination_instances P Γ H
  obtain ⟨R₀, co⟩ := IsLamination.cocompact (P := P) (Γ := Γ) o n
  refine ⟨R₀, fun p N h => ?_⟩
  obtain ⟨C, h⟩ := Eventually.exists h
  obtain ⟨s, f, pk, e⟩ := h R₀
  obtain ⟨R, r⟩ := (f.eventually_all.2 fun θ m => (pk θ m).1.eventually_mem (inv_pos.2 ell_pos)).exists
  choose U u x ap using exists_apart P Γ (H := H) R
  obtain ⟨t, ht⟩ := b.elim_finite_subcover U u fun g _ => mem_iUnion.2 ⟨g, x g⟩
  have := (f.sep fun θ => ∃ y ∈ region P R₀, ‖θ y‖₊ = p.ω y).to_subtype
  obtain ⟨M, ⟨k⟩⟩ := Finite.exists_equiv_fin (t × Prop × {θ ∈ s | ∃ y ∈ region P R₀, ‖θ y‖₊ = p.ω y})
  refine ⟨M, R, fun B mB => ⟨⟨M, fun c => U (k.symm c).1 ∩ W ∩ {g | g ∈ B ↔ (k.symm c).2.1}, fun c => (k.symm c).2.2,
    fun c => ((u _).inter o).measurableSet.inter (mB.iff (.const _)), fun _ _ m => m.1.2, b, fun c => ⟨C, (pk _ (k.symm c).2.2.2.1).1⟩, fun g z => ?_,
    fun {c g z γ} a b h l => ap _ γ g a.1.1 b.1.1 z (r _ (k.symm c).2.2.2.1 _ h) (r _ (k.symm c).2.2.2.1 _ l)⟩, rfl, fun c =>
      ⟨(em (k.symm c).2.1).imp (fun h _ m => m.2.2 h) fun h _ m => mt m.2.1 h, ?_⟩⟩⟩
  · obtain ⟨γ, a, l⟩ := co g z
    obtain ⟨y, hy, v⟩ := mem_iUnion₂.1 (ht (subset_closure a))
    obtain ⟨θ, hθ, w⟩ := e _ l
    exact ⟨k (⟨y, hy⟩, γ • g ∈ B, ⟨θ, hθ, _, l, w⟩), γ, by simpa using ⟨⟨v, a⟩, w⟩⟩
  · obtain ⟨m, y, a, e⟩ := (k.symm c).2.2.2
    exact ⟨y, a, fun z l => ⟨r _ m z ((lt_div_iff₀ (p.pos z)).1 l),
      (pk _ m).2 y z (by rw [e, div_self (p.ne_zero y)]; exact inv_lt_one_of_one_lt₀ one_lt_ell) l⟩⟩

variable {m D E : ℕ} {f g : Hs m → Cl}

structure Logs (D : ℕ) (f : Hs m → Cl) : Prop where
  isFn : IsFn ⊥ f
  isInv : IsInv ⊥ f
  ne_zero : ∀ z, f z ≠ 0
  le : ∀ z, ‖f z‖₊ ≤ canon z ^ D
  finiteUpToPowersSlash : ∀ R, FiniteUpToPowers (region (Hs m) R) fun γ z => ‖slash D γ f z‖₊

namespace Logs

theorem const {c : ℚ_[ℓ]} (n : c ≠ 0) (l : ‖c‖₊ ≤ 1) : Logs 0 fun _ : Hs m => algebraMap _ _ c :=
  ⟨isFn_const (by simp), .const (by simp), by simp [n], by simp [l], fun _ => ⟨{fun _ => ‖c‖₊}, by simp, fun _ => ⟨_, rfl, 0, by simp⟩⟩⟩

theorem form (δ) : Logs 1 (logForm δ : Hs m → Cl) :=
  ⟨by fun_prop, by fun_prop, by simp, by simpa using logForm_le δ, fun R => by simpa only [slash_logForm] using (finiteUpToPowers_logForm R).comp (δ * ·)⟩

theorem mul (a : Logs D f) (b : Logs E g) : Logs (D + E) (f * g) :=
  ⟨a.1.mul b.1, a.2.mul b.2, fun z => mul_ne_zero (a.3 z) (b.3 z), fun z => by simpa [pow_add] using mul_le_mul' (a.4 z) (b.4 z),
    fun R => by simpa [← slash_mul_slash] using (a.5 R).mul (b.5 R)⟩

theorem prod {ι : Type} (s : Finset ι) {f : ι → Hs m → Cl} (h : ∀ i, Logs D (f i)) : Logs (s.card * D) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa [Pi.one_def] using const (m := m) one_ne_zero (by simp)
  | cons i s _ k => rw [Finset.prod_cons, Finset.card_cons, add_one_mul, add_comm]; exact (h i).mul k

theorem pow (h : Logs D f) (n : ℕ) : Logs (n * D) (f ^ n) := by simpa using prod (.range n) fun _ => h

protected theorem peak : Logs (peakDeg m) (Lam.peak : Hs m → Cl) := ⟨isFn_peak, isInv_peak, peak_ne_zero, peak_le, few_nnnorm_slash_peak⟩

end Logs

theorem form_bounds {R} {b} (h : ‖b‖ = 1) {z} (r : z ∈ region (Hs m) R) : ‖z.form b‖₊ ≤ ℓ ^ R ∧ 1 ≤ ℓ ^ R * ‖z.form b‖₊ := by
  have e : ‖b‖₊ = 1 := NNReal.eq h
  grw [← mem_region_iff_height.1 r]
  exact ⟨by simpa [e] using z.form_le_height b, e ▸ z.le_height_mul_form b⟩

theorem exists_ratio (R) {b : Fin (m + 1) → ℚ_[ℓ]} (h : ‖b‖ = 1) :
    ∃ f g, Logs 1 f ∧ Logs 1 g ∧ ∀ z ∈ region (Hs m) R, ‖f z‖ = ℓ ^ R / ‖z.form b‖ * ‖g z‖ := by
  have p : (ℓ : ℚ_[ℓ]) ≠ 0 := NeZero.ne _
  obtain ⟨a, n, l, e⟩ : ∃ a, a (Fin.last m) ≠ 0 ∧ ‖a (.last m)‖₊ ≤ 1 ∧ ∀ z ∈ region (Hs m) R, ‖z.form a‖₊ = ‖z.form b‖₊ := by
    obtain n | n := ne_or_eq (b (.last m)) 0
    · exact ⟨b, n, (norm_le_pi_norm b _).trans h.le, by simp⟩
    refine ⟨b + (ℓ : ℚ_[ℓ]) ^ (R + 1) • Pi.single (.last m) 1, by simpa [n] using p, ?_, fun z r => ?_⟩
    · simpa only [Pi.add_apply, n, zero_add, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, nnnorm_pow, Hs.nnnorm_ell_padic] using
        pow_le_one' ell_inv_le_one (R + 1)
    have : ‖z.form ((ℓ : ℚ_[ℓ]) ^ (R + 1) • Pi.single (.last m) 1)‖₊ < ‖z.form b‖₊ := by
      rw [map_smul, nnnorm_smul, nnnorm_pow, Hs.nnnorm_ell_padic, z.form_single, z.vec_last, nnnorm_one, mul_one, inv_pow]
      have := one_lt_ell
      exact lt_of_lt_of_le (by gcongr; simp) ((inv_le_iff_one_le_mul₀' (by positivity)).2 (form_bounds h r).2)
    rw [map_add, IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm this.ne', max_eq_left this.le]
  refine ⟨_, _, .form (.mkOfDetNeZero (.updateRow 1 (.last m) a) (by rwa [det_updateRow_one])),
    (((Logs.const p (Hs.nnnorm_ell_padic.trans_le ell_inv_le_one)).pow R).mul (.const n l)).mul (.form 1), fun z r => ?_⟩
  have := (NeZero.ne (ℓ : ℝ))
  rw [← coe_nnnorm, nnnorm_logForm]
  simp only [Matrix.GeneralLinearGroup.val_mkOfDetNeZero, prod_updateRow_one, det_updateRow_one, e z r]
  simp [z.vec_last]; field_simp

theorem exists_pins (m R) {q : ℝ≥0} (h : 1 < q) : ∃ (D : ℕ) (ι : Type) (_ : Fintype ι) (_ : Inhabited ι) (θ : ι → Hs m → Cl), (∀ i, Logs D (θ i)) ∧
    ∀ i, ∀ y ∈ region _ R, ∀ z ∈ region _ R, (∀ k, ‖θ k y‖₊ ≤ ℓ * ‖θ i y‖₊) → (∀ k, ‖θ k z‖₊ ≤ ℓ * ‖θ i z‖₊) → ∀ a, ‖y.form a‖₊ ≤ q * ‖z.form a‖₊ := by
  classical
  obtain ⟨S, fin, rows⟩ := exists_finite_rows (m := m) R
  let κ := {b ∈ S | ∃ a, ‖a‖ = 1 ∧ ∀ z ∈ region (Hs m) R, ‖z.form a‖₊ = ‖z.form b‖₊}
  have : Fintype κ := (fin.sep _).fintype
  choose b unit same using fun k : κ => k.2.2
  choose f g F G e using fun k => exists_ratio R (unit k)
  have one : (1 : ℝ) < ℓ := one_lt_ell
  have pos (k) (z : Hs m) : 0 < ‖z.form (b k)‖ := by simpa using fun e => by simpa [e] using unit k
  have Q : 0 < Real.logb ℓ q := Real.logb_pos one h
  obtain ⟨L, big⟩ := exists_nat_gt (2 * √(Fintype.card κ + 1) / Real.logb ℓ q)
  let Λ := L * (2 * R)
  let x (k) (z : Hs m) := L * (R - Real.logb ℓ ‖z.form (b k)‖)
  have C := Logs.const (m := m) (NeZero.ne (ℓ : ℚ_[ℓ])) (Hs.nnnorm_ell_padic.trans_le ell_inv_le_one)
  let θ (ν : κ → Fin (Λ + 1)) := ∏ k, (fun _ => algebraMap ℚ_[ℓ] Cl ℓ) ^ (ν k).1 ^ 2 * (f k ^ (ν k).1 * g k ^ (Λ - ν k)) ^ (2 * L)
  have T (ν) : Logs (Fintype.card κ * (2 * L * Λ)) (θ ν) := .prod _ fun k => by
    simpa [(ν k).is_le] using (C.pow ((ν k).1 ^ 2)).mul ((((F k).pow (ν k)).mul ((G k).pow (Λ - ν k))).pow (2 * L))
  have pin {ν z} (r : z ∈ region _ R) (l : ∀ k, ‖θ k z‖₊ ≤ ℓ * ‖θ ν z‖₊) (k) : |ν k - x k z| ≤ √(Fintype.card κ + 1) := by
    have log (ν) : Real.logb ℓ ‖θ ν z‖ = ∑ k, (2 * L * Λ * Real.logb ℓ ‖g k z‖ + x k z ^ 2) - ∑ k, (ν k - x k z) ^ 2 := by
      have n (k) := (G k).3 z
      have p (k) := (pos k z).ne'
      have := NeZero.ne ℓ
      simp only [θ, Finset.prod_apply, norm_prod, Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow, e _ z r]
      rw [Real.logb_prod _ _ (by simp [-norm_eq_zero, norm_ne_zero_iff.2 (n _), p, this]), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [-norm_eq_zero, Real.logb_mul, Real.logb_pow, Real.logb_div, norm_ne_zero_iff.2 (n _), p, this, Real.logb_self_eq_one one, (ν k).is_le, x]
      ring
    have ex (k) : ∃ n : Fin (Λ + 1), (n - x k z) ^ 2 ≤ 1 := by
      have p := pos k z
      have a := Real.logb_le_logb_of_le one p (y := ℓ ^ R) (form_bounds (unit k) r).1
      have b := Real.logb_nonneg one (x := ℓ ^ R * ‖z.form (b k)‖) (form_bounds (unit k) r).2
      rw [Real.logb_mul (by positivity) p.ne'] at b
      rw [Real.logb_pow, Real.logb_self_eq_one one] at a b
      have o : 0 ≤ x k z := mul_nonneg (by simp) (by linarith)
      exact ⟨⟨⌊x k z⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (by simp only [x, Λ]; push_cast; gcongr; linarith))⟩,
        by dsimp only; nlinarith [Nat.floor_le o, Nat.lt_floor_add_one (x k z)]⟩
    choose n near using ex
    have a := Real.logb_le_logb_of_le one (norm_pos_iff.2 ((T n).3 z)) (y := ℓ * ‖θ ν z‖) (l n)
    rw [Real.logb_mul (by positivity) (norm_ne_zero_iff.2 ((T ν).3 z)), log, log, Real.logb_self_eq_one one] at a
    have b := Finset.sum_le_card_nsmul .univ _ _ fun k _ => near k
    simp only [Finset.card_univ, nsmul_one] at b
    exact Real.abs_le_sqrt (by linarith [Finset.single_le_sum (fun k _ => sq_nonneg (ν k - x k z)) (Finset.mem_univ k)])
  refine ⟨_, _, inferInstance, inferInstance, θ, T, fun ν y u z v l l' a => ?_⟩
  obtain rfl | n := eq_or_ne a 0; · simp
  obtain ⟨c, n, o⟩ := exists_norm_smul n
  obtain ⟨d, s, e⟩ := rows _ o
  let k : κ := ⟨d, s, _, o, e⟩
  suffices ‖y.form (b k)‖₊ ≤ q * ‖z.form (b k)‖₊ by
    rw [same k y u, same k z v, ← e y u, ← e z v] at this
    simpa [nnnorm_smul, mul_left_comm q, n] using this
  have a := (abs_le.1 (pin u l k)).2; have a' := (abs_le.1 (pin v l' k)).1
  have p := pos k z; have p' : (0 : ℝ) < q := one_pos.trans h
  refine (Real.logb_le_logb one (pos k y) (mul_pos p' p)).1 ?_
  rw [Real.logb_mul p'.ne' p.ne']; rw [div_lt_iff₀ Q] at big
  exact (lt_of_mul_lt_mul_left (a := (L : ℝ)) (by simp only [x] at a a'; linarith) (by simp)).le

theorem exists_fine (m) {r : ℝ≥0} (h : 1 < r) : ∃ (D : ℕ) (φ : Hs m → ℝ≥0), (∀ (γ : GL (Fin (m + 1)) ℚ_[ℓ]) z, φ (γ • z) = φ z) ∧
    Fine (fun z => φ z * canon z ^ D) fun y z => spread y z ≤ r := by
  obtain ⟨E, ι, _, _, θ, T, pin⟩ := exists_pins m 2 (q := .sqrt r) (by simpa using NNReal.sqrt_lt_sqrt.2 h)
  have p := ell_pos
  obtain ⟨B, b⟩ := (domain_region ⊥ 1).exists_le (((nef_canon ⊥).pow E).mul (T default).2.isFn.nef 1)
  obtain ⟨M, big⟩ := pow_unbounded_of_one_lt B one_lt_ell
  obtain ⟨D, F, f, e⟩ : ∃ D, ∃ F : ι → Hs m → Cl, (∀ i, Logs D (F i)) ∧
      ∀ i z, ‖F i z‖₊ / canon z ^ D = (‖peak z‖₊ / canon z ^ peakDeg m) ^ (M + 1) * (‖θ i z‖₊ / canon z ^ E) :=
    ⟨_, _, fun i => (Logs.peak.pow (M + 1)).mul (T i), fun i z => by simp; ring⟩
  have pk (z : Hs m) := div_le_one_of_le₀ (peak_le z) (by simp)
  have le (i z) := (e i z).trans_le (mul_le_of_le_one_right' (div_le_one_of_le₀ ((T i).le z) (by simp)))
  let φ (z : Hs m) := ⨆ p : ι × GL (Fin (m + 1)) ℚ_[ℓ], ‖F p.1 (p.2 • z)‖₊ / canon (p.2 • z) ^ D
  have sup (i) (γ : GL _ ℚ_[ℓ]) (z : Hs m) : ‖F i (γ • z)‖₊ / canon (γ • z) ^ D ≤ φ z :=
    le_ciSup_of_le ⟨1, forall_mem_range.2 fun _ => div_le_one_of_le₀ ((f _).le _) (by simp)⟩ (i, γ) le_rfl
  have inv (γ : GL _ ℚ_[ℓ]) (z : Hs m) : φ (γ • z) = φ z := ((Equiv.refl ι).prodCongr (.mulRight γ)).iSup_congr (by simp [mul_smul])
  have low (z) : (ℓ ^ M : ℝ≥0)⁻¹ ≤ φ z := by
    obtain ⟨γ, c⟩ := exists_smul_mem_chamber z
    grw [← sup default γ.toGL, ← Hs.sl_smul, e, nnnorm_peak c, div_self (by simp), one_pow, one_mul, ← inv_div (_ ^ E)]
    exact inv_anti₀ (by simp [(T _).3]) (le_trans (by simpa [div_eq_mul_inv] using b _ (chamber_subset c)) big.le)
  have pos (z) : 0 < φ z := lt_of_lt_of_le (by positivity) (low z)
  have rel (i γ z) : ‖slash D γ (F i) z‖₊ / (φ z * canon z ^ D) = ‖F i (γ • z)‖₊ / canon (γ • z) ^ D / φ (γ • z) := by
    rw [nnnorm_slash, mul_div_mul_right _ _ (by simp), inv]
  have patch {i z} (l : (ℓ : ℝ≥0)⁻¹ < ‖F i z‖₊ / canon z ^ D / φ z) : z ∈ region _ 2 ∧ ∀ k, ‖θ k z‖₊ ≤ ℓ * ‖θ i z‖₊ := by
    refine ⟨mem_region_iff_height.2 (not_lt.1 fun n => l.not_ge ?_), fun k => ?_⟩
    · grw [le, (le_div_iff₀ (height_pos z)).2 (peak_mul_height z), ← n, ← low]
      rw [sq, div_mul_cancel_left₀ p.ne']; simp [pow_succ, p.ne', mul_right_comm]
    · have := (sup k 1 z).trans ((inv_mul_lt_iff₀ p).1 ((lt_div_iff₀ (pos z)).1 l)).le
      rwa [one_smul, e, e, mul_left_comm, mul_le_mul_iff_right₀ (by simp), ← mul_div_assoc, div_le_div_iff_of_pos_right (by simp)] at this
  obtain ⟨C, c⟩ := isPeak_slash (m := m)
  refine ⟨D, φ, inv, (eventually_ge_atTop ((2 * M + 1) * C)).mono fun C' l R => ?_⟩
  choose s k using fun i => ((f i).finiteUpToPowersSlash R).exists_le
  have fin := finite_iUnion fun i => (s i).finite_toSet.image (slash D · (F i))
  have bound (i γ z) : ‖slash D γ (F i) z‖₊ ≤ φ z * canon z ^ D := by grw [nnnorm_slash, sup]
  refine ⟨_, fin, ?_, fun z r => ?_⟩
  · rintro _ ⟨_, ⟨i, rfl⟩, γ, -, rfl⟩
    refine ⟨IsPeak.mono ⟨isFn_slash (f i).1 _ _, isInv_slash (f i).2 _ _, fun z => by simp [slash, (f i).3, γ.det_ne_zero], bound i γ,
      fun y z => ?_⟩ l, fun y z a b => ?_⟩
    · have key (z) : ‖slash D γ (F i) z‖₊ / (φ z * canon z ^ D) ≤ (ℓ * height y) ^ M * (‖slash (peakDeg m) γ peak z‖₊ / canon z ^ peakDeg m) := by
        grw [rel, le, pow_le_of_le_one (by simp) (pk _) (by simp), ← low, nnnorm_slash_div, ← one_le_height y]; simp [mul_comm]
      have o (z) := div_le_one_of_le₀ (bound i γ z) (by simp)
      grw [pow_le_pow_of_le_one (by simp) (mul_le_one' (o y) (o z)) (Nat.le_mul_of_pos_left C (2 * M).succ_pos), key, key z, add_one_mul, pow_add, ← (c γ).decay y z]; exact le_of_eq (by simp only [Pi.pow_apply]; ring)
    rw [rel] at a b; replace a := patch a; replace b := patch b
    rw [← spread_smul γ, spread_le_iff]; intro u v
    grw [pin i _ a.1 _ b.1 a.2 b.2 u, pin i _ b.1 _ a.1 b.2 a.2 v, mul_mul_mul_comm, NNReal.mul_self_sqrt]
  obtain ⟨δ, d, -⟩ := k default 1 z r
  obtain ⟨_, ⟨_, ⟨i, rfl⟩, γ, g, rfl⟩, mx⟩ := exists_max_image _ (fun θ : Hs m → Cl => ‖θ z‖₊) fin ⟨_, mem_iUnion.2 ⟨_, δ, d, rfl⟩⟩
  refine ⟨_, mem_iUnion.2 ⟨i, γ, g, rfl⟩, (bound ..).antisymm ((le_div_iff₀ (by simp)).1 (ciSup_le fun p => ?_))⟩
  obtain ⟨δ, d, l⟩ := k p.1 p.2 z r
  grw [← nnnorm_slash_div, l, mx _ (mem_iUnion.2 ⟨_, δ, d, rfl⟩)]

end SteinbergForms.Lam.Tube
