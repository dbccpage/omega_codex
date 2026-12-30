import Gln.GaussianModel.SteinbergForms.Local.Kummer.PolydiscCover
import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.Polydisc

noncomputable section

namespace SteinbergForms.Local.Kummer

open SteinbergRankThree.Half Filter Topology SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open Roots (log unity)

variable [SteinbergRankThree.Datum] {n a k : ℕ} {S : Type} {z : Shtuka Cl n} {𝕜 : Coef}

def limits (R : Subring (S → Cl)) : Subring (S → Cl) where
  carrier := {f | ∃ C, (∀ s, ‖f s‖ ≤ C) ∧ ∀ ε > 0, ∃ g ∈ R, ∀ s, ‖f s - g s‖ ≤ ε}
  zero_mem' := ⟨0, by simp, fun ε p => ⟨0, by simp [p.le]⟩⟩
  one_mem' := ⟨1, by simp, fun ε p => ⟨1, by simp [p.le]⟩⟩
  neg_mem' := fun ⟨C, b, h⟩ => ⟨C, by simpa, fun ε p => let ⟨g, m, h⟩ := h ε p; ⟨-g, neg_mem m, by simpa [neg_add_eq_sub, norm_sub_rev] using h⟩⟩
  add_mem' := fun ⟨C, b, h⟩ ⟨D, c, k⟩ => ⟨C + D, fun s => norm_add_le_of_le (b s) (c s), fun ε p => by
    obtain ⟨⟨g, m, h⟩, g', m', k⟩ := And.intro (h ε p) (k ε p)
    exact ⟨_, add_mem m m', fun s => by simpa [add_sub_add_comm] using norm_add_le' (h s) (k s)⟩⟩
  mul_mem' := fun {f f'} ⟨C, b, h⟩ ⟨D, c, k⟩ => ⟨C * D, fun s => norm_mul_le_of_le (b s) (c s), fun ε p => by
    obtain ⟨e, q, l⟩ := exists_pos_mul_lt p D
    obtain ⟨e', q', l'⟩ := exists_pos_mul_lt p (C + e)
    obtain ⟨⟨g, m, h⟩, g', m', k⟩ := And.intro (h e q) (k e' q')
    refine ⟨_, mul_mem m m', fun s => ?_⟩
    convert norm_add_le' ((norm_mul_le_of_le (c s) (h s)).trans l.le) ((norm_mul_le_of_le (norm_sub_le_of_le (b s) (h s)) (k s)).trans l'.le) using 2
    simp only [Pi.mul_apply]; ring⟩

theorem mem_limits {R : Subring (S → Cl)} {f} (m : f ∈ R) {C} (h : ∀ s, ‖f s‖ ≤ C) : f ∈ limits R := ⟨C, h, fun _ p => ⟨f, m, by simp [p.le]⟩⟩

theorem exp_mem {R : Subring (S → Cl)} {x : S → Roots Cl} (h : ∀ s, ‖x s 1 - 1‖ ≤ (ℓ : ℝ)⁻¹ ^ 2) (l : (fun s => log (x s)) ∈ R) (i : (fun _ => (ℓ : Cl)⁻¹) ∈ R) :
    (x · 1) ∈ limits R := by
  have p := ell_gt_zero
  have o (m) : (ℓ : ℝ)⁻¹ ^ (m + 2) ≤ (ℓ : ℝ)⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) ell_inv_lt.le (by omega)
  have key {y : Roots Cl} {m} (h : ‖y 1 - 1‖ ≤ (ℓ : ℝ)⁻¹ ^ (m + 2)) : ℓ ^ m * ‖log y - (y 1 - 1)‖ ≤ (ℓ : ℝ)⁻¹ ^ (m + 1 + 2) := by
    grw [Roots.norm_log_sub_le ((h.trans (o m)).trans_lt sq_lt), h]; simp only [inv_pow]; field_simp; exact le_of_eq (by ring)
  suffices ∀ m, ∃ g ∈ R, ∀ s, ‖x s 1 - g s‖ ≤ (ℓ : ℝ)⁻¹ ^ (m + 2) from ⟨1, by simp, fun ε q => by
    obtain ⟨m, l⟩ := exists_pow_lt_of_lt_one q ell_inv_lt
    exact (this m).imp fun g h => ⟨h.1, fun s => (h.2 s).trans ((pow_le_pow_of_le_one (by positivity) ell_inv_lt.le (by omega)).trans l.le)⟩⟩
  intro m
  induction m with
  | zero => exact ⟨1, one_mem _, h⟩
  | succ m ih =>
    obtain ⟨g, r, d⟩ := ih
    refine ⟨_, mul_mem r (sub_mem (add_mem (one_mem _) l) (mul_mem (pow_mem i m) (sub_mem (pow_mem r (ℓ ^ m)) (one_mem _)))), fun s => ?_⟩
    have b : ‖g s - 1‖ ≤ (ℓ : ℝ)⁻¹ ^ 2 := by simpa using norm_sub_le' (h s) ((d s).trans (o m))
    obtain ⟨y, e⟩ := Roots.exists_apply_one ((b.trans_lt sq_lt).trans ell_inv_lt)
    rw [← e] at b
    have u := (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ SteinbergRankThree.Bop.one_lt.le)).trans (key (y := x s - y) (by rw [Roots.norm_sub_apply, e]; exact d s))
    have v := key (y := (ℓ ^ m : ℚ_[ℓ]) • y) (m := m) (by grw [Roots.smul_apply, y.norm_apply_mul_le (b.trans sq_lt.le), b, pow_add])
    rw [show (ℓ : ℝ) ^ m = ‖(ℓ : Cl)⁻¹ ^ m‖ by simp, ← norm_mul, Roots.smul_apply, ← Nat.cast_pow, Roots.apply_nat_mul] at v
    refine le_of_eq_of_le ?_ ((norm_mul_le_of_le (y.norm_apply 1).le (norm_add_le' u v)).trans_eq (one_mul _))
    rw [norm_sub_rev]; congr 1
    have := y.apply_ne_zero 1
    have : (ℓ : Cl) ≠ 0 := by simp
    simp [← e, Algebra.smul_def]; field_simp; ring

variable (n k) in
abbrev Sheet := Fin n → Fin n → ZMod (ℓ ^ k)

variable (k) in
def down : Deck n →+ Sheet n k := .mk' (fun b i j => (b i j).toZModPow k) fun _ _ => by ext; simp

def up (q : Sheet n k) : Deck n := fun i j => (q i j).val

@[simp] theorem down_up (q : Sheet n k) : down k (up q) = q := by ext; simp [down, up, -ZMod.natCast_val, ZMod.natCast_zmod_val]

theorem down_eq_zero {b : Deck n} : down k b = 0 ↔ ∀ i j, ‖(b i j / ℓ ^ k : ℚ_[ℓ])‖ ≤ 1 := by
  simp [down, funext_iff, ← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← le_div_iff₀ (pow_pos ell_gt_zero k)]

theorem sum_up {M : Type} [AddCommMonoid M] {f : Deck n → M} (h : ∀ b c, down k c = 0 → f (b + c) = f b) (b) :
    ∑ q : Sheet n k, f (b + up q) = ∑ q : Sheet n k, f (up q) :=
  Fintype.sum_equiv (.addLeft (down k b)) _ _ fun q => by simpa using h (up (down k b + q)) (b + up q - up (down k b + q)) (by simp)

variable (k) in
def pairing (c b : Deck n) : Cl := ∏ i, ∏ j, (unity : Roots Cl) (c i j / ℓ ^ k * b i j)

theorem pairing_comm (c b : Deck n) : pairing k c b = pairing k b c := by simp only [pairing, div_mul_eq_mul_div]; simp only [mul_comm]

theorem pairing_add (c b d : Deck n) : pairing k c (b + d) = pairing k c b * pairing k c d := by simp [pairing, mul_add, Roots.apply_add, Finset.prod_mul_distrib]

theorem pairing_eq_one {c : Deck n} (h : down k c = 0) (b) : pairing k c b = 1 :=
  Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => Roots.unity_eq_one.2 ((norm_mul_le_of_le (down_eq_zero.1 h i j) (b i j).2).trans_eq (one_mul _))

theorem sum_pairing (c : Deck n) : ∑ q : Sheet n k, pairing k c (up q) = if down k c = 0 then (Fintype.card (Sheet n k) : Cl) else 0 := by
  split_ifs with h
  · simp [pairing_eq_one h]
  simp only [down_eq_zero, not_forall, ← Roots.unity_eq_one (K := Cl)] at h
  obtain ⟨i, j, h⟩ := h
  have := sum_up (k := k) (f := pairing k c) (fun b d e => by rw [pairing_add, pairing_comm c d, pairing_eq_one e, mul_one]) (Pi.single i (Pi.single j 1))
  simp only [pairing_add, ← Finset.mul_sum] at this
  refine eq_zero_of_mul_eq_self_left ?_ this
  rw [pairing, Fintype.prod_eq_single i (by simp +contextual), Fintype.prod_eq_single j (by simp +contextual)]; simpa using h

variable (a k) in
def monomial (c : Deck n) : Shtuka Cl n → Cl := Shtuka.mono (.of fun j i => c i j / ℓ ^ k * ℓ ^ a)

theorem monomial_add (b c : Deck n) : monomial a k (b + c) z = monomial a k b z * monomial a k c z := by
  rw [monomial, monomial, monomial, ← Shtuka.mono_add]; congr 1; ext; simp [add_div, add_mul]

@[simp] theorem monomial_zero : monomial a k 0 z = 1 := by simp [monomial, Shtuka.mono]

@[simp] theorem norm_monomial (c) : ‖monomial a k c z‖ = 1 := Shtuka.norm_mono ..

theorem monomial_shift (c b : Deck n) : monomial a k c (shift a z b) = monomial a k c z * pairing k c b := by
  rw [pairing, Finset.prod_comm]
  simp [monomial, Shtuka.mono, shift, Finset.prod_mul_distrib, mul_left_comm (_ / (ℓ ^ a : ℚ_[ℓ]))]

variable (n a) in
structure Pair where
  w : Fin n ⊕ Fin n → Cl
  z : Shtuka Cl n
  le (v) : ‖w v‖ ≤ 1
  lies : Over a w z

variable (n a 𝕜) in
def below : Subalgebra 𝕜.field (Pair n a → Cl) := (AlgHom.pi fun s : Pair n a => MvPolynomial.aeval s.w).range

theorem const_below {c : Cl} (m : c ∈ 𝕜) : (fun _ => c) ∈ below n a 𝕜 := algebraMap_mem _ (⟨c, m⟩ : 𝕜.field)

theorem log_below (i j) : (fun s => s.z.log i j) ∈ below n a 𝕜 := by
  have (v : Fin n ⊕ Fin n) : (fun s => s.w v) ∈ below n a 𝕜 := ⟨.X v, by ext; simp⟩
  simpa only [(Pair.lies _).log, Pi.mul_def] using mul_mem (const_below (div_mem (pow_mem (natCast_mem 𝕜 ℓ) 2) (pow_mem (natCast_mem 𝕜 ℓ) a))) (mul_mem (this (.inl i)) (this (.inr j)))

variable (a k 𝕜) in
def Traced (g : Shtuka Cl n → Cl) : Prop :=
  ∀ c, (fun s : Pair n a => ∑ q : Sheet n k, monomial a k c (shift a s.z (up q)) * g (shift a s.z (up q))) ∈ limits (below n a 𝕜).toSubring

theorem traced_one : Traced (n := n) a k 𝕜 1 := fun c => by
  simp only [monomial_shift, Pi.one_apply, mul_one, ← Finset.mul_sum, sum_pairing]
  split_ifs with h
  swap; · simp only [mul_zero]; exact zero_mem _
  refine mul_mem ?_ (mem_limits (const_below (natCast_mem ..)) fun _ => le_rfl)
  rw [show (fun s : Pair n a => monomial a k c s.z) = ∏ j, ∏ i, fun s => s.z.entry i j (c i j / ℓ ^ k * ℓ ^ a) by ext; simp [monomial, Shtuka.mono]]
  refine prod_mem fun j _ => prod_mem fun i _ => ?_
  simpa using exp_mem (R := (below n a 𝕜).toSubring) (x := fun s => (c i j / ℓ ^ k * ℓ ^ a : ℚ_[ℓ]) • s.z.entry i j)
    (fun s => (Roots.norm_mono (s.z.entry i j) (by grw [AddMonoidHom.coe_mulLeft, mul_one, norm_mul, down_eq_zero.1 h, one_mul])).trans (s.lies.mem i j))
    (by simp only [map_smul, Algebra.smul_def]; exact (below n a 𝕜).mul_mem (const_below (𝕜.algebraMap_mem _)) (log_below i j)) (const_below (inv_mem (natCast_mem ..)))

variable (n a k 𝕜) in
def tame : Subring (Shtuka Cl n → Cl) where
  carrier := {f | (∀ z b, down k b = 0 → f (shift a z b) = f z) ∧ ∀ g, Traced a k 𝕜 g → Traced a k 𝕜 (f * g)}
  zero_mem' := by simp [Traced, ← Pi.zero_def]
  one_mem' := by simp
  neg_mem' h := ⟨by simpa using h.1, fun g t c => by simpa [Pi.neg_def] using neg_mem (h.2 g t c)⟩
  add_mem' h k := ⟨by simp +contextual [h.1, k.1], fun g t c => by simpa [Pi.add_def, mul_add, add_mul, Finset.sum_add_distrib] using add_mem (h.2 g t c) (k.2 g t c)⟩
  mul_mem' h k := ⟨by simp +contextual [h.1, k.1], fun g t => mul_assoc _ _ g ▸ h.2 _ (k.2 g t)⟩

theorem mem_tame {f : Shtuka Cl n → Cl} (h : ∀ z b, f (shift a z b) = f z) (m : (fun s => f s.z) ∈ below n a 𝕜) {C} (l : ∀ s : Pair n a, ‖f s.z‖ ≤ C) :
    f ∈ tame n a k 𝕜 :=
  ⟨fun _ _ _ => h .., fun g t c => by simpa [Pi.mul_def, h, Finset.mul_sum, mul_left_comm] using mul_mem (mem_limits m l) (t c)⟩

theorem const_tame {c : Cl} (m : c ∈ 𝕜) : (fun _ => c) ∈ tame n a k 𝕜 := mem_tame (fun _ _ => rfl) (const_below m) fun _ => le_rfl

theorem eventually_tame {f} (h : f ∈ Shtuka.Poly n 𝕜) : ∀ᶠ k in atTop, ∀ᶠ 𝕜 in atTop, f ∈ tame n a k 𝕜 := by
  induction h using Algebra.adjoin_induction with
  | algebraMap c => exact .of_forall fun _ => (Coef.eventually_mem c).mono fun _ => const_tame
  | add _ _ _ _ a b => filter_upwards [a, b] with _ a b; filter_upwards [a, b] with _ using add_mem
  | mul _ _ _ _ a b => filter_upwards [a, b] with _ a b; filter_upwards [a, b] with _ using mul_mem
  | mem f h =>
    obtain ⟨t, rfl⟩ | ⟨p, rfl⟩ := h
    · filter_upwards [eventually_all.2 fun p : Fin n × Fin n => eventually_le_pow ‖t p.1 p.2 / ℓ ^ a‖] with k l
      obtain ⟨c, e⟩ : ∃ c, Shtuka.mono t = monomial a k c :=
        ⟨fun i j => ⟨t j i / ℓ ^ a * ℓ ^ k, by grw [norm_mul, l (j, i)]; simp⟩,
          congrArg Shtuka.mono (Matrix.ext fun j i => show _ = t j i / ℓ ^ a * ℓ ^ k / ℓ ^ k * ℓ ^ a by simp)⟩
      exact e ▸ .of_forall fun _ => ⟨fun z b h => by rw [monomial_shift, pairing_comm, pairing_eq_one h, mul_one],
        fun g t d => by simpa only [monomial_add, mul_assoc, Pi.mul_apply] using t (d + c)⟩
    · exact .of_forall fun _ => .of_forall fun _ => mem_tame (by simp) (log_below ..) (C := ‖(ℓ ^ 2 / ℓ ^ a : Cl)‖ * (1 * 1)) fun s => by
        dsimp only; grw [s.lies.log, norm_mul, norm_mul, s.le, s.le]

theorem exists_trace {f} (h : f ∈ tame n a k 𝕜) (l : ∀ z ∈ box n a, ‖f z‖ ≤ 1) (c) {ε : ℝ} (p : 0 < ε) :
    ∃ F : MvPolynomial (Fin n ⊕ Fin n) Cl, (∀ d, F.coeff d ∈ 𝕜.int) ∧
      ∀ s : Pair n a, ‖∑ q : Sheet n k, monomial a k c (shift a s.z (up q)) * f (shift a s.z (up q)) - F.eval s.w‖ ≤ ε := by
  obtain ⟨-, -, t⟩ := h.2 1 traced_one c
  obtain ⟨_, ⟨F, rfl⟩, d⟩ := t _ (lt_min p one_pos)
  simp only [mul_one, le_min_iff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.pi_apply, MvPolynomial.aeval_def, ← MvPolynomial.eval_map] at d
  refine ⟨_, fun e => ⟨by rw [MvPolynomial.coeff_map]; exact Subtype.prop _, ?_⟩, fun s => (d s).1⟩
  simpa using SteinbergRankThree.Lam.Forests.coeff_le (p := F.map (algebraMap 𝕜.field Cl)) (B := 1) 1 (fun w m => by
    obtain ⟨z, o⟩ := exists_over a (w := w) m
    have := norm_sub_le' (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := .univ)
      (f := fun q : Sheet n k => monomial a k c (shift a z (up q)) * f (shift a z (up q))) zero_le_one fun q _ => by simpa using l _ (shift_mem o.mem _)) (d ⟨w, z, m, o⟩).2
    rwa [sub_sub_cancel, ← one_mul (Pair.w _)] at this) e

end SteinbergForms.Local.Kummer
