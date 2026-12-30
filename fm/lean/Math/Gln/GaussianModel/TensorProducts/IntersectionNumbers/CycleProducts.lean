import Gln.GaussianModel.TensorProducts.IntersectionNumbers.OnePosition

noncomputable section
namespace GaussianTensorProducts.Number
open Grand Grand.Limit Real Theory Finset

variable {I P ι κ : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R α β ω c : ι → ℝ} {𝒯 : Theory R P} {ρ v : ℝ} {B B' : ι → P → ℝ} {X X' : ι → Loc P}
  {y y' : ι → Cls P} {S : ι → Finset ℕ} {A : Set ℕ} {a b : ι → ℝ → ℝ} {T : ℕ → ℕ → ℂ} {q : ℕ}

def Crosses (𝒯 : Theory R P) (A : Set ℕ) (T : ℕ → ℕ → ℂ) (v ρ : ℝ) (α β : ι → ℝ) (X X' : ι → Loc P) : Prop :=
  ∀ (κ : Type) (e : κ → ι) {q : κ → ℕ} {ω : κ → ℝ} {a b B y}, Primes (𝒯.comp e) A (fun k => {q k}) → Bounded (fun k => R (e k)) ω → (∀ k, 2 ≤ ω k) →
    Shape (fun k => R (e k)) (ρ / 2) (fun k => α (e k)) a → Shape (fun k => R (e k)) (ρ / 2) (fun k => β (e k)) b → Over (fun k => R (e k)) (𝒯.comp e).good B →
    Evals (fun k => R (e k)) (𝒯.comp e).good B
      (fun k => dv (deep {q k} (ω k) (strip ρ (α (e k)))) * (Loc.conj (shaped ρ (α (e k)) (a k) (X (e k))) * shaped ρ (β (e k)) (b k) (X' (e k))))
      (fun k => own {q k} 1 (strip ρ (α (e k)))) y → Negligible (fun k => R (e k)) fun k => deg (y k) - v * crossAt (T (q k)) (q k) (a k) (b k)

def trunkStump (q : ℕ) (c : ℝ) (p : P) : ℝ := 2 * curve q c p - curve q (c / 2) p

theorem trunkStump_eq (q c) (p : P) : trunkStump q c p = 2 * min (zp q p) (c⁻¹ * zp' q p) - min (zp q p) (2 * (c⁻¹ * zp' q p)) := by
  simp only [trunkStump, curve]; ring_nf

theorem normed_curve (z : ∀ i, 1 ≤ c i) : Normed R (fun i => curve (P := P) q (c i)) ∧ Normed R fun i => trunkStump (P := P) q (c i) :=
  have u : Normed R fun _ (p : P) => zp q p := .const (isConvex_zp₃ q).isDivisor
  have v : Normed R fun i (p : P) => (c i)⁻¹ * zp' q p := .const_mul (.const (convex_zp' q).isDivisor) (.inv_of_le one_pos z)
  ⟨(u.min v).congr fun _ _ => by rw [curve, div_eq_inv_mul], (((u.min v).const_mul (.const 2)).sub (u.min (v.const_mul (.const 2)))).congr fun _ _ => (trunkStump_eq ..).symm⟩

theorem trunkStump_le {c : ℝ} (z : 1 ≤ c) (p : P) : |trunkStump q c p| ≤ curve q c p ∧ |curve q c p| ≤ zp q p := by
  have := fibreWeight_nonneg q p
  have := mul_nonneg (inv_nonneg.2 (zero_le_one.trans z)) (zp'_nonneg q p)
  rw [trunkStump_eq, curve, div_eq_inv_mul]; generalize c⁻¹ * zp' q p = u at *; generalize zp q p = v at *; grind

theorem Placed.fits_trunkStump (x : Placed 𝒯 ρ α X) (pr : q.Prime) (z : ∀ i, 1 ≤ c i) :
    Fits 𝒯 (fun i => near ρ (α i)) (fun i p => strip ρ (α i) p / 2) fun i => trunkStump q (c i) :=
  (x.fits_curve pr z ((normed_curve z).1.actual 𝒯).good).of_le ((normed_curve z).2.actual 𝒯).good (.const 1) fun i p _ => by simpa using (trunkStump_le (z i) p).1

variable (cr : Crosses 𝒯 A T v ρ α β X X') (x : Placed 𝒯 ρ α X) (x' : Placed 𝒯 ρ β X') (sa : Shape R (ρ / 2) α a) (sb : Shape R (ρ / 2) β b)
include cr x x' sa sb

theorem Crosses.bands (lt : ∀ i, 2 * ρ < α i - β i) (s : Primes 𝒯 A S) (w : Bounded R ω) (two : ∀ i, 2 ≤ ω i) (u : IsBand 𝒯 ρ α B) (u' : IsBand 𝒯 ρ β B')
    (apart : NegligibleSize R fun i p => min (deep (S i) (ω i) (B i) p) (deep (S i) (ω i) (B' i) p))
    (h : Evals R 𝒯.good B (fun i => shaped ρ (α i) (a i) (X i)) (fun i => strip ρ (α i)) y)
    (h' : Evals R 𝒯.good B' (fun i => shaped ρ (β i) (b i) (X' i)) (fun i => strip ρ (β i)) y') :
    Negligible R fun i => deg (star (y i) * y' i) - v * ∑ q ∈ S i, crossAt (T q) q (a i) (b i) := by
  have z (i) := one_le_two.trans (two i)
  have t := (x.shaped sa).conj
  have t' := x'.shaped sb
  obtain ⟨d, o, hd, -, ho, e⟩ := t.split u s w z h.conj
  obtain ⟨d', o', hd', ho', -, e'⟩ := t'.split u' s w z h'
  have ov : Over R 𝒯.good fun i p => min |B i p| |B' i p| := (apart.on _).congr fun i p m => by
    simp [deep, s.eq_zero m, abs_of_nonneg, u.nonneg, u'.nonneg]
  have kill := t'.supportedTest.kills (t'.supportedTest.fits.of_le t'.good (.const 2) fun i p _ => by linarith [abs_of_nonneg (strip_nonneg (α := β i) x.pos p)])
    (t'.fits_own_strip x s w z) (by simpa using x'.null sb one_ne_zero 1 0 (.const 0)) t.supportedTest.tame h' ho s.isOver
  have far := hd.supp.apart hd'.supp (apart.congr fun i p => by simp [deep, abs_of_nonneg])
  have rest := (((e.kill h'.supp ov).add kill).add (e'.kill (hd.supp.mono (u.deep_under z)) (by simpa only [min_comm] using ov))).add far
  have w₁ := w.comp (Sigma.fst (β := (S ·)))
  have t₁ := t.comp (Sigma.fst (β := (S ·)))
  have t₂ := t'.comp (Sigma.fst (β := (S ·)))
  have both := t₁.supportedTest.mul t₂.supportedTest
  have g := (s.good_deep w x.good).comp (Sigma.fst (β := (S ·)))
  have g' := s.terms.good_deep w₁ t₁.good
  have f := t₁.fits_own_strip t₂ s.terms w₁ (z ·.1)
  have fd := t₁.supportedTest.fits.of_le g (.const 2) fun k p _ => by
    rw [deep, abs_of_nonneg (le_max_right ..)]
    exact max_le (by nlinarith [setFibre_nonneg (S k.1) p, z k.1]) (by linarith [strip_nonneg (α := α k.1) x.pos p])
  have e₁ := t₁.supportedTest.evals_mul fd f (hd.comp Sigma.fst) ho'
  have zero {q ω α} {p : P} (e : 0 = zp q p) : own {q} ω (strip ρ α) p = 0 := by simp [own, ← e, strip_nonneg x.pos]
  have e₂ := left e₁ both.tame f.good (f := fun _ _ => 0) (by simpa using Null.zero) ((Good.sub (𝒯 := (𝒯.terms S).full) g g').sub .zero) fun k p _ ne => by
    rw [add_zero, deep, deep, zs_singleton_eq_zp, zs_eq_zp_of_pos (s.prime _) k.2.2 ((fibreWeight_nonneg ..).lt_of_ne fun e => ne (zero e))]
  have e₃ := both.right (t₁.fits_mul f (t₂.fits_own_strip t₂ s.terms w₁ (z ·.1)))
    (t₁.fits_mul (t₁.fits_own_strip t₁ s.terms (.const 1) fun _ => le_rfl) (t₂.fits_own_strip t₁ s.terms (.const 1) fun _ => le_rfl)) e₂ g' ?_
  · refine (rest.deg.add (Negligible.sum_finset (f := fun i q => deg (d i * o' i q) - v * crossAt (T q) q (a i) (b i)) s.card
      (cr _ Sigma.fst s.terms w₁ (two ·.1) (sa.comp _) (sb.comp _) s.terms.isOver e₃))).congr fun i => ?_
    rw [sum_sub_distrib, ← mul_sum, ← map_sum, ← mul_sum, ← add_sub_assoc, ← map_add]; congr 2; ring
  rintro ⟨i, q, m⟩ p - ⟨⟨σ, l, k⟩, σ', l', k'⟩ ne
  obtain e | o := (fibreWeight_nonneg q p).eq_or_lt
  · exact (zero e).trans (zero e).symm
  have gt : σ' < σ := by linarith [lt i, (abs_le.1 l).1, (abs_le.1 l').2]
  simp only [deep, own, zs_singleton_eq_zp, strip_eq x.pos x.short k l, strip_eq x.pos x.short k' l'] at ne ⊢
  have big : zp q p < tau p σ := by nlinarith [not_le.1 (mt max_eq_right ne), z i]
  rw [tau_of_branch (s.prime i q m) o big k' gt.ne, min_eq_left (one_le_exp (sub_nonneg.2 gt.le)), one_mul, min_eq_right big.le,
    min_eq_left (le_mul_of_one_le_left o.le (z i))]

omit cr in
theorem negligible_mul_star_trunkStump (pr : q.Prime) (z : ∀ i, 1 ≤ c i) (o : Over R 𝒯.good B') (h : Evals R 𝒯.good B (fun i => shaped ρ (α i) (a i) (X i)) (fun i => strip ρ (α i)) y)
    (h' : Evals R 𝒯.good B' (fun i => shaped ρ (β i) (b i) (X' i)) (fun i => trunkStump q (c i)) y') : IsNegligibleClass R fun i => y i * star (y' i) :=
  have t := x.shaped sa
  t.supportedTest.kills (t.supportedTest.fits.of_le t.good (.const 2) fun i p _ => by linarith [abs_of_nonneg (strip_nonneg (α := α i) x.pos p)]) (t.fits_trunkStump pr z)
    (by simpa using x.null sa one_ne_zero 1 0 (.const 0)) (x'.shaped sb).conj.supportedTest.tame h h'.conj o

theorem Crosses.trunkStump_mul_trunkStump (s : Primes 𝒯 A fun _ => {q}) (bc : Bounded R c) (big : ∀ i, exp (|α i| + 1) ≤ c i) (o : Over R 𝒯.good B') (un : GaussianTensorProducts.Under R (fun _ => zp q) B')
    (h : Evals R 𝒯.good B (fun i => shaped ρ (α i) (a i) (X i)) (fun i => trunkStump q (c i)) y)
    (h' : Evals R 𝒯.good B' (fun i => shaped ρ (β i) (b i) (X' i)) (fun i => trunkStump q (c i)) y') :
    Negligible R fun i => deg (star (y i) * y' i) - (-2 * (c i)⁻¹ * v : ℝ) * crossAt (T q) q (fun σ => exp σ * a i σ) (b i) := by
  obtain no | ⟨⟨i₀⟩⟩ := isEmpty_or_nonempty ι
  · exact fun _ => ⟨0, no.elim⟩
  have pr := s.prime i₀ q (mem_singleton_self q)
  have z (i) : 1 ≤ c i := (one_le_exp (by positivity)).trans (big i)
  have pos (i) := one_pos.trans_le (z i)
  have inv : Bounded R fun i => (c i)⁻¹ := .inv_of_le one_pos z
  have le {i σ} (l : |σ - α i| ≤ ρ) : exp σ ≤ c i := (exp_le_exp.2 (by linarith [(abs_le.1 l).2, le_abs_self (α i), x.short])).trans (big i)
  have t := (x.shaped sa).conj
  have both := t.supportedTest.mul (x'.shaped sb).supportedTest
  have null (r r' : ℝ) {k} (b : Bounded R k) := ((x'.null sb pr.ne_zero r r' b).mul_left t.supportedTest.tame).congr fun _ => mul_left_comm ..
  have nc := (normed_curve (R := R) (P := P) (q := q) z).1
  have gc := (nc.actual 𝒯).good
  have gz := ((Normed.const (R := R) (isConvex_zp₃ q).isDivisor).actual 𝒯).good
  have gz' := ((Normed.const (R := R) (convex_zp' q).isDivisor).actual 𝒯).good
  have gβ := x'.good
  have gα := x.good
  have fe := x.fits_mul (x.fits_trunkStump pr z) (x'.fits_trunkStump pr z)
  have fg (r : ℝ) (l : 1 ≤ r) := x.fits_mul (x.fits_own_strip x s (.const r) fun _ => l) (x'.fits_own_strip x s (.const r) fun _ => l)
  have fc := x.fits_mul (x.fits_curve pr z gc) (x'.fits_curve pr z gc)
  have ge := fe.good
  have gg := (fg 2 one_le_two).good
  have gd := s.good_deep (.const 2) x.good
  have gu := gc.sub (gz'.const_mul inv)
  have e₁ := left (u' := fun i p => 2 * (curve q (c i) p - (c i)⁻¹ * zp' q p)) (t.supportedTest.evals_mul (x.fits_trunkStump pr z) (x.fits_trunkStump pr z) h.conj h') both.tame ge
    (null 0 (-1) ((Bounded.const 2).mul inv)) (by tame) fun i p _ ne => by
      have := fibreWeight_nonneg q p
      rw [trunkStump_eq] at ne ⊢
      rw [curve, div_eq_inv_mul, mul_assoc]; generalize (c i)⁻¹ * zp' q p = u at ne ⊢; generalize zp q p = w at ne this ⊢; clear * - ne this; grind
  replace e₁ := (e₁.smul (.const 2⁻¹)).congr (fun i => by rw [divisor_const_mul, smul_mul_assoc, Complex.ofReal_ofNat, inv_smul_smul₀ two_ne_zero]) (fun _ _ _ => rfl) fun _ => rfl
  have e₂ := both.right fe (fg 2 one_le_two) e₁ gu fun i p _ ⟨⟨σ, l, k⟩, _⟩ ne => by
    have o := fibreWeight_nonneg q p
    have lt : zp q p < (c i)⁻¹ * zp' q p := not_le.1 fun l => ne (by rw [curve, div_eq_inv_mul, min_eq_right l, sub_self])
    rw [trunkStump_eq, own, zs_singleton_eq_zp, strip_eq x.pos x.short k l, tau_of_trunk pr k (((mul_le_mul_of_nonneg_right (le l) o)).trans_lt ((lt_inv_mul_iff₀ (pos i)).1 lt)),
      min_eq_left lt.le, min_eq_left (by linarith), min_eq_left (by linarith)]; ring
  have e₃ := left (u' := fun i => curve q (c i)) e₂ both.tame gg (null 0 0 inv.neg) (by tame) fun _ _ _ _ => by ring
  obtain ⟨V, u⟩ := x.exists_isBand₂
  have e₄ := both.swap (V := fun i => own {q} 2 (V i)) (fg 2 one_le_two) fc e₃ (u.normed.min (s.normed.const_mul (.const 2))) (u.near.min .refl)
    ((u.under_own_zs (.const 2) fun _ => one_le_two).trans (by simpa [funext (zs_singleton_eq_zp q)] using un)) nc .refl ((GaussianTensorProducts.Under.of_le fun i p => (trunkStump_le (z i) p).2).trans un)
  have e₅ := left (u' := fun i p => -deep {q} 2 (strip ρ (α i)) p) (f := fun i => strip ρ (α i)) e₄ both.tame gc
    (by simpa [mul_assoc] using (x.null sa one_ne_zero 1 0 (.const 0)).conj.mul (x'.shaped sb).supportedTest.tame) ((gg.sub gd.neg).sub gα) fun i p _ _ => by
      linarith [deep_add_own_eq {q} 2 (strip ρ (α i)) p]
  replace e₅ := ((e₅.smul (.const (-1))).const_mul bc).congr (fun i => by rw [divisor_neg₂, neg_mul, neg_one_smul, neg_neg]) (fun _ _ _ => rfl) fun _ => rfl
  obtain ⟨E, lip, eq⟩ := Lip.exists_exp x.bounded 1
  have lab : 𝒯.full.Label _ fun i p => (exp (spot (α i) p) : ℝ) := (x.label lip).congr fun i p _ _ => by rw [eq i _ (by linarith [abs_spot_sub (α i) p]), one_mul]
  have z₁ (i) (p : P) : 0 ≤ own {q} 1 (strip ρ (α i)) p := le_min (strip_nonneg x.pos p) (by simp [fibreWeight_nonneg])
  have l₁ (i) (p : P) (_ : p ∈ 𝒯.full.good i) : |own {q} 1 (strip ρ (α i)) p| ≤ 1 * strip ρ (α i) p := by rw [abs_of_nonneg (z₁ ..), one_mul]; exact min_le_left ..
  have e₆ := both.right (fc.of_le (gc.const_mul bc) bc fun i p _ => (abs_of_nonneg (mul_nonneg (pos i).le ((abs_nonneg _).trans (trunkStump_le (z i) p).1))).le)
    ((fg 1 le_rfl).of_le (W' := fun i p => exp (spot (α i) p) * own {q} 1 (strip ρ (α i)) p)
      ((lab.good (fg 1 le_rfl).good (.const 1) l₁).re.congr fun _ _ _ => by rw [← Complex.ofReal_mul, Complex.ofReal_re]) bc fun i p _ => by
        rw [abs_mul, abs_exp, abs_of_nonneg (z₁ ..)]
        exact mul_le_mul_of_nonneg_right ((exp_le_exp.2 (by linarith [(abs_lt.1 (abs_spot_sub (α i) p)).2, le_abs_self (α i)])).trans (big i)) (z₁ ..))
    e₅ gd fun i p _ ⟨⟨σ, l, k⟩, _⟩ ne => by
      simp only [deep, own, curve, zs_singleton_eq_zp, strip_eq x.pos x.short k l, spot_eq k (l.trans_lt (by linarith [x.short])), one_mul] at ne ⊢
      have lt : zp q p < tau p σ := by linarith [not_le.1 (mt max_eq_right ne), fibreWeight_nonneg q p]
      obtain e | o := (fibreWeight_nonneg q p).eq_or_lt
      · simp [← e, tau_nonneg, div_nonneg (zp'_nonneg q p) (pos i).le]
      rw [zp'_of_branch pr o lt, min_eq_right lt.le, min_eq_right ((div_le_iff₀' (pos i)).2 (mul_le_mul_of_nonneg_right (le l) o.le)), mul_div_cancel₀ _ (pos i).ne']
  obtain ⟨U, tu, l, -⟩ := both.exists_domain (fg 1 le_rfl) (fg 1 le_rfl)
  have e₇ := (Evals.label_iff (𝒯 := 𝒯.full) ((IsTest.dv tu.slim gd).mul tu) l lab (fg 1 le_rfl).good (.const 1) l₁ s.normed
    (.of_le_mul (.const 1) fun i p _ => (abs_of_nonneg (z₁ i p)).trans_le (min_le_right ..)) (by simpa [funext (zs_singleton_eq_zp q)] using un)).2 e₆
  have key := cr ι (fun i => i) s (.const 2) (fun _ => le_rfl) (sa.exp_mul (by linarith [x.short]) 1) sb o (e₇.congr (fun i => by
    have : profile (P := P) (α i) (fun σ => exp (1 * σ) * a i σ) = fun p => (exp (spot (α i) p) : ℝ) * profile (α i) (a i) p := by ext; simp [profile]; ring
    simp only [shaped, this, label_mul₃, map_mul, Loc.conj_label, Complex.conj_ofReal]; ring) (fun _ _ _ => rfl) fun _ => rfl)
  refine (((Bounded.const (-2)).mul inv).ofReal.mul_negligible key).congr fun i => ?_
  have : (c i : ℂ) ≠ 0 := mod_cast (pos i).ne'
  simp only [one_mul, map_smul, smul_eq_mul]; push_cast; field_simp; ring

end GaussianTensorProducts.Number
