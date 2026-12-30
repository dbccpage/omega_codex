import Gln.Motives.AbelianVarieties.Weights.SatoTate.MaximalCompact
import Gln.Motives.AbelianVarieties.Weights.SatoTate.Homothety
import Gln.Motives.AbelianVarieties.ArithmeticSquare.Galois.CharacterCoefficient

noncomputable section
namespace Weights.SatoTate
open AbelianMotives.Polar Matrix MeasureTheory
variable {Γ n : Type} [Group Γ] [Fintype n] [DecidableEq n] (π : Γ →* Matrix n n ℂ) (c : Γ →* ℂ) (w : ℕ)

def rescaled : Subgroup (GL n ℂ) where
  carrier := {g | ∃ (σ : Γ) (t : ℂ), t ^ 2 = c σ ∧ π σ = t ^ w • g.val}
  one_mem' := ⟨1, 1, by simp, by simp⟩
  mul_mem' := by
    rintro a b ⟨σ, s, hs, ha⟩ ⟨τ, t, ht, hb⟩
    exact ⟨σ * τ, s * t, by rw [mul_pow, hs, ht, map_mul], by rw [map_mul, ha, hb, smul_mul_smul_comm, mul_pow]; rfl⟩
  inv_mem' := by
    rintro a ⟨σ, t, ht, ha⟩
    have t0 : t ≠ 0 := fun h => ((Group.isUnit σ).map c).ne_zero (by simp [← ht, h])
    refine ⟨σ⁻¹, t⁻¹, by rw [inv_pow, ht, map_inv], left_inv_eq_right_inv (a := π σ) (by simp [← map_mul]) ?_⟩
    rw [ha, smul_mul_smul_comm, ← mul_pow, mul_inv_cancel₀ t0, Units.mul_inv, one_pow, one_smul]

variable {c} in
theorem root_ne_zero {σ : Γ} {t : ℂ} (ht : t ^ 2 = c σ) : t ≠ 0 :=
  fun h => ((Group.isUnit σ).map c).ne_zero (by simp [← ht, h])

theorem exists_rescale (σ : Γ) {t : ℂ} (t0 : t ≠ 0) : ∃ g : GL n ℂ, π σ = t ^ w • g.val := by
  obtain ⟨g, hg⟩ := ((Group.isUnit σ).map π).smul (Units.mk0 _ (pow_ne_zero w t0))⁻¹
  exact ⟨g, by rw [hg]; exact (smul_inv_smul (Units.mk0 _ (pow_ne_zero w t0)) _).symm⟩

theorem reducible_rescaled (h : ∀ W : Submodule ℂ (n → ℂ), (∀ σ, ∀ v ∈ W, π σ *ᵥ v ∈ W) →
    ∃ W' : Submodule ℂ (n → ℂ), (∀ σ, ∀ v ∈ W', π σ *ᵥ v ∈ W') ∧ IsCompl W W') :
    IsCompletelyReducible (zariskiClosureSubgroup (rescaled π c w)) := isCompletelyReducible_zariskiClosure fun W hW => by
  obtain ⟨W', h1, h2⟩ := h W fun σ v hv => by
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (c σ) two_pos
    obtain ⟨g, hg⟩ := exists_rescale π w σ (root_ne_zero ht)
    rw [hg, smul_mulVec]
    exact W.smul_mem _ (hW g ⟨σ, t, ht, hg⟩ v hv)
  refine ⟨W', fun g ⟨σ, t, ht, hg⟩ v hv => ?_, h2⟩
  have := h1 σ v hv
  rwa [hg, smul_mulVec, W'.smul_mem_iff (pow_ne_zero _ (root_ne_zero ht))] at this

def coords (A : Matrix n n ℂ) (z : ℂ) : Option (n × n) → ℂ := fun x => x.elim z fun i => A i.1 i.2

theorem exists_clear (p : Reg n) : ∃ P P' : MvPolynomial (Option (n × n)) ℂ, ∀ (g : GL n ℂ) (t : ℂ), t ≠ 0 →
    (ev g p = 0 ↔ P.eval (coords (t ^ w • g.val) (t ^ 2)) + t * P'.eval (coords (t ^ w • g.val) (t ^ 2)) = 0) := by
  let Y := GL n ℂ × {t : ℂ // t ≠ 0}
  let y (x : Y) := coords (x.2.1 ^ w • x.1.val) (x.2.1 ^ 2)
  let B : Subalgebra ℂ (Y → ℂ) :=
    { carrier := {f | ∃ P P' : MvPolynomial (Option (n × n)) ℂ, ∀ x, f x = P.eval (y x) + x.2.1 * P'.eval (y x)}
      algebraMap_mem' a := ⟨.C a, 0, by simp⟩
      add_mem' := fun ⟨P, P', h⟩ ⟨Q, Q', h'⟩ => ⟨P + Q, P' + Q', fun x => by simp [h, h']; ring⟩
      mul_mem' := fun ⟨P, P', h⟩ ⟨Q, Q', h'⟩ => ⟨P * Q + .X none * P' * Q', P * Q' + P' * Q, fun x => by
        simp [h, h', show y x none = x.2.1 ^ 2 from rfl]; ring⟩ }
  let A : Subalgebra ℂ (Y → ℂ) :=
    { carrier := {f | ∃ u ∈ B, (∀ x, u x ≠ 0) ∧ u * f ∈ B}
      algebraMap_mem' a := ⟨1, B.one_mem, by simp, B.mul_mem B.one_mem (B.algebraMap_mem a)⟩
      add_mem' := fun ⟨u, hu, u0, h⟩ ⟨v, hv, v0, h'⟩ => ⟨u * v, B.mul_mem hu hv, fun x => mul_ne_zero (u0 x) (v0 x), by
        convert B.add_mem (B.mul_mem hv h) (B.mul_mem hu h') using 1; ring⟩
      mul_mem' := fun ⟨u, hu, u0, h⟩ ⟨v, hv, v0, h'⟩ => ⟨u * v, B.mul_mem hu hv, fun x => mul_ne_zero (u0 x) (v0 x), by
        convert B.mul_mem h h' using 1; ring⟩ }
  let N : Matrix n n A := Matrix.of fun i j => ⟨fun x => x.1.val i j, (fun x : Y => x.2.1) ^ w,
    B.pow_mem ⟨0, 1, by simp⟩ w, fun x => pow_ne_zero w x.2.2, .X (some (i, j)), 0, by simp [y, coords]⟩
  let e (x : Y) : A →+* ℂ := (Pi.evalRingHom _ x).comp A.val.toRingHom
  have hN (x) : (e x).mapMatrix N = x.1.val := rfl
  have d0 (x) : N.det.1 x ≠ 0 := by
    change e x N.det ≠ 0
    rw [RingHom.map_det, hN]
    exact x.1.det_ne_zero
  have : IsUnit N.det := by
    obtain ⟨u, hu, u0, h⟩ := N.det.2
    refine .of_mul_eq_one ⟨N.det.1⁻¹, _, h, fun x => mul_ne_zero (u0 x) (d0 x), ?_⟩
      (Subtype.ext (funext fun x => mul_inv_cancel₀ (d0 x)))
    convert hu using 1
    exact funext fun x => mul_inv_cancel_right₀ (d0 x) _
  have inv (x) : (e x).mapMatrix N⁻¹ = (x.1⁻¹).val :=
    Units.eq_inv_of_mul_eq_one_left (by rw [← hN, ← map_mul, mul_nonsing_inv _ this, map_one])
  obtain ⟨f, hf⟩ : ∃ f : A, ∀ x, e x f = ev x.1 p := by
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨algebraMap ℂ A a, fun x => (ev_C _ a).symm⟩
    | add p q a b => exact ⟨a.choose + b.choose, fun x => by rw [(e x).map_add, (ev x.1).map_add, a.choose_spec, b.choose_spec]⟩
    | mul_X p i a =>
      refine ⟨a.choose * i.elim (fun i => N i.1 i.2) fun i => N⁻¹ i.1 i.2, fun x => ?_⟩
      rw [map_mul, map_mul, a.choose_spec, ev_X]
      rcases i with i | i
      exacts [rfl, congrArg _ (congrFun₂ (inv x) i.1 i.2)]
  obtain ⟨u, -, u0, P, P', h⟩ := f.2
  refine ⟨P, P', fun g t t0 => ?_⟩
  rw [← hf (g, ⟨t, t0⟩), ← mul_eq_zero_iff_left (u0 (g, ⟨t, t0⟩))]
  exact Eq.congr_left (h (g, ⟨t, t0⟩))

theorem mem_zariskiClosure_rescaled {F : Γ} {r : ℝ} (hr : 1 < r) (hc : ‖c F‖ = r ^ 2)
    (hF : ∀ a, (π F).charpoly.IsRoot a → ‖a‖ = r ^ w) (g : GL n ℂ) : g ∈ zariskiClosureSubgroup (rescaled π c w) ↔
    ∀ P : MvPolynomial (Option (n × n)) ℂ, (∀ σ, P.eval (coords (π σ) (c σ)) = 0) → P.eval (coords g.val 1) = 0 := by
  refine ⟨fun hg P hP => ?_, fun hg p hp => ?_⟩
  · have e (x : GL n ℂ) : P.eval (coords x.val 1) =
        ev x (MvPolynomial.aeval (fun i : Option (n × n) => (i.elim 1 fun i => .X (.inl i) : Reg n)) P) := by
      clear hP
      induction P using MvPolynomial.induction_on with
      | C a => simp [ev_C]
      | add p q a b => simp only [map_add, a, b]
      | mul_X p i a => cases i <;> simp [a, coords, ev_X, point]
    rw [e]
    refine hg _ fun s ⟨σ, t, ht, hs⟩ => ?_
    rw [← e, ← homothety (F := F) (y := fun i σ => coords (π σ) (c σ) i) (wt := fun i => i.elim 2 fun _ => w) hr
      (by rintro (_ | i)
          exacts [mem_growth_of_eq hc fun σ => by simp [coords, mul_comm], entry_growth π hF i.1 i.2]) hP σ t⁻¹]
    congr 2
    ext (_ | i) <;> simp [coords, hs, ← ht, root_ne_zero ht]
  · obtain ⟨P, P', h⟩ := exists_clear w p
    have key {σ t} (ht : t ^ 2 = c σ) : P.eval (coords (π σ) (c σ)) + t * P'.eval (coords (π σ) (c σ)) = 0 := by
      obtain ⟨s, hs⟩ := exists_rescale π w σ (root_ne_zero ht)
      rw [hs, ← ht]
      exact (h s t (root_ne_zero ht)).1 (hp s ⟨σ, t, ht, hs⟩)
    refine (h g 1 one_ne_zero).2 ?_
    simpa using hg (P + P') fun σ => by
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (c σ) two_pos
      rw [map_add, ← mul_eq_zero_iff_left (root_ne_zero ht)]
      linear_combination (t + 1) / 2 * key ht + (t - 1) / 2 * key ((neg_sq t).trans ht)

variable {π c w} {H : Subgroup (GL n ℂ)} [CompactSpace H] [MeasurableSpace H] [BorelSpace H] (μ : Measure H)
  [μ.IsHaarMeasure] (le : H ≤ zariskiClosureSubgroup (rescaled π c w)) (dense : rescaled π c w ≤ zariskiClosureSubgroup H) {f : Γ → ℂ} {p : Reg n} {k : ℕ}
include le dense

theorem integral_odd (hk : Odd k)
    (hf : ∀ σ t (g : GL n ℂ), t ^ 2 = c σ → π σ = t ^ w • g.val → f σ = t ^ k * ev g p) : ∫ h, ev h.val p ∂μ = 0 := by
  obtain ⟨x, hx⟩ := exists_rescale π w 1 (neg_ne_zero.2 one_ne_zero)
  have e (h : H) : ev (x * h.val) p = -ev h.val p := by
    rw [eq_neg_iff_add_eq_zero]
    simpa [ev_substitute] using le h.2 (substitute x 1 p + p) fun g ⟨σ, t, ht, hg⟩ => by
      have := hf σ (-1 * t) (x * g) (by simpa using ht)
        (by rw [Units.val_mul, mul_pow, ← smul_mul_smul_comm, ← hx, ← hg, map_one, one_mul])
      rw [hf σ t g ht hg, mul_pow, hk.neg_one_pow] at this
      rw [map_add, ev_substitute, mul_one, ← mul_eq_zero_iff_left (pow_ne_zero k (root_ne_zero ht))]
      linear_combination this
  have := integral_mul_eq_of_mem_zariskiClosure μ p (dense ⟨1, -1, by simp, hx⟩)
  simp only [e, integral_neg] at this
  linear_combination -this / 2

theorem integral_even [IsProbabilityMeasure μ] {ψ : Γ →* ℂ} (hψ : ∀ σ, ψ σ = c σ ^ k) {m : ℂ}
    (hm : Motives.Galois.Coeff ψ f m) (comm : ∀ σ τ, f (σ * τ) = f (τ * σ))
    (hf : ∀ σ t (g : GL n ℂ), t ^ 2 = c σ → π σ = t ^ w • g.val → f σ = t ^ (2 * k) * ev g p) :
    ∫ h, ev h.val p ∂μ = m := by
  have int (q : Reg n) : Integrable (fun h : H => ev h.val q) μ :=
    ((continuous_ev q).comp continuous_subtype_val).integrable_of_hasCompactSupport (.of_compactSpace _)
  have key (a : MonoidAlgebra ℂ Γ) : ∃ q : Reg n, ∫ h, ev h.val q ∂μ = Motives.Galois.ev ψ a * ∫ h, ev h.val p ∂μ ∧
      ∀ σ t (g : GL n ℂ), t ^ 2 = c σ → π σ = t ^ w • g.val →
        Motives.Galois.ev f (MonoidAlgebra.of ℂ Γ σ * a) = ψ σ * ev g q := by
    induction a using Motives.Galois.ring_induction with
    | of τ =>
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (c τ) two_pos
      obtain ⟨x, hx⟩ := exists_rescale π w τ (root_ne_zero hs)
      refine ⟨.C (ψ τ) * substitute x 1 p, ?_, fun σ t g ht hg => ?_⟩
      · simp only [map_mul, ev_C, ev_substitute, mul_one, integral_const_mul, Motives.Galois.ev_of,
          integral_mul_eq_of_mem_zariskiClosure μ p (dense ⟨τ, s, hs, hx⟩)]
      · have e : (s * t) ^ 2 = c (τ * σ) := by rw [mul_pow, hs, ht, map_mul]
        rw [← map_mul, Motives.Galois.ev_of, comm, hf _ _ (x * g) e
          (by rw [map_mul, hx, hg, smul_mul_smul_comm, mul_pow]; rfl), pow_mul, e, ← hψ]
        simp only [map_mul, ev_C, ev_substitute, mul_one]
        ring
    | add a b ha hb =>
      obtain ⟨q, h1, h2⟩ := ha
      obtain ⟨q', h3, h4⟩ := hb
      exact ⟨q + q', by simp only [map_add, integral_add (int q) (int q'), h1, h3, add_mul],
        fun σ t g ht hg => by simp only [mul_add, map_add, h2 σ t g ht hg, h4 σ t g ht hg]⟩
    | smul r a ha =>
      obtain ⟨q, h1, h2⟩ := ha
      refine ⟨.C r * q, ?_, fun σ t g ht hg => ?_⟩
      · simp only [map_mul, ev_C, integral_const_mul, h1, map_smul, smul_eq_mul, mul_assoc]
      · rw [mul_smul_comm, map_smul, h2 σ t g ht hg, map_mul, ev_C, smul_eq_mul, mul_left_comm]
  obtain ⟨a, a1, ha⟩ := hm
  obtain ⟨q, h1, h2⟩ := key a
  have e (h : H) : ev h.val q = m := eval_eq_of_mem_zariskiClosure (le h.2) fun g ⟨σ, t, ht, hg⟩ =>
    mul_left_cancel₀ ((Group.isUnit σ).map ψ).ne_zero (by rw [← h2 σ t g ht hg, ha, Motives.Galois.ev_of, mul_comm])
  simpa [e, a1] using h1.symm

end Weights.SatoTate
