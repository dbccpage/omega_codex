import Gln.GaussianModel.SteinbergForms.Legs.Congruences.PolydiscBounds

noncomputable section

namespace SteinbergForms.Legs.Congr
open Abelian MvPowerSeries Filter Topology
open scoped NNReal

variable {ι : Type} [Fintype ι] {R : Type} [CommRing R] (q : ι → ℕ+)

instance instNeBotNNRealNhdsWithinOfNatIio : (𝓝[<] (1 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, one_pos⟩

theorem eventually_lt {f : ℝ≥0 → ℝ≥0} (c : Continuous f) {a} (h : a < f 1) : ∀ᶠ θ in 𝓝[<] 1, a < f θ :=
  (c.continuousWithinAt (s := Set.Iio 1)).eventually_const_lt h

def frob : Germ ι ι R := ⟨fun i => X i ^ (q i : ℕ), by simp⟩

abbrev Box := ∀ i, Fin (q i)

def up (d : ι →₀ ℕ) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => q i * d i

variable {q}

def Box.exp (a : Box q) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => a i

omit [Fintype ι] in
@[simp] theorem frob_apply (i) : (frob q : Germ ι ι R) i = X i ^ (q i : ℕ) := rfl
@[simp] theorem up_apply (d i) : up q d i = q i * d i := rfl
@[simp] theorem Box.exp_apply (a : Box q) (i) : a.exp i = a i := rfl
@[simp] theorem up_zero : up q 0 = 0 := by ext; simp
@[simp] theorem Box.exp_zero : (0 : Box q).exp = 0 := by ext; simp
theorem up_injective : Function.Injective (up q) := fun d e h => by ext i; simpa using congr($h i)

@[simp] theorem up_single (i k) : up q (.single i k) = .single i (q i * k) := by
  ext j; obtain rfl | h := eq_or_ne i j <;> simp [*]

theorem Box.exp_inj {a b : Box q} {d e} (h : a.exp + up q d = b.exp + up q e) : a = b := funext fun i => Fin.ext <| by
  simpa [Nat.mod_eq_of_lt] using congr($h i % q i)

theorem frob_mono (d) : (frob q : Germ ι ι R).mono d = monomial (up q d) 1 := by
  induction d using exponent_induction with
  | zero => simp
  | step d i ih =>
    rw [show up q (d + .single i 1) = up q d + up q (.single i 1) by ext; simp only [up_apply, Finsupp.add_apply, mul_add]]
    simp [ih, X_pow_eq, monomial_mul_monomial]

@[simp] theorem coeff_up (f : MvPowerSeries ι R) (d) : coeff (up q d) ((frob q).pull f) = coeff d f := by
  classical
  have : d.degree ≤ (up q d).degree := Finsupp.degree_mono fun i => Nat.le_mul_of_pos_left _ (q i).2
  simp [Germ.coeff_pull, frob_mono, coeff_monomial, up_injective.eq_iff, this]

theorem coeff_off (f : MvPowerSeries ι R) {e} (h : ∀ d, e ≠ up q d) : coeff e ((frob q).pull f) = 0 := by
  classical simp [Germ.coeff_pull, frob_mono, coeff_monomial, h]

variable {v : Valuation R ℝ≥0} {ε ρ : ι → ℝ≥0} {ψ χ : Germ ι ι R} {b c r : ℝ≥0}

def Shape (v : Valuation R ℝ≥0) (q : ι → ℕ+) (ε : ι → ℝ≥0) (ψ : Germ ι ι R) : Prop := ∀ i, ∃ u, IsBoundedOnPolydisc v 1 1 u ∧ constantCoeff u = 1 ∧ IsBoundedOnPolydisc v 1 (ε i) (ψ i - X i ^ (q i : ℕ) * u)

variable (q) in
structure Radii (ε ρ : ι → ℝ≥0) : Prop where
  lt_one (i) : ρ i < 1
  lt (i) : ε i < ρ i ^ (q i : ℕ)

theorem Radii.pos (h : Radii q ε ρ) (i) : 0 < ρ i := pos_of_ne_zero fun e => by simpa [e] using h.lt i
theorem Radii.le (h : Radii q ε ρ) : ρ ≤ 1 := fun i => (h.lt_one i).le
theorem Radii.eventually (h : Radii q ε ρ) : ∀ᶠ θ in 𝓝[<] 1, ∀ i, ρ i ≤ θ := eventually_all.2 fun i => (eventually_lt continuous_id (h.lt_one i)).mono fun _ => le_of_lt

namespace Shape

theorem of_near (h : Shape v q ε ψ) (n : ∀ i, IsBoundedOnPolydisc v 1 (ε i) (χ i - ψ i)) : Shape v q ε χ := fun i =>
  let ⟨u, a, b, c⟩ := h i; ⟨u, a, b, (n i).trans c⟩

theorem integral (h : Shape v q ε ψ) (l : ∀ i, ε i < 1) : Maps v 1 1 ψ := fun i =>
  let ⟨_, a, _, c⟩ := h i; (c.mono (l i).le).of_sub (by simpa using ((IsBoundedOnPolydisc.X i).pow (q i)).mul a)

theorem near (h : Shape v q ε ψ) (r : Radii q ε ρ) : ∀ᶠ θ in 𝓝[<] 1, ∀ i, IsBoundedOnPolydisc v ρ (θ * ρ i ^ (q i : ℕ)) (ψ i - frob q i) := eventually_all.2 fun i => by
  obtain ⟨u, a, b, c⟩ := h i
  filter_upwards [r.eventually, self_mem_nhdsWithin, eventually_lt (continuous_mul_const _) ((r.lt i).trans_eq (one_mul _).symm)] with θ l t e
  refine ((c.anti r.le).mono e.le).trans ?_
  simpa [mul_sub, mul_comm θ] using ((IsBoundedOnPolydisc.X i).pow (q i)).mul ((a.sub .one).of_deep (n := 1) (by simp [b]) l (le_of_lt t))

theorem maps (h : Shape v q ε ψ) (r : Radii q ε ρ) : Maps v ρ (fun i => ρ i ^ (q i : ℕ)) ψ := fun i =>
  let ⟨_, a, t⟩ := ((h.near r).and self_mem_nhdsWithin).exists
  ((a i).mono (mul_le_of_le_one_left' (le_of_lt t))).of_sub ((IsBoundedOnPolydisc.X i).pow _)

end Shape

variable [DecidableEq ι] {e f : Box q → MvPowerSeries ι R}

def comb (ψ : Germ ι ι R) (e f : Box q → MvPowerSeries ι R) : MvPowerSeries ι R := ∑ a, e a * ψ.pull (f a)

theorem coeff_comb (a : Box q) (d) : coeff (a.exp + up q d) (comb (frob q) (fun a => monomial a.exp 1) f) = coeff d (f a) := by
  rw [comb, map_sum, Fintype.sum_eq_single a, coeff_add_monomial_mul, coeff_up, one_mul]
  intro b n
  rw [coeff_monomial_mul]; split_ifs with h
  · rw [coeff_off _ fun e k => n (Box.exp_inj (d := e) (e := d) (by rw [← k, add_tsub_cancel_of_le h])), mul_zero]
  · rfl

theorem Shape.le_comb (h : Shape v q ε ψ) (r : Radii q ε ρ) (i : ∀ a, IsBoundedOnPolydisc v 1 1 (e a)) (l : ∀ a, IsBoundedOnPolydisc v (fun i => ρ i ^ (q i : ℕ)) c (f a)) :
    IsBoundedOnPolydisc v ρ c (comb ψ e f) := .sum fun a _ => ((i a).anti r.le).one_mul ((h.maps r).pull (l a))

theorem Shape.of_comb (h : Shape v q ε ψ) (r : Radii q ε ρ) (n : ∀ a, ∀ᶠ θ in 𝓝[<] 1, IsBoundedOnPolydisc v ρ (θ * rad ρ a.exp) (e a - monomial a.exp 1))
    (i : ∀ a, IsBoundedOnPolydisc v 1 1 (f a)) (l : IsBoundedOnPolydisc v ρ c (comb ψ e f)) : ∀ a, IsBoundedOnPolydisc v (fun i => ρ i ^ (q i : ℕ)) (c / rad ρ a.exp) (f a) := by
  obtain ⟨θ, ⟨s, n⟩, t⟩ := (((h.near r).and (eventually_all.2 n)).and self_mem_nhdsWithin).exists
  have p := rad_pos r.pos
  refine IsBoundedOnPolydisc.of_iter (c' := 1) t (fun a => ((i a).anti fun i => pow_le_one' (r.le i) _).mono ((one_le_div (p _)).2 (by simpa using rad_mono r.le _))) fun M m a d => ?_
  have E : IsBoundedOnPolydisc v ρ (θ * M) (comb ψ e f - comb (frob q) (fun a => monomial a.exp 1) f) := by
    rw [comb, comb, ← Finset.sum_sub_distrib]
    refine .sum fun a _ => ?_
    have := p a.exp
    exact ((((n a).mul ((h.maps r).pull (m a))).mono (le_of_eq (by field_simp))).add
      (((IsBoundedOnPolydisc.monomial a.exp 1).mul ((h.maps r).pull_sub (χ := frob q) (fun i => (IsBoundedOnPolydisc.X i).pow _) s (m a))).mono (le_of_eq (by rw [map_one]; field_simp)))).congr (by ring)
  have := (E.symm.mono (le_max_right c _)).of_sub (l.mono (le_max_left ..)) (a.exp + up q d)
  rw [coeff_comb, rad_add] at this
  rw [le_div_iff₀ (p _), mul_right_comm, mul_assoc]
  simpa only [rad, up_apply, pow_mul] using this

theorem Shape.of_pull (h : Shape v q ε ψ) (r : Radii q ε ρ) {f} (i : IsBoundedOnPolydisc v 1 1 f) (l : IsBoundedOnPolydisc v ρ c (ψ.pull f)) : IsBoundedOnPolydisc v (fun i => ρ i ^ (q i : ℕ)) c f := by
  simpa using h.of_comb (c := c) (e := fun a => monomial a.exp 1) (f := fun a => if a = 0 then f else 0) r (fun _ => .of_forall fun _ => by simpa using IsBoundedOnPolydisc.zero)
    (fun a => by split_ifs; exacts [i, .zero]) (by simpa [comb, apply_ite ψ.pull] using l) 0

omit [DecidableEq ι]

theorem near_of_deep {f : MvPowerSeries ι R} {M d} (i : IsBoundedOnPolydisc v 1 1 f) (m : f - monomial d 1 ∈ deep ι R M) (l : ∀ i, ρ i ≤ r) (o : r ≤ 1) (h : r ^ M < rad ρ d) :
    ∀ᶠ θ in 𝓝[<] 1, IsBoundedOnPolydisc v ρ (θ * rad ρ d) (f - monomial d 1) :=
  (eventually_lt (continuous_mul_const _) (h.trans_eq (one_mul _).symm)).mono fun _ k =>
    ((i.sub (by simpa using IsBoundedOnPolydisc.monomial (v := v) (ρ := 1) d 1)).of_deep m l o).mono k.le

variable (v) in
structure Cancels (ρ : ι → ℝ≥0) (b : ℝ≥0) (U : MvPowerSeries ι R) : Prop where
  le : IsBoundedOnPolydisc v 1 1 U
  cancel {f : MvPowerSeries ι R} {c : ℝ≥0} : IsBoundedOnPolydisc v 1 1 f → IsBoundedOnPolydisc v ρ c (U * f) → IsBoundedOnPolydisc v ρ (c / b) f

variable {U U' : MvPowerSeries ι R}

theorem Cancels.mul (h : Cancels v ρ b U) (h' : Cancels v ρ c U') : Cancels v ρ (b * c) (U * U') :=
  ⟨h.le.one_mul h'.le, fun i l => div_div _ b c ▸ h'.cancel i (h.cancel (h'.le.one_mul i) (mul_assoc U _ _ ▸ l))⟩

theorem Cancels.unit (r : ρ ≤ 1) (a : IsBoundedOnPolydisc v 1 1 U) (b : IsBoundedOnPolydisc v 1 1 U') (e : U' * U = 1) : Cancels v ρ 1 U :=
  ⟨a, fun _ l => by simpa [← mul_assoc, e] using (b.anti r).one_mul l⟩

theorem Cancels.pow (h : Cancels v ρ b U) : ∀ k : ℕ, Cancels v ρ (b ^ k) (U ^ k)
  | 0 => ⟨by simpa using IsBoundedOnPolydisc.one, by simp⟩
  | k + 1 => by simpa only [pow_succ] using (h.pow k).mul h

theorem Shape.cancels (h : Shape v q ε ψ) (R' : Radii q ε ρ) (i : IsBoundedOnPolydisc v 1 1 U) (i' : IsBoundedOnPolydisc v 1 1 U') (n : IsBoundedOnPolydisc v 1 c (U - ψ.pull U')) {d C}
    (u : v (coeff d U') = 1) (o : d.degree < C) (l : ∀ i, r ≤ ρ i ^ (q i : ℕ)) (r1 : r < 1) (lt : c < r ^ C) : Cancels v ρ (r ^ C) U := by
  classical
  obtain ⟨θ, a, t⟩ := (R'.eventually.and self_mem_nhdsWithin).exists
  obtain ⟨e, k⟩ := not_forall.1 fun k : IsBoundedOnPolydisc v ρ (r ^ C) U => by
    have := (h.of_pull R' i' (((n.anti R'.le).mono lt.le).symm.of_sub k)).anti l d
    rw [u, one_mul, rad_const] at this
    exact this.not_gt (pow_lt_pow_right_of_lt_one₀ (pos_of_ne_zero fun e => by simp [e, o.ne_bot.imp id |> zero_pow] at lt) r1 o)
  exact ⟨i, fun f l => l.cancel i f a t (bot_le.trans_lt lt) (le_of_not_ge k)⟩

end SteinbergForms.Legs.Congr
