import Gln.GaussianModel.SteinbergForms.Local.ThetaSections.MonomialBases
import Gln.GaussianModel.SteinbergForms.Local.MatrixTests.TestProperties
import Gln.GaussianModel.SteinbergForms.Theta.Adic.Family

noncomputable section
namespace SteinbergForms.Local.LocalThetaSections
open MvPowerSeries Abelian Filter Topology GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half
open SteinbergRankThree.Datum (ℓ)
open Fintype (card)
open Legs.Congr (IsBoundedOnPolydisc Maps rad rad_const)
open Theta (Controls Polarised)
open scoped NNReal Matrix
set_option linter.unusedSectionVars false

variable [SteinbergRankThree.Datum] {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {σ : Scale} {ω : ι → ℝ} {ω' : κ → ℝ} {ν ν' : ℝ} {ψ : Abelian.Germ ι κ ℂ_[ℓ]}

local notation "𝔳" => NormedField.valuation (K := ℂ_[ℓ])

def Above (ω : ι → ℝ) (ν : ℝ) (f : MvPowerSeries ι ℂ_[ℓ]) : Prop := ∀ d, Finsupp.weight ω d < ν → coeff d f = 0

theorem Above.pull {f} (h : Above ω' ν f) (k : ∀ j, Above ω (ω' j) (ψ j)) : Above ω ν (ψ.pull f) := fun e l => by
  classical
  have (d : κ →₀ ℕ) : Above ω (Finsupp.weight ω' d) (ψ.mono d) := by
    induction d using exponent_induction with
    | zero => intro e l; rw [Germ.mono_zero, coeff_one, ite_eq_right]; rintro rfl; simp at l
    | step d j ih =>
      intro e l
      rw [Germ.mono_add, Germ.mono_single, pow_one, coeff_mul]
      refine Finset.sum_eq_zero fun p m => mul_eq_zero.2 ((lt_or_lt_of_add_lt_add ?_).imp (ih _) (k j _))
      simpa [← Finset.HasAntidiagonal.mem_antidiagonal.1 m, Finsupp.weight_single] using l
  rw [Germ.coeff_pull]
  exact Finset.sum_eq_zero fun d _ => mul_eq_zero.2 ((lt_or_ge _ ν).imp (h d) fun u => this d e (l.trans_le u))

variable (ω ω' ψ) in
structure Nice : Prop where
  maps : ∀ s > 0, ∃ r > 0, Maps 𝔳 (fun _ => r) (fun _ => s) ψ
  above (j) : Above ω (ω' j) (ψ j)

theorem Nice.comp {ω'' : μ → ℝ} {χ} (k : Nice ω' ω'' χ) (h : Nice ω ω' ψ) : Nice ω ω'' (χ.comp ψ) :=
  ⟨fun s p => let ⟨r, p, k⟩ := k.maps s p; (h.maps r p).imp fun _ => .imp_right k.comp, fun j => (k.above j).pull h.above⟩

theorem Nice.of_le {B C : ℝ≥0} (h : ∀ j d, ‖coeff d (ψ j)‖₊ ≤ C * B ^ d.degree) (k : ∀ j, Above ω (ω' j) (ψ j)) : Nice ω ω' ψ := by
  refine ⟨fun s p => ?_, k⟩
  obtain ⟨t, p, l⟩ := exists_pos_mul_lt p C
  obtain ⟨r, p, u⟩ := exists_pos_mul_lt (lt_min p one_pos) B
  refine ⟨r, p, fun j d => ?_⟩
  obtain rfl | z := eq_or_ne d 0
  · simp
  grw [rad_const, NormedField.valuation_apply, h, mul_assoc, ← mul_pow, pow_le_of_le_one zero_le (u.le.trans (min_le_right ..)) (mt (Finsupp.degree_eq_zero_iff d).1 z), u, min_le_left, l]

theorem nice_matrix {M : Matrix κ ι ℂ_[ℓ]} (h : ∀ j i, ω i < ω' j → M j i = 0) : Nice ω ω' (.ofMatrix M) := by
  classical
  obtain ⟨C, l⟩ := Finite.exists_le fun k : κ × ι => ‖M k.1 k.2‖₊
  refine .of_le (B := 1) (C := C) (fun j d => ?_) fun j d l => ?_ <;> simp only [Germ.ofMatrix_apply, map_sum, coeff_smul, coeff_X]
  · exact IsUltrametricDist.nnnorm_sum_le_of_forall_le fun i _ => by split <;> simp [l (j, i)]
  · refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with e; exacts [by rw [h j i (by simpa [e, Finsupp.weight_single] using l), zero_mul], mul_zero _]

theorem nice_diag (p : ∀ j, 0 < ω j) {g : Abelian.Germ Unit Unit ℂ_[ℓ]} {B C : ℝ≥0} (h : ∀ n, ‖PowerSeries.coeff n (g ())‖₊ ≤ C * B ^ n) : Nice ω ω (diag ι g) := by
  classical
  have k {c : ℝ} (p : 0 < c) : Nice (fun _ => c) (fun _ => c) g := .of_le (fun _ => forall_unit.2 fun n => by simpa using! h n) fun _ => forall_unit.2 fun n l => by
    obtain rfl : n = 0 := by simpa [Finsupp.weight_single, p] using l
    simp
  exact ⟨fun s q => ((k one_pos).maps s q).imp fun r => .imp_right fun m j => Maps.pull (fun _ => IsBoundedOnPolydisc.X j) (m ()), fun j => ((k (p j)).above ()).pull fun _ d l => by
    rw [Germ.proj_apply, coeff_X, ite_eq_right]; rintro rfl; simp [Finsupp.weight_single] at l⟩

def times (c : ℂ_[ℓ]) : Abelian.Germ Unit Unit ℂ_[ℓ] := ⟨fun _ => c • X (), by simp⟩

theorem Curve.nice (E : Curve) (p : ∀ j, 0 < ω j) : Nice ω ω (diag ι E.log) ∧ Nice ω ω (diag ι E.exp) := by
  obtain ⟨Ω, o⟩ := E.period
  let x : Abelian.Germ Unit Unit ℂ_[ℓ] := ⟨fun _ => PowerSeries.exp _ - 1, fun _ => sub_eq_zero.2 PowerSeries.constantCoeff_exp⟩
  replace o : E.log.comp E.η = (times Ω).comp logOne := Germ.ext fun _ => o.trans (by simp [times])
  have e : E.log = ((times Ω).comp logOne).comp E.θ := by rw [← o, Germ.comp_assoc, E.η_θ, Germ.comp_id]
  have z : Ω ≠ 0 := by rintro rfl; simpa [e, times] using congr(coeff (.single () 1) ($(E.log_exp) ()))
  have f : (E.log.comp E.η).comp (x.comp (times Ω⁻¹)) = .id := by
    rw [o, Germ.comp_assoc, ← logOne.comp_assoc, show logOne.comp x = .id from Germ.ext fun _ => (x.pull_eq _).trans (PowerSeries.subst_log_exp_sub_one _)]
    exact Germ.ext (by simp [times, z])
  replace f := congr(E.exp.comp $f)
  rw [Germ.comp_assoc, ← Germ.comp_assoc, E.exp_log, Germ.id_comp, Germ.comp_id] at f
  have int {g : Abelian.Germ Unit Unit ℂ_[ℓ]} (h : g () ∈ integral Unit) := nice_diag p (g := g) (B := 1) (C := 1) fun n => by simpa using! h _
  have sc (c) := nice_diag p (g := times c) (B := 1) (C := ‖c‖₊) fun n => nnnorm_mul_le_of_le le_rfl (by simpa using! X_within (S := unitBallSubring₈) () _)
  have inv {k n : ℕ} (z : k ≠ 0) (l : padicValNat ℓ k ≤ n) : ‖(k : ℂ_[ℓ])‖₊⁻¹ ≤ (ℓ : ℝ≥0) ^ n := by
    rw [← NNReal.coe_le_coe, NNReal.coe_inv, coe_nnnorm, ← map_natCast (algebraMap ℚ_[ℓ] ℂ_[ℓ]), norm_algebraMap', Padic.norm_eq_zpow_neg_valuation (mod_cast z)]
    simpa using pow_le_pow_right₀ one_lt_p.le l
  rw [e, ← f]; simp only [← diag_comp]
  refine ⟨((sc _).comp (nice_diag p (B := ℓ) (C := 1) fun n => ?_)).comp (int E.θ_int), (int E.η_int).comp ((nice_diag p (B := ℓ) (C := 1) fun n => ?_).comp (sc _))⟩ <;>
    obtain rfl | z := eq_or_ne n 0
  · simp [show PowerSeries.constantCoeff (logOne ()) = 0 from logOne.const ()]
  · rw [show logOne () = PowerSeries.log _ from rfl]; exact le_trans (by simp [z]) ((inv z (Nat.padicValNat_le_self n)).trans (one_mul _).ge)
  · simp [show PowerSeries.constantCoeff (x ()) = 0 from x.const ()]
  · rw [show x () = PowerSeries.exp _ - 1 from rfl]; simpa [z] using inv n.factorial_ne_zero (padicValNat_factorial_le ℓ n)

def Modest (u : σ → MvPowerSeries ι ℂ_[ℓ]) : Prop := ∃ r > 0, ∃ B > 0, ∀ᶠ i in σ.𝒰, IsBoundedOnPolydisc 𝔳 (fun _ => r) (B ^ σ.N i) (u i)

theorem Modest.of_mild {num} {u : σ → MvPowerSeries ι Qbar} (h : Theta.Mild num fun i (_ : Unit) => u i) : Modest fun i => (u i).map (toP num) := by
  obtain ⟨⟨_, B⟩, h⟩ := h.exists
  let b : ℝ≥0 := ⟨Real.exp B, Real.exp_nonneg _⟩
  have p : 0 < b := Real.exp_pos _
  refine ⟨_, inv_pos.2 p, b, p, h.mono fun i h d => ?_⟩
  rw [rad_const, inv_pow, mul_inv_le_iff₀ (pow_pos p _)]
  exact (PadicComplex.norm_extends ℓ _).trans_le ((h () d).2.trans_eq (show _ = Real.exp B ^ _ * Real.exp B ^ _ by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Theta.weight_const, mul_comm]))

theorem Modest.pull {u : σ → _} (h : Modest u) (n : Nice ω ω' ψ) : Modest fun i => ψ.pull (u i) :=
  let ⟨s, p, B, q, h⟩ := h; let ⟨r, p, m⟩ := n.maps s p; ⟨r, p, B, q, h.mono fun _ => m.pull⟩

theorem Modest.of_int {u : σ → _} (h : ∀ᶠ i in σ.𝒰, u i ∈ integral ι) : Modest u :=
  ⟨1, one_pos, 1, one_pos, h.mono fun _ h => by rw [one_pow]; exact Legs.Congr.le_one_iff.2 h⟩

theorem Modest.mul {u v : σ → MvPowerSeries ι ℂ_[ℓ]} : Modest u → Modest v → Modest fun i => u i * v i
  | ⟨r, a, B, b, h⟩, ⟨s, c, C, d, k⟩ => ⟨min r s, lt_min a c, B * C, mul_pos b d, (h.and k).mono fun _ h => by
    rw [mul_pow]; exact (h.1.anti fun _ => min_le_left ..).mul (h.2.anti fun _ => min_le_right ..)⟩

theorem controls_of_pull {J : σ → Type} [∀ i, Fintype (J i)] (p : ∀ j, 0 < ω j) (n : Nice ω ω' ψ) {u : σ → _} (t : Modest u) {f g : ∀ i, J i → _}
    (e : ∀ᶠ i in σ.𝒰, ∀ j, g i j = u i * ψ.pull (f i j)) {P : ∀ i, Matrix _ (J i) Cl} {Q : ∀ i, Matrix _ (J i) Cl}
    (hp : ∀ i d j, (P i d j : ℂ_[ℓ]) = if Finsupp.weight ω' d < ν * σ.N i then coeff d (f i j) else 0)
    (hq : ∀ i d j, (Q i d j : ℂ_[ℓ]) = if Finsupp.weight ω d < ν * σ.N i then coeff d (g i j) else 0) : Controls P Q := by
  classical
  obtain ⟨s, ps, B, pb, t⟩ := t
  obtain ⟨r, pr, m⟩ := n.maps 1 one_pos
  obtain ⟨q, pq, lt⟩ := exists_between (lt_min one_pos (lt_min pr ps))
  obtain ⟨l₁, l₂, l₃⟩ := by simpa only [lt_min_iff] using lt
  obtain ⟨C, pc, deg⟩ := Theta.exists_degree_le p
  refine ⟨Real.log B - C * ν * Real.log q, ?_⟩
  filter_upwards [e, t] with i e t x ε pe h d
  have val {α : Type} (P : Matrix α (J i) Cl) (d) : ‖(P *ᵥ x) d‖ = ‖∑ j, (x j : ℂ_[ℓ]) * P d j‖ := by
    rw [← PadicComplex.norm_extends]; simp only [PadicComplex.coe_eq, Matrix.mulVec, dotProduct, map_sum, map_mul, mul_comm]
  simp only [val, hp, hq] at h ⊢
  split_ifs with l
  swap; · simp; positivity
  let lo : MvPowerSeries κ ℂ_[ℓ] := fun d => ∑ j, (x j : ℂ_[ℓ]) * if Finsupp.weight ω' d < ν * σ.N i then coeff d (f i j) else 0
  have hi : Above ω' (ν * σ.N i) (∑ j, (x j : ℂ_[ℓ]) • f i j - lo) := fun d l => by
    rw [map_sub, show coeff d lo = ∑ j, (x j : ℂ_[ℓ]) * if Finsupp.weight ω' d < ν * σ.N i then coeff d (f i j) else 0 from rfl]; simp [l]
  have z : coeff d (u i * ψ.pull (∑ j, (x j : ℂ_[ℓ]) • f i j - lo)) = 0 := (coeff_mul ..).trans <| Finset.sum_eq_zero fun c o => mul_eq_zero_of_right _ <|
    hi.pull n.above _ ((Theta.weight_mono p (Finset.HasAntidiagonal.mem_antidiagonal.1 o ▸ le_add_self)).trans_lt l)
  simp only [map_sub, mul_sub, sub_eq_zero, map_sum, map_smul, Finset.mul_sum, mul_smul_comm, ← e, smul_eq_mul] at z
  have := ((t.anti fun _ => l₃.le).mul ((m.pull (Legs.Congr.le_one_iff (c := NNReal.mk ε pe.le) (f := lo) |>.2 h)).anti fun _ => l₂.le)) d
  rw [rad_const, ← le_div_iff₀ (pow_pos pq _), mul_div_right_comm] at this
  refine z ▸ le_trans this (mul_le_mul_of_nonneg_right (show (B : ℝ) ^ _ / q ^ _ ≤ _ from ?_) pe.le)
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  linarith [mul_le_mul_of_nonpos_right ((deg d).trans (mul_le_mul_of_nonneg_left l.le pc.le)) (Real.log_nonpos q.coe_nonneg l₁.le)]

variable {V : Type} [AddCommGroup V] [Module ℚ V] {A : Torus V ι} [A.Algebraic] {num : Qbar →+* Cl} {E : Curve} {Q : Matrix ι κ ℂ_[ℓ]} [DecidableEq ι] [DecidableEq κ]
  (K : Lin) [Tensor K] [ValuedField K] [SteinbergRankThree.AdicField σ K]

theorem Atlas.exists_inv {Λ} (Z : Atlas A num E Λ Q) : ∃ R : Matrix κ ι ℂ_[ℓ], Q * R = 1 ∧ R * Q = 1 := by
  have e : (Germ.ofMatrix Q) = ((Z.X.log.map (toP num)).comp Z.ξ).comp (diag κ E.exp) := by rw [Z.log, Germ.comp_assoc, diag_comp, E.log_exp]; simp
  have k {α β γ : Type} [Fintype α] [Fintype β] {f : Abelian.Germ α β ℂ_[ℓ]} {g} (h : f.comp g = .id) (x : Abelian.Germ γ β _) : f.comp (g.comp x) = x := by
    rw [← Germ.comp_assoc, h, Germ.id_comp]
  have a := congrArg (Abelian.Germ.map (toP num)) (Germ.comp_inv (z := Z.X.log) (by convert Z.X.isUnit_jacobian))
  have b := congrArg (Abelian.Germ.map (toP num)) (Germ.inv_comp (z := Z.X.log) (by convert Z.X.isUnit_jacobian))
  rw [Germ.map_comp, Germ.map_proj] at a b
  refine ⟨jacobian ((diag κ E.log).comp (Z.ξ'.comp (Z.X.log.inv.map (toP num)))), ?_⟩
  generalize h : (diag κ E.log).comp _ = χ
  rw [← Germ.jacobian_ofMatrix Q, ← Germ.jacobian_comp, ← Germ.jacobian_comp, e, ← h]
  simp only [Germ.comp_assoc, k ((diag_comp (ι := κ) E.exp E.log).trans (by simp [E.exp_log])), k Z.left, k Z.right, a, k b, diag_comp, E.log_exp, diag_id, Germ.jacobian_id, and_self]

theorem exists_inv_series (E : Curve) {F} (i : F ∈ integral κ) (u : ‖E.fn F 0‖ = 1) : ∃ v ∈ integral κ, v * F = 1 := by
  obtain ⟨v, o, e⟩ := E.exists_fn (characterClosureSubring.inv (E.fn_mem i) u)
  refine ⟨v, o, ext_ev (bdd (mul_mem o i)) (one_mem _) fun _ l => ?_⟩
  obtain ⟨x, rfl⟩ := E.exists_τ l
  rw [← Curve.fn, E.fn_mul o i, e, ev_one]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.1 ((characterClosureSubring.norm_eq (E.fn_mem i) u x).trans_ne one_ne_zero))

theorem System.controls {y : Polarised A} {Z : Atlas A num E y.Λ Q} {L} (S : System Z σ L) (p : ∀ j, 0 < ω' j) {M : Matrix ι κ ℂ_[ℓ]} {M' : Matrix κ ι ℂ_[ℓ]}
    (e : y.frame.map (toP num) * M = Q) (inv : M * M' = 1) (h : ∀ i j, ω' j < y.weight i → M i j = 0) (h' : ∀ j i, y.weight i < ω' j → M' j i = 0) {s : V} (t : y.Λ.mkQ s ∈ tame y.Λ ℓ)
    {a : ∀ i, Matrix (κ →₀ ℕ) (Fin (S.dim i)) Cl} (ea : ∀ i d u, (a i d u : ℂ_[ℓ]) = if Finsupp.weight ω' d < ν * σ.N i then coeff d (Z.ser (S.cls i) s (S.sec i u)) else 0) :
    Controls (y.rows num (y.framed S.sec) (s, ν)) a ∧ Controls a (y.rows num (y.framed S.sec) (s, ν)) := by
  have er (i d u) : (y.rows num (y.framed S.sec) (s, ν) i d u : ℂ_[ℓ]) = if Finsupp.weight y.weight d < ν * σ.N i then coeff d ((y.pull (S.sec i u s)).map (toP num)) else 0 := by
    simp only [Polarised.rows, Theta.jetRows, Matrix.of_apply]; split <;> rfl
  obtain ⟨ψ, χ, n, n', back, ser⟩ : ∃ ψ χ, Nice ω' y.weight ψ ∧ Nice y.weight ω' χ ∧ (∀ f, χ.pull (ψ.pull f) = f) ∧ ∀ H, ∃ γ, ∀ F, Z.ser H s F = γ * ψ.pull ((y.pull (F s)).map (toP num)) := by
    refine ⟨_, _, (nice_matrix h).comp (E.nice p).1, (E.nice p).2.comp (nice_matrix h'), fun f => ?_, fun H => ⟨Z.ser H s 1, fun F => ?_⟩⟩
    · rw [← Germ.comp_pull, Germ.comp_assoc, ← (diag κ _).comp_assoc, diag_comp, E.log_exp]; simp [Germ.ofMatrix_comp, inv]
    · rw [Z.ser_eq, Polarised.pull, Germ.map_pull, ← Germ.comp_pull, Germ.map_ofMatrix, ← Germ.comp_assoc, Germ.ofMatrix_comp, e]
  obtain ⟨G, mo, un⟩ := Z.exists_units S.classes S.posDef fun _ : Unit => t
  obtain ⟨v, o⟩ := (un.mono fun i h => exists_inv_series E (Z.ser_int h.1 t) (Z.norm_fn.trans (h.2 ()))).choice
  refine ⟨controls_of_pull p n ((Modest.of_int (un.mono fun i h => Z.ser_int h.1 t)).mul ((Modest.of_mild (u := fun i => (y.pull (G i s))⁻¹)
    (mo.mild num s ⟨⟨fun f => (y.pull f)⁻¹, by simp⟩, by simp [mul_comm]⟩ fun _ c => (c.pull (.ofMatrix _)).inv)).pull n)) (un.mono fun i h u => ?_) er ea,
    controls_of_pull y.weight_pos n' ((Modest.of_mild (u := fun i => y.pull (G i s)) (mo.mild_framed y num s)).mul ((Modest.of_int (o.mono fun _ => And.left)).pull n'))
      (o.mono fun i h u => ?_) ea er⟩ <;> obtain ⟨γ, ser⟩ := ser (S.cls i)
  · have := congrArg (fun f => ψ.pull (MvPowerSeries.map (toP num) f)) ((y.pull (G i s)).mul_inv_cancel fun z => by
      simpa [show constantCoeff (G i s) = 0 by simpa [Polarised.pull] using z] using h.2 ())
    simp only [map_mul, map_one] at this
    rw [ser, ser, mul_assoc γ, this, mul_one]
  · have := congrArg χ.pull h.2
    simp only [ser, map_mul χ.pull, back, map_one] at this ⊢
    linear_combination -(y.pull (S.sec i u s)).map (toP num) * this

theorem System.exists_adic {y : Polarised A} {Z : Atlas A num E y.Λ Q} {w : ℝ} (S : System Z σ (w • y.pol)) (pw : 0 < w) (p : ∀ j, 0 < ω' j) {M : Matrix ι κ ℂ_[ℓ]} {M' : Matrix κ ι ℂ_[ℓ]}
    (e : y.frame.map (toP num) * M = Q) (inv : M * M' = 1) (h : ∀ i j, ω' j < y.weight i → M i j = 0) (h' : ∀ j i, y.weight i < ω' j → M' j i = 0)
    {J : Type} [Finite J] {s : J → V} (t : ∀ j, y.Λ.mkQ (s j) ∈ tame y.Λ ℓ) (ν : J → ℝ) :
    ∃ a : J → ∀ i, Matrix (κ →₀ ℕ) (Fin (S.dim i)) Cl, (∀ C ≥ 2, ∀ T j, Reads (box ω') C T (ν j) (S.fn (s j)) (a j)) ∧
      ∀ Y, ((y.adic K num w).comap fun j => (s j, ν j)).count Y = (config K a).count Y := by
  choose 𝕜 r using S.rat
  choose c int ce using fun j i u d => exists_int (r (s j) i u d) (Z.ser_int (S.whole i u) (t j) d)
  let a (j i) : Matrix (κ →₀ ℕ) (Fin (S.dim i)) Cl := fun d u => if Finsupp.weight ω' d < ν j * σ.N i then c j i u d else 0
  have ia (j i d u) : a j i d u ∈ (𝕜 (s j)).int := ite_mem.2 ⟨fun _ => int .., fun _ => zero_mem _⟩
  have ea (j i d u) : (a j i d u : ℂ_[ℓ]) = if Finsupp.weight ω' d < ν j * σ.N i then coeff d (Z.ser (S.cls i) (s j) (S.sec i u)) else 0 := by simp only [a]; split; exacts [ce .., rfl]
  refine ⟨a, fun C l T j => reads_coeff p E (m := 0) (e := fun _ : Unit => 1) (fun _ => one_mem _) (fun _ => ⟨1, one_mem _, fun _ _ => (mean_self (by simp)).trans (by simp)⟩)
    (fun i u _ => Z.ser_int (S.whole i u) (t j)) (by simp) ⟨_, ia j⟩ (fun i d => (em' (Finsupp.weight ω' d < ν j * σ.N i)).imp (fun l => funext fun _ => ite_eq_right l)
      fun l => ⟨(), d, l, by simp [ea, l]⟩) (fun i _ d l => ⟨d, by simp [ea, l]⟩) l, fun Y => ?_⟩
  have ctl (j) := S.controls p e inv h h' (t j) (ea j)
  let b : y.Basis σ w := ⟨S.dim, S.cls, S.sec, S.classes.tendsto, by simpa only [Torus.vol_smul] using S.tendsto_dim, S.monomials, .of_forall S.indep⟩
  obtain ⟨R, f⟩ := (b.sized pw).exists_full K
  obtain ⟨𝕜', l, k⟩ := ((eventually_all.2 fun j => eventually_ge_atTop (𝕜 (s j))).and
    (eventually_all.2 fun j => f.eventually_rowKer ((S.monomials.mild_framed y num (s j)).isRows y.weight_pos (ν j)))).exists
  exact (b.adic_equiv pw f num _ Y).symm.trans (((Theta.Config.equiv_of_ker (c := (Theta.Config.ofRows K R (y.rows num (y.framed b.sec))).comap fun j => (s j, ν j))
    (c' := .ofAdic (SteinbergRankThree.adic K 𝕜') R fun j => Theta.cond 𝕜' (y.rows num (y.framed S.sec) (s j, ν j))) (funext fun j => (k j).2)).trans (equiv_config (f.top 𝕜')
    (fun j i d u => ⟨l j (ia j i d u).1, (ia j i d u).2⟩) fun j _ _ => ⟨(ctl j).1.kills, (ctl j).2.kills⟩)) id Y)

end SteinbergForms.Local.LocalThetaSections
