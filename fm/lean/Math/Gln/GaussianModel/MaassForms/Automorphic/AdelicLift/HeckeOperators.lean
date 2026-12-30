import Gln.GaussianModel.MaassForms.Automorphic.AdelicLift.LiftToEdges
import Gln.GaussianModel.MaassForms.Automorphic.AdelicLift.SelbergOperators
import Gln.GaussianModel.MaassForms.Automorphic.LSeries.Fourier

noncomputable section
namespace Maass.Automorphic.Lift
open Adelic UpperHalfPlane MeasureTheory Finset Series
open scoped MatrixGroups
variable {ℓ : ℕ} [Fact ℓ.Prime] {M N p : ℕ} {E : Type} [AddCommGroup E]

theorem sum_periodic {F : ℤ → E} (h : Function.Periodic F p) {c : ℤ} (k : IsCoprime c p) : ∑ b ∈ range p, F (c * b) = ∑ b ∈ range p, F b := by
  obtain _ | p := p
  · rfl
  have e (n : ℤ) : F n = F (n : ZMod (p + 1)).val := by rw [ZMod.val_intCast, Int.emod_def, mul_comm]; exact (h.sub_int_mul_eq _).symm
  have s (f : ℕ → E) : ∑ b ∈ range (p + 1), f b = ∑ b : ZMod (p + 1), f b.val := sum_range f
  rw [s, s]
  exact Fintype.sum_equiv (ZMod.unitOfIsCoprime c k).mulLeft _ _ fun b => by rw [e]; simp

def heckeSum (p : ℕ) (f : ℍ → E) (z : ℍ) : E := f (pt (p * z.re) (p * z.im)) + ∑ b ∈ range p, f (pt ((z.re + b) / p) (z.im / p))

theorem hecke_eq (h : p.Prime) (n : ¬p ∣ N) (f z) : Statement.hecke N p f z = heckeSum p f z / √p := by
  have := h.pos
  rw [Statement.hecke, h.divisors, filter_true_of_mem (by simp [h.coprime_iff_not_dvd, n, this]), sum_pair h.ne_one.symm, sum_range_one, heckeSum]
  congr! 3 with b
  · exact ofComplex_eq_pt (by positivity) (by apply Complex.ext <;> simp)
  · exact congrArg f (ofComplex_eq_pt (by positivity) (by apply Complex.ext <;> simp [this.ne']))

def Acts (A : H ℓ →L[ℝ] H ℓ) (T : (ℍ → ℝ) → ℍ → ℝ) : Prop :=
  ∀ ⦃v f⦄, IsLift v f → IsLift (A v) (T f) ∧ ∀ k, Test k → smear k (T f) = T (smear k f)

theorem Acts.add {A B : H ℓ →L[ℝ] H ℓ} {S T} (a : Acts A S) (b : Acts B T) : Acts (A + B) (S + T) := fun v f h =>
  ⟨(a h).1.add (b h).1, fun k t => by simp only [Pi.add_apply, t.smear_add (a h).1.continuous (b h).1.continuous, (a h).2 k t, (b h).2 k t]⟩

theorem Acts.sum {ι : Type} {A : ι → H ℓ →L[ℝ] H ℓ} {T : ι → _} (a : ∀ i, Acts (A i) (T i)) (s) : Acts (∑ i ∈ s, A i) fun f z => ∑ i ∈ s, T i f z := by
  induction s using cons_induction with
  | empty => exact fun v f _ => ⟨.zero, fun k _ => by ext; simp [smear]⟩
  | cons i s n h => simp only [sum_cons]; exact (a i).add h

theorem acts_rep {t γ : G ℓ} (m : γ ∈ Γe ℓ) (i : t • I = I) (c : ∀ r, ∃ s, t⁻¹ * real r * γ = real s) {σ : ℍ → ℍ} (e : ∀ z, γ • σ z = z) :
    Acts (rep t) fun f z => f (σ z) := fun v f ⟨F, a, h⟩ => by
  obtain rfl : σ = (γ⁻¹ • ·) := funext fun z => eq_inv_smul_iff.2 (e z)
  refine ⟨⟨_, ⟨a.1.comp (continuous_const_smul _), fun r => ?_⟩, rep_eq h t⟩, fun k _ => ?_⟩
  · obtain ⟨s, q⟩ := c r
    rw [Function.comp_apply, MulAction.Quotient.smul_mk, ← QuotientGroup.mk_mul_of_mem _ m, smul_eq_mul, q, a.2, ← real_smul (ℓ := ℓ), map_inv, ← q]
    simp only [mul_inv_rev, inv_inv, mul_smul, i, ← map_inv, real_smul]
  · obtain ⟨g, q⟩ := cls_surjective γ⁻¹
    simp only [← q, cls_smul, smear_smul]

theorem triangular {γ : RationalGLUnitDet ℓ} {a b d : ℚ} (e : γ.1.1 = !![a, b; 0, d]) (p : 0 < a) (q : 0 < d) (z : ℍ) : rat γ • pt ((d * z.re - b) / a) (d * z.im / a) = z := by
  have m : (atReal (rationalToAdelicGL γ).1).1 = !![(a : ℝ), b; 0, d] := by ext i j; change ((γ.1.1 i j : ℚ) : ℝ) = _; fin_cases i <;> fin_cases j <;> simp [e]
  ext
  rw [rat, MonoidHom.comp_apply, cls_smul, coe_smul_of_det_pos (by rw [Matrix.GeneralLinearGroup.val_det_apply, m]; simp; positivity), num, denom, m, coe_pt (by positivity)]
  have : (a : ℂ) ≠ 0 := mod_cast p.ne'
  have : (d : ℂ) ≠ 0 := mod_cast q.ne'
  simp [← z.re_add_im]; field_simp; ring

theorem acts_finPart {a d : ℕ} (p : ¬ℓ ∣ a) (q : ¬ℓ ∣ d) (b : ℕ) :
    Acts (rep (finPart (ℓ := ℓ) !![a, b; 0, d])) fun f z => f (pt ((d * z.re - b) / a) (d * z.im / a)) := by
  have u {a} (p : ¬ℓ ∣ a) := Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 p)
  have x := (ne_zero p).pos
  have y := (ne_zero q).pos
  let γ : RationalGLUnitDet ℓ := RationalGLUnitDet.mk !![a, b; 0, d] (by simp [u p, u q])
  obtain ⟨s, e⟩ : ∃ s, rat γ = real s * finPart !![a, b; 0, d] := Exists.intro _ <| rat_eq_finPart (γ := γ) (c := √(a * d)) (r := ⟨(√(a * d))⁻¹ • γ.1.1.map (↑), by
    rw [Matrix.det_smul, Fintype.card_fin, inv_pow, Real.sq_sqrt (by positivity)]; simp [γ, Matrix.det_fin_two]; field_simp⟩) (smul_inv_smul₀ (by positivity) _).symm
  refine acts_rep (γ := rat γ) ⟨γ, ?_, rfl⟩ ?_ (fun r => ⟨r * s, by
    rw [e, mul_assoc, ← mul_assoc (real r), ← map_mul, (commute_real_finPart _ _).eq]; exact inv_mul_cancel_left _ _⟩)
    fun z => by simpa using triangular (γ := γ) rfl (mod_cast x) (mod_cast y) z
  · have l (n : ℕ) := IsUltrametricDist.norm_natCast_le_one ℚ_[ℓ] n
    have k := l (ℓ * b)
    constructor <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp_all [γ]
  · unfold finPart
    split_ifs with h
    · rw [cls_smul, show atReal h.choose.1 = .scalar _ (.mk0 √(a * d) (by positivity)) by
        ext i j; change (h.choose.1.1 i j).1 = _; rw [h.choose_spec]; simp [Matrix.one_apply, Matrix.diagonal_apply], glScalar_smul]
    · exact one_smul _ _

theorem acts_hecke (h : p.Prime) (n : ¬p ∣ M * ℓ) : ∃ T, Acts (heckeOp ℓ M p) T ∧ ∀ N f, Invariant N f → T f = heckeSum p f := by
  have a : ¬ℓ ∣ p := fun d => n ((Nat.prime_dvd_prime_iff_eq Fact.out h).1 d ▸ dvd_mul_left _ _)
  have o := Nat.Prime.not_dvd_one (p := ℓ) Fact.out
  have k := (acts_finPart o a 0).add (.sum (fun b => acts_finPart a o (M * ℓ * b)) (range p))
  rw [show _ + _ = heckeOp ℓ M p by simp [heckeOp, Adelic.hecke, sum_range]] at k
  refine ⟨_, k, fun N f i => funext fun z => ?_⟩
  have := h.pos
  have s := sum_periodic (p := p) (F := fun b => f (pt ((z.re + b) / p) (z.im / p))) (c := -(M * ℓ : ℕ))
    (fun b => by refine .trans ?_ (i.shift _); rw [vadd_pt]; beta_reduce; congr 2; push_cast; field_simp; ring) (h.coprime_iff_not_dvd.2 n).symm.isCoprime.neg_left
  simpa [heckeSum, sub_eq_add_neg] using s

variable (ℓ) in
def shiftOp (q : ℕ) : H ℓ →L[ℝ] H ℓ := ∑ b ∈ range q, rep (fin (upper (algebraMap ℚ _ (-(b / q)))))

def shiftSum (q : ℕ) (f : ℍ → E) (z : ℍ) : E := ∑ b ∈ range q, f ((b / q : ℝ) +ᵥ z)

theorem upper_smul (x : ℝ) (z : ℍ) : upper x • z = x +ᵥ z := by ext; simp [coe_specialLinearGroup_apply, add_comm]

theorem acts_shift {q} (n : ¬ℓ ∣ q) : Acts (shiftOp ℓ q) (shiftSum q) := .sum (fun b => by
  refine acts_rep (γ := rat (slToRationalGL (upper (-(b / q))))) ⟨_, ?_, rfl⟩ (fin_smul _ _) (fun r => ⟨_, by
    rw [rat_slToRationalGL, mul_assoc, ← mul_assoc (real r), ← map_mul, (commute_real_fin _ _).eq, map_upper]; exact inv_mul_cancel_left _ _⟩)
    fun z => by simp [rat_slToRationalGL, mul_smul, upper_smul]
  have u := Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 n)
  have l (n : ℕ) := IsUltrametricDist.norm_natCast_le_one ℚ_[ℓ] n
  have k := l (ℓ * b)
  constructor <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [u, l]
  simpa using k) _

variable (ℓ) in
def mirror : RationalGLUnitDet ℓ := RationalGLUnitDet.mk !![-1, 0; 0, 1] (by simp)

theorem mirror_smul (z : ℍ) : rat (mirror ℓ) • z = J • z := congrArg (· • z) (by
  ext i j; change (((mirror ℓ).1.1 i j : ℚ) : ℝ) = _; fin_cases i <;> fin_cases j <;> simp [mirror] : atReal (rationalToAdelicGL (mirror ℓ)).1 = J)

theorem J_J (z : ℍ) : J • J • z = z := by rw [← mul_smul, ← sq, J_sq, one_smul]

theorem exists_conj_real (t : G ℓ) (r) : ∃ s, t⁻¹ * real r * t = real s := by
  obtain ⟨⟨g, m⟩, rfl⟩ := cls_surjective t
  obtain ⟨a, b, rfl⟩ : ∃ a b, pairGL (a, b) = g := ⟨atReal g, g.map (RingHom.snd _ _), Units.ext rfl⟩
  have e (r : SL(2, ℝ)) : (slToAdelicGL (ℓ := ℓ) (pairSL (r, 1))).1 = pairGL (r.toGL, 1) := Units.ext rfl
  let s : SL(2, ℝ) := ⟨(a⁻¹ * r.toGL * a).1, (Matrix.det_units_conj' a r.1).trans r.2⟩
  refine ⟨s, congrArg cls (Subtype.ext ?_)⟩
  change (pairGL (a, b))⁻¹ * (slToAdelicGL (pairSL (r, 1))).1 * pairGL (a, b) = (slToAdelicGL (pairSL (s, 1))).1
  rw [e, e, ← map_inv, ← map_mul, ← map_mul]
  exact congrArg _ (Prod.ext (Units.ext rfl) (by simp))

theorem acts_mirror : Acts (rep (rat (mirror ℓ))) fun f z => f (J • z) :=
  acts_rep (γ := rat (mirror ℓ)) ⟨_, by constructor <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [mirror], rfl⟩ (by ext; simp [mirror_smul, coe_J_smul])
    (exists_conj_real _) fun z => by rw [mirror_smul, J_J]

end Maass.Automorphic.Lift
