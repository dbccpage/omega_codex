import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.SenFinitenessStatements
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TateTheorem
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.BreuilKisinCrystallineLattices
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SwissCheeseGaussNorms
section

open scoped Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PhiModuleTheory.X.SenTraceBound
open PadicHodge PhiModuleTheory.X.CongruenceKernelIndex PhiModuleTheory.X.CongruenceQuotientCharacter PhiModuleTheory.X.DualCharacterExistence PhiModuleTheory.X.HomArithmeticBounds PhiModuleTheory.X.ConductorGrowthStep PhiModuleTheory.X.KernelConductorSum
noncomputable section

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {H : Subgroup (Γ p)} {R : Γ p → Matrix ι ι ℤ_[p]}
variable {e : Subgroup (Γ p) → ℕ} {a : ∀ G : Subgroup (Γ p), (G →* ℂˣ) → ℕ}

def uq (u : ℤ_[p]) : Qp p := algebraMap ℚ_[p] (Qp p) (u : ℚ_[p])

theorem galois_apply_uq (g : Γ p) (u : ℤ_[p]) : g (uq u) = uq u := g.commutes _

theorem norm_uq_of_isUnit {u : ℤ_[p]} (hu : IsUnit u) : ‖uq u‖ = 1 := by
  have h1 : ‖u‖ = 1 := PadicInt.isUnit_iff.1 hu
  rw [uq]
  have := PadicAlgCl.norm_extends p (u : ℚ_[p])
  rw [PadicInt.norm_def] at h1
  exact this.trans h1

theorem norm_p_algebraicClosure : ‖(p : Qp p)‖ = (p : ℝ)⁻¹ := by
  have : (p : Qp p) = algebraMap ℚ_[p] (Qp p) (p : ℚ_[p]) := (map_natCast _ p).symm
  rw [this]
  exact (PadicAlgCl.norm_extends p (p : ℚ_[p])).trans Padic.norm_p

theorem norm_p_algebraicClosure_lt_one : ‖(p : Qp p)‖ < 1 := by
  rw [norm_p_algebraicClosure]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem galois_apply_natCast (g : Γ p) (n : ℕ) : g (n : Qp p) = n := map_natCast g n

theorem psi_all (h : IsIntegralRepCongruentOne H R) {T m N : ℕ} {L : Matrix ι ι ℤ_[p]} {ht : m + N ≤ 2 * m} (g : inertiaCongruenceFiltration h T m) :
    psi h T m (m + N) L ht g ^ p ^ N = 1 := by
  obtain ⟨A, hA⟩ := Dv_sub_one_of_mem_gG h g.2
  rw [psi_apply, hA, matrixLinearForm_smul, addChar_add_level_prime_pow_mul, kap_ppow]

theorem tr_fin (h : IsIntegralRepCongruentOne H R) (ra : IsRam e a) {T m N c : ℕ} (hN : 1 ≤ N) (hNm : N ≤ m) (hT : m + N ≤ T)
    {L : Matrix ι ι ℤ_[p]} (s : inertiaCongruenceFiltration h T m) {u : ℤ_[p]} (hu : IsUnit u) (hs : lf L (R s.1 - 1) = (p : ℤ_[p]) ^ m * u)
    {b : ℕ} (hb : a _ (psi h T m (m + N) L (by omega)) = b + 1) (y z : Qp p)
    (hy : ∀ g ∈ characterKernelSubgroup (psi h T m (m + N) L (by omega)), g y = y) (hz : ‖z‖ ≤ 1)
    (he : s.1 y - y = (p : Qp p) ^ c * uq u + (p : Qp p) ^ N * z) :
    (b + 1) / 2 ≤ c * e (inertiaCongruenceFiltration h T m) := by
  have hp := (Fact.out : p.Prime)
  set ψ := psi h T m (m + N) L (by omega) with hψ
  have hmT : m ≤ T := by omega
  have hn : 0 < p ^ N := pow_pos hp.pos N
  have hn1 : 1 < p ^ N := Nat.one_lt_pow (by omega) hp.one_lt
  have hall : ∀ g, ψ g ^ p ^ N = 1 := psi_all h
  have hval : ψ s = kap N u := by
    rw [hψ, psi_apply, hs, addChar_add_level_prime_pow_mul]
  have hzp : IsPrimitiveRoot (ψ s) (p ^ N) := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [hval]; exact kap_prim M hu
  have hdual := dual_cyc hn hzp hall
  have hK : OpK ψ := isOpen_ker_psi h hmT hT
  have hG := isOpen_gG h (T := T) (j := m) hmT
  have h1 : CongruenceKernelSubgroup₂ h T ≤ characterKernelSubgroup ψ := fun g hg =>
    (mem_characterKernelSubgroup (ψ := ψ) ⟨g, congruenceKernelSubgroup_le_filtration h hmT hg⟩).2 (psi_triv h _ (hg.2.mono hT))
  have htot : IsTotallyRamifiedOpenSubgroup (characterKernelSubgroup ψ) (inertiaCongruenceFiltration h T m) := isTotallyRamifiedOpenSubgroup_of_le_of_le h hmT h1 characterKernelSubgroup_le
  have hpn : ((p : Qp p) ^ N) ≠ 0 := pow_ne_zero _ (by
    exact_mod_cast hp.ne_zero)
  have hzfix : ∀ g ∈ characterKernelSubgroup ψ, g z = z := fun g hg => by
    have hgG : g ∈ inertiaCongruenceFiltration h T m := characterKernelSubgroup_le hg
    have h2 : ψ ⟨g, hgG⟩ = 1 := (mem_characterKernelSubgroup _).1 hg
    have h3 : ψ (s⁻¹ * ⟨g, hgG⟩ * s) = 1 := by
      rw [map_mul, map_mul, h2, mul_one, map_inv, inv_mul_cancel]
    have h4 := hy _ ((mem_characterKernelSubgroup _).2 h3)
    have h5 : g (s.1 y) = s.1 y := by
      have : s.1 ((s⁻¹ * ⟨g, hgG⟩ * s : inertiaCongruenceFiltration h T m).1 y) = g (s.1 y) := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, AlgEquiv.mul_apply]
        rw [← AlgEquiv.mul_apply s.1 (s.1⁻¹), mul_inv_cancel]; rfl
      rw [← this, h4]
    have h6 := congrArg g he
    rw [map_sub, h5, hy g hg, map_add, map_mul, map_mul, map_pow, map_pow, galois_apply_natCast, galois_apply_uq, he] at h6
    exact (mul_left_cancel₀ hpn (add_left_cancel h6)).symm
  have htr := ra.tr (characterKernelSubgroup ψ) (inertiaCongruenceFiltration h T m) (CharacterPowerFinset ψ (p ^ N)) (elementPowerFinset s (p ^ N)) z ((b + 1) / 2) htot hdual
    (fun g hg => mem_of_mem_elementPowerFinset hg) (existsUnique_mem_trv_inv_mul_mem_kerG hn hzp hall) hzfix hz ?_
  · rw [sum_elementPowerFinset hzp] at htr
    have hstep : ∀ k, ((s ^ k : inertiaCongruenceFiltration h T m) : Γ p) z * (p : Qp p) ^ N =
        ((s ^ (k + 1) : inertiaCongruenceFiltration h T m) : Γ p) y - ((s ^ k : inertiaCongruenceFiltration h T m) : Γ p) y - (p : Qp p) ^ c * uq u := fun k => by
      have h2 := congrArg ((s ^ k : inertiaCongruenceFiltration h T m) : Γ p) he
      rw [map_sub, map_add, map_mul, map_mul, map_pow, map_pow, galois_apply_natCast, galois_apply_uq] at h2
      have h3 : ((s ^ (k + 1) : inertiaCongruenceFiltration h T m) : Γ p) y = ((s ^ k : inertiaCongruenceFiltration h T m) : Γ p) (s.1 y) := by
        rw [pow_succ, Subgroup.coe_mul, AlgEquiv.mul_apply]
      rw [h3, h2]; ring
    have hsum : (∑ k ∈ Finset.range (p ^ N), ((s ^ k : inertiaCongruenceFiltration h T m) : Γ p) z) * (p : Qp p) ^ N =
        -((p ^ N : ℕ) * ((p : Qp p) ^ c * uq u)) := by
      rw [Finset.sum_mul, Finset.sum_congr rfl fun k _ => hstep k, Finset.sum_sub_distrib,
        Finset.sum_range_sub (fun k => ((s ^ k : inertiaCongruenceFiltration h T m) : Γ p) y)]
      have h2 : ((s ^ (p ^ N) : inertiaCongruenceFiltration h T m) : Γ p) y = y :=
        hy _ ((mem_characterKernelSubgroup _).2 (by rw [map_pow, hzp.pow_eq_one]))
      rw [h2]
      simp
    have hF : ∑ k ∈ Finset.range (p ^ N), ((s ^ k : inertiaCongruenceFiltration h T m) : Γ p) z = -((p : Qp p) ^ c * uq u) := by
      refine mul_right_cancel₀ hpn ?_
      rw [hsum]; push_cast; ring
    rw [hF, norm_neg, norm_mul, norm_pow, norm_uq_of_isUnit hu, mul_one, ← pow_mul] at htr
    exact (pow_le_pow_iff_right_of_lt_one₀ (norm_pos_iff.2 (by exact_mod_cast hp.ne_zero)) norm_p_algebraicClosure_lt_one).1 htr
  · rw [rel_cyc hn hzp hall, sum_Xc_eq_sum_range hzp]
    have h2 := sum_low ra hG hK hn1 hall
    rw [hb] at h2
    have h3 := tot_two (p := p) hN
    have h4 : 2 * ((b + 1) / 2) ≤ b + 1 := Nat.mul_div_le _ _
    have h5 : 2 * ((b + 1) / 2 * p ^ N) ≤ 2 * ((p ^ N).totient * (b + 1)) := by
      calc 2 * ((b + 1) / 2 * p ^ N) = (2 * ((b + 1) / 2)) * p ^ N := by ring
        _ ≤ (b + 1) * (2 * (p ^ N).totient) := Nat.mul_le_mul h4 h3
        _ = _ := by ring
    omega

end
end PhiModuleTheory.X.SenTraceBound
end
section

open scoped Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PhiModuleTheory.X.MatrixNormBound
open PadicHodge PhiModuleTheory.X.CongruenceKernelIndex PhiModuleTheory.X.CongruenceQuotientCharacter PhiModuleTheory.X.SenTraceBound
noncomputable section

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def Bd (r : ℝ) (M : Matrix ι ι ℂ_[p]) : Prop := ∀ a b, ‖M a b‖ ≤ r

theorem Bd.mul {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) {A B : Matrix ι ι ℂ_[p]} (a : Bd r A) (b : Bd s B) :
    Bd (r * s) (A * B) := fun x y => by
  rw [Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun c _ => by
    rw [norm_mul]; exact mul_le_mul (a x c) (b c y) (norm_nonneg _) hr
theorem Bd.add {r : ℝ} {A B : Matrix ι ι ℂ_[p]} (a : Bd r A) (b : Bd r B) : Bd r (A + B) := fun x y =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (a x y) (b x y))
theorem Bd.sub {r : ℝ} {A B : Matrix ι ι ℂ_[p]} (a : Bd r A) (b : Bd r B) : Bd r (A - B) := fun x y => by
  rw [Matrix.sub_apply, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (a x y) (by rw [norm_neg]; exact b x y))
theorem Bd.mono {r s : ℝ} (h : r ≤ s) {A : Matrix ι ι ℂ_[p]} (a : Bd r A) : Bd s A := fun x y => (a x y).trans h
theorem bd_one : Bd 1 (1 : Matrix ι ι ℂ_[p]) := fun x y => by
  rw [Matrix.one_apply]
  split_ifs <;> simp
theorem Bd.map {r : ℝ} {A : Matrix ι ι ℂ_[p]} (a : Bd r A) (g : Γ p) : Bd r (A.map (σC g)) := fun x y => by
  simpa [norm_σC] using a x y

theorem inv_bd {A B : Matrix ι ι ℂ_[p]} {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (hA : Bd r (A - 1)) (hB : B * A = 1) :
    Bd 1 B := by
  intro a b
  obtain ⟨⟨a0, b0⟩, -, hm⟩ := Finset.exists_max_image Finset.univ (fun x : ι × ι => ‖B x.1 x.2‖)
    ⟨(a, b), Finset.mem_univ _⟩
  have hM : Bd ‖B a0 b0‖ B := fun x y => hm (x, y) (Finset.mem_univ _)
  have e : B = 1 - B * (A - 1) := by rw [mul_sub, hB]; simp
  have h2 : ‖B a0 b0‖ ≤ max 1 (‖B a0 b0‖ * r) := by
    have h3 : Bd (max 1 (‖B a0 b0‖ * r)) (1 - B * (A - 1)) :=
      (bd_one.mono (le_max_left _ _)).sub (((hM.mul (norm_nonneg _) h0 hA)).mono (le_max_right _ _))
    have := h3 a0 b0
    rwa [← e] at this
  refine (hm (a, b) (Finset.mem_univ _)).trans ?_
  rcases le_max_iff.1 h2 with h | h
  · exact h
  · nlinarith [norm_nonneg (B a0 b0)]

theorem ex_inv {A : Matrix ι ι ℂ_[p]} {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (hA : Bd r (A - 1)) :
    ∃ B : Matrix ι ι ℂ_[p], B * A = 1 ∧ A * B = 1 ∧ Bd 1 B := by
  have hdet : A.det ≠ 0 := fun hd => by
    obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
    obtain ⟨c, hc⟩ : ∃ c, v c ≠ 0 := by
      by_contra k
      exact hv (funext fun c => by_contra fun k2 => k ⟨c, k2⟩)
    obtain ⟨a0, -, hm⟩ := Finset.exists_max_image Finset.univ (fun x => ‖v x‖) ⟨c, Finset.mem_univ _⟩
    have hpos : 0 < ‖v a0‖ := (norm_pos_iff.2 hc).trans_le (hm c (Finset.mem_univ _))
    have e : v a0 = -((A - 1) *ᵥ v) a0 := by
      rw [Matrix.sub_mulVec, hz, Matrix.one_mulVec]; simp
    have h2 : ‖((A - 1) *ᵥ v) a0‖ ≤ r * ‖v a0‖ := by
      simp only [Matrix.mulVec, dotProduct]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x _ => by
        rw [norm_mul]
        exact mul_le_mul (hA a0 x) (hm x (Finset.mem_univ _)) (norm_nonneg _) h0
    have h3 : ‖v a0‖ ≤ r * ‖v a0‖ := by
      conv_lhs => rw [e]
      rw [norm_neg]; exact h2
    nlinarith
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hdet
  have hB := Matrix.nonsing_inv_mul A hu
  exact ⟨A⁻¹, hB, Matrix.mul_nonsing_inv A hu, inv_bd h0 h1 hA hB⟩

theorem nu_pos : 0 < ‖(p : ℂ_[p])‖ := norm_pos_iff.2 p_ne_zero

theorem nu_eq : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have : (p : ℂ_[p]) = (((p : Qp p)) : ℂ_[p]) := by simp
  rw [this, PadicComplex.norm_extends, norm_p_algebraicClosure]

def tc : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom

theorem norm_tc_padicInt (x : ℤ_[p]) : ‖tc x‖ = ‖x‖ := by
  rw [PadicInt.norm_def]
  exact PadicComplex.norm_extends' p (x : ℚ_[p])
theorem galois_fixes_tc_padicInt (g : Γ p) (x : ℤ_[p]) : σC g (tc x) = tc x := (σCa g).commutes _
theorem tc_eq_coe_uq (x : ℤ_[p]) : tc x = ((uq x : Qp p) : ℂ_[p]) := rfl

theorem normBound_of_pow_dvd {k : ℕ} {x : Matrix ι ι ℤ_[p]} (h : MatrixDivisibleByPrimePow k x) : Bd (‖(p : ℂ_[p])‖ ^ k) (tc.mapMatrix x) := by
  obtain ⟨A, rfl⟩ := h
  intro a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, map_natCast, norm_mul, norm_pow]
  have : ‖tc (A a b)‖ ≤ 1 := by rw [norm_tc_padicInt]; exact PadicInt.norm_le_one _
  exact mul_le_of_le_one_right (by positivity) this

theorem pow_dvd_of_normBound {k : ℕ} {x : Matrix ι ι ℤ_[p]} (h : Bd (‖(p : ℂ_[p])‖ ^ k) (tc.mapMatrix x)) : MatrixDivisibleByPrimePow k x := by
  have : ∀ a b, ∃ c, x a b = (p : ℤ_[p]) ^ k * c := fun a b => by
    have h1 := h a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, norm_tc_padicInt, nu_eq] at h1
    have h2 := (PadicInt.norm_le_pow_iff_mem_span_pow (x a b) k).1 (by
      rw [zpow_neg, zpow_natCast, ← inv_pow]; exact h1)
    exact Ideal.mem_span_singleton'.1 h2 |>.imp fun c hc => by rw [← hc, mul_comm]
  choose c hc using this
  exact ⟨Matrix.of c, by ext a b; simpa using hc a b⟩

end
end PhiModuleTheory.X.MatrixNormBound
end
section

open scoped Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PhiModuleTheory.X.AxSenStep
open PadicHodge PhiModuleTheory.X.CongruenceKernelIndex PhiModuleTheory.X.CongruenceQuotientCharacter PhiModuleTheory.X.SenTraceBound PhiModuleTheory.X.MatrixNormBound
noncomputable section

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {H : Subgroup (Γ p)} {R : Γ p → Matrix ι ι ℤ_[p]}

theorem hpow (k : ℕ) : (p : ℝ) ^ p * ‖(p : ℂ_[p])‖ ^ (k + p) = ‖(p : ℂ_[p])‖ ^ k := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [nu_eq, pow_add, mul_comm (((p : ℝ)⁻¹) ^ k), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hp, one_pow, one_mul]

theorem ex_E {P : Matrix ι ι ℂ_[p]} (hP1 : Bd (‖(p : ℂ_[p])‖ ^ 2) (P - 1))
    (hP : ∀ g ∈ H, P.map (σC g) = P * tc.mapMatrix (R g)) {G : Subgroup (Γ p)} (hGH : G ≤ H) {k : ℕ}
    (hk : 2 ≤ k) (hGm : ∀ g ∈ G, MatrixDivisibleByPrimePow (k + p) (R g - 1)) :
    ∃ E : Matrix ι ι ℂ_[p], Bd (‖(p : ℂ_[p])‖ ^ k) E ∧ ∀ g ∈ G,
      E.map (σC g) - E = tc.mapMatrix (R g - 1) + E * tc.mapMatrix (R g - 1) := by
  have hν := norm_p_lt (p := p)
  have h0 := nu_pos (p := p)
  have hν2 : ‖(p : ℂ_[p])‖ ^ 2 < 1 := pow_lt_one₀ h0.le hν (by norm_num)
  have hPb : Bd 1 P := by
    have : P = (P - 1) + 1 := by abel
    rw [this]; exact (hP1.mono hν2.le).add bd_one
  have hdiff : ∀ g ∈ G, ∀ a b, ‖σC g (P a b) - P a b‖ ≤ ‖(p : ℂ_[p])‖ ^ (k + p) := fun g hg a b => by
    have e : P.map (σC g) - P = P * tc.mapMatrix (R g - 1) := by
      rw [hP g (hGH hg), map_sub, map_one, mul_sub, mul_one]
    have := (hPb.mul zero_le_one (by positivity) (normBound_of_pow_dvd (hGm g hg))) a b
    rw [← e, one_mul] at this
    simpa using this
  have hax : ∀ a b, ∃ q : Qp p, (∀ g ∈ G, g q = q) ∧ ‖P a b - q‖ ≤ (p : ℝ) ^ p * ‖(p : ℂ_[p])‖ ^ (k + p) :=
    fun a b => axC G _ _ (pow_pos h0 _) fun g hg => hdiff g hg a b
  choose q hq1 hq2 using hax
  let Pm : Matrix ι ι ℂ_[p] := Matrix.of fun a b => ((q a b : Qp p) : ℂ_[p])
  have hPm : Bd (‖(p : ℂ_[p])‖ ^ k) (P - Pm) := fun a b => by
    have := hq2 a b
    rwa [hpow] at this
  have hfix : ∀ g ∈ G, Pm.map (σC g) = Pm := fun g hg => by
    ext a b
    simp only [Matrix.map_apply, Pm, Matrix.of_apply, σC_coe, hq1 a b g hg]
  have hkk : ‖(p : ℂ_[p])‖ ^ k ≤ ‖(p : ℂ_[p])‖ ^ 2 := pow_le_pow_of_le_one h0.le hν.le hk
  have hPm1 : Bd (‖(p : ℂ_[p])‖ ^ 2) (Pm - 1) := by
    have : Pm - 1 = (P - 1) - (P - Pm) := by abel
    rw [this]; exact hP1.sub (hPm.mono hkk)
  obtain ⟨Qm, h1, h2, h3⟩ := ex_inv (by positivity) hν2 hPm1
  have hQfix : ∀ g ∈ G, Qm.map (σC g) = Qm := fun g hg => by
    have e : Qm.map (σC g) * Pm = 1 := by
      have := congrArg (σC g).mapMatrix h1
      rw [map_mul, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hfix g hg] at this
      exact this
    calc Qm.map (σC g) = Qm.map (σC g) * (Pm * Qm) := by rw [h2, mul_one]
      _ = Qm := by rw [← mul_assoc, e, one_mul]
  refine ⟨Qm * P - 1, ?_, fun g hg => ?_⟩
  · have e : Qm * P - 1 = Qm * (P - Pm) := by rw [mul_sub, h1]
    rw [e]
    simpa using h3.mul zero_le_one (by positivity) hPm
  · have e : (Qm * P - 1).map (σC g) = Qm * (P * tc.mapMatrix (R g)) - 1 := by
      rw [← RingHom.mapMatrix_apply, map_sub, map_mul, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
        hQfix g hg, hP g (hGH hg)]
    have e2 : tc.mapMatrix (R g) = 1 + tc.mapMatrix (R g - 1) := by
      rw [map_sub, map_one]; abel
    rw [e, e2]
    noncomm_ring

def lC (L : Matrix ι ι ℤ_[p]) (M : Matrix ι ι ℂ_[p]) : ℂ_[p] := ∑ a, ∑ b, tc (L a b) * M a b

theorem padicComplexLinearForm_add (L : Matrix ι ι ℤ_[p]) (A B : Matrix ι ι ℂ_[p]) : lC L (A + B) = lC L A + lC L B := by
  simp [lC, mul_add, Finset.sum_add_distrib]
theorem padicComplexLinearForm_map_galois (L : Matrix ι ι ℤ_[p]) (A : Matrix ι ι ℂ_[p]) (g : Γ p) :
    lC L (A.map (σC g)) = σC g (lC L A) := by
  simp [lC, map_sum, galois_fixes_tc_padicInt]
theorem padicComplexLinearForm_mapMatrix (L x : Matrix ι ι ℤ_[p]) : lC L (tc.mapMatrix x) = tc (lf L x) := by
  simp [lC, lf, map_sum]
theorem norm_padicComplexLinearForm_le (L : Matrix ι ι ℤ_[p]) {A : Matrix ι ι ℂ_[p]} {r : ℝ} (hr : 0 ≤ r) (h : Bd r A) : ‖lC L A‖ ≤ r := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun a _ => ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun b _ => ?_
  rw [norm_mul, norm_tc_padicInt]
  exact (mul_le_mul (PadicInt.norm_le_one _) (h a b) (norm_nonneg _) zero_le_one).trans (by simp)

theorem ax_step {P : Matrix ι ι ℂ_[p]} (hP1 : Bd (‖(p : ℂ_[p])‖ ^ 2) (P - 1))
    (hP : ∀ g ∈ H, P.map (σC g) = P * tc.mapMatrix (R g)) {G G' : Subgroup (Γ p)} (hGH : G ≤ H) (hG : G' ≤ G)
    {k N : ℕ} (hk : 2 ≤ k) (hNk : N ≤ k) (hGm : ∀ g ∈ G, MatrixDivisibleByPrimePow (k + p) (R g - 1)) {L : Matrix ι ι ℤ_[p]}
    (hG' : ∀ g ∈ G', (p : ℤ_[p]) ^ (k + p + N) ∣ lf L (R g - 1)) {s : Γ p} (hs : s ∈ G) {u : ℤ_[p]}
    (hsu : lf L (R s - 1) = (p : ℤ_[p]) ^ (k + p) * u) :
    ∃ y z : Qp p, (∀ g ∈ G', g y = y) ∧ ‖z‖ ≤ 1 ∧ s y - y = (p : Qp p) ^ p * uq u + (p : Qp p) ^ N * z := by
  have hν := norm_p_lt (p := p)
  have h0 := nu_pos (p := p)
  have hpC : (p : ℂ_[p]) ≠ 0 := p_ne_zero
  obtain ⟨E, hE, hEg⟩ := ex_E hP1 hP hGH hk hGm
  set c0 : ℂ_[p] := ((p : ℂ_[p]) ^ k)⁻¹ with hc0
  have hcn : ‖c0‖ = (‖(p : ℂ_[p])‖ ^ k)⁻¹ := by rw [hc0, norm_inv, norm_pow]
  have hcf : ∀ g : Γ p, σC g c0 = c0 := fun g => by
    rw [hc0, map_inv₀, map_pow, map_natCast]
  set y : ℂ_[p] := c0 * lC L E with hy
  have hrel : ∀ g ∈ G, σC g y - y = c0 * tc (lf L (R g - 1)) + c0 * lC L (E * tc.mapMatrix (R g - 1)) := fun g hg => by
    have e := hEg g hg
    have e1 : E.map (σC g) = E + (tc.mapMatrix (R g - 1) + E * tc.mapMatrix (R g - 1)) := by
      rw [← e]; abel
    have e2 := congrArg (lC L) e1
    rw [padicComplexLinearForm_map_galois, padicComplexLinearForm_add, padicComplexLinearForm_add, padicComplexLinearForm_mapMatrix] at e2
    rw [hy, map_mul, hcf, e2]; ring
  have hsmall : ∀ g ∈ G, ‖c0 * lC L (E * tc.mapMatrix (R g - 1))‖ ≤ ‖(p : ℂ_[p])‖ ^ (k + p) := fun g hg => by
    have h1 := norm_padicComplexLinearForm_le L (by positivity) (hE.mul (by positivity) (by positivity) (normBound_of_pow_dvd (hGm g hg)))
    rw [norm_mul, hcn]
    calc _ ≤ (‖(p : ℂ_[p])‖ ^ k)⁻¹ * (‖(p : ℂ_[p])‖ ^ k * ‖(p : ℂ_[p])‖ ^ (k + p)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by field_simp
  have hle : ‖(p : ℂ_[p])‖ ^ (k + p) ≤ ‖(p : ℂ_[p])‖ ^ (N + p) :=
    pow_le_pow_of_le_one h0.le hν.le (by omega)
  have hvar : ∀ g ∈ G', ‖σC g y - y‖ ≤ ‖(p : ℂ_[p])‖ ^ (N + p) := fun g hg => by
    rw [hrel g (hG hg)]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((hsmall g (hG hg)).trans hle))
    obtain ⟨t, ht⟩ := hG' g hg
    have e : c0 * tc (lf L (R g - 1)) = (p : ℂ_[p]) ^ (N + p) * tc t := by
      rw [ht, map_mul, map_pow, map_natCast, hc0, show k + p + N = k + (N + p) by omega, pow_add]
      field_simp
    rw [e, norm_mul, norm_pow, norm_tc_padicInt]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
  obtain ⟨y', hy1, hy2⟩ := axC G' y _ (pow_pos h0 _) hvar
  rw [hpow] at hy2
  have hsv : σC s y - y = (p : ℂ_[p]) ^ p * tc u + c0 * lC L (E * tc.mapMatrix (R s - 1)) := by
    rw [hrel s hs, hsu, map_mul, map_pow, map_natCast, hc0, pow_add]
    field_simp
  have hpq : ((p : Qp p)) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨y', (s y' - y' - (p : Qp p) ^ p * uq u) / (p : Qp p) ^ N, hy1, ?_, ?_⟩
  · have hnum : ‖((s y' - y' - (p : Qp p) ^ p * uq u : Qp p) : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ N := by
      have e : ((s y' - y' - (p : Qp p) ^ p * uq u : Qp p) : ℂ_[p]) =
          (-σC s (y - y') + (y - y')) + c0 * lC L (E * tc.mapMatrix (R s - 1)) := by
        have e1 : ((s y' - y' - (p : Qp p) ^ p * uq u : Qp p) : ℂ_[p]) =
            σC s (y' : ℂ_[p]) - (y' : ℂ_[p]) - (p : ℂ_[p]) ^ p * tc u := by
          have hc : (((p : Qp p) ^ p : Qp p) : ℂ_[p]) = (p : ℂ_[p]) ^ p := by
            have := map_pow (UniformSpace.Completion.coeRingHom (α := Qp p)) (p : Qp p) p
            rw [map_natCast] at this; exact this
          rw [σC_coe, tc_eq_coe_uq]; push_cast; rw [hc]
        rw [e1, map_sub]
        linear_combination hsv
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hy2)
        rw [norm_neg, norm_σC]; exact hy2
      · exact (hsmall s hs).trans (pow_le_pow_of_le_one h0.le hν.le (by omega))
    rw [PadicComplex.norm_extends] at hnum
    have hnq : ‖(p : Qp p)‖ = ‖(p : ℂ_[p])‖ := by rw [norm_p_algebraicClosure, nu_eq]
    rw [norm_div, norm_pow, hnq, div_le_one (pow_pos h0 _)]
    exact hnum
  · field_simp
    ring

end
end PhiModuleTheory.X.AxSenStep
end
section

open scoped Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PhiModuleTheory.X.SenTrivialCase
open PadicHodge PhiModuleTheory.X.CongruenceKernelIndex PhiModuleTheory.X.CongruenceQuotientCharacter PhiModuleTheory.X.ConductorGrowthStep PhiModuleTheory.X.KernelConductorSum PhiModuleTheory.X.SenTraceBound PhiModuleTheory.X.MatrixNormBound PhiModuleTheory.X.AxSenStep
noncomputable section

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {H : Subgroup (Γ p)} {R : Γ p → Matrix ι ι ℤ_[p]}
variable {e : Subgroup (Γ p) → ℕ} {a : ∀ G : Subgroup (Γ p), (G →* ℂˣ) → ℕ}

theorem matrix_eq_zero_of_forall_pow_dvd {x : Matrix ι ι ℤ_[p]} (h : ∀ j, MatrixDivisibleByPrimePow j x) : x = 0 := by
  ext a b
  have h1 : ∀ j : ℕ, ‖x a b‖ ≤ ((p : ℝ)⁻¹) ^ j := fun j => by
    obtain ⟨A, hA⟩ := h j
    rw [hA, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow, PadicInt.norm_p]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
  have h2 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have := ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h2) h1
  exact norm_le_zero_iff.1 this

theorem trivial_case (h : IsIntegralRepCongruentOne H R) {m0 : ℕ} (hV : ∀ j, m0 ≤ j → InertiaImageGradedPiece R H j = InertiaImageGradedPiece R H m0)
    (hD : ¬ 2 ≤ Nat.card (InertiaImageGradedPiece R H m0)) {g : Γ p} (hg : g ∈ CongruenceKernelSubgroup₂ h m0) (hi : Deg g 0 0) : R g = 1 := by
  have hs : (InertiaImageGradedPiece R H m0).Subsingleton := by
    have : Subsingleton (InertiaImageGradedPiece R H m0) := (Finite.card_le_one_iff_subsingleton).1 (by omega)
    exact Set.subsingleton_coe _ |>.1 this
  have h0 : (0 : Matrix ι ι (ZMod p)) ∈ InertiaImageGradedPiece R H m0 :=
    ⟨1, H.one_mem, (InertiaSubgroupOfResidueAction p).one_mem, 0, by simp [h.one], by ext a b; simp [CongruenceKernelIndex.red]⟩
  have hj : ∀ j, m0 ≤ j → MatrixDivisibleByPrimePow j (R g - 1) := fun j hj => by
    induction j, hj using Nat.le_induction with
    | base => exact hg.2
    | succ j hj ih =>
      obtain ⟨A, hA⟩ := ih
      have h1 : red A ∈ InertiaImageGradedPiece R H m0 := by
        rw [← hV j hj]
        exact ⟨g, hg.1, hi, A, hA, rfl⟩
      obtain ⟨B, hB⟩ := red_zero (hs h1 h0)
      exact ⟨B, by rw [hA, hB, smul_smul, pow_succ]; simp [pow_succ]⟩
  have := matrix_eq_zero_of_forall_pow_dvd fun j => (hj (max j m0) (le_max_right _ _)).mono (le_max_left j m0)
  exact sub_eq_zero.1 this

theorem grp (h : IsIntegralRepCongruentOne H R) (ra : IsRam e a) {P : Matrix ι ι ℂ_[p]} (hP1 : Bd (‖(p : ℂ_[p])‖ ^ 2) (P - 1))
    (hP : ∀ g ∈ H, P.map (σC g) = P * tc.mapMatrix (R g)) :
    ∃ H' ≤ H, IsOpen (H' : Set (Γ p)) ∧ ∀ g ∈ H', Deg g 0 0 → R g = 1 := by
  obtain ⟨m0, hm0, hV⟩ := Vs_eventually_constant h
  by_cases hD : 2 ≤ Nat.card (InertiaImageGradedPiece R H m0)
  swap
  · exact ⟨CongruenceKernelSubgroup₂ h m0, fun g hg => hg.1, isOpen_Hk h m0, fun g hg hi => trivial_case h hV hD hg hi⟩
  exfalso
  have hp := (Fact.out : p.Prime)
  set e0 := e (CongruenceKernelSubgroup₂ h m0) with he0
  have hE0 : 0 < e0 := ra.pos _ (isOpen_Hk h m0)
  set N := 2 * p * e0 + 1 with hN
  set k := m0 + N + 2 with hk
  set T := k + p + N with hT
  have hee : e (inertiaCongruenceFiltration h T m0) = e0 := by
    refine ra.ine _ _ (isOpen_gG h (by omega)) (isOpen_Hk h m0) fun g hg => ?_
    refine ⟨fun k => ⟨k.2.1, k.2.2⟩, fun k => ⟨⟨k.1, g, k.1, hg, ?_⟩, k⟩⟩
    rw [sub_self]; exact MatrixDivisibleByPrimePow.zero T
  obtain ⟨L, s, u, b, hu, hs, hb, hle⟩ := big h ra (T := T) (m := k + p) (N := N) hm0 hV hD (by omega) (by omega) (by omega) (by omega)
  rw [hee] at hle
  obtain ⟨y, z, hy, hz, hyz⟩ := ax_step (G := inertiaCongruenceFiltration h T (k + p))
    (G' := characterKernelSubgroup (psi h T (k + p) (k + p + N) L (by omega))) (k := k) (N := N) hP1 hP (fun g hg => mem_of_mem_gG h hg) characterKernelSubgroup_le
    (by omega) (by omega) (fun g hg => Dv_sub_one_of_mem_gG h hg)
    (fun g hg => by
      have h1 := (mem_characterKernelSubgroup (ψ := psi h T (k + p) (k + p + N) L (by omega)) ⟨g, characterKernelSubgroup_le hg⟩).1 hg
      rw [psi_apply, kap_one_iff] at h1
      exact h1) s.2 hs
  have h2 := tr_fin h ra (c := p) (by omega) (by omega) (by omega) s hu hs hb y z hy hz hyz
  have hem : 0 < e (inertiaCongruenceFiltration h T (k + p)) := ra.pos _ (isOpen_gG h (by omega))
  have h3 : b ≤ 2 * (p * e (inertiaCongruenceFiltration h T (k + p))) := by omega
  have h4 : N * e (inertiaCongruenceFiltration h T (k + p)) ≤ (2 * p * e0) * e (inertiaCongruenceFiltration h T (k + p)) := by
    calc _ ≤ e0 * b := hle
      _ ≤ e0 * (2 * (p * e (inertiaCongruenceFiltration h T (k + p)))) := Nat.mul_le_mul_left _ h3
      _ = _ := by ring
  have h5 := Nat.le_of_mul_le_mul_right h4 hem
  omega

end
end PhiModuleTheory.X.SenTrivialCase
end
section

open scoped Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PhiModuleTheory.X.StableLatticeReduction
open PadicHodge PhiModuleTheory.X.CongruenceKernelIndex PhiModuleTheory.X.MatrixNormBound PhiModuleTheory.X.AxSenStep PhiModuleTheory.X.SenTrivialCase
noncomputable section

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem ex_near (x : ℂ_[p]) {r : ℝ} (hr : 0 < r) : ∃ q : Qp p, ‖x - q‖ ≤ r := by
  obtain ⟨a, ha⟩ := Metric.denseRange_iff.1 (UniformSpace.Completion.denseRange_coe (α := Qp p)) x r hr
  rw [dist_eq_norm] at ha
  exact ⟨a, ha.le⟩

theorem stab_all {α : Type} [Finite α] (f : α → Qp p) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, ∀ x, g (f x) = f x := by
  refine ⟨⨅ x, MulAction.stabilizer (Γ p) (f x), ?_, fun g hg x => ?_⟩
  · rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun x => stabilizer_isOpen_of_isIntegral (f x)
  · exact (Subgroup.mem_iInf.1 hg) x

def aM (x : Matrix ι ι ℚ_[p]) : Matrix ι ι ℂ_[p] := x.map (algebraMap ℚ_[p] ℂ_[p])

theorem aM_one : aM (1 : Matrix ι ι ℚ_[p]) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem aM_inj : Function.Injective (aM (p := p) (ι := ι)) := fun x y h => by
  ext a b
  exact (algebraMap ℚ_[p] ℂ_[p]).injective (congrFun (congrFun h a) b)
theorem aM_fix (x : Matrix ι ι ℚ_[p]) (g : Γ p) : (aM x).map (σC g) = aM x := by
  ext a b
  exact (σCa g).commutes _
theorem mapMatrix_toPadicComplex_injective : Function.Injective ((tc (p := p)).mapMatrix : Matrix ι ι ℤ_[p] →+* Matrix ι ι ℂ_[p]) := fun x y h => by
  ext a b
  have h1 := congrFun (congrFun h a) b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at h1
  have h2 : ‖tc (x a b - y a b)‖ = 0 := by rw [map_sub, h1, sub_self, norm_zero]
  rw [norm_tc_padicInt, norm_eq_zero] at h2
  exact sub_eq_zero.1 h2

def tz (x : ℚ_[p]) : ℤ_[p] := open Classical in if h : ∃ y : ℤ_[p], (y : ℚ_[p]) = x then h.choose else 0

theorem coe_tz_of_norm_le_one {x : ℚ_[p]} (h : ‖x‖ ≤ 1) : ((tz x : ℤ_[p]) : ℚ_[p]) = x := by
  have k : ∃ y : ℤ_[p], (y : ℚ_[p]) = x := ⟨⟨x, h⟩, rfl⟩
  unfold tz; rw [dif_pos k]; exact k.choose_spec

def toZ (x : Matrix ι ι ℚ_[p]) : Matrix ι ι ℤ_[p] :=
  Matrix.of fun a b => tz (x a b)

theorem toZ_eq {x : Matrix ι ι ℚ_[p]} (h : Bd 1 (aM x)) : tc.mapMatrix (toZ x) = aM x := by
  ext a b
  have h1 : ‖x a b‖ ≤ 1 := by
    have := h a b
    rwa [aM, Matrix.map_apply, show ‖algebraMap ℚ_[p] ℂ_[p] (x a b)‖ = ‖x a b‖ from PadicComplex.norm_extends' p _] at this
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, toZ, Matrix.of_apply, aM]
  show algebraMap ℚ_[p] ℂ_[p] ((tz (x a b) : ℤ_[p]) : ℚ_[p]) = _
  rw [coe_tz_of_norm_le_one h1]

theorem mk_Sd {H : Subgroup (Γ p)} {ρ : Γ p → Matrix ι ι ℚ_[p]} {P : Matrix ι ι ℂ_[p]} (hH : IsOpen (H : Set (Γ p)))
    (hP1 : Bd (‖(p : ℂ_[p])‖ ^ 2) (P - 1)) (hP : ∀ g ∈ H, P.map (σC g) = P * aM (ρ g)) :
    IsIntegralRepCongruentOne H (fun g => toZ (ρ g)) ∧ ∀ g ∈ H, aM (ρ g) = tc.mapMatrix (toZ (ρ g)) := by
  have hν := norm_p_lt (p := p)
  have h0 := nu_pos (p := p)
  have hν2 : ‖(p : ℂ_[p])‖ ^ 2 < 1 := pow_lt_one₀ h0.le hν (by norm_num)
  obtain ⟨Q, hQ1, hQ2, hQ3⟩ := ex_inv (by positivity) hν2 hP1
  have hform : ∀ g ∈ H, aM (ρ g) = Q * P.map (σC g) := fun g hg => by
    rw [hP g hg, ← mul_assoc, hQ1, one_mul]
  have hdiff : ∀ g ∈ H, aM (ρ g) - 1 = Q * (P.map (σC g) - P) := fun g hg => by
    rw [mul_sub, hQ1, ← hform g hg]
  have hsub : ∀ g, P.map (σC g) - P = (P - 1).map (σC g) - (P - 1) := fun g => by
    have : (P - 1).map (σC g) = P.map (σC g) - 1 := by
      rw [← RingHom.mapMatrix_apply, map_sub, map_one, RingHom.mapMatrix_apply]
    rw [this]; abel
  have hbd : ∀ g ∈ H, Bd (‖(p : ℂ_[p])‖ ^ 2) (aM (ρ g) - 1) := fun g hg => by
    rw [hdiff g hg, hsub]
    simpa using hQ3.mul zero_le_one (by positivity) ((hP1.map g).sub hP1)
  have hb1 : ∀ g ∈ H, Bd 1 (aM (ρ g)) := fun g hg => by
    have : aM (ρ g) = (aM (ρ g) - 1) + 1 := by abel
    rw [this]; exact ((hbd g hg).mono hν2.le).add bd_one
  have hR : ∀ g ∈ H, aM (ρ g) = tc.mapMatrix (toZ (ρ g)) := fun g hg => (toZ_eq (hb1 g hg)).symm
  have hsubR : ∀ g ∈ H, tc.mapMatrix (toZ (ρ g) - 1) = aM (ρ g) - 1 := fun g hg => by
    rw [map_sub, map_one, hR g hg]
  refine ⟨⟨hH, ?_, ?_, ?_, ?_⟩, hR⟩
  · apply mapMatrix_toPadicComplex_injective
    rw [← hR 1 H.one_mem, map_one, hform 1 H.one_mem]
    have : P.map (σC 1) = P := by
      ext a b; exact σC_one _
    rw [this, hQ1]
  · intro x hx y hy
    apply mapMatrix_toPadicComplex_injective
    rw [map_mul, ← hR _ hx, ← hR _ hy, ← hR _ (H.mul_mem hx hy), hform _ (H.mul_mem hx hy), hform x hx]
    have : P.map (σC (x * y)) = P.map (σC x) * aM (ρ y) := by
      have e : P.map (σC (x * y)) = (P.map (σC y)).map (σC x) := by
        ext a b; exact σC_mul x y _
      rw [e, hP y hy, ← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, aM_fix]
    rw [this, mul_assoc]
  · intro g hg
    exact pow_dvd_of_normBound (by rw [hsubR g hg]; exact hbd g hg)
  · intro k
    have hex : ∀ x : ι × ι, ∃ q : Qp p, ‖P x.1 x.2 - q‖ ≤ ‖(p : ℂ_[p])‖ ^ k := fun x => ex_near _ (pow_pos h0 k)
    choose q hq using hex
    obtain ⟨U, hU, hfix⟩ := stab_all q
    refine ⟨U, hU, fun g hg hgU => pow_dvd_of_normBound ?_⟩
    rw [hsubR g hg, hdiff g hg]
    have hd : Bd (‖(p : ℂ_[p])‖ ^ k) (P.map (σC g) - P) := fun a b => by
      have e : (P.map (σC g) - P) a b = -σC g ((q (a, b) : ℂ_[p]) - P a b) + -(P a b - q (a, b)) := by
        simp only [Matrix.sub_apply, Matrix.map_apply, map_sub, σC_coe, hfix g hgU]
        ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_neg, norm_σC, ← norm_neg, neg_sub]; exact hq (a, b)
      · rw [norm_neg]; exact hq (a, b)
    simpa using hQ3.mul zero_le_one (by positivity) hd

end
end PhiModuleTheory.X.StableLatticeReduction

namespace PhiModuleTheory.X
open PadicHodge PhiModuleTheory.X.CongruenceKernelIndex PhiModuleTheory.X.MatrixNormBound PhiModuleTheory.X.SenTrivialCase PhiModuleTheory.X.StableLatticeReduction

theorem sen_of (p : ℕ) [Fact p.Prime] (h : RamificationDataExist p) : SenFinitenessTheorem p := by
  obtain ⟨e, a, ra⟩ := h
  intro ι _ _ H ρ P hH hP
  have h0 := nu_pos (p := p)
  have hν := norm_p_lt (p := p)
  set Pv : Matrix ι ι ℂ_[p] := P.val with hPv
  set Qv : Matrix ι ι ℂ_[p] := (P⁻¹ : GL ι ℂ_[p]).val with hQv
  have hQP : Qv * Pv = 1 := by
    rw [hQv, hPv, ← Units.val_mul, inv_mul_cancel]; rfl
  set S : ℝ := 1 + ∑ x : ι × ι, ‖Pv x.1 x.2‖ with hS
  have hS0 : 0 < S := by
    have : 0 ≤ ∑ x : ι × ι, ‖Pv x.1 x.2‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hPS : Bd S Pv := fun x y => by
    have := Finset.single_le_sum (f := fun x : ι × ι => ‖Pv x.1 x.2‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (x, y))
    simp only at this
    linarith
  have hr : 0 < ‖(p : ℂ_[p])‖ ^ 2 / S := by positivity
  have hex : ∀ x : ι × ι, ∃ q : Qp p, ‖Qv x.1 x.2 - q‖ ≤ ‖(p : ℂ_[p])‖ ^ 2 / S := fun x => ex_near _ hr
  choose q hq using hex
  obtain ⟨U, hU, hfix⟩ := stab_all q
  let P1 : Matrix ι ι ℂ_[p] := Matrix.of fun a b => ((q (a, b) : Qp p) : ℂ_[p])
  have hP1f : ∀ g ∈ U, P1.map (σC g) = P1 := fun g hg => by
    ext a b
    simp only [Matrix.map_apply, P1, Matrix.of_apply, σC_coe, hfix g hg]
  have hd : Bd (‖(p : ℂ_[p])‖ ^ 2 / S) (P1 - Qv) := fun a b => by
    have := hq (a, b)
    rw [← norm_neg, neg_sub] at this
    simpa [P1] using this
  have hP' : Bd (‖(p : ℂ_[p])‖ ^ 2) (P1 * Pv - 1) := by
    have e : P1 * Pv - 1 = (P1 - Qv) * Pv := by rw [sub_mul, hQP]
    rw [e]
    have := hd.mul hr.le hS0.le hPS
    rwa [div_mul_cancel₀ _ hS0.ne'] at this
  have hop : IsOpen ((H ⊓ U : Subgroup (Γ p)) : Set (Γ p)) := IsOpen.inter hH hU
  have hPg : ∀ g ∈ H ⊓ U, (P1 * Pv).map (σC g) = (P1 * Pv) * aM (ρ g) := fun g hg => by
    rw [← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hP1f g hg.2, hP g hg.1, mul_assoc]
    rfl
  obtain ⟨hSd, hR⟩ := mk_Sd hop hP' hPg
  obtain ⟨H', hle, hO, hH'⟩ := grp hSd ra hP' fun g hg => by rw [hPg g hg, hR g hg]
  refine ⟨H', hle.trans inf_le_left, hO, fun g hg hi => ?_⟩
  apply aM_inj
  rw [hR g (hle hg), hH' g hg hi, map_one, aM_one]
end PhiModuleTheory.X
end
section

open scoped TensorProduct Matrix Classical

namespace PhiModuleTheory.I
open PadicHodge
variable (p : ℕ) [Fact p.Prime]

def IsRootOfPrimeExtension (E : PadicCoeffField p) (e : ℕ) (ϖ : OE E) : Prop :=
  0 < e ∧ ϖ ^ e = (p : OE E) ∧ E = IntermediateField.adjoin ℚ_[p] {(ϖ : Qp p)} ∧
    Module.finrank ℚ_[p] E = e

variable {p} in
def Eig {E : PadicCoeffField p} (ϖ : OE E) (k : ℕ) (x : BmaxPlusWithCoefficients p (OE E)) : Prop :=
  (mφ p (OE E)).B x = rB p _ (aR p _ ϖ) ^ k * x

def LatticeModificationClassification : Prop := ∀ (n h : ℕ) (G G' : Matrix (Fin n) (Fin n) (BdRPlus p)),
  G * G' = aD p (xi p) ^ h • (1 : Matrix (Fin n) (Fin n) _) →
  ∃ (E : PadicCoeffField p) (e : ℕ) (ϖ : OE E) (k : Fin n → ℕ) (N c : ℕ)
    (P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))) (γ : GL (Fin n) (BdRPlusWithCoefficients p (OE E))), IsRootOfPrimeExtension p E e ϖ ∧
    P * Q = tB p (OE E) ^ N • (1 : Matrix (Fin n) (Fin n) _) ∧
    P.map (mφ p (OE E)).B = P * Matrix.diagonal (fun i => rB p _ (aR p _ ϖ) ^ k i) ∧
    P.map (iota p _) = iota p _ (tB p (OE E)) ^ c • (G.map (jD p _) * γ.val)

def LubinTatePeriodExists : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (e : ℕ) (ϖ : OE E), IsRootOfPrimeExtension p E e ϖ →
  ∀ σ : Sg E, ∃ ts : BmaxPlusWithCoefficients p (OE E), Eig ϖ 1 ts ∧
    Associated (iota p _ ts) (eS E σ * xiD p _ + (1 - eS E σ))

def Flat {n : ℕ} (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) ℤ_[p]) : Prop :=
  ∃ (h c : ℕ) (P₀ Q₀ : Matrix (Fin n) (Fin n) (BdRPlus p)),
    P₀ * Q₀ = aD p (xi p) ^ c • (1 : Matrix (Fin n) (Fin n) _) ∧
    ∀ g ∈ H, (ρ g).val.map (fun a => aD p (algebraMap ℤ_[p] (Ainf p) a)) * P₀.map (σDp g) =
      algClosureToBdRPlus p (epsL g : Qp p) ^ h • P₀

def CurveClassificationOutput : Prop := ∀ (n : ℕ) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) ℤ_[p]),
  IsOpen (H : Set (Γ p)) → (∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b) → Flat p H ρ →
  ∃ (E : PadicCoeffField p) (e : ℕ) (ϖ : OE E) (k : Fin n → ℤ) (h m : ℕ)
    (P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))) (c : Γ p → Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E)))
    (γ : GL (Fin n) (BdRPlusWithCoefficients p (OE E))), IsRootOfPrimeExtension p E e ϖ ∧
    P * Q = tB p (OE E) ^ m • (1 : Matrix (Fin n) (Fin n) _) ∧ ∀ g ∈ H,
      (ρ g).val.map (fun a => rB p _ (iR p _ (algebraMap ℤ_[p] (Ainf p) a))) * P.map (mσ _ g).B =
        rB p (OE E) (iR p _ (algebraMap ℤ_[p] _
          (cyclotomicCharacter (Qp p) p g.toRingEquiv).val)) ^ h • (P * c g) ∧
      γ.val * (c g).map (iota p _) = γ.val.map (gD _ g) ∧
      ∀ i j, (k i < k j → c g i j = 0) ∧ (k j ≤ k i → Eig ϖ (k i - k j).toNat (c g i j))

def FSd : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (e : ℕ) (ϖ : OE E), IsRootOfPrimeExtension p E e ϖ →
  ∀ ks : Sg E → ℕ, 0 < ∑ σ, ks σ → ∃ τ : BmaxPlusWithCoefficients p (OE E), Eig ϖ (∑ σ, ks σ) τ ∧
    Associated (iota p _ τ) (∑ σ, eS E σ * xiD p _ ^ ks σ) ∧
    (∀ b : BdRPlusWithCoefficients p (OE E), ∃ x, Eig ϖ (∑ σ, ks σ) x ∧ iota p _ τ ∣ iota p _ x - b) ∧
    ∀ x, Eig ϖ (∑ σ, ks σ) x → iota p _ τ ∣ iota p _ x →
      ∃ (a : OE E) (c : ℕ), (p : BmaxPlusWithCoefficients p (OE E)) ^ c * x = τ * rB p _ (aR p _ a)

end PhiModuleTheory.I
end
section

open scoped Matrix Classical Polynomial

namespace PhiModuleTheory.X
open PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def DDr (E : PadicCoeffField p) : Type := Sg E → BdRPlus p
instance (E : PadicCoeffField p) : CommRing (DDr E) := inferInstanceAs (CommRing (Sg E → BdRPlus p))
instance (E : PadicCoeffField p) : Algebra E (DDr E) :=
  (RingHom.pi fun σ : Sg E => (G.fD p).comp σ.toRingHom : E →+* (Sg E → BdRPlus p)).toAlgebra
def componentwiseGaloisAction (E : PadicCoeffField p) (g : Γ p) : DDr E →+* DDr E :=
  (RingHom.pi fun σ : Sg E => (σDp g).comp (Pi.evalRingHom _ σ) : (Sg E → BdRPlus p) →+* (Sg E → BdRPlus p))
def conjugatesFixer (E : PadicCoeffField p) : Subgroup (Γ p) where
  carrier := {g | ∀ (σ : Sg E) a, g (σ a) = σ a}
  one_mem' _ _ := rfl
  mul_mem' ha hb σ a := by rw [AlgEquiv.mul_apply, hb, ha]
  inv_mem' {g} ha σ a := g.injective (by rw [← AlgEquiv.mul_apply, mul_inv_cancel, ha]; rfl)
def IsUnramifiedOn {E : PadicCoeffField p} {ι : Type} [Fintype ι] [DecidableEq ι] (H : Subgroup (Γ p)) (W : Γ p → Matrix ι ι E) : Prop :=
  ∀ g ∈ H, Deg g 0 0 → W g = 1

structure SemistablePeriodData (E : PadicCoeffField p) (B : Type) [CommRing B] [Algebra E B] where
  e : ℕ
  ϖ : E
  s : Γ p → B →ₐ[E] B
  φ : B →ₐ[E] B
  π : B →ₐ[E] B
  ι : B →ₐ[E] DDr E
  t : B
  cK : Γ p → B
  ell : DDr E

namespace SemistablePeriodData
variable {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] (R : SemistablePeriodData E B)
def Eig (k : ℕ) (x : B) : Prop := R.φ x = R.ϖ ^ k • x
structure Fsq (ks : Sg E → ℕ) (τ : B) : Prop where
  eig : R.Eig (∑ᶠ σ, ks σ) τ
  div : ∀ σ, Associated (R.ι τ σ) (G.xiBdRPlus p ^ ks σ)
  surj : ∀ b : DDr E, ∃ x, R.Eig (∑ᶠ σ, ks σ) x ∧ R.ι τ ∣ R.ι x - b
  ker : ∀ x, R.Eig (∑ᶠ σ, ks σ) x → R.ι τ ∣ R.ι x → ∃ a : E, x = a • τ
def sX (g : Γ p) : B[X] →+* B[X] :=
  Polynomial.eval₂RingHom (Polynomial.C.comp (R.s g).toRingHom) (Polynomial.X + Polynomial.C (R.cK g))
section
variable {ι : Type} [Fintype ι]
def ac (W : Γ p → Matrix ι ι E) (g : Γ p) (x : ι → B) : ι → B :=
  (W g).map (algebraMap E B) *ᵥ fun i => R.s g (x i)
end
structure Ok : Prop where
  fd : FiniteDimensional ℚ_[p] E
  e_pos : 0 < R.e
  rank : Module.finrank ℚ_[p] E = R.e
  pw : R.ϖ ^ R.e = p
  s_one : ∀ x, R.s 1 x = x
  s_mul : ∀ g h x, R.s (g * h) x = R.s g (R.s h x)
  φ_s : ∀ g x, R.φ (R.s g x) = R.s g (R.φ x)
  inj : Function.Injective R.ι
  ι_s : ∀ g ∈ conjugatesFixer E, ∀ x, R.ι (R.s g x) = componentwiseGaloisAction E g (R.ι x)
  t_s : ∀ g, R.s g R.t = cyclotomicCharacterCoeffField E g • R.t
  t_φ : R.Eig R.e R.t
  t_ι : ∀ σ, Associated (R.ι R.t σ) (G.xiBdRPlus p)
  c_mul : ∀ g h, R.cK (g * h) = R.cK g + R.s g (R.cK h)
  c_φ : ∀ g, R.Eig R.e (R.cK g)
  ell_s : ∀ g, componentwiseGaloisAction E g R.ell = R.ell + R.ι (R.cK g)
  ell_t : R.ι R.t ∣ R.ell
  eig0 : ∀ x, R.φ x = x → ∃ a : E, x = algebraMap E B a
  fs : ∀ ks : Sg E → ℕ, 0 < ∑ᶠ σ, ks σ → ∃ τ, R.Fsq ks τ
  π_inv : ∀ (H : Subgroup (Γ p)) (j : ℕ) (x : B), IsOpen (H : Set (Γ p)) →
    (∀ g ∈ H, R.s g x = cyclotomicCharacterCoeffField E g ^ j • x) → ∃ y, x = R.t ^ j * y ∧ R.π y = y
  π_eig : ∀ k x, 0 < k → R.Eig k x → R.π x = 0
  noKummer : ∀ (H : Subgroup (Γ p)) (b b' : B), IsOpen (H : Set (Γ p)) → (∀ g ∈ H, R.s g b = b) →
    (∀ g ∈ H, R.s g b' + b * R.cK g = b') → b = 0
  unr : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : Subgroup (Γ p)) (W : Γ p → Matrix ι ι E),
    IsContinuousRepOn H W → IsUnramifiedOn H W → ∃ H' ≤ H, IsOpen (H' : Set (Γ p)) ∧ ∃ u : GL ι B,
      ∀ g ∈ H', (W g).map (algebraMap E B) * u.val.map (R.s g) = u.val
end SemistablePeriodData

section
variable {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] {ι : Type} [Fintype ι] [DecidableEq ι]
def deRhamTensorAction (W : Γ p → Matrix ι ι E) (g : Γ p) (x : ι → DDr E) : ι → DDr E :=
  (W g).map (algebraMap E (DDr E)) *ᵥ fun i => componentwiseGaloisAction E g (x i)
def twistAux₂ (δ : Γ p → E) (W : Γ p → Matrix ι ι E) (g : Γ p) : Matrix ι ι E := δ g • W g
def rInv (H : Subgroup (Γ p)) (W : Γ p → Matrix ι ι E) : Submodule E (ι → E) where
  carrier := {a | ∀ g ∈ H, W g *ᵥ a = a}
  zero_mem' g _ := by simp
  add_mem' ha hb g hg := by rw [Matrix.mulVec_add, ha g hg, hb g hg]
  smul_mem' c f ha g hg := by rw [Matrix.mulVec_smul, ha g hg]
variable (R : SemistablePeriodData E B) (H : Subgroup (Γ p))
structure IsDel (τ : B) (δ : Γ p → E) : Prop where
  eq : ∀ g ∈ H, R.s g τ = δ g • τ
  one : δ 1 = 1
  mul : ∀ a ∈ H, ∀ b ∈ H, δ (a * b) = δ a * δ b
  ct : TendsToZeroAtOneOn H fun g (_ : Unit) => δ g - 1
variable (W : Γ p → Matrix ι ι E) (ks : Sg E → ℕ) (τ : B) (δ : Γ p → E)
structure CocycleCountSetting : Prop where
  le : H ≤ conjugatesFixer E
  rp : IsContinuousRepOn H W
  sm : IsCongruentOneModP H W
  triv : ∃ u : GL ι B, ∀ g ∈ H, (W g).map (algebraMap E B) * u.val.map (R.s g) = u.val
  pos : 0 < ∑ᶠ σ, ks σ
  fs : R.Fsq ks τ
  del : IsDel R H τ δ
  normCharacterSubOneLe : ∀ g ∈ H, ‖(δ g - 1 : E).1‖ ≤ ‖(p : Qp p)‖
  normCyclotomicSubOneLe : ∀ g ∈ H, ‖(cyclotomicCharacterCoeffField E g - 1 : E).1‖ ≤ ‖(p : Qp p)‖
def InY (y : Γ p → ι → E) : Prop := IsContinuousCocycleOn H (twistAux₂ δ W) y ∧
  ∃ b : ι → DDr E, ∀ g ∈ H, ∀ i, y g i • R.ι τ = deRhamTensorAction W g b i - b i
def Gud (k : ℕ) (z : Γ p → ι → B) : Prop := ∃ (x : ι → B) (a : ι → E), (∀ i, R.Eig k (x i)) ∧
  (k ≠ R.e → a = 0) ∧ a ∈ rInv H W ∧ ∀ g ∈ H, ∀ i, z g i = R.ac W g x i - x i + a i • R.cK g
end

def ForallPeriodData (p : ℕ) [Fact p.Prime]
    (S : ∀ (E : PadicCoeffField p) (B : Type) [CommRing B] [Algebra E B], SemistablePeriodData E B → Prop) : Prop :=
  ∀ (E : PadicCoeffField p) (B : Type) [CommRing B] [Algebra E B] (R : SemistablePeriodData E B), R.Ok → S E B R

structure PeriodDataBasicProperties {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] (R : SemistablePeriodData E B) : Prop where
  card : Nat.card (Sg E) = R.e
  fin : Finite (Sg E)
  op : IsOpen (conjugatesFixer E : Set (Γ p))
  chi : IsDel R ⊤ R.t (cyclotomicCharacterCoeffField E)
  fst : R.Fsq (fun _ => 1) R.t
  nzd : ∀ ks τ, R.Fsq ks τ → R.ι τ ∈ nonZeroDivisors (DDr E) ∧ τ ∈ nonZeroDivisors B
  del : ∀ ks τ, R.Fsq ks τ → ∃ δ, IsDel R (conjugatesFixer E) τ δ
  invD : ∀ (H : Subgroup (Γ p)) (x : BdRPlus p), IsOpen (H : Set (Γ p)) → (∀ g ∈ H, σDp g x = x) →
    ∃ a : Qp p, (∀ g ∈ H, g a = a) ∧ x = G.fD p a
  inv0 : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : Subgroup (Γ p)) (W : Γ p → Matrix ι ι E)
    (u : GL ι B) (x : ι → B) (k j : ℕ), IsOpen (H : Set (Γ p)) →
    (∀ g ∈ H, (W g).map (algebraMap E B) * u.val.map (R.s g) = u.val) → 0 < k →
    (∀ i, R.Eig (k + j * R.e) (x i)) → (∀ g ∈ H, R.ac W g x = cyclotomicCharacterCoeffField E g ^ j • x) → x = 0
  conn : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : Subgroup (Γ p)) (W : Γ p → Matrix ι ι E)
    (ks : Sg E → ℕ) (τ : B) (δ : Γ p → E) (z : Γ p → ι → B) (b : ι → DDr E), H ≤ conjugatesFixer E → IsContinuousRepOn H W →
    R.Fsq ks τ → IsDel R H τ δ → (∀ g ∈ H, ∀ i, R.Eig (∑ᶠ σ, ks σ) (z g i)) → (∀ i, R.ι τ ∣ b i) →
    (∀ g ∈ H, ∀ i, R.ι (z g i) = deRhamTensorAction W g b i - b i) →
    ∃ y, InY R H W τ δ y ∧ ∀ g ∈ H, ∀ i, z g i = y g i • τ

variable (p)
def Bas : Prop := ForallPeriodData p fun _ _ _ _ R => PeriodDataBasicProperties R
def CocycleLowerBound : Prop := ForallPeriodData p fun E B _ _ R => ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : Subgroup (Γ p))
  (W : Γ p → Matrix ι ι E) (ks : Sg E → ℕ) (τ : B) (δ : Γ p → E), CocycleCountSetting R H W ks τ δ →
  ∃ (κ : Type) (_ : Fintype κ) (y : κ → Γ p → ι → E), LinearIndependent ℚ_[p] y ∧
    (∀ k, InY R H W τ δ (y k) ∧ Gud R H W (∑ᶠ σ, ks σ) fun g i => y k g i • τ) ∧
    Fintype.card κ = R.e * Fintype.card ι + H.index * Fintype.card ι * Nat.card {σ // 0 < ks σ} +
      if ∀ σ, ks σ = 1 then R.e * Module.finrank E (rInv H W) else 0
def SlopeBelowOneUpperBound : Prop := ForallPeriodData p fun E B _ _ R => ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : Subgroup (Γ p))
  (W : Γ p → Matrix ι ι E) (ks : Sg E → ℕ) (τ : B) (δ : Γ p → E), CocycleCountSetting R H W ks τ δ →
  (∀ σ, ks σ ≤ 1) → ∑ᶠ σ, ks σ < R.e →
  ∀ (κ : Type) [Fintype κ] (y : κ → Γ p → ι → E), LinearIndependent ℚ_[p] y → (∀ k, InY R H W τ δ (y k)) →
    Fintype.card κ ≤ R.e * Fintype.card ι + H.index * Fintype.card ι * ∑ᶠ σ, ks σ
def Frob : Prop := ∀ H : Subgroup (Γ p), IsOpen (H : Set (Γ p)) → ∃ F ∈ H,
  ∀ (E : PadicCoeffField p) (ι : Type) [Fintype ι] [DecidableEq ι] (W : Γ p → Matrix ι ι E), IsContinuousRepOn H W → IsUnramifiedOn H W →
    ∀ a, W F *ᵥ a = a → a ∈ rInv H W
def HXs : Prop := ForallPeriodData p fun E B _ _ R => ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : Subgroup (Γ p))
  (W : Γ p → Matrix ι ι E) (k : ℕ) (z : Γ p → ι → B) (b : ι → DDr E), H ≤ conjugatesFixer E → IsContinuousRepOn H W → IsUnramifiedOn H W →
  0 < k → (∀ g ∈ H, ∀ i, R.Eig k (z g i)) → (∀ g ∈ H, ∀ i, R.ι (z g i) = deRhamTensorAction W g b i - b i) →
  ∃ H' ≤ H, IsOpen (H' : Set (Γ p)) ∧ Gud R H' W k z
def Tri : Prop := ∀ (E : PadicCoeffField p) (n : ℕ) (k : Fin n → ℤ) (H : Subgroup (Γ p)) (γ : GL (Fin n) (DDr E))
  (c : Γ p → Matrix (Fin n) (Fin n) (DDr E)), IsOpen (H : Set (Γ p)) →
  (∀ g ∈ H, γ.val * c g = γ.val.map (componentwiseGaloisAction E g) ∧ ∀ i j, k i < k j → c g i j = 0) →
  ∃ ν : GL (Fin n) (DDr E), (∀ g ∈ H, ν.val.map (componentwiseGaloisAction E g) = ν.val) ∧
    ∀ i j, k i < k j → (ν * γ).val i j = 0
def SenTheoremWithCoefficients : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (ι : Type) [Fintype ι] [DecidableEq ι]
  (H : Subgroup (Γ p)) (W : Γ p → Matrix ι ι E) (γ : GL ι (DDr E)), IsOpen (H : Set (Γ p)) → H ≤ conjugatesFixer E →
  (∀ g ∈ H, γ.val * (W g).map (algebraMap E (DDr E)) = γ.val.map (componentwiseGaloisAction E g)) →
  ∃ H' ≤ H, IsContinuousRepOn H' W ∧ IsUnramifiedOn H' W
def PeriodExtensionStep : Prop := ForallPeriodData p fun E B _ _ R => ∀ (n : ℕ) (k : Fin n → ℤ) (H : Subgroup (Γ p))
  (c : Γ p → Matrix (Fin n) (Fin n) B) (γ : GL (Fin n) (DDr E)), IsOpen (H : Set (Γ p)) → H ≤ conjugatesFixer E →
  (∀ g ∈ H, γ.val * (c g).map R.ι = γ.val.map (componentwiseGaloisAction E g) ∧
    ∀ i j, (k i < k j → c g i j = 0) ∧ (k j ≤ k i → R.Eig (k i - k j).toNat (c g i j))) →
  ∃ H' ≤ H, IsOpen (H' : Set (Γ p)) ∧ ∃ U : GL (Fin n) B[X],
    ∀ g ∈ H', (c g).map Polynomial.C * U.val.map (R.sX g) = U.val

def UnramifiedRepOverBmax : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (f : E →+* BmaxPlusWithCoefficients p (OE E)),
  (∀ a : OE E, f ⟨a, a.2.1⟩ = rB p _ (aR p _ a)) →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : Subgroup (Γ p)) (W : Γ p → Matrix ι ι E),
    IsContinuousRepOn H W → IsUnramifiedOn H W → ∃ H' ≤ H, IsOpen (H' : Set (Γ p)) ∧ ∃ u : GL ι (BmaxPlusWithCoefficients p (OE E)),
      ∀ g ∈ H', (W g).map f * u.val.map (mσ _ g).B = u.val
variable {p} in
def kummerLogElement (A : Type) [CommRing A] [Algebra ℤ_[p] A] (g : Γ p) : BmaxPlusWithCoefficients p A :=
  algebraMap (AmaxWithCoefficients p A) _ (cM p A (logT (kummerCocycle₃ g)))
def PerEx : Prop := ∀ (E : PadicCoeffField p) (e : ℕ) (ϖ : OE E), PhiModuleTheory.I.IsRootOfPrimeExtension p E e ϖ →
  ∃ (_ : Algebra E (BmaxPlusWithCoefficients p (OE E))) (R : SemistablePeriodData E (BmaxPlusWithCoefficients p (OE E))) (ψ : BdRPlusWithCoefficients p (OE E) ≃+* DDr E), R.Ok ∧ R.e = e ∧
    R.ϖ = ⟨ϖ, ϖ.2.1⟩ ∧ (∀ a : OE E, algebraMap E _ (⟨a, a.2.1⟩ : E) = rB p _ (aR p _ a)) ∧
    (∀ g x, R.s g x = (mσ _ g).B x) ∧ (∀ x, R.φ x = (mφ p _).B x) ∧ (∀ g, R.cK g = kummerLogElement _ g) ∧
    (∀ x, R.ι x = ψ (iota p _ x)) ∧ ∀ g ∈ conjugatesFixer E, ∀ y, ψ (gD _ g y) = componentwiseGaloisAction E g (ψ y)
variable {p} in
def toQ {n : ℕ} (ρ : Γ p → GL (Fin n) ℤ_[p]) : LRep p n :=
  fun g => Matrix.GeneralLinearGroup.map (algebraMap ℤ_[p] (Qp p)) (ρ g)
def SemistableOfBmaxAdmissible : Prop := ∀ (n : ℕ) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) ℤ_[p]) (E : PadicCoeffField p) (h m : ℕ)
  (V V' : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))[X]), FiniteDimensional ℚ_[p] E → IsRepL H (toQ ρ) →
  V * V' = Polynomial.C (tB p (OE E) ^ m) • (1 : Matrix (Fin n) (Fin n) _) →
  (∀ g ∈ H, (ρ g).val.map (fun a => Polynomial.C (rB p _ (iR p _ (algebraMap ℤ_[p] (Ainf p) a)))) *
      V.map (Polynomial.eval₂RingHom (Polynomial.C.comp (mσ _ g).B)
        (Polynomial.X + Polynomial.C (kummerLogElement (OE E) g))) =
    Polynomial.C (rB p (OE E) (iR p _ (algebraMap ℤ_[p] _
      (cyclotomicCharacter (Qp p) p g.toRingEquiv).val)) ^ h) • V) → SSt H (toQ ρ)
def PotentialSemistabilityPadicInt : Prop := ∀ (n : ℕ) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) ℤ_[p]), IsRepL H (toQ ρ) →
  PhiModuleTheory.I.Flat p H ρ → ∃ H' ≤ H, SSt H' (toQ ρ)
def Mono : Prop := ∀ (n : ℕ) (H : Subgroup (Γ p)) (ρ : LRep p n), DeR H ρ →
  ∃ H' ≤ H, IsOpen (H' : Set (Γ p)) ∧ SSt H' ρ

end
end PhiModuleTheory.X
end
section

open scoped Matrix Polynomial

namespace PhiModuleTheory.X
open PadicHodge
variable (p : ℕ) [Fact p.Prime]

namespace SemilinearMatrixIdentity
theorem fin_step {T : Type} [CommRing T] {n : ℕ} (f : T →+* T) (r P P' Q c : Matrix (Fin n) (Fin n) T)
    (U : GL (Fin n) T) (x : T) (h1 : r * P' = x • (P * c)) (h2 : P.map f = P')
    (h3 : c * U.val.map f = U.val) : r * (P * U.val).map f = x • (P * U.val) := by
  rw [Matrix.map_mul, h2, ← Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.mul_assoc, h3]
end SemilinearMatrixIdentity

theorem potentialSemistabilityPadicInt_of_periodExtensionStep (hc : PhiModuleTheory.I.CurveClassificationOutput p) (hp : PerEx p) (hb : Bas p) (hx : PeriodExtensionStep p) (he : SemistableOfBmaxAdmissible p) : PotentialSemistabilityPadicInt p := by
  intro n H ρ hρ hf
  obtain ⟨E, e, ϖ, k, h, m, P, Q, c, γ, rt, PQ, hg⟩ := hc n H ρ hρ.1 (fun a ha b hb => by
    have := congrArg Units.val (hρ.2.1 a ha b hb)
    refine Units.ext (Matrix.map_injective (f := algebraMap ℤ_[p] (Qp p)) ?_ ?_)
    · rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] (Qp p)]
      exact (algebraMap ℚ_[p] (Qp p)).injective.comp Subtype.val_injective
    · exact this.trans Matrix.map_mul.symm) hf
  obtain ⟨al, R, ψ, ok, -, hϖ, ha, hs, hφ, hK, hι, hψ⟩ := hp E e ϖ rt
  have ba := hb E _ R ok
  obtain ⟨H', le, op, U, hU⟩ := hx E _ R ok n k (H ⊓ conjugatesFixer E) c
    (Matrix.GeneralLinearGroup.map ψ.toRingHom γ) (hρ.1.inter ba.op) inf_le_right (fun g hg' => by
      obtain ⟨-, h2, h3⟩ := hg g hg'.1
      refine ⟨?_, fun i j => ⟨(h3 i j).1, fun hk => ?_⟩⟩
      · have := congrArg (fun M => M.map ψ.toRingHom) h2
        simp only [Matrix.map_mul] at this
        refine Eq.trans ?_ (this.trans ?_)
        · congr 1
          ext i j : 1
          exact hι _
        · ext i j : 1
          exact hψ g hg'.2 _
      · have := (h3 i j).2 hk
        unfold PhiModuleTheory.I.Eig at this
        unfold SemistablePeriodData.Eig
        rw [hφ, this, Algebra.smul_def, map_pow, hϖ, ha])
  have l1 : H' ≤ H := le.trans inf_le_left
  refine ⟨H', l1, he n H' ρ E h m (P.map Polynomial.C * U.val) (U⁻¹.val * Q.map Polynomial.C) ok.fd
    ⟨op, fun a ha b hb => hρ.2.1 a (l1 ha) b (l1 hb), hρ.2.2.mono l1⟩ ?_ fun g hg' => ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc U.val, Units.mul_inv, Matrix.one_mul, ← Matrix.map_mul, PQ]
    ext i j : 1
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · have e1 : Polynomial.eval₂RingHom (Polynomial.C.comp (mσ (OE E) g).B)
        (Polynomial.X + Polynomial.C (kummerLogElement (OE E) g)) = R.sX g := by
      unfold SemistablePeriodData.sX
      rw [hK]
      congr 2
      exact RingHom.ext fun x => (hs g x).symm
    rw [e1]
    refine SemilinearMatrixIdentity.fin_step (R.sX g) _ _ ((P.map (mσ _ g).B).map Polynomial.C) (Q.map Polynomial.C)
      ((c g).map Polynomial.C) U _ ?_ ?_ (hU g hg')
    · have := congrArg (fun M => M.map (Polynomial.C (R := BmaxPlusWithCoefficients p (OE E)))) (hg g (l1 hg')).1
      simp only [Matrix.map_mul] at this
      refine this.trans ?_
      rw [← Matrix.map_mul]
      ext i j : 1
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    · ext i j : 1
      simp only [Matrix.map_apply, SemistablePeriodData.sX, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        RingHom.comp_apply]
      exact congrArg _ (hs g _)

end PhiModuleTheory.X
end
section

open scoped Polynomial

namespace PhiModuleTheory.X.PolynomialEigenEvaluation
open PadicHodge Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] (R : SemistablePeriodData E B)

def phX : B[X] →+* B[X] :=
  eval₂RingHom (C.comp R.φ.toRingHom) (C (algebraMap E B (R.ϖ ^ R.e)) * X)
def IsFrobeniusEigenPolynomial (d : ℤ) (f : B[X]) : Prop := phX R f = (R.ϖ ^ d) • f

variable {R}
theorem periodUniformizer_ne_zero (hR : R.Ok) : R.ϖ ≠ 0 := by
  intro h
  have := hR.pw
  rw [h, zero_pow hR.e_pos.ne'] at this
  exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : E) ≠ 0) this.symm

theorem polynomialFrobenius_C (b : B) : phX R (C b) = C (R.φ b) := eval₂_C _ _
theorem polynomialFrobenius_X : phX R X = C (algebraMap E B (R.ϖ ^ R.e)) * X := eval₂_X _ _
theorem alg_smul (a : E) (f : B[X]) : a • f = C (algebraMap E B a) * f := by
  rw [Algebra.smul_def]; rfl

theorem coeff_polynomialFrobenius (f : B[X]) (m : ℕ) : (phX R f).coeff m = (R.ϖ ^ (R.e * m)) • R.φ (f.coeff m) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, coeff_add, hf, hg, coeff_add, map_add, smul_add]
  | monomial j b =>
    rw [phX, coe_eval₂RingHom, eval₂_monomial, RingHom.comp_apply, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow,
      coeff_monomial]
    by_cases h : m = j
    · subst h; rw [if_pos rfl, if_pos rfl, Algebra.smul_def, ← map_pow, ← pow_mul, mul_comm]; rfl
    · rw [if_neg h, if_neg (Ne.symm h), map_zero, smul_zero]

theorem zsmul_iff (hR : R.Ok) (a b : ℤ) (x y : B) : (R.ϖ ^ a) • x = (R.ϖ ^ b) • y ↔ x = (R.ϖ ^ (b - a)) • y := by
  have hw := periodUniformizer_ne_zero hR
  constructor
  · intro h
    rw [← one_smul E x, ← zpow_zero R.ϖ, show (0 : ℤ) = -a + a by ring, zpow_add₀ hw, mul_smul, h, smul_smul,
      ← zpow_add₀ hw, show -a + b = b - a by ring]
  · rintro rfl
    rw [smul_smul, ← zpow_add₀ hw, show a + (b - a) = b by ring]

theorem isFrobeniusEigenPolynomial_iff_coeff (hR : R.Ok) (d : ℤ) (f : B[X]) :
    IsFrobeniusEigenPolynomial R d f ↔ ∀ m, R.φ (f.coeff m) = (R.ϖ ^ (d - R.e * m)) • f.coeff m := by
  rw [IsFrobeniusEigenPolynomial, Polynomial.ext_iff]
  refine forall_congr' fun m => ?_
  rw [coeff_polynomialFrobenius, coeff_smul, ← zpow_natCast, zsmul_iff hR]; push_cast; rfl

theorem isFrobeniusEigenPolynomial_zero (d : ℤ) : IsFrobeniusEigenPolynomial R d 0 := by rw [IsFrobeniusEigenPolynomial, map_zero, smul_zero]
theorem IsFrobeniusEigenPolynomial.add {d : ℤ} {f g : B[X]} (a : IsFrobeniusEigenPolynomial R d f) (b : IsFrobeniusEigenPolynomial R d g) : IsFrobeniusEigenPolynomial R d (f + g) := by
  rw [IsFrobeniusEigenPolynomial, map_add, a, b, smul_add]
theorem IsFrobeniusEigenPolynomial.neg {d : ℤ} {f : B[X]} (a : IsFrobeniusEigenPolynomial R d f) : IsFrobeniusEigenPolynomial R d (-f) := by
  rw [IsFrobeniusEigenPolynomial, map_neg, a, smul_neg]
theorem IsFrobeniusEigenPolynomial.sub {d : ℤ} {f g : B[X]} (a : IsFrobeniusEigenPolynomial R d f) (b : IsFrobeniusEigenPolynomial R d g) : IsFrobeniusEigenPolynomial R d (f - g) := by
  rw [sub_eq_add_neg]; exact a.add b.neg
theorem IsFrobeniusEigenPolynomial.mul (hR : R.Ok) {d d' : ℤ} {f g : B[X]} (a : IsFrobeniusEigenPolynomial R d f) (b : IsFrobeniusEigenPolynomial R d' g) :
    IsFrobeniusEigenPolynomial R (d + d') (f * g) := by
  rw [IsFrobeniusEigenPolynomial, map_mul, a, b, smul_mul_smul_comm, zpow_add₀ (periodUniformizer_ne_zero hR)]
theorem IsFrobeniusEigenPolynomial.smul {d : ℤ} {f : B[X]} (a : IsFrobeniusEigenPolynomial R d f) (c : E) : IsFrobeniusEigenPolynomial R d (c • f) := by
  rw [IsFrobeniusEigenPolynomial, alg_smul, map_mul, a, polynomialFrobenius_C, AlgHom.commutes, mul_smul_comm]
theorem IsFrobeniusEigenPolynomial.sum {d : ℤ} {ι : Type} (s : Finset ι) (f : ι → B[X]) (h : ∀ i ∈ s, IsFrobeniusEigenPolynomial R d (f i)) :
    IsFrobeniusEigenPolynomial R d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isFrobeniusEigenPolynomial_zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem isFrobeniusEigenPolynomial_C_iff (d : ℤ) (x : B) : IsFrobeniusEigenPolynomial R d (C x) ↔ R.φ x = (R.ϖ ^ d) • x := by
  rw [IsFrobeniusEigenPolynomial, polynomialFrobenius_C, alg_smul, ← C_mul, C_inj, Algebra.smul_def]
theorem isFrobeniusEigenPolynomial_C_iff_eigen (k : ℕ) (x : B) : IsFrobeniusEigenPolynomial R k (C x) ↔ R.Eig k x := by
  rw [isFrobeniusEigenPolynomial_C_iff, zpow_natCast]; rfl
theorem isFrobeniusEigenPolynomial_algebraMap (a : E) : IsFrobeniusEigenPolynomial R 0 (algebraMap E B[X] a) := by
  show IsFrobeniusEigenPolynomial R 0 (C (algebraMap E B a))
  rw [isFrobeniusEigenPolynomial_C_iff, AlgHom.commutes, zpow_zero, one_smul]
theorem isFrobeniusEigenPolynomial_X : IsFrobeniusEigenPolynomial R R.e X := by
  rw [IsFrobeniusEigenPolynomial, polynomialFrobenius_X, zpow_natCast, alg_smul]

theorem sX_map_C (g : Γ p) (b : B) : R.sX g (C b) = C (R.s g b) := eval₂_C _ _
theorem sX_X_eq_add_C (g : Γ p) : R.sX g X = X + C (R.cK g) := eval₂_X _ _
theorem sX_algebraMap (g : Γ p) (a : E) : R.sX g (algebraMap E B[X] a) = algebraMap E B[X] a := by
  show R.sX g (C (algebraMap E B a)) = C (algebraMap E B a)
  rw [sX_map_C, AlgHom.commutes]
theorem sX_map_smul (g : Γ p) (a : E) (f : B[X]) : R.sX g (a • f) = a • R.sX g f := by
  rw [alg_smul, map_mul, sX_map_C, AlgHom.commutes, ← alg_smul]

theorem polynomialFrobenius_galoisAction_comm (hR : R.Ok) (g : Γ p) (f : B[X]) : phX R (R.sX g f) = R.sX g (phX R f) := by
  have : (phX R).comp (R.sX g) = (R.sX g).comp (phX R) := by
    refine Polynomial.ringHom_ext (fun b => ?_) ?_
    · simp only [RingHom.comp_apply, sX_map_C, polynomialFrobenius_C]; rw [hR.φ_s]
    · have h := hR.c_φ g
      rw [SemistablePeriodData.Eig, Algebra.smul_def] at h
      simp only [RingHom.comp_apply, sX_X_eq_add_C, polynomialFrobenius_X, map_add, map_mul, polynomialFrobenius_C, sX_map_C, AlgHom.commutes, h]
      ring
  exact RingHom.congr_fun this f
theorem IsFrobeniusEigenPolynomial.sX (hR : R.Ok) {d : ℤ} {f : B[X]} (a : IsFrobeniusEigenPolynomial R d f) (g : Γ p) : IsFrobeniusEigenPolynomial R d (R.sX g f) := by
  rw [IsFrobeniusEigenPolynomial, polynomialFrobenius_galoisAction_comm hR, a, sX_map_smul]

theorem sX_eq_map_comp (g : Γ p) (f : B[X]) : R.sX g f = (f.map (R.s g).toRingHom).comp (X + C (R.cK g)) := by
  rw [Polynomial.comp, eval₂_map]; rfl
theorem derivative_polynomialGaloisAction (g : Γ p) (f : B[X]) : derivative (R.sX g f) = R.sX g (derivative f) := by
  rw [sX_eq_map_comp, sX_eq_map_comp, derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul,
    derivative_map]

theorem IsFrobeniusEigenPolynomial.derivative (hR : R.Ok) {d : ℤ} {f : B[X]} (a : IsFrobeniusEigenPolynomial R d f) : IsFrobeniusEigenPolynomial R (d - R.e) (derivative f) := by
  rw [isFrobeniusEigenPolynomial_iff_coeff hR] at a ⊢
  intro m
  (simp only [coeff_derivative, map_mul, a, smul_mul_assoc, map_add, map_one, map_natCast]; try rfl)
  congr 2; push_cast; ring

def antiderivativeCoeff (_R : SemistablePeriodData E B) (f : B[X]) (m : ℕ) : B := ((m : E) + 1)⁻¹ • f.coeff m
def polynomialAntiderivative (R : SemistablePeriodData E B) (f : B[X]) : B[X] := X * ∑ m ∈ Finset.range (f.natDegree + 1), monomial m (antiderivativeCoeff R f m)

theorem coeff_polynomialAntiderivative_succ (f : B[X]) (m : ℕ) : (polynomialAntiderivative R f).coeff (m + 1) = antiderivativeCoeff R f m := by
  rw [polynomialAntiderivative, coeff_X_mul, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [antiderivativeCoeff, coeff_eq_zero_of_natDegree_lt (by simp at h; omega), smul_zero]
theorem coeff_polynomialAntiderivative_zero (f : B[X]) : (polynomialAntiderivative R f).coeff 0 = 0 := by rw [polynomialAntiderivative, coeff_X_mul_zero]

theorem cast_ne (E : PadicCoeffField p) (m : ℕ) : ((m : E) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
theorem natCast_add_one_eq_algebraMap (E : PadicCoeffField p) [Algebra E B] (m : ℕ) : ((m : B) + 1) = algebraMap E B ((m : E) + 1) := by simp

theorem derivative_polynomialAntiderivative (f : B[X]) : derivative (polynomialAntiderivative R f) = f := by
  ext m
  rw [coeff_derivative, coeff_polynomialAntiderivative_succ, antiderivativeCoeff, smul_mul_assoc, natCast_add_one_eq_algebraMap (B := B) E m, mul_comm, ← Algebra.smul_def, smul_smul,
    inv_mul_cancel₀ (cast_ne E m), one_smul]
theorem polynomialAntiderivative_zero : polynomialAntiderivative R (0 : B[X]) = 0 := by
  ext m; cases m with
  | zero => rw [coeff_polynomialAntiderivative_zero, coeff_zero]
  | succ m => rw [coeff_polynomialAntiderivative_succ, antiderivativeCoeff, coeff_zero, smul_zero, coeff_zero]
theorem IsFrobeniusEigenPolynomial.isFrobeniusEigenPolynomial_antiderivative (hR : R.Ok) {d : ℤ} {f : B[X]} (a : IsFrobeniusEigenPolynomial R (d - R.e) f) : IsFrobeniusEigenPolynomial R d (polynomialAntiderivative R f) := by
  rw [isFrobeniusEigenPolynomial_iff_coeff hR] at a ⊢
  intro m
  cases m with
  | zero => rw [coeff_polynomialAntiderivative_zero, map_zero, smul_zero]
  | succ m =>
    rw [coeff_polynomialAntiderivative_succ, antiderivativeCoeff, map_smul, a, smul_comm]
    congr 2; push_cast; ring
theorem eq_C_of_derivative (_R : SemistablePeriodData E B) (q : B[X]) (h : derivative q = 0) : q = C (q.coeff 0) := by
  ext m; cases m with
  | zero => rw [coeff_C_zero]
  | succ m =>
    rw [coeff_C, if_neg (Nat.succ_ne_zero m)]
    have := congrArg (fun f => f.coeff m) h
    simp only [coeff_derivative, coeff_zero] at this
    rw [natCast_add_one_eq_algebraMap (B := B) E m, mul_comm, ← Algebra.smul_def] at this
    rw [← one_smul E (q.coeff (m + 1)), ← inv_mul_cancel₀ (cast_ne E m), mul_smul, this, smul_zero]

variable (R) in
def evT : B[X] →+* DDr E := eval₂RingHom R.ι.toRingHom R.ell
theorem deRhamEvaluation_C (b : B) : evT R (C b) = R.ι b := eval₂_C _ _
theorem deRhamEvaluation_algebraMap (a : E) : evT R (algebraMap E B[X] a) = algebraMap E (DDr E) a := by
  show evT R (C (algebraMap E B a)) = _
  rw [deRhamEvaluation_C, AlgHom.commutes]
theorem deRhamEvaluation_galoisAction (hR : R.Ok) {g : Γ p} (hg : g ∈ conjugatesFixer E) (f : B[X]) : evT R (R.sX g f) = componentwiseGaloisAction E g (evT R f) := by
  have : (evT R).comp (R.sX g) = (componentwiseGaloisAction E g).comp (evT R) := by
    refine Polynomial.ringHom_ext (fun b => ?_) ?_
    · simp only [RingHom.comp_apply, sX_map_C, deRhamEvaluation_C]; exact hR.ι_s g hg b
    · simp only [RingHom.comp_apply, sX_X_eq_add_C, map_add, deRhamEvaluation_C]
      have hX : evT R X = R.ell := eval₂_X _ _
      rw [hX, hR.ell_s g]
  exact RingHom.congr_fun this f
end
end PhiModuleTheory.X.PolynomialEigenEvaluation
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
namespace NormedDualRepresentation
open PadicHodge
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

theorem norm_coe_mul_coefficientField (a b : E) : ‖((a * b : E) : Qp p)‖ = ‖(a : Qp p)‖ * ‖(b : Qp p)‖ := by
  show ‖(a : Qp p) * b‖ = _
  exact norm_mul _ _

theorem nm_add (a b : E) : ‖((a + b : E) : Qp p)‖ ≤ max ‖(a : Qp p)‖ ‖(b : Qp p)‖ :=
  IsUltrametricDist.norm_add_le_max (a : Qp p) b

theorem norm_le_one_of_norm_sub_one_le₃ {a : E} (h : ‖((a - 1 : E) : Qp p)‖ ≤ 1) : ‖(a : Qp p)‖ ≤ 1 := by
  have := nm_add (a - 1) 1
  rw [sub_add_cancel] at this
  refine this.trans (max_le h ?_)
  simp

theorem norm_one_apply_le_one {κ : Type} [DecidableEq κ] (i j : κ) : ‖(((1 : Matrix κ κ E) i j : E) : Qp p)‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem norm_p_le_one : ‖(p : Qp p)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ p

theorem norm_mul_sub_le_of_close {a b c : E} {ε : ℝ} (ha : ‖((a - 1 : E) : Qp p)‖ ≤ ε) (hb : ‖((b - c : E) : Qp p)‖ ≤ ε)
    (hε : ε ≤ 1) (hc : ‖(c : Qp p)‖ ≤ 1) : ‖((a * b - c : E) : Qp p)‖ ≤ ε := by
  have e : a * b - c = a * (b - c) + (a - 1) * c := by ring
  rw [e]
  refine (nm_add _ _).trans (max_le ?_ ?_)
  · rw [norm_coe_mul_coefficientField]; exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_norm_sub_one_le₃ (ha.trans hε))).trans hb
  · rw [norm_coe_mul_coefficientField]; exact (mul_le_of_le_one_right (norm_nonneg _) hc).trans ha

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {H : Subgroup (Γ p)}

theorem twi_sub_one_apply (δ : Γ p → E) (W : Γ p → Matrix κ κ E) (g : Γ p) (i j : κ) :
    (twistAux₂ δ W g - 1) i j = δ g * W g i j - (1 : Matrix κ κ E) i j := by
  simp [twistAux₂, Matrix.sub_apply]

theorem isContinuousRepOn_twist {δ : Γ p → E} {W : Γ p → Matrix κ κ E} (hW : IsContinuousRepOn H W) (h1 : δ 1 = 1)
    (hm : ∀ a ∈ H, ∀ b ∈ H, δ (a * b) = δ a * δ b) (hc : TendsToZeroAtOneOn H fun g (_ : Unit) => δ g - 1) :
    IsContinuousRepOn H (twistAux₂ δ W) where
  op := hW.op
  one := by simp [twistAux₂, h1, hW.one]
  mul a ha b hb := by
    simp only [twistAux₂, hm a ha b hb, hW.mul a ha b hb]
    rw [smul_mul_smul_comm]
  ct ε hε := by
    obtain ⟨U1, o1, h1'⟩ := hW.ct (min ε 1) (lt_min hε one_pos)
    obtain ⟨U2, o2, h2'⟩ := hc (min ε 1) (lt_min hε one_pos)
    refine ⟨U1 ⊓ U2, by rw [Subgroup.coe_inf]; exact o1.inter o2, fun g hg hU x => ?_⟩
    show ‖((twistAux₂ δ W g - 1) x.1 x.2 : Qp p)‖ ≤ ε
    rw [twi_sub_one_apply]
    refine (norm_mul_sub_le_of_close (h2' g hg hU.2 ()) ?_ (min_le_right _ _) (norm_one_apply_le_one _ _)).trans (min_le_left _ _)
    simpa [Matrix.sub_apply] using h1' g hg hU.1 x

theorem isSmall_twist {δ : Γ p → E} {W : Γ p → Matrix κ κ E} (hW : IsCongruentOneModP H W)
    (hd : ∀ g ∈ H, ‖((δ g - 1 : E) : Qp p)‖ ≤ ‖(p : Qp p)‖) : IsCongruentOneModP H (twistAux₂ δ W) := fun g hg i j => by
  rw [twi_sub_one_apply]
  exact norm_mul_sub_le_of_close (hd g hg) (by simpa [Matrix.sub_apply] using hW g hg i j) norm_p_le_one (norm_one_apply_le_one _ _)

def dualMatrixRep₃ (ρ : Γ p → Matrix κ κ E) (g : Γ p) : Matrix κ κ E := (ρ g⁻¹)ᵀ

theorem dualMatrixRep_sub_one_apply (ρ : Γ p → Matrix κ κ E) (g : Γ p) (i j : κ) : (dualMatrixRep₃ ρ g - 1) i j = (ρ g⁻¹ - 1) j i := by
  simp [dualMatrixRep₃, Matrix.sub_apply, Matrix.one_apply, eq_comm]

theorem isContinuousRepOn_dualMatrixRep {ρ : Γ p → Matrix κ κ E} (h : IsContinuousRepOn H ρ) : IsContinuousRepOn H (dualMatrixRep₃ ρ) where
  op := h.op
  one := by simp [dualMatrixRep₃, h.one]
  mul a ha b hb := by
    rw [dualMatrixRep₃, dualMatrixRep₃, dualMatrixRep₃, mul_inv_rev, h.mul _ (H.inv_mem hb) _ (H.inv_mem ha), Matrix.transpose_mul]
  ct ε hε := by
    obtain ⟨U, hU, hU'⟩ := h.ct ε hε
    exact ⟨U, hU, fun g hg hgU x => by
      show ‖((dualMatrixRep₃ ρ g - 1) x.1 x.2 : Qp p)‖ ≤ ε
      rw [dualMatrixRep_sub_one_apply]; exact hU' g⁻¹ (H.inv_mem hg) (U.inv_mem hgU) (x.2, x.1)⟩

theorem isSmall_dualMatrixRep {ρ : Γ p → Matrix κ κ E} (h : IsCongruentOneModP H ρ) : IsCongruentOneModP H (dualMatrixRep₃ ρ) := fun g hg i j => by
  rw [dualMatrixRep_sub_one_apply]; exact h _ (H.inv_mem hg) j i
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Subgroup (Γ p)} {s : ℕ}

def extensionRep (V : Γ p → Matrix ι ι E) (y : Fin s → Γ p → ι → E) (g : Γ p) : Matrix (ι ⊕ Fin s) (ι ⊕ Fin s) E :=
  Matrix.fromBlocks (V g) (Matrix.of fun i l => y l g i) 0 1

theorem z_one {V : Γ p → Matrix ι ι E} {z : Γ p → ι → E} (hV : IsContinuousRepOn H V) (hz : IsContinuousCocycleOn H V z) : z 1 = 0 := by
  have := hz.2.1 1 H.one_mem 1 H.one_mem
  rw [mul_one, hV.one, Matrix.one_mulVec] at this
  exact add_left_cancel (this.symm.trans (add_zero _).symm)

theorem isContinuousRepOn_extensionRep {V : Γ p → Matrix ι ι E} {y : Fin s → Γ p → ι → E} (hV : IsContinuousRepOn H V) (hy : ∀ l, IsContinuousCocycleOn H V (y l)) :
    IsContinuousRepOn H (extensionRep V y) where
  op := hV.op
  one := by
    have : (Matrix.of fun i l => y l 1 i : Matrix ι (Fin s) E) = 0 := by
      ext i l; simp [z_one hV (hy l)]
    rw [extensionRep, hV.one, this, Matrix.fromBlocks_one]
  mul a ha b hb := by
    rw [extensionRep, extensionRep, extensionRep, Matrix.fromBlocks_multiply, hV.mul a ha b hb]
    congr 1 <;> first
      | (simp; done)
      | (ext i l; simp [Matrix.mul_apply, (hy l).2.1 a ha b hb, Matrix.mulVec, dotProduct, add_comm])
  ct ε hε := by
    obtain ⟨U0, o0, h0⟩ := hV.ct ε hε
    choose U o h using fun l => (hy l).2.2 ε hε
    refine ⟨U0 ⊓ ⨅ l, U l, ?_, fun g hg hU x => ?_⟩
    · rw [Subgroup.coe_inf, Subgroup.coe_iInf]; exact o0.inter (isOpen_iInter_of_finite o)
    · have hU0 : g ∈ U0 := (Subgroup.mem_inf.1 hU).1
      have hUl : ∀ l, g ∈ U l := fun l => Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hU).2 l
      obtain ⟨a | a, b | b⟩ := x
      · simpa [extensionRep, Matrix.sub_apply, Matrix.one_apply] using h0 g hg hU0 (a, b)
      · simpa [extensionRep, Matrix.sub_apply] using h b g hg (hUl b) a
      · simp [extensionRep, Matrix.sub_apply, hε.le]
      · simp [extensionRep, Matrix.sub_apply, Matrix.one_apply, hε.le]

theorem isSmall_extensionRep {V : Γ p → Matrix ι ι E} {y : Fin s → Γ p → ι → E} (hV : IsCongruentOneModP H V)
    (hy : ∀ l, ∀ g ∈ H, ∀ i, ‖(y l g i : Qp p)‖ ≤ ‖(p : Qp p)‖) : IsCongruentOneModP H (extensionRep V y) := fun g hg a b => by
  rcases a with a | a <;> rcases b with b | b
  · simpa [extensionRep, Matrix.sub_apply, Matrix.one_apply] using hV g hg a b
  · simpa [extensionRep, Matrix.sub_apply] using hy b g hg a
  · simp [extensionRep, Matrix.sub_apply]
  · simp [extensionRep, Matrix.sub_apply, Matrix.one_apply]

theorem dualMatrixRep_extensionRep (V : Γ p → Matrix ι ι E) (y : Fin s → Γ p → ι → E) (g : Γ p) :
    dualMatrixRep₃ (extensionRep V y) g = Matrix.fromBlocks (V g⁻¹)ᵀ 0 (Matrix.of fun i l => y l g⁻¹ i)ᵀ 1 := by
  rw [dualMatrixRep₃, extensionRep, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one]
end

end
end NormedDualRepresentation
end PhiModuleTheory.X
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
namespace BoundedScaling
open PadicHodge NormedDualRepresentation
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {ι : Type} [Fintype ι] [DecidableEq ι] {H : Subgroup (Γ p)}

theorem norm_p_lt_one₂ : ‖(p : Qp p)‖ < 1 := by
  have := norm_p_lt (p := p)
  rwa [← PadicComplex.coe_natCast, PadicComplex.norm_extends] at this

theorem norm_p_pos₂ : 0 < ‖(p : Qp p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem tendstoZeroAtOne_zero : TendsToZeroAtOneOn H (fun _ (_ : ι) => (0 : E)) := fun ε hε =>
  ⟨⊤, by rw [Subgroup.coe_top]; exact isOpen_univ, fun _ _ _ _ => by simp [hε.le]⟩

theorem tendstoZeroAtOne_add {f h : Γ p → ι → E} (hf : TendsToZeroAtOneOn H f) (hh : TendsToZeroAtOneOn H h) : TendsToZeroAtOneOn H (fun g i => f g i + h g i) :=
  fun ε hε => by
  obtain ⟨U1, o1, h1⟩ := hf ε hε
  obtain ⟨U2, o2, h2⟩ := hh ε hε
  exact ⟨U1 ⊓ U2, by rw [Subgroup.coe_inf]; exact o1.inter o2, fun g hg hU i =>
    (nm_add _ _).trans (max_le (h1 g hg hU.1 i) (h2 g hg hU.2 i))⟩

theorem tendstoZeroAtOne_const_mul {f : Γ p → ι → E} (hf : TendsToZeroAtOneOn H f) (c : E) : TendsToZeroAtOneOn H (fun g i => c * f g i) := fun ε hε => by
  obtain ⟨U, o, h⟩ := hf (ε / (‖(c : Qp p)‖ + 1)) (by positivity)
  refine ⟨U, o, fun g hg hU i => ?_⟩
  rw [norm_coe_mul_coefficientField]
  calc ‖(c : Qp p)‖ * ‖(f g i : Qp p)‖ ≤ (‖(c : Qp p)‖ + 1) * (ε / (‖(c : Qp p)‖ + 1)) :=
        mul_le_mul (by linarith) (h g hg hU i) (norm_nonneg _) (by positivity)
    _ = ε := by field_simp

theorem tendstoZeroAtOne_sum {κ : Type} (s : Finset κ) {f : κ → Γ p → ι → E} (hf : ∀ l, TendsToZeroAtOneOn H (f l)) :
    TendsToZeroAtOneOn H (fun g i => ∑ l ∈ s, f l g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tendstoZeroAtOne_zero (H := H) (ι := ι) (E := E))
  | insert a s ha ih => simpa [Finset.sum_insert ha] using tendstoZeroAtOne_add (hf a) ih

theorem tendstoZeroAtOne_column {κ : Type} {M : Γ p → Matrix ι κ E} (h : TendsToZeroAtOneOn H fun g (x : ι × κ) => M g x.1 x.2) (j : κ) :
    TendsToZeroAtOneOn H fun g i => M g i j := fun ε hε => by
  obtain ⟨U, o, h'⟩ := h ε hε; exact ⟨U, o, fun g hg hU i => h' g hg hU (i, j)⟩

theorem Ct_mulVec_of_entries {κ : Type} [Fintype κ] {M : Γ p → Matrix ι κ E}
    (h : TendsToZeroAtOneOn H fun g (x : ι × κ) => M g x.1 x.2) (v : κ → E) : TendsToZeroAtOneOn H fun g => M g *ᵥ v := by
  have := tendstoZeroAtOne_sum Finset.univ (fun j => tendstoZeroAtOne_const_mul (tendstoZeroAtOne_column h j) (v j))
  refine fun ε hε => ?_
  obtain ⟨U, o, h'⟩ := this ε hε
  exact ⟨U, o, fun g hg hU i => by simpa [Matrix.mulVec, dotProduct, mul_comm] using h' g hg hU i⟩

theorem norm_entry_le_one_of_Sm {V : Γ p → Matrix ι ι E} (hs : IsCongruentOneModP H V) {g : Γ p} (hg : g ∈ H) (i j : ι) :
    ‖(V g i j : Qp p)‖ ≤ 1 := by
  have h := nm_add ((V g - 1) i j) ((1 : Matrix ι ι E) i j)
  rw [Matrix.sub_apply, sub_add_cancel] at h
  exact h.trans (max_le ((hs g hg i j).trans norm_p_le_one) (norm_one_apply_le_one _ _))

theorem norm_mulVec_le₂ {κ : Type} [Fintype κ] (M : Matrix ι κ E) (w : κ → E) (i : ι) {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ j, ‖(M i j : Qp p)‖ ≤ 1) (hw : ∀ j, ‖(w j : Qp p)‖ ≤ C) : ‖((M *ᵥ w) i : Qp p)‖ ≤ C := by
  have e : (((M *ᵥ w) i : E) : Qp p) = ∑ j, ((M i j * w j : E) : Qp p) := by
    simp [Matrix.mulVec, dotProduct]
  rw [e]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun j _ => ?_
  rw [norm_coe_mul_coefficientField]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hM j)).trans (hw j)

theorem bdd {V : Γ p → Matrix ι ι E} (hs : IsCongruentOneModP H V) {z : Γ p → ι → E} (hz : IsContinuousCocycleOn H V z) :
    ∃ C : ℝ, 0 < C ∧ ∀ g ∈ H, ∀ i, ‖(z g i : Qp p)‖ ≤ C := by
  obtain ⟨U, o, hU⟩ := hz.2.2 1 one_pos
  have : Finite (Γ p ⧸ U) := Subgroup.quotient_finite_of_isOpen U o
  let _ : Fintype (Γ p ⧸ U) := Fintype.ofFinite _
  let rep : Γ p ⧸ U → Γ p := fun q => if h : ∃ a ∈ H, (a : Γ p ⧸ U) = q then h.choose else 1
  have rH : ∀ q, rep q ∈ H := fun q => by
    simp only [rep]; split_ifs with h
    · exact h.choose_spec.1
    · exact H.one_mem
  have rU : ∀ g ∈ H, (rep (g : Γ p ⧸ U))⁻¹ * g ∈ U := fun g hg => by
    have h : ∃ a ∈ H, (a : Γ p ⧸ U) = g := ⟨g, hg, rfl⟩
    simp only [rep, dif_pos h]
    exact QuotientGroup.eq.1 h.choose_spec.2
  refine ⟨1 + ∑ q, ∑ i, ‖(z (rep q) i : Qp p)‖, by positivity, fun g hg i => ?_⟩
  have ha := rH (g : Γ p ⧸ U)
  set a := rep (g : Γ p ⧸ U)
  have hb : a⁻¹ * g ∈ H := H.mul_mem (H.inv_mem ha) hg
  have e : z g = z a + V a *ᵥ z (a⁻¹ * g) := by
    rw [← hz.2.1 a ha _ hb, mul_inv_cancel_left]
  have h1 : ‖(z a i : Qp p)‖ ≤ ∑ q, ∑ i, ‖(z (rep q) i : Qp p)‖ :=
    (Finset.single_le_sum (f := fun i => ‖(z a i : Qp p)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun q => ∑ i, ‖(z (rep q) i : Qp p)‖) (fun _ _ => by positivity)
        (Finset.mem_univ (g : Γ p ⧸ U)))
  have h2 : ‖((V a *ᵥ z (a⁻¹ * g)) i : Qp p)‖ ≤ 1 :=
    norm_mulVec_le₂ _ _ _ zero_le_one (norm_entry_le_one_of_Sm hs ha i) (fun j => hU _ hb (rU g hg) j)
  have hS : 0 ≤ ∑ q, ∑ i, ‖(z (rep q) i : Qp p)‖ := by positivity
  rw [e, Pi.add_apply]
  exact (nm_add _ _).trans (max_le (by linarith) (by linarith))

theorem scale {V : Γ p → Matrix ι ι E} (hs : IsCongruentOneModP H V) {z : Γ p → ι → E} (hz : IsContinuousCocycleOn H V z) :
    ∃ n : ℕ, ∀ g ∈ H, ∀ i, ‖(((p : E) ^ n * z g i : E) : Qp p)‖ ≤ ‖(p : Qp p)‖ := by
  obtain ⟨C, hC, h⟩ := bdd hs hz
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (norm_p_pos₂ (p := p)) hC) (norm_p_lt_one₂ (p := p))
  refine ⟨n, fun g hg i => ?_⟩
  rw [norm_coe_mul_coefficientField]
  have : (((p : E) ^ n : E) : Qp p) = (p : Qp p) ^ n := by simp
  rw [this, norm_pow]
  calc ‖(p : Qp p)‖ ^ n * ‖(z g i : Qp p)‖ ≤ (‖(p : Qp p)‖ / C) * C :=
        mul_le_mul hn.le (h g hg i) (norm_nonneg _) (by positivity)
    _ = ‖(p : Qp p)‖ := div_mul_cancel₀ _ hC.ne'

end
end BoundedScaling
end PhiModuleTheory.X
end
