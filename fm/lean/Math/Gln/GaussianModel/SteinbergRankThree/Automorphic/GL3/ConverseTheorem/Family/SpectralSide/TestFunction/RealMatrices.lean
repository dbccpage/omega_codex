import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.TestFunction.Iwahori

noncomputable section
namespace AutomorphicGLn.Family.Spectral
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField MeasureTheory ComplexConjugate

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {n p₀ p₁ : ℕ} {ψ : AddChar (Adele k) Circle}
  {q : ℕ} {a c g u κ : G k n}

variable (k n) in
def RealIntegralMatrices : Subgroup (G k n) := real k n ⊓ PrincipalCongruenceAdelic k n 1

structure IsRealReps (p₀ q : ℕ) (s : Finset (G k n)) : Prop where
  mem : ∀ c ∈ s, c ∈ RealIntegralMatrices k n
  cover : ∀ a ∈ RealIntegralMatrices k n, ∃ c ∈ s, a⁻¹ * c ∈ Iwahori k n p₀ q
  unique : ∀ a ∈ s, ∀ c ∈ s, a⁻¹ * c ∈ Iwahori k n p₀ q → a = c

section
omit [IsImaginaryQuadratic k]

theorem isInt_of_mem_principalCongruenceAdelic (h : g ∈ PrincipalCongruenceAdelic k n q) (i j) : IsInt (g i j) := isInt_of_mem_maximalCompact (principalCongruence_le_maximalCompact _ h) i j

variable (k n) in
theorem exists_realReps (hp : p₀ ≠ 0) (hq : q ≠ 0) : ∃ s : Finset (G k n), IsRealReps p₀ q s ∧ s.card ≤ (p₀ * q) ^ (n * n) := by
  classical
  have : NeZero (p₀ * q) := ⟨mul_ne_zero hp hq⟩
  let X := RealIntegralMatrices k n ⧸ (Iwahori k n p₀ q).subgroupOf (RealIntegralMatrices k n)
  have eq (x y : X) (h : x.out.1⁻¹ * y.out.1 ∈ Iwahori k n p₀ q) : x = y := by
    rw [← x.out_eq', ← y.out_eq']
    exact QuotientGroup.eq.2 h
  choose z hz using fun (x : X) i j => exists_int_sub_isMul (x := x.out.1 i j)
    (by obtain ⟨a, e⟩ := x.out.2.1; rw [← e]; exact (a i j).2) (isInt_of_mem_principalCongruenceAdelic x.out.2.2 i j) this.1
  have inj : Function.Injective fun (x : X) i j => (z x i j : ZMod (p₀ * q)) := fun x y h => by
    have m : x.out.1⁻¹ * y.out.1 ∈ PrincipalCongruenceAdelic k n 1 := (x.out⁻¹ * y.out).2.2
    refine eq x y (principalCongruenceAdelic_le_Iwahori (dvd_mul_right p₀ q) (dvd_mul_left _ _) ⟨m.1, m.2.1, fun i j => ?_⟩)
    rw [Units.val_mul, ← x.out.1.inv_mul, ← mul_sub, Matrix.mul_apply]
    refine .sum fun l _ => .mul_left ?_ (isInt_of_mem_principalCongruenceAdelic (inv_mem x.out.2.2) i l)
    obtain ⟨t, e⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ h l j)
    have e' := congrArg (Int.cast (R := Adele k)) e
    convert ((hz y l j).sub (hz x l j)).add ((isMul_self (p₀ * q)).mul_right (isInt_intCast t)) using 1
    rw [Matrix.sub_apply]
    push_cast at e' ⊢
    linear_combination e'
  have := Fintype.ofInjective _ inj
  refine ⟨Finset.univ.image fun x : X => x.out.1, ⟨?_, fun a ha => ?_, ?_⟩, ?_⟩
  · exact Finset.forall_mem_image.2 fun x _ => x.out.2
  · have h := QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk ⟨a, ha⟩ : X)).symm
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk ⟨a, ha⟩ : X)), h⟩
  · exact Finset.forall_mem_image.2 fun x _ => Finset.forall_mem_image.2 fun y _ h => by rw [eq x y h]
  · refine Finset.card_image_le.trans ((Fintype.card_le_of_injective _ inj).trans ?_)
    simp [pow_mul]

theorem isRealMod_congr (h : ∀ i j : Fin n, i.1 + 1 = n → ∀ v, below v ∣ q → (a i j).2 v = (g i j).2 v) :
    IsRealMod q a ↔ IsRealMod q g := by
  refine forall₃_congr fun i j hi => exists_congr fun x => and_congr_right fun _ => forall₂_congr fun v hv => ?_
  rw [Prod.snd_sub, fin_sub_apply, h i j hi v hv, Prod.snd_sub, fin_sub_apply]

theorem isRealMod_translate (c : GL (Fin n) ℂ) (hu : u ∈ Uni k n) : IsRealMod q (atInfinity c * (u * κ)) ↔ IsRealMod q κ := by
  refine isRealMod_congr fun i j hi v _ => ?_
  rw [(agree_some_iff (a := atInfinity c * (u * κ)) (b := u * κ) (v := v)).2 (by simp) i j,
    mul_apply_of_mem_Mir (Uni_le_Mir hu) κ hi]

end

theorem isRealMod_mul (h : IsRealMod q g) (hc : c ∈ RealIntegralMatrices k n) : IsRealMod q (g * c) := by
  intro i j hi
  choose x hx le using fun l => h i l hi
  refine ⟨∑ l, x l * c l j, sum_mem fun l _ => mul_mem (hx l) (mem_real_iff.1 hc.1 l j), fun v hv => ?_⟩
  rw [Units.val_mul, Matrix.mul_apply, ← Finset.sum_sub_distrib, Prod.snd_sum, fin_sum_apply]
  refine Valued.v.map_sum_le fun l _ => ?_
  rw [← sub_mul, Prod.snd_mul, fin_mul_apply, map_mul]
  exact mul_le_of_le_of_le_one (le l v hv) (isInt_of_mem_principalCongruenceAdelic hc.2 l j v)

theorem isRealMod_of_mem (h : κ ∈ Iwahori k n p₀ q) : IsRealMod q κ := fun i j hi =>
  ⟨_, mem_real_iff.1 (real k n).one_mem i j, fun v _ => h.2.2 i j hi v⟩

omit [IsImaginaryQuadratic k] in
theorem real_val_le_pow {x : Adele k} (h : x ∈ realAdeles k) {v w : Place k} (e : below w = below v) {j : ℕ}
    (le : Valued.v (x.2 v) ≤ Valued.v (((below v ^ j : ℕ) : Adele k).2 v)) :
    Valued.v (x.2 w) ≤ Valued.v (((below v ^ j : ℕ) : Adele k).2 w) := by
  by_cases h0 : x.2 v = 0
  · simp [real_eq_zero h h0 e]
  obtain ⟨l, hl⟩ := exists_real_ord h h0
  have key (w : Place k) (e : below w = below v) :
      Valued.v (x.2 w) ≤ Valued.v (((below v ^ j : ℕ) : Adele k).2 w) ↔ j ≤ l := by
    rw [hl w e, Nat.cast_pow, Prod.pow_snd, fin_pow_apply, map_pow, ← zpow_natCast]
    exact zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 (val_natCast_ne_zero (prime_below v).ne_zero w))
      (val_natCast_lt_one_iff.2 e.dvd)
  exact (key w e).2 ((key v rfl).1 le)

theorem exists_real_agree {v : Place k} (hv : bar v ≠ v) (hκ : κ ∈ PrincipalCongruenceAdelic k n 1) :
    ∃ ρ ∈ RealIntegralMatrices k n, (∀ i j, (ρ i j).2 v = (κ i j).2 v) ∧ ∀ i j w, below w ≠ below v → ((ρ.1 - 1) i j).2 w = 0 := by
  classical
  obtain ⟨f, -, h1, h2⟩ := exists_realLift hv
  have self (a) : f a = idem {w | under w = below v} * f a := by rw [← h2 _ (h1 a).1, (h1 a).2]
  have fst (a) : (f a).1 = 0 := by rw [self]; simp [under, (prime_below v).ne_zero.symm]
  have snd (a w) (h : below w ≠ below v) : (f a).2 w = 0 := by rw [self]; simp [under, h]
  have int (a) (h : Valued.v a ≤ 1) : IsInt (f a) := fun w => by
    by_cases e : below w = below v
    · simpa using real_val_le_pow (h1 a).1 e (j := 0) (by simpa [(h1 a).2])
    · simp [snd a w e]
  let L : G k n →* Matrix (Fin n) (Fin n) (Adele k) :=
    { toFun g := 1 + .of fun i j => f (compAt v ((g.1 - 1) i j))
      map_one' := Matrix.ext fun i j => by simp
      map_mul' a b := by
        rw [show ∀ A B : Matrix (Fin n) (Fin n) (Adele k), (1 + A) * (1 + B) = 1 + (A + B + A * B) from fun A B => by noncomm_ring]
        congr 1
        refine Matrix.ext fun i j => ?_
        simp only [Matrix.of_apply, mul_sub_one_apply, map_add, map_sum, map_mul, Matrix.add_apply, Matrix.mul_apply] }
  have entry (g i j) : L.toHomUnits g i j = (1 : G k n) i j + f (compAt v ((g.1 - 1) i j)) := rfl
  have int' (g) (h : g ∈ PrincipalCongruenceAdelic k n 1) (i j) : IsInt (L.toHomUnits g i j) :=
    (isInt_of_mem_maximalCompact (one_mem _) i j).add (int _ (isInt_sub_one h i j v))
  refine ⟨L.toHomUnits κ, ⟨mem_real_iff.2 fun i j => ?_, mem_principalCongruenceAdelic_one.2 ⟨?_, forall_hasOrder_iff.2 ⟨int' κ hκ, ?_⟩⟩⟩,
    fun i j => ?_, fun i j w h => ?_⟩
  · exact add_mem (mem_real_iff.1 (real k n).one_mem i j) (h1 _).1
  · rw [← map_one (infPart (k := k)), ← agree_none_iff]
    intro i j
    rw [entry, Prod.fst_add, fst, add_zero]
  · rw [← map_inv]
    exact int' _ (inv_mem hκ)
  · rw [entry, Prod.snd_add, fin_add_apply, (h1 _).2]
    simp [compAt_apply]
  · rw [Matrix.sub_apply, entry, Units.val_one, add_sub_cancel_left, snd _ w h]

theorem exists_real_mul_mem (hp : p₀.Prime) (h₁ : Splits k p₁) (ne : p₀ ≠ p₁) {j : ℕ} (hκ : κ ∈ Iwahori k n p₀ 1)
    (h : IsRealMod (p₁ ^ j) κ) : ∃ c ∈ RealIntegralMatrices k n, κ * c ∈ Iwahori k n p₀ (p₁ ^ j) := by
  obtain ⟨v, rfl, hv⟩ := h₁
  obtain ⟨ρ, hρ, same, away⟩ := exists_real_agree hv hκ.1
  have m : ρ ∈ Iwahori k n p₀ 1 := principalCongruenceAdelic_le_Iwahori dvd_rfl (one_dvd _) ⟨hρ.2.1, hρ.2.2.1, fun i l w => by
    by_cases e : below w = below v
    · rw [val_natCast_eq_one_iff.2 (by rw [e, Nat.prime_dvd_prime_iff_eq (prime_below v) hp]; exact ne.symm)]
      exact isInt_sub_one hρ.2 i l w
    · rw [away i l w e]; simp⟩
  have m' := mul_mem hκ (inv_mem m)
  refine ⟨ρ⁻¹, inv_mem hρ, m'.1, m'.2.1, fun i i' hi => ?_⟩
  rw [Units.val_mul, ← ρ.mul_inv, ← sub_mul, Matrix.mul_apply]
  refine .sum fun l _ => .mul_right (fun w => ?_) (isInt_of_mem_principalCongruenceAdelic (inv_mem m).1 l i')
  by_cases hw : below w ∣ below v ^ j
  · have e := (Nat.prime_dvd_prime_iff_eq (prime_below w) (prime_below v)).1 ((prime_below w).dvd_of_dvd_pow hw)
    obtain ⟨x, hx, le⟩ := h i l hi
    rw [Matrix.sub_apply, ← sub_sub_sub_cancel_right _ _ x, Prod.snd_sub, fin_sub_apply]
    refine Valued.v.map_sub_le (le w hw) (real_val_le_pow (sub_mem (mem_real_iff.1 hρ.1 i l) hx) e ?_)
    rw [Prod.snd_sub, fin_sub_apply, same]
    exact le v (e.symm.dvd.trans hw)
  · rw [val_natCast_eq_one_iff.2 hw]
    exact (isInt_of_mem_principalCongruenceAdelic hκ.1 i l).sub (isInt_of_mem_principalCongruenceAdelic hρ.2 i l) w

end AutomorphicGLn.Family.Spectral
