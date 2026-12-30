import Gln.Motives.WeilConjectures.Dwork.Lifting
import Gln.Motives.WeilConjectures.Dwork.Overconvergent
import Gln.Motives.WeilConjectures.PadicFields.Basic

open Function

noncomputable section
namespace Weil

variable {K σ : Type} [NontriviallyNormedField K] [Fintype σ] {F : Type*} [Field F]

namespace Lifting
variable [L : Lifting K F] {P Q : MvPolynomial σ K} {f : Series K σ} {s t : (σ → F) → K}

variable (P s) in
structure HasValues : Prop extends IsExp L.π P (exponential L.π P) where
  value x : HasSum (fun a ↦ exponential L.π P a * L.τ (∏ v, x v ^ a v)) (s x)

theorem HasValues.unique (hs : L.HasValues P s) (ht : L.HasValues P t) (x) : s x = t x :=
  (hs.value x).unique (ht.value x)

theorem _root_.Weil.IsExp.hasValues (hf : IsExp L.π P f)
    (hs : ∀ x, HasSum (fun a ↦ f a * L.τ (∏ v, x v ^ a v)) (s x)) : L.HasValues P s := by
  obtain rfl := hf.exponential_eq
  exact ⟨hf, hs⟩

theorem _root_.Weil.IsOverconvergent.summable_value (hf : IsOverconvergent f)
    {y : (σ → ℤ) → F} : Summable fun a ↦ ‖f a * L.τ (y a)‖ :=
  hf.eventually_summable.self_of_nhds.of_norm_bounded fun a ↦ by
    simp [mul_le_of_le_one_right, Valued.integer.mem_iff.1]

theorem HasValues.mul (hs : L.HasValues P s) (ht : L.HasValues Q t) (n := 1) [NeZero n] :
    L.HasValues (P + Q.expand n) fun x ↦ s x * t (x ^ n) := by
  refine (hs.kernel n ht.toIsExp).hasValues fun x ↦ ?_
  let term R (x : σ → F) (a : σ → ℤ) := exponential L.π R a * L.τ (∏ v, x v ^ a v)
  have absolute : Summable fun (a, c) ↦ term P x a * term Q (x ^ n) c :=
    summable_mul_of_summable_norm hs.summable_value ht.summable_value
  have products : HasSum (fun (a, c) ↦ term P x (a - n • c) * term Q (x ^ n) c) _ :=
    ((Equiv.prodCongrLeft (.subRight <| n • ·)).hasSum_iff.2
      ((hs.value x).mul (ht.value _) absolute) :)
  refine products.prod_fiberwise fun a ↦ ((hs.hasSum ht.mem a).mul_right _).congr_fun fun c ↦ ?_
  obtain ⟨a, rfl⟩ := add_right_surjective (n • c) a
  by_cases! h : exponential L.π Q c = 0 ∨ exponential L.π P a = 0
  ·
    cases h <;> simp [term, *]
  lift c to σ → ℕ using ht.nonneg c h.1
  lift a to σ → ℕ using hs.nonneg a h.2
  have value (v) : x v ^ (a v + n * c v : ℤ) = x v ^ a v * (x v ^ n) ^ c v := by
    norm_cast
    ring
  simp [term, value, Finset.prod_mul_distrib]
  ring

theorem hasValues_one (h : ∀ v, P.pderiv v = 0 := by simp) : L.HasValues P 1 :=
  (isExp_one h).hasValues fun _ ↦
    (hasSum_ite_eq 0 1).congr_fun (by simp +contextual [Pi.single_apply])

open MvPolynomial

open Nat in
theorem hasValues_monomial (α : K) (β : ℕ) (e : σ →₀ ℕ) (c : F) :
    let u := dworkCoeff (ringChar F) β
    let T := monomial e (α * L.τ c)
    let G := monomial e c
    (fun k ↦ α ^ k * u k) ∈ robba K (0, ·) → L.HasValues (T - β • T ^ ringChar F) fun x ↦
      ∑' k, (L.π * (α * L.τ (G.eval x - G.constantCoeff))) ^ k / k ! * u k := by
  classical
  intro u T G hu
  unfold T G
  obtain rfl | pos := eq_zero_or_pos e
  ·
    simpa [L.τ.map_zero, zero_pow_eq, ite_div, u, dworkCoeff] using! hasValues_one
  let y := L.π * (α * L.τ c)
  let term (k : ℕ) := y ^ k / k ! * u k
  have small : term ∈ robba K (0, ·) := by
    refine radii.eventually_of_mem hu fun _ ↦ .trans (Asymptotics.isBigO_of_le _ fun k ↦ ?_)
    simp only [term, y, mul_pow, mul_div_right_comm, norm_mul, norm_pow]
    grw [L.norm_pow_div_factorial, L.norm_π_lt_one, Valued.integer.mem_iff.1 (L.τ c).2]
    simp
  let line := multiplesHom (σ → ℤ) (e ·)
  have mono : StrictMono line := nsmul_left_strictMono <| by
    simpa [Pi.lt_def, Pi.le_def] using Finsupp.lt_def.1 pos
  let f := extend line term 0
  have on_line (k) : f (line k) = term k := mono.injective.extend_apply ..
  have off_line : support f ⊆ Set.range line :=
    support_extend_zero_subset.trans (Set.image_subset_range ..)
  have converges : IsOverconvergent f := by
    refine ⟨L.growth.move.along small (invFun line) e.degree fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    all_goals obtain ⟨k, rfl⟩ := off_line ha
    ·
      rw [leftInverse_invFun mono.injective]
      simp [↓on_line, line, size, Int.toNat_mul, ← Finset.mul_sum, mul_add, mul_comm,
        e.degree_eq_sum]
    ·
      simpa using mono.monotone k.zero_le
  refine IsExp.hasValues ⟨converges, by simpa [term, u, dworkCoeff] using on_line 0,
    fun v ↦ funext fun a ↦ ?_⟩ fun x ↦ ?_
  ·
    have hp := CharP.ringChar_ne_zero_of_finite F
    let shifted (j : ℕ) := y ^ j * f (a - line j)
    trans a v * shifted 0 - e v * (shifted 1 + β * shifted (ringChar F))
    · simp [nabla, mul_sub, monomial_pow, X_mul_pderiv_monomial, shifted, y, line, Pi.sub_def,
        mul_pow, ← mul_pow_sub_one hp L.π.1, L.π_pow, -pderiv_monomial, -nsmul_eq_mul]
      ring
    obtain ⟨k, rfl⟩ | h := em (a ∈ Set.range line)
    ·
      have shifted_eq (j) : shifted j = y ^ k / k ! * k.descFactorial j * u (k - j) := by
        obtain h | ⟨k, rfl⟩ := (k.lt_or_ge j).imp_right le.dest
        ·
          simp [shifted, not_imp_comm.1 (converges.nonneg _), mono.le_iff_le, h]
        ·
          simp [shifted, on_line, term, ← factorial_mul_descFactorial (j.le_add_right k)]
          field
      obtain - | k := k
      ·
        simp [shifted_eq, pos_of_ne_zero hp]
      rw [← sub_one_add_one hp]
      simp [shifted_eq, line, u, dworkCoeff, ↓succ_descFactorial_succ]
      ring
    ·
      simp [shifted, support_subset_iff'.1 off_line, eq_sub_iff_add_eq, ← map_add, not_exists.1 h]
  ·
    rw [converges.summable_value.of_norm.hasSum_iff,
      ← mono.injective.tsum_eq ((support_mul_subset_left ..).trans off_line)]
    congr with k
    simp [↓on_line, term, y, line, zpow_mul', Finset.prod_pow, eval_monomial,
      constantCoeff_monomial, pos.ne']
    ring

variable {G : MvPolynomial σ F}

theorem Lifts.exists_hasValues (hP : L.Lifts P G) (hQ : L.Lifts Q G) :
    ∃ s, L.HasValues (P - Q) s := by
  obtain ⟨R, eq, reduction⟩ := hP.add hQ.neg
  rw [sub_eq_add_neg, ← eq, R.as_sum]
  induction R.support using Finset.cons_induction with
  | empty => exact ⟨1, hasValues_one⟩
  | cons e S _ ih =>
  let α := (R.coeff e).1
  have lt : ‖α‖ < 1 := by
    simp [α, ← residue_eq_zero_iff_norm_lt_one, ← coeff_map, reduction]
  have value := L.hasValues_monomial α 0 e 1 <| mem_robba_of_norm_le
    (by simp [mul_le_of_le_one_right, IsUltrametricDist.norm_natCast_le_one]) lt
  obtain ⟨_, ih⟩ := ih
  exact ⟨_, by simpa [↓Finset.sum_cons] using value.mul ih⟩

theorem Lifts.hasValues_congr (hP : L.Lifts P G) (hQ : L.Lifts Q G) {u}
    (hu : L.HasValues (Q - Q.expand (Nat.card F)) u) :
    L.HasValues (P - P.expand (Nat.card F)) u := by
  cases nonempty_fintype F
  obtain ⟨s, hs⟩ := hP.exists_hasValues hQ
  obtain ⟨t, ht⟩ := hQ.exists_hasValues hP
  have inv (x) : s x * t x = 1 := by simpa using (hs.mul ht).unique hasValues_one x
  simpa [mul_assoc, inv, Pi.pow_def, FiniteField.pow_card] using (hu.mul hs).mul ht (Nat.card F)

theorem exists_hasValues_teichmuller : ∃ χ : F → K, ∀ {σ : Type} [Fintype σ] {e : σ →₀ ℕ} {c P},
    let G := monomial e c
    L.Lifts P G →
      L.HasValues (P - P.expand (Nat.card F)) fun x ↦ χ (G.eval x - G.constantCoeff) := by
  cases nonempty_fintype F
  let p := ringChar F
  obtain ⟨k, hp, hk⟩ := FiniteField.card F p
  have estimate (j) : ‖(dworkCoeff p 1 j : K)‖ ≤ ‖(p : K)‖ ^ (j / (p * 2)) := by
    obtain ⟨w, hw⟩ := pow_dvd_dworkCoeff (j.mul_div_le (p * 2))
    simp [hw, mul_le_of_le_one_right, IsUltrametricDist.norm_natCast_le_one]
  have converges : (dworkCoeff p 1 · : ℕ → K) ∈ robba K (0, ·) :=
    L.growth.move.along (mem_robba_of_norm_le estimate (L.norm_natCast_lt_one.2 dvd_rfl)) id (p * 2)
      fun j ↦ by grind [Nat.lt_mul_div_succ j (mul_pos hp.pos two_pos)]
  let θ (y : F) := ∑' j, (L.π * L.τ y : K) ^ j / j.factorial * dworkCoeff p 1 j
  refine ⟨fun y ↦ ∏ i ∈ .range k, θ (y ^ p ^ i), fun {_ _ e c _} h ↦ ?_⟩
  let m := monomial e (L.τ c).1
  have lifts : L.Lifts m (monomial e c) := ⟨monomial e (L.τ c), by simp [m, L.residue_τ]⟩
  have power : m.expand (Nat.card F) = m ^ p ^ (k : ℕ) := by
    simp [m, monomial_pow, ← hk, ← Subring.coe_pow, ← map_pow, FiniteField.pow_card]
  refine h.hasValues_congr lifts ?_
  rw [power]
  induction (k : ℕ) with
  | zero => simpa using! hasValues_one
  | succ l ih =>
    simpa [θ, m, Finset.prod_range_succ, ← monomial_pow, pow_succ, pow_mul, sub_pow_char_pow]
      using! ih.mul (L.hasValues_monomial 1 1 (p ^ l • e) (c ^ p ^ l) (by simpa))

theorem exists_addChar : ∃ χ : AddChar F K,
    ∀ {σ : Type} [Fintype σ] {P} {G : MvPolynomial σ F}, L.Lifts P G →
      L.HasValues (P - P.expand (Nat.card F)) fun x ↦ χ (G.eval x - G.constantCoeff) := by
  obtain ⟨χ, value⟩ := L.exists_hasValues_teichmuller
  refine ⟨⟨χ, ?_, fun y y' ↦ ?_⟩, fun {_ _ P G} h ↦ ?_⟩
  ·
    simpa using (value (L.lifts (monomial 0 0))).unique (hasValues_one nofun) ![]
  ·
    let T := monomial (R := F) (.single () 1)
    have lifts y := L.lifts (T y)
    have sum : L.Lifts _ (T (y + y')) := map_add T .. ▸ (lifts y).add (lifts y')
    have product := (value (lifts y)).mul (value (lifts y'))
    rw [expand_one_apply, ← add_sub_add_comm, ← map_add] at product
    simpa [eval_monomial, constantCoeff_monomial] using (value sum).unique product 1
  induction G using induction_on' generalizing P with
  | monomial => exact value h
  | add G G' ih ih' =>
    exact h.hasValues_congr ((L.lifts G).add (L.lifts G')) <| by
      simpa [add_sub_add_comm, AddChar.map_add_eq_mul, -AddChar.coe_mk] using!
        (ih (L.lifts G)).mul (ih' (L.lifts G'))

theorem Lifts.isExp (r s) (hP : L.Lifts P G) (hQ : L.Lifts Q G) :
    let R := P.expand (Nat.card F ^ r) - Q.expand (Nat.card F ^ s)
    IsExp L.π R (exponential L.π R) := by
  obtain ⟨_, value⟩ := L.exists_addChar
  have power {R S H} (hR : L.Lifts R H) (hS : L.Lifts S H) (k) :
      ∃ t, L.HasValues (R - S.expand (Nat.card F ^ k) : MvPolynomial σ K) t := by
    induction k with
    | zero => simpa using hR.exists_hasValues hS
    | succ k ih =>
      obtain ⟨_, ih⟩ := ih
      exact ⟨_, by simpa [pow_succ, expand_mul] using ih.mul (value hS) (Nat.card F ^ k)⟩
  obtain ⟨_, first⟩ := power hP.neg hP.neg r
  obtain ⟨_, second⟩ := power hP hQ s
  simpa [neg_add_eq_sub] using (first.mul second).toIsExp

end Weil.Lifting
