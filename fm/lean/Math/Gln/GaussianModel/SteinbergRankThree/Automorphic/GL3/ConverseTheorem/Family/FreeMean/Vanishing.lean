import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.FreeMean.Shintani
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.FreeMean.Period
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke.Commutativity

noncomputable section
namespace AutomorphicGLn.Family.Free
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse MvPolynomial Function NumberField
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {ψ : AddChar (Adele k) Circle} {f : G k n → ℂ} {v : Place k}
  {B B' : Poly k} {a a' : Power k →₀ ℕ}

theorem unram_monomial : Unram (monomial a 1) f ↔ ∀ x ∈ a.support, Fixed (congruence n {x.1} 0) f := by
  rw [Unram, vars_monomial one_ne_zero]

theorem right_act {κ : G k n} (hκ : ∀ v, HasOrder κ v 0) (h : right κ f = f) (un : Unram B f) : right κ (act B f) = act B f := by
  have hX (v j) (f : G k n → ℂ) (h : right κ f = f) (un : Fixed (congruence n {v} 0) f) : right κ (heckeX v j f) = heckeX v j f := by
    induction j using Nat.strong_induction_on generalizing f with | _ j ih
    have hT (j) : right κ (heckeT v j f) = heckeT v j f := by rw [← heckeT_right un (hκ v), h]
    rw [heckeX]; ext g
    simp only [right, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply]
    exact congrArg₂ (_ • · - ·) (congrFun (hT j) g) (Finset.sum_congr rfl fun i _ => congrFun (ih i i.2 _ (hT _) (fixed_heckeT un _ _)) g)
  have key (a) (un : Unram (monomial a 1) f) : right κ (act (monomial a 1) f) = act (monomial a 1) f := by
    induction a using monomial_induction with
    | zero => simpa
    | step x a ih =>
      have hx := unram_monomial.1 un x (by simp)
      have ha : Unram (monomial a 1) f := unram_monomial.2 fun y hy => unram_monomial.1 un y (by simp at hy; simp [hy])
      rw [monomial_step, act_mul (by simpa [Unram, -Prod.forall] using hx) ha, act_X]
      exact hX _ _ _ (ih ha) (fixed_act hx _)
  rw [eq_sum_smul B, act_sum]; ext g
  simp only [right, Finset.sum_apply, act_smul, Pi.smul_apply]
  exact Finset.sum_congr rfl fun a ha => congrArg _ (congrFun (key a fun x hx => un x
    (support_subset_vars_of_mem_support ha (by rwa [vars_monomial one_ne_zero] at hx))) g)

structure Nice (f : G k n → ℂ) : Prop where
  cont : Continuous f
  cpt : CompactMod (Uni k n) f
  real : Fixed (real k n ⊓ Kmax k n : Subgroup (G k n)) f

theorem Nice.act (h : Nice f) (un : Unram B f) : Nice (act B f) :=
  ⟨continuous_act h.cont B, h.cpt.act B, fun κ hκ => congrFun (right_act hκ.2.2 (funext (h.real κ hκ)) un)⟩

theorem det_of_agree {g g' : G k n} (h : Agree g g' (some v)) : g.1.det.2 v = g'.1.det.2 v := by
  rw [← compAt_apply, ← compAt_apply, RingHom.map_det, RingHom.map_det]
  exact congrArg _ (Matrix.ext h)

variable [IsImaginaryQuadratic k]

theorem below_eq_iff {w : Place k} : below w = below v ↔ w = v ∨ w = bar v :=
  ⟨eq_or_eq_bar, by rintro (rfl | rfl) <;> simp⟩

theorem mem_vars_normal_mul {x : Power k} (h : x ∈ (normal (monomial a 1) * monomial a' 1).vars) :
    x ∈ a.support ∨ x ∈ a'.support := by
  rw [← vars_monomial (one_ne_zero (α := ℂ)), ← vars_monomial (one_ne_zero (α := ℂ))]
  exact (Finset.mem_union.1 (vars_mul _ _ h)).imp_left (vars_normal_subset _ ·)

theorem exists_ideles (hd : ¬(below v : ℤ) ∣ discr k) {P : Finset (Place k)} (hP : ∀ w, w ∈ P ↔ below w = below v) {p : Pos}
    (hp : p.1 = below v) : ∃ ϖ : Place k → (Adele k)ˣ, (∀ w ∈ P, IsPrimeIdele w (ϖ w)) ∧ ∀ f : G k n → ℂ, Nice f →
      ∀ (x : Fin n → ℝ) (d : Fin n → Pos) (l : Fin n → ℤ),
      f (torus fun i => realUnit k (x i) (d i * p ^ l i)) = f (torus fun i => realUnit k (x i) (d i) * (∏ w ∈ P, ϖ w) ^ l i) := by
  have ex (w : Place k) : ∃ ϖ : (Adele k)ˣ, ϖ.1.1 = 1 ∧ ∀ u, ϖ.1.2 u = if u = w then (below v : Adele k).2 u else 1 := by
    have ev := Filter.eventually_cofinite_ne w
    have : IsUnit (mkAdele 1 (fun u => if u = w then (below v : Adele k).2 u else 1) (ev.mono fun u h => by simp [h])) := by
      refine adele_isUnit_iff.2 ⟨one_ne_zero, fun u => ?_, ev.mono fun u h => by simp [h]⟩
      rw [mkAdele_snd]; split_ifs
      exacts [(Valuation.ne_zero_iff _).1 (val_natCast_ne_zero (prime_below v).ne_zero u), one_ne_zero]
    exact ⟨this.unit, rfl, fun _ => rfl⟩
  choose ϖ h1 h2 using ex
  refine ⟨ϖ, fun w hw => ⟨h1 w, fun u h => by simp [h2, h], ?_⟩, fun f hf x d l => ?_⟩
  · rw [h2, ite_eq_left rfl, ← (hP w).1 hw]; exact val_below_of_unramified (by rwa [(hP w).1 hw])
  have e1 : (∏ w ∈ P, ϖ w).1.1 = 1 := by simp [Prod.fst_prod, h1]
  have e2 (u) : (∏ w ∈ P, ϖ w).1.2 u = if below u = below v then (below v : Adele k).2 u else 1 := by
    simp only [Units.coe_prod, Prod.snd_prod, fin_prod_apply, h2, Finset.prod_ite_eq, hP]
  generalize ∏ w ∈ P, ϖ w = π at e1 e2
  have re : π.1 ∈ realAdeles k := by
    convert add_mem (one_mem _) (mul_mem (idem_mem_realAdeles (k := k) {below v}) (sub_mem (natCast_mem _ (below v)) (one_mem _)))
    refine adele_ext (by simp [e1, under, (prime_below v).ne_zero.symm]) fun u => ?_
    by_cases c : below u = below v <;> simp [e2, under, c]
  obtain ⟨u, hu⟩ : ∃ u, realUnit k 0 p = π * u := ⟨π⁻¹ * _, (mul_inv_cancel_left _ _).symm⟩
  have mem : (torus fun _ => u) ∈ real k 1 ⊓ Kmax k 1 := by
    refine ⟨torus_mem_real.2 fun _ => ?_, torus_mem_maximalCompact_iff.2 fun _ => ⟨?_, fun w => ?_⟩⟩
    · rw [eq_inv_mul_of_mul_eq hu.symm]; exact mul_mem (inv_mem_realAdeles re) (realUnit_mem_realAdeles _ _)
    · simpa [realUnit_val, e1] using congrArg (‖·.1.1‖) hu.symm
    have := congrArg (fun t : (Adele k)ˣ => Valued.v (t.1.2 w)) hu.symm
    simp only [realUnit_val, hp, Rat.cast_natCast, map_natCast (principal k), Units.val_mul, Prod.snd_mul, fin_mul_apply, map_mul, e2] at this
    split_ifs at this with c
    · exact (mul_eq_left₀ (val_natCast_ne_zero (prime_below v).ne_zero w)).1 this
    · rwa [val_natCast_eq_one_iff.2 (mt (Nat.prime_dvd_prime_iff_eq (prime_below w) (prime_below v)).1 c), map_one, one_mul] at this
  have mem' (i) : torus ((fun _ => u) ^ l i) ∈ real k 1 ⊓ Kmax k 1 := by rw [map_zpow]; exact zpow_mem mem _
  have mul (x) (d d' : Pos) : realUnit k x (d * d') = realUnit k x d * realUnit k 0 d' := Units.ext (by simp [realUnit_val])
  have pow (l : ℤ) : realUnit k 0 (p ^ l) = realUnit k 0 p ^ l := map_zpow (MonoidHom.mk' _ (mul 0)) p l
  rw [← hf.real (torus fun i => u ^ l i) ⟨torus_mem_real.2 fun i => torus_mem_real.1 (mem' i).1 0,
    torus_mem_maximalCompact_iff.2 fun i => torus_mem_maximalCompact_iff.1 (mem' i).2 0⟩ (torus fun i => _ * π ^ l i), ← map_mul]
  congr 2; funext i
  simp only [mul, pow, hu, mul_zpow, Pi.mul_apply, mul_assoc]

omit [IsImaginaryQuadratic k] in
theorem val_realUnit (x : ℝ) {d : Pos} (unit : padicValRat (below v) d.1 = 0) : Valued.v ((realUnit k x d).1.2 v) = 1 := by
  rw [realUnit_val]
  obtain ⟨d, pos⟩ := d
  dsimp only at unit ⊢
  have := Fact.mk (prime_below v)
  have n0 : d.num.natAbs ≠ 0 := by positivity
  have e : padicValNat (below v) d.num.natAbs = padicValNat (below v) d.den := by
    rw [padicValRat_def, padicValInt] at unit; omega
  have iff : below v ∣ d.num.natAbs ↔ below v ∣ d.den := by
    rw [dvd_iff_padicValNat_ne_zero n0, dvd_iff_padicValNat_ne_zero d.den_nz, e]
  have nd : ¬below v ∣ d.den := fun h => (prime_below v).ne_one (Nat.eq_one_of_dvd_coprimes d.reduced (iff.2 h) h)
  have e : d * d.den = (d.num.natAbs : ℕ) := by simp [abs_of_pos, pos]
  have := congrArg (fun q : ℚ => Valued.v ((principal k q).2 v)) e
  simp only [Rat.cast_mul, Rat.cast_natCast, map_mul, map_natCast (principal k), Prod.snd_mul, fin_mul_apply] at this
  rwa [val_natCast_eq_one_iff.2 nd, val_natCast_eq_one_iff.2 (mt iff.1 nd), mul_one] at this

omit [IsImaginaryQuadratic k] in
theorem term_shift {p : Pos} {q : ℕ} (hp : p.1 = q) (f : G k n → ℂ) (d : Fin n → Pos) (l : Fin n → ℤ) (x) :
    term f (fun i => d i * p ^ l i) x = (q : ℂ) ^ (-∑ i, l i * (2 * i.1 + 1 - n)) *
      f (torus fun i => realUnit k (x i) (d i * p ^ l i)) * (∏ i, (Real.exp (x i) / (d i).1) ^ (2 * i.1 + 1 - n : ℤ) : ℝ) := by
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast (hp ▸ p.2).ne'
  rw [term, mul_right_comm, mul_comm]
  refine congrArg (· * _) ?_
  have e (f : Fin n → ℤ) (s : Finset (Fin n)) : (q : ℂ) ^ (∑ i ∈ s, f i) = ∏ i ∈ s, (q : ℂ) ^ f i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, zpow_add₀ q0, ih]
  rw [← Finset.sum_neg_distrib, e]
  push_cast
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← neg_mul, zpow_mul, ← mul_zpow]
  congr 1
  simp [hp]; ring

theorem flickerIntegral₂_normal_mul_eq_zero_local (hf : Nice f) (hd : ¬(below v : ℤ) ∣ discr k)
    (hW : ∀ w, below w = below v → IsWhittakerAt w ψ f)
    (row : ∀ g, f g ≠ 0 → ∀ w, below w = below v → ∀ i j : Fin n, i.1 + 1 = n → Divides w 0 (g i j)) {l : ℕ}
    (det : ∀ g, f g ≠ 0 → WithZero.exp (-l : ℤ) ≤ Valued.v (g.1.det.2 (bar v)))
    (ha : ∀ x ∈ a.support, below x.1 = below v) (ha' : ∀ x ∈ a'.support, below x.1 = below v)
    (le : l + expo (bar v) a' + expo (bar v) a ≤ n) (lt : l + expo (bar v) a' < expo v a) :
    flickerIntegral₂ (act (normal (monomial a 1) * monomial a' 1) f) = 0 := by
  have nice := hf.act (B := normal (monomial a 1) * monomial a' 1) fun x hx => (hW _ ((mem_vars_normal_mul hx).elim (ha x) (ha' x))).fixed
  have hP (w) : w ∈ ({v, bar v} : Finset _) ↔ below w = below v := by simp [below_eq_iff]
  have sq : ∏ w ∈ {v, bar v}, ((√(ResidueFieldSize w) : ℝ) : ℂ) = below v := by
    by_cases e : bar v = v
    · simp [e, norm_eq_below_sq_of_inert e hd]
    · rw [Finset.prod_pair (Ne.symm e), placeNorm_conj, ← Complex.ofReal_mul, Real.mul_self_sqrt (placeNorm_pos₈ v).le, norm_eq_below_of_split e]; simp
  generalize ({v, bar v} : Finset _) = P at hP sq
  obtain ⟨p, hp⟩ : ∃ p : Pos, p.1 = below v := ⟨⟨below v, mod_cast (prime_below v).pos⟩, rfl⟩
  obtain ⟨ϖ, hϖ, H⟩ := exists_ideles (n := n) hd hP hp
  refine flickerIntegral₂_eq_zero_of_local nice.cont nice.cpt (prime_below v) hp fun x d unit => ?_
  have key := local_period_eq_zero (t := fun i => realUnit k (x i) (d i)) hϖ
    (fun w hw i => val_realUnit (x i) (by rw [(hP w).1 hw]; exact unit i)) (fun w => (hP w).trans below_eq_iff)
    (fun w hw => hW w ((hP w).1 hw)) (fun g h w hw => row g h w ((hP w).1 hw)) det
    (fun x hx => (hP _).2 (ha x hx)) (fun x hx => (hP _).2 (ha' x hx)) le lt
  rw [sq] at key
  simp only [term_shift hp, H _ nice, tsum_mul_right, key, zero_mul]

theorem flickerIntegral₂_normal_mul_eq_zero (hf : Nice f) (hd : ¬(below v : ℤ) ∣ discr k) (hW : ∀ w, below w = below v → IsWhittakerAt w ψ f)
    (row : ∀ g, f g ≠ 0 → ∀ i j : Fin n, i.1 + 1 = n → IsInt (g i j)) {l : ℕ}
    (det : ∀ g, f g ≠ 0 → WithZero.exp (-l : ℤ) ≤ Valued.v (g.1.det.2 (bar v)))
    (un : ∀ x, x ∈ a.support ∨ x ∈ a'.support → Fixed (congruence n {x.1} 0) f)
    (le : l + expo (bar v) a' + expo (bar v) a ≤ n) (lt : l + expo (bar v) a' < expo v a) :
    flickerIntegral₂ (act (normal (monomial a 1) * monomial a' 1) f) = 0 := by
  have cut (a : Power k →₀ ℕ) : ∃ b c, a = b + c ∧ b.support ⊆ a.support ∧ c.support ⊆ a.support ∧
      (∀ x ∈ b.support, below x.1 = below v) ∧ ∀ x ∈ c.support, ¬below x.1 = below v :=
    ⟨_, _, (a.filter_add_filter_not (below ·.1 = below v)).symm, by simp⟩
  obtain ⟨b, c, rfl, sb, sc, hb, hc⟩ := cut a
  obtain ⟨b', c', rfl, sb', sc', hb', hc'⟩ := cut a'
  have z : expo v c = 0 := Nat.eq_zero_of_not_pos fun h => by obtain ⟨x, hx, rfl⟩ := exponent_pos_iff.1 h; exact hc x hx rfl
  simp only [map_add, z] at le lt
  have u1 : Unram (normal (monomial b 1) * monomial b' 1) f := fun x hx => un x ((mem_vars_normal_mul hx).imp (sb ·) (sb' ·))
  have u2 : Unram (normal (monomial c 1) * monomial c' 1) f := fun x hx => un x ((mem_vars_normal_mul hx).imp (sc ·) (sc' ·))
  have away (x : Power k) (hx : x ∈ vars (normal (monomial c 1) * monomial c' 1)) : ¬below x.1 = below v :=
    (mem_vars_normal_mul hx).elim (hc x) (hc' x)
  rw [normal_monomial_add fun x hx => Finsupp.notMem_support_iff.1 fun h => hc _ h (by simpa using hb x hx),
    show monomial (b' + c') (1 : ℂ) = monomial b' 1 * monomial c' 1 by simp, mul_mul_mul_comm, act_mul u1 u2]
  generalize normal (monomial c 1) * monomial c' 1 = B at u2 away
  have near (g) (h : act B f g ≠ 0) : ∃ g', f g' ≠ 0 ∧ ∀ w, below w = below v → Agree g g' (some w) := by
    obtain ⟨S, c, e, hS, -⟩ := act_eq_sum n B
    rw [e] at h
    obtain ⟨s, hs, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    refine ⟨_, right_ne_zero_of_mul h, fun w hw => ?_⟩
    have := (hS s hs).1 (some w) (by rintro ⟨x, hx, ⟨⟩⟩; exact away x hx hw)
    simpa only [inv_one, mul_one] using (Agree.rfl (g := g)).mul this.symm.inv
  refine flickerIntegral₂_normal_mul_eq_zero_local (l := l) (hf.act u2) hd (fun w hw => whittakerAt_act (hW w hw) B)
    (fun g h w hw i j e => ?_) (fun g h => ?_) hb hb' (by omega) (by omega) <;> obtain ⟨g', h, ag⟩ := near g h
  · rw [Divides, ag w hw i j]; exact isInt_iff_divides.1 (row g' h i j e) w
  · rw [det_of_agree (ag _ (below_bar v))]; exact det g' h

end AutomorphicGLn.Family.Free
