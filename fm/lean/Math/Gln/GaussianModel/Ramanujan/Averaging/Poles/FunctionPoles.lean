import Gln.GaussianModel.Ramanujan.Averaging.Poles.NoetherNormalisation
import Gln.GaussianModel.Ramanujan.Averaging.Poles.CoordinateCriterion
import Gln.GaussianModel.Ramanujan.Variety.Smooth.FrobeniusPowerBases
import Gln.GaussianModel.Ramanujan.Variety.Dimension.IntegralVarieties
import Gln.GaussianModel.Ramanujan.Sheaf.SaturatedModules

namespace RamanujanBound.Average.Poles

open Variety Filter Submodule

variable {k K F : Type} [Field k] [Field K] [Field F] [Algebra k K] [Algebra K F] {P : Variety k} {T : Set P.Point} {z : P.Point} {g h l : P.G}
  {a : P.A} {f f' : F}

theorem le_pow_of_frobenius {A : ℕ → Submodule K F} {S : Submodule K F} {p M L a B r : ℕ} (mul : ∀ a b, A a * A b ≤ A (a + b))
    (pow : ∀ a r, A a ^ r ≤ A (r * a)) (hS : S ≤ A 1) (hp : 1 < p) (frob : ∀ e m, S ^ p ^ e * A (p ^ e * m) ≤ A (m + 1) ^ p ^ e) (pos : 0 < M)
    (dvd : (p * M + 1).factorial ∣ L) (e : a + B = r * L) (le : 2 * (B / M + 1) ≤ a) : S ^ a * A B ≤ A L ^ r := by
  have lo := Nat.pow_log_le_add_one p (B / M)
  have hi := Nat.lt_pow_succ_log_self hp (B / M)
  have q : 0 < p ^ Nat.log p (B / M) := by positivity
  specialize frob (Nat.log p (B / M))
  rw [Nat.div_lt_iff_lt_mul pos, Nat.pow_succ, mul_assoc] at hi
  generalize p ^ Nat.log p (B / M) = Q at *
  obtain ⟨l, rfl⟩ := (Nat.dvd_factorial (m := B / Q + 1 + 1) (Nat.succ_pos _) (Nat.succ_le_succ (Nat.div_lt_of_lt_mul hi))).trans dvd
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le' (Nat.lt_mul_div_succ B q).le
  have := Nat.mul_div_le B Q
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_mul_le_mul_right (by linarith) (Nat.succ_pos (B / Q + 1) : 0 < _ + 1) : Q ≤ l * r)
  generalize B / Q + 1 = m at *
  obtain rfl : a = (m + 1) * v + (Q + u) := by linarith [congr((m + 1) * $hv)]
  have s n : S ^ n ≤ A n := by grw [hS, pow, mul_one]
  grw [pow_add, pow_add, pow_mul, s (m + 1), s u, mul_assoc, mul_assoc, mul u, ← hu, frob, ← pow_add, ← hv, pow_mul, pow _ l, mul_comm l]

def IsNear (ρ : P.A →+* F) (T : Set P.Point) (g : P.G) (f : F) : Prop :=
  ∀ z ∈ T, ∃ s : P.Form, s.val ∉ z.ideal ∧ ∃ a ∈ P.deg (s.deg + g), ρ a = ρ s.val * f

variable (K F T) in
structure Functions where
  ρ : P.A →+* F
  commutes (c : k) : ρ (algebraMap k _ c) = algebraMap K F (algebraMap k K c)
  ker {g : P.G} {a : P.A} : a ∈ P.deg g → (ρ a = 0 ↔ a ∈ P.torsion P.A)
  nonempty : T.Nonempty
  sec : P.G → Submodule K F
  mem_sec {g : P.G} {f : F} : f ∈ sec g ↔ IsNear ρ T g f
  fg (g : P.G) : (sec g).FG

namespace Functions

variable (Φ : Functions K F T)

theorem ne_zero {s : P.Form} (n : s.val ∉ z.ideal) : Φ.ρ s.val ≠ 0 := fun e => n (z.torsion_le ((Φ.ker s.mem).1 e))

theorem mem (ha : a ∈ P.deg g) : Φ.ρ a ∈ Φ.sec g := Φ.mem_sec.2 fun z _ => ⟨1, z.ideal.one_notMem, a, by simpa, by simp⟩

theorem mul_mem (hf : f ∈ Φ.sec g) (hf' : f' ∈ Φ.sec h) (e : g + h = l) : f * f' ∈ Φ.sec l := Φ.mem_sec.2 fun z m => by
  obtain ⟨s, ns, a, ha, u⟩ := Φ.mem_sec.1 hf z m
  obtain ⟨t, nt, b, hb, v⟩ := Φ.mem_sec.1 hf' z m
  exact ⟨s * t, z.isPrime.mul_notMem ns nt, a * b, P.mul_mem ha hb (e ▸ add_add_add_comm ..), by simp [u, v]; ring⟩

theorem mul_le (e : g + h = l) : Φ.sec g * Φ.sec h ≤ Φ.sec l := Submodule.mul_le.2 fun _ a _ b => Φ.mul_mem a b e

theorem pow_le (g : P.G) : ∀ r : ℕ, Φ.sec g ^ r ≤ Φ.sec (r • g)
  | 0 => by simpa [Submodule.one_le] using Φ.mem P.one_mem
  | r + 1 => (mul_le_mul_left (pow_le g r) _).trans (Φ.mul_le (succ_nsmul ..).symm)

theorem exists_poles (g : P.G) (hz : z ∈ T) : ∃ s : P.Form, s.val ∉ z.ideal ∧ ∀ f ∈ Φ.sec g, Φ.ρ s.val * f ∈ values K Φ.ρ (s.deg + g) := by
  classical
  obtain ⟨n, x, e⟩ := fg_iff_exists_fin_generating_family.1 (Φ.fg g)
  choose s ns a ha c using fun i => Φ.mem_sec.1 (e.le (subset_span ⟨i, rfl⟩)) z hz
  refine ⟨∏ i, s i, by simpa [Ideal.IsPrime.prod_mem_iff], e.ge.trans (c := (values K Φ.ρ _).comap (.mulLeft K _)) (span_le.2 ?_)⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨t, d⟩ := Finset.dvd_prod_of_mem s (Finset.mem_univ i)
  simpa [d, c, mul_assoc, mul_comm (x i)] using mem_values (K := K) (ρ := Φ.ρ) (P.mul_mem (ha i) t.mem (add_right_comm ..))

theorem exists_root {Q : ℕ} (pos : Q ≠ 0) (θ : P.A →+ P.A) (mul : ∀ a f, θ (a ^ Q * f) = a * θ f) (mem : ∀ {g a}, a ∈ P.deg (Q • g) → θ a ∈ P.deg (g + l))
    (hf : f ∈ Φ.sec (Q • g)) {s : P.Form} (ns : s.val ∉ z.ideal) (ha : a ∈ P.deg (Q • (s.deg + g))) (e : Φ.ρ a = Φ.ρ s.val ^ Q * f) :
    Φ.ρ (θ a) / Φ.ρ s.val ∈ Φ.sec (g + l) := Φ.mem_sec.2 fun w m => by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos
  obtain ⟨t, nt, b, hb, c⟩ := Φ.mem_sec.1 hf w m
  replace hb : t.val ^ q * b ∈ P.deg ((q + 1) • (t.deg + g)) := P.mul_mem (P.pow_mem t.mem q) hb (by module)
  refine ⟨t, nt, _, add_assoc t.deg g l ▸ mem hb, ?_⟩
  obtain ⟨u, nu, o⟩ := mem_torsion_iff_forms.1 ((Φ.ker (sub_mem (P.mul_mem (P.pow_mem s.mem (q + 1)) hb rfl)
    (P.mul_mem (P.pow_mem t.mem (q + 1)) ha (by module)))).1 (by simp [e, c]; ring)) z
  replace o := congr(Φ.ρ (θ (u.val ^ q * $o)))
  rw [smul_eq_mul, ← mul_assoc, ← _root_.pow_succ, mul, map_sub, mul, mul] at o
  simp only [map_mul, map_sub, mul_zero, map_zero, _root_.mul_eq_zero, Φ.ne_zero nu, false_or] at o
  field_simp [Φ.ne_zero ns]
  linear_combination o

theorem expand {p d : ℕ} (pos : p ≠ 0) (B : P.PBasis p d) (t : P.Form) (e : ℕ) (hf : f ∈ Φ.sec (p ^ e • g)) :
    Φ.ρ (B.s ^ (B.b + d) * t).val ^ p ^ e * f ∈ Φ.sec (g + (B.s ^ (B.b + d) * t).deg) ^ p ^ e := by
  obtain ⟨z, hz⟩ := Φ.nonempty
  obtain ⟨s, ns, a, ha, c⟩ : ∃ s : P.Form, s.val ∉ z.ideal ∧ ∃ a ∈ P.deg (p ^ e • (s.deg + g)), Φ.ρ a = Φ.ρ s.val ^ p ^ e * f := by
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_one_of_ne_zero (pow_ne_zero e pos)
    obtain ⟨s, ns, a, ha, c⟩ := Φ.mem_sec.1 hf z hz
    exact ⟨s, ns, _, P.mul_mem (P.pow_mem s.mem q) ha (by rw [hq]; module), by simp [c, hq]; ring⟩
  have : Φ.ρ (B.s ^ (B.b + d) * t).val ^ p ^ e * f =
      ∑ α : Fin d → Fin (p ^ e), (Φ.ρ t.val * (Φ.ρ (B.θ α a) / Φ.ρ s.val)) ^ p ^ e * Φ.ρ (B.s.monomial B.u α) := by
    have := congr((Φ.ρ t.val / Φ.ρ s.val) ^ p ^ e * Φ.ρ $(B.sum_θ e ha))
    simp only [map_sum, map_mul, map_pow, c, Finset.mul_sum, Form.val_mul, Form.val_pow, div_pow, mul_pow] at this ⊢
    convert this.symm using 1
    · field_simp [Φ.ne_zero ns]
    · exact Finset.sum_congr rfl fun _ _ => by ring
  refine this ▸ sum_mem fun α _ => ?_
  have u := Φ.mul_mem (Φ.mem t.mem) (Φ.exists_root (pow_ne_zero e pos) (B.θ α) (B.θ_mul α) (B.θ_mem α) hf ns ha c) rfl
  have v (S : Finset (Fin d)) : Φ.ρ (∏ i ∈ S, B.u i ^ (α i : ℕ) * B.s.val ^ (p ^ e - α i)) ∈ (Φ.sec B.s.deg ^ p ^ e) ^ S.card := by
    induction S using Finset.cons_induction with
    | empty => simpa using one_le.1 le_rfl
    | cons i S _ ih =>
      rw [Finset.prod_cons, Finset.card_cons, _root_.pow_succ', map_mul, map_mul, map_pow, map_pow]
      exact mul_mem_mul ((pow_mul_pow_sub (Φ.sec B.s.deg) (α i).2.le).le
        (mul_mem_mul (pow_mem_pow _ (Φ.mem (B.u_mem i)) _) (pow_mem_pow _ (Φ.mem B.s.mem) _))) ih
  refine SetLike.le_def.1 ?_ (mul_mem_mul (pow_mem_pow _ u (p ^ e)) (v .univ))
  grw [pow_right_comm, ← mul_pow, Φ.pow_le B.s.deg, Φ.mul_le]
  simp; module

variable (p : ℕ) [hp : Fact p.Prime] [CharP k p] [PerfectRing k p] [P.Projective] [Infinite K] [FinTrdeg K F]

include p in
theorem exists_coords (reg : ∀ z ∈ T, IsRegularLocalRing z.Ring) : ∃ n h, P.Polarises h ∧ ∀ M > 0, ∃ L ≥ M, ∃ x : Fin n → F,
    (∀ j, x j ∈ Φ.sec (L • h)) ∧ ∀ z ∈ T, ∃ j, ∃ s ∈ P.deg h, s ∉ z.ideal ∧ x j = Φ.ρ s ^ L ∧ ∃ c : P.Form, c.val ∉ z.ideal ∧
      ∀ a B r : ℕ, a + B = r * L → 2 * (B / M + 1) ≤ a → ∀ f ∈ Φ.sec (B • h), Φ.ρ c.val * (Φ.ρ s ^ a * f) ∈ values K Φ.ρ c.deg * span K (.range x) ^ r := by
  obtain ⟨h, hh, H⟩ : ∃ h, P.Polarises h ∧ ∀ z : T, ∃ s ∈ P.deg h, s ∉ z.1.ideal ∧
      ∀ e g, ∀ f ∈ Φ.sec (p ^ e • g), Φ.ρ s ^ p ^ e * f ∈ Φ.sec (g + h) ^ p ^ e := by
    choose d B n _ using fun z : T => z.1.exists_pBasis p (reg z z.2)
    obtain ⟨S, av⟩ := Avoids.exists_finset (T := T) (s := fun z => (B z).s) fun z m => ⟨_, n ⟨z, m⟩⟩
    obtain ⟨h, hh⟩ := Projective.exists_polarises (X := P)
    obtain ⟨N, ne, gen⟩ := ((eventually_ne_atTop 0).and
      (S.eventually_all.2 fun z _ => hh.ample.eventually_generated (-((B z).s ^ ((B z).b + d z)).deg))).exists
    refine ⟨_, hh.nsmul ne, fun z => ?_⟩
    obtain ⟨i, ni⟩ := av z z.2
    obtain ⟨t, ht, nt⟩ := gen i i.2 z
    have e : ((B i).s ^ ((B i).b + d i) * ⟨_, t, ht⟩).deg = N • h := add_neg_cancel_left ..
    exact e ▸ ⟨_, Form.mem _, z.1.isPrime.mul_notMem (mt (z.1.isPrime.mem_of_pow_mem _) ni) nt, fun e _ _ => Φ.expand hp.out.ne_zero _ _ e⟩
  choose s hs ns frob using H
  obtain ⟨S, av⟩ := Avoids.exists_finset (T := T) (s := fun z => ⟨h, s z, hs z⟩) fun z m => ⟨_, ns ⟨z, m⟩⟩
  obtain ⟨n, red⟩ := exists_reduces K F
  refine ⟨n + S.card, h, hh, fun M pos => ?_⟩
  obtain ⟨L, le, dvd⟩ : ∃ L ≥ M, (p * M + 1).factorial ∣ L := ⟨_, Nat.le_mul_of_pos_left M (Nat.factorial_pos _), dvd_mul_right ..⟩
  obtain ⟨x, lx, e, red⟩ := red _ (Φ.fg (L • h))
  have m z : Φ.ρ (s z) ^ L ∈ Φ.sec (L • h) := map_pow Φ.ρ _ L ▸ Φ.mem (P.pow_mem (hs z) L)
  refine ⟨L, le, Fin.append x fun i => Φ.ρ (s (S.equivFin.symm i)) ^ L, fun j => ?_, fun z hz => ?_⟩
  · cases j using Fin.addCases
    exacts [lx (subset_span (by simp)), by simp [m]]
  obtain ⟨i, ni⟩ := av z hz
  obtain ⟨c, nc, hc⟩ := Φ.exists_poles (e • L • h) hz
  refine ⟨.natAdd n (S.equivFin i), s i, hs i, ni, by simp, c * (⟨h, s i, hs i⟩ ^ L) ^ e,
    z.isPrime.mul_notMem nc (mt (z.isPrime.mem_of_pow_mem _ ∘ z.isPrime.mem_of_pow_mem _) ni), fun a B r eq big f hf => ?_⟩
  have y := le_pow_of_frobenius (A := fun b => Φ.sec (b • h)) (S := K ∙ Φ.ρ (s i)) (fun _ _ => Φ.mul_le (add_smul ..).symm)
    (fun a r => mul_smul r a h ▸ Φ.pow_le ..) (by simpa using Φ.mem (hs i)) hp.out.one_lt (fun e m y hy => by
      rw [span_pow, Set.singleton_pow] at hy
      obtain ⟨f, hf, rfl⟩ := mem_span_singleton_mul.1 hy
      exact succ_nsmul h m ▸ frob i e _ f (mul_smul _ m h ▸ hf)) pos dvd eq big (mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self _) a) hf)
  have u := mul_mem_mul (mem_span_singleton_self (R := K) (Φ.ρ c.val)) (pow_mul_le red r (mul_mem_mul y (pow_mem_pow _ (m i) e)))
  refine SetLike.le_def.1 ?_ (by convert u using 1; simp; ring)
  grw [mul_comm (_ ^ r), ← mul_assoc, Φ.pow_le]
  gcongr
  · exact fun y hy => let ⟨f, hf, e⟩ := mem_span_singleton_mul.1 hy; e ▸ hc f hf
  · exact Set.range_subset_iff.2 fun j => ⟨.castAdd _ j, by simp⟩

end Functions

end RamanujanBound.Average.Poles
