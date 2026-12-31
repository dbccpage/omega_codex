import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.Defs

noncomputable section
namespace ShtukaTheory.Abelian
open Polynomial Theta Filter Topology Finset

namespace CountZeros
variable {v : AbsoluteValue Qbar ℝ} {ρ : ℝ} {f h : PowerSeries Qbar} {m n : ℕ}

theorem sum_lt (u : IsNonarchimedean v) {ι : Type} {s : Finset ι} {a : ι → Qbar} {r : ℝ} (hr : 0 < r)
    (h : ∀ i ∈ s, v (a i) < r) : v (∑ i ∈ s, a i) < r :=
  sum_induction a (fun x => v x < r) (fun x y a b => (u x y).trans_lt (max_lt a b)) (by simpa) h

theorem sum_le (u : IsNonarchimedean v) {ι : Type} {s : Finset ι} {a : ι → Qbar} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ s, v (a i) ≤ r) : v (∑ i ∈ s, a i) ≤ r :=
  sum_induction a (fun x => v x ≤ r) (fun x y a b => (u x y).trans (max_le a b)) (by simpa) h

def term (v : AbsoluteValue Qbar ℝ) (ρ : ℝ) (f : PowerSeries Qbar) (m : ℕ) : ℝ := v (f.coeff m) * ρ ^ m

theorem term_nonneg (hρ : 0 < ρ) : 0 ≤ term v ρ f m := by unfold term; positivity

structure Lead (v : AbsoluteValue Qbar ℝ) (ρ : ℝ) (f : PowerSeries Qbar) (n : ℕ) : Prop where
  pos : 0 < term v ρ f n
  le (m : ℕ) : term v ρ f m ≤ term v ρ f n
  lt : ∀ m < n, term v ρ f m < term v ρ f n

theorem Lead.one : Lead v ρ 1 0 :=
  ⟨by simp [term], fun m => by cases m <;> simp [term, PowerSeries.coeff_one], by simp⟩

theorem Lead.mul (u : IsNonarchimedean v) (hρ : 0 < ρ) (a : Lead v ρ f m) (b : Lead v ρ h n) :
    Lead v ρ (f * h) (m + n) := by
  have pos := mul_pos a.pos b.pos
  set T := term v ρ f m * term v ρ h n
  have e {k : ℕ} {i : ℕ × ℕ} (hi : i ∈ antidiagonal k) :
      v (f.coeff i.1 * h.coeff i.2) = term v ρ f i.1 * term v ρ h i.2 / ρ ^ k := by
    rw [← mem_antidiagonal.1 hi, term, term, map_mul, pow_add]; field_simp
  have lt {k : ℕ} {i : ℕ × ℕ} (hi : i ∈ antidiagonal k) (c : i.1 < m ∨ i.2 < n) :
      v (f.coeff i.1 * h.coeff i.2) < T / ρ ^ k := by
    rw [e hi]
    refine div_lt_div_of_pos_right ?_ (by positivity)
    rcases c with c | c
    · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (a.lt _ c) (b.le _) (term_nonneg hρ) b.pos
    · exact mul_lt_mul' (a.le _) (b.lt _ c) (term_nonneg hρ) a.pos
  have top : term v ρ (f * h) (m + n) = T := by
    have mem : (m, n) ∈ antidiagonal (m + n) := by simp
    have small := sum_lt u (s := (antidiagonal (m + n)).erase (m, n)) (a := fun i => f.coeff i.1 * h.coeff i.2)
      (r := T / ρ ^ (m + n)) (by positivity) fun i hi => lt (mem_of_mem_erase hi) <| by
        simp only [mem_erase, ne_eq, Prod.ext_iff, HasAntidiagonal.mem_antidiagonal] at hi; omega
    rw [term, PowerSeries.coeff_mul, ← add_sum_erase _ _ mem,
      IsNonarchimedean.add_eq_left_of_lt v.map_neg (small.trans_eq (e mem).symm) u, e mem]
    exact div_mul_cancel₀ _ (by positivity)
  refine ⟨top ▸ pos, fun k => ?_, fun k hk => ?_⟩
  · rw [top, term, ← le_div_iff₀ (by positivity), PowerSeries.coeff_mul]
    refine sum_le u (by positivity) fun i hi => (e hi).trans_le (div_le_div_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul (a.le _) (b.le _) (term_nonneg hρ) a.pos.le
  · rw [top, term, ← lt_div_iff₀ (by positivity), PowerSeries.coeff_mul]
    exact sum_lt u (by positivity) fun i hi => lt hi (by have := mem_antidiagonal.1 hi; omega)

theorem Lead.prod (u : IsNonarchimedean v) (hρ : 0 < ρ) {ι : Type} {f : ι → PowerSeries Qbar} {n : ι → ℕ}
    (a : ∀ i, Lead v ρ (f i) (n i)) (s : Finset ι) : Lead v ρ (∏ i ∈ s, f i) (∑ i ∈ s, n i) := by
  induction s using Finset.cons_induction with
  | empty => exact .one
  | cons i s hi ih => rw [prod_cons, sum_cons]; exact (a i).mul u hρ ih

theorem exists_lead (hρ : 0 < ρ) (h1 : ρ < 1) (ne : f ≠ 0) (bd : ∃ M, ∀ m, v (f.coeff m) ≤ M) : ∃ n, Lead v ρ f n := by
  classical
  obtain ⟨M, hM⟩ := bd
  obtain ⟨k, hk⟩ := PowerSeries.exists_coeff_ne_zero_iff_ne_zero.2 ne
  have pos : 0 < term v ρ f k := mul_pos (v.pos hk) (by positivity)
  have t : Tendsto (term v ρ f) atTop (𝓝 0) := squeeze_zero (g := fun m => M * ρ ^ m) (fun _ => term_nonneg hρ)
    (fun m => mul_le_mul_of_nonneg_right (hM m) (by positivity))
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le h1).const_mul M)
  have ex : ∃ n, ∀ m, term v ρ f m ≤ term v ρ f n := continuous_of_discreteTopology.exists_forall_ge' k <| by
    rw [cocompact_eq_atTop]; exact t.eventually_le_const pos
  refine ⟨Nat.find ex, pos.trans_le (Nat.find_spec ex k), Nat.find_spec ex, fun m hm => ?_⟩
  exact not_le.1 fun c => Nat.find_min ex hm fun i => (Nat.find_spec ex i).trans c

variable {ℓ : ℕ} [Fact ℓ.Prime] {g r d : ℕ} {C : Tower ℓ g r} {δ : Qbar[X]}

theorem poleLE_iff {f : C.A} : C.PoleLE f n ↔ ∀ b, C.IsPole b → ((-n : ℤ) : WithTop ℤ) ≤ (b f).orderTop := by
  simp only [Tower.PoleLE, HahnSeries.le_orderTop_iff_forall, WithTop.coe_lt_coe]

theorem poleLE_mul {f h : C.A} (a : C.PoleLE f m) (b : C.PoleLE h n) : C.PoleLE (f * h) (m + n) :=
  poleLE_iff.2 fun p hp => by
    rw [map_mul, Nat.cast_add, neg_add, WithTop.coe_add]
    exact (add_le_add (poleLE_iff.1 a p hp) (poleLE_iff.1 b p hp)).trans HahnSeries.orderTop_add_le_mul

theorem poleLE_prod {ι : Type} {f : ι → C.A} (a : ∀ i, C.PoleLE (f i) n) (s : Finset ι) :
    C.PoleLE (∏ i ∈ s, f i) (s.card * n) := by
  induction s using Finset.cons_induction with
  | empty => simp [poleLE_iff]
  | cons i s hi ih => rw [prod_cons, card_cons, add_one_mul, add_comm]; exact poleLE_mul (a i) ih

theorem poleLE_deck (G : C.Generic d δ) {f : C.A} (h : C.PoleLE f n) (a) : C.PoleLE (C.deck a f) n := fun b hb =>
  h (b.comp (C.deck a : C.A →+* C.A)) ⟨fun c => by simpa using hb.1 c, by simpa [G.deck_t] using hb.2⟩

theorem dvd_norm (G : C.Generic d δ) : ∃ c : ℕ, ∀ w ∈ C.level 0, w ≠ 0 → ∀ k, C.PoleLE w k →
    ∃ Q : Qbar[X], Q ≠ 0 ∧ Q.natDegree ≤ d * (k + c) ∧ w ∣ aeval C.t Q := by
  classical
  have := G.isDomain
  have split := G.split 0
  rw [show d * (ℓ ^ 0) ^ (2 * g) = d by simp] at split
  obtain ⟨f, e, basis, pole⟩ := split
  refine ⟨∑ i, e i, fun w hw ne k hk => ?_⟩
  choose U hU using fun i => (basis _ (mul_mem hw (f i).2)).exists
  have deg i j : (U i j).natDegree ≤ k + ∑ i, e i := by
    have hf : C.PoleLE (f i) (∑ i, e i) := by
      have := (pole (Pi.single i 1) (∑ i, e i)).2 fun j m h => by
        obtain rfl : m = 0 := by
          by_contra c
          exact h (by by_cases hj : j = i <;> simp [hj, coeff_one, c])
        exact single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (mem_univ j)
      rwa [sum_eq_single i (fun j _ h => by simp [h]) (by simp), Pi.single_eq_same, map_one, one_mul] at this
    have := (pole (U i) _).1 (hU i ▸ poleLE_mul hk hf) j
    exact natDegree_le_iff_coeff_eq_zero.2 fun m hm => by_contra fun c => by have := this m c; omega
  refine ⟨(Matrix.of U).det, fun z => ?_, ?_, ?_⟩
  · obtain ⟨P, hP, z⟩ := Matrix.exists_vecMul_eq_zero_iff.2 z
    refine hP ((basis 0 (zero_mem _)).unique (mul_left_cancel₀ ne ?_) (by simp))
    calc w * ∑ i, aeval C.t (P i) * f i = ∑ j, aeval C.t (Matrix.vecMul P (.of U) j) * f j := by
          simp only [Matrix.vecMul, dotProduct, mul_sum, mul_left_comm w, ← hU, map_sum, sum_mul]
          rw [sum_comm]; simp [mul_assoc]
      _ = w * 0 := by simp [z]
  · rw [Matrix.det_apply']
    refine natDegree_sum_le_of_forall_le _ _ fun σ _ => natDegree_mul_le.trans ?_
    rw [natDegree_intCast, zero_add]
    exact (natDegree_prod_le _ _).trans ((sum_le_sum fun i _ => deg (σ i) i).trans (by simp))
  · let q := Ideal.Quotient.mk (Ideal.span {w})
    let φ : Qbar[X] →+* _ := q.comp (aeval C.t).toRingHom
    have z : (φ.mapMatrix (.of U)).mulVec (fun i => q (f i)) = 0 := funext fun i => by
      have := congrArg q (hU i)
      rw [map_mul, show q w = 0 from Ideal.Quotient.mk_singleton_self w, zero_mul, map_sum] at this
      exact this
    have z' := congrArg (φ.mapMatrix (.of U)).adjugate.mulVec z
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero,
      ← RingHom.map_det] at z'
    obtain ⟨P, hP⟩ := (basis 1 (one_mem _)).exists
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    change φ _ = 0
    rw [← mul_one (φ _), ← q.map_one, ← hP, map_sum, mul_sum]
    refine sum_eq_zero fun i _ => ?_
    rw [q.map_mul, mul_left_comm]
    exact mul_eq_zero_of_right _ (congrFun z' i)

theorem bounded (u : IsNonarchimedean v) (G : C.Generic d δ) (R : ∀ j, C.Reduces d v j) (f : C.A) :
    ∃ M, ∀ m, v ((C.taylor f).coeff m) ≤ M := by
  obtain ⟨j, hj⟩ := G.exists_level f
  obtain ⟨c, ne, h⟩ := (R j).span f hj
  exact ⟨1 / v c, fun m => (le_div_iff₀' (v.pos ne)).2 (by simpa using ((Tower.mem_model u).1 h).2 m)⟩

def lift (a : Tors ℓ (HomologyBasisIndex g) n) : HomologyBasisIndex g → ℤ_[ℓ] := fun k => (a k).val

@[simp] theorem toZModPow_lift (a : Tors ℓ (HomologyBasisIndex g) n) (k) : PadicInt.toZModPow n (lift a k) = a k := by
  rw [lift, map_natCast, ZMod.natCast_zmod_val]

theorem exists_small (u : IsNonarchimedean v) (G : C.Generic d δ) (R : ∀ j, C.Reduces d v j) (n : ℕ) :
    ∃ c : ℕ, ∀ f ∈ C.level n, ∀ (k : ℕ) (o : Tors ℓ (HomologyBasisIndex g) n → ℕ) (r : ℝ), 0 < r → C.PoleLE f k →
      d * (ℓ ^ n) ^ (2 * g) * k + c ≤ ∑ a, o a → (∀ a, ∀ m < o a, v ((C.taylor (C.deck (lift a) f)).coeff m) ≤ r) →
      ∃ a, ∀ m, v ((C.taylor (C.deck a f)).coeff m) ≤ r := by
  have := G.isDomain
  obtain ⟨c, hc⟩ := dvd_norm G
  refine ⟨d * c + 1, fun f hf k o r hr hk many small => ?_⟩
  by_contra! big
  choose m hm using big
  have ne a : C.deck a f ≠ 0 := fun z => by have := hm a; simp [z] at this; linarith
  obtain ⟨ρ, hm, h0, h1⟩ : ∃ ρ : ℝ, (∀ a : Tors ℓ (HomologyBasisIndex g) n, r < term v ρ (C.taylor (C.deck (lift a) f)) (m (lift a))) ∧
      ρ ∈ Set.Ioo 0 1 := by
    refine Eventually.exists (f := 𝓝[<] 1) (.and (eventually_all.2 fun a => ?_) (Ioo_mem_nhdsLT one_pos))
    refine nhdsWithin_le_nhds (continuousAt_const.eventually_lt (by unfold term; fun_prop) ?_)
    simpa [term] using hm (lift a)
  have lead {w : C.A} (h : w ≠ 0) : ∃ k, Lead v ρ (C.taylor w) k :=
    exists_lead h0 h1 ((map_ne_zero_iff _ G.injective).2 h) (bounded u G R w)
  choose z hz using fun a : Tors ℓ (HomologyBasisIndex g) n => lead (ne (lift a))
  have le : ∑ a, o a ≤ ∑ a, z a := sum_le_sum fun a _ => not_lt.1 fun lt =>
    ((hm a).trans_le ((hz a).le _)).not_ge <|
      (mul_le_of_le_one_right (v.nonneg _) (pow_le_one₀ h0.le h1.le)).trans (small a _ lt)
  obtain ⟨Q, hQ, deg, w, hw⟩ := hc (∏ a : Tors ℓ (HomologyBasisIndex g) n, C.deck (lift a) f)
    (Tower.mem_level.2 fun b => by
      rw [map_prod]
      exact Fintype.prod_equiv (Equiv.addLeft fun k => PadicInt.toZModPow n (b k)) _ _ fun a =>
        (G.deck_deck _ _ _).trans (G.deck_congr hf (by simp)))
    (prod_ne_zero_iff.2 fun a _ => ne _) _ (poleLE_prod (fun a => poleLE_deck G hk _) _)
  obtain ⟨z', hz'⟩ := lead (w := w) fun e => hQ <| by
    have := G.taylor_aeval Q
    rw [hw, e, mul_zero, map_zero] at this
    exact coe_eq_zero_iff.1 this.symm
  have all := ((Lead.prod u h0 hz univ).mul u h0 hz').pos
  rw [← map_prod, ← map_mul, ← hw, G.taylor_aeval] at all
  have : ∑ a, z a + z' ≤ Q.natDegree := le_natDegree_of_ne_zero fun e => by simp [term, e] at all
  have card : (univ : Finset (Tors ℓ (HomologyBasisIndex g) n)).card = (ℓ ^ n) ^ (2 * g) := by simp [two_mul]
  rw [card, mul_add, ← mul_assoc] at deg
  omega

theorem coord_le (u : IsNonarchimedean v) (R : C.Reduces d v n) {G : Germs (Tors ℓ (HomologyBasisIndex g) n)} (F : C.Frame d G) :
    ∃ M ≥ 0, ∀ P : _ → Qbar[X], ∑ i, aeval C.t (P i) * F.f i ∈ C.model v n → ∀ i j, v ((P i).coeff j) ≤ M := by
  obtain ⟨m, f, hf⟩ := R.finite
  choose U hU using fun k => (F.basis _ ((Tower.mem_model u).1 (f k).2).1).exists
  obtain ⟨M, h0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ k i, ∀ j ∈ (U k i).support, v ((U k i).coeff j) ≤ M :=
    ((eventually_ge_atTop 0).and (eventually_all.2 fun k => eventually_all.2 fun i =>
      (eventually_all_finset _).2 fun j _ => eventually_ge_atTop _)).exists
  refine ⟨M, h0, fun P hP i j => ?_⟩
  obtain ⟨Q, hQ⟩ := hf _ hP
  have e : P = fun i => ∑ k, (Q k).map (algebraMap (integers v) Qbar) * U k i := by
    refine (F.basis _ ((Tower.mem_model u).1 hP).1).unique rfl (Eq.trans ?_ hQ)
    simp only [map_sum, sum_mul, map_mul, aeval_map_algebraMap, ← hU, mul_sum, mul_assoc]
    exact sum_comm
  rw [e, finsetSum_coeff]
  refine sum_le u h0 fun k _ => ?_
  rw [coeff_mul]
  refine sum_le u h0 fun a _ => ?_
  rw [map_mul, coeff_map]
  refine (mul_le_of_le_one_left (v.nonneg _) ((mem_integers u).1 ((Q k).coeff a.1).2)).trans ?_
  by_cases z : (U k i).coeff a.2 = 0
  · simpa [z]
  · exact hM k i _ (mem_support_iff.2 z)

end CountZeros

open CountZeros in
theorem Patch.Standard.zeros {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ} {X : Family ℓ g} {P : Patch X} (S : P.Standard) :
    P.Zeros := by
  intro x v n G good F hb
  have u := good.prime.ultra
  have gen := S.generic good.mem
  have R j := S.reduces j good
  obtain ⟨c, hc⟩ := exists_small u gen R n
  obtain ⟨M, h0, hM⟩ := coord_le u (R n) F
  refine ⟨good.prime.prime, hb, G.D * ∑ i, F.e i + c, M * v.p, fun k o Q r hr many deg small i j => ?_⟩
  set f := ∑ i, aeval (P.tower x).t (Q i) * F.f i with hf
  have mem : f ∈ (P.tower x).level n := sum_mem fun i _ => mul_mem
    (Algebra.adjoin_le (Set.singleton_subset_iff.2 gen.t_mem) (aeval_mem_adjoin_singleton _ _)) (F.mem i)
  obtain ⟨a, ha⟩ := hc f mem (k + ∑ i, F.e i) o r hr
    ((F.pole Q _).2 fun i m h => by
      have := (le_natDegree_of_ne_zero h).trans (deg i)
      have := single_le_sum (f := F.e) (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega)
    (by rwa [← F.card, mul_add, add_assoc]) fun a m hm => by
      have e i : G.f i a = (P.tower x).taylor ((P.tower x).deck (lift a) (F.f i)) := by simpa using F.eq i (lift a)
      simpa [hf, Germs.taylor, e, gen.deck_aeval, gen.taylor_aeval] using small a m hm
  have p1 : (1 : ℝ) < v.p := by exact_mod_cast good.prime.prime.one_lt
  obtain ⟨b, lo, hi⟩ : ∃ b : Qbar, r ≤ v.abs b ∧ v.abs b ≤ v.p * r := by
    obtain ⟨z, lo, hi⟩ := exists_mem_Ioc_zpow hr p1
    refine ⟨(v.p : Qbar)⁻¹ ^ (z + 1), ?_⟩
    rw [map_zpow₀, map_inv₀, good.prime.apply_eq, inv_inv]
    exact ⟨hi, by rw [zpow_add_one₀ (by positivity), mul_comm]; gcongr⟩
  have pos := hr.trans_le lo
  have int := (R n).deck_mem (-a) (b⁻¹ • (P.tower x).deck a f) <| (Tower.mem_model u).2
    ⟨Subalgebra.smul_mem _ (gen.deck_mem a mem) _, fun m => by
      simpa [inv_mul_le_iff₀ pos] using (ha m).trans lo⟩
  rw [map_smul, gen.deck_deck, neg_add_cancel, gen.deck_zero, AlgEquiv.one_apply] at int
  have := hM (fun i => b⁻¹ • Q i) (by simpa only [hf, Finset.smul_sum, map_smul, smul_mul_assoc] using int) i j
  rw [coeff_smul, smul_eq_mul, map_mul, map_inv₀, inv_mul_le_iff₀' pos] at this
  exact this.trans (by rw [mul_assoc]; gcongr)

end ShtukaTheory.Abelian
