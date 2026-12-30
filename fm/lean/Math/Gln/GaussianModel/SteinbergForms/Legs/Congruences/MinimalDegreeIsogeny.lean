import Gln.GaussianModel.SteinbergForms.Legs.Congruences.IntegralSections
import Gln.GaussianModel.SteinbergForms.Legs.Congruences.PartialFrobeniusNorms
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Flatness

noncomputable section

namespace SteinbergForms.Legs.Congr
open Abelian MvPowerSeries
open scoped NNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ+}

theorem isUnit_of_length {k : Type} [Field k] {G : Germ ι ι k} (f : (G.comp (frob q)).IsFinite) (l : (G.comp (frob q)).length ≤ Fintype.card (Box q)) :
    (jacobian G).det ≠ 0 := fun z => by
  obtain ⟨ξ, ne, z⟩ := Matrix.exists_mulVec_eq_zero_iff.2 z
  obtain ⟨i, ne⟩ := Function.ne_iff.1 ne
  have big {i e} (h : coeff e ((frob q).pull (G i)) ≠ 0) : ∃ j, q j ≤ e j := by
    obtain ⟨d, rfl⟩ : ∃ d, e = up q d := by_contra fun k => h (coeff_off _ (not_exists.1 k))
    obtain ⟨j, n⟩ := Finsupp.ne_iff.1 fun k : d = 0 => h (by simp [k])
    exact ⟨j, Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero n)⟩
  have H {g} (m : g ∈ (G.comp (frob q)).ideal) : (∀ β : Box q, coeff β.exp g = 0) ∧ ∑ j, coeff (.single j (q j)) g * ξ j = 0 := by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
    have E (i j) : coeff (.single j (q j)) (c i * (frob q).pull (G i)) = constantCoeff (c i) * jacobian G i j := by
      rw [coeff_mul, Finset.sum_eq_single_of_mem (0, up q (.single j 1)) (by simp), coeff_up]; rfl
      simp only [Finsupp.antidiagonal_single, Finset.forall_mem_map]
      refine fun ⟨a, b⟩ m n => mul_eq_zero_of_right _ (by_contra fun h => n ?_)
      obtain ⟨l, (h : _ ≤ Finsupp.single j b l)⟩ := big h
      obtain rfl : j = l := by_contra fun n => by simp [n] at h
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = q j := by simp at m h; omega
      simp
    simp only [map_sum, Germ.comp_apply, E, Finset.sum_mul, mul_assoc]
    refine ⟨fun β => Finset.sum_eq_zero fun i _ => (coeff_mul ..).trans (Finset.sum_eq_zero fun d m => mul_eq_zero_of_right _ (by_contra fun h => ?_)),
      Finset.sum_comm.trans (Finset.sum_eq_zero fun i _ => (Finset.mul_sum ..).symm.trans (mul_eq_zero_of_right _ (congrFun z i)))⟩
    obtain ⟨j, h⟩ := big h
    exact (β j).2.not_ge (h.trans (Finset.HasAntidiagonal.antidiagonal.snd_le m j))
  have := f.finite
  have off (β : Box q) (j) : β.exp ≠ .single j (q j) := fun e => (β j).2.ne (by simpa using congr($e j))
  have inj : Function.Injective (Box.exp (q := q)) := fun _ _ e => Box.exp_inj (d := 0) (e := 0) (by rw [e])
  refine absurd ((LinearIndependent.fintype_card_le_finrank (R := k) (b := fun o : Option (Box q) =>
    Ideal.Quotient.mkₐ k (G.comp (frob q)).ideal (monomial (o.elim (.single i (q i)) Box.exp) 1)) (Fintype.linearIndependent_iff.2 fun c e => ?_)).trans l) (by simp)
  simp only [← map_smul (Ideal.Quotient.mkₐ k _), ← map_sum] at e
  obtain ⟨a, b⟩ := H (Ideal.Quotient.eq_zero_iff_mem.1 e)
  rintro (_ | β)
  · simpa [coeff_monomial, (off _ _).symm, Finsupp.single_eq_single_iff, ite_and, show ξ i ≠ 0 from ne] using b
  · simpa [coeff_monomial, off, inj.eq_iff] using a β

variable (P : QPlace)

theorem exists_reduce : ∃ r : P.v.integer →+* P.Res, ∀ (x : P.v.integer) (y : P.ring), P.v (x - y) < 1 → r x = P.res y := by
  choose f h using fun x : P.v.integer => P.exists_near x.2
  have H (x : P.v.integer) (y : P.ring) (l : P.v (x - y) < 1) : P.res (f x) = P.res y := P.res_eq_res.2 (by simpa using P.v.map_sub_lt l (h x))
  refine ⟨.mk' ⟨⟨fun x => P.res (f x), H 1 1 (by simp)⟩, fun x y => H _ (f x * f y) ?_⟩ fun x y => H _ (f x + f y) ?_, H⟩
  · convert P.v.map_add_lt (x := x * (y - f y)) (y := f y * (x - f x)) ((map_mul ..).trans_lt (mul_lt_of_le_one_of_lt x.2 (h y)))
      ((map_mul ..).trans_lt (mul_lt_of_le_one_of_lt (P.v_le _) (h x))) using 2
    push_cast; ring
  · simpa [add_sub_add_comm] using P.v.map_add_lt (h x) (h y)

def reduce : P.v.integer →+* P.Res := (exists_reduce P).choose

def Thin (N : ℕ) (ψ : Germ ι ι Qbar) : Prop :=
  ∃ χ : Germ ι ι P.v.integer, χ.map P.v.integer.subtype = ψ ∧ (χ.map (reduce P)).IsFinite ∧ (χ.map (reduce P)).length ≤ N

def powers (S : Finset ι) (i : ι) : ℕ+ := ⟨if i ∈ S then P.p else 1, by split_ifs <;> simp [P.prime.pos]⟩

variable {P} {N : ℕ} {ψ η L : Germ ι ι Qbar} {S : Finset ι}

omit [Fintype ι] in
theorem coe_powers (i) : (powers P S i : ℕ) = if i ∈ S then P.p else 1 := rfl

theorem card_powers : Fintype.card (Box (powers P S)) = P.p ^ S.card := by simp only [Fintype.card_pi, Fintype.card_fin]; simp [coe_powers]

theorem reduce_eq {x : P.v.integer} {y : P.ring} : P.v (x - y) < 1 → reduce P x = P.res y := (exists_reduce P).choose_spec x y
theorem reduce_eq_zero {x : P.v.integer} (h : P.v x < 1) : reduce P x = 0 := reduce_eq (y := 0) (by simpa)

omit [Fintype ι] [DecidableEq ι] in
theorem thin_map {χ : Germ ι ι P.ring} (f : (χ.map P.res).IsFinite) (l : (χ.map P.res).length ≤ N) : Thin P N (χ.map P.ring.subtype) := by
  have : (χ.map (Subring.inclusion inf_le_left : P.ring →+* P.v.integer)).map (reduce P) = χ.map P.res := by ext i d; exact reduce_eq (by erw [sub_self]; simp)
  exact ⟨χ.map (Subring.inclusion inf_le_left), rfl, this ▸ f, this ▸ l⟩

theorem det_map {R R' : Type} [CommRing R] [CommRing R'] (j : R →+* R') (χ : Germ ι ι R) : (jacobian (χ.map j)).det = j (jacobian χ).det := by
  rw [Germ.jacobian_map, RingHom.map_det]; rfl

omit [DecidableEq ι] in
theorem Maps.exists_integer (h : Maps P.v 1 1 ψ) : ∃ χ : Germ ι ι P.v.integer, χ.map P.v.integer.subtype = ψ :=
  ⟨⟨fun i d => ⟨_, (h i).coeff_le d⟩, fun i => Subtype.ext (ψ.const i)⟩, rfl⟩

theorem IsAut.thin (h : IsAut P.v ψ) : Thin P 1 ψ := by
  obtain ⟨χ, rfl⟩ := h.maps.exists_integer
  have u : IsUnit (jacobian (χ.map (reduce P))) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_map]
    exact ((Valuation.integer.integers P.v).isUnit_of_one' ((congrArg P.v (det_map _ χ)).symm.trans h.det)).map _
  exact ⟨χ, rfl, ⟨1, (Germ.ideal_of_isUnit u).ge⟩, (Germ.length_of_isUnit u).le⟩

omit [DecidableEq ι] in
theorem Thin.comp {M} (h : Thin P N ψ) (k : Thin P M η) : Thin P (N * M) (ψ.comp η) := by
  obtain ⟨χ, rfl, f, l⟩ := h
  obtain ⟨χ', rfl, f', l'⟩ := k
  exact ⟨χ.comp χ', by simp, by simpa using f.comp f', by rw [Germ.map_comp, f'.length_comp rfl]; exact Nat.mul_le_mul l l'⟩

theorem exists_contract (t : Thin P (Fintype.card (Box q)) ψ) (h : ∀ i e, (∀ d, e ≠ up q d) → P.v (coeff e (ψ i)) ≤ P.v P.p) :
    ∃ G, IsAut P.v G ∧ (∀ i d, coeff d (G i) = coeff (up q d) (ψ i)) ∧ ∀ i, IsBoundedOnPolydisc P.v 1 (P.v P.p) (ψ i - G.comp (frob q) i) := by
  obtain ⟨χ, rfl, f, l⟩ := t
  obtain ⟨G, hG⟩ : ∃ G : Germ ι ι P.v.integer, ∀ i d, coeff d (G i) = coeff (up q d) (χ i) :=
    ⟨⟨fun i d => coeff (up q d) (χ i), fun i => show coeff (up q 0) (χ i) = 0 by simp⟩, fun _ _ => rfl⟩
  have near (i e) : P.v (coeff e (χ i - G.comp (frob q) i)).1 ≤ P.v P.p := by
    by_cases! k : ∀ d, e ≠ up q d
    · simpa [coeff_off _ k] using h i e k
    · obtain ⟨d, rfl⟩ := k; simp [hG]
  have E : χ.map (reduce P) = (G.map (reduce P)).comp (frob q) := by
    rw [show frob q = (frob q).map (reduce P) by ext1; simp, ← Germ.map_comp]
    ext i e; exact sub_eq_zero.1 ((map_sub (reduce P) (coeff e (χ i)) (coeff e (G.comp (frob q) i))).symm.trans (reduce_eq_zero ((near i e).trans_lt P.v_lt)))
  refine ⟨G.map P.v.integer.subtype, ⟨fun i => le_one_iff.2 fun d => (coeff d (G i)).2, ?_⟩, by simp [hG], fun i => le_one_iff.2 fun e => ?_⟩
  · rw [det_map]
    exact eq_of_le_of_not_lt (jacobian G).det.2 fun k => isUnit_of_length (E ▸ f) (E ▸ l) ((det_map ..).trans (reduce_eq_zero k))
  · rw [show frob q = (frob q).map P.v.integer.subtype by ext1; simp, ← Germ.map_comp]; exact near i e

theorem inv_apply {k : Type} [CommRing k] {ψ : Germ ι ι k} (u : IsUnit (jacobian ψ)) (i) : ψ.inv.pull (ψ i) = X i := congr($(Germ.comp_inv u) i)

theorem pderiv_le (l : IsLog P.v L) (l' : IsLog P.v (L.comp ψ)) (u : IsUnit (jacobian L)) (m : Maps P.v 1 1 ψ) (s : ∀ i ∉ S, ψ i = X i)
    (z : ∀ i, ∀ j ∈ S, P.v (jacobian ψ i j) ≤ P.v P.p) {j} (h : j ∈ S) : ∀ i, IsBoundedOnPolydisc P.v 1 (P.v P.p) (pderiv j (ψ i)) := by
  choose a e using fun i => Matrix.vecMul_surjective_iff_isUnit.2 u (Pi.single i 1 - fun k => if k ∈ S then 0 else jacobian ψ i k)
  have o {k} (n : k ∉ S) : pderiv j (ψ k) = 0 := by rw [s k n, pderiv_X_of_ne (ne_of_mem_of_not_mem h n).symm]
  refine IsBoundedOnPolydisc.of_mulVec (A := fun i k => if k ∈ S then ψ.pull (pderiv k (∑ r, a i r • L r)) else if i = k then 1 else 0) (fun i k => ?_) (fun i k => ?_) fun i => .inr ?_
  · split_ifs
    · refine m.pull (l _ _ (fun r => (congrArg P.v (congrFun (e i) r)).trans_le (P.v.map_sub_le ?_ ?_)) k)
      · rw [Pi.single_apply]; split_ifs <;> simp
      · dsimp only; split_ifs <;> simp [m.jacobian_le]
    exacts [.one, .zero]
  · by_cases n : k ∈ S
    · simpa [n, constantCoeff_pderiv, Matrix.vecMul, dotProduct, Germ.jacobian_apply, Pi.single_apply, eq_comm (a := k)] using congrFun (e i) k
    · simp [n]
  refine (l' (a i) _ (fun r => ?_) j).congr ?_
  · have E (k) : (if k ∈ S then 0 else jacobian ψ i k) * jacobian ψ k r = if k = r then if r ∈ S then 0 else jacobian ψ i r else 0 := by
      by_cases n : k ∈ S <;> obtain rfl | c := eq_or_ne k r <;> simp [*, Germ.jacobian_apply ψ k, coeff_X, Finsupp.single_left_inj, Ne.symm]
    simp only [Germ.jacobian_comp, ← Matrix.vecMul_vecMul, e, Matrix.sub_vecMul, Matrix.single_one_vecMul, Pi.sub_apply]
    simp only [Matrix.vecMul, dotProduct, E]
    by_cases n : r ∈ S <;> simp [n, z]
  · rw [show ∑ r, a i r • L.comp ψ r = ψ.pull (∑ r, a i r • L r) by simp, pderiv_pull]
    exact Finset.sum_congr rfl fun k _ => by by_cases n : k ∈ S <;> simp [n, o]

theorem exists_normal (l : IsLog P.v L) (l' : IsLog P.v (L.comp ψ)) (u : IsUnit (jacobian L)) (m : Maps P.v 1 1 ψ) (s : ∀ i ∉ S, ψ i = X i)
    (z : ∀ i, ∀ j ∈ S, P.v (jacobian ψ i j) ≤ P.v P.p) (t : Thin P (P.p ^ S.card) ψ) :
    ∃ G, IsAut P.v G ∧ (∀ i d, coeff d (G i) = coeff (up (powers P S) d) (ψ i)) ∧ (∀ i ∉ S, G i = X i) ∧
      Shape P.v (powers P S) (fun i => if i ∈ S then P.v P.p else 0) (G.inv.comp ψ) := by
  obtain ⟨G, a, e, n⟩ := exists_contract (q := powers P S) (P := P) (ψ := ψ) (by rwa [card_powers]) fun i e h => by
    obtain ⟨j, k, nd⟩ : ∃ j ∈ S, ¬P.p ∣ e j := by
      by_contra! k
      exact h (Finsupp.equivFunOnFinite.symm fun j => e j / powers P S j) (Finsupp.ext fun j => (Nat.mul_div_cancel' (by rw [coe_powers]; split_ifs <;> simp [*])).symm)
    obtain ⟨d, rfl⟩ := le_iff_exists_add'.1 (Finsupp.single_le_iff (i := j) (x := 1) (f := e).2 (Nat.pos_of_ne_zero fun z => nd (by simp [z])))
    have o := P.v_natCast_eq.2 (P.prime.coprime_iff_not_dvd.2 nd).symm
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one] at o
    simpa only [coeff_pderiv, map_mul, o, mul_one] using (pderiv_le l l' u m s z k i).coeff_le d
  have fix (i) (h : i ∉ S) : G i = X i := ext fun d => by rw [e, s i h, ← coeff_up (q := powers P S) (X i) d]; simp [coe_powers, h]
  refine ⟨G, a, e, fix, fun i => ⟨1, .one, map_one _, ?_⟩⟩
  by_cases h : i ∈ S
  · simpa only [h, ite_true, Germ.comp_pull, show G.pull (G.inv i) = X i from congr($(Germ.inv_comp a.isUnit) i), Germ.pull_X, frob_apply, mul_one, Germ.comp_apply] using
      m.pull_near (a.maps.comp (ψ := frob _) fun i => by simpa using (IsBoundedOnPolydisc.X (v := P.v) (ρ := 1) i).pow _) n (a.inv.maps i)
  · simpa [show G.inv i = X i by simpa [fix i h] using inv_apply a.isUnit i, s i h, coe_powers, h] using IsBoundedOnPolydisc.zero

end SteinbergForms.Legs.Congr
