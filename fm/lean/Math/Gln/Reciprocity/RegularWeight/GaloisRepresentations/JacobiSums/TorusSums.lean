import Gln.Reciprocity.RegularWeight.GaloisRepresentations.JacobiSums.OddTraceStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.PadicRootsOfUnity
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.SolubleTowers
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Finset

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSum
open DworkFamily DworkFamily.M DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums DworkFamily.StickelbergerRootsOfUnity

def TSg (N s : ℕ) (P : Ideal Zb) (Q : ℕ) (b : Fin s → ZMod N) : Qb :=
  ∑ y ∈ (Fintype.piFinset fun _ : Fin s => residueFieldNonzeroElements P Q).filter (fun y => ∑ k, y k = 0),
    ∏ k, chr N P Q (y k) ^ (b k).val

lemma TS_eq_TSg (N : ℕ) (P : Ideal Zb) (Q : ℕ) (b : Fin N → ZMod N) : TorusJacobiSum₃ N P Q b = TSg N N P Q b := rfl

variable {Q N : ℕ} [Fact Q.Prime] {P : Ideal Zb} [hP : P.IsMaximal]

lemma mem_finiteFieldUnits_iff (hp : (Q : Zb) ∈ P) (hfq : ∀ x, x ∈ fq P Q ↔ x ^ Q = x) (x : Zb ⧸ P) :
    x ∈ residueFieldNonzeroElements P Q ↔ ∃ y : ZMod Q, y ≠ 0 ∧ zmodToResidueField hp y = x := by
  let _ : Field (Zb ⧸ P) := Ideal.Quotient.field P
  have pp := (Fact.out : Q.Prime)
  simp only [residueFieldNonzeroElements, Finset.mem_filter, hfq]
  constructor
  · rintro ⟨h1, h2⟩
    have : x ^ (Q - 1) = 1 := by
      have e : x ^ (Q - 1) * x = 1 * x := by rw [← pow_succ, Nat.sub_add_cancel pp.one_le, h1, one_mul]
      exact mul_right_cancel₀ h2 e
    obtain ⟨y, hy, rfl⟩ := exists_eq_zmodToResidueField_of_pow_eq_one hp this
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨by rw [← map_pow, ZMod.pow_card], fun h => hy ?_⟩
    exact (zmodToResidueField hp).injective (by rw [h, map_zero])

lemma torusJacobiSum_eq_sum_zmod (hp : (Q : Zb) ∈ P) (hfq : ∀ x, x ∈ fq P Q ↔ x ^ Q = x) {s : ℕ} (b : Fin s → ZMod N) :
    TSg N s P Q b = ∑ y : Fin s → ZMod Q, if (∀ i, y i ≠ 0) ∧ ∑ i, y i = 0 then
      ∏ i, powerResidueTeichmullerChar N ((Q - 1) / N) P (zmodToResidueField hp) (y i) ^ (b i).val else 0 := by
  let _ : Field (Zb ⧸ P) := Ideal.Quotient.field P
  have inj : Function.Injective (zmodToResidueField hp) := (zmodToResidueField hp).injective
  rw [← Finset.sum_filter]
  have hS : (Fintype.piFinset fun _ : Fin s => residueFieldNonzeroElements P Q).filter (fun y => ∑ k, y k = 0) =
      (univ.filter fun y : Fin s → ZMod Q => (∀ i, y i ≠ 0) ∧ ∑ i, y i = 0).image
        (fun y => fun i => zmodToResidueField hp (y i)) := by
    ext x
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, hsum⟩
      choose y hy0 hy using fun i => (mem_finiteFieldUnits_iff hp hfq (x i)).1 (hx i)
      refine ⟨y, ⟨hy0, inj ?_⟩, funext hy⟩
      rw [map_sum, map_zero]; simp only [hy]; exact hsum
    · rintro ⟨y, ⟨hy0, hsum⟩, rfl⟩
      refine ⟨fun i => (mem_finiteFieldUnits_iff hp hfq _).2 ⟨y i, hy0 i, rfl⟩, ?_⟩
      rw [← map_sum, hsum, map_zero]
  unfold TSg
  rw [hS, Finset.sum_image (fun y _ y' _ e => funext fun i => inj (congrFun e i))]
  refine Finset.sum_congr rfl fun y hy => ?_
  simp only [Finset.mem_filter] at hy
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [powerResidueTeichmullerChar, if_neg (hy.2.1 i), chr]

lemma residueCharacter_mul (hp : (Q : Zb) ∈ P) (N0 : 0 < N) (hm : ¬ Q ∣ N) (hd : N ∣ Q - 1) (x y : ZMod Q) :
    powerResidueTeichmullerChar N ((Q - 1) / N) P (zmodToResidueField hp) (x * y) =
      powerResidueTeichmullerChar N ((Q - 1) / N) P (zmodToResidueField hp) x * powerResidueTeichmullerChar N ((Q - 1) / N) P (zmodToResidueField hp) y := by
  by_cases hx : x = 0
  · simp [powerResidueTeichmullerChar, hx]
  by_cases hy : y = 0
  · simp [powerResidueTeichmullerChar, hy]
  have r : ∀ t : ZMod Q, t ≠ 0 → (zmodToResidueField hp t ^ ((Q - 1) / N)) ^ N = 1 := fun t ht => by
    rw [← pow_mul, Nat.div_mul_cancel hd, ← map_pow, ZMod.pow_card_sub_one_eq_one ht, map_one]
  simp only [powerResidueTeichmullerChar, if_neg hx, if_neg hy, if_neg (mul_ne_zero hx hy), map_mul, mul_pow]
  exact teichmuller_mul₂ hp N0 hm (r x hx) (r y hy)

lemma sum_wch_pow_eq_zero (hp : (Q : Zb) ∈ P) (N0 : 0 < N) (hm : ¬ Q ∣ N) (hd : N ∣ Q - 1) {c : ℕ} (c0 : 0 < c)
    (c1 : c < N) : ∑ t : ZMod Q, powerResidueTeichmullerChar N ((Q - 1) / N) P (zmodToResidueField hp) t ^ c = 0 := by
  let _ : Field (Zb ⧸ P) := Ideal.Quotient.field P
  have pp := (Fact.out : Q.Prime)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod Q)ˣ)
  have og : orderOf g = Q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hNe : N * ((Q - 1) / N) = Q - 1 := Nat.mul_div_cancel' hd
  have g0 : (g : ZMod Q) ≠ 0 := g.ne_zero
  have w1 : powerResidueTeichmullerChar N ((Q - 1) / N) P (zmodToResidueField hp) (g : ZMod Q) ^ c ≠ 1 := by
    intro h
    have r : (zmodToResidueField hp (g : ZMod Q) ^ ((Q - 1) / N)) ^ N = 1 := by
      rw [← pow_mul, mul_comm, hNe, ← map_pow, ZMod.pow_card_sub_one_eq_one g0, map_one]
    obtain ⟨z, hz1, hz2⟩ := exists_lift hP hp N0 hm r
    rw [powerResidueTeichmullerChar, if_neg g0, ← hz2, tch_mk_of_pow_eq_one hP hp N0 hm hz1] at h
    have h2 : z ^ c = 1 := NumberField.RingOfIntegers.ext (by simpa using h)
    have h3 : (g : ZMod Q) ^ ((Q - 1) / N * c) = 1 := by
      apply (zmodToResidueField hp).injective
      rw [map_pow, map_one, pow_mul, ← hz2, ← map_pow, h2, map_one]
    have h4 : g ^ ((Q - 1) / N * c) = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact h3)
    have h5 := orderOf_dvd_of_pow_eq_one h4
    rw [og] at h5
    have h6 : N * ((Q - 1) / N) ∣ c * ((Q - 1) / N) := by rw [hNe, mul_comm c]; exact h5
    have e0 : 0 < (Q - 1) / N := by
      rcases Nat.eq_zero_or_pos ((Q - 1) / N) with h | h
      · rw [h, mul_zero] at hNe; have := pp.two_le; omega
      · exact h
    have := Nat.le_of_dvd c0 ((Nat.mul_dvd_mul_iff_right e0).1 h6)
    omega
  have shift : ∑ t : ZMod Q, powerResidueTeichmullerChar N ((Q - 1) / N) P (zmodToResidueField hp) (g : ZMod Q) ^ c *
      powerResidueTeichmullerChar N ((Q - 1) / N) P (zmodToResidueField hp) t ^ c = ∑ t : ZMod Q, powerResidueTeichmullerChar N ((Q - 1) / N) P (zmodToResidueField hp) t ^ c :=
    Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod Q) g0) _ _ fun t => by
      rw [← mul_pow, ← residueCharacter_mul hp N0 hm hd]; rfl
  have : (powerResidueTeichmullerChar N ((Q - 1) / N) P (zmodToResidueField hp) (g : ZMod Q) ^ c - 1) *
      ∑ t : ZMod Q, powerResidueTeichmullerChar N ((Q - 1) / N) P (zmodToResidueField hp) t ^ c = 0 := by
    rw [sub_mul, Finset.mul_sum, shift, one_mul, sub_self]
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 w1)

end DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSum
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Finset

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSumEvaluation
open DworkFamily DworkFamily.M DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums DworkFamily.StickelbergerRootsOfUnity DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSum

variable {Q N : ℕ} [Fact Q.Prime] {P : Ideal Zb} [hP : P.IsMaximal]

lemma character_zero₅ (hp : (Q : Zb) ∈ P) : powerResidueTeichmullerChar N ((Q - 1) / N) P (zmodToResidueField hp) 0 = 0 := by simp [powerResidueTeichmullerChar]

lemma torusJacobiSum_eq_mul_fermatTwistedCount (hp : (Q : Zb) ∈ P) (hfq : ∀ x, x ∈ fq P Q ↔ x ^ Q = x) (N0 : 0 < N) (hm : ¬ Q ∣ N)
    (hd : N ∣ Q - 1) {s : ℕ} (hs : 0 < s) (b : Fin s → ZMod N) (hb : ∀ i, b i ≠ 0) :
    TSg N s P Q b = ((Q : Qb) - 1) * fermatJacobiTwistedCount N s (-b) P Q := by
  have : NeZero N := ⟨N0.ne'⟩
  have pp := (Fact.out : Q.Prime)
  have Q1 : ((Q : Qb) - 1) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (by have := pp.two_le; omega : Q ≠ 1)
  have hNe : N * ((Q - 1) / N) = Q - 1 := Nat.mul_div_cancel' hd
  rw [fermatJacobiTwistedCount_eq hp N0 hm hNe hs (-b) (fun i => neg_ne_zero.2 (hb i)), ← mul_assoc, mul_inv_cancel₀ Q1, one_mul,
    torusJacobiSum_eq_sum_zmod hp hfq]
  have ex : ∀ i, N - ((-b) i).val = (b i).val := fun i => by
    rw [Pi.neg_apply, ZMod.neg_val, if_neg (hb i)]; have := ZMod.val_lt (b i); omega
  refine Fintype.sum_congr _ _ fun y => ?_
  simp only [ex]
  by_cases hy : ∀ i, y i ≠ 0
  · simp only [hy, true_and, ne_eq, not_false_eq_true, implies_true]
  · obtain ⟨i, hi⟩ : ∃ i, y i = 0 := by simpa using hy
    have h0 : ∏ k, powerResidueTeichmullerChar N ((Q - 1) / N) P (zmodToResidueField hp) (y k) ^ (b k).val = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [hi, character_zero₅ hp, zero_pow]
      exact fun h => hb i ((ZMod.val_eq_zero _).1 h)
    rw [if_neg (fun h => h.1 i hi), h0, ite_self]

lemma sum_t {A : Prop} [Decidable A] (S : ZMod Q) (F : Qb) :
    ∑ t : ZMod Q, (if (t ≠ 0 ∧ A) ∧ t + S = 0 then F else 0) = if A ∧ S ≠ 0 then F else 0 := by
  rw [Finset.sum_congr rfl (fun t _ => show (if (t ≠ 0 ∧ A) ∧ t + S = 0 then F else 0) =
      if t = -S then (if A ∧ S ≠ 0 then F else 0) else 0 by
    by_cases ht : t = -S
    · subst ht
      by_cases hS : S = 0
      · simp [hS]
      · simp [hS]
    · have : ¬ t + S = 0 := fun h => ht (eq_neg_of_add_eq_zero_left h)
      simp [ht, this])]
  rw [Finset.sum_ite_eq' Finset.univ (-S)]
  simp


lemma torusJacobiSum_succ_of_exponent_zero (hp : (Q : Zb) ∈ P) (hfq : ∀ x, x ∈ fq P Q ↔ x ^ Q = x) (N0 : 0 < N) (hm : ¬ Q ∣ N)
    (hd : N ∣ Q - 1) {s : ℕ} (hs : 0 < s) (b : Fin (s + 1) → ZMod N) (k0 : Fin (s + 1)) (hk0 : b k0 = 0)
    (hb : ∀ i, b (k0.succAbove i) ≠ 0) :
    TSg N (s + 1) P Q b = - TSg N s P Q (fun i => b (k0.succAbove i)) := by
  have : NeZero N := ⟨N0.ne'⟩
  have key : ∀ (t : ZMod Q) (y' : Fin s → ZMod Q),
      (if (∀ i, Fin.insertNth (α := fun _ => ZMod Q) k0 t y' i ≠ 0) ∧ ∑ i, Fin.insertNth (α := fun _ => ZMod Q) k0 t y' i = 0 then
        ∏ i, powerResidueTeichmullerChar N ((Q - 1) / N) P (zmodToResidueField hp) (Fin.insertNth (α := fun _ => ZMod Q) k0 t y' i) ^ (b i).val else 0) =
      if (t ≠ 0 ∧ ∀ i, y' i ≠ 0) ∧ t + ∑ i, y' i = 0 then
        ∏ i, powerResidueTeichmullerChar N ((Q - 1) / N) P (zmodToResidueField hp) (y' i) ^ (b (k0.succAbove i)).val else 0 := by
    intro t y'
    simp only [Fin.forall_iff_succAbove k0, Fin.sum_univ_succAbove _ k0, Fin.prod_univ_succAbove _ k0, hk0,
      Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, ZMod.val_zero, pow_zero, one_mul]
  rw [torusJacobiSum_eq_sum_zmod hp hfq, torusJacobiSum_eq_sum_zmod hp hfq, ← (Fin.insertNthEquiv (fun _ => ZMod Q) k0).sum_comp,
    Fintype.sum_prod_type]
  simp only [Fin.insertNthEquiv_apply]
  rw [Fintype.sum_congr _ _ fun t => Fintype.sum_congr _ _ fun y' => key t y', Finset.sum_comm]
  simp only [sum_t]
  have split : ∀ y' : Fin s → ZMod Q,
      (if (∀ i, y' i ≠ 0) ∧ ∑ i, y' i ≠ 0 then
        ∏ i, powerResidueTeichmullerChar N ((Q - 1) / N) P (zmodToResidueField hp) (y' i) ^ (b (k0.succAbove i)).val else 0) =
      ∏ i, powerResidueTeichmullerChar N ((Q - 1) / N) P (zmodToResidueField hp) (y' i) ^ (b (k0.succAbove i)).val -
      (if (∀ i, y' i ≠ 0) ∧ ∑ i, y' i = 0 then
        ∏ i, powerResidueTeichmullerChar N ((Q - 1) / N) P (zmodToResidueField hp) (y' i) ^ (b (k0.succAbove i)).val else 0) := by
    intro y'
    by_cases hA : ∀ i, y' i ≠ 0
    · by_cases hS : ∑ i, y' i = 0
      · simp [hA, hS]
      · simp [hA, hS]
    · obtain ⟨i, hi⟩ : ∃ i, y' i = 0 := by simpa using hA
      have h0 : ∏ k, powerResidueTeichmullerChar N ((Q - 1) / N) P (zmodToResidueField hp) (y' k) ^ (b (k0.succAbove k)).val = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [hi, character_zero₅ hp, zero_pow]
        exact fun h => hb i ((ZMod.val_eq_zero _).1 h)
      rw [if_neg (fun h => hA h.1), if_neg (fun h => hA h.1), h0, sub_zero]
  rw [Fintype.sum_congr _ _ split, Finset.sum_sub_distrib,
    ← Fintype.prod_sum (fun i t => powerResidueTeichmullerChar N ((Q - 1) / N) P (zmodToResidueField hp) t ^ (b (k0.succAbove i)).val)]
  have z : ∏ i : Fin s, ∑ t : ZMod Q, powerResidueTeichmullerChar N ((Q - 1) / N) P (zmodToResidueField hp) t ^ (b (k0.succAbove i)).val = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hs⟩) ?_
    refine sum_wch_pow_eq_zero hp N0 hm hd (Nat.pos_of_ne_zero fun h => hb _ ((ZMod.val_eq_zero _).1 h)) (ZMod.val_lt _)
  rw [z, zero_sub]

end DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSumEvaluation
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.W
namespace RootsOfUnityTower
open PolarisedDeformation PolarisedDeformation.ke DworkFamily.SolubleExtensionTower

theorem twr_sup_cyc_of_split (k : Fld) (N : ℕ) (fk : Fd k) (hN : N.Prime)
    (hs : ∀ P : Ideal Zb, P.IsMaximal → (N : Zb) ∈ P → Spl k P) : FieldTower₃ k (k ⊔ cyc N) := by
  have f1 := fd_cyc hN.pos
  have hfd : ∀ L m : Fld, FieldTower₃ k L → m ≤ cyc N → Fd (L ⊔ m) := fun L m tL hm =>
    fd_sup_of_le_cyclotomic₂ (fieldTower_isUnramifiedCMField_and_le tL fk).1 hN hm fun P hP hNP =>
      spl_of_tower tL (fieldTower_isUnramifiedCMField_and_le tL fk).1 (hs P hP hNP)
  have ram : ∀ P : Ideal Zb, P.IsMaximal → Spl k P ∨ Ine P ≤ Gal (cyc N) := fun P hP => by
    by_cases hNP : (N : Zb) ∈ P
    · exact Or.inl (hs P hP hNP)
    · refine Or.inr fun g hg => ?_
      obtain ⟨p, hp', hpP⟩ := exists_prime_under P
      exact unram_cyc hp' hN (fun e => hNP (by rw [← e]; exact hpP)) P hP hpP hg
  have nG : (Gal (cyc N)).Normal := ⟨fun g hg a => norm_cyc hN le_rfl a hg⟩
  have sol : SolStep ⊥ (cyc N) := ⟨bot_le, f1, inferInstance, Group.isSolvable_of_comm fun a b => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    exact comm_cyc hN (b : G) (a : G)⟩
  exact tower_sup_of_solubleStep fk hfd ram _ ⊥ k rfl sol bot_le Relation.ReflTransGen.refl

end RootsOfUnityTower
end DeRhamReciprocity.W
end
end
