import Gln.Reciprocity.AllWeights.AutomorphicForms.Descent.ProjectionFormula

noncomputable section

open NumberField IsDedekindDomain Filter
open scoped ComplexConjugate

namespace ReciprocityAllWeights

structure Quadratic (F : Type) [Field F] where
  K : Type
  [field : Field K]
  [number : NumberField K]
  [algebra : Algebra F K]
  two : Module.finrank F K = 2

attribute [instance] Quadratic.field Quadratic.number Quadratic.algebra

variable {S : Setting} (L : S.Laws) {F : Type} [Field F] [NumberField F]

def Quadratic.sign (Q : Quadratic F) (v : Place F) : ℝ := splitCount Q.K v - 1

namespace Setting.Laws
include L

theorem unramified_over {K : Type} [Field K] [NumberField K] [Algebra F K] {v : Place F} (good : S.char v ∉ ramifiedPrimes K) (w : Place K)
    (e : w.under (𝓞 F) = v) : w.asIdeal.ramificationIdx (𝓞 F) = 1 :=
  L.ramificationIdx_eq_one (by rwa [← L.char_under (F := F), e])

theorem sign_eq (Q : Quadratic F) {v : Place F} (good : S.char v ∉ ramifiedPrimes Q.K) : Q.sign v = 1 ∨ Q.sign v = -1 := by
  obtain ⟨-, -, -, e⟩ | ⟨-, -, -, -, -, -, e⟩ := quadratic_cases Q.K Q.two v (L.unramified_over good)
  · right; simp [Quadratic.sign, e]
  · left; norm_num [Quadratic.sign, e]

theorem permutation_eq (Q : Quadratic F) {v : Place F} (good : S.char v ∉ ramifiedPrimes Q.K) :
    permutation F Q.K v = {1} + {(Q.sign v : ℂ)} := by
  obtain ⟨w, all, f, e⟩ | ⟨w, w', ne, all, f, f', e⟩ := quadratic_cases Q.K Q.two v (L.unramified_over good)
  · rw [permutation, show {u : Place Q.K | u.under (𝓞 F) = v} = {w} from Set.ext all, finsum_mem_singleton, f, Multiset.singleton_bind,
      Polynomial.nthRoots_two_one, add_comm]
    simp [Quadratic.sign, e]
  · rw [permutation, show {u : Place Q.K | u.under (𝓞 F) = v} = {w, w'} from Set.ext all, finsum_mem_pair ne, f, f', Multiset.singleton_bind,
      show Q.sign v = 1 by norm_num [Quadratic.sign, e]]
    simp [Polynomial.nthRoots, ← Polynomial.C_1, -map_one]

theorem inner_self_of_sign {x : Place F → ℂ} (h : ∀ᶠ v in cofinite, x v = 1 ∨ x v = -1) : S.Inner x x 1 :=
  L.means.congr (L.field F).mean_card <| (L.eventually_above h).mono fun p k _ => by
    rw [Finset.sum_congr rfl (g := fun _ => 1) fun v hv => by rcases k v (L.mem_degreeOne.1 hv).1 with e | e <;> simp [e]]
    simp

theorem automorphic_sign (Q : Quadratic F) : S.Automorphic (ramifiedPrimes Q.K) fun v : Place F => {(Q.sign v : ℂ)} := by
  classical
  obtain ⟨ι, _, Y, part, sum⟩ := (L.field F).parts ((L.field F).permute Q.K)
  have almost := (L.tendsto_char (F := F)).eventually (ramifiedPrimes Q.K).eventually_cofinite_notMem
  have one := (L.field F).mono (L.field F).one (Finset.empty_subset (ramifiedPrimes Q.K))
  choose m inner using fun i => (L.field F).exists_inner one (part i).2.1
  have all := L.inner_sum (z := traces (permutation F Q.K)) inner (almost.mono fun v good => by simp only [traces, sum v good, Multiset.sum_sum])
  have total : ∑ i, (m i : ℝ) = 1 := L.mean_unique all <| L.means.congr (L.field Q.K).mean_card <| (L.eventually_above almost).mono fun p k _ => by
    have projection := L.inducedTrace_baseChange (K := Q.K) (fun _ : Place F => {1}) p
    rw [Finset.sum_congr rfl (g := fun v => traces (fun _ : Place F => {1}) v * splitCount Q.K v) fun v hv => by
      simp [traces, L.permutation_eq Q (k v (L.mem_degreeOne.1 hv).1), Quadratic.sign], ← inducedTrace, ← projection]
    simp [inducedTrace, traces, baseChange]
  obtain ⟨i, -, pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (total.trans_ne one_ne_zero)
  have le : (1 : ℝ) ≤ m i := Nat.one_le_cast_iff_ne_zero.2 (Nat.cast_ne_zero.1 pos)
  have rest (v) (good : S.char v ∉ ramifiedPrimes Q.K) : ∑ j ∈ Finset.univ.erase i, Y j v = {(Q.sign v : ℂ)} := by
    have same := (L.field F).apply_eq one (part i).2.1 (L.inner_self_of_sign (.of_forall fun v => by simp [traces])) (part i).2.2 (inner i)
      (by linarith) good
    have := (L.permutation_eq Q good).symm.trans (sum v good)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← same] at this
    exact (add_left_cancel this).symm
  obtain ⟨v, -, good⟩ := ((L.field F).frequently.and_eventually almost).exists
  obtain ⟨j, single⟩ : ∃ j, Finset.univ.erase i = {j} := by
    refine Finset.card_eq_one.1 (le_antisymm ?_ (Finset.nonempty_of_sum_ne_zero ((rest v good).trans_ne (by simp))).card_pos)
    have card := congrArg Multiset.card (rest v good)
    rw [Multiset.card_sum, Multiset.card_singleton] at card
    rw [← card, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun j _ => Multiset.card_pos.2 ((L.field F).unit (part j).2.1 v good).1
  exact (L.field F).congr (part j).2.1 fun v good => by rw [← rest v good, single, Finset.sum_singleton]

theorem mean_of_agree (Q Q' : Quadratic F) {u : Place F} (degree : residueDegree u = 1) (good : S.char u ∉ ramifiedPrimes Q.K)
    (good' : S.char u ∉ ramifiedPrimes Q'.K) (agree : ∀ v : Place F, S.char v = S.char u → (Q.sign v * Q'.sign v = 1 ↔ v = u)) :
    S.Mean (fun p => S.inducedTrace (Q.sign * Q'.sign) p ^ 2) 1 := by
  have both := (L.field F).mul ((L.field F).mono (L.automorphic_sign Q) (Finset.subset_union_left (s₂ := ramifiedPrimes Q'.K)))
    ((L.field F).mono (L.automorphic_sign Q') Finset.subset_union_right)
  have eq : product (fun v : Place F => {(Q.sign v : ℂ)}) (fun v => {(Q'.sign v : ℂ)}) = fun v => {((Q.sign v * Q'.sign v : ℝ) : ℂ)} := by
    ext1 v
    simp [product]
  rw [eq] at both
  have cusp := (L.field F).cuspidal_induction both (ramifiedPrimes_mono.trans Finset.subset_union_left) (L.inner_self_of_sign <|
    (L.tendsto_char.eventually (ramifiedPrimes Q.K ∪ ramifiedPrimes Q'.K).eventually_cofinite_notMem).mono fun v k => by
      rcases L.sign_eq Q (Finset.notMem_union.1 k).1 with a | a <;> rcases L.sign_eq Q' (Finset.notMem_union.1 k).2 with b | b <;>
        simp [traces, a, b]) (Finset.notMem_union.2 ⟨good, good'⟩) degree fun v e => by
    rw [← agree v e, Multiset.mem_singleton, eq_comm, Complex.ofReal_eq_one]
  simpa only [L.inner_induced_iff, traces, Multiset.sum_singleton, inducedTrace, ← Complex.ofReal_sum, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Complex.ofReal_re, sq, Pi.mul_apply] using cusp

theorem exists_quadratic (T : Finset ℕ) (unramified : ∀ p ∈ T, p ∉ ramifiedPrimes F) (s : Place F → Prop) [DecidablePred s] :
    ∃ Q : Quadratic F, (∀ p ∈ T, p ∉ ramifiedPrimes Q.K) ∧ ∀ v, S.char v ∈ T → Q.sign v = if s v then 1 else -1 := by
  classical
  obtain ⟨K, _, _, _, two, type⟩ := exists_field F 2 le_rfl (T.biUnion (S.above F)) s
  replace type (v : Place F) (mem : S.char v ∈ T) := type v (Finset.mem_biUnion.2 ⟨_, mem, (L.field F).mem_above.2 rfl⟩)
  refine ⟨⟨K, two⟩, fun p mem => L.notMem_ramifiedPrimes (unramified p mem) fun w e =>
    (type _ (by rwa [L.char_under, e])).1 w rfl, fun v mem => ?_⟩
  obtain ⟨unr, inert, split⟩ := type v mem
  obtain ⟨w, all, f, e⟩ | ⟨w, w', ne, all, f, f', e⟩ := quadratic_cases K two v unr
  · rw [if_neg fun k => ?_]
    · simp [Quadratic.sign, e]
    obtain ⟨w₁, w₂, ne, both, -⟩ := split k
    exact ne (((all w₁).1 ((both w₁).2 (.inl rfl))).trans ((all w₂).1 ((both w₂).2 (.inr rfl))).symm)
  · rw [if_pos (by_contra fun k => by simpa [f] using inert k w ((all w).2 (.inl rfl)))]
    norm_num [Quadratic.sign, e]

theorem exists_places {X : Type 1} (old : Finset X) (bad : X → Finset ℕ) : ∃ u : X → Place F,
    (∀ x ∈ old, residueDegree (u x) = 1 ∧ S.char (u x) ∉ bad x) ∧ Set.InjOn (fun x => S.char (u x)) old := by
  classical
  obtain ⟨u₀, -⟩ := (L.field F).frequently.exists
  induction old using Finset.induction_on with
  | empty => exact ⟨fun _ => u₀, by simp, by simp⟩
  | insert a s out ih =>
    obtain ⟨u, each, inj⟩ := ih
    obtain ⟨t, one, off⟩ := ((L.field F).frequently.and_eventually
      (L.tendsto_char.eventually (bad a ∪ s.image fun x => S.char (u x)).eventually_cofinite_notMem)).exists
    rw [Finset.notMem_union] at off
    have same (x) (hx : x ∈ s) : Function.update u a t x = u x := Function.update_of_ne (ne_of_mem_of_not_mem hx out) ..
    refine ⟨Function.update u a t, Finset.forall_mem_insert .. |>.2 ⟨by simp [one, off.1], fun x hx => same x hx ▸ each x hx⟩, ?_⟩
    rw [Finset.coe_insert, Set.injOn_insert out]
    refine ⟨inj.congr fun x hx => by simp only [same x hx], fun ⟨x, hx, e⟩ => off.2 (Finset.mem_image.2 ⟨x, hx, ?_⟩)⟩
    simpa only [same x hx, Function.update_self] using e

theorem exists_independent : ∃ Q : ℕ → Quadratic F,
    Pairwise fun j k => S.Mean (fun p => S.inducedTrace ((Q j).sign * (Q k).sign) p ^ 2) 1 := by
  classical
  obtain ⟨Q, -, pairs⟩ := exists_seq_of_forall_finset_exists (fun _ : Quadratic F => True)
    (fun Q Q' => S.Mean (fun p => S.inducedTrace (Q.sign * Q'.sign) p ^ 2) 1) fun old _ => by
      obtain ⟨u, each, inj⟩ := L.exists_places (F := F) old fun Q => ramifiedPrimes Q.K
      obtain ⟨Q', smooth, value⟩ := L.exists_quadratic (old.image fun Q => S.char (u Q))
        (Finset.forall_mem_image.2 fun Q mem k => (each Q mem).2 (ramifiedPrimes_mono k))
        fun v => ∀ Q ∈ old, S.char v = S.char (u Q) → (Q.sign v = 1 ↔ v = u Q)
      refine ⟨Q', trivial, fun Q mem => L.mean_of_agree Q Q' (each Q mem).1 (each Q mem).2 (smooth _ (Finset.mem_image_of_mem _ mem)) fun v e => ?_⟩
      have iff : (∀ Q ∈ old, S.char v = S.char (u Q) → (Q.sign v = 1 ↔ v = u Q)) ↔ (Q.sign v = 1 ↔ v = u Q) :=
        ⟨fun k => k Q mem e, fun k R hR e' => inj mem hR (e.symm.trans e') ▸ k⟩
      rw [value v (e ▸ Finset.mem_image_of_mem _ mem)]
      simp only [iff]
      generalize (v = u Q) = P
      rcases L.sign_eq Q (e ▸ (each Q mem).2 : S.char v ∉ _) with a | a <;> by_cases c : P <;> norm_num [a, c]
  exact ⟨Q, fun j k ne => ne.lt_or_gt.elim (pairs j k) fun lt => by simpa only [mul_comm] using pairs k j lt⟩

end Setting.Laws

end ReciprocityAllWeights
