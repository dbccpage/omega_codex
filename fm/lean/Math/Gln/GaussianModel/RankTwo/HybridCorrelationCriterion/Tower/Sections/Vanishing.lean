import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.ConditionCount
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Ideals.Pullback

namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Nagata Stair Finset SubsystemClass
variable {A : Multi} {n : ℕ} [NeZero n] {α : Type} {u : ℕ → ℕ} {R : ℕ}

omit [NeZero n] in
theorem prod_subsystemClassMk {Ω : Lin} [Tensor Ω] {S : α → Set Site} {C N A : α → Ω.Sub Unit} (d : Pairwise fun i j => Disjoint (S i) (S j))
    (o : ∀ a, On (S a) (C a) ∧ On (S a) (N a) ∧ On (S a) (A a)) (s : Finset α) : ∏ a ∈ s, subsystemClassMk (C a) (N a) (A a) = subsystemClassMk (s.inf C) (s.inf N) (s.sup A) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s new h =>
    have off {X : Ω.Sub Unit} {b} (m : b ∈ s) (x : On (S b) X) : On (S a)ᶜ X := On.compl x (d (ne_of_mem_of_not_mem m new).symm)
    rw [prod_cons, h, inf_cons, inf_cons, sup_cons]
    exact subsystemClassMk_mul (o a).1 (o a).2.1 (o a).2.2 (Class.finsetInf _ fun b m => off m (o b).1) (Class.finsetInf _ fun b m => off m (o b).2.1)
      (Class.finsetSup _ fun b m => off m (o b).2.2)

variable (u R) in
def Contains (I : ℕ → SubsystemClass (MultiSurfaceFunctions n A.k)) (H : Fin n → ℕ → ℕ → SubsystemClass (Fun A.k)) (s : Finset (Fin n)) : Prop :=
  ∀ s' ⊆ s, ∀ t : Fin n → ℕ, ∑ j ∈ s', (t j + 1) = R + 1 → ∀ X, IsPart (A.scaled u n) X →
    localShare (A.scaled u n) I X ≤ localShare (A.scaled u n) (∏ j ∈ s', fun i => (Fun.value A.k j).subsystemMap (H j (t j) i)) X

theorem localShare_stair {I : ℕ → SubsystemClass (MultiSurfaceFunctions n A.k)} {H} {s : Finset (Fin n)} {F : Fin n → ℕ → ℕ → (Fun A.k).Sub Unit} {D : Fin n → ℕ → (Fun A.k).Sub Unit}
    {S : Fin n → Set Site} {Y : ℕ → (MultiSurfaceFunctions n A.k).Sub Unit} {c e : ℝ} (d : Pairwise fun i j => Disjoint (S i) (S j)) (o : ∀ j t i, On (S j) (F j t i)) (o' : ∀ j i, On (S j) (D j i))
    (ideal : IsIdeal (A.scaled u n) I) (has : Contains u R I H s) (div : divisor (A.scaled u n) I ≤ c • NS.H _) (e0 : 0 ≤ e)
    (x : ∀ (j : Fin n) t, IsPart (fam (A.ground j) u) fun i => subsystemClassMk (F j t i) (F j 0 i) (D j i))
    (near : ∀ j ∈ s, ∀ t ≤ R, IsIdeal (fam (A.ground j) u) (H j t) ∧ Short (localShare (fam (A.ground j) u) (H j t) fun i => subsystemClassMk (F j (t + 1) i) (F j 0 i) (D j i)) e)
    (far : ∀ j ∉ s, ∀ t, limShare (fam (A.ground j.1) u) (fun i => subsystemClassMk (F j (t + 1) i) (F j 0 i) (D j i)) * c ≤ e)
    (y : ∀ᶠ i in 𝒩, (A.var n).const (Y i) ∧ Y i ≤ stair (fun j t => Fun.value A.k j (F j t i)) univ (R + 1)) :
    localShare (A.scaled u n) I (fun i => subsystemClassMk (Y i) (univ.inf fun j => Fun.value A.k j (F j 0 i)) (univ.sup fun j => Fun.value A.k j (D j i))) ≤
      ((R + 2) ^ n * (n * e)) • NS.H _ := by
  let X (j t i) := (Fun.value A.k j).subsystemMap (subsystemClassMk (F j t i) (F j 0 i) (D j i))
  have part (j t) : IsPart (A.scaled u n) (X j t) := Multi.isPart_value (x j t)
  let C (t : Fin n → ℕ) (i) := univ.inf fun j => Fun.value A.k j (F j (t j) i)
  let E (i) := univ.sup fun j => Fun.value A.k j (D j i)
  have eq (t : Fin n → ℕ) : ∏ j, X j (t j) = fun i => subsystemClassMk (C t i) (C 0 i) (E i) := funext fun i => by
    simp only [Finset.prod_apply, X, SitedFieldEmbedding.subsystemMap_subsys]
    exact prod_subsystemClassMk d (fun j => ⟨SitedFieldEmbedding.on _ (o ..), SitedFieldEmbedding.on _ (o ..), SitedFieldEmbedding.on _ (o' ..)⟩) _
  have parts (t) : IsPart (A.scaled u n) fun i => subsystemClassMk (C t i) (C 0 i) (E i) := eq t ▸ .prod fun _ _ => part ..
  have mem (t) : ∀ᶠ i in 𝒩, (A.var n).const (C t i) ∧ C t i ≤ C 0 i := (parts t).isOver.mono fun _ h => ⟨(over_subsystemClassMk.1 h).1, (over_subsystemClassMk.1 h).2.1⟩
  have sub {Z : ℕ → (MultiSurfaceFunctions n A.k).Sub Unit} (h : ∀ᶠ i in 𝒩, (A.var n).const (Z i) ∧ Z i ≤ C 0 i) : IsPart (A.scaled u n) fun i => subsystemClassMk (Z i) (C 0 i) (E i) :=
    (parts 0).of_whole (.of_forall fun _ => by simp) ((h.and (parts 0).isOver).mono fun _ h => over_subsystemClassMk.2 ⟨h.1.1, h.1.2, (over_subsystemClassMk.1 h.2).2.2⟩)
  have all : ∀ᶠ i in 𝒩, (A.var n).const ((univ.piAntidiag (R + 1)).sup (C · i)) ∧ (univ.piAntidiag (R + 1)).sup (C · i) ≤ C 0 i :=
    ((eventually_all_finset (univ.piAntidiag (R + 1))).2 fun t _ => mem t).mono fun _ h => ⟨Class.finsetSup _ fun t m => (h t m).1, Finset.sup_le fun t m => (h t m).2⟩
  have bound {t} (m : t ∈ (univ : Finset (Fin n)).piAntidiag (R + 1)) (j) : t j ≤ R + 1 := (single_le_sum (by simp) (mem_univ j)).trans (mem_piAntidiag.1 m).1.le
  refine (localShare_mono ideal (sub ((y.and all).mono fun _ h => ⟨h.1.1, h.1.2.trans h.2.2⟩)) (sub all) (y.mono fun _ h => subsystemClassMk_le h.2)).trans <|
    (localShare_finsetSup_le ideal (by simpa using (parts 0).whole) fun t _ => mem t).trans <| (sum_le_card_nsmul _ _ ((n * e) • NS.H _) fun t m => ?_).trans ?_
  swap
  · rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    refine smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) NS.H_nonneg
    exact_mod_cast (card_le_card (t := Fintype.piFinset fun _ : Fin n => range (R + 2)) fun t m => by simpa [Nat.lt_succ_iff] using bound m).trans_eq (by simp : _ = (R + 2) ^ n)
  have drop (s') : localShare (A.scaled u n) I (∏ j, X j (t j)) ≤ localShare (A.scaled u n) I (∏ j ∈ s', X j (t j)) := by
    rw [← prod_mul_prod_compl s']; exact localShare_mul_right ideal (.prod fun _ _ => part ..) (.prod fun _ _ => part ..)
  rw [← eq]
  by_cases! h : ∃ j ∉ s, t j ≠ 0
  · obtain ⟨j, out, z⟩ := h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero z
    have : limShare (A.scaled u n) (X j (k + 1)) * c ≤ e := by simpa only [limShare, X, SitedFieldEmbedding.share_subsystemMap] using! far j out k
    grw [drop {j}, prod_singleton, hk, localShare_le_smul ideal (part ..), smul_le_smul_of_nonneg_left div (part ..).share_mem.1, smul_smul]
    exact smul_le_smul_of_nonneg_right (this.trans (le_mul_of_one_le_left e0 (mod_cast NeZero.one_le))) NS.H_nonneg
  let s' : Finset (Fin n) := {j | t j ≠ 0}
  have succ {j} (m : j ∈ s') : t j - 1 + 1 = t j := Nat.sub_one_add_one (mem_filter.1 m).2
  have ss : s' ⊆ s := fun j m => by_contra fun k => (mem_filter.1 m).2 (h j k)
  replace near (j) (p : j ∈ s') := near j (ss p) (t j - 1) (Nat.sub_le_of_le_add (bound m j))
  grw [drop s', has s' ss (t · - 1) ((sum_congr rfl fun _ => succ).trans ((sum_filter_ne_zero _).trans (mem_piAntidiag.1 m).1)) _ (.prod fun _ _ => part ..),
    localShare_prod_prod (fun j p => Multi.isIdeal_value (near j p).1) fun _ _ => part ..,
    sum_le_card_nsmul _ _ (e • NS.H _) fun j p => succ p ▸ Multi.localShare_value_le (near j p).1 (x ..) e0 (near j p).2, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  exact smul_le_smul_of_nonneg_right (by gcongr; exact card_finset_fin_le _) NS.H_nonneg

namespace Factor
variable {K : Fin n → Ground} {O : ∀ j, Origin (K j)} {z : ∀ j, α → Centre (K j) (A.ground j)} {B : Ball} {l : α → ℕ} {C k m q : ℕ}
  {lam : ∀ j : Fin n, (A.S j).SystemClass₂} {M c ε : ℝ} {S : Fin n → Set Site} (Φ : ∀ j, Factor (O j) (z j) B l R u (lam j) M C k m (S j))

theorem _root_.RankTwoForms.Hybrid.le_ballAtStep_of_le {t} (h : t ≤ R) : B ≤ rung B R t := ⟨le_rfl, mul_le_of_le_one_right B.pos.le (div_le_one_of_le₀ (by simpa) (by positivity))⟩

theorem _root_.RankTwoForms.Hybrid.isPart_of_le {Ω : Lin} [Tensor Ω] [Complete Ω] {ι : Type} [Fintype ι] [Nonempty ι] {𝓕 : Varieties (fun _ : ℕ => Ω) ι} {C N A : ℕ → Ω.Sub Unit}
    (r : 𝓕.Rational fun i => sys (N i) (A i)) (c : ∀ᶠ i in 𝓕.𝒰, 𝓕.const i (C i)) (l : ∀ i, C i ≤ N i) : IsPart 𝓕 fun i => subsystemClassMk (C i) (N i) (A i) :=
  isPart_subsystemClassMk r (c.and (.of_forall l))

variable (d : Pairwise fun i j => Disjoint (S i) (S j)) (small : ∀ j, (O j).Small B) (top : Tendsto u 𝒩 atTop) (e : Fin q → α) (s : Fin q → Finset (Fin n)) (a : Fin q)
  {I : ℕ → SubsystemClass (MultiSurfaceFunctions n A.k)} (pos : 0 < l (e a)) (ideal : IsIdeal (A.scaled u n) I)
  (has : Contains u R I (fun j t i => (O j).ham (z j (e a)) (rung B R t) (l (e a) * u i)) (s a))
include d small top pos ideal has

theorem localShare_before : localShare (A.scaled u n) I (fun i => subsystemClassMk (vanishing Φ e s i) (source Φ i) (kernel Φ i)) ≤ 0 := by
  refine (localShare_stair (F := fun j t i => flag (fun j => (Φ j).N i) (fun j => (Φ j).J i) (fun j t => (Φ j).Z (e a) t i) (s a) j t) (D := fun j => (Φ j).A) d
    (fun j t i => On.mono (flag_cases (P := fun X => On _ X) ((Φ j).on_N i) ((Φ j).on_J i) ((Φ j).on_Z _ · i) t) Set.sdiff_subset) (fun j i => ((Φ j).on_source i).2.1)
    ideal has (NS.le_norm _) le_rfl (fun j t => ?_) (fun j m t h => ?_) (fun j m t => ?_)
    ((const_vanishing Φ e s).mono fun _ h => ⟨h, inf_le_right.trans (inf_le (mem_univ a))⟩)).trans_eq (by simp)
  · exact isPart_of_le (rational_before Φ j) ((fine Φ).mono fun i h => flag_cases (P := fun X => (A.S j).V.const X) (h.N j) (h.J j) (h.Z j _) t)
      fun i => flag_cases (P := (· ≤ (Φ j).N i)) le_rfl ((Φ j).J_le i) ((Φ j).Z_le _ · i) t
  · have b := (small j).mono (le_ballAtStep_of_le h)
    exact ⟨isIdeal_hamming_of_small b _ top pos, by simpa [flag, m] using localShare_le_of_error b _ top pos ((Φ j).based _ t) ((Φ j).vanishes (e a) t h)⟩
  · simp only [flag, m, ite_false]; rw [limShare_eq (Φ j).null, zero_mul]

theorem localShare_after (div : divisor (A.scaled u n) I ≤ c • NS.H _) (c0 : 0 ≤ c) (lo : 1 / k * c ≤ ε)
    (hi : ∀ j, ∀ t ≤ R, l (e a) * √(1 / k * (O j).weight (rung B R t)) ≤ ε) :
    localShare (A.scaled u n) I (fun i => subsystemClassMk (infFactorValues Φ i ⊓ vanishing Φ e s i) (infFactorValues Φ i ⊓ source Φ i) (jets Φ i)) ≤ ((R + 2) ^ n * (n * ε)) • NS.H _ := by
  have eq (i) (X : Fin n → (Fun A.k).Sub Unit) : infFactorValues Φ i ⊓ univ.inf (fun j => Fun.value A.k j (X j)) = univ.inf fun j => Fun.value A.k j ((Φ j).Q i ⊓ X j) := by
    rw [infFactorValues, ← inf_inf]; simp [Pi.inf_def]
  simp only [source, eq]
  refine localShare_stair (F := fun j t i => (Φ j).Q i ⊓ flag (fun j => (Φ j).N i) (fun j => (Φ j).J i) (fun j t => (Φ j).Z (e a) t i) (s a) j t) (D := fun j => (Φ j).A') d
    (fun j t i => Class.inf _ ((Φ j).on_source i).2.2 (On.mono (flag_cases (P := fun X => On _ X) ((Φ j).on_N i) ((Φ j).on_J i) ((Φ j).on_Z _ · i) t) Set.sdiff_subset))
    (fun j => (Φ j).on_A') ideal has div (le_trans (by positivity) lo) (fun j t => ?_) (fun j m t h => ?_) (fun j m t => ?_)
    ((const_vanishing Φ e s).mono fun i h => ⟨Class.inf _ (const_infFactorValues Φ i) h, (inf_le_inf_left _ (inf_le_right.trans (inf_le (mem_univ a)))).trans_eq ?_⟩)
  · exact isPart_of_le (rational_after Φ j) ((fine Φ).mono fun i h => Class.inf _ ((Φ j).const_Q i) (flag_cases (P := fun X => (A.S j).V.const X) (h.N j) (h.J j) (h.Z j _) t))
      fun i => inf_le_inf_left _ (flag_cases (P := (· ≤ (Φ j).N i)) le_rfl ((Φ j).J_le i) ((Φ j).Z_le _ · i) t)
  · have b := (small j).mono (le_ballAtStep_of_le h)
    simp only [flag, m, ite_true]
    exact ⟨isIdeal_hamming_of_small b _ top pos, (localShare_le_of_error b _ top pos ((Φ j).based' _ t) ((Φ j).vanishes' (e a) t h)).mono (hi j t h)⟩
  · simp only [flag, m, ite_false]
    refine le_trans (mul_le_mul_of_nonneg_right (le_of_tendsto (IsPart.tendsto ?_) (Φ j).null') c0) lo
    exact isPart_of_le (rational_after Φ j) ((Φ j).const_J.mono fun i h => Class.inf _ ((Φ j).const_Q i) h) fun i => inf_le_inf_left _ ((Φ j).J_le i)
  · rw [stair, inf_finsetSup (T := ⋃ j, (Φ j).probe i) (Y := infFactorValues Φ i) (Z := fun t : Fin n → ℕ => univ.inf fun j => flags Φ (e a) (s a) i j (t j))
      (Class.finsetInf _ fun j _ => SitedFieldEmbedding.on _ (On.mono ((Φ j).on_Q i) (Set.subset_iUnion (fun j => (Φ j).probe i) j)))
      fun t => Class.finsetInf _ fun j _ => On.mono (on_flags Φ _ _ i j (t j)) ?_]
    · exact sup_congr rfl fun _ _ => eq ..
    rintro x m ⟨_, ⟨j', rfl⟩, p⟩
    obtain rfl | ne := eq_or_ne j j'
    exacts [m.2 p, Set.disjoint_left.1 (d ne) m.1 ((Φ j').testSites_subset i p)]

end Factor
end RankTwoForms.Hybrid
