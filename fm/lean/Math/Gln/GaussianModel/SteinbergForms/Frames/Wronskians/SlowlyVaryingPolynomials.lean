import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.Casimir.Main
import Gln.GaussianModel.SteinbergForms.Lamination.Lists.PullbackJets

noncomputable section
namespace SteinbergForms.Lam.Wronskian
open SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergForms.Lam.Casimir SteinbergForms.Lam.Lists Finset Submodule
open SteinbergRankThree (Jet monomialAt)
open scoped NNReal Pointwise
variable [SteinbergRankThree.Datum] {𝔪 : ℕ} {J : Type} [Fintype J] [DecidableEq J] {𝕜 : Coef} {n : ℕ}

variable (𝔪 𝕜) in
def polys (n : ℕ) : Submodule 𝕜.int (Hs 𝔪 → Cl) := span _ (.range fun (e : MonomialExponent₂ 𝔪 n) z => ∏ a, z.vec a ^ e.1 a)

instance : SetLike.GradedMonoid (polys 𝔪 𝕜) where
  one_mem := subset_span ⟨⟨0, by simp⟩, by simp [Pi.one_def]⟩
  mul_mem m n f g a b := by
    refine span_mono ?_ ((span_mul_span ..).le (mul_mem_mul a b))
    rintro _ ⟨_, ⟨d, rfl⟩, _, ⟨e, rfl⟩, rfl⟩
    exact ⟨⟨d.1 + e.1, by simp [sum_add_distrib, d.2, e.2]⟩, by ext; simp [pow_add, prod_mul_distrib]⟩

theorem monomialAt_mem {y : Hs 𝔪} (m : y ∈ region _ 0) (k : 𝕜.Has y) {d : Var (Hs 𝔪) →₀ ℕ} (l : d.degree ≤ n) : monomialAt y d ∈ polys 𝔪 𝕜 n := by
  have v (a) : (·.vec a) ∈ polys 𝔪 𝕜 1 := subset_span ⟨⟨Pi.single a 1, by simp⟩, by simp [Pi.single_apply]⟩
  have c := SetLike.prod_mem_graded (polys 𝔪 𝕜) (F := univ) _ _ fun (a : Fin 𝔪) _ =>
    SetLike.pow_mem_graded (d a) (sub_mem (v a.castSucc) (smul_mem _ (⟨_, k a, by simpa using m.1 a⟩ : 𝕜.int) (v (.last _))))
  convert SetLike.mul_mem_graded c (SetLike.pow_mem_graded (n - d.degree) (v (.last _)))
  · simp [Finsupp.degree_eq_sum] at l ⊢; exact (Nat.add_sub_cancel' l).symm
  · ext; simp [monomialAt, Subring.smul_def, Hs.coord_eq]

theorem card_exponent_le_card_jet (n : ℕ) : Fintype.card (MonomialExponent₂ 𝔪 n) ≤ Fintype.card (Jet (Hs 𝔪) (n + 1)) := by
  have s (e : MonomialExponent₂ 𝔪 n) := (Fin.sum_univ_castSucc _).symm.trans e.2
  refine Fintype.card_le_of_injective (fun e => ⟨Finsupp.equivFunOnFinite.symm fun i => e.1 i.castSucc, ?_⟩) fun d e h => Subtype.ext (funext ?_)
  · rw [Finsupp.degree_eq_sum]; exact Nat.lt_succ_of_le (Nat.le.intro (s e))
  · have a (i : Fin 𝔪) : d.1 i.castSucc = e.1 i.castSucc := congr(($h).1 i)
    exact Fin.lastCases (by simpa [a] using (s d).trans (s e).symm) a

def growth (d q : ℕ) (z : Hs 𝔪) (y : J → Hs 𝔪) : ℝ≥0 := height z ^ q * ∏ j, (spread z (y j) ^ (𝔪 + 1) / canon (y j)) ^ d

theorem exists_row {k q : ℕ} {t : ℝ} {A : Echelon (Mono 𝔪 fun _ : J => (𝔪 + 1) * k)} (s : SlowRows A t) (l : t ≤ (𝔪 + 1) * q) {y : Hs 𝔪}
    (m : y ∈ region _ 0) (has : 𝕜.Has y) {d : J → Var (Hs 𝔪) →₀ ℕ} (le : ∀ j, (d j).degree ≤ (𝔪 + 1) * k) :
    ∃ Q, (∀ z, Q ∈ Sec 𝕜 .univ (growth k q z)) ∧ (outer fun j => monomialAt y (d j)) - Q ∈ span Cl (mono '' SetLike.coe A.bad) ∧
      (outer fun j => monomialAt y (d j)) ∈ span Cl (.range (mono (d := fun _ : J => (𝔪 + 1) * k))) := by
  classical
  let M := (⨅ z : Hs 𝔪, Sec 𝕜 .univ (growth (J := J) k q z)) ⊔ (span Cl (mono '' SetLike.coe A.bad)).restrictScalars 𝕜.int
  have one (i : Mono 𝔪 fun _ : J => (𝔪 + 1) * k) : mono i ∈ M := by
    have r : (∑ e, A.row i e • mono e) ∈ M := mem_sup_left <| (mem_iInf _).2 fun z => ⟨by
      simp only [sum_fn, Pi.smul_apply, mono, Algebra.smul_def]
      exact .sum fun e _ => (isFn_algebraMap _).mul (.prod fun j _ => .prod fun a _ => ((Hs.isFn_vec a).comp (isFn_apply j)).pow _), fun y _ => by
      refine le_of_pow_le_pow_left₀ 𝔪.add_one_ne_zero zero_le (le_of_mul_le_mul_right ?_ (prod_pos (s := univ) fun j _ => pow_pos (canon_pos (y j)) ((𝔪 + 1) * k)))
      simp only [Finset.sum_apply, Pi.smul_apply]
      grw [s i z y, NNReal.rpow_le_rpow_of_exponent_le (one_le_height z) l, growth, mul_pow, mul_assoc, ← prod_pow, ← prod_mul_distrib]
      refine le_of_eq (congrArg₂ _ (by norm_cast; ring) (prod_congr rfl fun j _ => ?_))
      rw [← pow_mul' _ (𝔪 + 1), ← mul_pow, div_mul_cancel₀ _ (canon_pos _).ne', pow_mul]⟩
    have b : ∑ e ∈ A.bad, A.row i e • mono e ∈ M := mem_sup_right <| sum_mem fun e m => smul_of_tower_mem (span Cl _) _ (subset_span ⟨_, m, rfl⟩)
    by_cases m : i ∈ A.bad
    · exact mem_sup_right (subset_span (R := Cl) ⟨_, m, rfl⟩)
    rw [← sum_add_sum_compl A.bad, add_mem_cancel_left b, sum_congr rfl fun e m => by rw [A.row_good i e (mem_compl.1 m)]] at r
    simpa [m] using r
  choose c e using fun j => (mem_span_range_iff_exists_fun _).1 (monomialAt_mem m has (le j))
  rw [show (outer fun j => monomialAt y (d j)) = ∑ i : Mono 𝔪 fun _ : J => (𝔪 + 1) * k, (∏ j, c j (i j)) • mono i by
    ext; simp [outer, ← e, prod_univ_sum, Subring.smul_def, prod_mul_distrib, mono]]
  obtain ⟨Q, a, R, b, e⟩ := mem_sup.1 (sum_mem (t := univ) fun i _ => M.smul_mem (∏ j, c j (i j)) (one i))
  exact ⟨Q, (mem_iInf _).1 a, by simpa [← e] using b, sum_mem fun i _ => smul_of_tower_mem _ _ (subset_span ⟨i, rfl⟩)⟩

variable (J 𝕜) in
def Rows (y : Pair 𝔪) (k q : Fin 2 → ℕ) (h : ℝ) (Q : (J → Var (Pair 𝔪) →₀ ℕ) → (J → Pair 𝔪) → Cl) : Prop :=
  (∀ d (x : Pair 𝔪), Q d ∈ Sec 𝕜 .univ fun z => ∏ j, growth (k j) (q j) (x j) (z · j)) ∧ ∃ B : Finset (J → Pair 𝔪 → Cl),
    #B ≤ h * (∏ j, Fintype.card (Jet (Hs 𝔪) ((𝔪 + 1) * k j + 1)) : ℝ) ^ Fintype.card J ∧ (∀ b ∈ B, ∀ a, IsFn ⊥ (b a)) ∧
      ∀ d : J → _, (∀ a j, orders (d a) j ≤ (𝔪 + 1) * k j) → (outer fun a => monomialAt y (d a)) - Q d ∈ span Cl (outer '' (B : Set (J → Pair 𝔪 → Cl)))

theorem eventually_rows {y : Pair 𝔪} (m : y ∈ region _ 0) (has : 𝕜.Has y) {h : ℝ} (p : 0 < h) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ k q : Fin 2 → ℕ, (∀ j, h * n * k j ≤ q j) → ∃ Q, Rows (Fin n) 𝕜 y k q (2 * h) Q := by
  classical
  obtain ⟨M, H⟩ := hasRows 𝔪 h p
  filter_upwards [Filter.eventually_ge_atTop M] with n big k q l
  choose A few slow using fun j => H (Fin n) (by simpa) ((𝔪 + 1) * k j) _ fun _ => le_rfl
  let b (e : Mono 𝔪 (fun _ : Fin n => (𝔪 + 1) * k 0) × Mono 𝔪 fun _ : Fin n => (𝔪 + 1) * k 1) (a) (z : Pair 𝔪) :=
    (∏ c, (z 0).vec c ^ (e.1 a).1 c) * ∏ c, (z 1).vec c ^ (e.2 a).1 c
  let E := (A 0).bad ×ˢ univ ∪ univ ×ˢ (A 1).bad
  let μ := (LinearMap.mul Cl ((Fin n → Pair 𝔪) → Cl)).compl₁₂ (.funLeft Cl Cl fun z a => z a 0) (.funLeft Cl Cl fun z a => z a 1)
  have mul {S T f g} (u : f ∈ span Cl (mono '' S)) (v : g ∈ span Cl (mono '' T)) (l : ∀ c ∈ S, ∀ e ∈ T, (c, e) ∈ E) :
      μ f g ∈ span Cl (outer '' (E.image b : Set (Fin n → Pair 𝔪 → Cl))) := by
    refine span_mono ?_ ((map₂_span_span ..).le (apply_mem_map₂ μ u v))
    rintro _ ⟨_, ⟨c, x, rfl⟩, _, ⟨e, y, rfl⟩, rfl⟩
    exact ⟨_, mem_image_of_mem b (l c x e y), funext fun z => prod_mul_distrib⟩
  have (d : Fin n → Var (Pair 𝔪) →₀ ℕ) : ∃ Q, (∀ x : Pair 𝔪, Q ∈ Sec 𝕜 .univ fun z : Fin n → Pair 𝔪 => ∏ j, growth (k j) (q j) (x j) (z · j)) ∧
      ((∀ a j, orders (d a) j ≤ (𝔪 + 1) * k j) → (outer fun a => monomialAt y (d a)) - Q ∈ span Cl (outer '' (E.image b : Set (Fin n → Pair 𝔪 → Cl)))) := by
    by_cases le : ∀ a j, orders (d a) j ≤ (𝔪 + 1) * k j
    swap; exact ⟨0, fun _ => zero_mem _, fun l => (le l).elim⟩
    choose Q s u v using fun j => exists_row (q := q j) (slow j) (by grw [← l j]; apply le_of_eq; simp; ring) (mem_region_pi.1 m j)
      (𝕜 := 𝕜) (fun c => has ⟨j, c⟩) (d := fun a => (d a).split j) (le · j)
    refine ⟨μ (Q 0) (Q 1), fun x => ⟨((s 0 (x 0)).1.comp (f := fun (z : Fin n → Pair 𝔪) a => z a 0) (by is_fn)).mul
      ((s 1 (x 1)).1.comp (f := fun (z : Fin n → Pair 𝔪) a => z a 1) (by is_fn)), fun z _ => ?_⟩, fun _ => ?_⟩
    · simp only [Fin.prod_univ_two]; exact (nnnorm_mul ..).trans_le (mul_le_mul' ((s 0 _).2 _ trivial) ((s 1 _).2 _ trivial))
    simp only [← Set.image_univ] at v
    convert add_mem (mul (u 0) (v 1) (by simp +contextual [E])) (mul (sub_mem (v 0) (span_mono (Set.image_mono (Set.subset_univ _)) (u 0))) (u 1)
      (by simp +contextual [E]))
    ext z
    have e (a) : monomialAt y (d a) (z a) = ∏ j, monomialAt (y j) ((d a).split j) (z a j) := by simp [monomialAt, Fintype.prod_sigma, Finsupp.split_apply]
    simp [μ, outer, e, prod_mul_distrib]; ring
  choose Q a e using this
  refine ⟨Q, a, _, ?_, forall_mem_image.2 fun e _ a => .mul (.prod fun c _ => ((Hs.isFn_vec c).comp (isFn_apply 0)).pow _)
    (.prod fun c _ => ((Hs.isFn_vec c).comp (isFn_apply 1)).pow _), e⟩
  grw [card_image_le, card_union_le, card_product, card_product]; push_cast
  grw [few 0, few 1, Fin.prod_univ_two, ← card_exponent_le_card_jet, ← card_exponent_le_card_jet]
  apply le_of_eq; simp only [card_univ, Fintype.card_pi, prod_const]; push_cast; ring

end SteinbergForms.Lam.Wronskian
