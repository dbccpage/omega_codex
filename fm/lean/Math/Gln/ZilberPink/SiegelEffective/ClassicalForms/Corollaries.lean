import Gln.ZilberPink.SiegelEffective.ClassicalForms.Statement
import Gln.ZilberPink.SiegelEffective.OptimalSubvarieties.NumberDegreeComplexity
import Gln.ZilberPink.SiegelEffective.Monotonicity

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.Y
open SiegelZilberPink Matrix MvPolynomial SpecialDimensionCount
variable {g : ℕ} {𝓕 : Set (Pt g → ℂ)} {Γ : Subgroup (Sp g)} {S V W W' : Set (Pt g)}

theorem sub (h : Closed 𝓕 W) : W ⊆ siegel g := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ h => h.1

theorem bdd (h : Sound 𝓕 Γ) (W) : BddAbove (chains 𝓕 W) :=
  h.2.2.1.bddAbove.mono (by rintro _ ⟨c, h1, h2⟩; exact ⟨c, h1, fun i => ⟨(h2 i).1, sub (h2 i).1.1⟩⟩)

theorem dim_le (h : Sound 𝓕 Γ) (s : W ⊆ W') : dim 𝓕 W ≤ dim 𝓕 W' :=
  csSup_le_csSup' (bdd h _) fun _ ⟨c, h1, h2⟩ => ⟨c, h1, fun i => ⟨(h2 i).1, (h2 i).2.trans s⟩⟩

theorem dim_lt (h : Sound 𝓕 Γ) (a : Subvariety 𝓕 W) (b : Subvariety 𝓕 W') (s : W ⊂ W') :
    dim 𝓕 W < dim 𝓕 W' := by
  obtain ⟨c, h1, h2⟩ := Nat.sSup_mem (s := chains 𝓕 W)
    ⟨0, fun _ => W, Subsingleton.strictMono (α := Fin 1) _, fun _ => ⟨a, subset_rfl⟩⟩ (bdd h W)
  unfold dim
  generalize sSup (chains 𝓕 W) = n at c h1 h2
  refine le_csSup (bdd h W') ⟨Fin.snoc c W', Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_⟩
  · refine i.lastCases ?_ fun j => ?_
    · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
      exact (h2 _).2.trans_ssubset s
    · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
      exact h1 Fin.castSucc_lt_succ
  · refine i.lastCases ?_ fun j => ?_
    · rw [Fin.snoc_last]; exact ⟨b, subset_rfl⟩
    · rw [Fin.snoc_castSucc]; exact ⟨(h2 j).1, (h2 j).2.trans s.subset⟩

theorem exists_maximal_subvariety (h : Sound 𝓕 Γ) {P : Set (Pt g) → Prop} (hP : ∀ Y, P Y → Subvariety 𝓕 Y) (a : P W) :
    ∃ W', W ⊆ W' ∧ Maximal P W' := by
  have b : BddAbove (dim 𝓕 '' {Y | P Y ∧ W ⊆ Y}) :=
    ⟨_, Set.forall_mem_image.2 fun Y hY => dim_le h (sub (hP Y hY.1).1)⟩
  obtain ⟨Y, h1, h2⟩ := Nat.sSup_mem (Set.Nonempty.image _ (by exact ⟨W, a, subset_rfl⟩)) b
  exact ⟨Y, h1.2, h1.1, fun Y' p s => by_contra fun n => (dim_lt h (hP _ h1.1) (hP _ p) ⟨s, n⟩).not_ge
    (h2 ▸ le_csSup b ⟨Y', ⟨p, h1.2.trans s⟩, rfl⟩)⟩

theorem act_one (τ : Pt g) : act (1 : Mat g ℤ) τ = τ := by
  rw [act, den, Matrix.map_one _ Int.cast_zero Int.cast_one, ← fromBlocks_one, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  simp

theorem orb_sub (h : Sound (forms Γ) Γ) (c : Closed (forms Γ) W) {τ} (hτ : τ ∈ W) :
    {τ' | ∃ γ ∈ Γ, τ' = act γ.1 τ} ⊆ W := fun τ' h' => by
  obtain ⟨T, t, rfl⟩ := c
  refine ⟨sub (h.1 τ hτ.1).1 h', fun f hf => ?_⟩
  obtain ⟨γ, hγ, rfl⟩ := h'
  obtain ⟨k, hk⟩ := t hf
  rw [hk.inv γ hγ τ hτ.1, hτ.2 f hf, mul_zero]

theorem proper (h : Sound (forms Γ) Γ) (hV : Subvariety (forms Γ) V) (l : IsLeast {S | Special Γ S ∧ V ⊆ S} S) {T τ}
    (t : Special Γ T) (d : dim (forms Γ) V + dim (forms Γ) T < dim (forms Γ) S) (hτ : τ ∈ V ∩ T) :
    ∃ W, Optimal (forms Γ) Γ V W ∧ τ ∈ W ∧ dim (forms Γ) W < dim (forms Γ) V := by
  obtain ⟨W, w1, ⟨a, b, c⟩, w2⟩ := exists_maximal_subvariety h (P := fun Y => Subvariety (forms Γ) Y ∧ Y ⊆ V ∧
    defect (forms Γ) Γ Y ≤ dim (forms Γ) T) (fun _ p => p.1) ⟨h.1 τ (sub hV.1 hτ.1), orb_sub h hV.1 hτ.1, by
      have := Nat.sInf_le (s := {n | ∃ S, Special Γ S ∧ {τ' | ∃ γ ∈ Γ, τ' = act γ.1 τ} ⊆ S ∧ dim (forms Γ) S = n})
        ⟨T, t, orb_sub h (h.2.1 T t).1 hτ.2, rfl⟩
      simp only [defect]
      omega⟩
  refine ⟨W, ⟨a, b, fun Y y s1 s2 => not_le.1 fun n => s1.2 (w2 ⟨y, s2, n.trans c⟩ s1.1)⟩, w1 ⟨1, Γ.one_mem, (act_one τ).symm⟩,
    dim_lt h a hV ⟨b, fun e => ?_⟩⟩
  obtain rfl := b.antisymm e
  obtain ⟨S', a', b', k⟩ := Nat.sInf_mem (s := {n | ∃ S, Special Γ S ∧ W ⊆ S ∧ dim (forms Γ) S = n}) ⟨_, S, l.1.1, l.1.2, rfl⟩
  have := dim_le h (l.2 ⟨a', b'⟩)
  simp only [defect] at c
  omega

theorem eval_mul {ι : Type} {P : MvPolynomial ι ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (c : ℂ) (x : ι → ℂ) :
    eval (fun i => c * x i) P = c ^ k * eval x P := by
  simp only [eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : ∑ i ∈ d.support, d i = k := by
    show d.degree = k
    rw [Finsupp.degree_eq_weight_one]; exact hP (mem_support_iff.1 hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h]
  ring
theorem eval_cons {r k : ℕ} {P : MvPolynomial (Fin (r + 1)) ℂ} (hP : P.IsHomogeneous k) {x : Fin (r + 1) → ℂ} (h : x 0 ≠ 0) :
    eval x P = x 0 ^ k * eval (Fin.cons 1 fun i => x i.succ / x 0) P := by
  rw [← eval_mul hP]
  congr 2
  funext i
  refine i.cases (by simp) fun i => ?_
  rw [Fin.cons_succ, mul_div_cancel₀ _ h]
theorem dehom {r k : ℕ} {P : MvPolynomial (Fin (r + 1)) ℂ} (hP : P.IsHomogeneous k)
    (h : ∀ x : Fin r → ℂ, eval (Fin.cons 1 x) P = 0) : P = 0 := by
  refine (mul_eq_zero.1 (MvPolynomial.funext (p := X 0 * P) (q := 0) fun x => ?_)).resolve_left (X_ne_zero _)
  by_cases h0 : x 0 = 0
  · simp [h0]
  · rw [map_mul, eval_cons hP h0, h, mul_zero, mul_zero, map_zero]
theorem gen_ratio (K : Subfield ℂ) {e : ℕ} {P : MvPolynomial (Fin 2) ℂ} (h0 : P ≠ 0) (hP : Form K e P) {x : Fin 2 → ℂ}
    (hx : x 0 ≠ 0) (h : eval x P = 0) : IsFiniteOverPurelyTranscendental.Gen K e {x 1 / x 0} := by
  obtain ⟨⟨k, ke, hk⟩, hc⟩ := hP
  let p : Polynomial K := ∑ m ∈ P.support, Polynomial.monomial (m 1) ⟨P.coeff m, hc m⟩
  have ev : ∀ y : Fin 1 → ℂ, Polynomial.aeval (y 0) p = eval (Fin.cons 1 y) P := fun y => by
    simp only [p, map_sum, Polynomial.aeval_monomial, eval_eq']
    refine Finset.sum_congr rfl fun m _ => congrArg _ (Eq.trans ?_ (Fin.prod_univ_two _).symm)
    exact ((congrArg (· * _) (one_pow _)).trans (one_mul _)).symm
  have p0 : p ≠ 0 := fun e => h0 (dehom hk fun y => by rw [← ev, e, map_zero])
  have p1 : Polynomial.aeval (x 1 / x 0) p = 0 := (ev fun i => x i.succ / x 0).trans
    ((mul_eq_zero.1 ((eval_cons hk hx).symm.trans h)).resolve_left (pow_ne_zero _ hx))
  have hi : IsIntegral K (x 1 / x 0) := IsAlgebraic.isIntegral ⟨p, p0, p1⟩
  refine ⟨_, IntermediateField.adjoin.finiteDimensional hi, ?_, IntermediateField.subset_adjoin _ _⟩
  rw [IntermediateField.adjoin.finrank hi]
  refine (Polynomial.natDegree_le_of_dvd (minpoly.dvd K _ p1) p0).trans (Polynomial.natDegree_sum_le_of_forall_le _ _
    fun m hm => (Polynomial.natDegree_monomial_le _).trans ?_)
  exact ((Finsupp.le_degree 1 m).trans (le_totalDegree hm)).trans (hk.totalDegree_le.trans ke)
theorem gen_all (K : Subfield ℂ) {ι : Type} (s : Finset ι) (x : ι → ℂ) {n : ℕ} (h : ∀ i, IsFiniteOverPurelyTranscendental.Gen K n {x i}) :
    IsFiniteOverPurelyTranscendental.Gen K (n ^ s.card) (x '' s) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, inferInstance, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨L, _, l1, l2⟩ := ih
    obtain ⟨L', _, l3, l4⟩ := h a
    refine ⟨L ⊔ L', inferInstance, (IntermediateField.finrank_sup_le L L').trans ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem ha, pow_succ]; exact Nat.mul_le_mul l1 l3
    · rw [Finset.coe_insert, Set.image_insert_eq]
      exact Set.insert_subset ((le_sup_right : L' ≤ _) (l4 rfl)) fun y hy => (le_sup_left : L ≤ _) (l2 hy)
theorem coeff_rename (K : Subfield ℂ) {ι ι' : Type} (f : ι → ι') {P : MvPolynomial ι ℂ} (h : ∀ m, P.coeff m ∈ K) (m) :
    (rename f P).coeff m ∈ K := by
  classical
  rw [P.as_sum, map_sum, coeff_sum]
  refine sum_mem fun d _ => ?_
  rw [rename_monomial, coeff_monomial]
  split_ifs
  exacts [h d, zero_mem K]

variable {K : IntermediateField ℚ ℂ} {M : ℕ} {ω ω' : ℝ} {𝒯 : Finset (Finset (LevelCharacteristic g M))}

theorem andreOort (h : Sound (forms Γ) Γ) (f : OptimalSubvarietiesBounded Γ K M ω ω' V) : AndreOort Γ K M ω ω' V := by
  have o : {Q | Maximal (fun Y => Special Γ Y ∧ Y ⊆ V) Q} ⊆ {W | Optimal (forms Γ) Γ V W} := fun Q hQ => by
    refine ⟨h.2.1 Q hQ.1.1, hQ.1.2, fun W w s1 s2 => ?_⟩
    have k1 := Nat.sInf_le (s := {n | ∃ S, Special Γ S ∧ Q ⊆ S ∧ dim (forms Γ) S = n})
      ⟨Q, hQ.1.1, subset_rfl, rfl⟩
    obtain ⟨S₀, l, -⟩ := h.2.2.2 W w
    obtain ⟨S, a, b, k2⟩ := Nat.sInf_mem (s := {n | ∃ S, Special Γ S ∧ W ⊆ S ∧ dim (forms Γ) S = n})
      ⟨_, S₀, l.1, l.2, rfl⟩
    have := dim_lt h w (h.2.1 S a) ⟨b, fun c => s1.2 (b.trans (hQ.2 ⟨a, c.trans s2⟩ (s1.1.trans b)))⟩
    simp only [defect]
    omega
  refine ⟨(f.1.subset o).toFinset, le_trans (Nat.cast_le.2 ?_) f.2.1, fun Q hQ => ?_, fun S a b => ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ (f.1.subset o)]; exact Set.ncard_le_ncard o f.1
  · have hQ := (Set.Finite.mem_toFinset _).1 hQ
    obtain ⟨d, S, l, c⟩ := f.2.2 Q (o hQ)
    exact ⟨hQ.1.1, hQ.1.2, d, (l.2 ⟨hQ.1.1, subset_rfl⟩).antisymm l.1.2 ▸ c⟩
  · obtain ⟨Q, q1, q2⟩ := exists_maximal_subvariety h (P := fun Y => Special Γ Y ∧ Y ⊆ V) (fun Y p => h.2.1 Y p.1) ⟨a, b⟩
    exact ⟨Q, (Set.Finite.mem_toFinset _).2 q2, q1⟩

theorem curveForm (h : Sound (forms Γ) Γ) (hn : ∀ τ ∈ siegel g, thetaNull₂ M τ ≠ 0) (f : OptimalSubvarietiesBounded Γ K M ω ω' V) :
    CurveForm Γ K M ω ω' V := fun hV d S l => by
  classical
  choose! p hp using fun (W : Set (Pt g)) (hW : Optimal (forms Γ) Γ V W) => hW.1.2.1
  refine ⟨f.1.toFinset.image p, le_trans (Nat.cast_le.2 (Finset.card_image_le.trans
    (Set.ncard_eq_toFinset_card _ f.1).ge)) f.2.1, Finset.forall_mem_image.2 fun W hW =>
      (f.1.mem_toFinset.1 hW).2.1 (hp W (f.1.mem_toFinset.1 hW)), fun T t s d' τ hτ => ?_⟩
  obtain ⟨W, o, m, w⟩ := proper h hV l t (by omega) hτ
  have e : ∀ x ∈ W, W ⊆ {τ' | ∃ γ ∈ Γ, τ' = act γ.1 x} := fun x hx => by_contra fun n => by
    have := dim_lt h (h.1 _ (sub o.1.1 hx)) o.1 ⟨orb_sub h o.1.1 hx, n⟩
    omega
  obtain ⟨ds, T₀, l₀, c⟩ := f.2.2 W o
  rw [show dim (forms Γ) W = 0 by omega] at ds
  refine ⟨⟨p W, Finset.mem_image_of_mem p ((Set.Finite.mem_toFinset _).2 o), e _ (hp W o) m⟩, ?_, T₀,
    ⟨⟨l₀.1.1, l₀.1.2 m⟩, fun T' t' => l₀.2 ⟨t'.1, (e τ m).trans (orb_sub h (h.2.1 T' t'.1).1 t'.2)⟩⟩, c⟩
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (hn τ (sub hV.1 hτ.1))
  obtain ⟨L, l1, l2, l3⟩ := gen_all K.toSubfield Finset.univ (ratio M c₀ τ) (n := ⌊ω⌋₊) fun i => by
    obtain ⟨k, P, k1, k2, k3, k4⟩ := ds ![c₀, i]
    obtain ⟨L, a, b, c⟩ := gen_ratio K.toSubfield k2 k3 (x := thetaNull₂ M τ ∘ ![c₀, i]) h0 (k4 τ m)
    exact ⟨L, a, b.trans (Nat.le_floor k1), c⟩
  refine ⟨L, l1, by simpa [two_mul] using l2, fun c₁ c => ?_⟩
  have := div_mem (l3 ⟨c, Finset.mem_univ c, rfl⟩) (l3 ⟨c₁, Finset.mem_univ c₁, rfl⟩)
  rwa [ratio, ratio, div_div_div_cancel_right₀ h0] at this

theorem indep (f : SiegelBackgroundResults) (hl : Lvl g M 𝒯) (hG : GaloisMarkingExistsAtLevel g M) (hΓ : Over Γ M) (hV : Subvariety (forms Γ) V) :
    ∃ c : Fin (dim (forms Γ) V + 1) → LevelCharacteristic g M, ∀ (k : ℕ) (P : MvPolynomial (Fin (dim (forms Γ) V + 1)) ℂ), P.IsHomogeneous k →
      (∀ τ ∈ V, eval (thetaNull₂ M τ ∘ c) P = 0) → P = 0 := by
  have hmod := f.firstAuxiliaryFact g M 𝒯 hl
  obtain ⟨hno, kr⟩ := f.fKR _ _ _ _ _ hmod
  obtain ⟨-, -, hidx, -, hcl, hinv, -, -⟩ := f.fA2 g M 𝒯 hl
  obtain ⟨τ₀, h₀⟩ := hV.2.1
  obtain ⟨W, o, m, d⟩ := (NoetherianQuotients.quot_opt (a := fun (γ : Sp g) τ => act γ.1 τ) (W' := V) (f.closedSetFormsComparison₂ g M 𝒯 hl Γ hΓ) f.fN1 hno
    (fun τ hτ => ⟨act_one_eq f.fL2 τ, fun γ _ => ⟨act_mem f.fL2 γ hτ, fun δ _ => act_mul_eq f.fL2 δ γ hτ⟩⟩)
    (fun W hW => ⟨finite_translates f.fL2 hidx hinv Γ hW, fun γ _ => hcl γ W hW⟩)
    (fun S hS γ _ => (f.secondAuxiliaryFact g M 𝒯 hl).2.1 S hS γ) (special_iff_sat f.fL2 hl hΓ)
    (f.fP3 _ _ _ _ _ _ _ _ _ hmod (f.fTS g M 𝒯 hl hG)).1 hV.1 ⟨hV, subset_rfl, fun _ _ a b => (a.2 b).elim⟩).2 τ₀ h₀
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (hmod.ne τ₀ (sub hV.1 h₀))
  obtain ⟨j, hj⟩ := ((f.fK1 _ _ (((f.fK2 _ _ _ _ _ hmod).2 c₀).1 W o.1 ⟨τ₀, m, h0⟩).1).1 (dim (forms Γ) V)).1
    (d.symm.trans (kr W c₀ o.1 ⟨τ₀, m, h0⟩)).le
  refine ⟨Fin.cons c₀ j, fun k P hP h => dehom hP fun x => ?_⟩
  have ev : ∀ y : Fin (dim (forms Γ) V) → ℂ, aeval y (bind₁ (Fin.cons 1 X) P) = eval (Fin.cons 1 y) P := fun y => by
    rw [aeval_bind₁]
    refine congrArg (fun z => eval z P) (funext fun i => ?_)
    exact i.cases (by simp) fun i => by simp
  rw [← ev, hj (bind₁ (Fin.cons 1 X) P) ?_, map_zero]
  rintro _ ⟨τ, ⟨t1, t2⟩, rfl⟩
  rw [aeval_rename, ev]
  exact (mul_eq_zero.1 ((eval_cons hP (x := thetaNull₂ M τ ∘ Fin.cons c₀ j) t2).symm.trans (h τ (o.2.1 t1)))).resolve_left
    (pow_ne_zero _ t2)

theorem pinkForm (x : SiegelBackgroundResults) (hl : Lvl g M 𝒯) (hG : GaloisMarkingExistsAtLevel g M) (hΓ : Over Γ M) (h : Sound (forms Γ) Γ)
    (f : OptimalSubvarietiesBounded Γ K M ω ω' V) : PinkConjectureForm Γ K M ω V := fun hV S l => by
  classical
  obtain ⟨c, hc⟩ := indep x hl hG hΓ hV
  let s := f.1.toFinset.filter fun W => dim (forms Γ) W < dim (forms Γ) V
  have key : ∀ W ∈ s, ∃ (k : ℕ) (P : MvPolynomial (Fin (dim (forms Γ) V + 1)) ℂ), (k : ℝ) ≤ ω ∧ P ≠ 0 ∧ P.IsHomogeneous k ∧
      (∀ m, P.coeff m ∈ K.toSubfield) ∧ ∀ τ ∈ W, eval (thetaNull₂ M τ ∘ c) P = 0 := fun W hW => by
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hW
    have le : dim (forms Γ) W + 2 ≤ dim (forms Γ) V + 1 := by omega
    obtain ⟨e, P, k1, k2, ⟨⟨k, k3, k4⟩, k5⟩, k6⟩ := (f.2.2 W (f.1.mem_toFinset.1 a)).1 (c ∘ Fin.castLE le)
    exact ⟨k, rename (Fin.castLE le) P, (Nat.cast_le.2 k3).trans k1, fun e => k2 (rename_injective _ (Fin.castLE_injective le)
      (e.trans (map_zero _).symm)), k4.rename_isHomogeneous, coeff_rename K.toSubfield _ k5, fun τ hτ => by
        rw [eval_rename]; exact k6 τ hτ⟩
  choose! k P p1 p2 p3 p4 p5 using key
  have hom := IsHomogeneous.prod s P k p3
  refine ⟨∑ W ∈ s, k W, rename c (∏ W ∈ s, P W), ?_, ⟨⟨_, le_rfl, hom.rename_isHomogeneous⟩,
    coeff_rename K.toSubfield _ (LeastSpecialComplexity.coeff_prod_mem_subfield (K := K.toSubfield) s P p4)⟩, ?_, fun T t _ d τ hτ => ?_⟩
  · have a : (s.card : ℝ) ≤ ω := le_trans (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans
      (Set.ncard_eq_toFinset_card _ f.1).ge)) f.2.1
    rw [Nat.cast_sum, sq]
    refine (Finset.sum_le_card_nsmul _ _ _ p1).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right a ((Nat.cast_nonneg _).trans a)
  · by_contra! n
    exact Finset.prod_ne_zero_iff.2 p2 (hc _ _ hom fun τ hτ => by rw [← eval_rename]; exact n τ hτ)
  · obtain ⟨W, o, m, w⟩ := proper h hV l t d hτ
    have hW : W ∈ s := Finset.mem_filter.2 ⟨f.1.mem_toFinset.2 o, w⟩
    rw [eval_rename, map_prod]
    exact Finset.prod_eq_zero hW (p5 W hW τ m)

theorem forms_of (x : SiegelBackgroundResults) (zp : ZilberPink) (hl : Lvl g M 𝒯) (hG : GaloisMarkingExistsAtLevel g M) {C κ} (b : Bound g M C κ) : Forms g M C κ := by
  rintro Γ hΓ V hV δ D e K he hK hc _ _ rfl rfl
  have h := (zp g Γ ⟨M, hl.1, hΓ⟩).1
  have f := (b Γ hΓ V hV).2 δ D e K he hK hc
  exact ⟨andreOort h f, pinkForm x hl hG hΓ h f, curveForm h (x.firstAuxiliaryFact g M 𝒯 hl).ne f⟩

theorem uniform_of (x : SiegelBackgroundResults) (zp : ZilberPink) (hG : GaloisMarkingExists) (u : SiegelEffective.Uniform) : Uniform := fun g => by
  obtain ⟨M₀, h₀, h⟩ := ((x.goodLevelExists₃ g).and (hG g)).and (u g)
  refine ⟨M₀, h₀, fun M hM hd => ?_⟩
  obtain ⟨⟨⟨𝒯, l⟩, ga⟩, C, κ, b⟩ := h M hM hd
  exact ⟨C, κ, forms_of x zp l ga b⟩
theorem effective_of (x : SiegelBackgroundResults) (zp : ZilberPink) (good : EffectiveGoodLevel) (e : SiegelEffective.Effective) : Effective := fun g M hM hd =>
  forms_of x zp (good g M hM hd).lvl (good g M hM hd).gal (e g M hM hd)

theorem galois_of (x : SiegelBackgroundResults) (hq : ∀ g M, 0 < M → ∀ T, T ∈ QuarterTransversals g M ↔ SiegelHeightBound.Qtr T) (good : EffectiveGoodLevel) (lems : EffectiveProjectorSizeBound) (est : EffectiveEstimate)
    (eqn : EffectiveThetaEquations) (ht : HTn) (cx : CXn) : Galois := by
  intro g M hM hd Γ hΓ d τ hτ hdeg
  have gd := good g M hM hd
  generalize hb : E 20 M = b at gd
  have bg := gd.big
  obtain ⟨e1, e2⟩ := est g M b gd
  have lv : SiegelHeightBound.IsGoodLevelWithMarking g M := ⟨dvd_trans ⟨4, rfl⟩ gd.dvd, ⟨_, gd.lvl, hq g M hM⟩, gd.gal, _, e1⟩
  have h := ht g M _ lv ⟨gd.mono (le_E 30 b), e1, (eqn g M b gd lv).mono (up le_rfl)⟩
  rw [E_E] at h
  have c := cx g M _ (bg.E _) (up0 _ gd.g_le) hM (up0 _ gd.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [E_E] at c
  have rp : (0 : ℝ) < N.red g := by exact_mod_cast N.red_pos g
  have ls : LemSat g (1 / N.red g) (E (3 + (40 + 30)) b) := (lems g _ b bg gd.g_le (one_div_pos.2 rp)
    (by rw [one_div, inv_inv]; exact_mod_cast gd.red.2.2)).mono (upR le_rfl)
  have k : 2 * E (3 + (40 + 30)) b + 3 ≤ kap M := by
    refine le_trans (step bg (Le.add (Le.mul Le.num (Le.atom le_rfl)) Le.num)) ?_
    rw [← hb, E_E]
    exact (E_le_ack (lt_ack_right 5 M).le _).trans (ack_le_ack le_rfl (by norm_num))
  clear h e1 e2 hb
  generalize E (3 + (40 + 30)) b = B at c ls k
  generalize kap M = κ at k
  obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := c d τ hτ hdeg
  obtain ⟨-, t1, t2⟩ := x.secondAuxiliaryFact g M _ gd.lvl
  obtain ⟨l, -, t3⟩ := t2 τ hτ
  have d1 : 1 ≤ d := by
    obtain ⟨L, _, b2, -⟩ := hdeg
    exact Module.finrank_pos.trans_le b2
  refine ⟨orb Γ (spA M τ), ⟨⟨(special_iff_sat x.fL2 gd.lvl hΓ _).2 ⟨_, l.1.1, rfl⟩, 1, Γ.one_mem, τ, l.1.2, (act_one τ).symm⟩,
    fun S' hS' => ?_⟩, cplx_of x gd.lvl hΓ (fun τ hτ => (gd.red.1 τ hτ).imp fun _ => gd.red.2.1 _) ls
      ((t3 n).2 ⟨𝔥, h1, h2, h3⟩) ?_⟩
  · obtain ⟨S₀, s0, rfl⟩ := (special_iff_sat x.fL2 gd.lvl hΓ _).1 hS'.1
    obtain ⟨γ, hγ, τ₀, m, e⟩ := hS'.2
    rintro _ ⟨δ, hδ, y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := l.2 ⟨t1 S₀ s0 γ, τ₀, m, e.symm⟩ hy
    refine ⟨δ * γ, mul_mem hδ hγ, z, hz, (act_mul_eq x.fL2 δ γ ?_).symm⟩
    obtain ⟨_, -, rfl⟩ := s0
    obtain ⟨ε, -, z', hz', rfl⟩ := hz
    exact act_mem x.fL2 ε hz'.1
  · have : B * n ^ 2 ≤ (κ * d) ^ κ :=
      calc B * n ^ 2 ≤ B * (B * d ^ B) ^ 2 := by gcongr
        _ = B ^ 3 * d ^ (2 * B) := by ring
        _ ≤ κ ^ κ * d ^ κ := Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) 3).trans
          (Nat.pow_le_pow_right (by omega) (by omega))) (Nat.pow_le_pow_right d1 (by omega))
        _ = _ := (mul_pow _ _ _).symm
    exact_mod_cast this

end SiegelEffective.Y
