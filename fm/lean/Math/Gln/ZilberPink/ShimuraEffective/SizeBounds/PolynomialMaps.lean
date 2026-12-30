import Gln.ZilberPink.ShimuraEffective.SizeBounds.Statements
import Gln.ZilberPink.ShimuraEffective.SizeBounds.AlgebraicSizeBounds

set_option autoImplicit false
noncomputable section
namespace ShimuraEffective.K.P
open MvPolynomial Finset SizeClosure Complex
attribute [local irreducible] pw

section
variable {K α β γ ι : Type} [Field K] [FiniteCoordinates₂ K α] [FiniteCoordinates₂ K β] [FiniteCoordinates₂ K γ] {R R' : ℕ} {f : α → β} {T : FieldRelationFamily K} {t : Finset ι}
theorem mono (h : Pol K R f) (l : R ≤ R') : Pol K R' f := fun j => (h j).imp fun _ k => ⟨ps_mono k.1 l, k.2⟩
theorem e_mono {w w'} {a a' : α} (h : Eqv T R' w a w' a') (l : R ≤ R') : Eqv T R w a w' a' :=
  fun P Q p q => h P Q (ps_mono p l) (ps_mono q l)
theorem e_symm {w w'} {a a' : α} (h : Eqv T R w a w' a') : Eqv T R w' a' w a := fun P Q p q => (h P Q p q).symm
theorem d_mono {S : T.W → α → Prop} (h : Dfn T R S) (l : R ≤ R') : Dfn T R' S := fun _ _ _ _ e => h _ _ _ _ (e_mono e l)
theorem co (h : Pol K R f) (j) : Pol K R fun a => FiniteCoordinates₂.e (K := K) (f a) j := fun _ => h j
theorem of_co (h : ∀ j, Pol K R fun a => FiniteCoordinates₂.e (K := K) (f a) j) : Pol K R f := fun j => h j ()
theorem pol_id₂ (l : 1 ≤ R) : Pol K R fun a : α => a := fun j => ⟨X j, ps_X l j, fun _ => (eval_X _).symm⟩
theorem cst {b : β} (h : Als K R b) : Pol K R fun _ : α => b := fun j => ⟨C _, ps_C (h j), fun _ => (eval_C _).symm⟩
theorem rel {f g : α → K} (h : Pol K R f) (k : Pol K R g) : Dfn T R fun w a => T.r w (f a) (g a) := fun w a w' a' e r => by
  obtain ⟨⟨P, p, h⟩, Q, q, k⟩ := h (), k ()
  exact (congrArg₂ _ (h a') (k a')).mpr ((e P Q p q).1 ((congrArg₂ _ (h a) (k a)).mp r))
theorem sum {f : ι → α → K} (c : t.card ≤ R) (h : ∀ i ∈ t, Pol K R (f i)) : Pol K (pw^[4] R) fun a => ∑ i ∈ t, f i a := fun _ => by
  choose! P p e using fun i m => h i m ()
  exact ⟨_, ps_sum c p, fun a => (sum_congr rfl fun i m => e i m a).trans (map_sum (eval _) _ _).symm⟩
variable (n : cd K α ≤ R)
include n
theorem prod {f : ι → α → K} (c : t.card ≤ R) (h : ∀ i ∈ t, Pol K R (f i)) : Pol K (pw^[8] R) fun a => ∏ i ∈ t, f i a := fun _ => by
  choose! P p e using fun i m => h i m ()
  exact ⟨_, ps_prod n c p, fun a => (prod_congr rfl fun i m => e i m a).trans (map_prod (eval _) _ _).symm⟩
variable (n' : cd K β ≤ R) (l : 2 ≤ R) (h : Pol K R f)
include n' l h
theorem bind : ∃ φ : MvPolynomial (FiniteCoordinates₂.ι K β) K → MvPolynomial (FiniteCoordinates₂.ι K α) K, ∀ P, (IsSmallPolynomial R P → IsSmallPolynomial (pw^[28] R) (φ P)) ∧
    ∀ a, ev (f a) P = ev a (φ P) := by
  choose P p e using h
  exact ⟨bind₁ P, fun Q => ⟨ps_bind n n' l p, fun a => (congrArg (eval · Q) (_root_.funext (e · a))).trans (eval₂Hom_bind₁ _ _ _ _).symm⟩⟩
theorem comp {g : β → γ} (k : Pol K R g) : Pol K (pw^[28] R) fun a => g (f a) := fun j =>
  let ⟨_, u⟩ := bind n n' l h; let ⟨P, p, e⟩ := k j; ⟨_, (u P).1 p, fun a => (e _).trans ((u P).2 a)⟩
theorem d_comp {S : T.W → β → Prop} (k : Dfn T R S) : Dfn T (pw^[28] R) fun w a => S w (f a) := fun w a w' a' e =>
  let ⟨_, u⟩ := bind n n' l h
  k _ _ _ _ fun P Q p q => by simpa only [(u _).2] using e _ _ ((u P).1 p) ((u Q).1 q)
end
theorem two {R : ℕ} (b : Big R) {k : ℕ} (h : k ≤ 65536 := by omega) : k ≤ R := h.trans b
theorem pol (K : Type) [Field K] : PolynomialMapSizeClosure K := fun α β _ _ _ b n n' => ⟨pol_id₂ (two b), fun j => pol_id₂ (K := K) (α := α × β) (two b) (Sum.inl j),
  fun j => pol_id₂ (K := K) (α := α × β) (two b) (Sum.inr j),
  fun _ => cst, fun _ _ _ _ h k => mono (comp n n' (two b) h k) (big_A b), fun _ _ _ c h => ⟨mono (sum c h) (big_A b),
    mono (prod n c h) (big_A b)⟩, fun _ _ _ h k => d_mono (d_comp n n' (two b) h k) (big_A b)⟩

theorem algebraicSize_map {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) {R : ℕ} {z : K} (h : IsSmallAlgebraicNumber R z) : IsSmallAlgebraicNumber R (φ z) :=
  h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, (Polynomial.aeval_algHom_apply φ.toIntAlgHom z P).trans (by rw [k.2.2.2, map_zero])⟩
theorem algebraicSize_of_map {K L : Type} [Field K] [CommRing L] [Nontrivial L] (φ : K →+* L) {R : ℕ} {z : K} (h : IsSmallAlgebraicNumber R (φ z)) : IsSmallAlgebraicNumber R z :=
  h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, (map_eq_zero φ).1 ((Polynomial.aeval_algHom_apply φ.toIntAlgHom z P).symm.trans k.2.2.2)⟩
theorem Al_of_mul_pow_four_eq_one {K : Type} [CommRing K] {R : ℕ} {z : K} (b : Big R) (c : ℕ) (l : c ≤ 16) (h : c * z ^ 4 = 1) : IsSmallAlgebraicNumber R z := by
  have k : ∀ i, (Polynomial.monomial 4 (c : ℤ) - 1).coeff i = (if 4 = i then (c : ℤ) else 0) - if i = 0 then 1 else 0 := fun i => by
    rw [Polynomial.coeff_sub, Polynomial.coeff_monomial, Polynomial.coeff_one]
  have := two b (k := 20)
  refine ⟨Polynomial.monomial 4 (c : ℤ) - 1, fun e => by simpa [e] using k 0, Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i u => by
    rw [k, if_neg (by omega), if_neg (by omega), sub_zero], fun i => ?_, by simp [Polynomial.aeval_monomial, h]⟩
  rw [k, abs_le]
  split_ifs <;> omega
section
variable {α ι : Type} [FiniteCoordinates₂ ℝ α] {R : ℕ} (b : Big R)
include b
theorem Als_real_iterate_pw_of_Al {z : ℂ} (h : IsSmallAlgebraicNumber R z) : Als ℝ (pw^[8] R) z := fun j => by
  have k : ∀ c : ℂ, 16 * c ^ 4 = 1 → IsSmallAlgebraicNumber (pw^[8] R) (z * c + starRingEnd ℂ (z * c)) := fun c u =>
    have := algebraicSize_mul h (Al_of_mul_pow_four_eq_one b 16 le_rfl u) (two b)
    algebraicSize_add this (algebraicSize_map _ this) ((two b).trans (self_le_iterate_pw 4 R))
  refine algebraicSize_of_map ofRealHom ?_
  fin_cases j
  · convert k (1 / 2) (by norm_num) using 1
    rw [add_conj]; exact congrArg ofReal (show z.re = _ by simp; ring)
  · convert k (-I / 2) (by rw [div_pow, neg_pow, I_pow_four]; norm_num) using 1
    rw [add_conj]; exact congrArg ofReal (show z.im = _ by simp; ring)
theorem ofC {P : MvPolynomial (FiniteCoordinates₂.ι ℝ α) ℂ} (h : IsSmallPolynomial R P) : Pol ℝ (pw^[8] R) fun a : α => eval (fun i => (FiniteCoordinates₂.e (K := ℝ) a i : ℂ)) P := fun j => by
  classical
  refine ⟨∑ m ∈ P.support, monomial m (FiniteCoordinates₂.e (K := ℝ) (P.coeff m) j), ⟨(totalDegree_finsetSum_le fun m u => (totalDegree_monomial_le _ _).trans
    ((le_totalDegree u).trans h.1)).trans (self_le_iterate_pw _ _), fun m => ?_⟩, fun a => ?_⟩
  · simp only [coeff_sum, coeff_monomial, sum_ite_eq']
    split_ifs
    exacts [Als_real_iterate_pw_of_Al b (h.2 m) j, algebraicSize_zero ((two b).trans (self_le_iterate_pw _ _))]
  · simp only [ev, map_sum, eval_monomial]
    rw [eval_eq]
    simp only [← ofReal_pow, ← ofReal_prod]
    fin_cases j
    exacts [(re_sum _ _).trans (sum_congr rfl fun _ _ => re_mul_ofReal _ _), (im_sum _ _).trans (sum_congr rfl fun _ _ => im_mul_ofReal _ _)]
variable (n : cd ℝ α ≤ R)
include n
theorem toC {f : α → ℂ} (h : Pol ℝ R f) : ∃ P, IsSmallPolynomial (pw^[12] R) P ∧ ∀ a, f a = eval (fun i => (FiniteCoordinates₂.e (K := ℝ) a i : ℂ)) P := by
  choose P p e using h
  have k : ∀ j, IsSmallPolynomial R (map ofRealHom (P j)) := fun j => ⟨(Finset.sup_mono (support_map_subset _ _)).trans (p j).1, fun m =>
    (coeff_map ofRealHom _ m).symm ▸ algebraicSize_map _ ((p j).2 m)⟩
  refine ⟨∑ j : Fin 2, map ofRealHom (P j) * C (I ^ j.1), ps_sum (R := pw^[8] R) ((two b (k := 2)).trans (self_le_iterate_pw 8 R)) fun j _ => ps_mul n (k j)
    (ps_C (Al_of_mul_pow_four_eq_one b 1 (by omega) (by rw [← pow_mul, mul_comm j.1, pow_mul]; simp))) (two b), fun a => ?_⟩
  have u : ∀ j, eval (fun i => (FiniteCoordinates₂.e (K := ℝ) a i : ℂ)) (map ofRealHom (P j)) = (FiniteCoordinates₂.e (K := ℝ) (f a) j : ℂ) := fun j => by
    rw [e, eval_map]; exact (eval₂_comp ofRealHom _ _).symm
  rw [Fin.sum_univ_two, map_add, map_mul, map_mul, u, u, eval_C, eval_C]
  exact (re_add_im (f a)).symm.trans (congrArg₂ _ (mul_one _).symm (congrArg _ (pow_one _).symm))
theorem polynomialMap_complex_prod {t : Finset ι} {f : ι → α → ℂ} (c : t.card ≤ R) (h : ∀ i ∈ t, Pol ℝ R (f i)) :
    Pol ℝ (pw^[28] R) fun a => ∏ i ∈ t, f i a := by
  choose! P p e using fun i m => toC b n (h i m)
  simpa only [map_prod, ← Function.iterate_add_apply, fun a => prod_congr rfl fun i m => e i m a] using
    ofC (b.trans ((self_le_iterate_pw 12 R).trans (self_le_iterate_pw 8 _))) (ps_prod (n.trans (self_le_iterate_pw 12 R)) (c.trans (self_le_iterate_pw 12 R)) p)
end
class CR (α : Type) [FiniteCoordinates₂ ℂ α] [FiniteCoordinates₂ ℝ α] : Prop where
  a : ∀ j b, ∃ j', ∀ x : α, FiniteCoordinates₂.e (K := ℝ) (FiniteCoordinates₂.e (K := ℂ) x j) b = FiniteCoordinates₂.e (K := ℝ) x j'
  b : ∀ j', ∃ j b, ∀ x : α, FiniteCoordinates₂.e (K := ℝ) (FiniteCoordinates₂.e (K := ℂ) x j) b = FiniteCoordinates₂.e (K := ℝ) x j'
section
variable {α β σ τ : Type} [FiniteCoordinates₂ ℂ α] [FiniteCoordinates₂ ℝ α] [u : CR α] [Fintype σ] [Fintype τ] {R : ℕ}
instance : CR ℂ := ⟨fun _ b => ⟨b, fun _ => rfl⟩, fun b => ⟨(), b, fun _ => rfl⟩⟩
instance : CR Unit := ⟨(·.elim), (·.elim)⟩
instance [FiniteCoordinates₂ ℂ β] [FiniteCoordinates₂ ℝ β] [v : CR β] : CR (α × β) := ⟨Sum.rec (fun j b => (u.a j b).elim fun k e => ⟨.inl k, (e ·.1)⟩) fun j b => (v.a j b).elim fun k e => ⟨.inr k, (e ·.2)⟩,
  Sum.rec (fun k => let ⟨j, b, e⟩ := u.b k; ⟨.inl j, b, (e ·.1)⟩) fun k => let ⟨j, b, e⟩ := v.b k; ⟨.inr j, b, (e ·.2)⟩⟩
instance : CR (σ → α) := ⟨fun j b => (u.a j.2 b).elim fun k e => ⟨(j.1, k), fun x => e (x j.1)⟩,
  fun k => let ⟨j, b, e⟩ := u.b k.2; ⟨(k.1, j), b, fun x => e (x k.1)⟩⟩
instance : CR (Matrix σ τ α) := inferInstanceAs (CR (σ → τ → α))
variable (b : Big R) (n' : cd ℂ α ≤ R) (n : cd ℝ α ≤ R)
include b n n'
theorem evR {P : MvPolynomial (FiniteCoordinates₂.ι ℂ α) ℂ} (h : IsSmallPolynomial R P) : Pol ℝ (pw^[48] R) fun a : α => ev a P := by
  choose Q q e using fun j => toC b n (f := fun a : α => FiniteCoordinates₂.e (K := ℂ) a j) fun c => (u.a j c).elim fun k e =>
    ⟨X k, ps_X (two b) k, fun a => (e a).trans (eval_X _).symm⟩
  have l := self_le_iterate_pw 12 R
  exact (congrArg _ (_root_.funext fun a => (congrArg (eval · P) (_root_.funext (e · a))).trans (eval₂Hom_bind₁ _ _ _ _).symm)).mpr
    (ofC (b.trans (l.trans (self_le_iterate_pw 28 _))) (ps_bind (n.trans l) (n'.trans l) ((two b).trans l) q (ps_mono h l)))
theorem cr [FiniteCoordinates₂ ℂ β] [FiniteCoordinates₂ ℝ β] [v : CR β] {f : α → β} (h : Pol ℂ R f) : Pol ℝ (pw^[48] R) f := fun k =>
  let ⟨j, c, e⟩ := v.b k; let ⟨_, p, q⟩ := h j
  (evR b n' n p c).imp fun _ r => ⟨r.1, fun a => ((e _).symm.trans (congrArg (FiniteCoordinates₂.e (K := ℝ) · c) (q a))).trans (r.2 a)⟩
theorem definableReal_of_definableComplex {S : α → Prop} (h : DefinableComplex R S) : DefinableReal (pw^[48] R) S := fun _ a _ a' e => h () a () a' fun P Q p q => by
  have k : ∀ {a a' : α}, Eqv thR (pw^[48] R) () a () a' → ev a P = ev a Q → ev a' P = ev a' Q := fun e r => (FiniteCoordinates₂.e (K := ℝ)).injective
    (_root_.funext fun c => le_antisymm (rel (T := thR) (co (evR b n' n p) c) (co (evR b n' n q) c) _ _ _ _ e (congrArg (FiniteCoordinates₂.e · c) r).le)
      (rel (T := thR) (co (evR b n' n q) c) (co (evR b n' n p) c) _ _ _ _ e (congrArg (FiniteCoordinates₂.e · c) r).ge))
  exact ⟨k e, k (e_symm e)⟩
end
theorem definableValued_of_definableComplex {α : Type} [FiniteCoordinates₂ ℂ α] {R : ℕ} (b : Big R) (n' : cd ℂ α ≤ R) {S : α → Prop} (h : DefinableComplex R S) : DefinableValued (pw^[12] R) fun _ => S := fun O a O' a' e => h () a () a' fun P Q p q => by
  have l := self_le_iterate_pw 8 R
  have k : IsSmallPolynomial (pw^[4] (pw^[8] R)) (∑ i, cond i P (C ((-1 : ℤ) : ℂ) * Q)) := ps_sum ((two b (k := 2)).trans l)
    fun | true, _ => ps_mono p l | false, _ => ps_mul n' (ps_C (algebraicSize_intCast (by simpa using two b (k := 1)) (two b))) q (two b)
  have := e _ _ k (ps_C (algebraicSize_zero ((two b).trans (self_le_iterate_pw 12 R))))
  simpa [complexValuationTheory, thC, ev, add_neg_eq_zero] using this
theorem lft : DefinabilityTransfer := fun σ _ R S b n h => by
  have n' : cd ℂ (σ → ℂ) ≤ R := (Fintype.card_prod σ Unit).trans_le (by simpa using n)
  refine ⟨d_mono (definableReal_of_definableComplex (b.trans (self_le_pw R)) (n'.trans (self_le_pw R)) ((Fintype.card_prod σ (Fin 2)).trans_le (mul_le n (two b (k := 2))))
    (d_mono h (self_le_pw R))) (big_A (k := 49) b), d_mono (definableValued_of_definableComplex b n' h) (big_A b), fun τ f x => h () x () _ fun P Q p q => ?_⟩
  have k : ∀ P, IsSmallPolynomial R P → ev (τ ∘ x) P = τ (ev x P) := fun P p => by
    simp only [ev, eval_eq, map_sum, map_mul, map_prod, map_pow, f _ (p.2 _)]; rfl
  rw [k P p, k Q q]
  exact τ.injective.eq_iff.symm
theorem le_A (k R : ℕ) : R ≤ A k R := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) k R
theorem definableSubspaceSmallBasis_of_witness_of_roots (wit : SmallWitnessComplex) (rt : SmallRootsBound) : DefinableSubspaceSmallBasis := fun σ _ R U b n h => by
  classical
  have n' : cd ℂ (σ → ℂ) ≤ R := (Fintype.card_prod σ Unit).trans_le (by simpa using n)
  have sn : Pol ℂ R (Prod.snd : Unit × (σ → ℂ) → _) := fun j => pol_id₂ (K := ℂ) (α := Unit × (σ → ℂ)) (two b) (Sum.inr j)
  have at' : ∀ i (c : ℤ), |c| ≤ 1 → DefinableComplex (A 1 R) fun p : Unit × (σ → ℂ) => p.2 i = c := fun i c u => d_mono (rel (T := thC) (co sn (i, ()))
    (cst fun _ => algebraicSize_intCast (u.trans (by exact_mod_cast two b (k := 1))) (two b))) (le_A 1 R)
  refine le_antisymm (fun x m => ?_) (Submodule.span_le.2 fun _ k => k.1)
  induction hs : (univ.filter (x · ≠ 0)) using Finset.strongInduction generalizing x with | _ s ih
  obtain rfl | z := em (x = 0)
  · exact zero_mem _
  obtain ⟨i, z⟩ := Function.ne_iff.1 z
  obtain ⟨y, ⟨u, v, w⟩, r⟩ := (wit Unit (σ → ℂ) _ (b.trans (le_A 1 R)) (Nat.zero_le _) (n'.trans (le_A 1 R))
    (fun _ p => p.2 ∈ U ∧ p.2 i = (1 : ℤ) ∧ ∀ j, x j = 0 → p.2 j = (0 : ℤ)) (fun _ _ _ _ e k => ⟨d_mono (d_comp
      ((Fintype.card_sum (α := Empty)).trans_le ((zero_add _).trans_le n')) n' (two b) sn h) (big_A b) _ _ _ _ e k.1,
      at' i 1 le_rfl _ _ _ _ e k.2.1, fun j o => at' j 0 zero_le_one _ _ _ _ e (k.2.2 j o)⟩) () () ((x i)⁻¹ • x)
        ⟨U.smul_mem _ m, by simpa using inv_mul_cancel₀ z, fun j o => by simp [o]⟩).1
  have l := (le_A 1 R).trans (le_A 2 _)
  rw [← sub_add_cancel x (x i • y)]
  refine add_mem (ih _ (hs ▸ (ssubset_iff_of_subset fun j o => ?_).2 ⟨i, by simpa using z, by simp [show y i = _ from v]⟩) _
    (sub_mem m (U.smul_mem _ u)) rfl) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, fun j => algebraicSize_mono
      (rt.1 Unit _ _ (b.trans l) (Nat.zero_le _) (n'.trans l) () y (·.elim) r j) (le_A 1 _)⟩))
  exact mem_filter.2 ⟨mem_univ j, fun k => (mem_filter.1 o).2 (by simp [k, show y j = _ from w j k])⟩

end ShimuraEffective.K.P
