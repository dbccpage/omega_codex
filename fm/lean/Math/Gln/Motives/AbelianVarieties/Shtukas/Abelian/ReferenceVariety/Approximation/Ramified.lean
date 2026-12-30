import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Approximation.DiscriminantLemmas

noncomputable section
namespace ShtukaTheory.Abelian.Reference.Approx.Disc
open Filter MvPolynomial Matrix

variable {m e : ℕ} (I : Ideal (MvPolynomial (Fin m) ℚ)) (h : Fin e → MvPolynomial (Fin m) ℚ)

section Ring
variable {K L : Type} [CommRing K] [Algebra ℚ K] [CommRing L] [Algebra ℚ L]

def row (M : Fin e × Fin m → K) (x : Fin m → K) : I ⊕ Fin e → Fin m → K
  | .inl f => grad f x
  | .inr j => grad (h j) x + fun k => M (j, k)

def eqn (M : Fin e × Fin m → K) (x : Fin m → K) : I ⊕ (Fin m → I ⊕ Fin e) → K
  | .inl f => aeval x f.1
  | .inr r => (of fun i => row I h M x (r i)).det

theorem hom_eqn (φ : K →+* L) (M x i) : φ (eqn I h M x i) = eqn I h (fun i => φ (M i)) (fun i => φ (x i)) i := by
  rcases i with f | r
  · exact hom_aeval ..
  · refine (φ.map_det _).trans (congrArg _ ?_)
    ext i k
    rcases q : r i with f | j <;> simp [q, row, grad, hom_aeval, -map_aeval]

theorem hom_through (φ : K →+* L) (M x i) : φ (through h M x i) = through h (fun i => φ (M i)) (fun i => φ (x i)) i := by
  cases i <;> simp [through, hom_aeval, -map_aeval]

end Ring

abbrev Total (e m : ℕ) := MvPolynomial (Fin e × Fin m ⊕ Fin m) ℚ

def ram : Ideal (Total e m) := .span (.range (eqn I h (fun i => X (.inl i)) fun k => X (.inr k)))

def Branch (Δ : MvPolynomial (Par e m) ℤ) : Prop := aeval (through h (fun i => X (.inl i)) fun k => X (.inr k)) Δ ∈ ram I h

def Small (e : ℕ) : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (x : Fin m → K), IsCommonZero I x → ∀ T : Submodule K (Fin m → K),
  (∀ ξ ∈ T, ∀ f ∈ I, grad f x ⬝ᵥ ξ = 0) → Module.finrank K T ≤ e

theorem large_row (i) : ∀ᶠ v in large, ∀ p M (x ξ : Fin m → Qbar) (c : Qbar), (∀ i, M i ∈ v.valuationRingAtPrime p) → (∀ k, x k ∈ v.valuationRingAtPrime p) →
    (∀ k, ξ k ∈ v.valuationRingAtPrime p) → c ≠ 0 → v.abs c < 1 → IsCommonZero I x → IsCommonZero I (x + c • ξ) → through h M (x + c • ξ) = through h M x →
    (∀ k, row I h M x i k ∈ v.valuationRingAtPrime p) ∧ v.abs (row I h M x i ⬝ᵥ ξ) < 1 := by
  filter_upwards [large_taylor (i.elim (↑) h), large_grad (i.elim (↑) h)] with v t g p M x ξ c hM hx hξ c0 c1 a b q
  obtain ⟨r, hr, t⟩ := t p x ξ hx hξ c c1.le
  have : c * (row I h M x i ⬝ᵥ ξ) = c * -(r * c) := by
    rcases i with f | j
    · simp only [Sum.elim_inl, a _ f.2, b _ f.2, row] at t ⊢
      linear_combination -t
    · have : _ + (fun k => M (j, k)) ⬝ᵥ (x + c • ξ) = _ + (fun k => M (j, k)) ⬝ᵥ x := congrFun q (.inl j)
      simp only [Sum.elim_inr, row, add_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul] at t this ⊢
      linear_combination this - t
  refine ⟨fun k => ?_, ?_⟩
  · cases i
    exacts [g k p x hx, add_mem (g k p x hx) (hM _)]
  · rw [mul_left_cancel₀ c0 this, v.abs.map_neg, map_mul]
    exact (mul_le_of_le_one_left (v.abs.nonneg _) hr).trans_lt c1

theorem large_eqn (i) : ∀ᶠ v in large, ∀ M (x y : Fin m → Qbar), (∀ i, v.abs (M i) ≤ 1) → Near v.abs x y → x ≠ y → IsCommonZero I x → IsCommonZero I y →
    through h M y = through h M x → v.abs (eqn I h M x i) < 1 := by
  rcases i with f | r
  · exact .of_forall fun v M x y _ _ _ a _ _ => by simp [eqn, a _ f.2]
  · filter_upwards [eventually_all.2 fun i => large_row I h (r i), large_prime] with v R p M x y hM n ne a b q
    obtain ⟨c, ξ, k, c0, c1, hξ, one, rfl⟩ := exists_direction n ne
    have this (i) := R i p M x ξ c hM (fun k => (n k).1) hξ c0 c1 a b q
    exact abs_det_lt p (fun i => (this i).1) one fun i => (this i).2

variable {I h}

theorem Branch.unique {Δ} (B : Branch I h Δ) : ∀ᶠ v in large, ∀ (t : Par e m → ℤ) (x y : Fin m → Qbar), ¬ (v.p : ℤ) ∣ eval t Δ →
    Fibre I h (fun i => (t i : Qbar)) x → Fibre I h (fun i => (t i : Qbar)) y → Near v.abs x y → x = y := by
  obtain ⟨s, S⟩ := large_span B
  filter_upwards [S, (eventually_all_finset s).2 fun i _ => large_eqn I h i, large_prime] with v S E p t x y d a b n
  contrapose! d
  let z := Sum.elim (fun i => (t (.inr i) : Qbar)) x
  have := S z (Sum.rec (fun _ => AlgebraicPrime.abs_intCast_le p _) fun k => (n k).1) fun i hi => by
    refine (congrArg v.abs ((hom_eqn I h (aeval (R := ℚ) z).toRingHom ..).trans ?_)).trans_lt
      (E i hi _ x y (fun _ => AlgebraicPrime.abs_intCast_le p _) n d a.1 b.1 (b.2.trans a.2.symm))
    simp [z]
  refine (AlgebraicPrime.abs_intCast_lt_iff p _).1 ((congrArg v.abs ?_).trans_lt this)
  refine ((hom_aeval_int (Int.castRingHom Qbar) t Δ).trans ?_).trans (hom_aeval_int (aeval (R := ℚ) z).toRingHom ..).symm
  refine congrArg (aeval · Δ) (a.2.symm.trans ?_)
  simp only [hom_through]
  simp [z, Function.comp_def]

theorem unramified (S : Small I e) {K : Type} [Field K] [Algebra ℚ K] {M} {x y ξ : Fin m → K}
    (gen : ∀ i, ∃ D : Derivation ℚ K K, (∀ k, D (y k) = 0) ∧ ∀ j, D (M j) = if j = i then 1 else 0) (hx : IsCommonZero I x)
    (q : through h M x = through h M y) (z : ∀ i, row I h M x i ⬝ᵥ ξ = 0) : ξ = 0 := by
  by_contra ne
  choose D Dy DM using gen
  have lin (j k i) (w : Fin m → K) : D (j, k) ((fun k => M (i, k)) ⬝ᵥ w) =
      (fun k => M (i, k)) ⬝ᵥ (fun l => D (j, k) (w l)) + if i = j then w k else 0 := by
    simp [dotProduct, Finset.sum_add_distrib, DM, ite_and]
  have key (j) : ∃ c ≠ 0, ∃ η, (∀ f ∈ I, grad f x ⬝ᵥ η = 0) ∧ ∀ i, row I h M x (.inr i) ⬝ᵥ η = if i = j then c else 0 := by
    obtain rfl | n := eq_or_ne x y
    · obtain ⟨k, hk⟩ := Function.ne_iff.1 ne
      have g (f) : D (j, k) (grad f x ⬝ᵥ ξ) = grad f x ⬝ᵥ fun l => D (j, k) (ξ l) := by simp [dotProduct, grad, chain, Dy]
      refine ⟨-ξ k, neg_ne_zero.2 hk, fun l => D (j, k) (ξ l), fun f hf => ?_, fun i => ?_⟩
      · exact (g f).symm.trans ((congrArg _ (z (.inl ⟨f, hf⟩))).trans (map_zero _))
      · have := congrArg (D (j, k)) (z (.inr i))
        simp only [row, add_dotProduct, map_add, g, lin, map_zero] at this ⊢
        split_ifs at this ⊢ <;> linear_combination this
    · obtain ⟨k, hk⟩ := Function.ne_iff.1 n
      refine ⟨y k - x k, sub_ne_zero.2 hk.symm, fun l => D (j, k) (x l), fun f hf => by rw [← chain, hx f hf, map_zero], fun i => ?_⟩
      have : aeval x (h i) + (fun k => M (i, k)) ⬝ᵥ x = aeval y (h i) + (fun k => M (i, k)) ⬝ᵥ y := congrFun q (.inl i)
      have := congrArg (D (j, k)) this
      simp only [row, add_dotProduct, map_add, chain, lin, Dy, dotProduct_zero'] at this ⊢
      split_ifs at this ⊢ <;> linear_combination this
  let T := LinearMap.ker (of fun f : I => grad f x).mulVecLin
  have mem (η) : η ∈ T ↔ ∀ f ∈ I, grad f x ⬝ᵥ η = 0 := funext_iff.trans Subtype.forall
  let L := (of fun j => row I h M x (.inr j)).mulVecLin.domRestrict T
  have top : LinearMap.range L = ⊤ := (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun ..)).2 fun j => by
    obtain ⟨c, c0, η, a, b⟩ := key j
    exact (Submodule.smul_mem_iff _ c0).1 ⟨⟨η, (mem _).2 a⟩, _root_.funext fun i => (b i).trans (by simp [Pi.single_apply])⟩
  have d := L.finrank_range_add_finrank_ker
  have := S K x hx T fun η => (mem η).1
  rw [top, finrank_top, Module.finrank_fin_fun] at d
  have bot : LinearMap.ker L = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  exact ne (congrArg Subtype.val (LinearMap.ker_eq_bot'.1 bot ⟨ξ, (mem _).2 fun f hf => z (.inl ⟨f, hf⟩)⟩
    (_root_.funext fun j => z (.inr j))))

theorem exists_ramified (H : Integral I h) {K : Type} [Field K] [Algebra ℚ K] [IsAlgClosed K] {t : Par e m → K}
    (z : ∀ Δ, Branch I h Δ → aeval t Δ = 0) : ∃ M x, through h M x = t ∧ ∀ i, eqn I h M x i = 0 := by
  let π := Ideal.Quotient.mk (ram I h)
  let M (i) := π (X (.inl i))
  let x (k) := π (X (.inr k))
  have E (i) : eqn I h M x i = 0 := (hom_eqn ..).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩))
  let f := (aeval (R := ℚ) (through h M x)).toRingHom
  have int : f.IsIntegral := by
    refine Ideal.Quotient.mk_surjective.forall.2 fun F => ?_
    induction F using MvPolynomial.induction_on with
    | C a => exact (show f (C a) = π (C a) from aeval_C ..) ▸ f.isIntegralElem_map
    | add F G a b => exact a.add f b
    | mul_X F i a =>
      refine a.mul f (y := π (X i)) ?_
      rcases i with i | k
      · exact (show f (X (.inr i)) = π (X (.inl i)) from aeval_X ..) ▸ f.isIntegralElem_map
      · exact (H k).imp fun P hP => ⟨hP.1, hP.2 _ _ x ⟨fun f hf => E (.inl ⟨f, hf⟩), rfl⟩⟩
  obtain ⟨φ, hφ⟩ := exists_extension int (aeval t).toRingHom fun F (hF : aeval _ F = 0) => by
    obtain ⟨n, Δ, n0, q⟩ := exists_int_multiple F
    have := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
    have := z Δ (Ideal.Quotient.eq_zero_iff_mem.1 (by
      simp only [hom_aeval_int, hom_through]
      rw [← aeval_map_algebraMap ℚ, q, map_mul]
      exact mul_eq_zero_of_right _ hF))
    rw [← aeval_map_algebraMap ℚ, q] at this
    simpa [n0] using this
  refine ⟨fun i => φ (M i), fun k => φ (x k), _root_.funext fun i => ?_, fun i => by rw [← hom_eqn, E, map_zero]⟩
  rw [← hom_through]
  simpa [f] using hφ (X i)

theorem exists_branch (S : Small I e) (H : Integral I h) {k : Type} [Field k] [CharZero k] [Algebra ℚ k] (y : Fin m → k) :
    ∃ Δ, Branch I h Δ ∧ ∃ M : Fin e × Fin m → ℤ, aeval (through h (fun i => (M i : k)) y) Δ ≠ 0 := by
  by_contra! z
  obtain ⟨K, _, _, _, M, gen⟩ := exists_generic k (Fin e × Fin m)
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨M', x, q, E⟩ := exists_ramified H (t := through h M fun i => algebraMap k K (y i)) fun Δ B => by
    have : aeval (through h X fun i => C (y i)) Δ = 0 := by
      refine funext_set (fun _ => .range Int.cast) (fun _ => Set.infinite_range_of_injective Int.cast_injective) fun a ha => ?_
      choose n hn using Set.mem_univ_pi.1 ha
      simpa only [hom_aeval_int, hom_through, eval_X, eval_C, hn, map_zero] using z Δ B n
    simpa only [hom_aeval_int, hom_through, eval₂Hom_X', eval₂Hom_C, map_zero] using congrArg (eval₂Hom (algebraMap k K) M) this
  obtain rfl : M' = M := congrArg (· ∘ Sum.inr) q
  obtain ⟨r, n⟩ := exists_det_ne (row I h M' x) fun ξ => unramified S
    (fun i => let ⟨D, hD⟩ := gen i; ⟨D.restrictScalars ℚ, fun _ => D.map_algebraMap _, hD⟩) (fun f hf => E (.inl ⟨f, hf⟩)) q
  exact n (E (.inr r))

theorem discriminants_of (S : Small I e) (H : Integral I h) : ∃ D, ∀ᶠ v in large, Discriminants I h D v := by
  classical
  let g (i : {Δ // Branch I h Δ} × (Fin e × Fin m → ℤ)) : MvPolynomial (Fin m) ℚ := aeval (through h (K := MvPolynomial (Fin m) ℚ) (fun j => i.2 j) X) i.1.1
  have ev (y : Fin m → Qbar) (i) : aeval y (g i) = aeval (through h (fun j => (i.2 j : Qbar)) y) i.1.1 := by
    refine (hom_aeval_int (aeval (R := ℚ) y).toRingHom ..).trans ?_
    simp only [hom_through]
    simp
  have : 1 ∈ (Ideal.span (.range g)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := Qbar)]
    intro y z
    obtain ⟨Δ, B, M, n⟩ := exists_branch S H y
    exact (n ((ev y (⟨Δ, B⟩, M)).symm.trans (z _ (Ideal.subset_span ⟨_, rfl⟩)))).elim
  obtain ⟨n, one⟩ := this
  obtain ⟨s, hs⟩ := large_span one
  refine ⟨s.image (·.1.1), ?_⟩
  filter_upwards [hs, (eventually_all_finset s).2 fun i _ => i.1.2.unique] with v c u
  refine ⟨fun d => ?_, fun {y} _ int => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 d
    exact u i hi _ _ _
  · by_contra! z
    simpa using c y int fun i hi => ev y i ▸ z i.2 _ (Finset.mem_image_of_mem _ hi)

end ShtukaTheory.Abelian.Reference.Approx.Disc
