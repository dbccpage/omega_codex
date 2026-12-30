import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.Roots.DedekindMertens
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.Roots.Forms
import Mathlib.Data.Sigma.Order
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Roots
open Finset MvPolynomial Submodule

variable {κ : Type} (n : κ → ℕ)

abbrev Place := Σ j, Fin (n j)

def start (i : Place n) : ℕ := i.2

def product (j : κ) : Polynomial (MvPolynomial (Place n × Fin 2) ℤ) := ∏ i, (.C (X (⟨j, i⟩, 0)) * .X + .C (X (⟨j, i⟩, 1)))

def coefficient (c : Place (n · + 1)) := (product n c.1).coeff c.2

def total (α : Place (n · + 1) → ℕ) (j : κ) : ℕ := ∑ c, α ⟨j, c⟩

def generator [Fintype κ] (p : (Place (n · + 1) → ℕ) × {β // pencilDegree β = start n}) := (∏ c, coefficient n c ^ p.1 c) * monomial p.2.1 1

variable {n} in
theorem mul_content_le {j} {M G : Submodule ℤ _} (h : ∀ c, ∀ f ∈ M, coefficient n ⟨j, c⟩ * f ∈ G) : M * content (product n j) ≤ G := by
  refine mul_le.2 fun f m => (content_le (M := G.comap (LinearMap.mulLeft ℤ f))).2 fun c => ?_
  obtain l | l := le_or_gt c (n j)
  · simpa [coefficient, mul_comm f] using h ⟨c, Nat.lt_succ_of_le l⟩ f m
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := product n j) ((natDegree_prod_linear ..).trans_lt l)]; exact zero_mem _

def totals (m : κ → ℕ) : {α // total n α = m} ≃ ∀ j, Sym (Fin (n j + 1)) (m j) :=
  ((Equiv.piCurry fun _ _ => ℕ).subtypeEquiv fun _ => _root_.funext_iff).trans <|
    (Equiv.subtypePiEquivPi (p := fun j (a : Fin (n j + 1) → ℕ) => ∑ c, a c = m j)).trans (.piCongrRight fun _ => (Sym.equivNatSumOfFintype ..).symm)

theorem choose_mul_prod (n m : ℕ) : (n + m).choose m * ∏ i : Fin n, (i.1 + 1) = ∏ i : Fin n, (i + m + 1) := by
  rw [← prod_range (· + 1), ← prod_range (· + m + 1), prod_range_add_one_eq_factorial, mul_comm, ← Nat.choose_symm_add, add_comm,
    ← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
  exact prod_congr rfl fun _ _ => by omega

variable [Fintype κ] [DecidableEq κ]

theorem forms_single (j) : forms (Pi.single j 1 ∘ Sigma.fst : Place n → ℕ) = ∏ i, span ℤ {X (⟨j, i⟩, 0), X (⟨j, i⟩, 1)} := by
  rw [forms_eq_prod, Fintype.prod_sigma, Fintype.prod_eq_single j] <;> simp +contextual

theorem coefficient_mem (c) : coefficient n c ∈ forms (Pi.single c.1 1 ∘ Sigma.fst) := (forms_single n _).ge (content_prod_le _ _ _ (coeff_mem _ _))

theorem forms_succ_le (k j) : forms (start n + k + Pi.single j 1 ∘ Sigma.fst) ≤ forms (start n + k) * content (product n j) := by
  rw [add_comm _ k, forms_add, forms_add, forms_single, forms_eq_prod (start n), Fintype.prod_sigma, Fintype.prod_eq_prod_compl_mul j]
  simp only [mul_assoc]
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (prod_mul_distrib.ge.trans (prod_le_content ..)))

theorem generator_mem (p) : generator n p ∈ forms (start n + total n p.1 ∘ Sigma.fst) := by
  have e : total n p.1 ∘ Sigma.fst = ∑ c, p.1 c • (Pi.single c.1 1 ∘ Sigma.fst : Place n → ℕ) := by
    ext i; simp [total, Fintype.sum_sigma, Pi.single_apply]
  rw [add_comm, e]
  exact SetLike.mul_mem_graded (SetLike.prod_pow_mem_graded forms _ _ _ fun c _ => coefficient_mem n c) (monomial_mem p.2.2)

theorem forms_le_span (m) : forms (start n + m ∘ Sigma.fst) ≤ span ℤ (generator n '' {p | total n p.1 = m}) := by
  induction m using WellFoundedLT.induction with | _ m h
  obtain rfl | z := eq_or_ne m 0
  · rw [forms_eq_span]
    refine span_mono ?_
    rintro _ ⟨μ, e, rfl⟩
    exact ⟨(0, ⟨μ, e⟩), funext (by simp [total]), by simp [generator]⟩
  obtain ⟨j, z : m j ≠ 0⟩ := Function.ne_iff.1 z
  obtain ⟨m, rfl⟩ : ∃ a : κ → ℕ, m = a + Pi.single j 1 := ⟨m - Pi.single j 1, funext fun i => by by_cases e : i = j <;> simp [e]; omega⟩
  refine le_trans (le_of_eq (by rw [add_assoc]; rfl)) <| (forms_succ_le n (m ∘ Sigma.fst) j).trans <| mul_content_le fun c f k => ?_
  refine (span_le (p := (span ℤ _).comap (LinearMap.mulLeft ℤ _))).2 ?_ (h m (Pi.lt_def.2 ⟨le_self_add, j, by simp⟩) k)
  rintro _ ⟨p, rfl, rfl⟩
  refine subset_span ⟨(p.1 + Pi.single ⟨j, c⟩ 1, p.2), funext fun i => ?_, ?_⟩
  · obtain rfl | e := eq_or_ne i j <;> simp [total, sum_add_distrib, Pi.single_apply, *]
  · simp [generator, _root_.pow_add, prod_mul_distrib, Pi.single_apply, -mul_ite]; ring

theorem independent_on (m) : LinearIndepOn ℤ (generator n) {p | total n p.1 = m} := by
  have e : {p : _ × {β // pencilDegree β = start n} | total n p.1 = m} ≃ _ :=
    (Equiv.prodSubtypeFstEquivSubtypeProd (p := (total n · = m))).trans ((totals n m).prodCongr (exponents _))
  have := Fintype.ofEquiv _ e.symm
  rw [LinearIndepOn, linearIndependent_iff_card_le_finrank_span, Set.finrank, ← Set.image_eq_range, Fintype.card_congr e]
  have := Module.Finite.span_of_finite ℤ ((Set.toFinite {p | total n p.1 = m}).image (generator n))
  refine le_trans (le_of_eq ?_) (finrank_mono (forms_le_span n m))
  simp only [finrank_forms, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
  simp [Fintype.prod_sigma, Sym.card_sym_eq_choose, start, ← choose_mul_prod, prod_mul_distrib]

theorem independent (h : ∀ j, n j ≠ 0) : LinearIndependent ℤ (generator n) := by
  refine linearIndependent_iff'.2 fun s g e p m => linearIndepOn_iff'.1 (independent_on n (total n p.1))
    {q ∈ s | total n q.1 = total n p.1} g (fun _ m => (mem_filter.1 m).2) ?_ p (mem_filter.2 ⟨m, rfl⟩)
  have k {q μ} (z : (g q • generator n q).coeff μ ≠ 0) : total n q.1 = total n p.1 ↔ pencilDegree μ = start n + total n p.1 ∘ Sigma.fst := by
    rw [mem_forms.1 (smul_mem _ (g q) (generator_mem n q)) μ (mem_support_iff.2 z), add_right_inj]
    exact ⟨fun e => by rw [e], fun e => funext fun j => congrFun e ⟨j, 0, (h j).bot_lt⟩⟩
  ext μ
  by_cases d : pencilDegree μ = start n + total n p.1 ∘ Sigma.fst
  · rw [← e, coeff_sum, coeff_sum]; exact sum_filter_of_ne fun q _ z => (k z).2 d
  · rw [coeff_sum]; exact sum_eq_zero fun q m => not_not.1 fun z => d ((k z).1 (mem_filter.1 m).2)

end Roots

open Roots Finset in
theorem Nets.nonempty_cover {κ S : Type} [Fintype κ] [DecidableEq κ] [CommRing S] {N : Nets κ S} (h : ∀ j, N.n j ≠ 0) : Nonempty N.Cover := by
  obtain ⟨o, m⟩ : ∃ o : LinearOrder (Place (N.n · + 1)), ∀ j a b, o.le ⟨j, a⟩ ⟨j, b⟩ ↔ a ≤ b :=
    letI : LinearOrder κ := .lift' _ (Fintype.equivFin κ).injective
    ⟨Sigma.Lex.linearOrder, fun j a b => Sigma.Lex.le_def.trans (by simp)⟩
  refine ⟨{
    ι := Place N.n
    σ := Place (N.n · + 1)
    order := o
    π := Sigma.fst
    card_fibre j := by rw [card_filter, Fintype.sum_sigma, Fintype.sum_eq_single j] <;> simp +contextual
    line := Sigma.fst
    place j := ⟨Fin.castSuccEmb.trans (.sigmaMk (β := fun j => Fin (N.n j + 1)) j), m ..⟩
    line_place _ _ := rfl
    y c := Fin.lastCases 0 (N.x c.1) c.2
    y_place _ _ := Fin.lastCases_castSucc ..
    y_cases := fun ⟨j, c⟩ => by cases c using Fin.lastCases; exacts [.inl (by simp), .inr ⟨j, _, rfl⟩]
    z := coefficient N.n
    z_form := coefficient_mem N.n
    ρ := start N.n
    exists_zero j := ⟨⟨j, 0, (h j).bot_lt⟩, rfl, rfl⟩
    spans {m j f} k := ?_
    independent := independent N.n h }⟩
  let φ := ∑ c with c.1 = j, LinearMap.mulLeft ℤ (coefficient N.n c) ∘ₗ LinearMap.proj (φ := fun _ => MvPolynomial _ ℤ) c
  obtain ⟨t, a, rfl⟩ : f ∈ (Submodule.pi .univ fun _ => forms (start N.n + m ∘ Sigma.fst)).map φ := by
    refine SetLike.le_def.1 (mul_content_le fun c f k => ?_) (forms_succ_le N.n _ j k)
    exact ⟨Pi.single ⟨j, c⟩ f, fun i _ => by rw [Pi.single_apply]; split_ifs; exacts [k, zero_mem _], by simp [φ, Pi.single_apply]⟩
  exact ⟨t, fun c => a c trivial, by simp [φ]⟩

end SteinbergRankThree.Picard.Slices
