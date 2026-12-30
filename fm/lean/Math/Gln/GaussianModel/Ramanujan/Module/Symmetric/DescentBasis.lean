import Gln.GaussianModel.Ramanujan.Module.Symmetric.DescentMonomials

noncomputable section
namespace RamanujanBound.Symmetric
open MvPolynomial Axes Finset

variable {r : ℕ} (e : Fin r → ℤ) {m : ℤ} {d : Exp r}

@[ext] structure Descent where
  deg : ℤ
  exp : Exp r
  valid : Valid e deg exp
  reduced : Reduced e exp
  mem : deg ∈ Set.Icc (0 : ℤ) r

instance : Fintype (Descent e) :=
  have (n : ℤ) : Finite {d | Valid e n d} := valid_finite e n
  have := Finite.of_injective (β := Σ m : Set.Icc (0 : ℤ) r, {d | Valid e m d}) (fun b : Descent e => ⟨⟨_, b.mem⟩, _, b.valid⟩) fun _ _ h =>
    Descent.ext congr($h.1.1) (congrArg (·.2.1) h)
  .ofFinite _

def Descent.one [NeZero r] : Descent (0 : Fin r → ℤ) := ⟨0, 0, by simp [Valid], fun j c h => by
  have := congr($h (0, 0)); have := congr($h (0, 1)); clear h; simp_all [lead], by simp⟩

variable {e} in
abbrev Descent.val (b : Descent e) : Poly r := monomial b.exp 1

abbrev psi (r : ℕ) : MvPolynomial (Fin (r + 1)) ℤ →+* Poly r := (lines r).toSpace.ring

theorem psi_X (j) : psi r (X j) = elementary r j := (lines r).toSpace.ring_x j

def coeffs (m : ℤ) : Submodule ℤ (Descent e → MvPolynomial (Fin (r + 1)) ℤ) := .pi .univ fun b => spaceDeg r (m - b.deg)

theorem mem_coeffs {s} : s ∈ coeffs e m ↔ ∀ b, s b ∈ spaceDeg r (m - b.deg) := by simp only [coeffs, Submodule.mem_pi, Set.mem_univ, true_imp_iff]

def comb : (Descent e → MvPolynomial (Fin (r + 1)) ℤ) →ₗ[ℤ] Poly r :=
  (AddMonoidHom.mk' (fun s : Descent e → _ => ∑ b, psi r (s b) * b.val) fun _ _ => by
    simp only [Pi.add_apply, map_add, add_mul, sum_add_distrib]).toIntLinearMap

theorem comb_apply (s) : comb e s = ∑ b, psi r (s b) * b.val := rfl

theorem comb_smul (x : MvPolynomial (Fin (r + 1)) ℤ) (s) : comb e (x • s) = psi r x * comb e s := by
  simp only [comb_apply, mul_sum, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]

variable {e}

theorem smul_mem_coeffs {n : ℤ} {x s} (hx : x ∈ spaceDeg r (n - m)) (h : s ∈ coeffs e m) : x • s ∈ coeffs e n := fun b t =>
  (sub_add_sub_cancel n m b.deg ▸ SetLike.mul_mem_graded hx (h b t) : _ ∈ spaceDeg r (n - b.deg))

theorem mul_val_mem (b : Descent e) {x} (h : x ∈ spaceDeg r (m - b.deg)) : psi r x * b.val ∈ linesDeg r (m • 1 - e) := by
  convert SetLike.mul_mem_graded ((lines r).toSpace.mem _ _ h) (b.valid.mem 1) using 2
  simp [sub_smul, lines]

theorem comb_mem {s} (h : s ∈ coeffs e m) : comb e s ∈ linesDeg r (m • 1 - e) := Submodule.sum_mem _ fun b _ => mul_val_mem b (h b trivial)

open Classical in
theorem comb_single (b : Descent e) : comb e (Pi.single b 1) = b.val := by
  rw [comb_apply, Fintype.sum_eq_single b fun c h => by rw [Pi.single_eq_of_ne h, map_zero, zero_mul], Pi.single_eq_same, map_one, one_mul]

open Classical in
theorem single_mem (b : Descent e) : Pi.single b 1 ∈ coeffs e b.deg := fun c _ => by
  by_cases h : c = b <;> simp [h, isWeightedHomogeneous_one, isWeightedHomogeneous_zero]

variable [NeZero r] (he : ∀ i, e i = 0 ∨ e i = 1)
include he

theorem Valid.nonneg (v : Valid e m d) : 0 ≤ m := by have := v 0; have := he 0; omega

theorem le_map_comb (m : ℤ) : linesDeg r (m • 1 - e) ≤ (coeffs e m).map (comb e) := by
  induction m using Int.strongRec (m := 0) with
  | lt m h => exact linesDeg_le e m fun d v => ((v.nonneg he).not_gt h).elim
  | ge m _ ih =>
  refine linesDeg_le e m ?_
  by_contra! n
  obtain ⟨d, ⟨v, n⟩, min⟩ := Set.exists_min_image {d | Valid e m d ∧ monomial d 1 ∉ (coeffs e m).map (comb e)}
    (∑ i, height e · i ^ 2) ((valid_finite e m).subset fun _ h => h.1) n
  have : ¬ Reduced e d := fun b => n ⟨_, single_mem ⟨m, d, v, b, v.nonneg he, b.le he v⟩, comb_single _⟩
  obtain ⟨j, c, rfl⟩ : ∃ j c, lead e j c = d := by simpa [Reduced] using this
  have w (S) : Valid e m (c + term S) ↔ Valid e (m - 1) c := by rw [← valid_add (m := m - 1), sub_add_cancel]
  obtain ⟨s, hs, q⟩ := ih (m - 1) (by omega) (((w _).1 v).mem 1)
  have h : _ ∈ (coeffs e m).map (comb e) := ⟨_, smul_mem_coeffs (x := X j) (by simpa using isWeightedHomogeneous_X ℤ _ j) hs, rfl⟩
  rw [comb_smul, q, psi_X, elementary_eq, mul_comm, mul_sum, ← add_sum_erase (a := top e c j) _ _ (by simp)] at h
  simp only [monomial_mul_monomial, mul_one] at h
  refine n ((Submodule.add_mem_iff_left _ (sum_mem fun S hS => by_contra fun n' => ?_)).1 h)
  rw [mem_erase, mem_powersetCard_univ] at hS
  have sq (S) : ∑ i, height e (c + term S) i ^ 2 = ∑ i, height e c i ^ 2 + 4 * ∑ i ∈ S, (height e c i + 1) := by
    rw [mul_sum, ← Fintype.sum_ite_mem S, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [height_add]; split_ifs <;> ring
  have l := min _ ⟨(w S).2 ((w _).1 v), n'⟩
  have : _ < ∑ i ∈ top e c j, _ := (exists_top e c j).choose_spec.2.2 S hS.2 hS.1
  simp only [lead, sq, sum_add_distrib, sum_const, card_top, hS.2] at l
  linarith

theorem comb_bijective (m : ℤ) : Function.Bijective ((comb e).restrict (p := coeffs e m) fun _ => comb_mem) := by
  have s : Function.Surjective ((comb e).restrict (p := coeffs e m) fun _ => comb_mem) := fun t =>
    have ⟨s, h, q⟩ := le_map_comb he m t.2
    ⟨⟨s, h⟩, Subtype.ext q⟩
  have : Module.Finite ℤ (linesDeg r (m • 1 - e)) := .of_fg <|
    (Submodule.fg_span ((valid_finite e m).image (monomial · (1 : ℤ)))).of_le (linesDeg_le e m fun d v => Submodule.subset_span ⟨d, v, rfl⟩)
  let L (b : Descent e) := (basisMonomials (Fin (r + 1)) ℤ).constr ℤ fun k => monomial (leads e k.toMultiset b.exp) (1 : ℤ)
  have hL (b k c) : L b (monomial k c) = monomial (leads e k.toMultiset b.exp) c := by
    have := congr(c • $((basisMonomials (Fin (r + 1)) ℤ).constr_basis ℤ (fun k => monomial (leads e k.toMultiset b.exp) (1 : ℤ)) k))
    rw [← map_smul] at this
    simpa only [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one] using this
  let I := ∑ b, L b ∘ₗ LinearMap.proj (φ := fun _ => MvPolynomial (Fin (r + 1)) ℤ) b
  have hI (s) : I s = ∑ b, L b (s b) := by simp [I]
  have mem (s) (h : s ∈ coeffs e m) : I s ∈ linesDeg r (m • 1 - e) := hI s ▸ sum_mem fun b _ => by
    have h := (mem_coeffs e).1 h b
    generalize s b = x at h
    induction h using IsWeightedHomogeneous.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
    | monomial k c w =>
      rw [hL]; convert (b.valid.leads k.toMultiset).mem c using 4
      rw [← sub_eq_iff_eq_add', ← w]; simp [Finsupp.weight_apply]
  have co (s b k) : (I s).coeff (leads e (Finsupp.toMultiset k) (Descent.exp b)) = (s b).coeff k := by
    classical
    have (b' : Descent e) (x : MvPolynomial _ ℤ) : (L b' x).coeff (leads e k.toMultiset b.exp) = if b' = b then x.coeff k else 0 := by
      induction x using MvPolynomial.induction_on' with
      | add x y p q => split_ifs at * <;> simp [p, q]
      | monomial k' c =>
        rw [hL, coeff_monomial, coeff_monomial, ← ite_and]
        refine if_congr ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩ rfl rfl
        obtain ⟨p, q⟩ := b'.reduced.unique he b'.valid b.reduced b.valid h
        exact ⟨Descent.ext (by have := b.valid 0; have := q ▸ b'.valid 0; omega) q, by simpa using congr(Multiset.toFinsupp $p)⟩
    simp [hI, coeff_sum, this]
  refine ⟨IsNoetherian.injective_of_surjective_of_injective (I.restrict mem) _ (fun x y h => ?_) s, s⟩
  ext b k
  rw [← co, ← co]; exact congr($h.1.coeff _)

end RamanujanBound.Symmetric
