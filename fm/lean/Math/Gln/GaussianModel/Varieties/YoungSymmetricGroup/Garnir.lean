import Gln.GaussianModel.Varieties.YoungSymmetricGroup.CycleProducts

noncomputable section

namespace GaussianVarieties.Young
open Equiv Finset MvPolynomial

variable {α : Type} {ι : Type*} [Fintype α] [DecidableEq α] {w : ι → ℕ} {c : Perm α → ℝ} {f : α → ι}

theorem Obeys.left {u : Perm α → ℝ} (o : Obeys w f u) (σ) : Obeys w f fun π => u (σ * π) := fun π => o (σ * π)

theorem Obeys.raise [DecidableEq ι] {u : Perm α → ℝ} (o : Obeys w f u) (p : α) (j : ι) : Obeys w (Function.update f p j)
    fun π => ∑ k with Function.update f p j k = j, (if k = p then 1 else (-1) ^ w j) * u (π * swap k p) := by
  intro σ a b n h
  wlog ap : a ≠ p generalizing a b
  · rw [swap_comm, h]; exact this b a n.symm h.symm (by grind)
  rw [smul_sum, Function.update_of_ne ap]
  refine sum_equiv (swap a b) (by simp [apply_swap_eq_self h]) fun k m => ?_
  obtain rfl | bp := eq_or_ne b p
  · obtain rfl : f a = j := by simpa [ap] using h
    obtain rfl | kb := eq_or_ne k b
    · simp [ap, ← mul_assoc, ← mul_pow, ← Perm.one_def]
    obtain rfl | ka := eq_or_ne k a
    · simp [ap, ← Perm.one_def]
    rw [mul_assoc σ, show swap a b * swap k b = swap k b * swap a k by ext; simp; grind, ← mul_assoc σ, o _ _ _ ka.symm (.symm (by simpa [kb] using m))]
    simp [swap_apply_of_ne_of_ne, ka, kb]
  · have e := swap_apply_of_ne_of_ne ap.symm bp.symm
    rw [mul_assoc σ, mul_swap_eq_swap_mul (swap a b), ← mul_assoc σ, o _ _ _ n (by simpa [ap, bp] using h), e]
    simp only [swap_apply_eq_iff, e, smul_eq_mul]; ring

variable [Fintype ι] (central : ∀ τ π, c (τ * π * τ⁻¹) = c π)
include central

theorem kills_of_le [LinearOrder ι] (h : ∀ g ≥ f, ∑ π, c π * sign w g π = 0) : Kills w c f := by
  induction f using WellFoundedGT.induction with | _ f high
  have comm (σ τ) : ∑ π, c π * sign w f (σ * π * τ) = ∑ π, c π * sign w f (σ * τ * π) :=
    ((MulAut.conj τ).sum_comp _).symm.trans (sum_congr rfl fun π _ => congr($(central τ π) * sign w f $(by simp [mul_assoc])))
  have left (σ τ : Perm α) (e : ∀ k, f (τ k) = f k) : ∑ π, c π * sign w f (τ * σ * π) = (∑ π, c π * sign w f (σ * π)) * sign w f τ := by
    simp only [mul_assoc τ, sign_comm e, sign_mul e, sum_mul, mul_assoc (c _)]
  intro σ
  induction n : #{k | f (σ k) ≠ f k} using Nat.strong_induction_on generalizing σ with | _ m ih
  by_cases! e : ∀ k, f (σ k) ≤ f k
  · have (n : ℕ) (k) : f ((σ ^ n) k) ≤ f k := n.rec le_rfl fun n => le_trans (by rw [pow_succ']; exact e _)
    simpa [h f le_rfl] using left 1 σ fun k => (e k).antisymm <|
      have ⟨n, h⟩ := (Perm.SameCycle.refl σ k).apply_left.exists_nat_pow_eq; by simpa only [h] using this n (σ k)
  obtain ⟨p, e⟩ := e
  have l := lt_update_self_iff.2 e
  have := (high _ l fun g a => h g (l.le.trans a)).sum ((obeys_sign.raise p _).left σ)
  simp only [smul_eq_mul, mul_sum, mul_left_comm (c _)] at this
  rw [sum_comm, sum_congr rfl (g := fun k => if f (σ k) = f (σ p) then ∑ π, c π * sign w f (σ * π) else 0), ← sum_filter, sum_const] at this
  · exact (smul_eq_zero.1 this).resolve_left (card_ne_zero_of_mem (a := p) (by simp))
  intro k m
  obtain rfl | kp := eq_or_ne k p
  · simp [← Perm.one_def]
  replace m : f k = f (σ p) := by simpa [kp] using m
  rw [← mul_sum, comm, ite_eq_right kp]
  split_ifs with s
  · have := obeys_sign (w := w) 1 _ _ (σ.injective.ne kp) s
    rw [mul_swap_eq_swap_mul, left _ _ (apply_swap_eq_self s), ← one_mul (swap ..), this, mul_left_comm]
    simp [s, ← mul_pow]
  · rw [ih _ (n ▸ card_lt_card ⟨fun x => by simp; grind, not_subset.2 ⟨k, by simp only [mem_filter]; simp [m, s]⟩⟩) _ rfl, mul_zero]

theorem kills_of_weight {W : ℕ} (h : ∀ g : α → ι, W ≤ ∑ k, w (g k) → ∑ π, c π * sign w g π = 0) (l : W ≤ ∑ k, w (f k)) : Kills w c f :=
  let _ : LinearOrder ι := .lift' (fun i => toLex (w i, Fintype.equivFin ι i)) fun _ _ => by simp
  kills_of_le central fun g a => h g (l.trans (sum_le_sum fun k _ => Prod.Lex.monotone_fst _ _ (a k)))

omit central

def index (c : Perm α → ℝ) : MvPolynomial ℕ ℝ := ∑ σ, c σ • cyc (fun n => X (n - 1)) σ

theorem aeval_index {R : Type*} [CommRing R] [Algebra ℝ R] (N : ℕ → R) : aeval (fun n => N (n + 1)) (index c) = ∑ σ, c σ • cyc N σ := by
  simp only [index, map_sum, map_smul, map_cyc, aeval_X]
  exact sum_congr rfl fun _ _ => congrArg _ (cyc_congr fun _ => rfl)

theorem exists_index (g : MvPolynomial ℕ ℝ) : ∃ (s : Finset ℕ) (c : ∀ m, Perm (Fin m) → ℝ), (∀ m τ π, c m (τ * π * τ⁻¹) = c m π) ∧ g = ∑ m ∈ s, index (c m) := by
  let T (m) := Submodule.span ℝ (.range fun σ : Perm (Fin m) => cyc (fun n => (X (n - 1) : MvPolynomial ℕ ℝ)) σ)
  have mem (m) (σ : Perm (Fin m)) : cyc (fun n => X (n - 1)) σ ∈ ⨆ m, T m := Submodule.mem_iSup_of_mem m (Submodule.subset_span ⟨σ, rfl⟩)
  have : g ∈ ⨆ m, T m := g.induction_on (fun a => by simpa [C_eq_smul_one] using Submodule.smul_mem _ a (mem 0 1)) (fun _ _ => add_mem) fun g n h =>
    (iSup_le fun m => Submodule.span_le.2 (Set.forall_mem_range.2 fun σ => by
      simpa using mem _ (finSumFinEquiv.permCongr (σ.sumCongr (finRotate (n + 1))))) : _ ≤ (⨆ m, T m).comap (.mulRight ℝ (X n))) h
  obtain ⟨a, h, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp ..).1 this
  choose c h using fun m => (Submodule.mem_span_range_iff_exists_fun _).1 (h m)
  refine ⟨a.support, fun m π => (m.factorial : ℝ)⁻¹ * ∑ τ, c m (τ * π * τ⁻¹),
    fun m τ π => congrArg _ (Fintype.sum_equiv (.mulRight τ) _ _ (by simp [mul_assoc])), sum_congr rfl fun m _ => ?_⟩
  have (τ : Perm (Fin m)) : ∑ π, c m (τ * π * τ⁻¹) • cyc (fun n => X (n - 1)) π = a m := (Fintype.sum_equiv (MulAut.conj τ).toEquiv _ _ (by simp [cyc_conj])).trans (h m)
  simp only [index, mul_smul, ← smul_sum, sum_smul]
  rw [sum_comm]
  simp only [this, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [inv_smul_smul₀ (by positivity)]

variable (w) in
def char : MvPolynomial ℕ ℝ →ₐ[ℝ] MvPolynomial ι ℝ := aeval fun n => power w X (n + 1)

def content (f : α → ι) : ι →₀ ℕ := ∑ k, .single (f k) 1

theorem coeff_char [DecidableEq ι] (d) : (char w (index c)).coeff d = ∑ f with content f = d, (-1) ^ (∑ k, w (f k)) * ∑ π, c π * sign w f π := by
  have (f : α → ι) : ∏ k, (-1) ^ w (f k) * X (f k) = monomial (content f) ((-1 : ℝ) ^ ∑ k, w (f k)) := by
    simp [content, monomial_sum_index, prod_mul_distrib, prod_pow_eq_pow_sum, X]
  simp only [char, aeval_index, cyc_power, this, coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_zero, ← sum_filter, mul_sum]
  rw [sum_comm]; congr! 2; ring

theorem exists_index_kills {W : ℕ} (g : MvPolynomial ℕ ℝ) (h : ∀ d, W ≤ d.weight w → (char w g).coeff d = 0) :
    ∃ (s : Finset ℕ) (c : ∀ m, Perm (Fin m) → ℝ), (∀ m ∈ s, ∀ f, W ≤ ∑ k, w (f k) → Kills w (c m) f) ∧ g = ∑ m ∈ s, index (c m) := by
  classical
  obtain ⟨s, c, central, rfl⟩ := exists_index g
  refine ⟨s, c, fun m hm _ => kills_of_weight (central m) fun f l => ?_, rfl⟩
  specialize h (content f) (by simpa [content, Finsupp.weight_single] using l)
  simp only [map_sum, coeff_sum, coeff_char] at h
  rw [sum_eq_single_of_mem m hm fun n _ e => sum_eq_zero fun g h => absurd (by simpa [content] using congr($((mem_filter.1 h).2).degree)) e,
    sum_congr rfl (g := fun _ => (-1) ^ (∑ k, w (f k)) * ∑ π, c m π * sign w f π), sum_const] at h
  · simpa using (smul_eq_zero.1 h).resolve_left (card_ne_zero_of_mem (a := f) (by simp))
  intro g e
  obtain ⟨τ, rfl⟩ : ∃ τ : Perm (Fin m), f ∘ τ = g := ⟨_, funext <| ofFiberEquiv_map fun i => Fintype.equivOfCardEq <| by
    simpa [content, Finsupp.single_apply, Fintype.card_subtype] using congr($((mem_filter.1 e).2) i)⟩
  exact congr((-1) ^ $(Equiv.sum_comp τ fun k => w (f k)) * $(Fintype.sum_equiv (MulAut.conj τ).toEquiv _ _ (by simp [central, sign_conj])))

end GaussianVarieties.Young
