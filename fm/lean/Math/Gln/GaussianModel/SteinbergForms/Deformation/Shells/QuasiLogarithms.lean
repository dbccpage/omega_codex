import Gln.GaussianModel.SteinbergForms.Deformation.Shells.SuccessiveMinima
import Gln.GaussianModel.SteinbergForms.Deformation.Shells.Evaluation
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Defs

noncomputable section

namespace SteinbergForms.Deform.Shell

open MvPowerSeries Abelian SteinbergRankThree.Half Filter IsUltrametricDist
open scoped NNReal

variable [Datum] {ι : Type} [Fintype ι] {x : ι → Cl} {B : ℝ≥0}

theorem hasSum_lt {α : Type*} {f : α → Cl} {y} (s : HasSum f y) (p : 0 < B) (h : ∀ i, ‖f i‖₊ < B) : ‖y‖₊ < B :=
  mem_ball_zero_iff.1 ((isClosed_ball 0 B).mem_of_tendsto s (.of_forall fun _ => mem_ball_zero_iff.2 (sum_lt p fun i _ => h i)))

omit [Fintype ι] in
theorem single_pow_injective (b : ι) : Function.Injective fun j : ℕ => Finsupp.single b (ℓ ^ j) :=
  (Finsupp.single_injective b).comp (Nat.pow_right_injective (Fact.out : Nat.Prime ℓ).two_le)

omit [Fintype ι] in
theorem typical_induction {P : (ι →₀ ℕ) → Cl → Prop} {c : ℕ → Cl} {b : ι} (zero : ∀ d, P d 0) (term : ∀ j, P (.single b (ℓ ^ j)) (c j)) (d) :
    P d (coeff d (typical ℓ c b)) := by
  change P d (Function.extend (fun j : ℕ => Finsupp.single b (ℓ ^ j)) c 0 d)
  by_cases h : ∃ j : ℕ, Finsupp.single b (ℓ ^ j) = d
  · obtain ⟨j, rfl⟩ := h; rw [(single_pow_injective b).extend_apply]; exact term j
  · rw [Function.extend_apply' _ _ _ h]; exact zero d

theorem hasSum_typical {c : ℕ → Cl} {b : ι} (a : typical ℓ c b ∈ analytic ι) (l : ‖x‖₊ < 1) : HasSum (fun j => c j * x b ^ ℓ ^ j) (ev (typical ℓ c b) x) := by
  classical
  refine (((single_pow_injective b).hasSum_iff fun d h => ?_).2 (hasSum_ev a l)).congr_fun fun j => ?_
  · exact mul_eq_zero_of_left (Function.extend_apply' c (0 : (ι →₀ ℕ) → Cl) d h) _
  · exact congrArg₂ _ ((single_pow_injective b).extend_apply ..).symm (by simp [Finsupp.single_apply])

def InType (o : Option (Fin 2)) (k : ℤ) : Prop := stair o (k + 1) ≠ stair o k

theorem inType_idx {o k} : InType o (idx k) ↔ InType o k := by
  obtain ⟨j, t, rfl⟩ := exists_index (n := n) m.succ_pos k
  simp only [idx_add_mul, idx_coe, InType, add_right_comm _ _ (1 : ℤ), (isStair o).add_mul, Ne, add_left_inj]

variable (ι) in
structure Formal where
  Pr : Type
  [fintype : Fintype Pr]
  [decEq : DecidableEq Pr]
  kind : Pr → Option (Fin 2)
  lam : Fin 2 → Pr
  kind_eq {p : Pr} {i : Fin 2} : kind p = some i ↔ p = lam i
  pr : ι → Pr
  emb : ι → Fin n
  col : ι → Fin n
  eq_of {b c : ι} : pr b = pr c → emb b = emb c → col b = col c → b = c
  inType (b : ι) : InType (kind (pr b)) (emb b)
  exists_eq {p : Pr} {j : Fin n} (c : Fin n) : InType (kind p) j → ∃ b, pr b = p ∧ emb b = j ∧ col b = c
  θ : ι → ℕ → Cl
  θ_near (b : ι) (i : ℕ) : ‖θ b i - 1‖₊ < 1
  θ_mem : ∃ 𝕜 : Coef, ∀ b i, θ b i ∈ 𝕜

attribute [instance] Formal.fintype Formal.decEq

namespace Formal

variable (S : Formal ι)

abbrev block (b : ι) : Option (Fin 2) := S.kind (S.pr b)

@[simp] theorem kind_lam (i) : S.kind (S.lam i) = some i := S.kind_eq.2 rfl

def coef (p : S.Pr) (j c : Fin n) (b : ι) (i : ℕ) : Cl :=
  if S.pr b = p ∧ idx (S.emb b + i) = j ∧ S.col b = c then S.θ b i * ℓ ^ (stair (S.block b) (S.emb b) - stair (S.block b) (S.emb b + i)) else 0

def L (p : S.Pr) (j c : Fin n) : MvPowerSeries ι Cl := ∑ b, typical ℓ (S.coef p j c b) b

abbrev lg (b : ι) : MvPowerSeries ι Cl := S.L (S.pr b) (S.emb b) (S.col b)

@[simp] theorem nnnorm_θ (b i) : ‖S.θ b i‖₊ = 1 := eq_of_sub_lt (S.θ_near b i) nnnorm_one

theorem coef_le (p j c b i) : ‖S.coef p j c b i‖₊ ≤ ℓ ^ i := by
  have (o) (k : ℤ) : stair o (k + i) ≤ stair o k + i := by
    induction i with
    | zero => simp
    | succ i h => have := (isStair o).step (k + i); rw [Nat.cast_succ, ← add_assoc]; omega
  unfold coef; split_ifs
  · rw [nnnorm_mul, nnnorm_θ, one_mul, nnnorm_zpow, nnnorm_ell, inv_zpow', ← zpow_natCast]
    exact zpow_le_zpow_right₀ one_lt_ell.le (by linarith [this (S.block b) (S.emb b)])
  · simp

theorem typical_mem (p j c b) : typical ℓ (S.coef p j c b) b ∈ analytic ι := by
  obtain ⟨𝕜, h⟩ := S.θ_mem
  refine mem_analytic (𝕜 := 𝕜) (B := 1) (typical_induction (P := fun _ c => c ∈ 𝕜) (by simp) fun i => ?_)
    (typical_induction (P := fun d c => ‖c‖₊ ≤ 1 * (1 + d.degree)) (by simp) fun i => (S.coef_le ..).trans (by simp))
  unfold coef; split_ifs; exacts [mul_mem (h b i) (zpow_mem (natCast_mem ..) _), zero_mem _]

theorem L_mem (p j c) : S.L p j c ∈ analytic ι := sum_mem fun _ _ => S.typical_mem ..

@[simp] theorem constantCoeff_L (p j c) : constantCoeff (S.L p j c) = 0 := by
  rw [L, map_sum]; exact Finset.sum_eq_zero fun b _ => typical_induction (P := fun d c => d = 0 → c = 0) (by simp) (by simp [NeZero.ne ℓ]) 0 rfl

theorem hasSum_L (l : ‖x‖₊ < 1) (p j c) : HasSum (fun i => ∑ b, S.coef p j c b i * x b ^ ℓ ^ i) (ev (S.L p j c) x) := by
  rw [L, ev_sum (fun _ _ => S.typical_mem ..) l]; exact hasSum_sum fun b _ => hasSum_typical (S.typical_mem ..) l

theorem nnnorm_le_of_nnnorm_ev_lg_le (l : ‖x‖₊ < lev 1) (h : ∀ b, ‖ev (S.lg b) x‖₊ ≤ B) : ‖x‖₊ ≤ B := by
  obtain rfl | z := eq_or_ne x 0
  · simp
  have : Nonempty ι := (Function.ne_iff.1 z).nonempty
  obtain ⟨b, -, e : ‖x‖₊ = _⟩ := Finset.exists_mem_eq_sup _ Finset.univ_nonempty (‖x ·‖₊)
  have o := l.trans (lev_lt_one.2 one_pos)
  have p := nnnorm_pos.2 z
  refine (eq_of_sub_lt (hasSum_lt ((S.hasSum_L o ..).sub (hasSum_ite_eq 0 (S.θ b 0 * x b))) p fun i => ?_) (by simp [e])).ge.trans (h b)
  obtain rfl | n := eq_or_ne i 0
  · rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _) fun c _ n => mul_eq_zero_of_left (ite_eq_right fun h => n (S.eq_of h.1 (by simpa using h.2.1) h.2.2)) _]
    simpa [coef]
  rw [ite_eq_right n, sub_zero]; refine sum_lt p fun c _ => ?_
  refine lt_of_le_of_lt ?_ (mul_lt_of_lt_one_left p (pow_lt_one₀ zero_le ((lt_inv_mul_iff₀ ell_pos).1 (l.trans_eq (by rw [lev_one, mul_one]))) n))
  rw [nnnorm_mul, nnnorm_pow, mul_pow, mul_assoc, ← pow_succ]
  exact mul_le_mul' (S.coef_le ..) ((pow_le_pow_left' (nnnorm_le_pi_nnnorm x c) _).trans
    (pow_le_pow_of_le_one zero_le o.le (Nat.lt_pow_self (Fact.out : Nat.Prime ℓ).one_lt)))

theorem expansion (l : ‖x‖₊ < 1) (p c) : ∃ w, Expansion n (dim (S.kind p)) (stair (S.kind p) ·) (seq (S.kind p) fun j => ev (S.L p j c) x) w ∧
    ∀ b, S.pr b = p → S.col b = c → w (stair (S.kind p) (S.emb b)) (S.emb b) = x b := by
  have h := isStair (S.kind p)
  choose v v₁ v₂ v₃ using fun ν => S.exists_eq (p := p) (j := idx (h.inv ν)) c (inType_idx.2 (by have := h.apply_inv ν; unfold InType; omega))
  choose r R r₀ using fun b => exists_roots (x b) 0
  have o (b k) : ‖r b k‖₊ < 1 := by simpa [r₀, (nnnorm_le_pi_nnnorm x b).trans_lt l] using (R b).lt_iff (v := 0) k
  refine ⟨fun ν k => r (v ν) (k - h.inv ν), ⟨fun _ _ => o .., fun ν k => by rw [← R, add_sub_right_comm], fun ν k => ?_, fun {k u} T t le lt => ?_⟩, fun b x y => ?_⟩
  · rw [h.inv_period, add_sub_add_right_eq_sub]; congr 1
    exact S.eq_of (by rw [v₁, v₁]) (by rw [v₂, v₂, h.inv_period, ← idx_add_mul (h.inv ν) 1, mul_one]) (by rw [v₃, v₃])
  swap
  · have e := h.inv_apply (x ▸ S.inType b)
    simp only [e, sub_self, r₀]; congr 1; exact S.eq_of (by rw [v₁, x]) (by rw [v₂, e, idx_coe]) (by rw [v₃, y])
  set X := fun ν : ℤ => ℓ ^ ν * r (v ν) (k - h.inv ν) with hX
  have s (ν) : HasSum (fun i : ℕ => if h.inv ν + i = k then X ν else 0) (if h.inv ν ≤ k then X ν else 0) := by
    split_ifs with a
    · exact (hasSum_ite_eq (k - h.inv ν).toNat (X ν)).congr_fun fun i => if_congr (by omega) rfl rfl
    · exact hasSum_zero.congr_fun fun i => ite_eq_right (by omega)
  rw [← sub_add_sub_cancel _ (∑ ν ∈ T, if h.inv ν ≤ k then X ν else 0)]
  refine add_lt (hasSum_lt (((S.hasSum_L l ..).mul_left _).sub (hasSum_sum fun ν _ => s ν)) lev_pos fun i => ?_) ?_
  swap
  · rw [← Finset.sum_sub_distrib]; refine sum_lt lev_pos fun ν _ => ?_
    split_ifs with a
    · simp [X]
    rw [zero_sub, nnnorm_neg, nnnorm_mul, nnnorm_ell_zpow]
    exact mul_lt_of_lt_of_le_one (lev_lt.2 (t.trans_le (mod_cast (h.mono (not_le.1 a).le).trans (h.apply_inv ν).1.le))) (o ..).le
  have I (j : Fin n) : idx (j + i) = idx k ↔ j = idx (k - i) := by rw [← sub_add_cancel k i, idx_add, idx_add, add_left_inj, idx_coe, add_sub_cancel_right]
  by_cases! a : ∃ ν, h.inv ν + i = k
  swap
  · rw [Finset.sum_eq_zero fun b _ => mul_eq_zero_of_left (ite_eq_right fun x =>
      a _ (eq_sub_iff_add_eq.1 (h.inv_apply (inType_idx.1 (by rw [← (I _).1 x.2.1, ← x.1]; exact S.inType b))))) _]
    simp [a]
  obtain ⟨ν, rfl⟩ := a
  rw [add_sub_cancel_right] at I
  have e (a) : h.inv a = h.inv ν ↔ a = ν := (Function.LeftInverse.injective (g := stair (S.kind p)) fun ν => (h.apply_inv ν).1).eq_iff
  have : ℓ ^ stair (S.kind p) (h.inv ν + i) * (S.coef p (idx (h.inv ν + i)) c (v ν) i * x (v ν) ^ ℓ ^ i) = S.θ (v ν) i * X ν := by
    rw [coef, ite_eq_left ⟨v₁ ν, (I _).2 (v₂ ν), v₃ ν⟩, ← mul_assoc, mul_left_comm, ← zpow_add₀ (NeZero.ne _), mul_assoc, ← r₀, ← (R _).add, block, v₁, v₂]
    simp only [X, add_sub_cancel_left, zero_add]; congr 3
    obtain ⟨j, t, e⟩ := exists_index (n := n) m.succ_pos (h.inv ν)
    have := (h.apply_inv ν).1
    rw [← e, h.add_mul] at this; rw [← e, idx_add_mul, idx_coe, add_right_comm _ _ (i : ℤ), h.add_mul]; linarith
  rw [Finset.sum_eq_single_of_mem (v ν) (Finset.mem_univ _) fun b _ n => mul_eq_zero_of_left (ite_eq_right fun ⟨x, y, z⟩ =>
    n (S.eq_of (by rw [v₁, x]) (by rw [v₂, (I _).1 y]) (by rw [v₃, z]))) _, this]
  simp only [add_left_inj, e, Finset.sum_ite_eq']
  split_ifs with m
  · rw [← sub_one_mul, nnnorm_mul]; exact (mul_le_mul_right (le ν m) _).trans_lt (mul_lt_of_lt_one_left lev_pos (S.θ_near ..))
  · rw [sub_zero, nnnorm_mul, nnnorm_θ, one_mul]; exact lt ν m

theorem eq_zero_of_bounded {a : S.Pr × Fin n × Fin n → Cl} (h : GaussLe 1 B (∑ t, a t • S.L t.1 t.2.1 t.2.2)) (t) : a t = 0 := by
  obtain ⟨p, j, c⟩ := t
  have s := isStair (S.kind p)
  obtain ⟨b, rfl, -, rfl⟩ := S.exists_eq (p := p) (j := idx (s.inv 0)) c (inType_idx.2 (by have := s.apply_inv 0; unfold InType; omega))
  have e (p j c i) : coeff (.single b (ℓ ^ i)) (S.L p j c) = S.coef p j c b i := by
    rw [L, map_sum, Finset.sum_eq_single_of_mem b (Finset.mem_univ _) fun c _ n => ?_]
    · exact (single_pow_injective b).extend_apply ..
    exact typical_induction (P := fun d c => d = .single b (ℓ ^ i) → c = 0) (by simp) (by simp [Finsupp.single_eq_single_iff, n, NeZero.ne ℓ]) _ rfl
  by_contra z
  obtain ⟨u, x⟩ := exists_lev (nnnorm_ne_zero_iff.2 z)
  obtain ⟨v, y⟩ := exists_lev (B := B + 1) (by simp)
  obtain ⟨N, l⟩ := exists_nat_gt (u + stair (S.block b) (S.emb b) - stair (S.block b) j - v)
  obtain ⟨i, k⟩ := Int.le.dest (show (S.emb b : ℤ) ≤ j + n * (N + 1) by have := (S.emb b).2; zify at this ⊢; nlinarith)
  have := (h (.single b (ℓ ^ i))).trans (le_self_add.trans y.le)
  simp only [map_sum, coeff_smul, e, coef, k, idx_add_mul, idx_coe, Fintype.sum_prod_type, ite_and, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, one_pow, mul_one, nnnorm_mul, nnnorm_θ, one_mul, nnnorm_ell_zpow, x, ← lev_add, lev_le, s.add_mul] at this
  push_cast at this; nlinarith [show (1 : ℝ) ≤ dim (S.block b) from mod_cast s.pos, N.cast_nonneg (α := ℝ)]

end Formal

end SteinbergForms.Deform.Shell
