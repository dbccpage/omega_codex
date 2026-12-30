import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.BoundedSeries

noncomputable section
namespace SteinbergForms.Length
open Filter Topology SteinbergRankThree.Half Finset Polynomial
open Fintype (card)
open scoped PowerSeries

variable [SteinbergRankThree.Datum] {l π : Cl} {I ι : Type} [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι] {D B : ℕ} {β : I → Cl}

def Factors (l : Cl) (D B : ℕ) (β : I → Cl) (s : I → ℝ) : Prop := ∃ (𝕜 : Coef) (a : I → ℝ), (∀ i, 0 < a i) ∧ ∀ n : ℕ,
  ∃ U V : Fin B → I → Matrix (Fin n) (Fin n) Cl, (∀ k i, MatrixBound 𝕜 ((s i / a i) ^ n) (U k i) ∧ MatrixBound 𝕜 (a i ^ n) (V k i)) ∧ ∀ p : Cl[X], p.natDegree ≤ D * n →
    ∀ k k', k ≤ k' → ∑ i, U k i * toeplitzMatrix n (ex l (β i) p) * V k' i = if k = k' then toeplitzMatrix n (ex l 0 p) else 0

theorem sum_residues_grid (z : l ≠ 0) (inj : β.Injective) (nz : ∀ i, β i ≠ 0) (e n : ℕ) {p : Cl[X]} (d : p.natDegree < e + card I * (n + 1)) :
    ∑ i, -l⁻¹ ^ n * (ex l (β i) p * (ix l (β i) X ^ (e + 1) * ix l (β i) (∏ j ∈ univ.erase i, (X - C (β j))) ^ (n + 1))).coeff n =
      l⁻¹ ^ e * (ex l 0 p * ix l 0 (∏ j, (X - C (β j))) ^ (n + 1)).coeff e := by
  have := sum_residues (p := p) z (γ := fun o : Option I => o.elim 0 β) (by rintro (_ | i) (_ | j) <;> simp [nz, (nz _).symm, inj.eq_iff]) (·.elim e fun _ => n)
    (by simp; omega)
  have a : univ.erase (none : Option I) = univ.map .some := by ext (_ | _) <;> simp
  have b (i : I) : univ.erase (some i) = (univ.erase i).insertNone := by ext (_ | _) <;> simp
  simp only [Fintype.sum_option, a, b, prod_map, prod_insertNone, Function.Embedding.some_apply, Option.elim, prod_pow, C_0, sub_zero, map_mul, map_pow] at this
  simpa only [neg_mul, sum_neg_distrib] using neg_eq_of_add_eq_zero_left this

def gridRow (l : Cl) (β : I → Cl) (n k : ℕ) (H : Cl[X]) (i : I) : Matrix (Fin (n + 1)) (Fin (n + 1)) Cl := .of fun u w => l ^ u.1 * -l⁻¹ ^ n *
  toeplitzMatrix _ ((ex l (β i) H * ix l (β i) X ^ k * ix l (β i) (∏ j ∈ univ.erase i, (X - C (β j)))) ^ (n + 1) * ix l (β i) X ^ (u.1 + 1)) (.last n) w

def gridCol (l : Cl) (n k : ℕ) (F : Cl[X]) (β : Cl) : Matrix (Fin (n + 1)) (Fin (n + 1)) Cl :=
  .of fun w v => l⁻¹ ^ v.1 * toeplitzMatrix _ ((ex l β X ^ k * ex l β F) ^ (n + 1) * ex l β X ^ v.1) w 0

theorem sum_grid (z : l ≠ 0) (inj : β.Injective) (nz : ∀ i, β i ≠ 0) {n k k' j : ℕ} (e : k' = k + j) {F H p : Cl[X]} (deg : D + k' + F.natDegree + H.natDegree < k + card I)
    (d : p.natDegree ≤ D * (n + 1)) : ∑ i, gridRow l β n k H i * toeplitzMatrix _ (ex l (β i) p) * gridCol l n k' F (β i) =
      toeplitzMatrix _ (ex l 0 p * (.C l * .X) ^ (j * (n + 1)) * (ex l 0 (F * H) * ix l 0 (∏ j, (X - C (β j)))) ^ (n + 1)) := by
  ext u v
  have r := sum_residues_grid z inj nz (u.1 + k * (n + 1)) n (p := p * (X ^ k' * F * H) ^ (n + 1) * X ^ v.1) (by
    refine (natDegree_mul_le_of_le (natDegree_mul_le_of_le d (natDegree_pow_le_of_le _ (natDegree_mul_le_of_le
      (natDegree_mul_le_of_le (natDegree_X_pow_le _) le_rfl) le_rfl))) (natDegree_X_pow_le _)).trans_lt ?_
    linarith [u.1.zero_le, v.2, Nat.mul_le_mul_right (n + 1) (Nat.add_one_le_of_lt deg)])
  generalize ix l 0 (∏ j, (X - C (β j))) = W at r
  rw [show ex l 0 (p * (X ^ k' * F * H) ^ (n + 1) * X ^ v.1) * W ^ (n + 1) = .C (l ^ (v.1 + k * (n + 1))) *
    (ex l 0 p * (.C l * .X) ^ (j * (n + 1)) * (ex l 0 (F * H) * W) ^ (n + 1) * .X ^ v.1 * .X ^ (k * (n + 1))) by
      simp only [map_mul, map_pow, ex_X, map_zero, zero_add, e]; ring, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow, ← toeplitzMatrix_apply] at r
  refine .trans ?_ (congr(l ^ u.1 * l⁻¹ ^ v.1 * $r).trans (by simp only [inv_pow, pow_add l]; field_simp))
  rw [mul_sum, Matrix.sum_apply]; refine sum_congr rfl fun i _ => ?_
  have (G S : Fin (n + 1) → Cl⟦X⟧) : (Matrix.of (fun (u : Fin (n + 1)) w => l ^ u.1 * -l⁻¹ ^ n * toeplitzMatrix _ (G u) (.last n) w) * toeplitzMatrix (n + 1) (ex l (β i) p) *
      Matrix.of fun w (v : Fin (n + 1)) => l⁻¹ ^ v.1 * toeplitzMatrix (n + 1) (S v) w 0) u v = l ^ u.1 * l⁻¹ ^ v.1 * (-l⁻¹ ^ n * toeplitzMatrix _ (G u * ex l (β i) p * S v) (.last n) 0) := by
    simp only [map_mul, Matrix.mul_apply, Matrix.of_apply, mul_sum, sum_mul]; congr! 2; ring
  rw [gridRow, gridCol, this, toeplitzMatrix_apply]; congr 3; simp only [map_mul, map_pow, Fin.val_zero]; ring

theorem factors_of (z : l ≠ 0) (le : ‖l‖ ≤ 1) (size : ∀ i, ‖l‖ ≤ ‖β i‖ ∧ ‖β i‖ ≤ ‖l‖⁻¹) (ap : ∀ i j, i ≠ j → ‖l‖ ≤ ‖β i - β j‖) (F H : Fin B → Cl[X])
    (far : ∀ k, ∀ x ∈ insert 0 (Set.range β), Far l x (F k) ∧ Far l x (H k)) (deg : ∀ k k' : Fin B, D + k' + (F k').natDegree + (H k).natDegree < k + card I)
    {a b s : I → ℝ} {c : ℝ} (pa : ∀ i, 0 < a i) (pc : 0 < c) (ha : ∀ k i, ‖β i‖ ^ k.1 * ‖(F k).eval (β i)‖ ≤ a i)
    (hb : ∀ k i, ‖(H k).eval (β i)‖ * ‖β i‖⁻¹ ^ k.1 * (∏ j ∈ univ.erase i, ‖β i - β j‖)⁻¹ ≤ b i) (hc : ∀ k, (∏ j, ‖β j‖) * ‖(F k * H k).eval 0‖⁻¹ ≤ c)
    (hs : ∀ i, a i * b i * c / ‖l‖ ^ 4 ≤ s i) : Factors l D B β s := by
  have q := norm_pos_iff.2 z
  let W (s : Finset I) := ∏ j ∈ s, (X - C (β j))
  have fW : Far l 0 (W univ) := .prod fun j _ => .sub (by simpa using (size j).1)
  have f₀ (k) : Far l 0 (F k * H k) := (far k 0 (.inl rfl)).1.mul (far k 0 (.inl rfl)).2
  obtain ⟨𝕜, ml, bW, b₀, bi⟩ := ((Coef.eventually_mem l).and (fW.bound.and ((eventually_all.2 fun k => (f₀ k).bound).and (eventually_all.2 fun i =>
    (show Far l (β i) X by simpa using Far.sub (l := l) (β := β i) (x := 0) (by simpa using (size i).1)).bound.and
      ((show Far l (β i) (W (univ.erase i)) from .prod fun j m => .sub (ap i j (ne_of_mem_erase m).symm)).bound.and
        (eventually_all.2 fun k => (far k _ (.inr ⟨i, rfl⟩)).1.bound.and (far k _ (.inr ⟨i, rfl⟩)).2.bound)))))).exists
  simp only [W, eval_prod, norm_prod, eval_sub, eval_X, eval_C, zero_sub, norm_neg] at bW bi
  refine ⟨𝕜, fun i => ‖l‖⁻¹ * (a i * ‖l‖⁻¹) * c, fun i => by have := pa i; positivity, ?_⟩
  rintro (_ | n)
  · exact ⟨0, 0, fun _ _ => ⟨(·.elim0), (·.elim0)⟩, fun _ _ _ _ _ => Subsingleton.elim ..⟩
  refine ⟨fun k => gridRow l β n k (H k), fun k i => gridCol l n k (F k) (β i) * toeplitzMatrix _ ((ex l 0 (W univ) * ix l 0 (F k * H k)) ^ (n + 1)), fun k i => ?_, fun p d k k' o => ?_⟩
  · obtain ⟨bX, bw, bF⟩ := bi i
    have pw {x : ℝ} (p : 0 ≤ x) (h : x ≤ ‖l‖⁻¹) {j} (o : j ≤ n + 1) : x ^ j ≤ ‖l‖⁻¹ ^ (n + 1) := by
      grw [h]; exact pow_le_pow_right₀ ((one_le_inv₀ q).2 le) o
    constructor
    · intro u w; simp only [gridRow, Matrix.of_apply]
      have g := (((bF k).2.1.mul (bX.2.pow k)).mul bw.2).mono (hb k i)
      refine (Below.mul (r := ‖l‖⁻¹ ^ (n + 1)) ⟨mul_mem (pow_mem ml _) (neg_mem (pow_mem (inv_mem ml) _)), ?_⟩
        (((g.pow _).mul ((bX.2.pow _).mono (pw (by positivity) (inv_anti₀ q (size i).1) u.2))).toeplitzMatrix_bounded _ _ _)).mono ?_
      · rw [norm_mul, norm_pow, norm_neg, norm_pow, norm_inv]; grw [pow_le_one₀ q.le le, one_mul]; exact pw (by positivity) le_rfl n.le_succ
      have := (g 0).nonneg; have := pa i
      rw [← mul_pow, ← mul_pow]; gcongr; grw [← hs i]; apply le_of_eq; field_simp
    · dsimp only; rw [mul_pow _ c, mul_pow ‖l‖⁻¹, mul_pow (a i), gridCol]
      exact MatrixBound.mul (fun w v => Below.mul ⟨pow_mem (inv_mem ml) _, by rw [norm_pow, norm_inv]; exact pw (by positivity) le_rfl v.2.le⟩
        ((((((bX.1.pow k).mul (bF k).1.1).mono (ha k i)).pow _).mul ((bX.1.pow v).mono (pw (norm_nonneg _) (size i).2 v.2.le))).toeplitzMatrix_bounded _ _ _))
          ((((bW.1.mul (b₀ k).2).mono (hc k)).pow _).toeplitzMatrix_bounded _)
  obtain ⟨j, ej⟩ := Nat.exists_eq_add_of_le o
  have key := sum_grid z (fun i j e => by_contra fun n => (ap i j n).not_gt (by simpa [e])) (fun i => norm_pos_iff.1 (q.trans_le (size i).1)) ej (deg k k') d
  simp only [← mul_assoc, ← sum_mul, key, ← map_mul]
  split_ifs with e
  · subst e; obtain rfl : j = 0 := by omega
    rw [zero_mul, pow_zero, mul_one, mul_assoc, ← mul_pow, mul_comm (ex l 0 (W _)), mul_mul_mul_comm, expansion_mul_inverse ((f₀ k).ne z), mul_comm (ix _ _ _), expansion_mul_inverse (fW.ne z)]; simp
  ext u v
  rw [toeplitzMatrix_apply, mul_pow]
  exact PowerSeries.X_pow_dvd_iff.1 (((((dvd_mul_left ..).mul_left _).mul_right _).mul_right _).mul_right _) u (u.2.trans_le (Nat.le_mul_of_pos_left _ (by omega)))

def endAt (π : Cl) (α : ι → Cl) (j : Option ι) (x : Cl) : Cl := j.elim (x / π) (α · + π * x)

def endGap : Option ι → Option ι → ℤ
  | some i, some j => if i = j then 1 else 0
  | _, _ => -1

theorem factors_star {α : ι → Cl} (z : l ≠ 0) (le : ‖l‖ ≤ ‖π‖) (le' : ‖π‖ ≤ 1) (unit : ∀ j, ‖α j‖ = 1 ∧ ‖π‖ < 1) (ap : ∀ i j, i ≠ j → ‖α i - α j‖ = 1) (D : ℕ) (c : ι → ℤ) :
    ∃ M₀, ∀ M (x : Fin (M + M₀) → Cl), (∀ i, ‖x i‖ = 1) → (∀ i j, i ≠ j → ‖x i - x j‖ = 1) →
      Factors l D ((card ι + 1) * M) (fun p : Option ι × _ => endAt π α p.1 (x p.2)) fun p => ‖π‖ ^ (∑ j, endGap p.1 (some j) * c j) / ‖l‖ ^ (card ι + 6) := by
  obtain ⟨M₀, big, pos⟩ := ((tendsto_natCast_atTop_atTop (R := ℤ)).eventually ((eventually_gt_atTop (D + card ι + ∑ j, c j)).and
    (eventually_all.2 fun j => eventually_ge_atTop (-c j)))).exists
  choose e he using fun j => Int.eq_ofNat_of_zero_le (neg_le_iff_add_nonneg.1 (pos j))
  replace big : D + card ι + ∑ j, e j < (card ι + 1) * M₀ := by zify; simp [← he, sum_add_distrib]; linarith
  refine ⟨M₀, fun M x ux ax => ?_⟩
  have ql := norm_pos_iff.2 z
  have q := ql.trans_le le
  have ne := norm_pos_iff.1 q
  have one : 1 ≤ ‖π‖⁻¹ := (one_le_inv₀ q).2 le'
  set β := fun p : Option ι × _ => endAt π α p.1 (x p.2)
  have nβ : ∀ p, ‖β p‖ = p.1.elim ‖π‖⁻¹ fun _ => 1
    | (none, a) => by simp [β, endAt, ux]
    | (some j, a) => (ultrametric_norm_add_eq (by simp [ux, unit j])).trans (unit j).1
  have out (j : ι) (a) {y} (u : ‖y‖ = 1) : ‖β (none, a) - y‖ = ‖π‖ ^ (-1 : ℤ) :=
    (ultrametric_norm_sub_eq (by simpa [nβ, u, one_lt_inv₀ q] using (unit j).2)).trans (by simp [nβ])
  have gα : ∀ p j, ‖β p - α j‖ = ‖π‖ ^ endGap p.1 (some j)
    | (none, a), j => out j a (unit j).1
    | (some i, a), j => by
      by_cases n : i = j <;> simp only [β, endAt, endGap, Option.elim, add_sub_right_comm, n]
      · simp [ux]
      · rw [ultrametric_norm_add_eq] <;> simp [ap i j n, ux, unit j]
  have gβ : ∀ p p', p ≠ p' → ‖β p - β p'‖ = ‖π‖ ^ endGap p.1 p'.1
    | (none, a), (none, b), n => by simp [β, endAt, endGap, ← sub_div, ax a b (by grind)]
    | (none, a), (some j, b), _ => out j a (nβ _)
    | (some j, a), (none, b), _ => (norm_sub_rev ..).trans (out j b (nβ _))
    | (some i, a), (some j, b), d => by
      by_cases n : i = j
      · simp [β, endAt, endGap, n, ← mul_sub, ax a b (by grind)]
      · exact (congrArg _ (sub_sub ..).symm).trans ((ultrametric_norm_sub_eq (by simp [gα, endGap, n, ux, unit j])).trans (gα ..))
  clear_value β
  have gap (i j : Option ι) : ‖π‖ ^ endGap i j ∈ Set.Icc ‖π‖ ‖π‖⁻¹ := by
    unfold endGap; split <;> (try split) <;> simp [le', one, le'.trans one]
  have icc (p) : ‖β p‖ ∈ Set.Icc 1 ‖π‖⁻¹ := by rw [nβ]; cases p.1 <;> simp [one]
  have qβ (p) := one_pos.trans_le (icc p).1
  have ph (p) : ∏ j, ‖π‖ ^ endGap p.1 (some j) = ‖π‖ * ‖β p‖ ^ (card ι + 1) := by
    rw [nβ]; cases p.1 <;> simp [endGap, apply_ite (‖π‖ ^ ·), pow_succ', ne]
  let g (e : ι → ℕ) := ∏ j, (X - C (α j)) ^ e j
  have dg (e) : (g e).natDegree ≤ ∑ j, e j := (natDegree_prod_le ..).trans (by simp)
  have ng (e p) : ‖(g e).eval (β p)‖ = ∏ j, (‖π‖ ^ endGap p.1 (some j)) ^ e j := by simp [g, eval_prod, gα]
  let r (k : Fin ((card ι + 1) * M)) := k.1 / (card ι + 1)
  have hr (k) : ∃ s ≤ card ι, ∃ t, k.1 = (card ι + 1) * r k + s ∧ M - r k = t ∧ r k + t = M :=
    ⟨_, Nat.le_of_lt_succ (Nat.mod_lt _ (by omega)), _, (Nat.div_add_mod ..).symm, rfl, Nat.add_sub_cancel' (Nat.div_le_of_le_mul k.2.le)⟩
  clear_value r
  refine factors_of z (le.trans le') (fun p => ⟨(le.trans le').trans (icc p).1, (icc p).2.trans (inv_anti₀ ql le)⟩) (fun p p' n => gβ p p' n ▸ le.trans (gap ..).1)
    (fun k => C (π ^ r k) * ((g fun _ => M - r k) * g e)) (fun k => C (π⁻¹ ^ r k) * g fun _ => r k) (fun k y m => ?_) (fun k k' => ?_)
    (a := fun p => ‖l‖⁻¹ ^ card ι * (‖π‖ * ‖β p‖ ^ (card ι + 1)) ^ M * ‖(g e).eval (β p)‖) (b := fun p => (‖l‖ * (‖β p‖ ^ (card ι + 1)) ^ (M + M₀))⁻¹)
    (c := ‖π‖⁻¹ ^ (M + M₀)) (fun p => by have := qβ p; rw [ng]; positivity) (by positivity) (fun k p => ?_) (fun k p => ?_) (fun k => ?_) fun p => ?_
  · have f (e) : Far l y (g e) := .prod fun j _ => (Far.sub (by
      obtain rfl | ⟨p, rfl⟩ := m
      exacts [by simpa [unit j] using le.trans le', gα p j ▸ le.trans (gap ..).1])).pow _
    exact ⟨(Far.const (by simp [ne])).mul ((f _).mul (f _)), (Far.const (by simp [ne])).mul (f _)⟩
  · obtain ⟨⟨s, -, -, a, -⟩, s', ls, t, a', b, d⟩ := And.intro (hr k) (hr k')
    grw [natDegree_C_mul_le, natDegree_C_mul_le, natDegree_mul_le, dg, dg, dg]
    simp only [sum_const, card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, a, a', b]
    linarith [congr(card ι * $d), (r k).zero_le, s.zero_le, t.zero_le]
  · obtain ⟨s, ls, t, a, b, d⟩ := hr k
    have : ‖β p‖ ^ s ≤ ‖l‖⁻¹ ^ card ι := (pow_le_pow_right₀ (icc p).1 ls).trans (by grw [(icc p).2, ← le])
    rw [b]; grw [← this, ← congrArg ((‖π‖ * ‖β p‖ ^ (card ι + 1)) ^ ·) d]
    simp only [eval_mul, norm_mul, eval_C, norm_pow, a, b]; rw [ng fun _ => t, prod_pow, ph]; apply le_of_eq; ring
  · obtain ⟨s, -, -, a, -⟩ := hr k
    have := qβ p
    have w : ‖l‖ * (‖β p‖ ^ (card ι + 1)) ^ (M + M₀) ≤ ∏ j ∈ univ.erase p, ‖β p - β j‖ := by
      have e : ∏ j : Option ι × Fin (M + M₀), ‖π‖ ^ endGap p.1 j.1 = (‖β p‖ ^ (card ι + 1)) ^ (M + M₀) := by
        simp [Fintype.prod_prod_type_right, ph, show endGap p.1 none = -1 by cases p.1 <;> rfl, ne]
      rw [prod_congr rfl fun j m => gβ p j (ne_of_mem_erase m).symm, ← e, ← mul_prod_erase _ _ (mem_univ p), ← mul_assoc]
      exact mul_le_of_le_one_left (by positivity) (by grw [(gap ..).2, le, mul_inv_le_one])
    grw [← w]; refine mul_le_of_le_one_left (by positivity) ?_
    simp only [eval_mul, norm_mul, eval_C, norm_pow, norm_inv, ng, prod_pow, ph, a, inv_pow, mul_pow, pow_add _ _ s, pow_mul]
    field_simp; exact one_le_pow₀ (icc p).1
  · simp [g, eval_prod, fun j => (unit j).1, ne, nβ, Fintype.prod_prod_type_right]
  have := qβ p
  have eg : ‖(g e).eval (β p)‖ = (‖π‖ * ‖β p‖ ^ (card ι + 1)) ^ M₀ * ‖π‖ ^ ∑ j, endGap p.1 (some j) * c j := by
    rw [ng, ← ph, ← Real.rpow_intCast, Int.cast_sum, Real.rpow_sum_of_pos q, ← prod_pow, ← prod_mul_distrib]
    congr! 1 with j; rw [← zpow_natCast, ← he, zpow_add₀ (by positivity), Real.rpow_intCast, zpow_mul, zpow_natCast]
  grw [pow_le_pow_of_le_one ql.le (le.trans le') (show card ι + 5 ≤ card ι + 6 by omega), eg]
  apply le_of_eq; simp only [inv_pow, mul_pow]; field_simp; ring

end SteinbergForms.Length
