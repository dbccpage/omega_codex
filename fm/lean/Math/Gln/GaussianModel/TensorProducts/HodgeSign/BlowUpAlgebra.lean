import Gln.GaussianModel.AllRanks.HodgeSign.Lines

noncomputable section
namespace GaussianTensorProducts.Sign
open Grand.Sign Pointwise Submodule Finset Filter Topology

section
variable {A B : Type*} [CommRing A] [Algebra ℝ A] {F : Cone A} {S : Set A} {H pt ξ : A} {k : ℕ} [Fintype B] {e Z : B → A} {α δ : B → ℝ} {S' : B → Set A}
  (orth : Pairwise fun a b => e a * e b = 0) (ex : ∀ b, Exceptional (S' b) k pt (δ b) (e b) (Z b)) (sub : ∀ b, S ⊆ S' b) (mem : H ∈ S)
include orth ex sub mem

theorem piece_blow (P : Piece F (2 * k + 2) (span ℝ S) H pt) {h : ℝ} (ph : 0 < h) (eh : H ^ (2 * k + 2) = h • pt) (small : ∑ b, δ b ≤ h)
    (free : ∀ t : Finset B, 2 • H - ∑ b ∈ t, e b ∈ F) : Piece F (2 * k + 2) (span ℝ (S ∪ Set.range e)) ((room k : ℝ) • H - ∑ b, e b) pt := by
  classical
  have rest : (room k : ℝ) • H - 3 • H ∈ F := by convert nsmul_mem P.free ((2 * k + 2) * 4 ^ (2 * k + 1)) using 1; unfold room; module
  have big : (room k : ℝ) • H - ∑ b, e b - H ∈ F := by convert add_mem rest (free univ) using 1; module
  have old : span ℝ S ≤ span ℝ (S ∪ Set.range e) := span_mono Set.subset_union_left
  have new (b) : e b ∈ span ℝ (S ∪ Set.range e) := subset_span (.inr ⟨b, rfl⟩)
  refine ⟨sub_mem (smul_mem _ _ (old P.mem)) (sum_mem fun b _ => new b), by simpa using add_mem big P.free, ?_, fun v => kills_span ?_, ?_, ?_⟩
  · rw [span_pow, span_le]
    intro w mw
    obtain m | rfl | ⟨b, v, m, rfl⟩ := monomial_cases orth _ w mw
    exacts [P.top (span_pow (R := ℝ) S _ ▸ subset_span m), zero_mem _, ((ex b).bound v (Set.pow_subset_pow_left (Set.insert_subset_insert (sub b)) m)).mem_span]
  · rintro v (m | ⟨b, rfl⟩)
    · exact P.above v (subset_span m)
    · simpa [eh, ph.ne', mul_comm pt] using kills_of_le (j := 2 * k + 2) (ex b).kills (by omega) _ (Set.pow_mem_pow (sub b mem))
  · refine span_le.2 ?_
    rintro v (m | ⟨b, rfl⟩)
    · exact span_mono (Set.inter_subset_inter old (Cone.below_mono big)) (P.ample (subset_span m))
    · refine subset_span ⟨new b, 2, ?_, by convert add_mem (nsmul_mem big 2) (free {b}) using 1; rw [sum_singleton]; module⟩
      convert add_mem (add_mem big rest) (add_mem (nsmul_mem P.free 2) (free (univ.erase b))) using 1
      rw [sum_erase_eq_sub (mem_univ b)]
      module
  · have one : (1 : ℝ) ≤ room k := by simp [room, -Nat.cast_add]
    obtain ⟨r, l, q⟩ := (Within.sum (s := univ) fun b => (ex b).volume (sub b mem) one).exists_smul
    rw [← sub_sum_pow orth, sub_eq_iff_eq_add, smul_pow, eh, smul_smul, ← add_smul] at q
    refine ⟨_, ?_, q⟩
    have : |r| < room k ^ (2 * k + 2) * h := calc
      _ ≤ (2 * k + 2) * (4 * room k) ^ (2 * k + 1) * h := by rw [← mul_sum] at l; grw [l, small]
      _ < _ := by
        rw [mul_pow, ← mul_assoc, pow_succ' _ (2 * k + 1)]
        gcongr
        simp [room]
    linarith [neg_abs_le r]

theorem exists_correction (le : ∀ b, S' b ⊆ span ℝ S) (m : ξ ∈ span ℝ S ^ (k + 1)) (eq : H * ξ = ∑ b, α b • Z b) : ∃ ξ' ∈ span ℝ (S ∪ Set.range e) ^ (k + 1),
    ((room k : ℝ) • H - ∑ b, e b) * ξ' = 0 ∧ Within {pt} (cost k * ∑ b, α b ^ 2 * δ b) (ξ' ^ 2 - ξ ^ 2) := by
  choose w bd q using fun b => (ex b).exists_quotient (sub b mem) (room k).cast_nonneg
  have z (b) : e b * ξ = 0 := kills_span (ex b).kills (span_mono (Set.pow_subset_pow_left (sub b)) (span_pow (R := ℝ) S _ ▸ m))
  have z' (v : B → A) : (∑ b, e b * v b) * ξ = 0 := by simp [sum_mul, mul_right_comm _ _ ξ, z]
  let v (b) := (room k * α b) • w b
  refine ⟨ξ - ∑ b, e b * v b, sub_mem (pow_le_pow_left' (span_mono (R := ℝ) Set.subset_union_left) _ m) (sum_mem fun b _ => ?_), ?_, ?_⟩
  · rw [_root_.pow_succ']
    refine mul_mem_mul (subset_span (.inr ⟨b, rfl⟩)) (smul_mem _ _ (pow_le_pow_left' (a := span ℝ (insert (e b) (S' b))) (span_le.2 ?_) k ?_))
    exacts [Set.insert_subset (subset_span (.inr ⟨b, rfl⟩)) ((le b).trans (span_mono Set.subset_union_left)), by simpa only [span_pow] using (bd b).mem_span]
  · have : ((room k : ℝ) • H - ∑ b, e b) * ∑ b, e b * v b = (room k : ℝ) • H * ξ := by
      rw [smul_mul_assoc, eq, mul_sum, smul_sum]
      refine sum_congr rfl fun b _ => ?_
      have s : e b * ∑ a, e a = e b * e b := by simpa using mul_sum_orth orth 1 b
      simp only [v, mul_smul_comm, smul_smul, ← q]
      congr 1
      linear_combination -w b * s
    have y : (∑ b, e b) * ξ = 0 := by simpa using z' 1
    linear_combination -this - y
  · have : (∑ b, e b * v b) * ∑ b, e b * v b = ∑ b, e b * (v b * v b * e b) := by
      rw [sum_mul]
      exact sum_congr rfl fun b _ => by linear_combination v b * mul_sum_orth orth v b
    rw [show (ξ - ∑ b, e b * v b) ^ 2 - ξ ^ 2 = ∑ b, e b * (v b * v b * e b) by linear_combination this - 2 * z' v, mul_sum]
    refine .sum fun b => ?_
    have u := (((bd b).smul (room k * α b)).mul ((bd b).smul (room k * α b))).mul (.of_mem (Set.mem_insert (e b) (S' b)))
    rw [← pow_add, ← two_mul, ← _root_.pow_succ] at u
    refine ((ex b).within u).mono (le_of_eq ?_)
    rw [← sq, mul_pow, sq_abs, cost]
    ring

end

variable {A A₀ : Type*} [CommRing A] [Algebra ℝ A] [CommRing A₀] [Algebra ℝ A₀] {S : Set A} {y z pt : A} {k : ℕ} {J : Type} [Fintype J]

structure Problem (num : A₀ →ₗ[ℝ] ℝ) (k : ℕ) (J : Type) [Fintype J] where
  S : Set A₀
  S' : J → Set A₀
  sub (j) : S ⊆ S' j
  sub_span (j) : S' j ⊆ span ℝ S
  H : A₀
  x : A₀
  α : J → ℝ
  δ : J → ℝ
  L : J → Fin (k + 2) → A₀
  zero_mem : 0 ∈ S
  mem : H ∈ S
  factor_mem (j i) : L j i ∈ S' j
  mem_span : x ∈ span ℝ S ^ (k + 1)
  eq : H * x = ∑ j, α j • ∏ i, L j i
  degree (j) : ∀ m ∈ S' j ^ k, |num ((∏ i, L j i) * m)| ≤ δ j
  le (j) : δ j ≤ num (H ^ (2 * k + 2))
  pos : 0 < num (H ^ (2 * k + 2))

variable {num : A₀ →ₗ[ℝ] ℝ}

theorem Problem.mem_pow (P : Problem num k J) {j n m} (h : m ∈ P.S' j ^ n) : m ∈ span ℝ P.S ^ n :=
  pow_le_pow_left' (span_le.2 (P.sub_span j)) n (span_pow (R := ℝ) (P.S' j) n ▸ subset_span h)

theorem kills_map {T : Set A₀} {f : A₀ →ₐ[ℝ] A} {w} (h : ∀ m ∈ T, z * f m = 0) (m : w ∈ span ℝ T) : z * f w = 0 :=
  kills_span (Set.forall_mem_image.2 h) (apply_mem_span_image_of_mem_span f.toLinearMap m)

theorem widen_mono {T} (h : S ⊆ T) : widen S y ⊆ widen T y := fun _ ⟨v, m, e⟩ => ⟨v, h m, e⟩

structure Copy (P : Problem num k J) (F : Cone A) (f : A₀ →ₐ[ℝ] A) (pt : A) (y : Bool → A) (e : Bool × J → A) : Prop where
  top : ∀ m ∈ P.S ^ (2 * k + 2), f m = num m • pt
  above : ∀ v ∈ P.S, pt * f v = 0
  free : ∀ v ∈ P.S, f P.H + f v ∈ F ∧ f P.H - f v ∈ F
  line (s) : y s ∈ F
  sq (s) : y s ^ 2 = 0
  orth : Pairwise fun a b => e a * e b = 0
  apart (b) : e b * y b.1 = 0
  kills (b) : ∀ m ∈ P.S ^ (k + 1), e b * f m = 0
  rel (b) : e b * ∏ i, (f (P.L b.2 i) - e b) = y b.1 * f (∏ i, P.L b.2 i)
  room (s) (t : Finset J) : f P.H + ∑ j ∈ t, (y s - e (s, j)) ∈ F

namespace Copy
variable {P : Problem num k J} {F : Cone A} {f : A₀ →ₐ[ℝ] A} {y : Bool → A} {e : Bool × J → A} (c : Copy P F f pt y e)
include c

theorem top_span {m} (h : m ∈ span ℝ P.S ^ (2 * k + 2)) : f m = num m • pt :=
  LinearMap.eqOn_span (f := f.toLinearMap) (g := num.smulRight pt) c.top (span_pow (R := ℝ) P.S _ ▸ h)

theorem piece : Piece F (2 * k + 2) (span ℝ (f '' P.S)) (f P.H) pt where
  mem := subset_span ⟨_, P.mem, rfl⟩
  free := by simpa using c.free 0 P.zero_mem
  top := by
    rw [span_pow, ← Set.image_pow, span_le]
    exact Set.forall_mem_image.2 fun m h => mem_span_singleton.2 ⟨_, (c.top m h).symm⟩
  above _ := kills_span (Set.forall_mem_image.2 c.above)
  ample := span_mono (Set.forall_mem_image.2 fun v m => ⟨subset_span ⟨v, m, rfl⟩, 1, by simpa using c.free v m⟩)
  pos := ⟨_, P.pos, by simpa using c.top _ (Set.pow_mem_pow P.mem)⟩

theorem exceptional {N : ℝ} (p : 0 < N) (s t : Bool) (j : J) : Exceptional (widen (widen (f '' P.S' j) (N • y t)) (N • y s)) (k + 1)
    (pt * N • y t * N • y s) (N⁻¹ * ((k + 1) * P.δ j)) (e (s, j)) (N⁻¹ • (N • y s * f (∏ i, P.L j i))) := by
  have top {m} (h : m ∈ P.S' j ^ k) := c.top_span (m := (∏ i, P.L j i) * m)
    (P.mem_pow (j := j) (by convert mul_mem_pow (prod_mem_pow (P.factor_mem j)) h using 2; ring))
  refine .of_lines (L := fun i => f (P.L j i)) (by simp [smul_pow, c.sq]) (by simp [smul_pow, c.sq])
    ((abs_nonneg _).trans (P.degree j _ (Set.pow_mem_pow (P.sub j P.mem)))) (by positivity) (fun i => ⟨_, P.factor_mem j i, rfl⟩)
    (by rw [c.rel (s, j), smul_mul_assoc, inv_smul_smul₀ p.ne']) (by simp [c.apart (s, j)]) ?_ ?_ ?_ <;>
    rw [← Set.image_pow, Set.forall_mem_image]
  · exact fun m h => kills_map (c.kills _) (span_pow (R := ℝ) P.S _ ▸ P.mem_pow h)
  · rw [_root_.pow_succ]
    rintro _ ⟨m, h, v, n, rfl⟩
    rw [← map_mul, ← mul_assoc, map_mul, top h, smul_mul_assoc, kills_map c.above (P.sub_span j n), smul_zero]
  · intro m h
    rw [← map_mul, top h]
    exact .of_smul (P.degree j m h)

theorem hasSeed {N : ℕ} (card : Fintype.card J < N) {w z : A} (w2 : w ^ 2 = 0) (free : w ∈ F) (z2 : z ^ 2 = 0) (real : ∀ t ≥ (0 : ℝ), t • z ∈ F)
    (bad : (-1) ^ (k + 1) * num (P.x ^ 2) < -(cost (k + 1) * (k + 1)) * (N * ∑ j, P.α j ^ 2 * P.δ j)) :
    ∃ s ≠ (0 : ℝ), ∀ᶠ ρ in 𝓝[>] 0, ∃ ξ, HasSeed F ρ ξ ∧ ξ ^ 2 = s • (pt * y false * y true * w * z) := by
  classical
  have pN : (0 : ℝ) < N := mod_cast card.pos
  have sq (s) : ((N : ℝ) • y s) ^ 2 = 0 := by simp [smul_pow, c.sq]
  have fr (s) : (N : ℝ) • y s ∈ F := by rw [Nat.cast_smul_eq_nsmul]; exact nsmul_mem (c.line s) N
  have P₁ := c.piece.line (fr false) (sq _)
  have P₂ := P₁.line (fr true) (sq _)
  have vol := P₁.line_pow (sq true) (c.piece.line_pow (sq false) ((map_pow ..).symm.trans (c.top _ (Set.pow_mem_pow P.mem))))
  have mξ : f P.x * ((N : ℝ) • y true - (N : ℝ) • y false) ∈ ((span ℝ (f '' P.S) ⊔ ℝ ∙ (N : ℝ) • y false) ⊔ ℝ ∙ (N : ℝ) • y true) ^ (k + 1 + 1) := by
    rw [_root_.pow_succ]
    refine mul_mem_mul (pow_le_pow_left' (le_sup_of_le_left (le_sup_left (a := span ℝ (f '' P.S)))) _ ?_)
      (sub_mem (mem_sup_right (mem_span_singleton_self _)) (mem_sup_left (mem_sup_right (mem_span_singleton_self _))))
    rw [span_pow, ← Set.image_pow]
    exact apply_mem_span_image_of_mem_span f.toLinearMap (span_pow (R := ℝ) P.S _ ▸ P.mem_span)
  have zero : 0 ∈ f '' P.S := ⟨0, P.zero_mem, map_zero f⟩
  rw [← span_widen zero, ← span_widen (subset_widen zero)] at P₂ mξ
  have mem := add_mem_widen (y := (N : ℝ) • y true) (add_mem_widen (y := (N : ℝ) • y false) (Set.mem_image_of_mem f P.mem))
  have ex : ∀ b : Bool × J, Exceptional (widen (widen (f '' P.S' b.2) ((N : ℝ) • y false)) ((N : ℝ) • y true)) (k + 1)
      (pt * (N : ℝ) • y false * (N : ℝ) • y true) ((N : ℝ)⁻¹ * ((k + 1) * P.δ b.2)) (e b) ((N : ℝ)⁻¹ • ((N : ℝ) • y b.1 * f (∏ i, P.L b.2 i))) := by
    rintro ⟨_ | _, j⟩
    · rw [widen_comm, mul_right_comm]
      exact c.exceptional pN ..
    · exact c.exceptional pN ..
  have sub (b : Bool × J) := widen_mono (y := (N : ℝ) • y true) (widen_mono (y := (N : ℝ) • y false) (Set.image_mono (f := f) (P.sub b.2)))
  have P₃ := piece_blow (k := k + 1) c.orth ex sub mem P₂ (by have := P.pos; positivity) vol (by
    have := P.pos
    calc _ ≤ ∑ _ : Bool × J, (N : ℝ)⁻¹ * ((k + 1) * num (P.H ^ (2 * k + 2))) := by gcongr; exact P.le _
      _ ≤ 2 * N * ((N : ℝ)⁻¹ * ((k + 1) * num (P.H ^ (2 * k + 2)))) := by rw [sum_const, nsmul_eq_mul]; gcongr; simpa using card.le
      _ ≤ _ := by rw [mul_assoc, mul_inv_cancel_left₀ pN.ne']; gcongr <;> norm_cast <;> omega) fun t => by
    have part (s) : f P.H + (2 * N) • y s - ∑ j with (s, j) ∈ t, e (s, j) ∈ F := by
      obtain ⟨n, q⟩ := Nat.exists_eq_add_of_le (show #{j | (s, j) ∈ t} ≤ 2 * N from (card_le_univ _).trans (by omega))
      convert add_mem (c.room s {j | (s, j) ∈ t}) (nsmul_mem (c.line s) n) using 1
      rw [q, sum_sub_distrib, sum_const]
      module
    convert add_mem (part true) (part false) using 1
    rw [sum_finset_product t univ (fun s => {j | (s, j) ∈ t}) (by simp), Fintype.sum_bool]
    module
  obtain ⟨ξ, m, prim, near⟩ := exists_correction (α := fun b => (if b.1 then N else -N : ℝ) * P.α b.2) c.orth ex sub mem (fun b => by
    have zero' := Set.image_mono (P.sub b.2) zero
    rw [← span_le, span_widen (subset_widen zero), span_widen zero, span_widen (subset_widen zero'), span_widen zero']
    exact sup_le_sup_right (sup_le_sup_right (span_le.2 (Set.image_subset_iff.2 fun _ m =>
      apply_mem_span_image_of_mem_span f.toLinearMap (P.sub_span _ m))) _) _) mξ (by
    trans f (P.H * P.x) * ((N : ℝ) • y true - (N : ℝ) • y false)
    · rw [map_mul]
      linear_combination f P.x * (sq true - sq false)
    · rw [P.eq, map_sum, sum_mul, Fintype.sum_prod_type_right]
      refine sum_congr rfl fun j _ => ?_
      simp only [Fintype.sum_bool, map_smul, smul_mul_assoc, inv_smul_smul₀ pN.ne', mul_sub, mul_smul_comm, mul_comm (y _), reduceIte, Bool.false_eq_true]
      module)
  obtain ⟨r, l, q⟩ := near.exists_smul
  replace l : |r| ≤ 2 * (cost (k + 1) * (k + 1) * (N * ∑ j, P.α j ^ 2 * P.δ j)) := l.trans_eq (by
    simp only [Fintype.sum_prod_type_right, Fintype.sum_bool, reduceIte, Bool.false_eq_true, mul_sum]
    exact sum_congr rfl fun j _ => by field_simp; ring)
  have neg : (-1) ^ (k + 1 + 1) * (r - 2 * num (P.x ^ 2)) < 0 := by
    rw [_root_.pow_succ]
    obtain e | e := neg_one_pow_eq_or ℝ (k + 1) <;> rw [e] at bad ⊢ <;> linarith [abs_le.1 l]
  have x2 := c.top_span (m := P.x ^ 2) (by convert mul_mem_mul P.mem_span P.mem_span using 1 <;> ring)
  refine ⟨-2 * (r - 2 * num (P.x ^ 2)) * (N * N), by simpa [card.pos.ne'] using right_ne_zero_of_mul neg.ne, ?_⟩
  simpa only [mul_smul_comm, smul_mul_assoc, smul_smul] using Piece.hasSeed_even (k := k + 1 + 1) P₃ m prim (by
    rw [sub_smul, ← q, mul_smul, ← smul_mul_assoc (num _), ← smul_mul_assoc (num _), ← x2, two_smul, map_pow]
    linear_combination f P.x ^ 2 * (sq true + sq false)) neg w2 free z2 real

end Copy
end GaussianTensorProducts.Sign
