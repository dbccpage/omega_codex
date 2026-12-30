import Gln.GaussianModel.Ramanujan.Labels.Digits.ReadDigits
import Mathlib.GroupTheory.Perm.ViaEmbedding

noncomputable section

namespace RamanujanBound.Labels.Digits
open Entropy Finset Real Matrix Equiv

variable {F ι G : Type} [NormedField F] [Fintype ι] [DecidableEq ι] [Group G] {b s n r h M K : ℕ} (B : Base F b) {a : Matrix ι ι ℚ}

def Moves (s : ℕ) (a : Matrix ι ι ℚ) (σ : Perm (ι → Fin M)) : Prop :=
  ∃ A : Matrix ι ι ℤ, (∀ i j, A i j = s * a i j) ∧ ∀ x : ι → Fin M, (∀ i, (x i).1 + 1 ≠ M) → ∀ j, (M - 1 : ℤ) ∣ s * (σ x j).1 - ∑ i, (x i).1 * A i j

def Clears (s : ℕ) (a : Matrix ι ι ℚ) : Prop := ∃ A : Matrix ι ι ℤ, ∀ i j, A i j = s * a i j

theorem exists_act (ρ : G →* Matrix ι ι ℚ) {S : Finset G} (int : ∀ g ∈ S, Clears s (ρ g) ∧ Clears s (ρ g⁻¹)) (dvd : s ∣ M) (two : 2 ≤ M) :
    ∃ act : G → Perm (ι → Fin M), (∀ g ∈ S, ∀ h ∈ S, g * h ∈ S → act (g * h) = act g * act h) ∧
      ∀ g ∈ S, Moves s (ρ g⁻¹) (act g) ∧ Moves s (ρ g) (act g)⁻¹ := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have : NeZero m := ⟨by omega⟩
  obtain ⟨t, st⟩ : ∃ t : ZMod m, s * t = 1 := dvd.elim fun t e => ⟨t, by rw [← Nat.cast_mul, ← e]; simp⟩
  choose! A hA using fun g (h : Clears s (ρ g)) => h
  let R (g) : Matrix ι ι (ZMod m) := .of fun i j => t * A g i j
  have mul {g h} (p : Clears s (ρ g)) (q : Clears s (ρ h)) (r : Clears s (ρ (g * h))) : R g * R h = R (g * h) := by
    ext i j
    have : ∑ k, A g i k * A h k j = s * A (g * h) i j := by
      apply Int.cast_injective (α := ℚ); push_cast
      simp only [hA _ p, hA _ q, hA _ r, map_mul, Matrix.mul_apply, Finset.mul_sum]; exact sum_congr rfl fun _ _ => by ring
    have := congrArg (Int.cast (R := ZMod m)) this
    push_cast at this
    simp only [Matrix.mul_apply, R, of_apply, mul_mul_mul_comm t, ← Finset.mul_sum, this]; linear_combination t * A (g * h) i j * st
  have c : Clears s (ρ 1) := ⟨s, fun i j => by simp [Matrix.natCast_apply, Matrix.one_apply]⟩
  have one : R 1 = 1 := by
    ext i j
    have : A 1 i j = if i = j then (s : ℤ) else 0 := Int.cast_injective (α := ℚ) (by simp [hA _ c, Matrix.one_apply])
    simp [R, this, Matrix.one_apply, mul_comm t, st]
  have (g) (h : g ∈ S) : ∃ σ : Perm (ι → ZMod m), (∀ x, σ x = x ᵥ* R g⁻¹) ∧ ∀ x, σ⁻¹ x = x ᵥ* R g :=
    ⟨⟨(· ᵥ* R g⁻¹), (· ᵥ* R g), fun x => by simp [mul (int g h).2 (int g h).1 (by rwa [inv_mul_cancel]), one],
      fun x => by simp [mul (int g h).1 (int g h).2 (by rwa [mul_inv_cancel]), one]⟩, fun _ => rfl, fun _ => rfl⟩
  choose! σ fwd bwd using this
  let e : (ι → ZMod m) ↪ ι → Fin (m + 1) := .piCongrRight fun _ => ⟨fun x => ⟨x.val, Nat.lt_succ_of_lt x.val_lt⟩, fun _ _ h => ZMod.val_injective m (Fin.mk.inj h)⟩
  have he (x i) : (e x i).1 = (x i).val := rfl
  have moves {g} {σ : Perm _} (p : Clears s (ρ g)) (h : ∀ x, σ x = x ᵥ* R g) : Moves s (ρ g) (Perm.viaEmbeddingHom e σ) := by
    refine ⟨A g, hA g p, fun x ne j => ?_⟩
    obtain ⟨y, rfl⟩ : ∃ y, e y = x := ⟨fun i => (x i).1, funext fun i => Fin.ext (ZMod.val_cast_of_lt (by have := ne i; omega))⟩
    rw [Nat.cast_succ, add_sub_cancel_right, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Perm.viaEmbeddingHom_apply, Perm.viaEmbedding_apply]
    simp [he, h, vecMul, dotProduct, R, mul_left_comm _ t, ← Finset.mul_sum]; linear_combination (∑ i, y i * A g i j) * st
  refine ⟨fun g => Perm.viaEmbeddingHom e (σ g), fun g p h q r => ?_, fun g p =>
    ⟨moves (int g p).2 (fwd g p), by rw [← map_inv]; exact moves (int g p).1 (bwd g p)⟩⟩
  rw [← map_mul]; refine congrArg _ (Equiv.ext fun x => ?_)
  simp [fwd, p, q, r, mul (int h q).2 (int g p).2 (_root_.mul_inv_rev g h ▸ (int _ r).2)]

def ends (s k r x : ℕ) : ℕ × ℕ := (x % s ^ r, x / s ^ (k - r))

omit [DecidableEq ι] in
theorem Moves.same {k t : ℕ} {σ : Perm (ι → Fin (s ^ k))} (m : Moves s a σ) (pos : 0 < s) (hh : 0 < h) (hk : k = r + h + t) (bound : ∀ i j, |a i j| ≤ K)
    {x y : ι → Fin (s ^ k)} (hx : ∀ i, (x i).1 + 1 ≠ s ^ k) (hy : ∀ i, (y i).1 + 1 ≠ s ^ k) (e : ∀ i, ends s k (r + h) (x i) = ends s k (r + h) (y i))
    (j) (far : ¬Near (s ^ h * s ^ t) ((Fintype.card ι * K + 2) * s ^ t) (σ x j).1) :
    ends s k r (σ x j) = ends s k r (σ y j) ∧ ((σ y j).1 - (σ x j).1 : ℚ) = ∑ i, ((y i).1 - (x i).1) * a i j := by
  obtain ⟨A, hA, m⟩ := m
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_one.2 hh
  simp only [ends, Prod.ext_iff, show k - (r + (h + 1)) = t by omega, show k - r = h + 1 + t by omega] at e ⊢
  choose z hz using fun i => Nat.ModEq.dvd (e i).1
  obtain ⟨δ, dvd, sum⟩ : ∃ δ : ℤ, (s : ℤ) ^ r ∣ δ ∧ s * δ = ∑ i, ((y i).1 - (x i).1) * A i j :=
    ⟨s ^ r * ∑ i, s ^ h * z i * A i j, by simp, by simp only [hz, Finset.mul_sum]; exact sum_congr rfl fun _ _ => by push_cast; ring⟩
  have val : (δ : ℚ) = ∑ i, ((y i).1 - (x i).1) * a i j := mul_left_cancel₀ (a := (s : ℚ)) (by positivity) <| by
    simpa [hA, Finset.mul_sum, mul_left_comm] using congrArg (Int.cast (R := ℚ)) sum
  have p : (0 : ℤ) < s ^ t := by positivity
  have small : |δ| ≤ Fintype.card ι * (s ^ t * K) := by
    have l (i) : |((y i).1 - (x i).1 : ℤ)| ≤ (s ^ t : ℕ) := by
      have a := Nat.div_add_mod (x i) (s ^ t); have b := Nat.div_add_mod (y i) (s ^ t)
      have := Nat.mod_lt (x i) (pow_pos pos t); have := Nat.mod_lt (y i) (pow_pos pos t)
      rw [(e i).2] at a; have := Nat.zero_le ((x i).1 % s ^ t); have := Nat.zero_le ((y i).1 % s ^ t)
      exact abs_le.2 (by omega)
    have : |(δ : ℚ)| ≤ ∑ _i : ι, (s : ℚ) ^ t * K := by
      grw [val, abs_sum_le_sum_abs]; simp only [abs_mul]; gcongr with i
      exacts [by exact_mod_cast l i, bound i j]
    simp at this; exact_mod_cast this
  rw [abs_le] at small
  have div (c : ℤ) (l : -1 ≤ c ∧ c ≤ 1 := by omega) :=
    div_of_not_near (z := (σ x j).1 + δ + c) (by positivity) far (abs_le.2 (by push_cast; constructor <;> linarith))
  have q : (0 : ℤ) < (s ^ (h + 1) * s ^ t : ℕ) := by positivity
  have lo : 0 ≤ (σ x j).1 + δ + -1 := (Int.ediv_nonneg_iff_of_pos q).1 (by rw [div (-1) (by omega)]; positivity)
  have hi : (σ x j).1 + δ + 1 < (s ^ k : ℕ) := by
    have : ((s ^ k : ℕ) : ℤ) = s ^ r * (s ^ (h + 1) * s ^ t : ℕ) := by rw [hk]; push_cast; ring
    rw [this, ← Int.ediv_lt_iff_lt_mul q, div 1 (by omega), Int.ediv_lt_iff_lt_mul q, ← this]; exact_mod_cast (σ x j).2
  have co : IsCoprime ((s ^ k : ℕ) - 1 : ℤ) s := ⟨-1, s ^ (r + h + t), by rw [hk]; push_cast; ring⟩
  have eq : (σ y j).1 - ((σ x j).1 + δ) = 0 := Int.eq_zero_of_abs_lt_dvd (co.dvd_of_dvd_mul_left (((m y hy j).sub (m x hx j)).trans
    (dvd_of_eq (by simp only [sub_mul, sum_sub_distrib] at sum; linarith)))) (abs_lt.2 (by omega))
  rw [sub_eq_zero] at eq
  refine ⟨⟨Nat.modEq_of_dvd (by simpa [eq]), ?_⟩, by rw [← val]; exact_mod_cast sub_eq_iff_eq_add'.2 eq⟩
  have := div 0 (by omega)
  rw [add_zero, ← eq, ← pow_add] at this; exact_mod_cast this.symm

def Base.chain (s n : ℕ) (u : ι → F) (r : ℕ) : Var (Box ι (s ^ (2 * n))) :=
  .of (fun x i => ends s (2 * n) r (x.2 i)) ⊔ .of fun x => B.cut (n + r) (B.zeta u x)

omit [DecidableEq ι] in
theorem Base.chain_mono (u : ι → F) : Monotone (B.chain s n u) := fun r r' l => by
  refine sup_le_sup (Var.of_le_of.2 fun x y h => funext fun i => ?_) (Var.of_le_of.2 fun x y h => B.of_le (by omega) h)
  obtain ⟨a, c⟩ := Prod.mk.inj (congrFun h i)
  obtain ⟨d, e⟩ := pow_dvd_pow s (Nat.sub_le_sub_left l (2 * n))
  exact Prod.ext (Nat.ModEq.of_dvd (pow_dvd_pow s l) a) (by simp only [ends, e, ← Nat.div_div_eq_div_mul, c])

omit [DecidableEq ι] in
theorem Base.chain_zero (u : ι → F) : B.chain s n u 0 = .of fun x => B.cut n (B.zeta u x) := by
  simp [chain, ends, Nat.mod_one, Nat.div_eq_of_lt]

theorem Base.chain_short (pos : 0 < s) (u : ι → F) (r : ℕ) :
    extra (B.chain s n u r) (B.chain s n u 0) ≤ r * (2 * Fintype.card ι * logb 2 s + logb 2 b) + logb 2 8 := by
  have := B.pos
  have a := ent_le_of_mem (k := fun (x : Box ι (s ^ (2 * n))) i => ends s (2 * n) r (x.2 i))
    (s := Fintype.piFinset fun _ => range (s ^ r) ×ˢ range (s ^ r)) fun x => Fintype.mem_piFinset.2 fun i => mem_product.2
      ⟨mem_range.2 (Nat.mod_lt _ (by positivity)), mem_range.2 (Nat.div_lt_of_lt_mul ((x.2 i).2.trans_le (by
        rw [← pow_add]; exact Nat.pow_le_pow_right pos (by omega))))⟩
  have c := B.extra_le (f := B.zeta u) (Q := B.chain s n u 0) (j := n + r) (ρ := 2 * b ^ r) (by linarith [one_le_pow₀ (n := r) B.one_le])
    fun x y h => by rw [chain_zero, Var.val_of] at h; exact (B.norm_le h).trans_eq (by field_simp; ring)
  refine (extra_sup ..).trans ((add_le_add ((extra_le_H ..).trans ((Var.H_of _).trans_le a)) c).trans_eq ?_)
  rw [← mul_assoc, logb_mul (by simp) (by positivity)]; simp [← pow_add, logb_pow]; norm_num; ring

theorem probability_near_le_div_two_pow {m : ℕ} (two : 2 ≤ b) (pos : 0 < M) (dvd : b ^ h * m ∣ M) (D : ℕ) (c : ℤ) :
    pr (fun x : Fin M => Near (b ^ h * m) (D * m) (x + c)) ≤ (2 * D + 1) / 2 ^ h := by
  have : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos dvd pos)
  grw [probability_near_le_div pos dvd]; push_cast
  rw [← div_div, div_right_comm]; gcongr
  exacts [(div_le_iff₀ (by positivity)).2 (by linarith), by exact_mod_cast two]

theorem Base.chain_move [CharZero F] {σ : Perm (ι → Fin (s ^ (2 * n)))} (m : Moves s a σ) (pos : 0 < s) (dvd : b ∣ s) (hh : 0 < h) (le : r + h ≤ n)
    (bound : ∀ i j, |a i j| ≤ K) {u u' : ι → F} (close : ∀ i, ‖∑ j, a i j * u' j - u i‖ ≤ K / b ^ (2 * n)) {ε : ℝ}
    (hε : (2 * Fintype.card ι + 1) * (2 * Fintype.card ι * K + 5) / 2 ^ h ≤ ε) :
    extra ((B.chain s n u' r).comap (Prod.map id σ)) (B.chain s n u (r + h)) ≤ 3 * √ε + ε * (n * (2 * (Fintype.card ι + 1) * logb 2 s)) := by
  have hb := B.pos
  have : NeZero s := ⟨pos.ne'⟩
  have hM := pow_pos pos (2 * n)
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (by omega : r + h ≤ 2 * n)
  obtain ⟨q, hq⟩ : b ^ (n + (r + h)) ∣ s ^ (2 * n) := pow_dvd_pow_of_dvd_of_le dvd (by omega)
  have q₀ : 0 < q := Nat.pos_of_mul_pos_left (hq ▸ hM)
  have hq' : s ^ (2 * n) = b ^ h * q * b ^ (n + r) := by rw [hq]; ring
  have dv : s ^ h * s ^ t ∣ s ^ (2 * n) := ⟨s ^ r, by rw [ht]; ring⟩
  choose c edge using fun x => B.edge (∑ i, u' i * (B.scale (s ^ (2 * n)) * (σ x i).1)) (by positivity) hq'
  set D := Fintype.card ι * K + 2
  let N (x : Fin (s ^ (2 * n))) := Near (s ^ h * s ^ t) (D * s ^ t) x.1
  have rare (σ : Perm (ι → Fin (s ^ (2 * n)))) : pr (fun x : Box ι (s ^ (2 * n)) => ∃ i, N (σ x.2 i)) ≤ ∑ _i : ι, (2 * D + 1 : ℝ) / 2 ^ h := by
    rw [uniform_snd.probability_comp_eq fun x => ∃ i, N (σ x i), (uniform_equiv σ).probability_comp_eq fun x => ∃ i, N (x i)]
    grw [probability_exists_le_sum]; gcongr with i
    have u : Uniform fun x : ι → Fin (s ^ (2 * n)) => x i := (Lens.apply (A := fun _ => Fin (s ^ (2 * n))) i).uniform
    have l := probability_near_le_div_two_pow (B.two_le.trans (Nat.le_of_dvd pos dvd)) hM dv D 0
    simp only [add_zero] at l
    rwa [u.probability_comp_eq N]
  have rare' : pr (fun x : Box ι (s ^ (2 * n)) => Near (b ^ h * q) (D * q) (x.1.1 + c x.2)) ≤ (2 * D + 1) / 2 ^ h := by
    rw [Lens.fst.probability_eq_expect_lens]; exact expect_le univ_nonempty fun x _ => probability_near_le_div_two_pow B.two_le hM ⟨_, hq'⟩ D (c x.2)
  classical
  simp only [chain, Var.of_sup_of, Var.comap_of, extra_of]
  refine (given_le_of_rare (ε := ε) (N := Fintype.card (Box ι (s ^ (2 * n))))
    (fun x : Box ι (s ^ (2 * n)) => (∃ i, N (x.2 i)) ∨ (∃ i, N (σ x.2 i)) ∨ Near (b ^ h * q) (D * q) (x.1.1 + c x.2)) (Nat.one_le_cast.2 Fintype.card_pos) ?_
    (fun x y hx hy e => ?_) fun _ => ⟨univ.image _, Nat.cast_le.2 card_image_le, fun y _ => mem_image_of_mem _ (mem_univ y)⟩).trans_eq ?_
  · refine (probability_or_le ..).trans ((add_le_add (rare 1) ((probability_or_le ..).trans (add_le_add (rare σ) rare'))).trans (le_of_eq_of_le ?_ hε))
    simp [D]; ring
  swap
  · simp [← pow_succ', logb_pow]; left; ring
  simp only [not_or, not_exists] at hx hy
  obtain ⟨e, e'⟩ := Prod.mk.inj e
  have ne {x} (k : ¬N x) : x.1 + 1 ≠ s ^ (2 * n) := fun e =>
    k ⟨1, by exact_mod_cast (by positivity : 0 < D * s ^ t), by exact_mod_cast dv.trans e.symm.dvd⟩
  have same (j) := m.same pos hh ht bound (fun i => ne (hx.1 i)) (fun i => ne (hy.1 i)) (congrFun e) j (hx.2.1 j)
  refine Prod.ext (funext fun j => (same j).1) (edge x.2 _ x.1 _ hx.2.2 ?_).symm
  have diff (j) : ((σ y.2 j).1 : F) = ∑ i, ((y.2 i).1 - (x.2 i).1) * (a i j : F) + (σ x.2 j).1 := by
    rw [← sub_eq_iff_eq_add]; simpa using congrArg (Rat.cast (K := F)) (same j).2
  have err : ‖∑ i, (∑ j, a i j * u' j - u i) * (B.scale (s ^ (2 * n)) * ((y.2 i).1 - (x.2 i).1 : ℤ))‖ ≤ ∑ _i : ι, (K : ℝ) / b ^ (n + (r + h)) * 1 :=
    norm_sum_le_of_le _ fun i _ => norm_mul_le_of_le ((close i).trans (by gcongr; exacts [B.one_le, by omega])) (B.norm_scale (abs_le.2 (by omega)))
  convert norm_add_le_of_le (B.norm_le e'.symm) err using 1
  · have : ∑ j, u' j * (B.scale (s ^ (2 * n)) * ∑ i, ((y.2 i).1 - (x.2 i).1) * (a i j : F)) =
        ∑ i, (∑ j, a i j * u' j) * (B.scale (s ^ (2 * n)) * ((y.2 i).1 - (x.2 i).1)) := by
      simp only [Finset.mul_sum, Finset.sum_mul]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    congr 1; simp only [zeta, Prod.map, id, diff, mul_add, sum_add_distrib, this]; push_cast; simp only [sub_mul, mul_sub, sum_sub_distrib]; ring
  · rw [hq]; simp [D]; field_simp; ring

end RamanujanBound.Labels.Digits
