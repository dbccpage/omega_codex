import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LinearPaths.DiagonalBlocks
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Filter Topology FramedDeformation.LpScSt2

noncomputable section
namespace FramedDeformation.InverseTendstoOne

variable {l : ℕ} [Fact l.Prime] {K : Type} [Group K] {ι : Type} {n : ι → ℕ}
  {ρ : ∀ i, K →* Matrix (Fin (n i)) (Fin (n i)) (Ql l)}

lemma l_ne : (l : Ql l) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero

lemma decomp (m : ℕ) (g : K) (i : ι) : ρ i g = 1 + ((l : Ql l) ^ m) • LpScSt.dq ρ m g i := by
  unfold LpScSt.dq
  rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ l_ne), one_smul, add_sub_cancel]

lemma mat_tendsto {d e : Type} {f : ℕ → Matrix d e (Ql l)} {A : Matrix d e (Ql l)} :
    Tendsto f atTop (𝓝 A) ↔ ∀ s t, Tendsto (fun m => f m s t) atTop (𝓝 (A s t)) := by
  have h1 : ∀ (g : ℕ → d → e → Ql l) (B : d → e → Ql l), Tendsto g atTop (𝓝 B) ↔
      ∀ s t, Tendsto (fun m => g m s t) atTop (𝓝 (B s t)) := fun g B => by
    rw [tendsto_pi_nhds]; simp only [tendsto_pi_nhds]
  exact h1 f A

lemma bdd_mul {d : Type} [Fintype d] {P Q : ℕ → Matrix d d (Ql l)} (hP : ∀ m s t, ‖P m s t‖ ≤ 1)
    (hQ : Tendsto Q atTop (𝓝 0)) : Tendsto (fun m => P m * Q m) atTop (𝓝 0) := by
  rw [mat_tendsto]; intro s t
  have hQ' : ∀ u, Tendsto (fun m => Q m u t) atTop (𝓝 0) := fun u => mat_tendsto.1 hQ u t
  have hs : Tendsto (fun m => ∑ u, ‖Q m u t‖) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun u _ => (hQ' u).norm)
  show Tendsto _ _ (𝓝 0)
  refine squeeze_zero_norm (fun m => ?_) hs
  simp only [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hP m s u)

lemma small (h : ℕ → K) (i : ι) {Y : Matrix (Fin (n i)) (Fin (n i)) (Ql l)}
    (hY : Tendsto (fun m => LpScSt.dq ρ m (h m) i) atTop (𝓝 Y)) :
    Tendsto (fun m => ((l : Ql l) ^ m) • LpScSt.dq ρ m (h m) i) atTop (𝓝 0) := by
  have h0 : Tendsto (fun m => (l : Ql l) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one LocalLiftingRing.norm_l
  simpa using h0.smul hY

lemma inv_tendsto {E : Cf l} {h : ℕ → K} {i : ι} (hO : ∀ g s t, ρ i g s t ∈ OE E)
    {Y : Matrix (Fin (n i)) (Fin (n i)) (Ql l)}
    (hY : Tendsto (fun m => LpScSt.dq ρ m (h m) i) atTop (𝓝 Y)) :
    Tendsto (fun m => ρ i (h m)⁻¹) atTop (𝓝 1) := by
  have e : ∀ m, 1 - ρ i (h m)⁻¹ * (((l : Ql l) ^ m) • LpScSt.dq ρ m (h m) i) = ρ i (h m)⁻¹ := by
    intro m
    have h1 : ρ i (h m)⁻¹ * ρ i (h m) = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rw [decomp m (h m) i, mul_add, mul_one] at h1
    rw [← h1]; abel
  have := (tendsto_const_nhds (x := (1 : Matrix (Fin (n i)) (Fin (n i)) (Ql l)))).sub
    (bdd_mul (P := fun m => ρ i (h m)⁻¹) (fun m s t => (LocalLiftingRing.mem_coefficientRing_iff.1 (hO _ s t)).2) (small h i hY))
  rw [sub_zero] at this
  exact this.congr e

end FramedDeformation.InverseTendstoOne
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Filter Topology

noncomputable section
namespace FramedDeformation.MatrixPowerBound

variable {l : ℕ} [Fact l.Prime] {d : Type} [Fintype d] [DecidableEq d]

def Bd (A : Matrix d d (Ql l)) (c : ℝ) : Prop := ∀ s t, ‖A s t‖ ≤ c

variable {A B D : Matrix d d (Ql l)} {a b c : ℝ}

lemma Bd.add (hA : Bd A c) (hB : Bd B c) : Bd (A + B) c := fun s t =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hA s t) (hB s t))

lemma Bd.neg (hA : Bd A c) : Bd (-A) c := fun s t => by simpa using hA s t

lemma Bd.sub (hA : Bd A c) (hB : Bd B c) : Bd (A - B) c := by
  rw [sub_eq_add_neg]; exact hA.add hB.neg

lemma Bd.mono (hA : Bd A a) (hab : a ≤ b) : Bd A b := fun s t => (hA s t).trans hab

lemma bd_zero (hc : 0 ≤ c) : Bd (0 : Matrix d d (Ql l)) c := fun s t => by simpa using hc

lemma Bd.mul (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : Bd A a) (hB : Bd B b) : Bd (A * B) (a * b) :=
  fun s t => by
    rw [Matrix.mul_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb) (fun u _ => by
      rw [norm_mul]; exact mul_le_mul (hA s u) (hB u t) (norm_nonneg _) ha)

lemma Bd.smul (hA : Bd A a) (x : Ql l) : Bd (x • A) (‖x‖ * a) := fun s t => by
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hA s t) (norm_nonneg _)

lemma bd_sum {κ : Type} (S : Finset κ) (f : κ → Matrix d d (Ql l)) (hc : 0 ≤ c)
    (h : ∀ k ∈ S, Bd (f k) c) : Bd (∑ k ∈ S, f k) c := fun s t => by
  rw [Matrix.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc (fun k hk => h k hk s t)

lemma bd_pow_sub_one (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hD : Bd D c) (k : ℕ) :
    Bd ((1 + D) ^ k - 1) c := by
  induction k with
  | zero => simpa using bd_zero (d := d) hc0
  | succ k ih =>
    have e : (1 + D) ^ (k + 1) - 1 = ((1 + D) ^ k - 1) + ((1 + D) ^ k - 1) * D + D := by
      rw [pow_succ]; noncomm_ring
    rw [e]
    exact (ih.add ((ih.mul hc0 hc0 hD).mono (by nlinarith))).add hD

lemma step (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hD : Bd D c) :
    ∃ Q, Bd Q c ∧ (1 + D) ^ l - 1 = (l : Ql l) • D + Q * D := by
  refine ⟨∑ k ∈ Finset.range l, ((1 + D) ^ k - 1),
    bd_sum _ _ hc0 (fun k _ => bd_pow_sub_one hc0 hc1 hD k), ?_⟩
  have g := geom_sum_mul (1 + D) l
  rw [add_sub_cancel_left] at g
  have hs : ∑ i ∈ Finset.range l, (1 + D) ^ i =
      ∑ i ∈ Finset.range l, ((1 + D) ^ i - 1) + (l : Ql l) • (1 : Matrix d d (Ql l)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul,
      sub_add_cancel]
  rw [← g, hs, add_mul, smul_mul_assoc, one_mul, add_comm]

end FramedDeformation.MatrixPowerBound
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Filter Topology FramedDeformation.MatrixPowerBound

noncomputable section
namespace FramedDeformation.NormalisedPowerNorm

variable {l : ℕ} [Fact l.Prime] {d : Type} [Fintype d] [DecidableEq d]

lemma norm_prime_pos₈ : 0 < ‖(l : Ql l)‖ := norm_pos_iff.2 FramedDeformation.InverseTendstoOne.l_ne

lemma norm_prime_lt_one₁₁ : ‖(l : Ql l)‖ < 1 := LocalLiftingRing.norm_l

def tq (A : Matrix d d (Ql l)) (j : ℕ) : Matrix d d (Ql l) :=
  ((l : Ql l) ^ (j + 2))⁻¹ • (A ^ (l ^ j) - 1)

variable {A : Matrix d d (Ql l)}

lemma dpow_succ (j : ℕ) : A ^ (l ^ (j + 1)) - 1 = (1 + (A ^ (l ^ j) - 1)) ^ l - 1 := by
  rw [add_sub_cancel, pow_succ, pow_mul]

lemma bdD (hA : Bd (A - 1) (‖(l : Ql l)‖ ^ 2)) (j : ℕ) :
    Bd (A ^ (l ^ j) - 1) (‖(l : Ql l)‖ ^ (j + 2)) := by
  have r0 := (norm_prime_pos₈ (l := l)).le
  have r1 := (norm_prime_lt_one₁₁ (l := l)).le
  induction j with
  | zero => simpa using hA
  | succ j ih =>
    obtain ⟨Q, hQ, e⟩ := step (pow_nonneg r0 _) (pow_le_one₀ r0 r1) ih
    rw [dpow_succ, e]
    refine (ih.smul _).mono ?_ |>.add ((hQ.mul (pow_nonneg r0 _) (pow_nonneg r0 _) ih).mono ?_)
    · rw [← pow_succ']
    · rw [← pow_add]; exact pow_le_pow_of_le_one r0 r1 (by omega)

lemma exists_pow_succ_sub_one_eq (hA : Bd (A - 1) (‖(l : Ql l)‖ ^ 2)) (j : ℕ) :
    ∃ Q, Bd Q (‖(l : Ql l)‖ ^ (j + 2)) ∧
      A ^ (l ^ (j + 1)) - 1 = (l : Ql l) • (A ^ (l ^ j) - 1) + Q * (A ^ (l ^ j) - 1) := by
  have r0 := (norm_prime_pos₈ (l := l)).le
  have r1 := (norm_prime_lt_one₁₁ (l := l)).le
  obtain ⟨Q, hQ, e⟩ := step (pow_nonneg r0 _) (pow_le_one₀ r0 r1) (bdD hA j)
  exact ⟨Q, hQ, by rw [dpow_succ, e]⟩

lemma bd_tq_succ_sub_tq (hA : Bd (A - 1) (‖(l : Ql l)‖ ^ 2)) (j : ℕ) :
    Bd (tq A (j + 1) - tq A j) (‖(l : Ql l)‖ ^ (j + 1)) := by
  have r0 := norm_prime_pos₈ (l := l)
  obtain ⟨Q, hQ, e⟩ := exists_pow_succ_sub_one_eq hA j
  have hl := FramedDeformation.InverseTendstoOne.l_ne (l := l)
  have e2 : tq A (j + 1) - tq A j = ((l : Ql l) ^ (j + 3))⁻¹ • (Q * (A ^ (l ^ j) - 1)) := by
    unfold tq
    rw [e, smul_add, smul_smul, add_sub_right_comm]
    have : ((l : Ql l) ^ (j + 1 + 2))⁻¹ * (l : Ql l) = ((l : Ql l) ^ (j + 2))⁻¹ := by
      rw [show j + 1 + 2 = (j + 2) + 1 by omega, pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hl,
        mul_one]
    rw [this, sub_self, zero_add, show j + 1 + 2 = j + 3 by omega]
  rw [e2]
  refine ((hQ.mul (pow_nonneg r0.le _) (pow_nonneg r0.le _) (bdD hA j)).smul _).mono (le_of_eq ?_)
  rw [norm_inv, norm_pow]
  field_simp
  ring

lemma cauchySeq_tq (hA : Bd (A - 1) (‖(l : Ql l)‖ ^ 2)) (s t : d) :
    CauchySeq (fun j => tq A j s t) := by
  refine cauchySeq_of_le_geometric ‖(l : Ql l)‖ ‖(l : Ql l)‖ norm_prime_lt_one₁₁ (fun j => ?_)
  rw [dist_eq_norm, norm_sub_rev, ← Matrix.sub_apply, ← pow_succ']
  exact bd_tq_succ_sub_tq hA j s t

lemma mul_apply_of_unique_index {s₀ : d} (hs : ∀ s : d, s = s₀) (P Q : Matrix d d (Ql l)) :
    (P * Q) s₀ s₀ = P s₀ s₀ * Q s₀ s₀ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single s₀ (fun b _ hb => absurd (hs b) hb)
    (fun h => absurd (Finset.mem_univ _) h)]

lemma norm_dpow (hA : Bd (A - 1) (‖(l : Ql l)‖ ^ 2)) {s₀ : d} (hs : ∀ s : d, s = s₀)
    (h0 : (A - 1) s₀ s₀ ≠ 0) (j : ℕ) :
    ‖(A ^ (l ^ j) - 1) s₀ s₀‖ = ‖(l : Ql l)‖ ^ j * ‖(A - 1) s₀ s₀‖ := by
  have r0 := norm_prime_pos₈ (l := l)
  have r1 := norm_prime_lt_one₁₁ (l := l)
  have c0 : 0 < ‖(A - 1) s₀ s₀‖ := norm_pos_iff.2 h0
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨Q, hQ, e⟩ := exists_pow_succ_sub_one_eq hA j
    rw [e, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_apply_of_unique_index hs]
    have hx : ‖(l : Ql l) * (A ^ (l ^ j) - 1) s₀ s₀‖ = ‖(l : Ql l)‖ ^ (j + 1) * ‖(A - 1) s₀ s₀‖ := by
      rw [norm_mul, ih, pow_succ]; ring
    have hy : ‖Q s₀ s₀ * (A ^ (l ^ j) - 1) s₀ s₀‖ < ‖(l : Ql l) * (A ^ (l ^ j) - 1) s₀ s₀‖ := by
      rw [norm_mul, norm_mul, ih]
      have hp : 0 < ‖(l : Ql l)‖ ^ j * ‖(A - 1) s₀ s₀‖ := mul_pos (pow_pos r0 _) c0
      refine mul_lt_mul_of_pos_right ((hQ s₀ s₀).trans_lt ?_) hp
      rw [pow_succ, pow_succ]
      have : ‖(l : Ql l)‖ ^ j ≤ 1 := pow_le_one₀ r0.le r1.le
      calc ‖(l : Ql l)‖ ^ j * ‖(l : Ql l)‖ * ‖(l : Ql l)‖ ≤ 1 * ‖(l : Ql l)‖ * ‖(l : Ql l)‖ := by
            gcongr
        _ < ‖(l : Ql l)‖ := by nlinarith
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hy.ne', max_eq_left hy.le, hx]

lemma norm_entry_eq_div_norm_prime_sq (hA : Bd (A - 1) (‖(l : Ql l)‖ ^ 2)) {s₀ : d} (hs : ∀ s : d, s = s₀)
    (h0 : (A - 1) s₀ s₀ ≠ 0) (j : ℕ) :
    ‖tq A j s₀ s₀‖ = ‖(A - 1) s₀ s₀‖ / ‖(l : Ql l)‖ ^ 2 := by
  have r0 := norm_prime_pos₈ (l := l)
  unfold tq
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, norm_pow, norm_dpow hA hs h0]
  field_simp
  ring

end FramedDeformation.NormalisedPowerNorm
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Filter Topology FramedDeformation.MatrixPowerBound FramedDeformation.NormalisedPowerNorm

noncomputable section
namespace FramedDeformation.OpenCongruenceSubgroup

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {K : Type} [Group K] {ι : Type} {n : ι → ℕ}
  {ρ : ∀ i, K →* Matrix (Fin (n i)) (Fin (n i)) (Ql l)}

lemma bd_rho (hO : ∀ i g s t, ρ i g s t ∈ OE E) (i : ι) (g : K) : Bd (ρ i g) 1 :=
  fun s t => (LocalLiftingRing.mem_coefficientRing_iff.1 (hO i g s t)).2

def CongruenceOneModSq (hO : ∀ i g s t, ρ i g s t ∈ OE E) : Subgroup K where
  carrier := {g | ∀ i, Bd (ρ i g - 1) (‖(l : Ql l)‖ ^ 2)}
  one_mem' i := by
    rw [map_one, sub_self]; exact bd_zero (pow_nonneg (norm_nonneg _) 2)
  mul_mem' {a b} ha hb i := by
    have r0 := (norm_prime_pos₈ (l := l)).le
    have r1 := (norm_prime_lt_one₁₁ (l := l)).le
    have e : ρ i (a * b) - 1 = (ρ i a - 1) * (ρ i b - 1) + (ρ i a - 1) + (ρ i b - 1) := by
      rw [map_mul]; noncomm_ring
    rw [e]
    refine ((((ha i).mul (pow_nonneg r0 2) (pow_nonneg r0 2) (hb i)).mono ?_).add (ha i)).add (hb i)
    rw [← pow_add]; exact pow_le_pow_of_le_one r0 r1 (by omega)
  inv_mem' {a} ha i := by
    have r0 := (norm_prime_pos₈ (l := l)).le
    have h1 : ρ i a⁻¹ * ρ i a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have e : ρ i a⁻¹ - 1 = -(ρ i a⁻¹ * (ρ i a - 1)) := by rw [mul_sub, h1, mul_one]; abel
    rw [e]
    exact (((bd_rho hO i a⁻¹).mul zero_le_one (pow_nonneg r0 2) (ha i)).mono (by rw [one_mul])).neg

lemma mem_congruenceOneModSq {hO : ∀ i g s t, ρ i g s t ∈ OE E} {g : K} :
    g ∈ CongruenceOneModSq hO ↔ ∀ i, Bd (ρ i g - 1) (‖(l : Ql l)‖ ^ 2) := Iff.rfl

variable [TopologicalSpace K]

lemma isOpen_UU₂ (hO : ∀ i g s t, ρ i g s t ∈ OE E) [Fintype ι] (hc : ∀ i, Continuous (ρ i)) :
    IsOpen (CongruenceOneModSq hO : Set K) := by
  have : (CongruenceOneModSq hO : Set K) = ⋂ i, ⋂ s, ⋂ t, (fun g => ρ i g s t) ⁻¹'
      Metric.closedBall ((1 : Matrix (Fin (n i)) (Fin (n i)) (Ql l)) s t) (‖(l : Ql l)‖ ^ 2) := by
    ext g
    simp only [SetLike.mem_coe, mem_congruenceOneModSq, Bd, Set.mem_iInter, Set.mem_preimage,
      Metric.mem_closedBall, dist_eq_norm, Matrix.sub_apply]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun s =>
    isOpen_iInter_of_finite fun t =>
      (IsUltrametricDist.isOpen_closedBall _ (pow_pos norm_prime_pos₈ 2).ne').preimage
        ((hc i).matrix_elem s t)

lemma exists_g (hO : ∀ i g s t, ρ i g s t ∈ OE E) [IsTopologicalGroup K] [CompactSpace K] [Fintype ι]
    (hc : ∀ i, Continuous (ρ i)) {i₀ : ι} (hinf : ∀ k : ℕ, 0 < k → ∃ g, ρ i₀ g ^ k ≠ 1) :
    ∃ g ∈ CongruenceOneModSq hO, ρ i₀ g ≠ 1 := by
  by_contra hne
  push_neg at hne
  have : Finite (K ⧸ CongruenceOneModSq hO) := Subgroup.quotient_finite_of_isOpen _ (isOpen_UU₂ hO hc)
  have hix : (CongruenceOneModSq hO).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  obtain ⟨g, hg⟩ := hinf (CongruenceOneModSq hO).index.factorial (Nat.factorial_pos _)
  obtain ⟨m, hm0, hmle, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hix g
  apply hg
  obtain ⟨q, hq⟩ := Nat.dvd_factorial hm0 hmle
  rw [hq, pow_mul, ← map_pow, hne _ hmem, one_pow]

end FramedDeformation.OpenCongruenceSubgroup
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Filter Topology FramedDeformation.LpScSt2 FramedDeformation.InverseTendstoOne

noncomputable section
namespace FramedDeformation.LimitLieBracket

variable {l : ℕ} [Fact l.Prime] {K : Type} [Group K] {ι : Type} {n : ι → ℕ}
  {ρ : ∀ i, K →* Matrix (Fin (n i)) (Fin (n i)) (Ql l)}

def MatrixTuplesOverCoeffField (E : Cf l) : Submodule ℚ_[l] (∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l)) where
  carrier := {X | ∀ i s t, X i s t ∈ E}
  add_mem' hX hY i s t := E.add_mem (hX i s t) (hY i s t)
  zero_mem' _ _ _ := E.zero_mem
  smul_mem' a X hX i s t := by
    show a • X i s t ∈ E
    exact E.smul_mem (hX i s t)

def ev (E : Cf l) : MatrixTuplesOverCoeffField (n := n) E →ₗ[ℚ_[l]] ((p : Σ i, Fin (n i) × Fin (n i)) → E) where
  toFun X p := ⟨(X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l)) p.1 p.2.1 p.2.2, X.2 p.1 p.2.1 p.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finiteDimensional_matrixTuplesOverCoeffField [Fintype ι] {E : Cf l} (hE : FiniteDimensional ℚ_[l] E) :
    FiniteDimensional ℚ_[l] (MatrixTuplesOverCoeffField (n := n) E) :=
  Module.Finite.of_injective (ev E) fun _ _ h => Subtype.ext (funext fun i => Matrix.ext fun s t =>
    congrArg Subtype.val (congrFun h ⟨i, s, t⟩))

lemma ad_id (m : ℕ) (g : K) (i : ι) (X : Matrix (Fin (n i)) (Fin (n i)) (Ql l)) :
    ((l : ℚ_[l]) ^ m)⁻¹ • (ρ i g * X * ρ i g⁻¹ - X) =
      (LpScSt.dq ρ m g i * X - X * LpScSt.dq ρ m g i) * ρ i g⁻¹ := by
  have h1 : ρ i g * ρ i g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hs : ((l : ℚ_[l]) ^ m)⁻¹ • (ρ i g * X * ρ i g⁻¹ - X) =
      ((l : Ql l) ^ m)⁻¹ • (ρ i g * X * ρ i g⁻¹ - X) := by
    rw [← algebraMap_smul (Ql l)]; congr 1; simp
  have e2 : ρ i g * X * ρ i g⁻¹ - X = (ρ i g * X - X * ρ i g) * ρ i g⁻¹ := by
    rw [sub_mul, mul_assoc X, h1, mul_one]
  have e3 : ρ i g * X - X * ρ i g =
      ((l : Ql l) ^ m) • (LpScSt.dq ρ m g i * X - X * LpScSt.dq ρ m g i) := by
    conv_lhs => rw [decomp (ρ := ρ) m g i]
    rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
  rw [hs, e2, e3, smul_mul_assoc, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ FramedDeformation.InverseTendstoOne.l_ne), one_smul]

theorem limitLie_bracket (le : LieLimitEntriesMem) (ad : LieLimitConjStable) : LieLimitBracketMemSpan := by
  intro l _ E K _ _ _ _ ι _ n ρ hF X hX Y hY
  obtain ⟨h, hh⟩ := hY
  have hSW : Submodule.span ℚ_[l] (LL ρ) ≤ MatrixTuplesOverCoeffField E :=
    Submodule.span_le.2 (fun Z hZ => le l E K ι n ρ hF Z hZ)
  have : FiniteDimensional ℚ_[l] (MatrixTuplesOverCoeffField (n := n) E) := finiteDimensional_matrixTuplesOverCoeffField hF.1
  have : FiniteDimensional ℚ_[l] (Submodule.span ℚ_[l] (LL ρ)) :=
    Submodule.finiteDimensional_of_le hSW
  have hcl : IsClosed (Submodule.span ℚ_[l] (LL ρ) : Set (∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l))) :=
    Submodule.closed_of_finiteDimensional _
  let Z : ℕ → ∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l) :=
    fun m => ((l : ℚ_[l]) ^ m)⁻¹ • (ComponentwiseAdjoint ρ (h m) X - X)
  have hZ : ∀ m, Z m ∈ Submodule.span ℚ_[l] (LL ρ) := fun m =>
    Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.subset_span (ad l E K ι n ρ hF X hX (h m))) (Submodule.subset_span hX))
  have hlim : Tendsto Z atTop (𝓝 (Y * X - X * Y)) := by
    rw [tendsto_pi_nhds]; intro i
    have hYi : Tendsto (fun m => LpScSt.dq ρ m (h m) i) atTop (𝓝 (Y i)) := tendsto_pi_nhds.1 hh i
    have e : ∀ m, (LpScSt.dq ρ m (h m) i * X i - X i * LpScSt.dq ρ m (h m) i) * ρ i (h m)⁻¹ = Z m i :=
      fun m => (ad_id m (h m) i (X i)).symm
    have := ((hYi.mul (tendsto_const_nhds (x := X i))).sub ((tendsto_const_nhds (x := X i)).mul hYi)).mul
      (inv_tendsto ((hF.2 i).2.1) hYi)
    rw [mul_one] at this
    exact this.congr e
  have h2 := Submodule.neg_mem _ (hcl.mem_of_tendsto hlim (Eventually.of_forall hZ))
  rwa [neg_sub] at h2

end FramedDeformation.LimitLieBracket
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Filter Topology FramedDeformation.LpScSt2 FramedDeformation.MatrixPowerBound FramedDeformation.NormalisedPowerNorm FramedDeformation.OpenCongruenceSubgroup

noncomputable section
namespace FramedDeformation.LimitLieNonzero

theorem limitLie_ne : LieLimitNonzeroEntry := by
  intro l _ E K _ _ _ _ ι _ n ρ i₀ hF hn hinf
  have hO : ∀ i g s t, ρ i g s t ∈ OE E := fun i => (hF.2 i).2.1
  have hc : ∀ i, Continuous (ρ i) := fun i => (hF.2 i).1
  obtain ⟨g, hgU, hg1⟩ := exists_g hO hc hinf
  have hfd : FiniteDimensional ℚ_[l] (Subalgebra.toSubmodule E.toSubalgebra) := hF.1
  have hS : ∀ i s t, ∃ v, Tendsto (fun j => tq (ρ i g) j s t) atTop (𝓝 v) := by
    intro i s t
    have hmem : ∀ j, tq (ρ i g) j s t ∈ (Subalgebra.toSubmodule E.toSubalgebra : Set (Ql l)) := by
      intro j
      show tq (ρ i g) j s t ∈ E
      unfold tq
      rw [Matrix.smul_apply, smul_eq_mul, ← map_pow, Matrix.sub_apply]
      have hlE : (l : Ql l) ∈ E := by
        have := E.algebraMap_mem (l : ℚ_[l]); rwa [map_natCast] at this
      refine E.mul_mem (E.inv_mem (pow_mem hlE _))
        (E.sub_mem (LocalLiftingRing.mem_coefficientRing_iff.1 (hO i _ s t)).1 ?_)
      rw [Matrix.one_apply]; split_ifs
      · exact E.one_mem
      · exact E.zero_mem
    obtain ⟨v, -, hv⟩ := cauchySeq_tendsto_of_isComplete
      (Submodule.complete_of_finiteDimensional _) hmem (cauchySeq_tq (hgU i) s t)
    exact ⟨v, hv⟩
  choose v hv using hS
  refine ⟨fun i => Matrix.of (v i), ⟨fun m => g ^ (l ^ (m - 2)), ?_⟩, ?_⟩
  · rw [← Filter.tendsto_add_atTop_iff_nat 2, tendsto_pi_nhds]
    intro i
    rw [FramedDeformation.InverseTendstoOne.mat_tendsto]
    intro s t
    have e : ∀ j, LpScSt.dq ρ (j + 2) (g ^ (l ^ (j + 2 - 2))) i s t = tq (ρ i g) j s t := by
      intro j
      rw [Nat.add_sub_cancel]
      unfold LpScSt.dq tq
      rw [map_pow]
    simp only [e]
    exact hv i s t
  · intro h0
    let s₀ : Fin (n i₀) := ⟨0, by omega⟩
    have hs : ∀ s : Fin (n i₀), s = s₀ := fun s => Fin.ext (by have := s.2; simp [s₀]; omega)
    have hne : (ρ i₀ g - 1) s₀ s₀ ≠ 0 := by
      intro hz
      apply hg1
      have : ρ i₀ g - 1 = 0 := Matrix.ext fun s t => by rw [hs s, hs t, hz]; rfl
      exact sub_eq_zero.1 this
    have hv0 : v i₀ s₀ s₀ = 0 := by
      have := congrFun (congrFun h0 s₀) s₀
      simpa using this
    have hlim := (hv i₀ s₀ s₀).norm
    simp only [norm_entry_eq_div_norm_prime_sq (hgU i₀) hs hne] at hlim
    have := tendsto_nhds_unique tendsto_const_nhds hlim
    rw [hv0, norm_zero] at this
    have hp : 0 < ‖(ρ i₀ g - 1) s₀ s₀‖ / ‖(l : Ql l)‖ ^ 2 :=
      div_pos (norm_pos_iff.2 hne) (pow_pos norm_prime_pos₈ 2)
    linarith

end FramedDeformation.LimitLieNonzero
end
end
section

namespace FramedDeformation.LpScSt2

theorem lieLimitNonzeroEntry_holds : LieLimitNonzeroEntry := FramedDeformation.LimitLieNonzero.limitLie_ne

theorem lieLimitBracketMemSpan_holds (le : LieLimitEntriesMem) (ad : LieLimitConjStable) : LieLimitBracketMemSpan := FramedDeformation.LimitLieBracket.limitLie_bracket le ad

end FramedDeformation.LpScSt2

end
section

noncomputable section
namespace FramedDeformation.LpTwP1

theorem map_derivedSeries {F L : Type} [Field F] [LieRing L] [LieAlgebra F L] (f : L →ₗ⁅F⁆ L)
    (hs : Function.Surjective f) (I : LieIdeal F L) (k : ℕ) :
    LieIdeal.map f (LieAlgebra.derivedSeriesOfIdeal F L k I) =
      LieAlgebra.derivedSeriesOfIdeal F L k (LieIdeal.map f I) := by
  induction k with
  | zero => rw [LieAlgebra.derivedSeriesOfIdeal_zero, LieAlgebra.derivedSeriesOfIdeal_zero]
  | succ k ih =>
    rw [LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieIdeal.map_bracket_eq f hs, ih]

end FramedDeformation.LpTwP1

namespace FramedDeformation.LpScSt2

theorem radAut_holds : RadAut := by
  intro F _ L _ _ _ φ x hx
  have hs : Function.Surjective (φ : L →ₗ⁅F⁆ L) := φ.surjective
  obtain ⟨k, hk⟩ := (LieAlgebra.isSolvable_iff F (LieAlgebra.radical F L)).1 inferInstance
  have hJ : LieAlgebra.IsSolvable (LieIdeal.map (φ : L →ₗ⁅F⁆ L) (LieAlgebra.radical F L)) := by
    rw [LieAlgebra.isSolvable_iff F]
    refine ⟨k, ?_⟩
    rw [LieIdeal.derivedSeries_eq_bot_iff] at hk ⊢
    rw [← FramedDeformation.LpTwP1.map_derivedSeries _ hs, hk]
    simp only [LieIdeal.map_eq_bot_iff, bot_le]
  exact (LieAlgebra.LieIdeal.solvable_iff_le_radical F L _).1 hJ (LieIdeal.mem_map hx)

end FramedDeformation.LpScSt2
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace FramedDeformation.LpTwP2
open FramedDeformation.LpScSt2

variable {l : ℕ} [Fact l.Prime] {K : Type} [Group K] {ι : Type} {n : ι → ℕ}

theorem ad_mul (ρ : ∀ i, K →* Matrix (Fin (n i)) (Fin (n i)) (Ql l)) (a b : K)
    (X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l)) : ComponentwiseAdjoint ρ (a * b) X = ComponentwiseAdjoint ρ a (ComponentwiseAdjoint ρ b X) := by
  funext i; simp only [FramedDeformation.LpScSt2.ComponentwiseAdjoint, map_mul, mul_inv_rev, mul_assoc]

theorem ad_sum (ρ : ∀ i, K →* Matrix (Fin (n i)) (Fin (n i)) (Ql l)) (k : K) {α : Type} (s : Finset α)
    (f : α → ∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l)) :
    ComponentwiseAdjoint ρ k (∑ a ∈ s, f a) = ∑ a ∈ s, ComponentwiseAdjoint ρ k (f a) := by
  funext i; simp only [FramedDeformation.LpScSt2.ComponentwiseAdjoint, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]

theorem ad_fix_comm (ρ : ∀ i, K →* Matrix (Fin (n i)) (Fin (n i)) (Ql l)) (k : K) (i : ι)
    (X : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l)) (h : ComponentwiseAdjoint ρ k X = X) : ρ i k * X i = X i * ρ i k := by
  have e := congrFun h i
  simp only [FramedDeformation.LpScSt2.ComponentwiseAdjoint] at e
  calc ρ i k * X i = ρ i k * X i * (ρ i k⁻¹ * ρ i k) := by
        rw [← map_mul, inv_mul_cancel, map_one, mul_one]
    _ = X i * ρ i k := by rw [← mul_assoc, e]

theorem comm1 {R : Type} [CommRing R] {m : ℕ} (h : m = 1) (A B : Matrix (Fin m) (Fin m) R) :
    A * B = B * A := by
  subst h; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_comm]

theorem scalar_of_comm {m : ℕ} {R : Type} [Field R] (X : Matrix (Fin m) (Fin m) R)
    (S : Set (Matrix (Fin m) (Fin m) R)) (h : ∀ M ∈ S, Commute M X) (hS : Submodule.span R S = ⊤) :
    ∃ z : R, X = z • 1 := by
  have hall : ∀ M, Commute M X := by
    intro M
    have hM : M ∈ Submodule.span R S := hS ▸ Submodule.mem_top
    induction hM using Submodule.span_induction with
    | mem y hy => exact h y hy
    | zero => exact Commute.zero_left X
    | add a b _ _ ha hb => exact ha.add_left hb
    | smul c a _ ha => exact ha.smul_left c
  obtain ⟨z, hz⟩ := Matrix.mem_range_scalar_iff_commute_single'.2 (fun i j => hall _)
  exact ⟨z, by rw [← hz, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩

end FramedDeformation.LpTwP2

namespace FramedDeformation.LpScSt2
open FramedDeformation.LpTwP2

theorem avg_holds : Avg := by
  intro l _ K _ ι _ n ρ i₀ gg x U hsp hn hgg hx hx0 hU hfix
  have := hU
  have : Fintype (K ⧸ U) := Subgroup.fintypeQuotientOfFiniteIndex
  let f : K ⧸ U → (∀ i, Matrix (Fin (n i)) (Fin (n i)) (Ql l)) := fun q =>
    Quotient.liftOn' q (fun k => ComponentwiseAdjoint ρ k x) (fun a b hab => by
      rw [QuotientGroup.leftRel_apply] at hab
      rw [show b = a * (a⁻¹ * b) by group, ad_mul, hfix _ hab])
  have hf : ∀ k : K, f (QuotientGroup.mk k) = ComponentwiseAdjoint ρ k x := fun k => rfl
  have hfs : ∀ (k : K) (q : K ⧸ U), f (k • q) = ComponentwiseAdjoint ρ k (f q) := by
    intro k q
    induction q using QuotientGroup.induction_on with
    | H k₁ => rw [MulAction.Quotient.smul_mk, hf, hf, smul_eq_mul, ad_mul]
  refine ⟨∑ q, f q, Submodule.sum_mem _ fun q _ => ?_, fun i => ?_, ?_⟩
  · induction q using QuotientGroup.induction_on with
    | H k => rw [hf]; exact hgg k x hx
  · have hinv : ∀ k, ComponentwiseAdjoint ρ k (∑ q, f q) = ∑ q, f q := by
      intro k
      rw [ad_sum]
      simp_rw [← hfs]
      exact Equiv.sum_comp (MulAction.toPerm k) f
    exact scalar_of_comm ((∑ q, f q) i) (Set.range (ρ i))
      (by rintro _ ⟨k, rfl⟩; exact ad_fix_comm ρ k i _ (hinv k)) (hsp i)
  · have hq : ∀ q, f q i₀ = x i₀ := by
      intro q
      induction q using QuotientGroup.induction_on with
      | H k =>
        rw [hf]; simp only [FramedDeformation.LpScSt2.ComponentwiseAdjoint]
        rw [comm1 hn (ρ i₀ k) (x i₀), mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    rw [Finset.sum_apply, Finset.sum_congr rfl (fun q _ => hq q), Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul (Ql l)]
    exact smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) hx0

end FramedDeformation.LpScSt2
end
end
section

noncomputable section
namespace FramedDeformation.LpTwP3

variable {F L : Type} [Field F] [LieRing L] [LieAlgebra F L]

def lieQuotientMk (I : LieIdeal F L) : L →ₗ⁅F⁆ L ⧸ I :=
  { (LieSubmodule.Quotient.mk' I : L →ₗ⁅F,L⁆ L ⧸ I) with map_lie' := fun {_ _} => rfl }

theorem lieQuotientMk_surjective (I : LieIdeal F L) : Function.Surjective (lieQuotientMk I) := LieSubmodule.Quotient.surjective_mk' I

theorem ker_lieQuotientMk (I : LieIdeal F L) : (lieQuotientMk I).ker = I := by
  ext x
  rw [LieHom.mem_ker]
  show LieSubmodule.Quotient.mk' I x = 0 ↔ x ∈ I
  exact LieSubmodule.Quotient.mk_eq_zero (N := I)

theorem perfect (h : LieAlgebra.IsSemisimple F L) : ⁅(⊤ : LieIdeal F L), (⊤ : LieIdeal F L)⁆ = (⊤ : LieIdeal F L) := by
  refine eq_top_iff.2 (h.sSup_atoms_eq_top.symm.le.trans (sSup_le fun I hI => ?_))
  rw [← lie_eq_self_of_isAtom_of_nonabelian I hI (h.non_abelian_of_isAtom I hI)]
  exact LieSubmodule.mono_lie le_top le_top

theorem map_derivedSeries {L' : Type} [LieRing L'] [LieAlgebra F L'] (f : L →ₗ⁅F⁆ L')
    (hs : Function.Surjective f) (I : LieIdeal F L) (k : ℕ) :
    LieIdeal.map f (LieAlgebra.derivedSeriesOfIdeal F L k I) =
      LieAlgebra.derivedSeriesOfIdeal F L' k (LieIdeal.map f I) := by
  induction k with
  | zero => rw [LieAlgebra.derivedSeriesOfIdeal_zero, LieAlgebra.derivedSeriesOfIdeal_zero]
  | succ k ih =>
    rw [LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieIdeal.map_bracket_eq f hs, ih]

theorem triv_rad [FiniteDimensional F L] :
    LieAlgebra.HasTrivialRadical F (L ⧸ LieAlgebra.radical F L) := by
  have hs := lieQuotientMk_surjective (LieAlgebra.radical F L)
  obtain ⟨k, hk⟩ := (LieAlgebra.isSolvable_iff F (LieAlgebra.radical F (L ⧸ LieAlgebra.radical F L))).1
    inferInstance
  obtain ⟨m, hm⟩ := (LieAlgebra.isSolvable_iff F (LieAlgebra.radical F L)).1 inferInstance
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hk hm
  have hmap : LieIdeal.map (lieQuotientMk (LieAlgebra.radical F L)) (LieIdeal.comap (lieQuotientMk (LieAlgebra.radical F L))
      (LieAlgebra.radical F (L ⧸ LieAlgebra.radical F L))) = LieAlgebra.radical F (L ⧸ LieAlgebra.radical F L) := by
    rw [LieIdeal.map_comap_eq (LieHom.isIdealMorphism_of_surjective _ hs),
      LieHom.idealRange_eq_top_of_surjective _ hs, top_inf_eq]
  have h1 := map_derivedSeries _ hs (LieIdeal.comap (lieQuotientMk (LieAlgebra.radical F L))
      (LieAlgebra.radical F (L ⧸ LieAlgebra.radical F L))) k
  rw [hmap, hk, LieIdeal.map_eq_bot_iff, ker_lieQuotientMk] at h1
  have h3 : LieAlgebra.derivedSeriesOfIdeal F L (m + k) (LieIdeal.comap (lieQuotientMk (LieAlgebra.radical F L))
      (LieAlgebra.radical F (L ⧸ LieAlgebra.radical F L))) = ⊥ := by
    rw [LieAlgebra.derivedSeriesOfIdeal_add]
    exact eq_bot_iff.2 ((LieAlgebra.derivedSeriesOfIdeal_mono h1 m).trans hm.le)
  have hJ : LieAlgebra.IsSolvable (LieIdeal.comap (lieQuotientMk (LieAlgebra.radical F L))
      (LieAlgebra.radical F (L ⧸ LieAlgebra.radical F L))) :=
    (LieAlgebra.isSolvable_iff F _).2 ⟨m + k, (LieIdeal.derivedSeries_eq_bot_iff _ _).2 h3⟩
  have h4 := (LieAlgebra.LieIdeal.solvable_iff_le_radical F L _).1 hJ
  refine ⟨?_⟩
  rw [← hmap, LieIdeal.map_eq_bot_iff, ker_lieQuotientMk]
  exact h4

end FramedDeformation.LpTwP3

namespace FramedDeformation.LpScSt2
open FramedDeformation.LpTwP3

theorem perf_holds : Perf := by
  intro F _ _ L _ _ _ M _ _ f hf hne
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  apply hne
  have : LieAlgebra.HasTrivialRadical F (L ⧸ LieAlgebra.radical F L) := triv_rad
  have hper := perfect (F := F) (L := L ⧸ LieAlgebra.radical F L) inferInstance
  have hs := lieQuotientMk_surjective (LieAlgebra.radical F L)
  have hD : ∀ y ∈ (⁅(⊤ : LieIdeal F L), (⊤ : LieIdeal F L)⁆ : LieIdeal F L), f y = 0 := by
    intro y hy
    have hy' : y ∈ (⁅(⊤ : LieIdeal F L), (⊤ : LieIdeal F L)⁆ : LieSubmodule F L L).toSubmodule := hy
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span] at hy'
    clear hy
    induction hy' using Submodule.span_induction with
    | mem z hz => obtain ⟨a, b, rfl⟩ := hz; exact hf _ _
    | zero => exact map_zero f
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul c a _ ha => rw [map_smul, ha, smul_zero]
  ext x
  have hx : lieQuotientMk (LieAlgebra.radical F L) x ∈
      LieIdeal.map (lieQuotientMk (LieAlgebra.radical F L)) ⁅(⊤ : LieIdeal F L), (⊤ : LieIdeal F L)⁆ := by
    rw [LieIdeal.map_bracket_eq _ hs, ← LieHom.idealRange_eq_map,
      LieHom.idealRange_eq_top_of_surjective _ hs, hper]
    exact LieSubmodule.mem_top _
  obtain ⟨⟨y, hy⟩, hxy⟩ := LieIdeal.mem_map_of_surjective hs hx
  have hr : x - y ∈ LieAlgebra.radical F L := by
    rw [← ker_lieQuotientMk (LieAlgebra.radical F L), LieHom.mem_ker, map_sub, hxy, sub_self]
  calc f x = f y + f (x - y) := by rw [← map_add, add_sub_cancel]
    _ = 0 := by rw [hD y hy, hcon _ hr, add_zero]
    _ = (0 : L →ₗ[F] M) x := rfl

end FramedDeformation.LpScSt2
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace LocalHomUniqueness

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem loc_uniq {pol : Prop} {L : Fld} {a : G → OE E} {r₀ : G → BlockMatrix₃ m (OE E)} {ι : Type}
    {Dg : ι → Subgroup G} {R₀ : CompleteNoetherianLocalAlgebra E} {ρ : ι → G → BlockMatrix₃ m R₀.R}
    (h : IsLoc pol L a r₀ Dg R₀ ρ) (A : CompleteNoetherianLocalAlgebra E) (σ : ι → G → BlockMatrix₃ m A.R)
    (hσ : ∀ v, IsContinuousLift pol L a r₀ (Dg v) A (σ v)) (f f' : R₀.R →ₐ[OE E] A.R)
    (hf : ∀ v, ∀ g ∈ Dg v, (ρ v g).map f = σ v g) (hf' : ∀ v, ∀ g ∈ Dg v, (ρ v g).map f' = σ v g) :
    f = f' := (h.2 A σ hσ).unique hf hf'

theorem map_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra (OE E) A]
    [Algebra (OE E) B] [Algebra (OE E) C] (M : BlockMatrix₃ m A) (f : A →ₐ[OE E] B) (g : B →ₐ[OE E] C) :
    M.map (g.comp f) = (M.map f).map g := by
  rw [Matrix.map_map]; rfl

theorem map_mem_spanAlgebraMapPow_of_mem_pow {ϖ : OE E} {c N : ℕ} (hcN : ϖ ^ c ∣ ϖ ^ N) {A B : Type} [CommRing A] [CommRing B]
    [Algebra (OE E) A] [Algebra (OE E) B] (e : A →ₐ[OE E] B) (a : A) (ha : a ∈ spanAlgebraMapPow ϖ N A) :
    e a ∈ spanAlgebraMapPow ϖ c B := by
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  obtain ⟨k, hk⟩ := hcN
  rw [map_mul, ← map_pow, AlgHom.commutes, hk, map_mul, map_pow]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))

end LocalHomUniqueness
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace FamilyLinkPoints

theorem pt_eq (hM : ChainStatements.MapPreservesLift) {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} (D : GlobalLiftingData l E m) (hOk : D.Ok)
    (B : CompleteNoetherianLocalAlgebra E) (σ : FramedPlace D.F D.T → G → BlockMatrix₃ m B.R)
    (hσ : ∀ v, IsContinuousLift D.pol D.L D.a D.R' (dgp D.F D.T D.c v) B (σ v)) (φ : D.R₀.R →ₐ[OE E] B.R)
    (hφ : ∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map φ = σ v g) (b : OPt B) (y : OPt D.R₀)
    (h : ∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map y = (σ v g).map b) : b.comp φ = y := by
  let S := integersCompleteLocal E hOk.fd
  let b' : B.R →ₐ[OE E] S.R := b
  let y₁ : D.R₀.R →ₐ[OE E] S.R := b'.comp φ
  let y₂ : D.R₀.R →ₐ[OE E] S.R := y
  have := LocalHomUniqueness.loc_uniq hOk.locR S (fun v g => (σ v g).map b')
    (fun v => hM _ _ _ _ _ _ _ _ _ _ _ _ (hσ v)) y₁ y₂
    (fun v g hg => by rw [LocalHomUniqueness.map_comp, hφ v g hg]) (fun v g hg => h v g hg)
  exact this

theorem famLink (hM : ChainStatements.MapPreservesLift) : ChainStatements.FamLink := by
  intro l _ E m D ϖ c N A Λ B j rt x₀ Rp ρ f Jp e ψ σ b b' y y' hOk hU hcN hAt hJ hdom hl hJp hσ hx₀ hψ
    hcong hpt
  have hloc := hOk.locR
  obtain ⟨φ, hφ, -⟩ := hloc.2 B σ hσ
  have hfψ : φ.comp f = ψ := by
    refine LocalHomUniqueness.loc_uniq hAt.1 B (fun P g => (ρ P g).map ψ) (fun P => hM _ _ _ _ _ _ _ _ _ _ _ _ (hAt.1.1 P))
      _ _ (fun P g hg => ?_) (fun _ _ _ => rfl)
    rw [LocalHomUniqueness.map_comp, hAt.2 P g hg, hφ (Sum.inl P.1) g (AutomorphyLiftingStatement.loc_mono hOk.cm.le hg), hψ P g hg]
  refine ⟨B, φ, e, b, b', hdom, hl, ?_, ?_, ?_, rfl, ?_, rfl⟩
  · rw [hJ, Ideal.map_le_iff_le_comap]
    intro z hz
    have hz' : ψ z = 0 := hJp hz
    show φ (f z) = 0
    rw [← hz', ← hfψ]; rfl
  · intro r s hs
    rcases Nat.eq_zero_or_pos c with hc0 | hc0
    · subst hc0; simp [spanAlgebraMapPow]
    have hc : spanAlgebraMapPow ϖ c B.R ≤ maximalIdeal B.R := by
      rw [spanAlgebraMapPow, Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.pow_mem_of_mem _ (B.lam ϖ hU.1) c hc0
    let Q := LocalLiftingRing.A.quotientCompleteLocal B (spanAlgebraMapPow ϖ c B.R) hc
    let π : B.R →ₐ[OE E] Q.R := Ideal.Quotient.mkₐ (OE E) (spanAlgebraMapPow ϖ c B.R)
    let eb : A.R ⧸ spanAlgebraMapPow ϖ N A.R →ₐ[OE E] Q.R := Ideal.Quotient.liftₐ (spanAlgebraMapPow ϖ N A.R) (π.comp e) (fun a ha =>
      Ideal.Quotient.eq_zero_iff_mem.2 (LocalHomUniqueness.map_mem_spanAlgebraMapPow_of_mem_pow hcN e a ha))
    have hπ : ∀ u w : B.R, π u = π w ↔ u - w ∈ spanAlgebraMapPow ϖ c B.R := fun u w => Ideal.Quotient.eq
    have heb : ∀ a : A.R, eb (Ideal.Quotient.mk _ a) = π (e a) := fun a => rfl
    have h12 : π.comp φ = (eb.comp j).comp x₀ := by
      refine LocalHomUniqueness.loc_uniq hloc Q (fun v g => (σ v g).map π) (fun v => hM _ _ _ _ _ _ _ _ _ _ _ _ (hσ v))
        _ _ (fun v g hg => by rw [LocalHomUniqueness.map_comp, hφ v g hg]) (fun v g hg => ?_)
      rw [LocalHomUniqueness.map_comp, hx₀ v g hg]
      ext i i'
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (j (rt g i i'))
      show eb (j (rt g i i')) = π (σ v g i i')
      rw [← hs, heb, eq_comm, hπ]
      exact hcong v g hg i i' s hs
    rw [← hπ]
    have := congrArg (fun h => h r) h12
    simp only [AlgHom.comp_apply] at this
    rw [this]
    show eb ((j.comp x₀) r) = _
    rw [← hs]; rfl
  · exact pt_eq hM D hOk B σ hσ φ hφ b y fun v g hg => (hpt v g hg).1
  · exact pt_eq hM D hOk B σ hσ φ hφ b' y' fun v g hg => (hpt v g hg).2

end FamilyLinkPoints
end FramedDeformation
end
end
section

namespace FramedDeformation
namespace ChainStatements

theorem famLink_holds (hM : MapPreservesLift) : FamLink := FamilyLinkPoints.famLink hM

end ChainStatements
end FramedDeformation

end
