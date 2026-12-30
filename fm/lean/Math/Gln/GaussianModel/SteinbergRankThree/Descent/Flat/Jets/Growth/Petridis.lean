import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Copies.Growth.Petridis
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Padding.PetridisApplications

namespace SteinbergRankThree.Hodge.Growth
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Petridis Sys

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {T B M W X Y Z : Sys Ω} {t m q c θ ρ Λ Δ E : ℝ}

def Tames (k : SubField Ω) (Λ t : ℝ) (Z B : Sys Ω) : Prop := ∀ M Y : Sys Ω, k M.source → Y.IsSub k (B * M) →
  (B * M * Z).raw k Λ ≤ (Y * Z).raw k Λ + t * ((B * M).size - Y.size)

def Holds (k : SubField Ω) (ρ Λ : ℝ) (Z W : Sys Ω) (m : ℝ) : Prop :=
  ∀ C : Sys Ω, C.IsSub k W → ρ * Z.rank * (m - (W.size - C.size)) ≤ (C * Z).raw k (ρ * Λ)

theorem Holds.sub (h : Holds k ρ Λ Z T m) (s : W.IsSub k T) : Holds k ρ Λ Z W (m - (T.size - W.size)) := fun C c => by linarith [h C (c.trans s)]

theorem preHull_mul_submodular (k : SubField Ω) (l : 0 ≤ Λ) (C K A : Ω.Sub Unit) (Z : Sys Ω) :
    (sys (C ⊔ K) A * Z).raw k Λ + (sys (C ⊓ K) A * Z).raw k Λ ≤ (sys C A * Z).raw k Λ + (sys K A * Z).raw k Λ := by
  obtain ⟨P, D, S, c, o, a, -, p, d, rfl⟩ := Z.exists_apart₄ C K A A
  have h := unnormalisedHull_submodular (k := k) l (C ⊓ P) (A ⊔ D) (K ⊓ P) (A ⊔ D)
  rw [sup_idem, inf_idem, ← inf_inf_distrib_right, ← (On.indep_compl c p).sup_inf (On.indep_compl o p)] at h
  simpa only [sys_mul c a p d, sys_mul o a p d, sys_mul (Class.sup _ c o) a p d, sys_mul (Class.inf _ c o) a p d, raw_sys_eq_unnormalisedHull] using h

variable [Complete Ω]

theorem Holds.le_rawHull₂ (h : Holds k ρ Λ Z W m) (w : k W.source) (z : Z.Over k F) (p : 0 < ρ) (l : 0 ≤ Λ) : m ≤ W.raw k Λ := by
  obtain ⟨K, s, e, -⟩ := exists_minimiser w l
  have := (h K s).trans (raw_le_mul_rank (source_mem_mul s.source z.source) (by positivity))
  exact le_of_mul_le_mul_left (by rw [rank_mul] at this; rw [e]; linarith) (mul_pos p z.pos)

theorem Tames.rawHull_le_add_mul_sub (h : Tames k (ρ * Λ) (t * (ρ * Z.rank)) Z B) (b : k B.source) (o : k M.source) (z : k Z.source) (s : W.IsSub k (B * M))
    (w : Holds k ρ Λ Z W m) (p : 0 ≤ ρ) (l : 0 ≤ Λ) (t1 : 1 ≤ t) :
    (B * M * Z).raw k (ρ * Λ) ≤ (W * Z).raw k (ρ * Λ) + t * (ρ * Z.rank) * ((B * M).raw k Λ - m) := by
  replace h := fun Y => h M Y o
  have n := source_mem_mul b o
  generalize B * M = U at *
  obtain ⟨C, N, A, c, le, rfl, rfl⟩ := s
  obtain ⟨K, i⟩ : ∃ K, IsMinimiser k Λ N A K := ⟨_, isMinimiser (source_mem_sys.1 n) l A⟩
  have h₁ := h _ (isSub_sys (k.sup c i.mem) (sup_le le i.le) A)
  have h₂ := w _ (isSub_sys (k.inf c i.mem) inf_le_left A)
  have h₃ := Sys.raw_le_mul_rank (X := sys K A * Z) (source_mem_mul (source_mem_sys.2 i.mem) z) (mul_nonneg p l)
  have h₄ := mul_le_mul_of_nonneg_left ((h₂.trans (unnormalizedHull_mul_mono (mul_nonneg p l) inf_le_right le_rfl Z)).trans h₃) (sub_nonneg.2 t1)
  simp only [size_sys, rank_mul, rank_sys, raw_sys_eq_unnormalisedHull, i.eq, excess_of_ge₂ i.le] at *
  linear_combination h₁ + h₂ + h₃ + h₄ + preHull_mul_submodular k (mul_nonneg p l) C K A Z - t * (ρ * Z.rank) * rk_sup_add_inf C K

variable (r : k.Rich)
include r

theorem exists_compl_off {U : Set Site} {M : Ω.Sub Unit} (u : U.Countable) (c : k M) (m : On Uᶜ M) :
    ∃ C, k C ∧ On Uᶜ C ∧ M ⊓ C = ⊥ ∧ rk C = 1 - rk M := by
  obtain ⟨C, c, -, z, -, e⟩ := r.exists_compl_in (le_baseConstantPart c) (Class.top k.toClass : k (⊤ : Ω.Sub Unit))
  obtain ⟨D, d, -, o, h⟩ := exists_sub_off (isSub_sys c le_top M) u (Class.top _) m
  have s := congrArg Sys.size h; have t := congrArg Sys.rank h
  simp only [size_sys, rank_sys, excess_eq_rank_sub_rank_inf₂, inf_comm _ M, z, rk_bot] at s t
  exact ⟨D, d, o, rk_eq_zero.1 (by linarith), by simp [s, e, excess_eq_rank_sub_rank_inf₂]⟩

theorem exists_tames (o : k T.source) (z : k Z.source) (l : 0 ≤ Λ) (t : ℝ) : ∃ B : Sys Ω, B.IsSub k T ∧ Tames k Λ t Z B ∧
    ∀ C : Sys Ω, C.IsSub k T → (B * Z).raw k Λ - t * B.size ≤ (C * Z).raw k Λ - t * C.size := by
  obtain ⟨P, D, N, A, U, u, p, d, n, a, rfl, rfl⟩ := Sys.exists_pair Z T
  rw [source_mem_sys] at z
  have mul {N A} (n : On Uᶜ N) (a : On Uᶜ A) := sys_mul_of_disjoint disjoint_compl_left n a p d
  obtain ⟨B, top⟩ : ∃ B, IsMaximiser (IsAdmissibleSubspace k U N) (fun B => t * rk B - rawHull k Λ (B ⊓ P) (A ⊔ D)) B := ⟨_, (supermodular_rk_sub_rawHull p l ..).least⟩
  have ⟨kb, b, le⟩ := top.mem
  refine ⟨_, isSub_sys kb le A, fun M Y km hy => ?_, fun C s => ?_⟩
  swap
  · obtain ⟨C, c, i, off, rfl⟩ := exists_sub_off s u n a
    simp only [size_sys, mul off a, mul b a, raw_sys_eq_unnormalisedHull]
    linarith [top.le (Y := C) ⟨c, off, i⟩]
  obtain ⟨S, s, sub, b', a'⟩ := Site.exists_large ((Site.eventually_subset u).and ((eventually_on B).and (eventually_on A)))
  obtain ⟨M, E, W, -, w, m, e, rfl⟩ := M.exists_off s
  replace m := On.compl m w; replace e := On.compl e w
  rw [source_mem_sys] at km
  have off {X : Ω.Sub Unit} (x : On Sᶜ X) : On Uᶜ X := On.mono x (by gcongr)
  have bm := Class.inf _ b (off m); have ae := Class.sup _ a (off e)
  rw [sys_mul b' a' m e] at hy ⊢
  obtain ⟨Y, ky, i, y, rfl⟩ := exists_sub_off hy u bm ae
  obtain ⟨C, kc, c, meet, rank⟩ := exists_compl_off r s km m
  have const {C} (kc : k C) (c : On Sᶜ C) : rawHull k Λ (B ⊓ C ⊓ P) (A ⊔ D) = rawHull k Λ (B ⊓ P) (A ⊔ D) * rk C := by
    rw [inf_right_comm, unnormalisedHull_inf_const r l (k.inf kb z) kc (Class.inf _ b' (On.mono p sub)) (Class.sup _ a' (On.mono d sub)) c]
  have bc := Class.inf _ b (off c)
  have h₁ := top.le (Y := Y ⊔ B ⊓ C) ⟨k.sup ky (k.inf kb kc), Class.sup _ y bc, (sup_le (i.trans inf_le_left) inf_le_left).trans le⟩
  have h₂ := unnormalisedHull_sup_le (k := k) l (Y ⊓ P) (B ⊓ C ⊓ P) (A ⊔ D)
  rw [← (On.indep_compl p y).symm.sup_inf (On.indep_compl p bc).symm, const kc c, rank] at h₂
  have h₃ := rk_sup_add_inf Y (B ⊓ C)
  rw [eq_bot_mono (inf_le_inf (i.trans inf_le_right) (inf_le_right (a := B))) meet, rk_bot, (On.indep_compl b' c).rk_inf, rank] at h₃
  have h₄ := unnormalisedHull_submodular (k := k) l (B ⊓ M ⊓ P) (A ⊔ D) (Y ⊓ P) (A ⊔ E ⊔ D)
  have j : A ⊔ D ≤ A ⊔ E ⊔ D := sup_le_sup_right le_sup_left _
  rw [sup_eq_left.2 (inf_le_inf_right P i), inf_eq_right.2 (inf_le_inf_right P i), sup_eq_right.2 j, inf_eq_left.2 j, const km m] at h₄
  simp only [mul bm ae, mul y ae, raw_sys_eq_unnormalisedHull, size_sys, (On.indep_compl b' m).rk_inf]
  linear_combination h₁ + h₂ - t * h₃ + h₄

variable (swaps : k.Swaps F)
include swaps

theorem exists_unit (o : X.Over k F) : ∃ Q : Sys Ω, Q.IsSub k X ∧ Q.rank = X.rank ∧ Q.size = X.rank ∧
    ∀ Y : Sys Ω, k Y.source → ∀ Λ ≥ 0, (Y * Q).raw k Λ = Y.raw k Λ * X.rank := by
  obtain ⟨M, B, rfl⟩ := X.exists_rep
  obtain ⟨m, b, -⟩ := over_sys.1 o
  obtain ⟨P, p, l, z, -, e⟩ := r.exists_compl_in (r.swaps_iff_le_exchangeable.1 swaps b) m
  have z : P ⊓ B = ⊥ := by simpa [inf_comm]
  refine ⟨_, isSub_sys p l B, by simp [excess_eq_rank_sub_rank_inf₂ P, z, e], by simp [e], fun Y y Λ l => ?_⟩
  rw [mul_comm, unnormalizedHull_mul_congr (A' := ⊥) p y l (by simpa), mul_comm, unnormalizedHull_mul_const r y (by simpa) (kernel_mem_sys.2 (Class.bot _)) l]
  simp [e]

theorem Tames.pow (h : Tames k Λ (t * X.rank) X B) (b : k B.source) (x : X.Over k F) (l : 0 ≤ Λ) (t1 : 1 ≤ t) (d : 0 ≤ Δ)
    (first : (B * X).raw k Λ ≤ X.rank * (B.raw k Λ + Δ)) (j : ℕ) : (B * X ^ j).raw k Λ ≤ X.rank ^ j * (B.raw k Λ + j * t ^ j * Δ) := by
  obtain ⟨Q, s, -, -, e⟩ := exists_unit r swaps x
  have := x.pos
  have step (i : ℕ) : (B * X ^ (i + 1)).raw k Λ ≤ X.rank * ((B * X ^ i).raw k Λ + X.rank ^ i * t ^ i * Δ) := by
    induction i with
    | zero => simpa
    | succ i ih =>
      have o := source_mem_mul b (x.pow i).source
      have g := Tames.rawHull_le_add_mul_sub (ρ := 1) (Λ := Λ) (t := t) (W := B * X ^ i * Q) (m := (B * X ^ i * Q).raw k Λ) (by simpa using h) b (x.pow (i + 1)).source x.source
        (by simpa only [pow_succ, mul_assoc] using s.mul_left o) (fun C c => by
          simp only [one_mul]
          linear_combination unnormalizedHull_le_mul r c.source x.source l + X.rank * c.unnormalizedHull_le_add l) zero_le_one l t1
      rw [one_mul, mul_right_comm _ Q, e _ o _ l, e _ (source_mem_mul o x.source) _ l, mul_assoc B, mul_assoc B, ← pow_succ, ← pow_succ] at g
      linear_combination g + t * X.rank * ih
  induction j with
  | zero => simp
  | succ j ih =>
    grw [step, ih, ← pow_le_pow_right₀ t1 (Nat.le_add_right j 1)]
    push_cast; exact le_of_eq (by ring)

theorem exists_large (o : k T.source) (x : X.Over k F) (l : 0 ≤ Λ) (d : 0 < Δ) (θ0 : 0 < θ) (θ1 : θ ≤ 1) {j N : ℕ} (j0 : 0 < j) (many : 2 < N * θ ^ 3)
    (lo : m ≤ T.raw k Λ) (hi : (T * X).raw k Λ ≤ X.rank * (m + Δ)) : ∃ J ∈ Finset.Icc j (2 ^ N * j), ∃ B : Sys Ω, B.IsSub k T ∧
      T.size - B.size ≤ θ ^ 2 * (J * Δ) ∧ (B * X ^ J).raw k Λ ≤ X.rank ^ J * (m + Δ + (1 + 2 * θ) * (J * Δ)) := by
  have x0 := x.pos
  choose B s tame min using fun i : ℕ => exists_tames r o x.source l ((1 + θ / (2 ^ i * j : ℕ)) * X.rank)
  have low (i) := unnormalizedHull_le_mul r (s i).source x.source l
  have cost (i) : 0 ≤ θ / (2 ^ i * j : ℕ) * (T.size - (B i).size) := mul_nonneg (by positivity) (sub_nonneg.2 (s i).size_le)
  obtain ⟨i, lt, small⟩ : ∃ i < N, T.size - (B i).size ≤ θ ^ 2 * ((2 ^ i * j : ℕ) * Δ) := by
    by_contra! h
    have (i) (le : i ≤ N) : (B i * X).raw k Λ + (1 + θ / (2 ^ i * j : ℕ)) * X.rank * (T.size - (B i).size) ≤ X.rank * (m + Δ - i * θ ^ 3 * Δ / 2) := by
      induction i with
      | zero => linear_combination (norm := (simp only [Nat.cast_zero]; linarith only)) min 0 T (.refl o) + hi
      | succ i ih =>
        have : θ ^ 3 * Δ ≤ θ / (2 ^ i * j : ℕ) * (T.size - (B i).size) := by grw [← h i le]; field_simp; rfl
        linear_combination (norm := (push_cast; ring_nf; rfl)) ih (by omega) + min (i + 1) _ (s i) + X.rank / 2 * this
    refine lt_irrefl (0 : ℝ) ?_
    linear_combination this N le_rfl + low N + X.rank * (cost N + lo + (s N).unnormalizedHull_le_add l + Δ / 2 * many)
  refine ⟨2 ^ i * j, Finset.mem_Icc.2 ⟨Nat.le_mul_of_pos_left _ (by positivity), by gcongr⟩, _, s i, small, ?_⟩
  have b : (B i).raw k Λ ≤ m + Δ := ((s i).raw_le_raw l).trans (le_of_mul_le_mul_left (by linarith [unnormalizedHull_le_mul r o x.source l]) x0)
  have e : θ.exp ≤ 1 + 2 * θ := by linarith [le_of_abs_le (Real.abs_exp_sub_one_le (x := θ) (by rwa [abs_of_pos θ0])), abs_of_pos θ0]
  grw [(tame i).pow r swaps (s i).source x l (le_add_of_nonneg_right (by positivity)) d.le
    (by linear_combination min i T (.refl o) + hi + X.rank * (cost i + lo + (s i).unnormalizedHull_le_add l)), pow_le_exp θ0.le, b, e]
  linarith only

theorem exists_finer (s : B.IsSub k T) (y : Y.Over k F) (z : Z.Over k F) (p : 0 < ρ) (l : 0 ≤ Λ) (θ0 : 0 < θ) (θ1 : θ ≤ 1) (e : 0 ≤ E)
    (holds : ∀ Q : Sys Ω, Q.Over k F → Holds k ρ Λ Z (T * Q) (m * Q.rank)) (few : (T * Z).raw k (ρ * Λ) ≤ ρ * Z.rank * (m + θ ^ 2 * E))
    (large : T.size - B.size ≤ θ ^ 2 * E) (slow : (B * Y).raw k Λ ≤ Y.rank * (m + (1 + 3 * θ) * E)) :
    ∃ C : Sys Ω, C.IsSub k T ∧ T.size - C.size ≤ 3 * θ * E ∧ (C * Y * Z).raw k (ρ * Λ) ≤ ρ * Z.rank * Y.rank * (m + (1 + 14 * θ) * E) := by
  have := y.pos; have := z.pos
  have l' := mul_nonneg p.le l
  obtain ⟨C, c, tame, min⟩ := exists_tames r s.source z.source l' ((1 + θ) * (ρ * Z.rank))
  have few {B : Sys Ω} (s : B.IsSub k T) := ((s.mul_right z.source).raw_le_raw l').trans few
  have t := c.trans s
  have small : T.size - C.size ≤ 3 * θ * E := le_of_mul_le_mul_left (a := θ * (ρ * Z.rank)) (by
    have h := holds 1 .one C (by simpa)
    simp only [mul_one, rank_one] at h
    linear_combination h + min B (.refl s.source) + few s + ρ * Z.rank * ((1 + θ) * large + θ ^ 2 * E * θ1)) (by positivity)
  obtain ⟨Q, q, rank, size, raw⟩ := exists_unit r swaps y
  have h := tame.rawHull_le_add_mul_sub c.source y.source z.source (q.mul_left c.source) ((holds Q (q.over y (rank ▸ y.pos))).sub (t.mul_right q.source)) p.le l (by linarith)
  rw [mul_right_comm C Q, raw _ (source_mem_mul c.source z.source) _ l', size_mul, size_mul, rank, size] at h
  exact ⟨C, t, small, by linear_combination h + Y.rank * few t + ρ * Z.rank * ((1 + θ) * ((c.mul_right y.source).raw_le_raw l + slow + Y.rank * small) +
    7 * Y.rank * θ * E * θ1)⟩

end SteinbergRankThree.Hodge.Growth
