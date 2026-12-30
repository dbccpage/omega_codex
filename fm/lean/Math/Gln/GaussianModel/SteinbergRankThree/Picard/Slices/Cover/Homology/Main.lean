import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.Homology.PencilHomology

namespace SteinbergRankThree.Picard.Graded
open GaussianFoundations Finset Homology

variable {ι σ S : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [LinearOrder σ] [CommRing S] {sec : (ι → ℕ) → AddSubgroup S} {W : ι → ℕ}
  {P : ι → Fin 2 → S} {d : σ → ι → ℕ} {w : σ → S} (p : ∀ i c, P i c ∈ sec (Pi.single i 1)) (h : ∀ c, w c ∈ sec (d c))

omit [Fintype ι] in
private theorem single_le_one (i : ι) : (Pi.single i 1 : ι → ℕ) ≤ 1 := fun j => by by_cases e : j = i <;> simp [e]

structure Cuts (U : Graded sec W) (ray : Set (ι → ℕ)) (ε : ℝ) : Prop where
  inj {i a b x} : a + Pi.single i 1 = b → b ≤ W → x ∈ U.top a → U.act a b (P i 0) x ∈ U.bot b → x ∈ U.bot a
  mid {i a b c y z} : a + Pi.single i 1 = b → b + Pi.single i 1 = c → c ≤ W → y ∈ U.top b → z ∈ U.top b →
    U.act b c (P i 0) z - U.act b c (P i 1) y ∈ U.bot c → ∃ x ∈ U.top a, y - U.act a b (P i 0) x ∈ U.bot b
  fibre (i) : ∃ (n : ℕ) (e : ι → ℕ) (f : Fin n ↪o σ), (∀ c, d (f c) = e) ∧ (U.modulo (U.multiples univ (p i))).Exact e (fun c => w (f c)) ε
  ray_one {k} : k ∈ ray → k + 1 ∈ ray
  ray_add {k} : k ∈ ray → ∀ c, k + d c ∈ ray
  regular {k J c x} : k ∈ ray → c ∉ J → k + d c ≤ W → x ∈ U.top k → U.act k (k + d c) (w c) x ∈ (U.multiples J h).obj (k + d c) →
    x ∈ (U.multiples J h).obj k

section
variable {p h} {U : Graded sec W} {ray : Set (ι → ℕ)} {ε : ℝ} {a : ι → ℕ} (u : U.Cuts p h ray ε)
include u

theorem Cuts.row (o : 0 ≤ ε) {i} (l : a + Pi.single i 1 + Pi.single i 1 + ∑ c, d c ≤ W) :
    Row (Pi.single i 1) U d w (P i) a (a + Pi.single i 1) (a + Pi.single i 1 + Pi.single i 1) (2 ^ Fintype.card σ * ε) :=
  let ⟨_, _, _, q, x⟩ := u.fibre i
  ⟨h, p i, rfl, rfl, l, u.inj, u.mid, defect_cube_le (good_cube h l) l q o x⟩

theorem Cuts.lower_eq (m : a ∈ ray) (l : a + ∑ c, d c ≤ W) {r} (k : r ≤ Fintype.card σ) : lower U d w a r = 0 := by
  have on (I : Finset σ) : a + ∑ c ∈ I, d c ∈ ray := by
    induction I using Finset.cons_induction with
    | empty => simpa
    | cons c I _ m => rw [sum_cons, add_comm (d c), ← add_assoc]; exact u.ray_add m c
  refine excess_eq_zero₂.2 ((good_cube h l).exact_below (fun I c i J s x t => ?_) k)
  rw [span_cube h l s, span_cube h l (s.trans (erase_subset ..))]
  have := u.regular (x := x) (on (I.erase c)) (subset_erase.1 s).2
  rw [degree_edge i] at this
  exact this (window l) t

end

variable (W) in
theorem exists_lower_le {r} (l : r ≤ Fintype.card σ) : ∃ C ≥ 0, ∀ (U : Graded sec W) ray, ∀ ε ≥ 0, U.Cuts p h ray ε → ∀ k ∈ ray,
    k + (fun _ => r) + ∑ c, d c ≤ W → ∀ a ≤ k, lower U d w a r ≤ C * ε := by
  induction r with
  | zero =>
    refine ⟨0, le_rfl, fun U _ ε _ _ _ _ _ a _ => (excess_eq_zero₂.2 fun x m => ?_).trans_le (by simp)⟩
    obtain rfl : x = 0 := chain_ext fun I => (Cube.mem_below.1 m.1).2 I (by simp)
    exact zero_mem _
  | succ r ih =>
  obtain ⟨C, q, ih⟩ := ih (by omega)
  refine ⟨2 ^ (∑ i, W i) * (C + 2 ^ Fintype.card σ), by positivity, fun U ray ε o u k m b => ?_⟩
  have top : k + ∑ c, d c ≤ W := le_trans (add_le_add le_self_add le_rfl) b
  have pos : 0 ≤ (C + 2 ^ Fintype.card σ) * ε := by positivity
  suffices ∀ t, ∀ a ≤ k, ∑ i, k i ≤ ∑ i, a i + t → lower U d w a (r + 1) ≤ (2 ^ t - 1) * ((C + 2 ^ Fintype.card σ) * ε) from fun a s => by
    linarith [this (∑ i, W i) a s (le_add_left (sum_le_sum fun i _ => (le_self_add.trans top) i))]
  intro t a s e
  induction t generalizing a with
  | zero =>
    obtain rfl : a = k := s.eq_of_not_lt fun s => (Fintype.sum_strictMono s).not_ge e
    simp [u.lower_eq m top l]
  | succ t next =>
  obtain rfl | s := s.eq_or_lt
  · rw [u.lower_eq m top l]; exact mul_nonneg (sub_nonneg.2 (one_le_pow₀ one_le_two)) pos
  obtain ⟨s, i, n⟩ := Pi.lt_def.1 s
  replace s : a + Pi.single i 1 ≤ k := fun j => by by_cases e : j = i <;> simp [e, n, s j]
  have s' : a + Pi.single i 1 + Pi.single i 1 ≤ k + 1 := add_le_add s (single_le_one i)
  replace b : k + 1 + (fun _ => r) + ∑ c, d c ≤ W := by rwa [add_assoc k, add_comm 1]
  have := (u.row o (le_trans (add_le_add (le_add_right s') le_rfl) b)).lower_succ r
  rw [pow_succ]
  linarith [next _ s (by simpa [sum_add_distrib, add_assoc, add_comm 1] using e), ih U ray ε o u _ (u.ray_one m) b _ s']

variable (W) in
theorem exists_defect_le : ∃ C, ∀ (U : Graded sec W) ray, ∀ ε ≥ 0, U.Cuts p h ray ε → ∀ k ∈ ray, k + (fun _ => Fintype.card σ + 3) + ∑ c, d c ≤ W →
    ∀ a ≤ k, ∀ i, (U.modulo (U.multiples univ h)).defect (a + ∑ c, d c) (Pi.single i 1) (P i) ≤ C * ε := by
  obtain ⟨C, -, low⟩ := exists_lower_le W p h le_rfl
  refine ⟨C + 3 * 2 ^ Fintype.card σ, fun U ray ε o u k m b a s i => ?_⟩
  replace s := add_le_add (add_le_add s (single_le_one i)) (single_le_one i)
  replace b : k + 1 + 1 + (fun _ => Fintype.card σ) + ∑ c, d c ≤ W := le_trans (add_le_add (fun j => by simp; omega) le_rfl) b
  linarith [(u.row o (le_trans (add_le_add (le_add_right s) le_rfl) b)).defect_le, low U ray ε o u _ (u.ray_one (u.ray_one m)) b _ s]

end SteinbergRankThree.Picard.Graded
