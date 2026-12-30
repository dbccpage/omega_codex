import Gln.GaussianModel.RankTwo.GenericSurface.Bases.Entropy

noncomputable section
namespace RankTwoForms.Bases
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Yomdin Real Finset Filter Topology
open Descent.Counting (Profile area profile_min area_min)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {X M : Sys Ω} {G : Sys Ω → ℝ} {q Λ C : ℝ} {a b l : ℕ}

structure Chain (k F : SubField Ω) (X : Sys Ω) (q : ℝ) where
  n : ℕ
  «over» : X.Over k F
  le : k ≤ F
  ratio : 1 < q

namespace Chain
variable (L : Chain k F X q)

def step (l : ℕ) : Ω.Sub Unit := if l ≤ L.n then minimiser k (q ^ l) X.source X.kernel else ⊥

def slice (a b : ℕ) : Sys Ω := sys (L.step a) (X.kernel ⊔ L.step b)

abbrev piece (l : ℕ) : Sys Ω := L.slice l (l + 1)

def w (l : ℕ) : ℝ := (L.piece l).rank / X.rank

abbrev all : Finset ℕ := range (L.n + 1)

omit [Complete Ω] in
include L in
theorem pos : 0 < q := one_pos.trans L.ratio

theorem minimises (h : l ≤ L.n) : IsMinimiser k (q ^ l) X.source X.kernel (L.step l) := by
  simpa [step, h] using isMinimiser L.over.1 (pow_pos L.pos l).le X.kernel

theorem step_mem (l) : k (L.step l) := by by_cases h : l ≤ L.n; exact (L.minimises h).mem; simp [step, h]

theorem step_anti : Antitone L.step := fun a b le => by
  by_cases h : b ≤ L.n
  · simpa [step, h, le.trans h] using minimiser_mono L.over.1 L.over.1 (pow_pos L.pos a).le (pow_le_pow_right₀ L.ratio.le le) le_rfl le_rfl
  · simp [step, h]

@[simp] theorem step_zero : L.step 0 = X.source := by simpa [step] using minimiser_of_le_one L.over.1 zero_le_one le_rfl
@[simp] theorem step_last : L.step (L.n + 1) = ⊥ := by simp [step]
@[simp] theorem slice_all : L.slice 0 (L.n + 1) = X := by simp [slice]
theorem slice_in (a b) : In k F (L.slice a b) := in_sys.2 ⟨L.step_mem a, Class.sup _ L.over.2 (L.le (L.step_mem b))⟩
theorem w_nonneg (l) : 0 ≤ L.w l := div_nonneg (Sys.rank_nonneg _) X.rank_nonneg
theorem rank_piece : (L.piece l).rank = L.w l * X.rank := (div_mul_cancel₀ _ L.over.pos.ne').symm
theorem over_piece (p : 0 < L.w l) : (L.piece l).Over k F := ⟨(L.slice_in ..).1, (L.slice_in ..).2, L.rank_piece ▸ mul_pos p L.over.pos⟩

theorem rank_slice (h : a ≤ b) : (L.slice a b).rank = exc (L.step a) X.kernel - exc (L.step b) X.kernel := by
  rw [slice, Sys.rank_sys, Hulls.exc_sup_eq_sub_of_le (L.step_anti h)]

theorem sum_w (h : a ≤ b) : ∑ l ∈ Ico a b, L.w l = (L.slice a b).rank / X.rank := by
  induction b, h using Nat.le_induction with
  | base => simp [L.rank_slice]
  | succ b h e => rw [sum_Ico_succ_top h, e, w, L.rank_slice h, L.rank_slice b.le_succ, L.rank_slice (by omega)]; ring

@[simp] theorem sum_all : ∑ l ∈ L.all, L.w l = 1 := by simpa [L.over.pos.ne'] using L.sum_w (Nat.zero_le (L.n + 1))

theorem full (m : l ∈ L.all) (p : 0 < L.w l) : (L.piece l).hull k (q ^ l) = q ^ l := by
  rw [Sys.hull_eq_div, div_eq_iff (L.over_piece p).pos.ne']
  simpa [slice] using (L.minimises (mem_range_succ_iff.1 m)).unnormalisedHull_self (pow_pos L.pos l).le le_rfl le_sup_left

theorem mean_le {s : Finset ℕ} {f g : ℕ → ℝ} (h : ∀ l ∈ s, 0 < L.w l → f l ≤ g l) : ∑ l ∈ s, L.w l * f l ≤ ∑ l ∈ s, L.w l * g l :=
  sum_le_sum fun l m => (L.w_nonneg l).eq_or_lt.elim (fun z => by simp [← z]) fun p => mul_le_mul_of_nonneg_left (h l m p) p.le

theorem sum_slice (g : IsSuperadditive k F G) (h : a ≤ b) : ∑ l ∈ Ico a b, G (L.piece l) ≤ G (L.slice a b) := by
  induction b, h using Nat.le_induction with
  | base => simpa using g.1 (L.slice_in a a)
  | succ b h e =>
    have := g.2 (L.step_mem b) (L.step_mem a) (in_sys.1 (L.slice_in a (b + 1))).2 (L.step_anti h)
    rw [sup_assoc, sup_of_le_right (L.step_anti b.le_succ), add_comm] at this
    grw [sum_Ico_succ_top h, e]; exact this

theorem sum_le (g : IsSuperadditive k F fun X => X.rank * G X) : ∑ l ∈ L.all, L.w l * G (L.piece l) ≤ G X := by
  simpa [w, div_mul_eq_mul_div, ← sum_div, div_le_iff₀' L.over.pos] using L.sum_slice g (Nat.zero_le (L.n + 1))

theorem sum_ent (m : M.Over k F) : ∑ l ∈ L.all, L.w l * ent k (L.piece l * M) ≤ ent k (X * M) := by
  have := L.sum_le (G := fun X => mean k (X * M) fun u => u) (by
    simpa [mul_right_comm _ M.rank, m.pos.ne'] using (isSuperadditive_mean (F := F) .id m.1).div m.pos.le)
  simpa [ent, mul_sub] using this

theorem sum_hull {F'} (m : M.Over k F') (z : 0 ≤ Λ) (h : a ≤ b) :
    ∑ l ∈ Ico a b, L.w l * (L.piece l * M).hull k Λ ≤ (∑ l ∈ Ico a b, L.w l) * (L.slice a b * M).hull k Λ := by
  rw [L.sum_w h]
  simp only [w, div_mul_eq_mul_div, Sys.rank_mul_hull_mul (L.slice_in ..).1 m z, ← sum_div]
  have := m.pos; have := L.over.pos
  grw [L.sum_slice (.raw M z) h]

theorem raw_le_sum_add_rawHull (z : 0 ≤ Λ) (h : b ≤ L.n) :
    X.raw k Λ ≤ X.rank * ∑ l ∈ range b, L.w l * min (q ^ (l + 1)) Λ + rawHull k Λ (L.step b) X.kernel := by
  induction b with
  | zero => simp [Sys.raw]
  | succ b e =>
    have s := ((L.minimises h).restrict (L.step_mem b) (L.step_anti b.le_succ) (L.minimises (by omega)).le).split z
    have t := ((L.minimises (l := b) (by omega)).layer (L.minimises h) z).2
    rw [← Sys.rank_sys, ← slice, L.rank_piece] at t
    rw [sum_range_succ]; linarith [e (by omega)]

theorem last_le : L.w L.n ≤ (q ^ L.n)⁻¹ / X.rank := by
  have p := pow_pos L.pos L.n
  refine div_le_div_of_nonneg_right ?_ X.rank_nonneg
  rw [← one_div, le_div_iff₀' p]
  simpa [slice] using (L.minimises le_rfl).mul_share_le.trans ((unnormalisedHull_le_rk p.le).trans (rk_le_one _))

theorem profile_sum {s : Finset ℕ} {f : ℕ → ℝ → ℝ} (sub : s ⊆ L.all) (p : ∀ l, Profile (f l)) : Profile fun u => ∑ l ∈ s, L.w l * f l u := by
  choose B b using fun l => (p l).4
  refine ⟨fun a b => L.mean_le fun l _ _ => (p l).1 a b, fun a => sum_nonneg fun l _ => mul_nonneg (L.w_nonneg l) ((p l).2 a), fun a => ?_,
    _, fun u a => L.mean_le fun l _ _ => b l u a⟩
  grw [L.mean_le fun l _ _ => (p l).3 a, ← sum_mul, sum_le_sum_of_subset_of_nonneg sub fun l _ _ => L.w_nonneg l, L.sum_all, one_mul]

theorem ent_le : ent k X ≤ ∑ l ∈ L.all, L.w l * log (q ^ l) + log q + (q ^ L.n)⁻¹ / X.rank * (1 + log (q ^ L.n)) := by
  have p := pow_pos L.pos; have o (l : ℕ) := one_le_pow₀ (n := l) L.ratio.le; have r := L.over.pos
  have := area_le [(-1, X.hull k), (1, fun u => ∑ l ∈ L.all, L.w l * min (q ^ (l + 1)) u), ((q ^ L.n)⁻¹ / X.rank, min (q ^ L.n))] (fun u l => by
    have z := zero_le_one.trans l
    have a : rawHull k u (L.step L.n) X.kernel ≤ (q ^ L.n)⁻¹ * min (q ^ L.n) u := by
      rw [mul_min_of_nonneg _ _ (inv_pos.2 (p _)).le, inv_mul_cancel₀ (p _).ne', mul_comm]
      refine le_min ((unnormalisedHull_le_rk z).trans (rk_le_one _)) ((unnormalisedHull_le_mul (L.step_mem _) z).trans (mul_le_mul_of_nonneg_left ?_ z))
      simpa [slice] using (div_le_div_iff_of_pos_right r).1 L.last_le
    have b := L.raw_le_sum_add_rawHull z le_rfl
    grw [a, L.over.raw_eq_rank_mul_hull, ← le_div_iff₀' r, add_div, mul_div_cancel_left₀ _ r.ne'] at b
    simp [sum_range_succ]
    linear_combination b + mul_nonneg (L.w_nonneg L.n) (le_min (p (L.n + 1)).le z))
    (by simp [profile L.over.1, profile_min, (p _).le, L.profile_sum])
  simp only [List.map, List.sum_cons, List.sum_nil, area_sum _ _ fun l => profile_min (p (l + 1)).le, area_min (o _)] at this
  simp [ent, mean, add_mul, mul_add, sum_add_distrib, ← sum_mul] at this ⊢
  linarith

end Chain

structure Layers (k F : SubField Ω) (X : Sys Ω) (q : ℝ) extends Chain k F X q where
  last : toChain.w n ≤ log q
  entropy : ent k X ≤ ∑ l ∈ toChain.all, toChain.w l * log (q ^ l) + 2 * log q

theorem nonempty_layers (x : X.Over k F) (le : k ≤ F) (o : 1 < q) : Nonempty (Layers k F X q) := by
  have a := (tendsto_pow_atTop_atTop_of_one_lt o).inv_tendsto_atTop.div_const X.rank
  have b := a.add ((tendsto_pow_const_div_const_pow_of_one_lt 1 o).mul_const (log q / X.rank))
  obtain ⟨n, a, b⟩ := ((a.eventually_le_const (u := log q) (by simpa using log_pos o)).and
    (b.eventually_le_const (u := log q) (by simpa using log_pos o))).exists
  let L : Chain k F X q := ⟨n, x, le, o⟩
  refine ⟨L, L.last_le.trans a, L.ent_le.trans ?_⟩
  rw [log_pow q L.n]; dsimp only [Pi.inv_apply] at b
  linear_combination (norm := (simp only [L]; ring_nf; rfl)) b

namespace Layers
variable (L : Layers k F X q) (r : k.Rich)
include r

theorem sum_max (m : M.Over k F) : ∑ l ∈ L.all, L.w l * max (log (q ^ l)) (ent k M) ≤ ent k (X * M) := by
  refine (L.mean_le fun l a p => max_le ?_ (mul_comm M _ ▸ ent_le_mul r m.1 (L.over_piece p))).trans (L.sum_ent m)
  have o := one_le_pow₀ (n := l) L.ratio.le
  have x := (L.over_piece p).1
  grw [← cap_eq x o (L.full a p), cap_le_ent x o, ent_le_mul r x m]

theorem deviation (h : ent k (X ^ 2) ≤ ent k X + C) : ∑ l ∈ L.all, L.w l * |log (q ^ l) - ent k X| ≤ 2 * C + 2 * log q := by
  have e (w a b : ℝ) : w * |a - b| = 2 * (w * max a b) - w * a - w * b := by grind
  simp only [e, sum_sub_distrib, ← mul_sum, ← sum_mul, L.sum_all]
  linarith [L.sum_max r L.over, L.entropy, sq X ▸ h]

theorem tail {j : ℕ} (c : 0 ≤ C) (h : ent k (X ^ (j + 1)) < ent k X + C / 2) : j * ∑ l ∈ L.all with ent k X + C < log (q ^ l), L.w l ≤ 1 := by
  generalize e : ∑ l ∈ L.all with ent k X + C < log (q ^ l), L.w l = σ
  have s0 : 0 ≤ σ := e ▸ sum_nonneg fun l _ => L.w_nonneg l
  have s1 : 0 ≤ 1 - σ := sub_nonneg.2 (e ▸ L.sum_all ▸ sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun l _ _ => L.w_nonneg l)
  have st {M} (m : M.Over k F) : ent k M + σ * (ent k X + C - ent k M) ≤ ent k (X * M) := by
    grw [← L.sum_max r m, ← L.mean_le (f := fun l => ent k M + if ent k X + C < log (q ^ l) then ent k X + C - ent k M else 0) (by grind)]
    simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, ← sum_filter, ← sum_mul, L.sum_all, e, one_mul, le_rfl]
  have key (j : ℕ) : (1 + j * σ) * (ent k X + C - ent k (X ^ (j + 1))) ≤ C := by
    induction j with
    | zero => simp
    | succ j h =>
      have a := st (L.over.pow (j + 1))
      have p : 0 < 1 + j * σ := by positivity
      rw [← pow_succ'] at a; push_cast
      refine le_of_mul_le_mul_left ?_ p
      linear_combination (1 + j * σ) * (1 + (j + 1) * σ) * a + (1 + (j + 1) * σ) * (1 - σ) * h + (j + 1) * σ ^ 2 * c
  by_contra! n
  nlinarith [key j]

end Layers
end RankTwoForms.Bases
