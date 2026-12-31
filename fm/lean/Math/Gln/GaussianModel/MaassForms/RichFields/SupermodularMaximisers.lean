import Gln.GaussianModel.MaassForms.RichFields.CompleteLattice

noncomputable section
namespace Maass
open GaussianFoundations Lin.Sub Filter Topology
variable {L : Lin} {ι : Type} [Finite ι] {P P' : L.Sub ι → Prop} {f f' : L.Sub ι → ℝ} {X Y : L.Sub ι}

structure IsMaximiser (P : L.Sub ι → Prop) (f : L.Sub ι → ℝ) (X : L.Sub ι) : Prop where
  mem : P X
  le ⦃Y : L.Sub ι⦄ : P Y → f Y ≤ f X

omit [Finite ι] in
theorem IsMaximiser.of_le (x : IsMaximiser P f X) (y : P Y) (l : f X ≤ f Y) : IsMaximiser P f Y := ⟨y, fun _ z => (x.le z).trans l⟩

omit [Finite ι] in
theorem IsMaximiser.apply_eq (x : IsMaximiser P f X) (y : IsMaximiser P f Y) : f X = f Y := (y.le x.mem).antisymm (x.le y.mem)

section Ranked
variable [Ranked L]

structure Supermodular (P : L.Sub ι → Prop) (f : L.Sub ι → ℝ) : Prop where
  nonempty : ∃ X, P X
  sup {X Y : L.Sub ι} : P X → P Y → P (X ⊔ Y)
  inf {X Y : L.Sub ι} : P X → P Y → P (X ⊓ Y)
  add_le {X Y : L.Sub ι} : P X → P Y → f X + f Y ≤ f (X ⊔ Y) + f (X ⊓ Y)
  closed (c : ℝ) : IsClosed {X | P X ∧ c ≤ f X}
  bounded : ∃ C, ∀ X, P X → f X ≤ C

variable [Complete L]

def leastMax (P : L.Sub ι → Prop) (f : L.Sub ι → ℝ) : L.Sub ι := ⨅ X : {X // IsMaximiser P f X}, X.1
def greatestMax (P : L.Sub ι → Prop) (f : L.Sub ι → ℝ) : L.Sub ι := ⨆ X : {X // IsMaximiser P f X}, X.1

theorem IsMaximiser.leastMax_le (x : IsMaximiser P f X) : leastMax P f ≤ X := iInf_le_of_le ⟨X, x⟩ le_rfl
theorem IsMaximiser.le_greatestMax (x : IsMaximiser P f X) : X ≤ greatestMax P f := le_iSup_of_le ⟨X, x⟩ le_rfl

theorem tendsto_tail_iSup (X : ℕ → L.Sub ι) : Tendsto (fun n => ⨆ k, X (n + k)) atTop (𝓝 (⨅ n, ⨆ k, X (n + k))) :=
  tendsto_iInf_of_antitone (antitone_nat_of_succ_le fun n => iSup_mono' fun k => ⟨1 + k, by rw [add_assoc]⟩)
theorem tendsto_tail_iInf (X : ℕ → L.Sub ι) : Tendsto (fun n => ⨅ k, X (n + k)) atTop (𝓝 (⨆ n, ⨅ k, X (n + k))) :=
  tendsto_iSup_of_monotone (monotone_nat_of_le_succ fun n => iInf_mono' fun k => ⟨1 + k, by rw [add_assoc]⟩)

private theorem halves : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by simp) (by norm_num)

namespace Supermodular
variable (h : Supermodular P f)
include h

omit [Complete L] in
theorem isMaximiser_sup (x : IsMaximiser P f X) (y : IsMaximiser P f Y) : IsMaximiser P f (X ⊔ Y) :=
  x.of_le (h.sup x.mem y.mem) (by linarith [h.add_le x.mem y.mem, y.le (h.inf x.mem y.mem)])

omit [Complete L] in
theorem isMaximiser_inf (x : IsMaximiser P f X) (y : IsMaximiser P f Y) : IsMaximiser P f (X ⊓ Y) :=
  x.of_le (h.inf x.mem y.mem) (by linarith [h.add_le x.mem y.mem, y.le (h.sup x.mem y.mem)])

private theorem limits {M : ℝ} (m : ∀ X, P X → f X ≤ M) {X : ℕ → L.Sub ι} (p : ∀ n, P (X n)) (a : ∀ n, M - (1 / 2) ^ n ≤ f (X n)) :
    IsMaximiser P f (⨅ n, ⨆ k, X (n + k)) ∧ IsMaximiser P f (⨆ n, ⨅ k, X (n + k)) := by
  let Q (n : ℕ) (Y : L.Sub ι) := P Y ∧ M - 2 * (1 / 2) ^ n ≤ f Y
  have tail (op : L.Sub ι → L.Sub ι → L.Sub ι) (o : ∀ X Y, P X → P Y → P (op X Y) ∧ f X + f Y ≤ f (op X Y) + M) n {Z : ℕ → L.Sub ι} {Y}
      (t : Tendsto Z atTop (𝓝 Y)) (z : Z 0 = X n) (s : ∀ k, Z (k + 1) = op (X (n + (k + 1))) (Z k)) : Q n Y := by
    have b k : P (Z k) ∧ M - 2 * (1 / 2) ^ n + (1 / 2) ^ (n + k) ≤ f (Z k) := by
      induction k with
      | zero => rw [z, add_zero]; exact ⟨p n, by linarith [a n]⟩
      | succ k b => rw [s, ← add_assoc]; exact (o _ _ (p _) b.1).imp_right fun o => by linarith [b.2, a (n + k + 1), pow_succ (1 / 2 : ℝ) (n + k)]
    exact (h.closed _).mem_of_tendsto t (.of_forall fun k => (b k).imp_right (le_trans (by simp)))
  have last {Z : ℕ → L.Sub ι} {Y} (t : Tendsto Z atTop (𝓝 Y)) (q : ∀ n, Q n (Z n)) : IsMaximiser P f Y := by
    have b (ε : ℝ) (e : 0 < ε) : P Y ∧ M - ε ≤ f Y := (h.closed _).mem_of_tendsto t
      ((halves.eventually_lt_const (half_pos e)).mono fun n l => (q n).imp_right fun q => by linarith)
    exact ⟨(b 1 one_pos).1, fun W w => le_of_forall_pos_le_add fun ε e => by linarith [(b ε e).2, m W w]⟩
  have r := tendsto_finset_range.comp (tendsto_add_atTop_nat 1)
  refine ⟨last (tendsto_tail_iSup X) fun n => ?_, last (tendsto_tail_iInf X) fun n => ?_⟩
  · exact tail (· ⊔ ·) (fun _ _ x y => ⟨h.sup x y, by linarith [h.add_le x y, m _ (h.inf x y)]⟩) n ((tendsto_finsetSup _).comp r) (by simp)
      fun k => by simp [Finset.range_add_one (n := k + 1)]
  · exact tail (· ⊓ ·) (fun _ _ x y => ⟨h.inf x y, by linarith [h.add_le x y, m _ (h.sup x y)]⟩) n ((tendsto_finsetInf _).comp r) (by simp)
      fun k => by simp [Finset.range_add_one (n := k + 1)]

theorem exists_isMaximiser : ∃ X, IsMaximiser P f X := by
  obtain ⟨M, m⟩ := Real.exists_isLUB (s := f '' {X | P X}) (Set.Nonempty.image f h.nonempty) (h.bounded.imp fun _ => Set.forall_mem_image.2)
  have (n : ℕ) : ∃ X, P X ∧ M - (1 / 2) ^ n ≤ f X := by
    obtain ⟨_, ⟨X, x, rfl⟩, l, -⟩ := m.exists_between (sub_lt_self M (by positivity : 0 < (1 / 2 : ℝ) ^ n))
    exact ⟨X, x, l.le⟩
  choose X p a using this
  exact ⟨_, (h.limits (fun X x => m.1 ⟨X, x, rfl⟩) p a).1⟩

theorem isClosed_isMaximiser : IsClosed {X | IsMaximiser P f X} := by
  obtain ⟨X, x⟩ := h.exists_isMaximiser
  convert h.closed (f X) using 3
  exact ⟨fun y => ⟨y.mem, y.le x.mem⟩, fun y => x.of_le y.1 y.2⟩

theorem least : IsMaximiser P f (leastMax P f) :=
  have := nonempty_subtype.2 h.exists_isMaximiser
  iInf_of_directed (fun X Y => ⟨⟨_, h.isMaximiser_inf X.2 Y.2⟩, inf_le_left, inf_le_right⟩) h.isClosed_isMaximiser Subtype.prop

theorem greatest : IsMaximiser P f (greatestMax P f) :=
  have := nonempty_subtype.2 h.exists_isMaximiser
  iSup_of_directed (fun X Y => ⟨⟨_, h.isMaximiser_sup X.2 Y.2⟩, le_sup_left, le_sup_right⟩) h.isClosed_isMaximiser Subtype.prop

theorem stable {ε : ℝ} (e : 0 < ε) :
    ∃ δ > 0, ∀ X, P X → f (leastMax P f) - δ ≤ f X → exc (leastMax P f) X < ε ∧ exc X (greatestMax P f) < ε := by
  by_contra! k
  choose X p a b using fun n : ℕ => k ((1 / 2) ^ n) (by positivity)
  obtain ⟨u, v⟩ := h.limits h.least.le p a
  obtain ⟨n, s, t⟩ := ((Metric.tendsto_nhds.1 (tendsto_tail_iSup X) ε e).and (Metric.tendsto_nhds.1 (tendsto_tail_iInf X) ε e)).exists
  rw [dist_comm] at t
  have x : ⨅ k, X (n + k) ≤ X n := iInf_le (fun k => X (n + k)) 0
  have y : X n ≤ ⨆ k, X (n + k) := le_iSup (fun k => X (n + k)) 0
  exact (b n (((excess_mono₃ v.leastMax_le x).trans (excess_le_dist₂ ..)).trans_lt t)).not_gt
    (((excess_mono₃ y u.le_greatestMax).trans (excess_le_dist₂ ..)).trans_lt s)

theorem compare (h' : Supermodular P' f') (k : ∀ X Y, P X → P' Y → P (X ⊓ Y) ∧ P' (X ⊔ Y) ∧ f X + f' Y ≤ f (X ⊓ Y) + f' (X ⊔ Y)) :
    leastMax P f ≤ leastMax P' f' ∧ greatestMax P f ≤ greatestMax P' f' := by
  have {X Y} (x : IsMaximiser P f X) (y : IsMaximiser P' f' Y) : IsMaximiser P f (X ⊓ Y) ∧ IsMaximiser P' f' (X ⊔ Y) :=
    let ⟨a, b, c⟩ := k X Y x.mem y.mem; ⟨x.of_le a (by linarith [y.le b]), y.of_le b (by linarith [x.le a])⟩
  exact ⟨(this h.least h'.least).1.leastMax_le.trans inf_le_right, le_sup_left.trans (this h.greatest h'.greatest).2.le_greatestMax⟩

end Supermodular
end Ranked

namespace Supermodular
variable [Sited L] [Complete L] (h : Supermodular P f) {S : Set Site} (hS : S.Countable)
  (k : ∀ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) → ∀ X, P X → P (perm g X) ∧ f X ≤ f (perm g X))
include h hS k

theorem on_leastMax : On S (leastMax P f) := (on_iff hS).2 fun g hg =>
  let ⟨a, b⟩ := k g hg _ h.least.mem; (eq_of_le_of_rk_le (h.least.of_le a b).leastMax_le (by simp)).symm

theorem on_greatestMax : On S (greatestMax P f) := (on_iff hS).2 fun g hg =>
  let ⟨a, b⟩ := k g hg _ h.greatest.mem; eq_of_le_of_rk_le (h.greatest.of_le a b).le_greatestMax (by simp)

end Supermodular
end Maass
