import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.SpannedSections
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Units

noncomputable section
namespace SteinbergForms.Local.Slow
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Lin.Sub Filling
open Filling.FilledFibreForms (exists_act_ball)
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (toMap)
open Filling.Divisor (std deg)
open scoped Topology
variable {K : Lin} [Tensor K] [ValuedField K] {ι ν μ : Type} [Fintype ι] [Fintype ν] [Fintype μ] {κ ε δ η θ : ℝ}

section
variable {L N : K.Mod ι} (l : L ≤ ball 0)
include l

theorem within_sup : L ≲ N ⊔ ball θ := ⟨θ, by grw [l]; simp⟩

theorem inf_le_lat (p : 0 < θ) (A) : L ⊓ (sub A ⊔ ball θ) ≤ lat A ⊔ ball θ := by
  grw [l, lat, sup_comm _ (ball θ), sup_comm _ (ball θ), ← sup_inf_assoc_of_le _ (ball_le_ball p.le), inf_comm]

theorem length_le_add_excess (p : 0 < θ) (A B) : len L (sub B ⊔ ball θ) ≤ len L (sub A ⊔ ball θ) + θ * exc A B := by
  grw [len_triangle L (lat A ⊔ ball θ) (sub B ⊔ ball θ) (within_sup l) (within_sup (sup_le (lat_le_ball A) (ball_le_ball p.le))), len_sup_of_le le_sup_right,
    ← mul_excMod A B, reducedExcess_le_excess A B, add_le_add_iff_right]
  exact (len_congr_right ((le_inf inf_le_left (inf_le_lat l p A)).antisymm (by grw [lat, inf_le_left (a := sub A)]))).ge

theorem len_inf_le_add (p : 0 < θ) (A B) :
    len L (sub (A ⊓ B) ⊔ ball θ) ≤ len L (sub A ⊔ ball θ) + len L (sub B ⊔ ball θ) + θ * (exc A B - excMod θ A B) := by
  have a : sub (A ⊓ B) ⊔ ball θ ≤ sub A ⊔ ball θ := by gcongr; exact inf_le_left
  have b : sub (A ⊓ B) ⊔ ball θ ≤ sub B ⊔ ball θ := by gcongr; exact inf_le_right
  have h₁ := len_eq_of_le_right L (le_inf a b) (within_sup l)
  have h₂ := len_eq_of_le_right (lat A) b (within_sup (lat_le_ball A))
  have h₃ := len_inf_le L (sub A ⊔ ball θ) (sub B ⊔ ball θ) ⟨θ, by grw [l]; simp⟩
  have h₄ := len_mono_left (show L ⊓ ((sub A ⊔ ball θ) ⊓ (sub B ⊔ ball θ)) ≤ lat A ⊓ (sub B ⊔ ball θ) ⊔ ball θ by
    grw [← inf_assoc, inf_le_lat l p, sup_comm (lat A), sup_inf_assoc_of_le _ le_sup_right, sup_comm (ball θ)]) (sub (A ⊓ B) ⊔ ball θ)
    (within_sup (sup_le (inf_le_of_left_le (lat_le_ball A)) (ball_le_ball p.le)))
  rw [len_sup_of_le le_sup_right] at h₄
  rw [← mul_excMod A _, ← mul_excMod A _] at h₂
  have := mul_le_mul_of_nonneg_left ((reducedExcess_le_excess A (A ⊓ B) p).trans_eq (c := exc A B) (by simp [excess_eq_rank_sub_rank_inf₂])) p.le
  linarith

end

theorem act_copair (f : K.Map ν ι) (g : K.Map μ ι) : (f.copair g).act (ball 0) = f.act (ball 0) ⊔ g.act (ball 0) := by
  rw [show f.copair g = (Lin.Map.ofMat (.fst + .snd)).comp (f.prod g) by ext; simp, act_comp, ← ball_prod, act_prod, act_ofMat, Lin.Sub.sup_eq_map]

theorem range_copair (f : K.Map ν ι) (g : K.Map μ ι) : (f.copair g).range = f.range ⊔ g.range := by simpa using congr(span $(act_copair f g))

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] (Y : Fibre n K)

structure Approach where
  filter : Filter (Y.Pt × ℝ × Y.Pt)
  deep {P : Y.Pt → ℝ → Prop} : (∀ y, ∀ᶠ c in atTop, P y c) → ∀ᶠ p in filter, P p.1 p.2.1
  large : Tendsto (·.2.2) filter Y.large
  flat : ∀ᶠ p in filter, ∀ k, Y.ord p.2.2 (.coord k 0) = 0

variable {Y} (𝓕 : Approach Y) {A B : Y.Pt → K.Sub ι} {L N : Y.Pt → K.Mod ι} {f : Y.Pt → K.Map μ ι} {D : Filling.Divisor n}

theorem std_mono {u w : Fin 2 → ℝ} (l : u ≤ w) : std n u ≤ std n w := sub_nonneg.1 (map_sub (std n) .. ▸ Filling.Divisor.std_nonneg (sub_nonneg.2 l))

namespace Approach

theorem exists_integral (h : Y.IsMatrix D f) : ∃ g : Y.Pt → K.Map μ ι, Y.IsMatrix (std n (deg D)) g ∧ (∀ᶠ y in Y.large, (g y).range = (f y).range) ∧
    ∀ᶠ p in 𝓕.filter, (g p.2.2).act (ball 0) ≤ ball 0 := by
  obtain ⟨u, v, i, -⟩ := Y.exists_unit (D := std n (deg D) - D) (by simp) Set.countable_empty
  obtain ⟨a, m, e⟩ := h
  obtain ⟨t, int⟩ := (eventually_all.2 fun j => eventually_all.2 fun k => Y.gauss.eventually_integral (D := std n (deg D)) (Y.mul_mem' (m j k) i.1.1)).exists
  simp only [power_comm₂, mul_assoc] at int
  have inv : ∀ᶠ y in Y.large, ∃ w, (u * pw t : Y.Pt → Bop K) y * w = 1 := i.3.mono fun y h => ⟨(Bop.power K t)⁻¹.1 * v y, by simpa [mul_assoc] using h⟩
  generalize u * pw t = c at int inv
  classical
  refine ⟨fun y => toMap ((a.map (· y)).map (· * c y)), ⟨a.map (· * c), fun j k => by simpa using (int j k).1, fun _ => congrArg _ (by ext1; simp)⟩,
    inv.mono fun y ⟨w, h⟩ => ?_, ?_⟩
  · have l (a : Matrix ι μ (Bop K)) (c) : (toMap (a.map (· * c))).range ≤ (toMap a).range := by
      rw [show a.map (· * c) = a * Matrix.diagonal fun _ : μ => c by ext1; simp, Bop.toMap_mul, Lin.Map.range, Lin.Map.image_comp]
      exact Lin.Map.image_mono _ le_top
    rw [← e]
    exact (l (a.map (· y)) (c y)).antisymm (by simpa [Function.comp_def, mul_assoc, h] using l ((a.map (· y)).map (· * c y)) w)
  filter_upwards [𝓕.large.eventually (eventually_all.2 fun j => eventually_all.2 fun k => (int j k).2), 𝓕.flat] with p h z
  exact Bop.act_toMap_le fun j k => by simpa [Filling.Forms.weight, Filling.Divisor.std_apply, z] using h j k

def Inside (κ ε : ℝ) (A : Y.Pt → K.Sub ι) (L : Y.Pt → K.Mod ι) : Prop :=
  ∀ᶠ p in 𝓕.filter, L p.2.2 ≤ ball 0 ∧ len (L p.2.2) (sub (A p.1) ⊔ ball (κ * p.2.1)) ≤ ε * (κ * p.2.1)

def Holds (κ ε : ℝ) (A : Y.Pt → K.Sub ι) : Prop := ∃ (μ : Type) (_ : Fintype μ) (w : _) (f : Y.Pt → K.Map μ ι), Y.IsMatrix (std n w) f ∧
  (Y.gauss.mean fun y => exc (A y) (f y).range) ≤ ε ∧ 𝓕.Inside κ ε A fun x => (f x).act (ball 0)

theorem depth {P : Y.Pt → ℝ → Prop} (p : 0 < κ) (h : ∀ y, ∀ᶠ θ in atTop, P y θ) : ∀ᶠ p in 𝓕.filter, P p.1 (κ * p.2.1) :=
  𝓕.deep (P := fun y c => P y (κ * c)) fun y => (tendsto_id.const_mul_atTop p).eventually (h y)

theorem pos (p : 0 < κ) : ∀ᶠ p in 𝓕.filter, 0 < κ * p.2.1 := 𝓕.depth p fun _ => eventually_gt_atTop 0

namespace Holds
variable {𝓕}

theorem const (X : K.Sub ι) : 𝓕.Holds κ 0 fun _ => X := by
  obtain ⟨f, e⟩ := exists_act_ball (lat_within_ball X 0)
  have r : f.range = X := by simpa using congr(span $e)
  exact ⟨_, inferInstance, 0, fun _ => f, map_zero (std n) ▸ .const (e ▸ lat_within_ball X 0), by simp [r],
    .of_forall fun _ => by rw [zero_mul]; exact ⟨e.trans_le (lat_le_ball X), (len_of_le (le_sup_of_le_left (e.trans_le inf_le_left))).le⟩⟩

theorem near (p : 0 < κ) (d : ∀ y, dist (A y) (B y) ≤ δ) (l : ε + δ ≤ η) : 𝓕.Holds κ ε A → 𝓕.Holds κ η B
  | ⟨_, _, w, f, m, r, i⟩ => by
    refine ⟨_, _, w, f, m, (Y.gauss.mean.mono (g := fun y => δ + exc (A y) (f y).range) fun y => ?_).trans (by simp; linarith), ?_⟩
    · grw [excess_triangle₄ _ (A y), excess_le_dist₂ (B y), dist_comm, d]
    filter_upwards [i, 𝓕.pos p] with p ⟨b, i⟩ t
    exact ⟨b, (length_le_add_excess b t (A p.1) _).trans (by grw [i, excess_le_dist₂, d, ← l]; linarith)⟩

theorem mono (h : 𝓕.Holds κ ε A) (p : 0 < κ) (l : ε ≤ δ) : 𝓕.Holds κ δ A := h.near (δ := 0) p (by simp) (by simpa)

theorem congr (a : A =ᶠ[Y.gauss.mean.ae] B) (b : ∀ᶠ p in 𝓕.filter, A p.1 = B p.1) : 𝓕.Holds κ ε A → 𝓕.Holds κ ε B
  | ⟨_, _, w, f, m, r, i⟩ => ⟨_, _, w, f, m, le_of_eq_of_le (Weight.congr_ae _ (a.mono fun _ e => by simp only [e])) r, by filter_upwards [i, b] with p i e using e ▸ i⟩

protected theorem map (u : Mat ι ν) : 𝓕.Holds κ ε A → 𝓕.Holds κ ε fun y => (A y).map u
  | ⟨_, _, w, f, m, r, i⟩ => by
    refine ⟨_, _, w, _, (Forms.IsMatrix.ofMat u).comp m, (Y.gauss.mean.mono fun y => ?_).trans r, i.mono fun p ⟨b, i⟩ => ?_⟩
    · simpa [Lin.Map.range] using excess_map_le₃ ..
    have int (t) : (ball t : K.Mod ι).map u ≤ ball t := map_ball_le ..
    simp only [act_comp, act_ofMat]
    have c := (Lin.Sub.map_mono u b).trans (int 0)
    exact ⟨c, (len_mono_right _ (sup_le_sup_left (int _) _) (by simpa [Lin.Sub.map_sup] using (within_sup (N := sub (A p.1)) (θ := κ * p.2.1) b).map u)).trans
      (by simpa [Lin.Sub.map_sup] using (len_map_le u _ _ (within_sup b)).trans i)⟩

protected theorem perm (g) : 𝓕.Holds κ ε A → 𝓕.Holds κ ε fun y => perm g (A y)
  | ⟨_, _, w, f, ⟨a, m, e⟩, r, i⟩ => by
    refine ⟨_, ‹_›, w, fun y => (perm g).onMap (f y), ⟨a.map (g • ·), fun _ _ => Y.perm_mem g (m ..), fun y => ?_⟩, ?_, i.mono fun p ⟨b, i⟩ => ?_⟩
    · beta_reduce; rw [← e, Bop.perm_toMap]; rfl
    · have this (y) : ((perm g).onMap (f y)).range = perm g (f y).range := by simp [Lin.Map.range]
      simpa only [this, Emb.excess_hom_eq]
    have e := move_act (f p.2.2) g (ball 0)
    rw [← len_move g] at i
    rw [move_ball] at e
    simp only [← e]
    exact ⟨move_ball (K := K) (ι := ι) g 0 ▸ by gcongr, by simpa using i⟩

theorem sup : 𝓕.Holds κ ε A → 𝓕.Holds κ δ B → 𝓕.Holds κ (ε + δ) fun y => A y ⊔ B y
  | ⟨_, _, u, f, m, r, i⟩, ⟨_, _, w, g, k, s, j⟩ => by
    refine ⟨_, _, u ⊔ w, _, (m.mono (std_mono le_sup_left)).copair (k.mono (std_mono le_sup_right)),
      (Y.gauss.mean.mono (g := fun y => exc (A y) (f y).range + exc (B y) (g y).range) fun y => ?_).trans (by simpa using add_le_add r s), ?_⟩
    · rw [range_copair]; exact excess_sup_sup ..
    filter_upwards [i, j] with p ⟨a, i⟩ ⟨b, j⟩
    rw [act_copair, add_mul]
    exact ⟨sup_le a b, (len_sup_le _ _ _ (within_sup (sup_le a b))).trans (add_le_add ((len_mono_right _ (by gcongr; exact le_sup_left) (within_sup a)).trans i)
      ((len_mono_right _ (by gcongr; exact le_sup_right) (within_sup b)).trans j))⟩

theorem inf (p : 0 < κ) (lt : ε + δ < η) : 𝓕.Holds κ ε A → 𝓕.Holds κ δ B → 𝓕.Holds κ η fun y => A y ⊓ B y
  | ⟨_, _, u, f, m, r, i⟩, ⟨_, _, w, g, k, s, j⟩ => by
    have z := sub_pos.2 lt
    obtain ⟨a, mem, e⟩ := ((m.mono le_sup_left).copair (k.mono le_sup_right)).mono (le_sup_left (b := 0))
    obtain ⟨t, small, t0⟩ := ((((((Filling.Divisor.ample_std (n := n)).tendsto_volume (std n u ⊔ std n w ⊔ 0)).sub_const 1).const_mul (Nat.card ι : ℝ)).eventually_le_const
      (u := η - (ε + δ)) (by simpa)).and (eventually_gt_atTop 0)).exists
    obtain ⟨b, mb, le, big⟩ := Y.gauss.exists_kernel Set.countable_empty (fun i j => ⟨mem i j, fun _ => by simp [Bop.On]⟩) (Filling.Divisor.deg_nonneg le_sup_right)
      (Filling.Divisor.ample_std.smul t0)
    obtain ⟨v, mv, range, int⟩ := 𝓕.exists_integral ⟨b, fun i j => (mb i j).1, fun _ => rfl⟩
    simp only [e] at le big
    refine ⟨_, _, _, _, m.comp ((Forms.IsMatrix.ofMat .fst).comp mv (zero_add _)) (map_add ..).symm, (Y.gauss.mean.mono_ae
      (g := fun y => exc (A y) (f y).range + exc (B y) (g y).range + exc ((f y).copair (g y)).ker (toMap (b.map (· y))).range) ?_).trans (by simp only [Weight.map_add]; linarith), ?_⟩
    · filter_upwards [Y.gauss.ae_le range] with y e
      refine (excess_triangle₄ ..).trans (add_le_add (excess_inf_inf ..) (le_trans (excess_mono₃ (fun x m => ?_) (by rw [← e]; simp [Lin.Map.range])) (((f y).comp (.ofMat .fst)).excess_image_le₄ ..)))
      simp only [mem_inf, Lin.Map.mem_image] at m ⊢
      obtain ⟨⟨u, -, a⟩, v, -, b⟩ := m
      exact ⟨Sum.elim u (-v), by simp [a, b, ← Pi.neg_def], by simpa⟩
    filter_upwards [i, j, int, 𝓕.large.eventually (le.and range), 𝓕.pos p, 𝓕.depth p fun y => (tendsto_excMod_atTop (A y) (B y)).eventually_const_le (sub_lt_self _ z)]
      with ⟨y, c, x⟩ ⟨a, i⟩ ⟨b, j⟩ int ⟨le, e⟩ t deep
    have l {α β : Type} [Finite α] [Finite β] (f : K.Map α β) (u) : (f.comp ((Lin.Map.ofMat u).comp (v x))).act (ball 0) ≤ f.act (ball 0) := by
      grw [act_comp, act_comp, int, act_ofMat, map_ball_le]
    have l₂ := l (g x) .snd
    rw [← act_neg, ← show (f x).comp ((Lin.Map.ofMat .fst).comp (v x)) = -(g x).comp ((Lin.Map.ofMat .snd).comp (v x)) from Lin.Map.ext fun s => by
      simpa [eq_neg_iff_add_eq_zero] using e.trans_le le ((Lin.Map.mem_image ..).2 ⟨s, trivial, rfl⟩)] at l₂
    refine ⟨(l ..).trans a, (len_inf_le_add ((l ..).trans a) t ..).trans ?_⟩
    linarith [(len_mono_left (l (f x) .fst) _ (within_sup a)).trans i, (len_mono_left l₂ _ (within_sup b)).trans j, mul_le_mul_of_nonneg_left deep t.le]

theorem finsetSup {α : Type} {A : α → Y.Pt → K.Sub ι} (s : Finset α) (h : ∀ a, 𝓕.Holds κ ε (A a)) : 𝓕.Holds κ (s.card * ε) fun y => s.sup (A · y) := by
  induction s using Finset.cons_induction with
  | empty => simpa using const ⊥
  | cons a s _ ih => simpa [add_mul, add_comm] using (h a).sup ih

end Holds
end SteinbergForms.Local.Slow.Approach
