import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.WordExponents
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.BlackwellBound
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.Defs
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.RankSpecialisation
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.PermutationInvariance

noncomputable section
namespace SteinbergRankThree.Gauss.Sorted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass RankTwoForms RankTwoForms.ValuedField Finset

variable {F : Lin} [Tensor F] {k : SubField F} {B : Fibre k} (w : B.Arc) {N A : F.Sub Unit} {Y : B.κ.Sub Unit} {T : Set Site}
  (l : Layout (1 : Sys F) T) {θ : ℝ}

theorem layout_one : l.N = ⊤ ∧ l.A = ⊥ := by
  obtain ⟨g, a, b⟩ := sys_eq_iff.1 l.sys_eq.symm
  simp [← a, ← b]

theorem source_zero : l.source 0 N = ⊤ := by simp [Layout.source, layout_one]
theorem kernel_zero : l.kernel 0 A = ⊥ := by simp [Layout.kernel, layout_one]
theorem source_succ (m) : l.source (m + 1) N = perm (l.g m) N ⊓ l.source m N := by simp [Layout.source, layout_one, range_add_one]
theorem kernel_succ (m) : l.kernel (m + 1) A = perm (l.g m) A ⊔ l.kernel m A := by simp [Layout.kernel, layout_one, range_add_one]

theorem on_copy {L : Lin} [Sited L] {X : L.Sub Unit} (o : On T X) {m i} (h : i ∈ range m) : On (l.g m '' T)ᶜ (perm (l.g i) X) :=
  On.compl (On.image o _) (l.copies.pairwise (mem_range.1 h).ne')

theorem on_source (o : On T N) (m) : On (l.g m '' T)ᶜ (l.source m N) := by
  rw [Layout.source, (layout_one l).1, top_inf_eq]; exact Class.finsetInf _ fun _ => on_copy l o

theorem on_kernel (o : On T A) (m) : On (l.g m '' T)ᶜ (l.kernel m A) := by
  rw [Layout.kernel, (layout_one l).2, bot_sup_eq]; exact Class.finsetSup _ fun _ => on_copy l o

theorem x_source (o : On T N) (m) : w.x (l.source (m + 1) N) = perm (l.g m) (w.x N) ⊓ w.x (l.source m N) := by
  rw [source_succ, w.x.map_inf_of_indep ⟨_, On.image o _, on_source l o m⟩, w.x.map_perm]

theorem x_kernel (o : On T A) (m) : w.x (l.kernel (m + 1) A) = perm (l.g m) (w.x A) ⊔ w.x (l.kernel m A) := by
  rw [kernel_succ, w.x.map_sup_of_indep ⟨_, On.image o _, on_kernel l o m⟩, w.x.map_perm]

theorem excess_x_eq_of_le (a : A ≤ N) : exc (w.x N) (w.x A) = exc N A := by
  simp [exc, sup_of_le_left a, sup_of_le_left (w.x.mono a)]

theorem on_x (o : On T N) : On T (w.x N) := (w.x.toPPoint ⊤).on trivial o
theorem on_j (o : On T Y) : On T (w.j Y) := (w.j.toPoint.toPPoint ⊤).on trivial o

variable (n : k N) (a : A ≤ N) (y : Y ≤ B.c N) (pos : 0 < exc N A) (oN : On T N) (oA : On T A) (oY : On T Y)

include a oN oA in
theorem excess_source_kernel_eq_pow (m) : exc (l.source m N) (l.kernel m A) = exc N A ^ m ∧ exc (w.x (l.source m N)) (w.x (l.kernel m A)) = exc N A ^ m := by
  induction m with
  | zero => simp [source_zero, kernel_zero]
  | succ m ih =>
    have s := on_source l oN m
    have t := on_kernel l oA m
    rw [x_source w l oN, x_kernel w l oA, source_succ, kernel_succ, Maass.excess_inf_sup_of_on_compl₂ (On.image oN _) (On.image oA _) s t,
      Maass.excess_inf_sup_of_on_compl₂ (On.image (on_x w oN) _) (On.image (on_x w oA) _) (on_x w s) (on_x w t)]
    simp [ih, excess_x_eq_of_le w a, pow_succ']

include n

theorem source_mem (m) : k (l.source m N) := l.source_mem ((layout_one l).1 ▸ k.top) n m

theorem j_words_le (m j) : w.j (l.words m B N Y j) ≤ w.x (l.source m N) := w.const (source_mem l n m) ▸ w.j.mono inf_le_left

include oN oY in
theorem on_words (m j) : On (l.g m '' T)ᶜ (l.words m B N Y j) :=
  Class.inf _ (B.c.on (source_mem l n m) (on_source l oN m)) (Class.atLeast _ fun _ => on_copy l oY)

include a oN oA in
theorem cdf_words (m j) : w.cdf (l.source m N) (l.kernel m A) (l.words m B N Y j) =
    expProb (lat (w.x (l.source m N)) ⊔ sub (w.x (l.kernel m A))) (lat (w.j (l.words m B N Y j))) := by
  have : w.x (l.source m N ⊓ l.kernel m A) = w.x (l.source m N) ⊓ w.x (l.kernel m A) := by
    refine eq_of_le_of_rk_le (le_inf (w.x.mono inf_le_left) (w.x.mono inf_le_right)) ?_
    obtain ⟨e, e'⟩ := excess_source_kernel_eq_pow w l a oN oA m
    simp only [excess_eq_rank_sub_rank_inf₂, w.x.rk_eq] at e e' ⊢; linarith
  rw [← expProb_inf_target (lat_le_sub _) (lat_le_sub_iff.2 (j_words_le w l n m j)), sup_inf_assoc_of_le _ (lat_le_sub _), Fibre.Arc.cdf, this,
    Hom.map_inf, inf_comm]

include y oN oY

theorem words_succ (m j) :
    l.words (m + 1) B N Y j = perm (l.g m) Y ⊓ l.words m B N Y (j - 1) ⊔ perm (l.g m) (B.c N) ⊓ l.words m B N Y j := by
  simp only [← l.specialised_ideal_words_eq_words (P := Unit) (I := fun _ y => y ()) (y := fun _ => Y) ((layout_one l).1 ▸ k.top) n oN oY y]
  obtain _ | j := j
  · simp only [Layout.parametrisedWords, Nat.zero_sub]
    rw [source_succ, B.c.map_inf_of_indep (k.perm_mem _ n) (source_mem l n m) ⟨_, On.image oN _, on_source l oN m⟩, B.c.map_perm _ n, sup_of_le_right]
    gcongr
  · simp [Layout.parametrisedWords, B.c.map_perm _ n, inf_comm, sup_comm]

include a pos oA

theorem greedy : Greedy (fun m j t => 1 - w.cdf (l.source m N) (l.kernel m A) (l.words m B N Y j) t) (gain (w.x N) (w.x A) (w.j Y)) where
  le_one _ _ := sub_le_self _ (expProb_nonneg ..)
  le_one' _ _ := sub_le_self _ (expProb_nonneg ..)
  mono := gain_mono (w.const n ▸ w.j.mono y)
  zero m t p := by
    rw [cdf_words w l n a oN oA, ← expProb_sup_sub, expProb_eq_one, sub_self]
    · exact (twist_le _ p).trans_eq (by simp [Layout.words, w.const (source_mem l n m)])
    · rw [lat_sup_sub, (excess_source_kernel_eq_pow w l a oN oA m).2]; positivity
  step {m j t u κ θ} h h' := by
    simp only [cdf_words w l n a oN oA] at h h' ⊢
    have := step (T := l.g m '' T) (A := perm (l.g m) (w.x A)) ((perm (l.g m)).mono (w.const n ▸ w.j.mono y : w.j Y ≤ w.x N)) (j_words_le w l n ..)
      (j_words_le w l n ..) (by simpa [excess_x_eq_of_le w a] using pos) ⟨On.image (on_x w oN) _, On.image (on_x w oA) _, On.image (on_j w oY) _⟩
      ⟨on_x w (on_source l oN m), on_x w (on_kernel l oA m), on_j w (on_words l n oN oY ..), on_j w (on_words l n oN oY ..)⟩ h h'
    rwa [x_source w l oN, x_kernel w l oA, words_succ l n y oN oY, w.j.map_sup, w.j.map_inf, w.j.map_inf, w.j.map_perm, w.j.map_perm, ← w.const n,
      ← gain_perm (l.g m)]

theorem exists_concentrated (p : 0 ≤ θ) (m : ℕ) : ∃ C : w.κ.Mod Unit, (∀ i ≥ m, Lies (l.g i '' T)ᶜ C) ∧
    (∀ j : ℕ, twist (θ * (m - j)) (lat (w.j (l.words m B N Y j))) ≤ C) ∧ Concentrated (lat (w.x (l.source m N)) ⊔ sub (w.x (l.kernel m A)))
      (C ⊔ sub (w.x (l.kernel m A))) (m * (θ - gain (w.x N) (w.x A) (w.j Y) θ)) (m * (θ ^ 2 / 4)) := by
  induction m with
  | zero =>
    refine ⟨ball 0, by simp, fun j => ?_, ?_⟩
    · cases j <;> simp [Layout.words, source_zero]
    · simpa [source_zero, kernel_zero, expMean, ValuedField.vol] using concentrated_of_le (M := (ball 0 : w.κ.Mod Unit)) (a := 0) (b := 0) le_rfl le_rfl
  | succ m ih =>
    obtain ⟨C, o, le, c⟩ := ih
    have := o m le_rfl
    have := on_x w oN
    have := on_x w oA
    have := on_j w oY
    have := on_x w (on_source l oN m)
    have := on_x w (on_kernel l oA m)
    refine ⟨move (l.g m) (lat (w.j Y) ⊔ twist θ (lat (w.x N))) * C, fun i h => ?_, fun j => ?_, ?_⟩
    · exact Lies.mul (Lies.compl (Lies.image (S := T) (by sites) _) (l.copies.pairwise (by omega))) (o i (by omega))
    · have := on_j w (on_words l n oN oY m j)
      have := on_j w (on_words l n oN oY m (j - 1))
      rw [words_succ l n y oN oY, w.j.map_sup, ValuedField.lat_sup (by rw [← w.j.map_sup, w.trivial]), w.j.map_inf, w.j.map_inf, w.j.map_perm,
        w.j.map_perm, ← w.const n, ← lat_mul_lat, ← lat_mul_lat, Hom.map_sup, Hom.map_sup, move_twist, move_lat, move_lat, sup_mul_eq]
      refine sup_le_sup ?_ ?_
      · rw [← mul_twist]
        have : (j : ℝ) ≤ (j - 1 : ℕ) + 1 := by norm_cast; omega
        exact mul_le_mul_of_apart le_rfl ((twist_le_twist (by push_cast; nlinarith) le_rfl).trans (le _))
      · rw [show θ * ((m + 1 : ℕ) - j) = θ + θ * (m - j) by push_cast; ring, ← twist_twist, ← mul_twist, ← twist_mul]
        exact mul_le_mul_of_apart le_rfl (le _)
    · have d := (concentrated_cut (A := w.x A) (w.const n ▸ w.j.mono y : w.j Y ≤ w.x N) (excess_x_eq_of_le w a ▸ pos) p).move (l.g m)
      rw [Hom.map_sup, Hom.map_sup, move_sub, move_lat] at d
      rw [x_source w l oN, x_kernel w l oA, ← lat_mul_lat]
      convert d.mul_target c using 1 <;> push_cast <;> ring

theorem cdf_words_le {m j : ℕ} {s x t : ℝ} (p : 0 < θ) (s0 : 0 < s) (ms : m ≤ s) (x0 : 0 ≤ x) (h : t + x + m * gain (w.x N) (w.x A) (w.j Y) θ ≤ θ * j) :
    w.cdf (l.source m N) (l.kernel m A) (l.words m B N Y j) t ≤ Real.exp (-x ^ 2 / (2 * (s * (θ ^ 2 / 4)))) := by
  obtain ⟨C, -, le, c⟩ := exists_concentrated w l n a y pos oN oA oY p.le m
  refine le_trans ?_ ((c.mono (by gcongr)).expProb_le x0)
  refine le_trans ?_ (expProb_mono (le_sup_of_le_left (le j)) le_rfl)
  rw [cdf_words w l n a oN oA, expProb_twist]
  exact expProb_mono le_rfl (by linarith)

end SteinbergRankThree.Gauss.Sorted
