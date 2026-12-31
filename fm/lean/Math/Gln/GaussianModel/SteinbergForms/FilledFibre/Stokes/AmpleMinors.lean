import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.MatrixPairs

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms ValuedField Finset Function
open SteinbergRankThree (Bop)
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K]

theorem len_extend {ι κ : Type} [Fintype ι] [Fintype κ] {e : ι → κ} (i : e.Injective) {M : K.Mod ι} (w : M ≲ ball 0) (t) : len (M.map (.extend e)) (ball t) = len M (ball t) := by
  rw [← act_ofMat, ← len_preact _ _ _ ((w.act _).trans (within_ball (by simpa using map_ball_le _ 0) t))]
  exact congrArg _ (le_antisymm (fun x h => by simpa [Mat.extend, i.extend_apply] using map_ball_le (.pull e) t (Lin.Sub.mem_map.2 ⟨_, (mem_preact _).1 h, rfl⟩))
    (act_le_iff.1 (by simpa using map_ball_le _ t)))

variable {n : ℕ}

namespace Ring.Matrix
variable {A : Stokes.Ring n} (a : A.Matrix)

open Classical in
abbrev ample : A.Matrix := ⟨{i // (a.target i).Ample}, {j // (a.source j).Ample}, (a.source ·), (a.target ·), (a.entry · ·), (a.source_primitive ·),
  (a.target_primitive ·), (a.mem · ·)⟩

theorem mem_ample {D} (h : D ∈ a.ample.divisors) : D ∈ a.divisors ∧ D.Ample := by
  obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := h; exacts [⟨.inl ⟨j, rfl⟩, j.2⟩, ⟨.inr ⟨j, rfl⟩, j.2⟩]

theorem size_ample : a.ample.size ≤ a.size := by
  classical
  have {ι : Type} [Fintype ι] (D : ι → Divisor n) : ∑ j : {j // (D j).Ample}, (D j).volume ≤ ∑ j, (D j).volume :=
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => volume_nonneg _)).trans (Fintype.sum_subtype_add_sum_subtype (D · |>.Ample) (D · |>.volume)).le
  exact add_le_add (this _) (this _)

theorem len_ample {v : A.B →+* Bop K} {M} (h : A.Keeps v M) (b : ∀ D, M D ≲ ball 0) (z : ∀ D ∈ a.divisors, ¬D.Ample → M D = ⊥) (t) :
    len (a.image v M) (ball t) = len (a.ample.image v M) (ball t) := by
  classical
  rw [← len_extend Subtype.val_injective (a.ample.image_bounded v b)]
  have zero {D x} (m : D ∈ a.divisors) (n : ¬D.Ample) (k : (fun _ => x) ∈ M D) : x = 0 := congrFun (Lin.Sub.mem_bot.1 (z D m n ▸ k)) ()
  have this {x} (m : x ∈ directSum₄ (M <| a.source ·)) :
      extend Subtype.val (sub.onMap (Bop.toMap (a.ample.entry.map v)) (x ∘ Subtype.val)) 0 = sub.onMap (Bop.toMap (a.entry.map v)) x := funext fun i => by
    by_cases k : (a.target i).Ample
    · rw [Subtype.val_injective.extend_apply _ _ ⟨i, k⟩, Bop.onMap_toMap_apply, Bop.onMap_toMap_apply]
      exact Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun j n => by simp [zero (.inl ⟨j, rfl⟩) (by simpa using n) (mem_directSum_mod.1 m j), ← Pi.zero_def]) fun _ => rfl
    · rw [extend_apply' _ _ _ (by simpa)]; exact (zero (.inr ⟨i, rfl⟩) k (mem_directSum_mod.1 (a.image_le_goal v h ((mem_act _).2 ⟨x, m, rfl⟩)) i)).symm
  congr 1; ext y; simp only [image, Lin.Sub.mem_map, mem_act]; constructor
  · rintro ⟨x, m, rfl⟩; exact ⟨_, ⟨_, mem_directSum_mod.2 fun j => mem_directSum_mod.1 m j.1, rfl⟩, by simpa [Mat.extend] using! this m⟩
  rintro ⟨_, ⟨x, m, rfl⟩, rfl⟩
  have k : extend Subtype.val x 0 ∈ directSum₄ (M <| a.source ·) := mem_directSum_mod.2 fun j => by
    by_cases k : (a.source j).Ample
    exacts [by rw [Subtype.val_injective.extend_apply _ _ ⟨j, k⟩]; exact mem_directSum_mod.1 m ⟨j, k⟩, by rw [extend_apply' _ _ _ (by simpa)]; exact zero_mem _]
  exact ⟨_, k, by rw [← this k, extend_comp Subtype.val_injective]; simp [Mat.extend]⟩

end Ring.Matrix

theorem _root_.SteinbergForms.Filling.Annulus.len_ample [n.AtLeastTwo] {K : Fin 2 → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre n (K i)} (A : Annulus Y)
    (a : A.Matrix) (i t) : A.len a i t = A.len a.ample i t := by
  classical
  let e {ι : Type} (D : ι → Divisor n) (x : Σ j : {j // (D j).Ample}, Fin ((Y i).dim (D j))) : Σ j, Fin ((Y i).dim (D j)) := ⟨x.1, x.2⟩
  have inj {ι} (D : ι → _) : (e D).Injective := Subtype.val_injective.sigma_map (f₂ := fun _ => id) (β₂ := fun j => Fin ((Y i).dim (D j))) fun _ => injective_id
  have zero {D} (h : ¬Divisor.Ample D) : (Y i).act D D 1 = 0 := Lin.Map.ext fun x => by simpa using ((Y i).frame_eq_bot h).le (x := (Y i).act D D 1 x) (by simp)
  have : A.map a i = (Lin.Map.ofMat (.extend (e a.target))).comp ((A.map a.ample i).comp (.ofMat (.pull (e a.source)))) := by
    ext1 x
    simp only [Annulus.map, Frames.matrix, Lin.Map.comp_apply, Lin.Map.sum_apply, map_sum]
    symm
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun u n => sum_eq_zero fun v _ => ?_) fun u =>
      Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun v n => ?_) fun v => ?_
    · rw [Matrix.map_apply, ← (A.acts_entry a i u v).one_comp, zero (by simpa using n)]; simp [extend_zero]
    · rw [Matrix.map_apply, ← (A.acts_entry a i u v).comp_one, zero (by simpa using n)]; simp [extend_zero]
    · simpa [Mat.extend] using! ((sigma_mk_injective (i := u)).extend_comp (inj a.target) _ 0).symm
  rw [Annulus.len, Annulus.len, this, act_comp, act_comp, act_ofMat, act_ofMat, ← len_extend (inj a.target) (A.map_le a.ample i).within]
  congr 4
  exact (map_ball_le ..).antisymm fun x h => Lin.Sub.mem_map.2 ⟨_, map_ball_le (.extend (e a.source)) 0 (Lin.Sub.mem_map.2 ⟨x, h, rfl⟩), by simp [Mat.extend, (inj a.source).extend_apply]⟩

end SteinbergForms.Filling.Stokes
