import Gln.GaussianModel.Foundations.Ultralimits.SubquotientRank
import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.NearlyOrthogonalFlags

noncomputable section
namespace Maass.HardSubspace₂.Copies
open GaussianFoundations GaussianFoundations.Flag Lin.Sub MeasureTheory
variable {L : Lin} [Ranked L] {ι κ α S : Type} [Finite ι] [Finite κ] [Fintype α]

variable (ι) in
theorem exists_coordinates (Y : L.Sub α) :
    ∃ Q : α → L.Sub Unit, rk Y = ∑ a, rk (Q a) ∧ ∀ X : α → L.Sub ι, rk (.pi X ⊓ Y.left ι) ≤ ∑ a, rk (X a ⊓ (Q a).pow ι) := by
  classical
  have z : ∀ x ∈ Y, ∀ a ∉ (Finset.univ : Finset α), x a = 0 := by simp
  generalize (Finset.univ : Finset α) = s at *
  induction s using Finset.cons_induction generalizing Y with
  | empty =>
    obtain rfl : Y = ⊥ := le_bot_iff.1 fun x m => funext fun i => z x m i (by simp)
    exact ⟨⊥, by simp, fun X => (rk_mono inf_le_right).trans (by simp)⟩
  | cons i s n ih =>
    obtain ⟨Q, e, l⟩ := ih (Y ⊓ ker (.pull fun _ : Unit => i)) fun x m j hj => by
      obtain rfl | e := eq_or_ne j i
      · simpa [funext_iff] using (mem_inf.1 m).2
      · exact z x m.1 j (by simp [e, hj])
    have u (R) (F : α → L.Sub Unit → ℝ) : ∑ a ∈ .cons i s n, F a (Function.update Q i R a) = ∑ a ∈ s, F a (Q a) + F i R := by
      rw [Finset.sum_cons, add_comm, Function.update_self]; congr! 3 with a m; exact Function.update_of_ne (ne_of_mem_of_not_mem m n) ..
    refine ⟨Function.update Q i (Y.map (.pull fun _ => i)), by rw [u _ fun _ => rk, ← e, rk_exact], fun X => ?_⟩
    rw [u _ fun a Q => rk (X a ⊓ Q.pow ι), ← rk_exact (.pull (i, ·))]
    refine add_le_add ((rk_mono fun x => ?_).trans (l X)) (rk_mono (map_le_iff.2 fun x m => ?_))
    · simp +contextual [funext_iff]
    · simp at m ⊢; exact ⟨m.1 i, fun k => ⟨_, m.2 k, rfl⟩⟩

theorem meanOn_le_of_coordinates {β : Type} [Lattice β] [BoundedOrder β] [RankLattice β] {w : GaussianFoundations.Flag β} {Z : β} {y : α → GaussianFoundations.Flag (L.Sub ι)}
    {Y : L.Sub α} {c ε : ℝ} (pos : 0 ≤ c) (e : ∀ t, rk (w t ⊓ Z) = c * rk (.pi (y · t) ⊓ Y.left ι)) (e' : rk Z = c * rk (Y.left ι))
    (h : ∀ a (Q : L.Sub Unit), (y a).meanOn (Q.pow ι) ≤ ε) : w.meanOn Z ≤ c * (Fintype.card α * ε) := by
  obtain ⟨Q, r, l⟩ := exists_coordinates ι Y
  refine ((w.integrates_meanOn Z).le ((Integrates.sum .univ fun a => (y a).integrates_meanOn ((Q a).pow ι)).mul c) fun t => ?_).trans ?_
  · rw [Finset.sum_sub_distrib, mul_sub, e]
    refine sub_le_sub (mul_le_mul_of_nonneg_left (l _) pos) ?_
    split <;> simp [e', r, Finset.mul_sum]
  · gcongr; simpa using Finset.sum_le_card_nsmul .univ _ _ fun a _ => h a (Q a)

variable [Nonempty α]

variable (L α) in
def whole : Subquot L α := ⟨⊥, ⊤, bot_lt_iff_ne_bot.2 fun e => by simpa using congrArg rk e⟩

@[simp] theorem whole_bot : (whole L α).bot = ⊥ := rfl
@[simp] theorem whole_top : (whole L α).top = ⊤ := rfl

theorem rk_whole (Y : (whole L α).lin.Sub ι) : rk Y = (Fintype.card α : ℝ)⁻¹ * rk ((whole L α).lift Y) := by
  simp [Subquot.rk_eq, Subquot.size, div_eq_inv_mul]

def directSumSubspace (X : α → L.Sub ι) : (whole L α).lin.Sub ι := (whole L α).induce ((Lin.Sub.pi X).reindex (.prodComm ..))

section
variable (X Y : α → L.Sub ι)

theorem lift_directSum : (whole L α).lift (directSumSubspace X) = (Lin.Sub.pi X).reindex (.prodComm ..) := by simp [directSumSubspace, Subquot.lift_induce]

theorem cls_mem_directSum_iff {t} : (whole L α).cls t ∈ directSumSubspace X ↔ ∀ a, (fun i => (t i).1 a) ∈ X a := by
  rw [← Subquot.flat_mem_lift, lift_directSum, mem_reindex, Lin.Sub.mem_pi]; rfl

theorem rank_directSumSubspace : rk (directSumSubspace X) = (Fintype.card α : ℝ)⁻¹ * ∑ a, rk (X a) := by simp [rk_whole, lift_directSum]

theorem directSumSubspace_inf : directSumSubspace X ⊓ directSumSubspace Y = directSumSubspace fun a => X a ⊓ Y a :=
  Lin.Sub.ext ((whole L α).cls_surjective.forall.2 fun _ => by simp only [Lin.Sub.mem_inf, cls_mem_directSum_iff, forall_and])

theorem directSum_right₂ : (directSumSubspace X).right κ = directSumSubspace fun a => (X a).right κ := Lin.Sub.ext <| (whole L α).cls_surjective.forall.2 fun t => by
  simp only [cls_mem_directSum_iff, mem_right]; exact (forall_congr' fun k => cls_mem_directSum_iff X (t := fun i => t (k, i))).trans forall_comm

theorem directSum_left₂ : (directSumSubspace X).left κ = directSumSubspace fun a => (X a).left κ := Lin.Sub.ext <| (whole L α).cls_surjective.forall.2 fun t => by
  simp only [cls_mem_directSum_iff, mem_left]; exact (forall_congr' fun k => cls_mem_directSum_iff X (t := fun i => t (i, k))).trans forall_comm

end

variable (y z : α → GaussianFoundations.Flag (L.Sub ι))

def directSumFlag : GaussianFoundations.Flag ((whole L α).lin.Sub ι) where
  step t := directSumSubspace (y · t)
  antitone' _ _ l := (whole L α).induce_mono (Lin.Sub.comap_mono _ (Lin.Sub.pi_mono fun a => (y a).antitone l))
  exists_law :=
    have e s : (∑ a, (y a).law).real s = ∑ a, (y a).law.real s := by simp [Measure.real, ENNReal.toReal_sum]
    ⟨(Fintype.card α : NNReal)⁻¹ • ∑ a, (y a).law, inferInstance, by simp [e], by simp [e, rank_directSumSubspace],
      (memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_finsetSum_measure.2 fun a _ => (y a).integrable_sq).smul_measure_nnreal⟩

theorem directSumFlag_apply (t) : directSumFlag y t = directSumSubspace (y · t) := rfl

theorem mean_directSumFlag : (directSumFlag y).mean = (Fintype.card α : ℝ)⁻¹ * ∑ a, (y a).mean :=
  (integrates_mean _).unique ((Integrates.sum _ fun a => (y a).integrates_mean).mul _) fun t => by split <;> simp [directSumFlag_apply, rank_directSumSubspace, mul_sub]

theorem meanOn_directSum (X : α → L.Sub ι) : (directSumFlag y).meanOn (directSumSubspace X) = (Fintype.card α : ℝ)⁻¹ * ∑ a, (y a).meanOn (X a) :=
  (integrates_meanOn ..).unique ((Integrates.sum _ fun a => (y a).integrates_meanOn (X a)).mul _) fun t => by
    split <;> simp [directSumFlag_apply, directSumSubspace_inf, rank_directSumSubspace, mul_sub]

theorem pair_directSumFlag : (directSumFlag y).pair (directSumFlag z) = (Fintype.card α : ℝ)⁻¹ * ∑ a, (y a).pair (z a) :=
  (integrates_pair ..).unique ((Integrates.sum _ fun a => (y a).integrates_pair (z a)).mul _) fun t => by
    split <;> simp [directSumFlag_apply, meanOn_directSum, mean_directSumFlag, mul_sub]

theorem meanOn_directSumFlag_le {ε : ℝ} (h : ∀ a (Q : L.Sub Unit), (y a).meanOn (Q.pow ι) ≤ ε) (Q : (whole L α).lin.Sub Unit) : (directSumFlag y).meanOn (Q.pow ι) ≤ ε := by
  obtain ⟨Y, e⟩ : ∃ Y : L.Sub α, (whole L α).lift (Q.pow ι) = (Y.left ι).reindex (.prodComm ..) := by
    refine ⟨((whole L α).lift Q).comap (.pull Prod.snd), Lin.Sub.ext fun x => ?_⟩
    obtain ⟨t, rfl⟩ := (whole L α).mem_top_right.1 (show x ∈ _ by simp)
    rw [Subquot.flat_mem_lift, mem_pow, mem_reindex, mem_left]
    exact forall_congr' fun i => by rw [Lin.Sub.mem_comap, Mat.pull_app]; exact ((whole L α).flat_mem_lift Q (t := fun _ => t i)).symm
  refine (meanOn_le_of_coordinates (Y := Y) (c := (Fintype.card α)⁻¹) (by positivity) (fun t => ?_) (by rw [rk_whole, e, rk_reindex]) h).trans (by simp)
  rw [rk_whole, Subquot.lift_inf, e, directSumFlag_apply, lift_directSum, ← rk_reindex (.prodComm α ι)]; rfl

theorem Nearly.nearly_directSumFlag {ι : Type} [Fintype ι] {T : Letters ι} {D B ε : ℝ} {z : α → S → GaussianFoundations.Flag (L.Sub ι)} (h : ∀ a, Nearly T D B ε (z a)) :
    Nearly T D B ε fun s => directSumFlag (z · s) := by
  have avg {c : ℝ} {f : α → ℝ} (l : ∀ a, c ≤ f a) : c ≤ (Fintype.card α : ℝ)⁻¹ * ∑ a, f a := by
    rw [le_inv_mul_iff₀ (by positivity)]; simpa using Finset.card_nsmul_le_sum .univ _ _ fun a _ => l a
  refine ⟨fun s => ?_, fun s p m t => (whole L α).cls_surjective.forall.2 fun x k => ?_, fun s => ?_, fun s => ?_,
    fun s => meanOn_directSumFlag_le _ fun a => (h a).semistable s, fun {s s'} n => ?_⟩
  · simp [directSumFlag_apply, fun a => (h a).bounded s, Copies.directSumSubspace]
  · let f : Mat ι ι := .of fun x i => ∑ j, p.1 i j • x j
    have e {M : Type} [AddCommGroup M] (x : ι → M) : f.app x = fun i => ∑ j, p.1 i j • x j := Mat.of_app ..
    rw [← e, ← Subquot.cls_app, directSumFlag_apply, cls_mem_directSum_iff]
    intro a; convert (h a).obeys s p m t _ ((cls_mem_directSum_iff _).1 k a)
    exact (f.app_natural (.mk' (fun u : (whole L α).top => u.1 a) fun _ _ => rfl) x _).symm.trans (congrFun (e _) _)
  · rw [mean_directSumFlag, abs_le]
    exact ⟨avg fun a => (abs_le.1 ((h a).mean s)).1, by simpa using avg fun a => neg_le_neg (abs_le.1 ((h a).mean s)).2⟩
  · rw [← pair_self, pair_directSumFlag]; exact avg fun a => by simpa using (h a).norm s
  · have := avg fun a => (h a).orthogonal n
    rw [← pair_directSumFlag] at this
    convert this using 2 <;> ext1 t; exacts [directSum_right₂ _, directSum_left₂ _]

end Maass.HardSubspace₂.Copies
