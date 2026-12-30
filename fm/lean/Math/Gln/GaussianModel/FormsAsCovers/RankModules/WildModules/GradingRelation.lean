import Gln.GaussianModel.FormsAsCovers.RankModules.WildModules.Defs
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRanks.ImageRanks
import Gln.GaussianModel.Foundations.Ultralimits.Defs

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter Topology
open FormsAsCovers.Tuples.Stable (box mem_box exc_img_eq_exc_pre exc_img_img_le)
open GaussianFoundations.Galois (SitedFieldEmbedding)

variable {N N' : Lin} {ι κ : Type} [Finite κ] {n : ℕ} {η η' : ℝ}

def kept (Θ : N.Sub (Unit ⊕ Unit)) (R : N.Sub κ) : N.Sub κ :=
  ((inter fun i : κ => Θ.comap (.pull (Sum.map (fun _ => i) fun _ => i))) ⊓ R.comap .snd).map .fst

@[simp] theorem mem_kept {a : Op N} {R : N.Sub κ} {v} : v ∈ kept a.graph R ↔ (fun i => a (v i)) ∈ R := by
  rw [kept, mem_map_fst]; simp [Lin.Sub.Rel, mem_graph, ← funext_iff]

theorem map_kept (f : Hom N N') (Θ) (R : N.Sub κ) : f (kept Θ R) = kept (f Θ) (f R) := by simp [kept]

theorem map_box (f : Hom N N') (X : Fin n → N.Sub Unit) : f (box X) = box fun i => f (X i) := by simp [box]

variable [Ranked N] [Ranked N'] {a : ι → Op N} {X X' : ℕ → N.Sub Unit} {R : N.Sub (Fin n ⊕ Fin n)}

theorem irregularity_map (f : Emb N N') (d : Op N) (A B) : irregularity (d.map f.toHom) (f A) (f B) = irregularity d A B := by
  simp only [irregularity, img_map, Emb.rk_eq, Emb.excess_hom_eq]

namespace Relates

theorem exc_kept_graph_le_of_relates (h : Relates a η X X' R) (i) : exc R (kept (a i).graph R) ≤ η :=
  let ⟨_, l, m⟩ := h.commutes i; (excess_mono₃ le_rfl fun v x => mem_kept.2 (m v x)).trans l

theorem map (h : Relates a η X X' R) (f : Emb N N') : Relates (fun i => (a i).map f.toHom) η (fun l => f (X l)) (fun l => f (X' l)) (f R) := by
  have e {κ : Type} [Finite κ] {A B : N.Sub κ} (h : exc A B ≤ η) := (f.excess_hom_eq A B).trans_le h
  refine ⟨by simpa [map_box] using f.mono h.low, by simpa [map_box] using f.mono h.high, ?_, ?_, ?_, ?_,
    fun i => ⟨_, by simpa only [map_kept, Op.graph_map] using e (h.exc_kept_graph_le_of_relates i), fun _ => mem_kept.1⟩⟩
  exacts [by simpa only [map_box, Hom.map_map] using e h.total, by simpa only [map_box, Hom.map_map] using e h.onto,
    by simpa only [map_box, Hom.map_comap] using e h.injective, by simpa only [map_box, Hom.map_comap] using e h.single]

end Relates

section Limit
variable {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Ranked (K i)] (Λ : Ultra 𝒰 K N)

theorem img_ultra {a : Op N} {b : ∀ i, Op (K i)} (h : a.graph = Λ.lim fun i => (b i).graph) (X) :
    img a (Λ.lim X) = Λ.lim fun i => img (b i) (X i) := by simp [img, h]

theorem tendsto_irregularity {a : Op N} {b : ∀ i, Op (K i)} (h : a.graph = Λ.lim fun i => (b i).graph) (A B) :
    Tendsto (fun i => irregularity (b i) (A i) (B i)) 𝒰 (𝓝 (irregularity a (Λ.lim A) (Λ.lim B))) := by
  rw [irregularity, img_ultra Λ h]
  exact ((Λ.tendsto_rk B).sub (Λ.tendsto_rk A)).sub ((Λ.tendsto_excess₂ ..).const_mul 2)

theorem Relates.eventually [Finite ι] {b : ∀ i, ι → Op (K i)} {X X' : ∀ i, ℕ → (K i).Sub Unit}
    (h : Relates a η (fun l => Λ.lim (X · l)) (fun l => Λ.lim (X' · l)) R) (e : ∀ x, (a x).graph = Λ.lim fun i => (b i x).graph)
    (m : ∀ i, Monotone (X i)) (m' : ∀ i, Monotone (X' i)) (l : η < η') : ∀ᶠ i in 𝒰, ∃ R, Relates (n := n) (b i) η' (X i) (X' i) R := by
  obtain ⟨S, low, high, rfl⟩ : ∃ S : ∀ i, (K i).Sub (Fin n ⊕ Fin n), (∀ i, (box fun l : Fin n => X i l).prod (box fun l : Fin n => X' i l) ≤ S i) ∧
      (∀ i, S i ≤ (box fun l : Fin n => X i (l + 1)).prod (box fun l : Fin n => X' i (l + 1))) ∧ Λ.lim S = R := by
    obtain ⟨S, rfl⟩ := Λ.surjective R
    refine ⟨fun i => (S i ⊔ _) ⊓ _, fun i => le_inf le_sup_right fun v x => ?_, fun _ => inf_le_right, ?_⟩
    · simp only [Lin.Sub.mem_prod, mem_box] at x ⊢
      exact ⟨fun l => m i l.1.le_succ (x.1 l), fun l => m' i l.1.le_succ (x.2 l)⟩
    · conv_rhs => rw [← inf_eq_left.2 h.high, ← sup_eq_left.2 h.low]
      simp [box]
  have late {κ : Type} [Finite κ] {A B : ∀ i, (K i).Sub κ} (h : exc (Λ.lim A) (Λ.lim B) ≤ η) := (Λ.tendsto_excess₂ A B).eventually_le_const (h.trans_lt l)
  refine ((late ?_).and <| (late ?_).and <| (late ?_).and <| (late ?_).and <| eventually_all.2 fun x => late ?_).mono
    fun i k => ⟨S i, low i, high i, k.1, k.2.1, k.2.2.1, k.2.2.2.1, fun x => ⟨_, k.2.2.2.2 x, fun _ => mem_kept.1⟩⟩
  exacts [by simpa [box] using h.total, by simpa [box] using h.onto, by simpa [box] using h.injective, by simpa [box] using h.single,
    by simpa [kept, e] using h.exc_kept_graph_le_of_relates x]

end Limit

section Field
open Finset
variable {L : Lin} {A : Set (Op L)} {P : L.Sub Unit} (G : Grading A P) {v : Fin n → L.M}

def join (v : Fin n → L.M) : L.M := ∑ l : Fin n, G.e l (v l)

variable (n) in
def unjoinSubspace (V : L.Sub Unit) : L.Sub (Fin n) := (Op.null (fun _ : Unit => Sum.elim (fun l : Fin n => G.e l) fun _ : Unit => -1) ⊓ V.comap .snd).map .fst

@[simp] theorem mem_unjoinSubspace {V} : v ∈ unjoinSubspace n G V ↔ (fun _ => join G v) ∈ V := by
  rw [unjoinSubspace, mem_map_fst]; simp [Lin.Sub.Rel, exists_unit_fun, add_neg_eq_zero, join]

theorem exc_unjoinSubspace_le [Ranked L] (V V') : exc (unjoinSubspace n G V) (unjoinSubspace n G V') ≤ exc V V' := by
  grw [unjoinSubspace, unjoinSubspace, excess_map_le₃, excess_inf_inf, excess_self₃, zero_add, excess_comap_le₄]

theorem e_join (l : Fin n) : G.e l (join G v) = G.e l (v l) := by
  rw [join, map_sum, Fintype.sum_eq_single l fun m ne => by simp [← Op.mul_apply, G.orth.ortho (Fin.val_injective.ne ne.symm)]]
  exact Op.idem_apply G.e_idem

theorem mem_step {l x} : (fun _ => x) ∈ G.step l ↔ G.part l x = x := Op.mem_range_idem G.part_idem

theorem exists_join (h : G.n = n) (x) : ∃ v ∈ box fun l : Fin n => G.step (l + 1), join G v = G.total x :=
  ⟨fun l => G.e l x, by simp [mem_step, ← Op.mul_apply, G.part_mul_e], by simp [join, Op.idem_apply, Grading.total, h, sum_range]⟩

theorem total_join : G.total (join G v) = join G v := by simp [join, ← Op.mul_apply]

theorem mem_of_join (h : v ∈ box fun l : Fin n => G.step (l + 1)) (z : join G v = 0) : v ∈ box fun l : Fin n => G.step l := by
  simpa [mem_step, G.part_succ, ← e_join, z] using h

theorem join_apply {a : Op L} (e : G.n = n) (k : ∀ l, Keeps a (G.step l)) (h : v ∈ box fun l : Fin n => G.step (l + 1)) :
    join G (fun l => a (v l)) = G.gr a (join G v) := by
  rw [Grading.gr, e, sum_range, Op.sum_apply]
  refine sum_congr rfl fun l _ => ?_
  have z : G.e l * (a * G.part l) = 0 := Grading.e_mul_mul_part (A := {a}) { G with keeps := fun l _ e => e ▸ k l } rfl
  conv_lhs => dsimp only; rw [← (mem_step G).1 (mem_box.1 h l)]
  simpa [e_join, G.part_succ] using congr($z (v l))

theorem SameGraded.relates [Tensor L] [Complete L] [Products L] [Fintype ι] {a : ι → Op L} {X X' : ℕ → L.Sub Unit} (h : SameGraded a η n X X')
    (k : ∀ i l, Keeps (a i) (X l)) (k' : ∀ i l, Keeps (a i) (X' l)) : ∃ R, Relates (n := n) a η X X' R := by
  obtain ⟨G, G', g, g', s, s', θ, e, small⟩ := h
  generalize X n = P, X' n = P' at G G'
  subst s s'
  have left : G'.total * θ = θ := by rw [← e]; simp [← mul_assoc]
  have right : θ * G.total = θ := by rw [← e]; simp [mul_assoc]
  have u := (congrArg norm left).ge.trans (rank_mul_le_left ..)
  have u' := (congrArg norm right).ge.trans (rank_mul_le_right ..)
  have pos : 0 ≤ ∑ i, ‖θ * G.gr (a i) - G'.gr (a i) * θ‖ := sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨R, mem⟩ : ∃ R : L.Sub (Fin n ⊕ Fin n), ∀ v, v ∈ R ↔ ((fun l => v (.inl l)) ∈ box fun l : Fin n => G.step (l + 1)) ∧
      ((fun l => v (.inr l)) ∈ box fun l : Fin n => G'.step (l + 1)) ∧ θ (join G fun l => v (.inl l)) = join G' fun l => v (.inr l) :=
    ⟨(box fun l : Fin n => G.step (l + 1)).prod (box fun l : Fin n => G'.step (l + 1)) ⊓
      Op.null fun _ : Unit => Sum.elim (fun l : Fin n => θ * G.e l) fun l : Fin n => -G'.e l, by simp [join, add_neg_eq_zero, and_assoc]⟩
  have low {P} (G : Grading (L := L) ∅ P) {v} (h : v ∈ box fun l : Fin n => G.step l) : (v ∈ box fun l : Fin n => G.step (l + 1)) ∧ join G v = 0 :=
    ⟨mem_box.2 fun l => G.step_mono l.1.le_succ (mem_box.1 h l), sum_eq_zero fun l _ => by
      rw [← (mem_step G).1 (mem_box.1 h l), ← Op.mul_apply, G.e_mul_part]; simp⟩
  refine ⟨R, fun v m => ?_, fun v m => Lin.Sub.mem_prod.2 ⟨((mem v).1 m).1, ((mem v).1 m).2.1⟩, ?_, ?_, ?_, ?_, fun i => ?_⟩
  · simp only [mem, low G (Lin.Sub.mem_prod.1 m).1, low G' (Lin.Sub.mem_prod.1 m).2, map_zero, and_self]
  · refine (excess_eq_zero₂.2 fun v m => ?_).trans_le (by linarith)
    obtain ⟨w, x, y⟩ := exists_join G' g' (θ (join G v))
    exact mem_map_fst.2 ⟨w, (mem _).2 ⟨m, x, (y.trans congr($left _)).symm⟩⟩
  · refine (excess_mono₃ (a := box fun l : Fin n => G'.step (l + 1)) (c := unjoinSubspace n G' G'.total.range) (d := unjoinSubspace n G' θ.range)
      (fun v _ => (mem_unjoinSubspace G').2 (Op.mem_range.2 ⟨_, total_join G'⟩)) le_rfl |>.trans <|
      (exc_unjoinSubspace_le ..).trans (by rw [excess_of_ge₂ ((congrArg _ left).ge.trans Op.range_mul_le)]; simp only [Op.rk_range]; linarith)).trans' ?_
    simp only [excess_eq_rank_sub_rank_inf₂]
    refine sub_le_sub_left (rk_mono fun v m => ⟨m.1, ?_⟩) _
    obtain ⟨z, c⟩ := Op.mem_range.1 ((mem_unjoinSubspace G').1 m.2)
    obtain ⟨w, x, y⟩ := exists_join G g z
    exact mem_map_snd.2 ⟨w, (mem _).2 ⟨x, m.1, (congrArg θ y).trans (congr($right z).trans c)⟩⟩
  · have := rk_img (a := θ) (X := G.total.range)
    rw [img_range, right, excess_eq_rank_sub_rank_inf₂, Op.rk_range, Op.rk_range] at this
    refine le_trans (excess_mono₃ (c := (box fun l : Fin n => G.step (l + 1)) ⊓ unjoinSubspace n G (G.total.range ⊓ θ.ker))
      (d := (box fun l : Fin n => G.step (l + 1)) ⊓ unjoinSubspace n G ⊥) (fun v m => ?_) fun v m => mem_of_join G m.1 ?_) ?_
    · obtain ⟨x, -, y⟩ := (mem (Sum.elim v 0)).1 (by simpa using m)
      exact ⟨x, (mem_unjoinSubspace G).2 ⟨Op.mem_range.2 ⟨_, total_join G⟩, Op.mem_ker.2 (y.trans (by simp [join]))⟩⟩
    · exact congrFun (mem_bot.1 ((mem_unjoinSubspace G).1 m.2)) ()
    · grw [excess_inf_inf, excess_self₃, exc_unjoinSubspace_le, excess_bot₂]; linarith
  · refine (excess_eq_zero₂.2 fun v m => ?_).trans_le (by linarith)
    obtain ⟨-, x, y⟩ := (mem (Sum.elim 0 v)).1 (by simpa using m)
    exact mem_of_join G' x (y.symm.trans (by simp [join]))
  · refine ⟨R ⊓ (unjoinSubspace n G (θ * G.gr (a i) - G'.gr (a i) * θ).ker).comap .fst, ?_, fun v m => ?_⟩
    · grw [excess_inf_le₂, excess_self₃, excess_mono₃ (c := (unjoinSubspace n G ⊤).comap .fst) (fun _ _ => by simp) le_rfl, excess_comap_le₄, exc_unjoinSubspace_le, ← rk_img, img_top, Op.rk_range]
      linarith [single_le_sum (f := fun i => ‖θ * G.gr (a i) - G'.gr (a i) * θ‖) (fun _ _ => norm_nonneg _) (mem_univ i)]
    obtain ⟨x, y, z⟩ := (mem v).1 m.1
    refine (mem _).2 ⟨mem_box.2 fun l => keeps_iff.1 (k i _) _ (mem_box.1 x l), mem_box.2 fun l => keeps_iff.1 (k' i _) _ (mem_box.1 y l), ?_⟩
    rw [join_apply G g (k i) x, join_apply G' g' (k' i) y, ← z]
    simpa [sub_eq_zero] using (Lin.Sub.mem_inf.1 m).2

end Field
end FormsAsCovers.Labels
