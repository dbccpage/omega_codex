import Gln.GaussianModel.FormsAsCovers.RankModules.WildModules.Defs
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRanks.ImageRanks
import Gln.GaussianModel.Foundations.Ultralimits.SubquotientRank

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter Topology
open FormsAsCovers.Tuples.Stable (box mem_box exc_img_eq_exc_pre exc_img_img_le)
open GaussianFoundations.Galois (SitedFieldEmbedding)

namespace Piece
variable {N : Lin} (Q : Subquot N Unit) {ι κ : Type} [Finite κ] {n : ℕ} {η : ℝ}

open Classical in
def cls (x : N.M) : Q.lin.M := if h : (fun _ => x) ∈ Q.top then Q.cls (fun _ : Unit => ⟨_, h⟩) () else 0

omit [Finite κ] in
theorem cls_eq (t : κ → Q.top) : Q.cls t = fun i => cls Q ((t i).1 ()) := funext fun i => by rw [cls, dite_eq_left (t i).2]; rfl

@[simp] theorem cls_zero : cls Q 0 = 0 := congrFun ((cls_eq Q (0 : Unit → Q.top)).symm.trans (map_zero _)) ()

theorem mem_lax {X : N.Sub κ} {y} : y ∈ Q.lax X ↔ ∃ v ∈ X, (∀ i, (fun _ => v i) ∈ Q.top) ∧ (fun i => cls Q (v i)) = y := by
  simp only [Q.lax_apply, Q.mem_induce, mem_left, cls_eq]
  exact ⟨fun ⟨t, m, e⟩ => ⟨_, m (), fun i => (t i).2, e⟩, fun ⟨v, m, t, e⟩ => ⟨fun i => ⟨_, t i⟩, fun _ => m, e⟩⟩

theorem mem_raise {V : Q.lin.Sub κ} {v} : v ∈ Q.raise V ↔ (∀ i, (fun _ => v i) ∈ Q.top) ∧ (fun i => cls Q (v i)) ∈ V := by
  have e (t : ∀ i, (fun _ => v i) ∈ Q.top) : v ∈ Q.raise V ↔ (fun i => cls Q (v i)) ∈ V := by
    have := Q.flat_mem_lift V (t := fun i => ⟨_, t i⟩)
    rw [← Q.left_raise, mem_left, cls_eq, Unique.forall_iff] at this
    exact this
  exact ⟨fun m => have t := mem_pow.1 (Q.raise_le V m); ⟨t, (e t).1 m⟩, fun m => (e m.1).2 m.2⟩

theorem lax_pull (P : N.Sub κ) (V) : Q.lax (P ⊓ Q.raise V) = Q.lax P ⊓ V := by
  ext; simp only [mem_lax, Lin.Sub.mem_inf, mem_raise]
  exact ⟨fun ⟨v, m, t, e⟩ => ⟨⟨v, m.1, t, e⟩, e ▸ m.2.2⟩, fun ⟨⟨v, m, t, e⟩, x⟩ => ⟨v, ⟨m, t, e ▸ x⟩, t, e⟩⟩

theorem box_pull (P : N.Sub Unit) (V : Fin n → Q.lin.Sub Unit) : (box fun i => P ⊓ Q.raise (V i)) = P.pow _ ⊓ Q.raise (box V) := by
  ext; simp [mem_raise, forall_and]

structure Induces (a : Op N) (b : Op Q.lin) : Prop where
  keeps : Keeps a Q.top
  graph : b.graph = Q.lax a.graph

variable {Q} in
theorem Induces.apply {a b x} (h : Induces Q a b) (m : (fun _ => x) ∈ Q.top) : (fun _ => a x) ∈ Q.top ∧ cls Q (a x) = b (cls Q x) :=
  have k := keeps_iff.1 h.keeps x m
  ⟨k, (mem_graph.1 (h.graph ▸ (mem_lax Q).2 ⟨Sum.elim (fun _ => x) fun _ => a x, mem_graph.2 rfl, by simp [m, k], rfl⟩)).symm⟩

variable [Ranked N]

theorem rk_pull (P : N.Sub κ) (V) : rk (P ⊓ Q.raise V) = Q.size * rk (Q.lax P ⊓ V) + rk (P ⊓ Q.bot.pow κ) := by
  rw [← lax_pull, Q.rk_lax, inf_assoc, inf_assoc, inf_eq_left.2 (Q.raise_le V), inf_eq_right.2 (Q.le_raise V), sub_add_cancel]

theorem exc_inf_raise (P : N.Sub κ) (V V') : exc (P ⊓ Q.raise V) (P ⊓ Q.raise V') = Q.size * exc (Q.lax P ⊓ V) V' := by
  rw [excess_eq_rank_sub_rank_inf₂, ← inf_inf_distrib_left, ← Q.raise_inf, rk_pull, rk_pull, excess_eq_rank_sub_rank_inf₂, inf_assoc]; ring

variable {Q} {P P' : N.Sub Unit}

theorem Induces.exc_img_inf_raise {a b} (h : Induces Q a b) (k : Keeps a P) (A B) :
    exc (img a (P ⊓ Q.raise B)) (P ⊓ Q.raise A) = Q.size * exc (img b (Q.lax P ⊓ B)) A := by
  rw [Stable.exc_img_eq_exc_pre, Stable.exc_img_eq_exc_pre, ← exc_inf_raise, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; congr 2; ext v
  simp only [Lin.Sub.mem_inf, mem_raise, mem_pre, Unique.forall_iff]
  exact and_congr_right fun m => by simp [m, h.apply m.2.1, keeps_iff.1 k (v ()) m.1]

theorem Induces.irregularity {a b A B} (h : Induces Q a b) (k : Keeps a P) (l : A ≤ Q.lax P) (l' : B ≤ Q.lax P) :
    irregularity a (P ⊓ Q.raise A) (P ⊓ Q.raise B) = Q.size * irregularity b A B := by
  simp only [Labels.irregularity, h.exc_img_inf_raise k, rk_pull, inf_eq_right.2 l, inf_eq_right.2 l']; ring

theorem Induces.rk_img {a b} (h : Induces Q a b) (k : Keeps a P) (low : Keeps a Q.bot) (i : a * a = a) (B) :
    rk (img a (P ⊓ Q.raise B)) = rk (img a (P ⊓ Q.bot)) + Q.size * rk (img b (Q.lax P ⊓ B)) := by
  have e : Q.raise ⊥ = Q.bot := by simp
  have : img a (P ⊓ Q.raise B) ⊓ (P ⊓ Q.bot) = img a (P ⊓ Q.bot) := le_antisymm
    (fun v m => mem_img.2 ⟨v (), m.2, (Op.mem_range_idem i).1 (img_le_range m.1)⟩)
    (le_inf (img_mono (inf_le_inf_left _ (by simpa using Q.le_raise B))) (k.inf low))
  rw [← excess_bot₂ (img b _), ← h.exc_img_inf_raise k, e, excess_eq_rank_sub_rank_inf₂, this]; ring

theorem relates {a : ι → Op N} {b : ι → Op Q.lin} {V V' : ℕ → Q.lin.Sub Unit} {R : Q.lin.Sub (Fin n ⊕ Fin n)} (h : Relates b η V V' R)
    (ind : ∀ i, Induces Q (a i) (b i)) (k : ∀ i, Keeps (a i) P) (k' : ∀ i, Keeps (a i) P') (le : ∀ l, V l ≤ Q.lax P) (le' : ∀ l, V' l ≤ Q.lax P')
    {c : ℝ} (small : Q.size * η ≤ c) :
    Relates a c (fun l => P ⊓ Q.raise (V l)) (fun l => P' ⊓ Q.raise (V' l)) ((P.pow _).prod (P'.pow _) ⊓ Q.raise R) := by
  have e {κ : Type} [Finite κ] (P : N.Sub κ) {A B} (l : exc A B ≤ η) : exc (P ⊓ Q.raise A) (P ⊓ Q.raise B) ≤ c := by
    have := Q.size_pos
    grw [exc_inf_raise, excess_mono₃ inf_le_right le_rfl, l, small]
  have lift {P} {V : ℕ → Q.lin.Sub Unit} (le : ∀ l, V l ≤ Q.lax P) {y} (m : y ∈ box fun l : Fin n => V (l + 1)) :
      ∃ v ∈ P.pow _, (∀ i, (fun _ => v i) ∈ Q.top) ∧ (fun i => cls Q (v i)) = y :=
    (mem_lax Q).1 (by simpa using fun l : Fin n => le _ (mem_box.1 m l))
  have pair (v w : Fin n → N.M) : (fun i => cls Q (Sum.elim v w i)) = Sum.elim (fun i => cls Q (v i)) fun i => cls Q (w i) := by ext (_ | _) <;> rfl
  refine ⟨fun v m => ?_, fun v m => ?_, ?_, ?_, ?_, ?_, fun i => ?_⟩
  · simp only [box_pull, Lin.Sub.mem_prod, Lin.Sub.mem_inf, mem_raise] at m ⊢
    exact ⟨⟨m.1.1, m.2.1⟩, Sum.rec m.1.2.1 m.2.2.1, h.low (Lin.Sub.mem_prod.2 ⟨m.1.2.2, m.2.2.2⟩)⟩
  · simp only [box_pull, Lin.Sub.mem_prod, Lin.Sub.mem_inf, mem_raise] at m ⊢
    have x := Lin.Sub.mem_prod.1 (h.high m.2.2)
    exact ⟨⟨m.1.1, fun _ => m.2.1 _, x.1⟩, m.1.2, fun _ => m.2.1 _, x.2⟩
  · refine (excess_mono₃ (box_pull ..).le fun v m => ?_).trans (e (P.pow _) h.total)
    obtain ⟨t, x⟩ := (mem_raise Q).1 m.2
    obtain ⟨y, r⟩ := mem_map_fst.1 x
    obtain ⟨w, p, t', rfl⟩ := lift le' (y := y) (Lin.Sub.mem_prod.1 (h.high r)).2
    exact mem_map_fst.2 ⟨w, Lin.Sub.mem_prod.2 ⟨m.1, p⟩, (mem_raise Q).2 ⟨Sum.rec t t', pair v w ▸ r⟩⟩
  · refine (excess_mono₃ (box_pull ..).le fun v m => ?_).trans (e (P'.pow _) h.onto)
    obtain ⟨t, x⟩ := (mem_raise Q).1 m.2
    obtain ⟨y, r⟩ := mem_map_snd.1 x
    obtain ⟨w, p, t', rfl⟩ := lift le (y := y) (Lin.Sub.mem_prod.1 (h.high r)).1
    exact mem_map_snd.2 ⟨w, Lin.Sub.mem_prod.2 ⟨p, m.1⟩, (mem_raise Q).2 ⟨Sum.rec t' t, pair w v ▸ r⟩⟩
  · exact (excess_mono₃ (fun v => by simp +contextual [mem_raise, pair, Pi.zero_def]) (box_pull ..).ge).trans (e (P.pow _) h.injective)
  · exact (excess_mono₃ (fun v => by simp +contextual [mem_raise, pair, Pi.zero_def]) (box_pull ..).ge).trans (e (P'.pow _) h.single)
  · obtain ⟨R', l, x⟩ := h.commutes i
    refine ⟨_, e _ l, fun v m => ?_⟩
    simp only [Lin.Sub.mem_prod, Lin.Sub.mem_inf, mem_raise, mem_pow] at m ⊢
    exact ⟨⟨fun l => keeps_iff.1 (k i) _ (m.1.1 l), fun l => keeps_iff.1 (k' i) _ (m.1.2 l)⟩, by simpa [(ind i).apply (m.2.1 _)] using x _ m.2.2⟩

end Piece
end FormsAsCovers.Labels
