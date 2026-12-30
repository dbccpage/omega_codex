import Gln.GaussianModel.Varieties.Pascal.Invariants
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Specialisation

noncomputable section

namespace GaussianVarieties.Pascal
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology
open GaussianFoundations.Sheaf (box)

variable {Ω E : Lin} [Tensor Ω] [Ranked E] {ι κ α μ : Type} [Finite ι] [Finite κ] [Finite α] {k : SubField Ω} {ε : ℝ} (x : Spec Ω E)

def loss (l : α → Site) (A : α → Ω.Sub Unit) (K : Ω.Sub α) : ℝ := rk (x (box fun a => leg (l a) (A a)) ⊓ x (base K)) - meet l A K

theorem loss_nonneg (l : α → Site) (A K) : 0 ≤ loss x l A K := by rw [loss, sub_nonneg, meet, ← x.rk_eq]; exact rk_mono (x.inf_le ..)

theorem loss_eq_dist (l : α → Site) (A K) :
    loss x l A K = (dist (box fun a => leg (l a) (A a)) (base K) - dist (x (box fun a => leg (l a) (A a))) (x (base K))) / 2 := by
  simp only [loss, meet, dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, x.rk_eq]; ring

variable (k) in
def Exact : Prop := ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) ⦃K⦄, k K → x (K.map f) = (x K).map f

namespace Exact
variable {x} (h : Exact k x) (l : α → Site) (A B : α → Ω.Sub Unit) {K : Ω.Sub (α ⊕ ι)}
include h

theorem comap (f : Mat ι κ) {K} (m : k K) : x (K.comap f) = (x K).comap f := eq_of_le_of_rk_le (x.comap_le ..) <| by
  have : x (.map f ⊤ ⊔ K) = .map f ⊤ ⊔ x K := by
    rw [Lin.Sub.sup_eq_map, h _ (Class.prod _ (Class.map _ (Class.top _)) m), x.map_prod, h f (Class.top _), x.map_top, ← Lin.Sub.sup_eq_map]
  simp [rk_comap, exc, ← this]

theorem dist_eval (m : k K) :
    dist (x (eval l A K)) ((x (base K)).relImage (x (box fun a => leg (l a) (A a)))) ≤ loss x l A (K.map .fst) + loss x l A (K.comap .inl) := by
  replace m : k (base K) := along_mem.2 m
  simp only [loss, meet, eval, Hom.map_map, Hom.map_comap, h _ m, h.comap _ m]
  generalize base K = R, (box fun a => leg (l a) (A a)) = X at *
  have size {L : Lin} [Ranked L] (R : L.Sub (α ⊕ ι)) X : rk (Lin.Sub.comap .fst X ⊓ R) = rk R - rk (R.map .fst) + rk (X ⊓ R.map .fst) := by
    rw [inf_comm, Reduction.rk_inf_comap, excess_eq_rank_sub_rank_inf₂, inf_comm]; ring
  have le : x (X.comap .fst ⊓ R) ≤ (x X).comap .fst ⊓ x R := (x.inf_le ..).trans (inf_le_inf_right _ (x.comap_le ..))
  have a : exc ((x R).relImage (x X)) (x (R.relImage X)) ≤ _ := (excess_mono₃ le_rfl (x.map_le ..)).trans (excess_map_le₃ ..)
  rw [excess_of_ge₂ le, x.rk_eq, size, size, x.rk_eq] at a
  rw [dist_comm, dist_eq_two_mul_excess, x.rk_eq, rk_relImage, rk_relImage, ← h.comap .inr m, x.rk_eq]
  linarith [(congrArg rk (h .fst m)).symm.trans (x.rk_eq _)]

theorem dist_eval_eval (m : k K) (d : ∀ a, dist (x (leg (l a) (A a))) (x (leg (l a) (B a))) ≤ ε) : dist (x (eval l A K)) (x (eval l B K)) ≤
    loss x l A (K.map .fst) + loss x l A (K.comap .inl) + Nat.card α * ε + (loss x l B (K.map .fst) + loss x l B (K.comap .inl)) :=
  (dist_triangle4 ..).trans <| add_le_add_three (h.dist_eval l A m) ((dist_relImage ..).trans (by simpa using dist_box_le d))
    ((dist_comm ..).trans_le (h.dist_eval l B m))

theorem exc_map_le_add_loss (m : k K) (f : Mat ι κ) : exc (x ((eval l A K).map f)) ((x (eval l A K)).map f) ≤
    loss x l A (((relOfMat f).relComp K).map .fst) + loss x l A (((relOfMat f).relComp K).comap .inl) + (loss x l A (K.map .fst) + loss x l A (K.comap .inl)) := by
  have e {L : Lin} (K : L.Sub (α ⊕ ι)) : (relOfMat f).relComp K = K.map (.prod 1 f) := rel_ext fun x y => by
    rw [rel_relComp]; simp [Lin.Sub.Rel.eq_1 K, Lin.Sub.Rel.eq_1 (K.map _), (Equiv.sumArrowEquivProdArrow ..).symm.surjective.exists, Equiv.sumArrowEquivProdArrow, Sum.elim_eq_iff]; aesop
  have a := h.dist_eval l A (K := (relOfMat f).relComp K) (e K ▸ Class.map _ m)
  rw [eval, show base ((relOfMat f).relComp K) = (relOfMat f).relComp (base K) by simp [e],
    show x ((relOfMat f).relComp (base K)) = (relOfMat f).relComp (x (base K)) by rw [e, e, h _ (along_mem.2 m)]] at a
  simp only [relImage_relComp, relImage_relOfMat] at a
  exact (excess_le_dist₂ ..).trans ((dist_triangle_right ..).trans (add_le_add a ((dist_map_le ..).trans (h.dist_eval l A m))))

end Exact

variable {I : Type*} {E : I → Lin} [∀ i, Ranked (E i)] (f : Filter I) (x : ∀ i, Spec Ω (E i))

def Lossless (P : Class Ω) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃X Y : Ω.Sub ι⦄, P X → P Y → Tendsto (fun i => dist (x i X) (x i Y)) f (𝓝 (dist X Y))

variable {f x}

theorem lossless_formulas {A : μ → Ω.Sub Unit} (e : ∀ i, Exact k (x i))
    (h : ∀ ⦃α : Type⦄ [Finite α] (l : α → Site) (m : α → μ) ⦃K⦄, k K → Tendsto (fun i => loss (x i) l (A <| m ·) K) f (𝓝 0)) : Lossless f x (formulas k A) := by
  intro ι _ X Y a b
  refine tendsto_order.2 ⟨fun t p => ?_, fun t p => .of_forall fun i => ((x i).dist_le X Y).trans_lt p⟩
  have q : 0 < (dist X Y - t) / 8 := by linarith
  obtain ⟨α, _, l, m, K, mem, d⟩ := exists_eval (k := k) (A := A) ((formulas k A).prod a b) q
  have lim {κ : Type} [Finite κ] (K : Ω.Sub (α ⊕ κ)) (mem : k K) := (h l m (k.map (f := .fst) mem)).add (h l m (k.comap (f := .inl) mem))
  replace lim := (lim ((relOfMat (.fst + .snd : Mat (ι ⊕ ι) ι)).relComp K) (k.relComp (by simp) mem)).add (lim K mem)
  simp only [add_zero] at lim
  filter_upwards [lim.eventually_lt_const q] with i small
  have := (e i).exc_map_le_add_loss l (A <| m ·) mem (.fst + .snd)
  generalize eval l (A <| m ·) K = Z at this d
  have near {L : Lin} [Ranked L] (Z Z' : L.Sub (ι ⊕ ι)) := (abs_rk_sub_le (Z.map (.fst + .snd)) _).trans (dist_map_le _ Z Z')
  have a := (near (X.prod Y) Z).trans d.le
  have b := (near (x i (X.prod Y)) (x i Z)).trans (((x i).dist_le _ _).trans d.le)
  have c := rk_le_rk_add_excess (x i (Z.map (.fst + .snd))) ((x i Z).map (.fst + .snd))
  rw [Lax.map_prod] at b; rw [← Lin.Sub.sup_eq_map, rk_sup_eq_dist, abs_le] at a b; simp only [Spec.rk_eq] at b c
  linear_combination 2 * (a.2 + b.1 + c + this + small) + 2 * q

end GaussianVarieties.Pascal
