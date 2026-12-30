import Gln.GaussianModel.Foundations.Classes.Main
import Gln.GaussianModel.Foundations.Slopes.Height
import Gln.GaussianModel.Foundations.Sites.Packing

noncomputable section
namespace GaussianFoundations.Points.Smear
open Lin.Sub
variable {L L' : Lin} {ι κ : Type} [Finite ι] [Finite κ] {w : ℕ} {K : L.Sub (Fin w)} {U V : L.Sub (Fin w × ι)}

def low (w : ℕ) (ι : Type) : Mat ι (Fin w × ι) := .of fun x p => if p.1.1 = 0 then x p.2 else 0

omit [Finite ι] in
@[simp] theorem low_app (x : ι → L.M) : (low w ι).app x = fun p => if p.1.1 = 0 then x p.2 else 0 := by simp [low]

def rem (K : L.Sub (Fin w)) (U : L.Sub (Fin w × ι)) : L.Sub ι := (U ⊔ K.left ι).comap (low w ι)

@[gcongr] theorem rem_mono (l : U ≤ V) : rem K U ≤ rem K V := by unfold rem; gcongr

theorem rem_mem (P : Class L) (h : P K) (u : P U) : P (rem K U) := by unfold rem; in_class

theorem ht_rem_le [Ranked L] [Degrees L] (h : Bdl K) (u : Neutral U) : ht (rem K U) ≤ Nat.card ι * ht K := by
  grw [rem, ht_comap_le _ (Bdl.sup u.1 (Bdl.left h)), sup_comm, ht_sup_neutral (Bdl.left h) u, ht_left h]

def up (K : L.Sub (Fin w)) (X : L.Sub ι) : L.Sub (Fin w × ι) := X.map (low w ι) ⊔ K.left ι

def lift (Φ : L.Sub (Fin w ⊕ Unit)) (K : L.Sub (Fin w)) (X : L.Sub ι) : L.Sub ι := pack (packAlong ι Φ) ((up K X).reindex (.prodComm ..))

def remGraph (K : L.Sub (Fin w)) : L.Sub (Fin w ⊕ Unit) :=
  K.comap (.of fun x a => x (.inl a) - if a.1 = 0 then x (.inr ()) else 0)

def IsRem (K : L.Sub (Fin w)) (ρ : L.Map (Fin w) Unit) : Prop := ρ.graph = remGraph K

theorem exists_isRem {K : L.Sub (Fin (w + 1))} (h : IsCompl (Lin.Sub.map (.extend fun _ : Fin 1 => (0 : Fin (w + 1))) ⊤) K) : ∃ ρ, IsRem K ρ := by
  have e (y : Fin 1 → L.M) : Function.extend (fun _ : Fin 1 => (0 : Fin (w + 1))) y (0 : Fin (w + 1) → L.M) = fun a => if a = 0 then y 0 else 0 := by
    ext a; split
    · subst a; exact (Function.injective_of_subsingleton _).extend_apply y (0 : Fin (w + 1) → L.M) 0
    · exact Function.extend_apply' _ _ _ (by simpa [eq_comm])
  refine ⟨.ofGraph (remGraph K) (top_unique fun x _ => ?_) (bot_unique fun y m => ?_), Lin.Map.graph_ofGraph ..⟩
  · obtain ⟨_, ⟨y, -, rfl⟩, b, m, rfl⟩ := mem_sup.1 (h.sup_eq_top.ge (mem_top (x := x)))
    exact mem_map_fst.2 ⟨fun _ => y 0, by simpa [Lin.Sub.Rel, remGraph, e] using m⟩
  · have := h.inf_eq_bot.le (x := fun a => if a = 0 then -y () else 0) ⟨⟨fun _ => -y (), trivial, by simp [e]⟩, by simpa [remGraph, neg_ite] using m⟩
    rw [mem_bot] at this ⊢; ext; simpa using congr_fun this 0

namespace IsRem
variable {ρ : L.Map (Fin w) Unit} (h : IsRem K ρ)
include h

theorem eq_iff {x y} : ρ x () = y ↔ (fun a => x a - if a.1 = 0 then y else 0) ∈ K := by
  have := Lin.Map.rel_graph (f := ρ) (x := x) (y := fun _ => y)
  rw [h] at this; simpa [Lin.Sub.Rel, remGraph, funext_iff, Unique.forall_iff] using this.symm

theorem ker : ρ.ker = K := by ext; simp [funext_iff, Unique.forall_iff, h.eq_iff]

theorem apply_low (y) : ρ (fun a => if a.1 = 0 then y else 0) () = y := by simp [h.eq_iff]

theorem hasMap (P : Class L) (k : P K) : P.HasMap ρ := by rw [Class.HasMap, h]; exact P.comap k

theorem hom (φ : Hom L L') : IsRem (φ K) (φ.onMap ρ) := by rw [IsRem, ← Hom.map_graph, h]; exact φ.map_comap ..

theorem mem_rem {y} : y ∈ rem K U ↔ ∃ u ∈ U, (fun i => ρ (fun a => u (a, i)) ()) = y := by
  simp only [rem, mem_comap, mem_sup, ← eq_sub_iff_add_eq', exists_eq_right, ← sub_mem_comm_iff (b := (low w ι).app y)]
  simp [funext_iff, h.eq_iff]

theorem mem_up {X : L.Sub ι} {u} : u ∈ up K X ↔ (fun i => ρ (fun a => u (a, i)) ()) ∈ X := by
  simp only [up, mem_sup, ← eq_sub_iff_add_eq', exists_eq_right, mem_map, exists_exists_and_eq_and]
  simp [← h.eq_iff, ← funext_iff]

theorem rem_le_iff {X : L.Sub ι} : rem K U ≤ X ↔ U ≤ up K X := by simp [SetLike.le_def, h.mem_up, h.mem_rem]

theorem rem_eq (U : L.Sub (Fin w × ι)) : rem K U = ((Lin.Map.ofMat (.pull ((), ·))).comp (ρ.left ι)).image U := by
  ext; rw [h.mem_rem, Lin.Map.mem_image]; simp

theorem rk_rem [Ranked L] (U : L.Sub (Fin w × ι)) : rk (rem K U) = exc U (K.left ι) := by
  rw [h.rem_eq, Lin.Map.rk_image]; congr 1; ext; simp [funext_iff, h.eq_iff]

theorem rem_map (f : Mat ι κ) (U : L.Sub (Fin w × ι)) : rem K (U.map (f.right _)) = (rem K U).map f := by
  have e (u : Fin w × ι → L.M) (j) : ρ (fun a => f.app (fun i => u (a, i)) j) () = f.app (fun i => ρ (fun a => u (a, i)) ()) j := by
    refine .trans ?_ (f.app_natural ((Pi.evalAddMonoidHom _ ()).comp (AddMonoidHomClass.toAddMonoidHom ρ)) (fun i a => u (a, i)) j).symm
    exact congrArg (ρ · ()) (funext fun a => f.app_natural (Pi.evalAddMonoidHom (fun _ => L.M) a) (fun i a => u (a, i)) j)
  ext; simp [h.mem_rem, e]

end IsRem

def embOfMap [Ranked L] [Ranked L'] (P : Class L) (F : ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι)
    (mono : ∀ {ι : Type} [Finite ι] {X Y : L.Sub ι}, P X → P Y → X ≤ Y → F X ≤ F Y)
    (rank : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, P X → rk (F X) = rk X)
    (image : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub ι}, P X → F (X.map f) = (F X).map f) : PartialRankEmbedding P L' :=
  have comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X} (h : P X) : F (X.comap f) ≤ (F X).comap f := by
    rw [← map_le_iff, ← image f (P.comap h)]; exact mono (by in_class) h (map_le_iff.2 le_rfl)
  have inf {ι : Type} [Finite ι] {X Y : L.Sub ι} (h : P X) (k : P Y) : F (X ⊓ Y) ≤ F X ⊓ F Y :=
    le_inf (mono (P.inf h k) h inf_le_left) (mono (P.inf h k) k inf_le_right)
  have sup {ι : Type} [Finite ι] {X Y : L.Sub ι} (h : P X) (k : P Y) : rk (F X ⊔ F Y) = rk (X ⊔ Y) := by
    have : F (X.prod Y) = (F X).prod (F Y) := eq_of_le_of_rk_le ((inf (P.comap h) (P.comap k)).trans (inf_le_inf (comap _ h) (comap _ k)))
      (by simp [rank h, rank k, rank (P.prod h k)])
    rw [← rank (P.sup h k), Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, image _ (P.prod h k), this]
  { toFun := F
    map_map := image
    rk_eq := rank
    map_inf {_ _ X Y} h k := eq_of_le_of_rk_le (inf h k)
      (by linarith [sup h k, rank h, rank k, rank (P.inf h k), rk_sup_add_inf X Y, rk_sup_add_inf (F X) (F Y)])
    map_comap {ι _ _ _} f X h := eq_of_le_of_rk_le (comap f h) (by
      have t : F (⊤ : L.Sub ι) = ⊤ := rk_eq_card.1 (by simp [rank P.top])
      rw [rank (P.comap h), rk_comap, rk_comap, ← t, ← image f P.top, exc, exc, sup (P.map P.top) h, rank h]) }

end GaussianFoundations.Points.Smear
