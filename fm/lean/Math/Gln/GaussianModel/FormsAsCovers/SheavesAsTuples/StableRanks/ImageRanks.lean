import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.Basic
import Gln.GaussianModel.Foundations.Classes.GraphMaps

noncomputable section

namespace FormsAsCovers.Tuples.Stable
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)

variable {L : Lin} {a : Op L} {X Y : L.Sub Unit} {S T : Set Site}

theorem exists_copy {α : Type*} [MulAction Laurent.Sym α] [Nominal α] (s : S.Countable) (t : T.Countable) (x : α) :
    ∃ g : Laurent.Sym, (∀ s ∈ S, g s = s) ∧ Lies (S ∪ Tᶜ) (g • x) := by
  have l : Lies (T \ S)ᶜ (Subtype.val : S → Site) := ⟨S, fun _ m n => n.2 m, s, fun g h => funext fun x => h x x.2⟩
  obtain ⟨g, e, o⟩ := l.exists_copy (t.mono fun _ m => m.1) (Nominal.lies x)
  exact ⟨g, fun x m => congrFun e ⟨x, m⟩, o.mono fun x => by grind⟩

section
variable [Ranked L]

theorem rk_img (a : Op L) (X : L.Sub Unit) : rk (img a X) = rk X - rk (X ⊓ a.ker) := by
  let f : L.Map Unit Unit := ⟨fun v _ => a (v ()), a.graph, by simp [unit_fun_eq]⟩
  have e v : f v = fun _ => a (v ()) := rfl
  rw [show img a X = f.image X by ext; simp [e, exists_unit_fun, unit_fun_eq], f.rk_image, excess_eq_rank_sub_rank_inf₂]
  congr 3; ext; simp [e, funext_iff]

theorem exc_img_eq_exc_pre (a : Op L) (X Y : L.Sub Unit) : exc (img a X) Y = exc X (pre a Y) := by
  have e : img a X ⊓ Y = img a (X ⊓ pre a Y) := by
    ext v; simp only [mem_inf, mem_img, mem_pre]
    exact ⟨fun ⟨⟨x, m, e⟩, y⟩ => ⟨x, ⟨m, by rwa [e]⟩, e⟩, fun ⟨x, ⟨m, y⟩, e⟩ => ⟨⟨x, m, e⟩, by rwa [e] at y⟩⟩
  have l : a.ker ≤ pre a Y := pre_bot.ge.trans (pre_mono bot_le)
  rw [excess_eq_rank_sub_rank_inf₂, e, rk_img, rk_img, inf_assoc, inf_eq_right.2 l, excess_eq_rank_sub_rank_inf₂]; ring

theorem exc_img_img_le (a : Op L) (X Y : L.Sub Unit) : exc (img a X) (img a Y) ≤ exc X Y :=
  (exc_img_eq_exc_pre ..).trans_le (excess_mono₃ le_rfl ((gc_img a).le_u_l Y))

end

variable [Tensor L]

theorem rk_inf (x : On S X) (y : On Sᶜ Y) : rk (X ⊓ Y) = rk X * rk Y := Indep.rk_inf ⟨S, x, y⟩

theorem on_img (l : Lies S a) (x : On S X) : On S (img a X) := by have := Op.lies_iff.1 l; unfold img; in_class

theorem img_inf (l : Lies S a) (x : On S X) (y : On Sᶜ Y) : img a (X ⊓ Y) = img a X ⊓ Y := by
  refine eq_of_le_of_rk_le (le_inf (img_mono inf_le_left) ((img_mono inf_le_right).trans (keeps_of_lies y (by simpa)))) ?_
  have k : On S (X ⊓ a.ker) := by have := Op.lies_iff.1 l; unfold Op.ker; in_class
  rw [rk_inf (on_img l x) y, rk_img, rk_img, inf_right_comm, rk_inf x y, rk_inf k y, sub_mul]

theorem img_mul_inf {b : Op L} (l : Lies S a) (l' : Lies Sᶜ b) (x : On S X) (y : On Sᶜ Y) : img (a * b) (X ⊓ Y) = img a X ⊓ img b Y := by
  rw [img_mul, inf_comm, img_inf l' y (by rwa [compl_compl]), inf_comm, img_inf l x (on_img l' y)]

end FormsAsCovers.Tuples.Stable
