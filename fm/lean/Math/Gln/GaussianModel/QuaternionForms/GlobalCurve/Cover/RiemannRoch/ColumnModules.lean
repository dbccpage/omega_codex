import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.Defs
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Main

noncomputable section
namespace QuaternionForms.Global.Export
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub
open Set (range)
variable {Λ : Lin} [World Λ] {ι κ E : Type} [Finite ι] [Finite κ] [OpField E] {X Y : Λ.Sub ι} {g : 𝔖}

structure Onto (φ : OpsIn E Λ) (F : Galois.SubField Λ) : Prop where
  mem_range {x : Op Λ} : x ∈ range φ ↔ F x.graph
  products : HasProducts F

variable {φ : OpsIn E Λ} {F : Galois.SubField Λ} {v : ι → E}

omit [World Λ] in
theorem Basic.mem_graph {θ : Op Λ} {x} : x ∈ θ.graph ↔ θ (x (.inl ())) = x (.inr ()) := by
  rw [← Op.rel_graph (v := x ∘ .inl) (w := x ∘ .inr) |>.trans (Iff.rfl (a := θ (x (.inl ())) = x (.inr ()))), Lin.Sub.Rel, Sum.elim_comp_inl_inr]

variable (φ) in
def Basic.colMap (v : ι → E) : Λ.Map Unit ι :=
  ⟨fun m i => φ (v i) (m ()), inter fun i => (φ (v i)).graph.comap (.pull (Sum.map id fun _ => i)), by simp [Lin.Sub.Rel, mem_graph, funext_iff]⟩

open Basic

@[simp] theorem Basic.colMap_apply (m) : colMap φ v m = fun i => φ (v i) (m ()) := rfl

theorem Basic.graph_colMap : (colMap φ v).graph = inter fun i => (φ (v i)).graph.comap (.pull (Sum.map id fun _ => i)) := by
  ext; simp [Lin.Map.mem_graph, mem_graph, funext_iff]

theorem Basic.ops_ext {a b : E} (h : ∀ m, φ a m = φ b m) : a = b := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← φ.rank_map, map_sub, Op.ext h, sub_self, ← Op.rk_range, Op.range_zero, rk_bot]

theorem mem_col {x} : x ∈ col φ v ↔ ∃ m, ∀ i, φ (v i) m = x i := by
  rw [col, ← graph_colMap, mem_map_snd]; simp [funext_iff, exists_unit_fun]

theorem mem_vecs : v ∈ vecs φ X ↔ ∀ m, (fun i => φ (v i) m) ∈ X := .rfl

theorem col_le : col φ v ≤ X ↔ v ∈ vecs φ X :=
  ⟨fun h m => h (mem_col.2 ⟨m, fun _ => rfl⟩), fun h _ x => let ⟨m, e⟩ := mem_col.1 x; funext e ▸ h m⟩

theorem vecs_mono (h : X ≤ Y) : vecs φ X ≤ vecs φ Y := fun _ x m => h (x m)
@[simp] theorem vecs_top : vecs φ (⊤ : Λ.Sub ι) = ⊤ := top_unique fun _ _ _ => mem_top

@[simp] theorem vecs_bot : vecs φ (⊥ : Λ.Sub ι) = ⊥ :=
  bot_unique fun _ h => funext fun i => ops_ext (φ := φ) fun m => by simpa using congrFun (mem_bot.1 (h m)) i

theorem vecs_inf : vecs φ (X ⊓ Y) = vecs φ X ⊓ vecs φ Y := by ext; simp [mem_vecs, forall_and]
theorem col_smul : col φ (g • v) = perm g (col φ v) := by simp [col]
theorem smul_mem_vecs : g • v ∈ vecs φ (perm g X) ↔ v ∈ vecs φ X := by simp [← col_le, col_smul]

theorem Basic.excess_columnModule (φ : OpsIn E Λ) (v : ι → E) (Y) : exc (col φ v) Y = 1 - rk ((colMap φ v).preimage Y) := by
  rw [Lin.Map.rk_preimage, show (colMap φ v).range = col φ v by ext; simp [mem_col, funext_iff, exists_unit_fun]]; simp

theorem Basic.op_smul_mem {a : E} : MulOpposite.op a • v ∈ vecs φ Y ↔ (φ a).range ≤ (colMap φ v).preimage Y :=
  ⟨fun h x m => by obtain ⟨m, e⟩ := Op.mem_range.1 m; simpa [e] using h m, fun h m => by simpa using h (x := fun _ => φ a m) (by simp)⟩

theorem Basic.le_rk_span (φ : OpsIn E Λ) (v : ι → E) (Y) : .ofReal (exc (col φ v) Y) ≤ Rk (Eᵐᵒᵖ ∙ v) (vecs φ Y) := by
  rw [Rk_span, excess_columnModule]
  exact le_iInf₂ fun a h => ENNReal.ofReal_le_ofReal (sub_le_sub_left (by simpa using rk_mono (op_smul_mem.1 h)) _)

theorem saturated_vecs (φ : OpsIn E Λ) (X : Λ.Sub ι) : Saturated (vecs φ X) := fun _ h v m => by
  have := (le_rk_span φ v X).trans ((Rk.mono_left ((Submodule.span_singleton_le_iff_mem ..).2 m)).trans h.le)
  exact col_le.1 (excess_eq_zero₂.1 (le_antisymm (by simpa using this) (by simp)))

namespace Onto
variable (o : Onto φ F)
include o

theorem graph (a) : F (φ a).graph := o.mem_range.1 ⟨a, rfl⟩
theorem graph_col (v : ι → E) : F (colMap φ v).graph := by rw [graph_colMap]; exact Class.inter _ fun _ => F.comap (o.graph _)
theorem mem_col (v : ι → E) : F (col φ v) := F.map (Class.inter _ fun _ => F.comap (o.graph _))

theorem exists_compl (x : F X) : ∃ Y, F Y ∧ IsCompl X Y := by
  obtain ⟨X, rfl⟩ := F.exists_incl x
  have := o.products.lin
  obtain ⟨Y, h⟩ := exists_isCompl X
  exact ⟨F.incl Y, by simp, .of_eq (by rw [← Hom.map_inf, h.inf_eq_bot]; simp) (by rw [← Hom.map_sup, h.sup_eq_top]; simp)⟩

theorem exists_col {G : Λ.Sub (Unit ⊕ ι)} (h : F G) (t : ∀ m, ∃ x, G.Rel m x) : ∃ v : ι → E, ∀ m, G.Rel (fun _ => m) fun i => φ (v i) m := by
  obtain ⟨C, c, k⟩ := o.exists_compl (X := G.comap .inr) (F.comap h)
  have ex m : ∃ x ∈ C, G.Rel m x := by
    obtain ⟨x, r⟩ := t m
    obtain ⟨a, p, b, q, rfl⟩ := mem_sup.1 (k.sup_eq_top.ge (mem_top (x := x)))
    exact ⟨b, q, by simpa using r.sub (show G.Rel 0 a by simpa [Lin.Sub.Rel] using p)⟩
  choose s m r using ex
  have u {a x} (p : x ∈ C) (q : G.Rel a x) : x = s a :=
    sub_eq_zero.1 (mem_bot.1 (k.inf_eq_bot.le ⟨by simpa [Lin.Sub.Rel] using q.sub (r a), sub_mem (H := C) p (m a)⟩))
  have key i : ∃ a, ∀ m, φ a m = s (fun _ => m) i := by
    let H : Λ.Sub (Unit ⊕ Unit) := (relOfMat (.pull fun _ => i)).relComp (G ⊓ C.comap .snd)
    have e a b : H.Rel a b ↔ s a i = b () := by
      have k x : (G ⊓ C.comap .snd).Rel a x ↔ x = s a :=
        ⟨fun h => u (by simpa using h.2) h.1, fun e => e ▸ ⟨r a, by simpa using m a⟩⟩
      simp only [H, rel_relComp, k]; simp [unit_fun_eq]
    obtain ⟨x, g⟩ := Op.exists_graph (Γ := H).2 ⟨top_unique fun a _ => mem_map_fst.2 ⟨fun _ => s a i, (e ..).2 rfl⟩, bot_unique fun b h => by
      have := (e 0 b).1 (by simpa [Lin.Sub.Rel] using h)
      rw [← u (zero_mem C) .zero] at this; simpa [unit_fun_eq] using this.symm⟩
    obtain ⟨a, rfl⟩ := o.mem_range.2 (show F x.graph from g ▸ Class.relComp _ (Class.relOfMat _) (F.inf h (F.comap c)))
    exact ⟨a, fun m => Op.rel_graph (v := fun _ => m) (w := fun _ => s (fun _ => m) i).1 (g ▸ (e ..).2 rfl)⟩
  choose v e using key
  exact ⟨v, fun m => by simpa only [e] using r _⟩

theorem lift {G : Λ.Sub (κ ⊕ ι)} (h : F G) (u : κ → E) (t : ∀ m, ∃ x, G.Rel (fun k => φ (u k) m) x) :
    ∃ v : ι → E, ∀ m, G.Rel (fun k => φ (u k) m) fun i => φ (v i) m := by
  simpa using o.exists_col (Class.relComp _ h (o.graph_col u)) (by simpa using fun _ => t _)

theorem exists_idem [Fintype ι] (x : F X) : ∃ p : Matrix ι ι E, (∀ j, (p · j) ∈ vecs φ X) ∧ ∀ x ∈ X, ∀ i, ∑ j, φ (p i j) (x j) = x i := by
  classical
  obtain ⟨C, c, k⟩ := o.exists_compl x
  have key (j : ι) : ∃ v : ι → E, ∀ m, (fun i => φ (v i) m) ∈ X ∧ (fun i => (if i = j then m else 0) - φ (v i) m) ∈ C := by
    obtain ⟨f, e⟩ : ∃ f : Mat Unit ι, ∀ x : Unit → Λ.M, f.app x = fun i => if i = j then x () else 0 :=
      ⟨.extend fun _ => j, fun x => funext fun i => by by_cases e : i = j <;> simp [Function.extend_def, e, eq_comm (a := j)]⟩
    obtain ⟨v, h⟩ := o.exists_col (G := X.comap .snd ⊓ C.comap (f.comp .fst - .snd)) (F.inf (F.comap x) (F.comap c))
      fun m => by simpa [Lin.Sub.Rel, Pi.sub_def] using mem_sup_iff_sub.1 (k.sup_eq_top.ge (mem_top (x := f.app m)))
    exact ⟨v, fun m => by have := h m; simp only [Lin.Sub.Rel, mem_inf, mem_comap, Mat.sub_app] at this; simpa [Pi.sub_def, e] using this⟩
  choose v h using key
  refine ⟨fun i j => v j i, fun j m => (h j m).1, fun x m i => ?_⟩
  have := k.inf_eq_bot.le (mem_inf.2 ⟨fun_sub_mem m (fun_sum_mem (s := .univ) fun j _ => (h j (x j)).1),
    by simpa using fun_sum_mem (s := .univ) fun j _ => (h j (x j)).2⟩)
  exact (sub_eq_zero.1 (congrFun (mem_bot.1 this) i)).symm

theorem exists_cols (x : F X) : ∃ s : Finset (ι → E), s.sup (col φ) = X := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨p, a, b⟩ := o.exists_idem x
  refine ⟨.image (fun j => (p · j)) .univ, ?_⟩
  rw [Finset.sup_image]
  exact (Finset.sup_le fun j _ => col_le.2 (a j)).antisymm fun x m =>
    mem_finsetSup.2 ⟨fun j i => φ (p i j) (x j), fun j => Export.mem_col.2 ⟨_, fun _ => rfl⟩, funext fun i => by simpa using b x m i⟩

theorem le_iff (x : F X) : vecs φ X ≤ vecs φ Y ↔ X ≤ Y := by
  obtain ⟨s, rfl⟩ := o.exists_cols x
  exact ⟨fun h => Finset.sup_le fun v m => col_le.2 (h (col_le.1 (Finset.le_sup m))), vecs_mono⟩

theorem vecs_col (v : ι → E) : vecs φ (col φ v) = Eᵐᵒᵖ ∙ v := by
  refine le_antisymm (fun u h => ?_) ((Submodule.span_singleton_le_iff_mem ..).2 (col_le.1 le_rfl))
  obtain ⟨a, e⟩ := o.lift (Class.relSymm _ (o.graph_col v)) u fun m => by simpa [funext_iff, exists_unit_fun] using Export.mem_col.1 (h m)
  simp only [rel_relSymm, Lin.Map.rel_graph, colMap_apply, funext_iff] at e
  exact Submodule.mem_span_singleton.2 ⟨.op (a ()), funext fun i => ops_ext (φ := φ) fun m => by simpa using e m i⟩

theorem mem_vecs_map (x : F X) (f : Mat ι κ) {u} : u ∈ vecs φ (X.map f) ↔ ∃ v ∈ vecs φ X, f.app v = u := by
  have n (v : ι → E) m k : f.app (fun i => φ (v i) m) k = φ (f.app v k) m := f.app_natural (.mk' (fun a : E => φ a m) (by simp)) v k
  refine ⟨fun h => ?_, fun ⟨v, h, e⟩ m => mem_map.2 ⟨_, h m, funext (e ▸ n v m)⟩⟩
  obtain ⟨v, e⟩ := o.lift (G := X.comap .snd ⊓ ker (f.comp .snd - .fst)) (by in_class) u fun m => by simpa [Lin.Sub.Rel, sub_eq_zero] using h m
  simp [Lin.Sub.Rel, sub_eq_zero, funext_iff, n] at e
  exact ⟨v, fun m => (e m).1, funext fun k => ops_ext fun m => (e m).2 k⟩

theorem vecs_sup (x : F X) (y : F Y) : vecs φ (X ⊔ Y) = vecs φ X ⊔ vecs φ Y := by
  refine le_antisymm (fun u h => ?_) (sup_le (vecs_mono le_sup_left) (vecs_mono le_sup_right))
  obtain ⟨v, m, rfl⟩ := (o.mem_vecs_map (Class.prod _ x y) _).1 (Lin.Sub.sup_eq_map X Y ▸ h)
  simpa using Submodule.add_mem_sup (S := vecs φ X) (T := vecs φ Y) (fun a => (mem_prod.1 (m a)).1) fun a => (mem_prod.1 (m a)).2

theorem rk_span (v : ι → E) (y : F Y) : Rk (Eᵐᵒᵖ ∙ v) (vecs φ Y) = .ofReal (exc (col φ v) Y) := by
  obtain ⟨p, a, b⟩ := o.exists_idem (X := (colMap φ v).preimage Y) (Class.relPreimage _ (o.graph_col v) y)
  refine le_antisymm ?_ (le_rk_span ..)
  rw [Rk_span, excess_columnModule]
  refine iInf₂_le_of_le (p () ()) (fun m => by simpa using a () m) (ENNReal.ofReal_le_ofReal (sub_le_sub_left ?_ _))
  simpa using rk_mono (b := (φ (p () ())).range) fun x m => Op.mem_range.2 ⟨x (), by simpa using b x m ()⟩

theorem rk_vecs (x : F X) (y : F Y) : Rk (vecs φ X) (vecs φ Y) = .ofReal (exc X Y) := by
  classical
  obtain ⟨s, rfl⟩ := o.exists_cols x
  clear x
  induction s using Finset.induction generalizing Y with
  | empty => simp [exc]
  | insert v s _ i =>
    rw [Finset.sup_insert, o.vecs_sup (o.mem_col v) (Class.finsetSup _ fun _ _ => o.mem_col _), Rk.sup_left, ← o.vecs_sup (o.mem_col v) y,
      i (Class.sup _ (o.mem_col v) y), o.vecs_col, o.rk_span v y, ← ENNReal.ofReal_add (by simp) (by simp)]
    simp [exc, sup_assoc, sup_left_comm]

end Onto
end QuaternionForms.Global.Export
