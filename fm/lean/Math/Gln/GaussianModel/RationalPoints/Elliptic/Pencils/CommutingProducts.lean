import Gln.GaussianModel.RationalPoints.Elliptic.Pencils.TensorExactness

noncomputable section
namespace GaussianFoundations.Points.Pencils
open Variety
variable {k : Type} [Field k] {X Y ι κ V : Type} [Variety k X] [Variety k Y] [AddCommGroup V] [Module k V] {P : VPoint X V} {Q : VPoint Y V}
  {W : Submodule k (ι → V)}

variable (X Y) in
def Split.prod : Split X Y (X × Y) where
  pt := .refl _
  deg := Finsupp.sumFinsuppAddEquivProdFinsupp
  form h h' := (h.box h').cast (by ext (_ | _) <;> rfl)
  span h H := IsForm.mem_of_boxes (h.cast (by ext (_ | _) <;> rfl)) H

variable (P Q W) in
structure Mutual : Prop where
  left {κ : Type} [Finite κ] {F : Y → Submodule k (κ → k)} : Subbundle F → P.Flat (tensor W (Q F))
  right {κ : Type} [Finite κ] {E : X → Submodule k (κ → k)} : Subbundle E → Q.Flat (tensor W (P E))

namespace Mutual

theorem symm (h : Mutual P Q W) : Mutual Q P W := ⟨h.right, h.left⟩

theorem top (h : P.Commute Q) : Mutual P Q (⊤ : Submodule k (Unit → V)) :=
  ⟨fun b => (h.left b).reindex (Equiv.punitProd _).symm (by simp [Unique.forall_iff]),
    fun b => (h.right b).reindex (Equiv.punitProd _).symm (by simp [Unique.forall_iff])⟩

theorem of_top (h : Mutual P Q (tensor (⊤ : Submodule k (Unit → V)) W)) : Mutual P Q W :=
  ⟨fun b => (h.left b).reindex (.prodCongr (.punitProd _) (.refl _)) (by simp), fun b => (h.right b).reindex (.prodCongr (.punitProd _) (.refl _)) (by simp)⟩

variable [Ground k]

protected theorem tensor (h : Mutual P Q W) [Finite κ] {E : X → Submodule k (κ → k)} (c : Subbundle E) : Mutual P Q (tensor W (P E)) where
  left b := ((h.left b).tensor c).reindex ⟨fun i => ((i.1.1, i.2), i.1.2), fun i => ((i.1.1, i.2), i.1.2), fun _ => rfl, fun _ => rfl⟩ 
    (by simp; intro; constructor <;> simp +contextual)
  right b := (h.right (c.tensor b)).reindex (Equiv.prodAssoc ..).symm (by simp [P.tensor_eq c b]; intro; constructor <;> simp +contextual)

theorem exact (h : Mutual P Q W) : (((Split.prod X Y).both P Q).sub W).Exact
  | Sum.inl j => (Split.prod X Y).square_sub (fun b => h.left (subbundle_full b)) (j := j) 
    ((AddEquiv.eq_symm_apply _).1 (Finsupp.sumElim_single_zero ..).symm)
  | Sum.inr j => (Split.prod X Y).both_swap P Q ▸ (Split.prod X Y).swap.square_sub (fun b => h.right (subbundle_full b)) (j := j)
    (by rw [Split.deg_swap, Prod.swap_eq_iff_eq_swap, ← AddEquiv.eq_symm_apply]; exact (Finsupp.sumElim_zero_single ..).symm)

end Mutual

theorem exists_prod [Ground k] (h : P.Commute Q) : ∃ R, P.IsProd Q R := by
  let S := Split.prod X Y
  have t := Mutual.top h
  have x : (S.both P Q).Exact := fun j => Mod.square_of_quotients (.pen j 0) (.pen j 1) fun d =>
    ⟨_, _, _, _, d, Pi.constAddMonoidHom .., t.exact j, fun φ => ⟨φ (), rfl⟩, fun _ => ⟨rfl, rfl⟩, by simp [S]⟩
  obtain ⟨R, r⟩ := Mod.exists_point x (z := rfl) <| .of_forall fun m => by
    obtain ⟨E, b, c⟩ := S.exists_kernel (P := P) (Q := Q) (S.deg.apply_symm_apply ((S.deg m).1, 0))
    obtain ⟨F, b', c'⟩ := S.swap.exists_kernel (P := Q) (Q := P) (e := S.deg.symm (0, (S.deg m).2)) (a := (S.deg m).2) (by simp)
    rw [S.both_swap] at c'
    have := c.exists_shift c' rfl x (t.tensor b).of_top.exact (t.symm.tensor b').of_top.symm.exact ((t.tensor b).of_top.symm.tensor b').symm.exact
    exact ⟨_, _, _, by simpa [← map_add] using this⟩
  refine ⟨R, ⟨fun {ι κ} _ _ E F b b' => ?_⟩⟩
  have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
  have e x : x ∈ R (fun p => E p.1) ↔ _ := S.mem_of_gives r h b
  have e' x : x ∈ R (fun p => F p.2) ↔ _ := S.swap.mem_of_gives (by rwa [S.both_swap]) h.symm b'
  ext x; simp only [R.tensor_eq (b.comp Prod.fst) (b'.comp Prod.snd), mem_tensor, e, e']
  exact ⟨by simp +contextual, fun m => ⟨fun b => ⟨m.1 b, fun a => Q.mem_base (m.2 a) b⟩, fun a => ⟨m.2 a, fun b => P.mem_base (m.1 b) a⟩⟩⟩

end GaussianFoundations.Points.Pencils
