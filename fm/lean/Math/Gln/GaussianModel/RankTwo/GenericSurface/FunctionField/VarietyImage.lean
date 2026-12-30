import Gln.GaussianModel.MaassForms.Variety.Degree.SystemHeight
import Gln.GaussianModel.MaassForms.Variety.Hull.Map
import Gln.GaussianModel.MaassForms.RichFields.Subfield

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] [Complete Ω] {k F : SubField Ω} {ι κ : Type} [Fintype ι] [Finite κ] (σ : SitedFieldEmbedding Ω Ω')

def Height.push (h : Height k F) : Height (k.image σ) (F.image σ) where
  L := h.L
  emb := h.emb.comp (σ.invOn.restrict ((SubField.gc σ).monotone_l le_top)) (by rintro _ _ _ ⟨X, x, rfl⟩; exact (congrArg F.Mem σ.invOn_apply).mpr x)
  le := (SubField.gc σ).monotone_l h.le
  neutral := by rintro _ _ _ ⟨X, x, rfl⟩; exact h.neutral ((congrArg k.Mem σ.invOn_apply).mpr x)

@[simp] theorem Height.push_emb (h : Height k F) (X : Ω.Sub κ) : (h.push σ).emb (σ X) = h.emb X := congrArg _ σ.invOn_apply

private abbrev up (X : Sys Ω) : Sys Ω' := X.map (σ.toPartialFieldEmb ⊤).toPPoint

omit [Complete Ω] in
private theorem up_sys (N A : Ω.Sub Unit) : up σ (sys N A) = sys (σ N) (σ A) := Sys.map_sys _ trivial trivial

private theorem down_up (X : Sys Ω) : (up σ X).map σ.invOn.toPPoint = X := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  simp [up_sys, Sys.map_sys _ (σ.range_self N) (σ.range_self A)]

private theorem exists_up {X : Sys Ω'} (h : X.Over (k.image σ) (F.image σ)) : ∃ Y : Sys Ω, Y.Over k F ∧ up σ Y = X := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨⟨N, n, rfl⟩, ⟨A, a, rfl⟩, p⟩ := Sys.over_sys.1 h
  exact ⟨sys N A, Sys.over_sys.2 ⟨n, a, by simpa using p⟩, up_sys ..⟩

private theorem even_up {h : Height k F} {X : Sys Ω} {D t η} (o : X.Over k F) (e : h.Even X D t η) : (h.push σ).Even (up σ X) D t η := by
  refine ((h.push σ).even_sys ⟨_, o.1, rfl⟩ ⟨_, o.2, rfl⟩).2 ?_
  exact (congrArg₂ (IsEven · · D t η) (h.push_emb σ _) (h.push_emb σ _)).mpr e

private theorem isBox_up {h : ι → Height k F} {V a t η} (b : Height.IsBox h V a t η) : Height.IsBox (fun i => (h i).push σ) (fun i => up σ (V i)) a t η :=
  ⟨fun i => Sys.over_sys.2 ⟨⟨_, (b.over i).1, rfl⟩, ⟨_, (b.over i).2, rfl⟩, (b.over i).3.trans_eq (by simp [Sys.rank])⟩,
    fun i => even_up σ (b.over i) (b.same i), fun n => even_up σ (b.over _) (b.other n)⟩

@[simps const field height] def Variety.push (V : Variety Ω ι) : Variety Ω' ι where
  const := V.const.image σ
  field := V.field.image σ
  le := (SubField.gc σ).monotone_l V.le
  packings := V.packings.image σ
  swaps := V.swaps.image σ
  height i := (V.height i).push σ
  hull X := V.hull (X.map σ.invOn.toPPoint)
  hull_one := by simpa using @V.hull_one
  exists_pad {a ε} s p q := by
    classical
    obtain ⟨B, κ, b, k, h⟩ := V.exists_pad (s.image fun x => (x.1.map σ.invOn.toPPoint, x.2)) p q
    refine ⟨_, κ, isBox_up σ b, k, ?_⟩
    rintro ⟨_, Λ⟩ m o l
    obtain ⟨X, x, rfl⟩ := exists_up σ o
    have u : (∏ i, B i).Over V.const ⊤ := .prod fun i _ => (b.over i).top
    have := h _ (Finset.mem_image_of_mem _ m)
    simp only [down_up] at this ⊢
    rw [← Sys.map_prod _ le_top fun i _ => (b.over i).top, ← Sys.map_mul _ le_top u x.top, Sys.hull_map _ le_top (fun _ => by simp) (u.mul x.top)]
    exact this x l
  absorbs {_ a Λ ε} o p l q := by
    obtain ⟨X, x, rfl⟩ := exists_up σ o
    obtain ⟨B, t, k, b, h⟩ := V.absorbs x p l q
    refine ⟨_, t, k, isBox_up σ b, ?_⟩
    rwa [← Sys.map_prod _ le_top fun i _ => (b.over i).top, ← Sys.map_mul _ le_top x.top (.prod fun i _ => (b.over i).top), down_up]

@[simp] theorem Variety.push_hull (V : Variety Ω ι) (X : Sys Ω) : (V.push σ).hull (X.map (σ.toPartialFieldEmb F).toPPoint) = V.hull X := congrArg V.hull (down_up σ X)

end Maass
