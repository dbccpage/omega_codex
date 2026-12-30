import Gln.GaussianModel.SteinbergForms.Variety.Extension.Ultraproduct
import Gln.GaussianModel.SteinbergForms.Variety.Similarity

noncomputable section

namespace SteinbergForms

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Cell Filter Topology Finset SteinbergForms.Frame

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P I : Type} [MulAction G P] {R : Set Site}

theorem Frame.exists_copy_on [IsRich Ω] (T : Frame Ω G P) (r : R.Infinite) : ∃ U, T.IsCopy U ∧ rk U.space = 1 ∧ U.sites ⊆ R := by
  obtain ⟨U, c, e, -⟩ := IsCopy.exists_rk T one_pos le_rfl Set.countable_empty
  obtain ⟨f, i⟩ := Set.countable_iff_exists_injOn.1 U.countable
  obtain ⟨g, h⟩ := Site.exists_extend U.countable ((Subtype.val_injective.comp (r.natEmbedding R).injective).comp_injOn i)
  exact ⟨U.move g, c.trans (.move ..), by simpa, Set.image_subset_iff.2 fun s m => by simp [h s m]⟩

namespace Variety

variable {E : I → Lin} [∀ i, Tensor (E i)] [∀ i, Complete (E i)] [∀ i, IsRich (E i)] {Z : I → Type} [∀ i, MulAction G (Z i)] (𝒰 : Ultrafilter I)
  {t : I → Width} {S₀ : Variety Ω G P} {S : ∀ i, Variety (E i) G (Z i)} {pt : ∀ i, P → Z i} {all : Prop}

theorem exists_limit (l : ∀ i, (S i).LimitOf S₀ (pt i) all) (f : ∀ i, (S i).IsFull) (p : ∀ i, (t i).Pos) :
    ∃ S' : Variety (FieldUltraproduct 𝒰 E) G (∀ i, Z i), S'.LimitOf S₀ (fun x i => pt i x) all ∧ S'.frames = limits 𝒰 t S := by
  refine (exists_of_limits l p le_rfl (fun q => ?_) (fun ⟨_, m, h⟩ g => ⟨_, fun i => (S i).translate_mem (m i) g, h.translate g⟩)
    fun ⟨_, m, h⟩ g => ⟨_, fun i => (S i).move_mem (m i) g, h.move g⟩).imp fun _ ⟨b, n, e⟩ => ⟨limitOf_of_limits l p b n e.le, e⟩
  choose T m e using fun i => (S i).exists_frame ((p i).mul q)
  obtain ⟨R, -, a, r⟩ := (Set.infinite_univ (α := Site)).exists_subset_countable_infinite
  choose V k u o using fun i => (T i).exists_copy_on r
  obtain ⟨U, h, w, -⟩ := exists_isLim 𝒰 q (fun i => (k i).width.trans (e i)) a o one_pos (.of_forall fun i => (u i).ge)
  exact ⟨U, ⟨V, fun i => f i _ (m i) _ (k i), h⟩, w⟩

end Variety

end SteinbergForms
