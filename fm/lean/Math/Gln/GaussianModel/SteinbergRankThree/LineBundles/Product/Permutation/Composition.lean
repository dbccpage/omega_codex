import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Permutation.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.SectionsOfCopies

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam MeasureTheory Function Equiv

theorem exists_perm_copies {ι : Type} [Countable ι] {S : ι → Set Site} {p q : ι → Perm Site} (c : ∀ a, (S a).Countable)
    (d : Pairwise fun a b => Disjoint (p a '' S a) (p b '' S b)) (d' : Pairwise fun a b => Disjoint (q a '' S a) (q b '' S b)) :
    ∃ g : Perm Site, ∀ a, ∀ s ∈ S a, g (p a s) = q a s :=
  (Site.exists_glue (fun a => (c a).image (p a)) (q * p⁻¹) d (by simpa [Set.image_image] using d')).imp fun _ h a s m => by simpa using h a _ ⟨s, m, rfl⟩

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H P' Γ' H' : Type}
  [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]
  [Leaf P'] [TopologicalSpace H'] [MeasureSpace H'] [Group Γ'] [MulAction Γ' P'] [MulAction Γ' H']
  {P'' Γ'' H'' : Type} [Leaf P''] [TopologicalSpace H''] [MeasureSpace H''] [Group Γ''] [MulAction Γ'' P''] [MulAction Γ'' H'']
  {f : Map P' Γ' H' P Γ H} {f' : Map P'' Γ'' H'' P' Γ' H'} {g g' p q : Perm Site} {L : Label K P Γ H} {L' : Label K P' Γ' H'} {L'' : Label K P'' Γ'' H''}

protected theorem Map.IsIso.id : (.id : Map P Γ H P Γ H).IsIso := ⟨surjective_id, bijective_id, bijective_id, id, id, .rfl⟩

protected theorem Map.IsIso.comp (h : f.IsIso) (k : f'.IsIso) : (f.comp f').IsIso :=
  ⟨h.hom.comp k.hom, h.leaf.comp k.leaf, h.base.comp k.base, fun m => k.isFn (h.isFn m), fun m => k.measurable (h.measurable m), h.mem_region.trans k.mem_region⟩

namespace IsCopy

theorem trans (h : IsCopy f g L L') (k : IsCopy f' g' L' L'') : IsCopy (f.comp f') (g' * g) L L'' where
  iso := h.iso.comp k.iso
  allSites := by rw [k.allSites, h.allSites, Set.image_image]; rfl
  window := by rw [k.window, h.window]; rfl
  cut m := (k.cut (f.measurable m)).trans (by rw [h.cut m, mul_smul])
  move _ _ := by rw [k.move, h.move, mul_smul]; rfl
  jets := by
    obtain ⟨e, c, j⟩ := h.jets
    obtain ⟨e', c', j'⟩ := k.jets
    exact ⟨fun i => (e' i).trans (e i), ⟨by simp [c'.sites, c.sites, Finset.image_image], by simp [c'.joins, c.joins, Chart.joins_move]⟩,
      fun 𝕜 θ o _ _ _ => (j' 𝕜 _ (o.comp (f.isFn.mono bot_le)) ..).trans (j 𝕜 θ o ..)⟩

theorem congr (h : IsCopy f g L L') (e : ∀ s ∈ L.allSites, g s = g' s) : IsCopy f g' L L' where
  iso := h.iso
  allSites := h.allSites.trans (Set.image_congr e)
  window := h.window
  cut m := (h.cut m).trans ((L.cut_on_allSites _).congr e)
  move _ _ := (h.move ..).trans ((L.on_move ..).congr e)
  jets := h.jets.imp fun _ => .imp_left fun c => ⟨c.sites.trans (Finset.image_congr fun s m => e s (.inr m)), fun _ _ _ _ _ => by
    have k (s) (m : s ∈ L.chart.sites) := e s (.inr m)
    simp only [c.joins, Chart.joins_move]; simp +contextual only [Chart.Joins, Set.EqOn, Finset.mem_coe, k]⟩

variable [IsFoliation P Γ H]

theorem copy (L : Label K P Γ H) (g) : IsCopy .id g L (L.copy g) :=
  ⟨.id, L.allSites_copy g, rfl, fun _ => rfl, fun _ _ => rfl, fun _ => .refl _, ⟨rfl, fun _ _ _ _ _ => .rfl⟩, fun _ _ _ _ _ _ => rfl⟩

theorem copy_inv (L : Label K P Γ H) (g) : IsCopy .id g⁻¹ (L.copy g) L :=
  ⟨.id, by simp, rfl, fun _ => (inv_smul_smul g _).symm, fun _ _ => (inv_smul_smul g _).symm, fun _ => .refl _,
    show L.chart.Renames ((L.chart.move g).move g⁻¹) fun _ => .refl _ from ⟨by simp [Finset.image_image], by simp [Chart.joins_move]⟩, fun _ _ _ _ _ _ => rfl⟩

theorem fixed (L : Label K P Γ H) (e : ∀ s ∈ L.allSites, g s = s) : IsCopy .id g L L := ((copy L 1).trans (copy_inv L 1)).congr fun s m => (e s m).symm

theorem refl (L : Label K P Γ H) : IsCopy .id 1 L L := fixed L fun _ _ => rfl

theorem copies (L : Label K P Γ H) (e : ∀ s ∈ L.allSites, g (p s) = q s) : IsCopy .id g (L.copy p) (L.copy q) :=
  ((copy_inv L p).trans (copy L q)).congr <| by rw [L.allSites_copy]; rintro _ ⟨s, m, rfl⟩; simp [e s m]

end IsCopy

end SteinbergRankThree.Bundles
