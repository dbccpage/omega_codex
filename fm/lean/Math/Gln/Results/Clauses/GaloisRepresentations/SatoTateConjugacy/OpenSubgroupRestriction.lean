import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTateUniqueness.Main

set_option autoImplicit false

noncomputable section

open Topology Function
open GeneralLinearForms.Unique (Cpt componentMapKernel pre Over OneSidedClosedCorrespondence Strong IsCharacterOn₂ IsUnitaryRepCharacter incl)
open Subgroup (connectedComponentOfOne)

namespace MainClauses.ArithmeticGeometry.Name

namespace Whole
variable {G G' Γ₀ Γ₁ : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
  [Group Γ₀] [TopologicalSpace Γ₀] [Group Γ₁] [TopologicalSpace Γ₁]

def same {P : Subgroup G} (A : Subgroup P) (B : Subgroup G) (l : B ≤ P) (h : ∀ x : P, x ∈ A ↔ x.1 ∈ B) : A ≃ₜ* B where
  toFun x := ⟨x.1.1, (h _).1 x.2⟩
  invFun y := ⟨⟨y.1, l y.2⟩, (h _).2 y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem preconnected {P : Subgroup G} {B : Set G} (l : B ⊆ P) (c : IsPreconnected B) : IsPreconnected ((Subtype.val : P → G) ⁻¹' B) :=
  IsInducing.subtypeVal.isPreconnected_image.1 ((Set.image_preimage_eq_of_subset (f := (Subtype.val : P → G)) fun x m => ⟨⟨x, l m⟩, rfl⟩).symm ▸ c)

theorem torus [IsTopologicalGroup G] {P : Subgroup G} (o : IsOpen (P : Set G)) (ε : P) (t : Torus P ε.val) : Torus (⊤ : Subgroup P) ε := by
  have l : connectedComponentOfOne G ≤ P := IsClopen.connectedComponent_subset ⟨P.isClosed_of_isOpen o, o⟩ P.one_mem
  have h (x : P) : x ∈ connectedComponentOfOne P ↔ x.1 ∈ connectedComponentOfOne G :=
    ⟨fun m => continuous_subtype_val.image_connectedComponent_subset (1 : P) ⟨x, m, rfl⟩,
      fun m => (preconnected l isPreconnected_connectedComponent).subset_connectedComponent (x := (1 : P)) mem_connectedComponent m⟩
  obtain ⟨m, c, s2, W, s, a, θ, le, oW, nW, fr, hθ, ba⟩ := t
  refine ⟨(h _).2 m, fun g _ => Subtype.ext (c g g.2), Subtype.ext s2, W.subgroupOf P, s, a.comp (Subgroup.subtype ⊤), fun i x => θ i x.1, le_top,
    oW.preimage continuous_subtype_val, fun g _ w k => nW g g.2 w k, fun g i => fr g.1 i, fun i => ⟨(hθ i).1.comp continuous_subtype_val.continuousOn fun _ k => k, (hθ i).2.1,
      fun w k => ⟨fun w' k' => ((hθ i).2.2 w k).1 w' k', fun g => ((hθ i).2.2 w k).2 g.1⟩⟩, fun χ k => ?_⟩
  let e := same _ _ l h
  obtain ⟨n, hn, un⟩ := ba (χ.comp (e.symm : _ →ₜ* _)) fun x q => k _ (Subtype.ext q)
  exact ⟨n, fun x => hn (e x), fun n' hn' => un n' fun x => hn' (e.symm x)⟩

variable {ι : Γ₁ →ₜ* Γ₀}

theorem lift (γ : G →ₜ* Γ₀) (i : IsEmbedding ι) : ∃ δ : pre γ ι.toMonoidHom.range →ₜ* Γ₁, ∀ x, ι (δ x) = γ x := by
  choose f hf using fun x : pre γ ι.toMonoidHom.range => show ∃ s, ι s = γ x from x.2
  exact ⟨⟨.mk' f fun x y => i.injective (by rw [map_mul, hf, hf, hf, ← map_mul]; rfl),
    i.continuous_iff.2 ((γ.continuous.comp continuous_subtype_val).congr fun x => (hf x).symm)⟩, hf⟩

variable {γ : G →ₜ* Γ₀} {γ' : G' →ₜ* Γ₀} {δ : pre γ ι.toMonoidHom.range →ₜ* Γ₁} {δ' : pre γ' ι.toMonoidHom.range →ₜ* Γ₁} {S : G → G' → Prop}

theorem kr_le_pre_range : componentMapKernel γ ≤ pre γ ι.toMonoidHom.range := fun _ m => ⟨1, (map_one _).trans (Eq.symm m)⟩
theorem mem_kr_iff (i : Injective ι) (h : ∀ x, ι (δ x) = γ x) (x) : x ∈ componentMapKernel δ ↔ x.1 ∈ componentMapKernel γ := by
  show δ x = 1 ↔ γ x = 1
  rw [← h, map_eq_one_iff _ i]

theorem isOver (i : Injective ι) (h : ∀ x, ι (δ x) = γ x) (v : Over γ) : Over δ := by
  refine ⟨fun s => ?_, ⟨1, one_mem _⟩, ?_⟩
  · obtain ⟨g, e⟩ := v.1 (ι s)
    exact ⟨⟨g, s, e.symm⟩, i ((h _).trans e)⟩
  · rw [show (componentMapKernel δ : Set (pre γ ι.toMonoidHom.range)) = Subtype.val ⁻¹' (componentMapKernel γ : Set G) from Set.ext (mem_kr_iff i h)]
    exact preconnected kr_le_pre_range v.2.2

theorem mem_pre (i : Injective ι) (h : ∀ x, ι (δ x) = γ x) (V : Subgroup Γ₁) (x) : x ∈ pre δ V ↔ x.1 ∈ pre γ (V.map ι.toMonoidHom) := by
  show δ x ∈ V ↔ γ x ∈ V.map ι.toMonoidHom
  rw [← h]
  exact (Subgroup.mem_map_iff_mem (f := ι.toMonoidHom) i).symm
theorem pre_le (V : Subgroup Γ₁) : pre γ (V.map ι.toMonoidHom) ≤ pre γ ι.toMonoidHom.range := Subgroup.comap_mono (Subgroup.map_le_range _ _)

theorem side (i : IsOpenEmbedding ι) (h : ∀ x, ι (δ x) = γ x) (h' : ∀ x, ι (δ' x) = γ' x) (s : OneSidedClosedCorrespondence γ γ' S) : OneSidedClosedCorrespondence δ δ' fun x x' => S x.1 x'.1 where
  closed := s.closed.preimage (continuous_subtype_val.prodMap continuous_subtype_val)
  same x x' r := i.injective (by rw [h, h', s.same _ _ r])
  total x := by
    obtain ⟨g', r⟩ := s.total x.1
    exact ⟨⟨g', δ x, (h x).trans (s.same _ _ r)⟩, r⟩
  conj x x' y y' r e := s.conj _ _ y.1 y'.1 r (by rw [← h, ← h', e])
  pow x x' k r := s.pow _ _ k r
  twin V o f c := by
    classical
    have c₀ : IsCharacterOn₂ (pre γ (V.map ι.toMonoidHom)) fun g => if m : g ∈ pre γ ι.toMonoidHom.range then f ⟨g, m⟩ else 0 := by
      let e := same _ _ (pre_le V) (mem_pre i.injective h V)
      have := IsUnitaryRepCharacter.comp c ⟨e.symm.toMonoidHom, e.symm.continuous⟩
      unfold IsCharacterOn₂
      convert this using 1
      exact funext fun x => dite_eq_left (pre_le V x.2)
    obtain ⟨f', c', e⟩ := s.twin _ (i.isOpenMap _ o) _ c₀
    let e' := same _ _ (pre_le V) (mem_pre i.injective h' V)
    exact ⟨fun x => f' x.1, IsUnitaryRepCharacter.comp c' ⟨e'.toMonoidHom, e'.continuous⟩,
      fun x x' r m => (dite_eq_left x.2).symm.trans (e x.1 x'.1 r ((mem_pre i.injective h V x).1 m))⟩

theorem aligned (i : Injective ι) (h : ∀ x, ι (δ x) = γ x) (h' : ∀ x, ι (δ' x) = γ' x) (s : OneSidedClosedCorrespondence γ γ' S) {Φ} (a : GeneralLinearForms.Unique.Aligned γ γ' S Φ) :
    GeneralLinearForms.Unique.Aligned δ δ' (fun x x' => S x.1 x'.1) (Φ.comap ((Subgroup.subtype _).prodMap (Subgroup.subtype _))) := by
  obtain ⟨⟨n, φ, hφ⟩, b⟩ := a
  let e := same _ _ kr_le_pre_range (mem_kr_iff i h)
  let e' := same _ _ kr_le_pre_range (mem_kr_iff i h')
  refine ⟨⟨fun p m => n _ m, (e.trans φ).trans e'.symm, fun p => (hφ (p.1.1, p.2.1)).trans ⟨fun ⟨x, q⟩ => ⟨e.symm x, ?_⟩, fun ⟨x, q⟩ => ⟨e x, ?_⟩⟩⟩, fun g => ?_⟩
  · exact Prod.ext (Subtype.ext (congrArg Prod.fst q)) (Subtype.ext (congrArg Prod.snd q))
  · rw [q]; rfl
  · obtain ⟨C, l, k, g', m⟩ := b g.1
    exact ⟨C.comap _, Subgroup.comap_mono l, fun p m => k _ m, ⟨g', δ g, (h g).trans (s.same _ _ (k _ m))⟩, m⟩
end Whole

open Whole in
theorem s_whole (abel : St_abel) (cover : St_cover) (cond : St_cond) : CompactGroupConjugacyCases := by
  intro G G' Γ₀ Γ₁ _ γ γ' S Φ ι ε η n Γ j ρ' st al i o hi t neg onto rig tw
  have em : IsOpenEmbedding ι := ⟨(ι.continuous.isClosedEmbedding i).isEmbedding, o⟩
  have : TotallyDisconnectedSpace Γ₁ := ⟨isTotallyDisconnected_of_image ι.continuous.continuousOn i (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  obtain ⟨δ, h⟩ := lift γ em.isEmbedding
  obtain ⟨δ', h'⟩ := lift γ' em.isEmbedding
  have oP : IsOpen (pre γ ι.toMonoidHom.range : Set G) := o.preimage γ.continuous
  have oP' : IsOpen (pre γ' ι.toMonoidHom.range : Set G') := o.preimage γ'.continuous
  let P := G.sub _ (Subgroup.isClosed_of_isOpen _ oP)
  let P' := G'.sub _ (Subgroup.isClosed_of_isOpen _ oP')
  have st₁ : Strong δ δ' fun x x' => S x.1 x'.1 := ⟨isOver i h st.1, isOver i h' st.2.1, side em h h' st.2.2.1, side em h' h st.2.2.2⟩
  have al₁ := aligned i h h' st.2.2.1 al
  have t₁ := torus oP ε t
  obtain ⟨Q, u⟩ := abel P P' Γ₁ δ δ' _ st₁ _ al₁ ε η t₁ neg
  have := u.1
  obtain ⟨X, gd, le⟩ := cover P Γ₁ δ ε η n _ st₁.1 hi t₁ neg (cond P n Γ (j.comp (incl _)) (fun y => let ⟨g, m, e⟩ := onto y; ⟨⟨g, m⟩, e⟩) rig)
  obtain ⟨Q', u'⟩ := GeneralLinearForms.Unique.t_cut P P' Γ₁ δ δ' _ st₁ _ al₁ Q _ X u gd
  obtain ⟨B, r, f⟩ := GeneralLinearForms.Unique.Image.s_conj GeneralLinearForms.Unique.t_char P P' Γ₁ δ δ' _ st₁ _ Q' _ n _ (ρ'.comp (incl _)) al₁ u' le fun x x' r => tw x.1 x'.1 r
  refine ⟨B, fun g m => let ⟨g', a, b⟩ := f ⟨g, m⟩; ⟨g'.1, a, b⟩, fun g' m => ?_⟩
  obtain ⟨g, e⟩ := r.ge ⟨⟨g', m⟩, rfl⟩
  exact ⟨g.1, (h g).symm.trans ((congrArg ι (congrArg Prod.fst e)).trans (h' _)), congrArg Prod.snd e⟩

end MainClauses.ArithmeticGeometry.Name
