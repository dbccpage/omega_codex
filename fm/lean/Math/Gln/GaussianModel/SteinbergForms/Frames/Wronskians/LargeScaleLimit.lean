import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.InclusionCriterion
import Gln.GaussianModel.SteinbergForms.Variety.Limit
import Gln.GaussianModel.SteinbergRankThree.Labels.Approximate.Copies

noncomputable section
namespace SteinbergForms.Wronskian
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology SteinbergForms.Stars Variety
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P Q I ι : Type} [MulAction G P] [MulAction G Q] {K E : I → Lin} [∀ i, Tensor (K i)]
  [∀ i, Tensor (E i)] [∀ i, Complete (E i)] {𝒰 : Ultrafilter I} {S : Variety Ω G P} {v : S.Var} {F : ∀ i, Set (Frame (K i) G Q)} {s : I → Width}

variable (v F s 𝒰 E) in
structure Limit where
  incl (i) : SitedFieldEmbedding (K i) (E i)
  emb : SitedFieldEmbedding (FieldUltraproduct 𝒰 E) Ω
  pt : (I → Q) → P
  range_le : emb.range ≤ v.const
  dense : ∃ᶠ x in S.generic, x ∈ Set.range pt
  frame {T : ∀ i, _} {w : Width} {R ρ} : w.Pos → Set.Countable R → 0 < ρ → (∀ i, T i ∈ F i ∧ (T i).width = s i * w ∧ (T i).sites ⊆ R ∧ ρ ≤ rk (T i).space) →
    ∃ U ∈ v.frames, U.width = w ∧ U.sites = R ∧ ∀ x ψ, U.K (pt x) ψ = emb (ulim 𝒰 fun i => incl i ((T i).K (x i) (s i • ψ)))
  onto {U ψ} : U ∈ v.frames → (∀ i, ∀ T ∈ F i, T.width = s i * U.width → ∀ x, exc T.space (T.K x (s i • ψ)) = T.unit * (s i • ψ).area) →
    ∀ x, exc U.space (U.K (pt x) ψ) = U.unit * ψ.area

def Limit.of [∀ i, Complete (K i)] [∀ i, IsRich (E i)] {Z : I → Type} [∀ i, MulAction G (Z i)] {A : ∀ i, Variety (K i) G Q} {X : ∀ i, Variety (E i) G (Z i)}
    {S' : Variety (FieldUltraproduct 𝒰 E) G (∀ i, Z i)} (e : ∀ i, (A i).Ext (X i)) (j : S'.Ext S) (p : ∀ i, (s i).Pos)
    (copy : ∀ i, ∀ U ∈ (X i).frames, ∃ T ∈ (A i).frames, ((e i).frame T).IsCopy U) (all : S'.frames = limits 𝒰 s X) (c : j.emb.range ≤ v.const)
    (m : v.frames = j.frame '' S'.frames) (dense : ∃ᶠ x in S.generic, x ∈ j.pt '' Set.univ.pi fun i => .range (e i).pt) :
    Limit E 𝒰 v (A · |>.frames) s where
  incl i := (e i).emb
  emb := j.emb
  pt x := j.pt fun i => (e i).pt (x i)
  range_le := c
  dense := by rwa [← Set.range_piMap, ← Set.range_comp] at dense
  frame {T w R ρ} q c r h := by
    obtain ⟨U, l, w, z⟩ := Frame.exists_isLim 𝒰 q (fun i => ((e i).width_eq (h i).1).trans (h i).2.1) c (fun i => ((e i).sites_eq (h i).1).trans_subset (h i).2.2.1) r
      (.of_forall fun i => by simpa [(e i).space_eq (h i).1] using (h i).2.2.2)
    have u := all.ge ⟨_, fun i => (e i).mem (h i).1, l⟩
    exact ⟨_, m.ge ⟨U, u, rfl⟩, (j.width_eq u).trans w, (j.sites_eq u).trans z, fun x ψ => by simp only [j.K_eq u, l.K, fun i => (e i).K_eq (h i).1]⟩
  onto {U ψ} n h x := by
    obtain ⟨U, u, rfl⟩ := m.le n
    obtain ⟨T, t, l⟩ := all.le u
    have := l.hasLim_space; have := l.hasLim_K (fun i => (e i).pt (x i)) (s · • ψ)
    rw [j.K_eq u, j.space_eq u, j.unit_eq u, j.emb.excess_hom_eq, l.K, l.space]
    refine tendsto_nhds_unique (tendsto_exc_ultralimit ..) ((l.tendsto_unit.mul_const _).congr fun i => ?_)
    obtain ⟨V, a, c⟩ := copy i _ (t i)
    have k := c.excess_kernel_eq_of_isCopy ((e i).pt (x i)) (s i • ψ)
    rwa [(e i).K_eq a, (e i).space_eq a, (e i).unit_eq a, (e i).emb.excess_hom_eq, h i V a (by rw [j.width_eq u, ← l.width, ← (e i).width_eq a, c.width]),
      mul_div_cancel_left₀ _ V.unit_pos.ne', div_eq_iff (T i).unit_pos.ne', Cell.area_scale (p i), mul_comm, ← mul_assoc, eq_comm] at k

namespace Limit
variable (L : Limit E 𝒰 v F s)

def IsLargeScaleLimit [Finite ι] (X : ∀ i, (K i).Sub ι) (Y : Ω.Sub ι) : Prop := ∃ _ : HasLim fun i => L.incl i (X i), L.emb (ulim 𝒰 fun i => L.incl i (X i)) = Y

structure IsFrame (T : ∀ i, Frame (K i) G Q) (U : Frame Ω G P) : Prop where
  mem : U ∈ v.frames
  width (i) : (T i).width = s i * U.width
  sites (i) : (T i).sites ⊆ U.sites
  K (x : I → Q) (ψ) : L.IsLargeScaleLimit (fun i => (T i).K (x i) (s i • ψ)) (U.K (L.pt x) ψ)

theorem exists_is [Finite ι] {X : ∀ i, (K i).Sub ι} {R} (c : Set.Countable R) (o : ∀ i, On R (X i)) : ∃ Y, L.IsLargeScaleLimit X Y ∧ On R Y :=
  have h := HasLim.of_on c fun i => (L.incl i).on (o i)
  ⟨_, ⟨h, rfl⟩, L.emb.on (on_ultralimit (.of_forall fun i => (L.incl i).on (o i)))⟩

theorem exists_map {f : ∀ i, (K i).Map Unit Unit} {R} (c : Set.Countable R) (o : ∀ i, On R (f i).graph) : ∃ g : Ω.Map Unit Unit, L.IsLargeScaleLimit (f · |>.graph) g.graph := by
  have h := HasLim.of_on c fun i => (L.incl i).on (o i)
  have : HasLim fun i => ((L.incl i).onMap (f i)).graph := by simpa only [Hom.map_graph] using h
  refine ⟨L.emb.onMap (ultralimitMap 𝒰 fun i => (L.incl i).onMap (f i)), h, ?_⟩
  simp only [Hom.map_graph]; rw [ultralimit_graph, Hom.map_graph]

theorem exists_frame {T : ∀ i, _} {w : Width} {R ρ} (p : w.Pos) (c : Set.Countable R) (r : 0 < ρ)
    (h : ∀ i, T i ∈ F i ∧ (T i).width = s i * w ∧ (T i).sites ⊆ R ∧ ρ ≤ rk (T i).space) : ∃ U, L.IsFrame T U ∧ U.width = w ∧ U.sites = R := by
  obtain ⟨U, m, rfl, rfl, k⟩ := L.frame p c r h
  exact ⟨U, ⟨m, (h · |>.2.1), (h · |>.2.2.1), fun x ψ => ⟨.of_on c fun i => (L.incl i).on (On.mono ((T i).on_K ..) (h i).2.2.1), (k x ψ).symm⟩⟩, rfl, rfl⟩

variable {L}
namespace IsLargeScaleLimit
variable [Finite ι] {X X' : ∀ i, (K i).Sub ι} {Y Y' : Ω.Sub ι}

theorem const (h : L.IsLargeScaleLimit X Y) : v.const Y := L.range_le ⟨_, trivial, h.2⟩
theorem inf : L.IsLargeScaleLimit X Y → L.IsLargeScaleLimit X' Y' → L.IsLargeScaleLimit (fun i => X i ⊓ X' i) (Y ⊓ Y') := by
  rintro ⟨_, rfl⟩ ⟨_, rfl⟩; simp only [IsLargeScaleLimit, Hom.map_inf]; exact ⟨inferInstance, by rw [ultralimit_inf, Hom.map_inf]⟩
theorem sup : L.IsLargeScaleLimit X Y → L.IsLargeScaleLimit X' Y' → L.IsLargeScaleLimit (fun i => X i ⊔ X' i) (Y ⊔ Y') := by
  rintro ⟨_, rfl⟩ ⟨_, rfl⟩; simp only [IsLargeScaleLimit, Hom.map_sup]; exact ⟨inferInstance, by rw [ultralimit_sup, Hom.map_sup]⟩
theorem copy (g) : L.IsLargeScaleLimit X Y → L.IsLargeScaleLimit (fun i => perm g (X i)) (perm g Y) := by
  rintro ⟨_, rfl⟩; simp only [IsLargeScaleLimit, fun i => (L.incl i).map_perm g (X i)]; exact ⟨HasLim.perm g, by rw [ultralimit_perm, L.emb.map_perm]⟩
theorem image {f : ∀ i, (K i).Map ι ι} {g : Ω.Map ι ι} : L.IsLargeScaleLimit (f · |>.graph) g.graph → L.IsLargeScaleLimit X Y → L.IsLargeScaleLimit (fun i => (f i).image (X i)) (g.image Y) := by
  rintro ⟨_, e⟩ ⟨_, rfl⟩; simp only [IsLargeScaleLimit, Lin.Map.image, Hom.map_relImage]; exact ⟨inferInstance, by rw [ultralimit_relImage, Hom.map_relImage, e]⟩

theorem tendsto : L.IsLargeScaleLimit X Y → Tendsto (fun i => rk (X i)) 𝒰 (𝓝 (rk Y)) := by
  rintro ⟨_, rfl⟩; simpa using tendsto_rk_ultralimit 𝒰 fun i => L.incl i (X i)

theorem exc (a : L.IsLargeScaleLimit X Y) (b : L.IsLargeScaleLimit X' Y') : Tendsto (fun i => exc (X i) (X' i)) 𝒰 (𝓝 (exc Y Y')) := by
  simpa only [excess_eq_rank_sub_rank_inf₂] using a.tendsto.sub (a.inf b).tendsto

theorem le (a : L.IsLargeScaleLimit X Y) (b : L.IsLargeScaleLimit X' Y') (l : ∀ i, X i ≤ X' i) : Y ≤ Y' :=
  excess_eq_zero₂.1 (tendsto_nhds_unique (a.exc b) (tendsto_const_nhds.congr fun i => (excess_eq_zero₂.2 (l i)).symm))

end IsLargeScaleLimit

namespace IsFrame
variable {T : ∀ i, Frame (K i) G Q} {U : Frame Ω G P} (h : L.IsFrame T U)
include h

theorem space : L.IsLargeScaleLimit (T · |>.space) U.space := let ⟨_, x, _⟩ := L.dense.exists; by simpa only [Cell.scale_zero, Frame.K_zero] using h.K x 0

theorem move (g) : L.IsFrame (T · |>.move g) (U.move g) := ⟨v.move_mem h.mem g, h.width, fun i => Set.image_mono (h.sites i), fun x ψ => (h.K x ψ).copy g⟩

theorem unit (ψ : Cell G) : Tendsto (fun i => (T i).unit * (s i • ψ).area) 𝒰 (𝓝 (U.unit * ψ.area)) := by
  have := G.vol_pos U.width_pos
  have p (i) : (s i).Pos := fun j => (mul_pos_iff_of_pos_right (U.width_pos j)).1 ((h.width i ▸ (T i).width_pos) j)
  convert h.space.tendsto.mul_const (ψ.area / G.vol U.width) using 2 <;> simp only [Frame.rk_space, h.width, G.vol_mul, Cell.area_scale (p _)] <;> field_simp

end IsFrame

variable [Fintype ι] {T : ∀ i, ι → Frame (K i) G Q} {U : ι → Frame Ω G P} (h : ∀ a, L.IsFrame (T · a) (U a))
include h

theorem is_spaces : L.IsLargeScaleLimit (fun i => spaces (T i)) (spaces U) := by
  choose _ e using fun a => (h a).space
  simp only [IsLargeScaleLimit, spaces, Hom.map_finsetInf]; exact ⟨HasLim.finsetInf _, by rw [ultralimit_finsetInf]; simp only [Hom.map_finsetInf, e]⟩

theorem is_kernels (A x) : L.IsLargeScaleLimit (fun i => kernels (T i) (s i • A ·) (x i)) (kernels U A (L.pt x)) := by
  choose _ e using fun a => (h a).K x (A a)
  simp only [IsLargeScaleLimit, kernels, Hom.map_finsetSup]; exact ⟨HasLim.finsetSup _, by rw [ultralimit_finsetSup]; simp only [Hom.map_finsetSup, e]⟩

theorem tendsto_jets (A : ι → Cell G) : Tendsto (fun i => jets (T i) (s i • A ·)) 𝒰 (𝓝 (jets U A)) := tendsto_finsetProd _ fun a _ => (h a).unit _

theorem spread [∀ i, Complete (K i)] {V W α ε R} {A : ι → Cell G} {N B : ∀ i, (K i).Sub Unit} {f : ∀ i, (K i).Map Unit Unit} (w : L.IsFrame V W) (c : Set.Countable R) (d : Disjoint W.sites R)
    (o : ∀ i, On R (N i) ∧ On R (B i)) (k : ∀ i, Spread (V i) (T i) (s i • α) (s i • A ·) .univ ε (N i) (B i) (f i)) :
    ∃ N B f, Spread W U α A (.range L.pt) ε N B f ∧ v.const N ∧ v.const B ∧ v.const f.graph := by
  obtain ⟨⟨N', n, offN⟩, B', b, offB⟩ := And.intro (L.exists_is c (o · |>.1)) (L.exists_is c (o · |>.2))
  have C := (c.union W.countable).union (Set.countable_iUnion fun a => (U a).countable)
  obtain ⟨u, inj, new⟩ := Site.exists_new ℕ C
  choose Z z onZ using fun i => exists_on (f i).graph
  choose g fix into using fun i => SteinbergRankThree.Near.exists_perm_into (T := .range u) C (z i) (Set.infinite_of_injective_forall_mem inj fun n => ⟨⟨n, rfl⟩, new n⟩)
  obtain ⟨f', l⟩ := L.exists_map (f := fun i => (perm (g i)).onMap (f i)) (C.union (Set.countable_range u)) fun i => by
    rw [← Hom.map_graph]; exact On.mono (On.image (onZ i) _) (into i)
  have src (i x ψ) : On (R ∪ W.sites) ((V i).K x ψ) := On.inr (On.mono ((V i).on_K ..) (w.sites i))
  have top (i) : On (R ∪ W.sites) ((V i).space ⊓ N i) := Class.inf _ (On.inr (On.mono (V i).on_space (w.sites i))) (On.inl (o i).1)
  have sub (i a) := ((h a).sites i).trans (Set.subset_iUnion (U · |>.sites) a)
  have ker (i x) : On (⋃ a, (U a).sites) (kernels (T i) (s i • A ·) x) := Class.finsetSup _ fun a _ => On.mono ((T i a).on_K ..) (sub i a)
  have e {i X Y} (x : On (R ∪ W.sites) X) (y : On (⋃ a, (U a).sites) Y) : exc (((perm (g i)).onMap (f i)).image X) Y = exc ((f i).image X) Y := by
    rw [← (perm (g i)).excess_hom_eq ((f i).image X), Hom.map_image, On.fixed (On.inl x) (fix i), On.fixed (On.inr y) (fix i)]
  choose y _ onto using (k · |>.onto)
  refine ⟨N', B', f', ⟨On.compl offN d, On.compl offB d, le_of_tendsto_of_tendsto' ((w.unit α).mul (n.exc b)) (tendsto_jets h A) (k · |>.rank),
    (l.image (w.space.inf n)).le (is_spaces h) fun i => ?_, ?_, _, ⟨y, rfl⟩, le_of_tendsto_of_tendsto' ((tendsto_jets h A).const_mul _)
      ((l.image (w.space.inf n)).exc (is_kernels h A y)) fun i => (onto i).trans (e (top i) (ker ..)).ge⟩, n.const, b.const, l.const⟩
  · exact excess_eq_zero₂.1 ((e (top i) (Class.finsetInf _ fun a _ => On.mono (T i a).on_space (sub i a))).trans (excess_eq_zero₂.2 (k i).space))
  rintro _ ⟨x, rfl⟩
  exact (l.image ((w.space.inf n).inf ((w.K x α).sup b))).le (is_kernels h A x) fun i => excess_eq_zero₂.1
    ((e (Class.inf _ (top i) (Class.sup _ (src ..) (On.inl (o i).2))) (ker ..)).trans (excess_eq_zero₂.2 ((k i).kernel trivial)))

end Limit

end SteinbergForms.Wronskian
