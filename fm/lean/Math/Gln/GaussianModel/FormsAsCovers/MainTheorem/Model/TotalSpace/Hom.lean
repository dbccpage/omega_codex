import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.EnoughCharts

noncomputable section
namespace FormsAsCovers.Summit.Source
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Powers
open Grand.Volume (single)
open Grand.Variety (late ev od)
open FormsAsCovers.Cover.Model (image isFree_iff)
open scoped Pointwise Grand.Volume

variable {d d' : ℕ} {W : Source d} {W' : Source d'} {δ η : ℝ}

theorem ThinFor.mono {𝓣 t} (h : W.ThinFor 𝓣 δ t) (l : δ ≤ η) : W.ThinFor 𝓣 η t := ⟨h.1, h.2.mono fun _ => .mono l⟩

namespace Piece
variable (A : W.Piece)

theorem exists_countable_eventually_shaped : ∃ S : Set (Set W.Term), S.Countable ∧ ∀ δ > 0, ∀ᶠ i in late, Shaped W.x (fun t => t ∈ S ∧ W.Thin δ t ∧ ∀ p ∈ t, p.1 ∈ A.V) (A.chart.base i) := by
  choose g h using fun m : ℕ => skolem.1 (A.shaped (1 / (m + 1)) (by positivity))
  choose t h using fun m => skolem.1 (h m)
  refine ⟨.range t.uncurry, Set.countable_range _, fun δ p => ?_⟩
  obtain ⟨m, l⟩ := exists_nat_one_div_lt p
  exact (h m).mono fun i ⟨⟨a, b⟩, c⟩ => ⟨_, t m i, ⟨⟨(m, i), rfl⟩, a.mono l.le, b⟩, c⟩

def own : Set (Set W.Term) := A.exists_countable_eventually_shaped.choose

theorem countable_auxSet : A.own.Countable := A.exists_countable_eventually_shaped.choose_spec.1

theorem tendsto_base {B : W'.Piece} {f : W.Term → W'.Term} (i : W.F →ₒ W'.F) (e : ∀ p, i (term W.x p) = term W'.x (f p)) (le : ∀ p, p.1 ∈ A.V → (f p).1 ∈ B.V)
    (thin : ∀ δ > 0, ∃ η > 0, ∀ t, W.Thin η t → W'.Thin δ (f '' t)) (h : B.Narrows ((f '' ·) '' A.own)) :
    Tendsto (i '' A.chart.base ·) late (B.chart.variety.sections 0) := fun U u => by
  obtain ⟨δ, p, h⟩ := h.sections (B.chart.variety.eventually_span u)
  obtain ⟨η, q, thin⟩ := thin δ p
  refine (A.exists_countable_eventually_shaped.choose_spec.2 η q).mono fun n ⟨g, t, ⟨m, a, b⟩, sub⟩ =>
    h _ ⟨t, m, rfl⟩ (Set.forall_mem_image.2 fun p m => le p (b p m)) (thin t a) g _ ((A.chart.finite_base n).image _) ?_
  rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩
  obtain ⟨p, m, k⟩ := sub ⟨s, m, rfl⟩
  exact Submodule.subset_span ⟨_, ⟨p, m, rfl⟩, (e p).symm.trans ((congrArg i k).trans (map_smul ..))⟩

theorem fg : A.V.FG := Module.Finite.iff_fg.1 A.chart.finite

end Piece

namespace Hom
variable (f : W.Hom W')

theorem exists_change : ∃ c : Change W.K W.F W'.K W'.F, Function.Surjective c.j ∧
    (∀ a, c.hom (Variety.emb (Op W.Ω) _ a) = Variety.emb (Op W'.Ω) _ (OpHom.ofFEmb f.emb a)) ∧ ∀ ψ, c.hom (W.x ψ) = W'.x (f.exp ψ) := by
  obtain ⟨i, old, unit⟩ := W.scalars.lift (j := (Variety.emb (Op W'.Ω) W'.F).comp (.ofFEmb f.emb)) (y := W'.x.compAddMonoidHom f.exp) (W'.scalars.scalar · <| f.exp ·)
    fun ι _ e a z c d => QuaternionForms.Mx.rk_map (φ := OpHom.ofFEmb f.emb) (OpHom.rank_map _) c ▸ isFree_iff.1 W'.scalars.adjoins.free (f.injective.comp a) z (c.map _) d
  obtain ⟨j, e⟩ := Laurent.Generates.exists_factor (generates_of_dense denseRange_id) ((OpHom.ofFEmb f.emb).comp (Variety.emb W.K (Op W.Ω))) (Variety.emb W'.K (Op W'.Ω))
    fun a => (Volume.const_iff W'.k).1 ((f.const _).2 ⟨_, (Volume.const_iff W.k).2 ⟨a, rfl⟩, (graph_ofFEmb ..).symm⟩)
  replace e (a) : Variety.emb W'.K (Op W'.Ω) (j a) = OpHom.ofFEmb f.emb (Variety.emb W.K (Op W.Ω) a) := DFunLike.congr_fun e a
  have onto : Function.Surjective j := fun b => by
    obtain ⟨C, m, k⟩ := (f.const _).1 ((Volume.const_iff W'.k).2 ⟨b, rfl⟩)
    obtain ⟨x, rfl⟩ : ∃ x : Op W.Ω, x.graph = C := ((range_graph_iff f.emb).1 ⟨C, trivial, k⟩).imp fun _ e => f.emb.isometry.injective (by rw [k, ← e, graph_ofFEmb])
    obtain ⟨a, rfl⟩ := (Volume.const_iff W.k).1 m
    exact ⟨a, OpHom.injective _ ((e a).trans (Op.graph_inj.1 ((graph_ofFEmb ..).trans k)))⟩
  exact ⟨.ofOnto j i (fun a => by rw [← W.scalars.adjoins.tower, old, OpHom.comp_apply, ← e, W'.scalars.adjoins.tower]) onto, onto, old, unit⟩

def change : Change W.K W.F W'.K W'.F := f.exists_change.choose

theorem onto : Function.Surjective f.change.j := f.exists_change.choose_spec.1

@[simp] theorem change_emb (a) : f.change.hom (Variety.emb (Op W.Ω) _ a) = Variety.emb (Op W'.Ω) _ (OpHom.ofFEmb f.emb a) := f.exists_change.choose_spec.2.1 a

@[simp] theorem change_x (ψ) : f.change.hom (W.x ψ) = W'.x (f.exp ψ) := f.exists_change.choose_spec.2.2 ψ

abbrev term : W.Term → W'.Term := Prod.map f.exp (OpHom.ofFEmb f.emb)

theorem exists_thin (pos : 0 < δ) : ∃ η > 0, ∀ t, W.Thin η t → W'.Thin δ (f.term '' t) := by
  refine (W.𝓢.exists_tiny (f.small.eventually (Vol.eventually_sub (W'.𝓢.eventually_tiny (W'.𝓚.isRow W'.R) pos)))).imp fun η => .imp_right
    fun h t ⟨fin, tiny⟩ => ⟨fin.image _, ?_⟩
  lift t to Finset W.Term using fin
  let a (p : W.Term) := (single fun n => ev (W'.𝓚.units (.id _) (f.exp p.1) n)) * single fun _ : ℕ => od (OpHom.ofFEmb f.emb p.2)
  refine Eventually.mono (h (1 ⊔ fun n => t.image fun p => ev (W.𝓚.units (.id _) p.1 n) * od p.2) le_sup_left (tiny.mono fun n ⟨X, A, r, o, s, t⟩ =>
    ⟨X, A, r, o, Finset.coe_subset.2 (Finset.union_subset (Finset.one_subset.2 o) (mod_cast s)), t⟩) (1 ⊔ t.sup a) le_sup_left
      (.sup (.of_le fun n => Finset.one_subset.2 (Finset.mem_image.2 ⟨1, by simp, map_one _⟩)) (.finsetSup fun p m => ?_))) fun n x => x.subset ?_
  · have apart (b : ℕ → Op W'.Ω) (c : Op W'.Ω) : Volume.Apt (single (ev <| b ·)) (single fun _ => od c) := ⟨fun n => sep_single.2 (Variety.evenEmbedding_apart_oddEmbedding ..)⟩
    refine ((W'.monos.sub (Variety.mono_move (W'.𝓚.mono_units W'.𝓢 (.id _) (f.exp p.1)) TestsBoundedBy.even)
      (Variety.mono_move (f.mono (W.𝓚.mono_units W.𝓢 (.id _) p.1)) TestsBoundedBy.even)).mul_right (apart ..) (apart ..)).trans (.of_le fun n => ?_)
    exact (Finset.singleton_mul_singleton ..).trans_subset (Finset.singleton_subset_iff.2 (Finset.mem_image.2
      ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ m), show _ = ev (OpHom.ofFEmb f.emb _) * _ by simp⟩))
  rintro _ ⟨_, ⟨p, m, rfl⟩, rfl⟩
  exact Finset.mem_union_right _ (Finset.le_sup (f := a) m n (Finset.mul_mem_mul (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)))

structure Maps (A : W.Piece) (B : W'.Piece) : Prop where
  mem {ψ} : ψ ∈ A.V → f.exp ψ ∈ B.V
  base : Tendsto (f.change.hom '' A.chart.base ·) late (B.chart.variety.sections 0)

variable {f} {A : W.Piece} {B : W'.Piece}

def Maps.exp (h : f.Maps A B) : A.V →+ B.V := (f.exp.comp A.V.subtype.toAddMonoidHom).codRestrict _ (h.mem ·.2)

theorem Maps.chart (h : f.Maps A B) : A.chart.Maps B.chart f.change.hom h.exp := ⟨fun ψ => by rw [A.x, B.x, change_x]; rfl, h.base⟩

variable (f A) in
theorem exists_maps : ∃ (s : Finset W'.E) (S : _), Set.Countable S ∧ ∀ B : W'.Piece, (∀ ψ ∈ s, ψ ∈ B.V) → B.Narrows S → f.Maps A B := by
  obtain ⟨s, e⟩ := A.fg.map f.exp.toRatLinearMap
  refine ⟨s, (f.term '' ·) '' A.own, A.countable_auxSet.image _, fun B l h => ?_⟩
  have mem {ψ} (m : ψ ∈ A.V) : f.exp ψ ∈ B.V := Submodule.span_le.2 l (e.ge ⟨ψ, m, rfl⟩)
  exact ⟨mem, A.tendsto_base _ (by simp [Powers.term]) (fun _ => mem) (fun _ => f.exists_thin) h⟩

end Hom
end FormsAsCovers.Summit.Source
