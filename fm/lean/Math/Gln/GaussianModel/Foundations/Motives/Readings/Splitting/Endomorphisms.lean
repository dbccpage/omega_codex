import Gln.GaussianModel.Foundations.Motives.FlagAutomorphisms
import Gln.GaussianModel.Foundations.Limit.Extensions
import Gln.GaussianModel.Foundations.Slopes.Morphism
import Gln.GaussianModel.Foundations.ChargedBits.Covariances
import Gln.GaussianModel.Foundations.Sites.Independence

noncomputable section
namespace GaussianFoundations.Motives.Split
open Filter Topology Lin.Sub Lin.Map

abbrev End (L : Lin) := L.Map Unit Unit

variable {L L' : Lin} {ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν]

abbrev Size [Ranked L] [Degrees L] (a : End L) (D : L.Div) : Prop := a.Mor (fun _ => 0) fun _ => D

theorem size_iff [Ranked L] [Degrees L] {a : End L} {D} : Size a D ↔ Bdl a.graph ∧ 0 ≤ deg (Sum.elim (fun _ => 0) fun _ => D) a.graph := by
  rw [Size, mor_iff, deg_top]; simp

theorem size_zero [Ranked L] [Degrees L] {a : End L} : Size a 0 ↔ Neutral.HasMap a := mor_zero_iff

section
variable [World L] [World L'] {a b : End L} {H : Type} [Group H] {D : L.Div}

theorem commute_of_indep (h : Indep a.graph b.graph) : Commute a b := Lin.Map.ext fun x => by
  obtain ⟨y, k, e⟩ := mem_map.1 ((map_tens h .fst).le (show (fun p => Sum.elim x (b x) p.2) ∈ _ from mem_tens.2 ⟨by simp, fun _ => mem_graph.2 rfl⟩))
  have e i : (fun u => y (.inl u, i)) = fun _ => Sum.elim x (b x) i := funext fun u => by simpa using congrFun e (u, i)
  have f i := mem_graph.1 ((mem_tens.1 k).1 i)
  simp only [e] at f
  exact (f (.inr ())).trans ((mem_graph.1 ((mem_tens.1 k).2 (.inr ()))).symm.trans (congrArg b (f (.inl ())).symm))

theorem on_move (e : Site ↪ Site) (X : L.Sub ι) : On (Set.range e) (TestsBoundedBy.move e X) := by
  obtain ⟨S, c, o⟩ := exists_on X
  obtain ⟨g, h⟩ := Site.exists_extend c e.injective.injOn
  exact TestsBoundedBy.move_eq o h ▸ On.mono (On.image o g) (Set.image_subset_iff.2 fun s m => ⟨s, (h s m).symm⟩)

theorem size_move (e) (h : Size a D) : Size ((TestsBoundedBy.move e).onEnd Unit a) D := by
  obtain ⟨g, k⟩ := TestsBoundedBy.exists_move_eq e a.graph
  rw [size_iff] at *; rwa [Hom.onEnd_apply, ← Hom.map_graph, k, subbundle_perm_iff, deg_perm _ _ h.1]

theorem size_ext (φ : Ext L L') (h : Size a D) : Size (φ.onEnd Unit a) (φ.div D) := by
  rw [size_iff] at *; rw [Hom.onEnd_apply, ← Hom.map_graph]
  refine ⟨φ.bdl_iff.2 h.1, h.2.trans_eq ((φ.deg_eq _ h.1).symm.trans ?_)⟩
  congr 1; funext i; cases i <;> simp

def toAut (g : H →* End L) (h : ∀ γ, Neutral.HasMap (g γ)) : H →* Aut L := g.toHomUnits.codRestrict _ fun γ => ⟨h γ, h γ⁻¹⟩

@[simp] theorem toAut_val (g : H →* End L) (h γ) : (toAut g h γ).1.1 = g γ := rfl

def ofAut : Aut L →* End L := (Units.coeHom _).comp (Aut L).subtype

@[simp] theorem ofAut_apply (τ : Aut L) : ofAut τ = τ.1.1 := rfl

theorem smul_le {τ : Aut L} {X Y : L.Sub Unit} : τ • X ≤ Y ↔ ∀ x ∈ X, τ.1.1 x ∈ Y := by
  rw [Aut.smul_def, image_le_iff, SetLike.le_def]; simp

theorem smul_eq {τ : Aut L} {X Y : L.Sub Unit} (h : τ • X ≤ Y) (k : τ⁻¹ • Y ≤ X) : τ • X = Y :=
  h.antisymm (by simpa using (Aut.smul_le_smul τ).2 k)

end

variable {J : Type} {𝒰 : Ultrafilter J} {L : J → Lin} {c : J → ℝ} [∀ n, Ranked (L n)] [∀ n, Degrees (L n)] [Ranked L'] [Degrees L']
  {Λ : Limit 𝒰 L c L'} {f f' : ∀ n, (L n).Map ι κ} {g g' : L'.Map ι κ}

variable (Λ) in
def ToMap (f : ∀ n, (L n).Map ι κ) (g : L'.Map ι κ) : Prop := Λ.To (fun n => (f n).graph) g.graph

theorem exists_toMap {G} (h : Λ.To (fun n => (f n).graph) G) : ∃ g, ToMap Λ f g :=
  ⟨ofGraph G ((h.map _).unique (by simpa using Λ.to_top)) ((h.comap _).unique (by simpa using Λ.to_bot)), by rwa [ToMap, graph_ofGraph]⟩

theorem neutral_of_to {X : ∀ n, (L n).Sub ι} {Y} (h : Λ.To X Y) (k : ∀ n, Neutral (X n)) : Neutral Y :=
  neutral_iff_le.2 (h.ht_le (.of_forall fun n => ⟨(k n).1, by simp [(k n).2]⟩))

namespace ToMap

theorem ofMat (m : Mat ι κ) : ToMap Λ (fun _ => ofMat m) (ofMat m) := by
  simp only [ToMap, graph_ofMat]; exact Λ.to_bot.comap _

theorem comp {f' : ∀ n, (L n).Map μ ι} {g'} (h : ToMap Λ f g) (k : ToMap Λ f' g') : ToMap Λ (fun n => (f n).comp (f' n)) (g.comp g') := by
  simp only [ToMap, graph_comp, relComp] at *
  repeat' first | assumption | apply Limit.To.comap | apply Limit.To.map | apply Limit.To.inf

theorem prod {f' : ∀ n, (L n).Map μ ν} {g'} (h : ToMap Λ f g) (k : ToMap Λ f' g') : ToMap Λ (fun n => (f n).prod (f' n)) (g.prod g') := by
  simp only [ToMap, graph_prod] at *; exact (h.comap _).inf (k.comap _)

theorem one : ToMap Λ (fun _ => 1) (1 : L'.Map ι ι) := by simpa using ofMat (Λ := Λ) (1 : Mat ι ι)

theorem sub (h : ToMap Λ f g) (k : ToMap Λ f' g') : ToMap Λ (fun n => f n - f' n) (g - g') := by
  have e {L : Lin} (f g : L.Map ι κ) : f - g = (Lin.Map.ofMat (.fst - .snd)).comp (f.pair g) := Lin.Map.ext (by simp)
  simp only [e]; exact (ofMat _).comp ((h.prod k).comp (ofMat _))

theorem image {X Y} (h : ToMap Λ f g) (k : Λ.To X Y) : Λ.To (fun n => (f n).image (X n)) (g.image Y) := ((k.comap _).inf h).map _

theorem eq (h : ToMap Λ f g) (k : ToMap Λ f' g') (e : ∀ᶠ n in 𝒰, f n = f' n) : g = g' :=
  graph_injective ((Limit.To.congr h (e.mono fun _ => congrArg graph)).unique k)

end ToMap
end GaussianFoundations.Motives.Split
