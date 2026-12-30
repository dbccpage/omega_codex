import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.WidthBound
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.DegenerationExistence
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Monotonicity.Main

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter Finset
variable {A C C' C'' P B B' : Multi} {n : ℕ} {u : ℕ → ℕ} {J : Type} [Fintype J] {L : Ideals A u n J} {f : A.Hom C} {f' : A.Hom C'} {f'' : A.Hom C''} {R S : Set Site}

@[simps] def Sheaf.map (X : Sheaf n C.k J) (δ : Deg f.emb f'.emb R) : Sheaf n C'.k J := ⟨fun i j => δ (X.graded i j), fun i => δ.upow _ (X.sub i)⟩

namespace Sheaf.Fits
variable {X : Sheaf n C.k J} {W : Maass.Partition A.k J} (h : X.Fits L f W R) (δ : Deg f.emb f'.emb R)
include h

theorem mono (l : S ⊆ R) : X.Fits L f W S :=
  have s := Set.compl_subset_compl.2 (Set.union_subset_union_right L.sites l)
  { h with apart := h.apart.mono_right l, off_event := h.off_event.subset s, off_graded i j := On.mono (h.off_graded i j) s, off_sub i := On.mono (h.off_sub i) s }

theorem excess_map_twistedSheaf (i) : letI G := MultiSurfaceFunctions.const n _ (univ.sup ((X.map δ).graded i))
    (X.map δ).sub i ≤ G ∧ exc G ((X.map δ).sub i) = exc (MultiSurfaceFunctions.const n _ (univ.sup (X.graded i))) (X.sub i) := by
  have g j := Deg.off_right (h.off_graded i j); have x := Deg.off_right (h.off_sub i)
  have o := Class.finsetSup _ fun j (_ : j ∈ univ) => g j
  have l := (δ.upow _).mono x (SitedFieldEmbedding.on _ o) (h.le i)
  dsimp only [Sheaf.map]
  rw [← δ.map_graded (fun j => Deg.off_right (h.off_event j)) g (h.le_event i), ← δ.degenerationUltrapower_diag _ o, excess_of_ge₂ l, excess_of_ge₂ (h.le i), PSpec.rk_eq _ x, PSpec.rk_eq _ (SitedFieldEmbedding.on _ o)]
  exact ⟨l, rfl⟩

theorem corank_map : (X.map δ).corank = X.corank := by simp only [corank, (h.excess_map_twistedSheaf δ _).2]

theorem takes (i) : δ.Takes (X.twisted L f i) ((X.map δ).twisted L f' i) := by
  have g j := (MultiSurfaceFunctions.const n _).on (Deg.off_right (h.off_graded i j)); have x := Deg.off_right (h.off_sub i)
  have o j := Class.inf _ (g j) ((MultiSurfaceFunctions.map n f.emb).on (On.compl ((L.on i).2.2 j) h.apart.symm))
  refine ⟨_, _, Class.finsetSup _ fun j (_ : j ∈ univ) => o j, Class.sup _ x ((MultiSurfaceFunctions.map n f.emb).on (On.compl (L.on i).1 h.apart.symm)), rfl, ?_, ?_⟩
  · rw [(δ.upow _).map_sup h.apart x (h.weak.sub i) (L.on i).1, (δ.upow _).map_graded (W := W.image (MultiSurfaceFunctions.const n _).toEmb) (fun j => (MultiSurfaceFunctions.const n A.k).on (Deg.off_right (h.off_event j))) o
      fun j => inf_le_of_left_le (by simpa using h.le_event i j)]
    simp only [(δ.upow _).map_inf h.apart (g _) (SitedFieldEmbedding.on _ (h.weak.graded i _)) ((L.on i).2.2 _), δ.degenerationUltrapower_diag _ (Deg.off_right (h.off_graded i _))]; rfl
  · rw [rank_twisted (h.weak.graded i) (h.weak.sub i), ← (h.excess_map_twistedSheaf δ i).2]
    exact rank_twisted (fun j => δ.off_union h.apart (h.off_graded i j)) ((δ.upow _).off_union h.apart (h.off_sub i))

omit h in
theorem map [NeZero n] (h : X.Fits L f W (S ∪ R)) (δ : Deg f.emb f'.emb R) (top : Tendsto u (hyperfilter ℕ) atTop) (d : Disjoint S R) : (X.map δ).Fits L f' W S :=
  have r := h.mono Set.subset_union_right; have s := h.mono Set.subset_union_left
  have d := Set.disjoint_union_left.2 ⟨r.apart, d⟩
  ⟨fun i j => δ.le_base (Deg.off_right (r.off_graded i j)) (Deg.off_right (r.off_event j)) (h.le_event i j), fun i => (r.excess_map_twistedSheaf δ i).1, r.corank_map δ ▸ h.pos,
    Deg.rational top (r.takes δ) h.rational, s.apart, s.off_event, fun i j => δ.off d (Deg.off_right (r.off_graded i j)) (s.off_graded i j),
    fun i => (δ.upow _).off d (Deg.off_right (r.off_sub i)) (s.off_sub i)⟩

end Sheaf.Fits

def Lowers (u : ℕ → ℕ) (𝓛 : Set (ℕ → Sys (MultiSurfaceFunctions n A.k))) (f : A.Hom C) (f' : A.Hom C') (γ : (ℕ → Sys (MultiSurfaceFunctions n C.k)) → ℝ) (γ' : (ℕ → Sys (MultiSurfaceFunctions n C'.k)) → ℝ) : Prop :=
  ∀ R : Set Site, R.Countable → R.Infinite → ∃ δ : Deg f.emb f'.emb R,
    ∀ {J : Type} [Fintype J] {L : Ideals A u n J} {X : Sheaf n C.k J} {W}, (∀ j, L.sys j ∈ 𝓛) → X.Fits L f W R → γ' ((X.map δ).twisted L f') ≤ γ (X.twisted L f)

namespace Lowers
variable {𝓛 : Set (ℕ → Sys (MultiSurfaceFunctions n A.k))} {γ κ : (ℕ → Sys (MultiSurfaceFunctions n C.k)) → ℝ} {γ' : (ℕ → Sys (MultiSurfaceFunctions n C'.k)) → ℝ}

theorem mono (h : Lowers u 𝓛 f f' γ γ')
    (l : ∀ {J : Type} [Fintype J] {L : Ideals A u n J} {X : Sheaf n C.k J} {W R}, (∀ j, L.sys j ∈ 𝓛) → X.Fits L f W R → γ (X.twisted L f) ≤ κ (X.twisted L f)) :
    Lowers u 𝓛 f f' κ γ' := fun R c i => have ⟨δ, h⟩ := h R c i; ⟨δ, fun m x => (h m x).trans (l m x)⟩

theorem comp (h : Lowers u 𝓛 f f' γ γ') {φ : ℝ → ℝ} (l : Monotone φ) : Lowers u 𝓛 f f' (fun X => φ (γ X)) fun X => φ (γ' X) :=
  fun R c i => have ⟨δ, h⟩ := h R c i; ⟨δ, fun m x => l (h m x)⟩

variable [NeZero n] (top : Tendsto u (hyperfilter ℕ) atTop)
include top

theorem trans {γ''} (h : Lowers u 𝓛 f f' γ γ') (h' : Lowers u 𝓛 f' f'' γ' γ'') : Lowers u 𝓛 f f'' γ γ'' := by
  intro R c i
  obtain ⟨S, R, rfl, d, e⟩ := i.exists_union_disjoint_cardinal_eq_of_infinite
  have e : S.Infinite ↔ R.Infinite := by simp only [← Set.infinite_coe_iff, Cardinal.infinite_iff, e]
  rw [Set.infinite_union, e, or_self] at i
  obtain ⟨δ, h⟩ := h R (c.mono Set.subset_union_right) i
  obtain ⟨ε, h'⟩ := h' S (c.mono Set.subset_union_left) (e.2 i)
  refine ⟨ε.comp δ d, fun {J _ L X W} m x => ?_⟩
  rw [show X.map (ε.comp δ d) = (X.map δ).map ε from congrArg (Sheaf.mk _) (funext fun i => ε.degenerationUltrapower_comp δ _ d (Deg.off_right (x.off_sub i)))]
  exact (h' m (x.map δ top d)).trans (h m (x.mono Set.subset_union_right))

theorem of_rises {i : C.Hom B} {i' : C'.Hom B'} {p : P.Hom B} {p' : P.Hom B'} {Γ} (c : Γ ∈ P.curves u n)
    (h : ∀ R : Set Site, R.Countable → R.Infinite → ∃ δ : Deg f.emb f'.emb R, δ.Rises i.emb i'.emb p.emb p'.emb) :
    Lowers u 𝓛 f f' (fun X => Γ ⟨B, p, fun j => i.sys (X j)⟩) fun X => Γ ⟨B', p', fun j => i'.sys (X j)⟩ :=
  fun R r i => have ⟨δ, h⟩ := h R r i; ⟨δ, fun _ x => h.curve_le top (x.takes δ) x.rational c⟩

end Lowers

theorem exists_monotone [NeZero n] {Γ} (c : Γ ∈ P.curves u n) (p : P.Hom B) :
    ∃ ℓ : (B.scaled u n).Cl →ₗ[ℝ] ℝ, Monotone ℓ ∧ ∀ X, ℓ ((B.scaled u n).cls X) = Γ ⟨B, p, X⟩ := by
  have pos ξ (h : 0 ≤ (B.scaled u n).clsOf ξ) : 0 ≤ Finsupp.linearCombination ℝ (Γ ⟨B, p, ·⟩) ξ := by
    refine closure_minimal (t := {Γ : P.Test n → ℝ | 0 ≤ ∑ X ∈ ξ.support, ξ X * Γ ⟨B, p, X⟩}) (fun Γ c => ?_) (isClosed_le continuous_const (by fun_prop)) c
    induction c using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ a b => simpa [mul_add, sum_add_distrib] using add_nonneg (α := ℝ) a b
    | smul t _ _ a => exact (mul_nonneg t.2 a).trans_eq ((mul_sum ..).trans (sum_congr rfl fun _ _ => mul_left_comm ..))
    | mem _ m =>
      obtain ⟨Z, -, rfl⟩ := m
      rw [← ξ.sum_single, Finsupp.sum, map_sum] at h
      have := Varieties.inter_mul_nonneg h (.pow (.of (.cls fun i => p.sys Z ^ u i)) (2 * n - 1))
      rw [mul_comm] at this; simpa [mul_sum] using this
  obtain ⟨s, e⟩ := (B.scaled u n).clsOf.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (Varieties.clsOf_surjective _))
  have e ξ : (B.scaled u n).clsOf (s ξ) = ξ := congrArg (· ξ) e
  have le ξ η := pos (η - ξ)
  simp only [map_sub, sub_nonneg] at le
  exact ⟨Finsupp.linearCombination ℝ (Γ ⟨B, p, ·⟩) ∘ₗ s, fun _ _ l => le _ _ (by rwa [e, e]),
    fun X => ((le _ _ (e _).le).antisymm (le (.single X 1) _ (e _).ge)).trans (by simp)⟩

end RankTwoForms.Hybrid
