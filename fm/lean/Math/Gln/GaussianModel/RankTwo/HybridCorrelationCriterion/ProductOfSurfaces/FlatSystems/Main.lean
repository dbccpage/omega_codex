import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.FlatSystems.FlatProducts
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.FlatSystems.ApproximateIsomorphism

namespace RankTwoForms.Hybrid.Multi
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology
variable {A B B' : Multi} {n : ℕ} {ι α : Type} [Finite ι] [Finite α] {R : Set Site} {ε : ℝ}

namespace Hom
variable (f : A.Hom B) (f' : A.Hom B')

theorem fieldOver_eq (n : ℕ) : MultiSurfaceFunctions.fieldOver (A.field n) f.emb = B.field n := by
  have c ⦃ι : Type⦄ [Finite ι] (X : B.k.Sub ι) := MultiSurfaceFunctions.fieldOver_const (F := A.field n) (f := f.emb) X
  refine le_antisymm (MultiSurfaceFunctions.fieldOver_le (fun _ _ => field_const) (field_le (F := (B.field n).preimage (MultiSurfaceFunctions.map n f.emb)) (fun _ _ X => ?_) fun j _ _ Y y => ?_))
    (field_le c fun j => (f.change j).field_eq.trans_le ((A.S j).fieldOver_le (F := (MultiSurfaceFunctions.fieldOver (A.field n) f.emb).preimage (Fun.value B.k j))
      (fun _ _ X => ?_) fun _ _ Y y => ?_)) <;> rw [SubField.preimage_apply]
  · rw [MultiSurfaceFunctions.map_const]; exact field_const _
  · rw [MultiSurfaceFunctions.map_value]; exact field_value ((f.change j).field_eq.ge (Surf.fieldOver_map y))
  · rw [Fun.value_const]; exact c X
  · rw [← MultiSurfaceFunctions.map_value]; exact MultiSurfaceFunctions.fieldOver_map (field_value y)

theorem exists_presents {Y : α → (MultiSurfaceFunctions n B.k).Sub ι} (y : ∀ a, B.field n (Y a)) (c : R.Countable) (e : 0 < ε) :
    ∃ (X : _) (P : Set Site), A.field n X ∧ MultiSurfaceFunctions.Flat ε X ∧ P.Countable ∧ Disjoint R P ∧ On P X ∧
      ∀ a, ∃ C, MultiSurfaceFunctions.Presents ε (MultiSurfaceFunctions.map n f.emb X) C (Y a) ∧ ∀ U, On U (Y a) → On (U ∪ P) C :=
  (A.isFunctions n).exists_presents (f.fieldOver_eq n ▸ y) c e

theorem exists_flat_terms {y : α → (Fin n → ℕ) → B.k.Sub ι} (h : ∀ b, B.field n (ulim _ (y b))) (e : 0 < ε) :
    ∃ (R : Set Site) (a : (Fin n → ℕ) → A.k.Sub Unit), R.Countable ∧ (∀ b t, On R (y b t)) ∧ (∀ t, On Rᶜ (a t) ∧ rk (ulim (Fun.tuples n) a) ≤ rk (a t)) ∧
      MultiSurfaceFunctions.Flat ε (ulim (Fun.tuples n) a) ∧ ∀ b, ∃ C, MultiSurfaceFunctions.Presents ε (MultiSurfaceFunctions.map n f.emb (ulim _ a)) C (ulim _ (y b)) :=
  (A.isFunctions n).exists_flat_terms (f.fieldOver_eq n ▸ h) e

theorem eventually_close {y : α → (Fin n → ℕ) → B.k.Sub ι} (h : ∀ b, B.field n (ulim _ (y b))) (e : 0 < ε) :
    ∀ᶠ m in atTop, ∃ s ∈ MultiSurfaceFunctions.tuples (Fun.tuples n) m, ∀ z ∈ s, ∀ z' ∈ s, CloseTables f.emb ε (y · ∘ z) (y · ∘ z') :=
  (A.isFunctions n).eventually_close (f.fieldOver_eq n ▸ h) e

theorem field_spec (δ : PSpec (On Rᶜ : Class B.k) B'.k) (c : R.Countable)
    (o : ∀ {ι : Type} [Finite ι] {Y : B.k.Sub ι} {U}, On Rᶜ Y → On U Y → On (U ∪ R) (δ Y))
    (b : ∀ {ι : Type} [Finite ι] {X : A.k.Sub ι}, On Rᶜ X → δ (f.emb X) = f'.emb X) {y : (Fin n → ℕ) → B.k.Sub ι} (r : ∀ t, On Rᶜ (y t))
    (h : B.field n (ulim _ y)) : B'.field n (ulim _ fun t => δ (y t)) :=
  f'.fieldOver_eq n ▸ (A.isFunctions n).spec δ c o b r (f.fieldOver_eq n ▸ h)

theorem field_point {x : Point B.k B'.k} (e : x.comp f.emb.toPoint = f'.emb.toPoint) {Y : (MultiSurfaceFunctions n B.k).Sub ι} (h : B.field n Y) : B'.field n (x.upow _ Y) :=
  f'.fieldOver_eq n ▸ (A.isFunctions n).point e (f.fieldOver_eq n ▸ h)

end Hom

variable (A) {y : (Fin n → ℕ) → A.k.Sub ι}

theorem eventually_samples (h : A.field n (ulim _ y)) (e : 0 < ε) :
    ∀ᶠ m in atTop, ∀ᶠ z : Fin m → Fin n → ℕ in MultiSurfaceFunctions.tuples (Fun.tuples n) m, MultiSurfaceFunctions.Samples ε (ulim (Fun.tuples n) y) fun a => y (z a) :=
  (A.isFunctions n).eventually_samples ((A.isFunctions n).fieldOver_id.ge h) e

theorem tendsto_rk {J : Type*} {l : Filter J} {K : J → Lin} [∀ i, Tensor (K i)] {σ : ∀ i, SitedFieldEmbedding A.k (K i)} {C : ∀ i, (K i).Sub ι} {u : (Fin n → ℕ) → ℝ} {c : ℝ}
    (h : A.field n (ulim _ y)) (t : ∀ z, Tendsto (fun i => rk (C i ⊓ σ i (y z))) l (𝓝 (u z))) (t' : Tendsto u (Fun.tuples n) (𝓝 c)) :
    Tendsto (fun i => rk (MultiSurfaceFunctions.const n _ (C i) ⊓ MultiSurfaceFunctions.map n (σ i) (ulim _ y))) l (𝓝 c) :=
  (A.isFunctions n).tendsto_rk ((A.isFunctions n).fieldOver_id.ge h) t t'

theorem exists_exchange (n : ℕ) {J : Type} (𝒱 : Ultrafilter J) : ∃ τ : PartialFieldEmb ((A.upow 𝒱).field n) (FieldUltrapower 𝒱 (MultiSurfaceFunctions n A.k)), τ.range ≤ (A.field n).upow 𝒱 ∧
    (∀ {ι : Type} [Finite ι] (X : J → A.k.Sub ι) [HasLim X], τ (MultiSurfaceFunctions.const n _ (ulim 𝒱 X)) = ulim 𝒱 fun i => MultiSurfaceFunctions.const n _ (X i)) ∧
    ∀ {ι : Type} [Finite ι] {Y : (MultiSurfaceFunctions n A.k).Sub ι}, A.field n Y → τ (MultiSurfaceFunctions.map n (udiag 𝒱 _) Y) = udiag 𝒱 _ Y := by
  obtain ⟨τ, r, c, m⟩ := (A.isFunctions n).exists_exchange 𝒱 fun _ => .id A.k
  simp only [(A.isFunctions n).fieldOver_id] at r
  have e : SitedFieldEmbedding.ulim 𝒱 (fun _ => .id A.k) = udiag 𝒱 _ := by ext1; simp
  have l : (A.upow 𝒱).field n ≤ MultiSurfaceFunctions.fieldOver (A.field n) (.ulim 𝒱 fun _ => .id A.k) := e ▸ ((A.diag 𝒱).fieldOver_eq n).ge
  refine ⟨τ.restrict l, (PartialFieldEmb.range_le _).2 fun _ _ _ y => r (τ.range_self (l y)), c, fun y => ?_⟩
  rw [← e]
  exact (m (fun _ => rfl) ((A.isFunctions n).fieldOver_id.ge y)).trans (by simp)

end RankTwoForms.Hybrid.Multi
