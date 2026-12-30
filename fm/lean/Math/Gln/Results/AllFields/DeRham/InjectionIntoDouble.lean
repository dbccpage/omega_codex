import Gln.Results.AllFields.DeRham.UnionDefs
import Gln.Results.AllFields.AffineReduction.AffineModel
import Gln.Results.Clauses.EtaleCohomology.Mixed.OpenClosedFunctors
import Gln.Results.Clauses.EtaleCohomology.Mixed.LongExactSequence
import Gln.Results.Clauses.EtaleCohomology.Mixed.ExtTowers
import Gln.Results.Clauses.EtaleCohomology.Mixed.RelativeCohomologyTowers
import Gln.Results.Clauses.EtaleCohomology.Mixed.Filtrations
import Gln.Results.Clauses.EtaleCohomology.Mixed.InverseLimits
import Gln.Results.Clauses.EtaleCohomology.Mixed.ChangeOfCoefficients

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Function EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed.Dr

namespace Into

theorem forget {Λ : Type} [CommRing Λ] (H : RelativeCohomologyLaws Λ) (L : EtaleTripleLongExactSequence) {Y E Z E' A : Scheme.{0}} {W : Y.Opens} {W' : E.Opens} {e₀ : Y ⟶ E} {z : Z ⟶ Y} {c : E' ⟶ E}
    {e₁ : Y ⟶ E'} {q : A ⟶ Z} {h : A ⟶ E'} {s₀ s₁ : Z ⟶ A} (tz : IsTriple z W ⊤ ⊤) (tc : IsTriple c W' ⊤ ⊤) (le : e₀ ⁻¹ᵁ W' ≤ W) (w₀ : s₀ ≫ q = 𝟙 Z)
    (w₁ : s₁ ≫ q = 𝟙 Z) (v₀ : (s₀ ≫ h) ≫ c = z ≫ e₀) (v₁ : s₁ ≫ h = z ≫ e₁) (M : ModuleCat.{0} Λ) (hq : ∀ i, Surjective (RelativeEtaleCohomology₂.pull q ⊤ ⊤ M i))
    (he : ∀ i, Injective (RelativeEtaleCohomology₂.pull e₀ W' W M i)) (i : ℕ) : Injective (RelativeEtaleCohomology₂.forget W' M i) := by
  obtain ⟨δ, hδ⟩ := L Λ
  obtain ⟨i₁, x₁⟩ := (hδ _ _ _ _ tc).1 M
  obtain ⟨-, x₂⟩ := (hδ _ _ _ _ tz).1 M
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have hx' : RelativeEtaleCohomology₂.pull (𝟙 E) W' ⊤ M i x = 0 := (H.top ⊤ M i rfl).1 (by rw [H.forget_pull _ _ _ _ _ _ le_top, hx, map_zero, map_zero])
  cases i with
  | zero => exact i₁ (hx'.trans (map_zero _).symm)
  | succ i =>
    obtain ⟨y, rfl⟩ := ((x₁ i).2.2 x).1 hx'
    have s : RelativeEtaleCohomology₂.pull (s₀ ≫ h) ⊤ ⊤ M i y = RelativeEtaleCohomology₂.pull z ⊤ ⊤ M i (RelativeEtaleCohomology₂.pull e₁ ⊤ ⊤ M i y) := by
      obtain ⟨u, hu⟩ := hq i (RelativeEtaleCohomology₂.pull h ⊤ ⊤ M i y)
      rw [← H.pull_comp e₁ z ⊤ ⊤ ⊤ M i y le_top le_top, ← v₁, H.pull_comp h s₀ ⊤ ⊤ ⊤ M i y le_top le_top, H.pull_comp h s₁ ⊤ ⊤ ⊤ M i y le_top le_top, ← hu,
        ← H.pull_comp q s₀ ⊤ ⊤ ⊤ M i u le_top le_top, ← H.pull_comp q s₁ ⊤ ⊤ ⊤ M i u le_top le_top, w₀, w₁]
    refine he _ ?_
    rw [map_zero, ← (hδ _ _ _ _ tc).2.2 _ _ _ _ tz e₀ _ v₀ le_top le M i y, s]
    exact (x₂ i).2.1.apply_apply_eq_zero _

variable {k : CharactersWithLocalConditions.Fld} {X Y Z : Scheme.{0}} {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of k)} {h : Z ⟶ Spec (.of k)}

theorem double_baseChangeMap_comp {a : Z ⟶ Y} {b : Y ⟶ X} {c : Z ⟶ X} (w : a ≫ b = c) (ha : a ≫ g = h) (hb : b ≫ f = g) (hc : c ≫ f = h) :
    UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) a ha ≫ UnitarySimilitudeShimura.bcMap _ b hb = UnitarySimilitudeShimura.bcMap _ c hc := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Tr.bcMap_fst₂, ← Category.assoc, Tr.bcMap_fst₂, Tr.bcMap_fst₂, Category.assoc, w]
  · rw [Category.assoc, Tr.bc_snd, Tr.bc_snd, Tr.bc_snd]

theorem baseChange_triple_fibreOpen {i : Y ⟶ X} (w : i ≫ f = g) {V' V T} (t : IsTriple i V' V T) :
    IsTriple (UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) i w) (fibreOpen f V') (fibreOpen f V) (fibreOpen g T) := by
  subst w
  exact Rel.triple f t

end Into

open Into AffCoh in
theorem into : St_Into := by
  intro k ℓ _ Y E g _ W f ⟨W', e₀, Z, E', A, z, c, e₁, q, t, h, s₀, s₁, _, he₀, hW', hW, _, hz, _, hc, he₁, hq, hh, w₀, w₁, v₀, v₁⟩ i
  have H := hrs subs
  have L := longExactSequence_of_openClosedFunctorLaws subs H
  have T := towerLimitLaws_holds filt Gal(CharactersWithLocalConditions.Qb/k) ℓ
  have R := rels subs H L extLaws (towerLimitLaws_holds filt) k ℓ
  have t₀ : IsTriple e₀ ⊥ W' W := ⟨‹_›, (Set.eq_empty_of_forall_notMem fun x hx => hx.2 (hW' hx.1)).symm, hW.symm⟩
  have b (m n) : Bijective (relPull f ℓ e₀ he₀ W' W m n) := by
    obtain ⟨δ, hδ⟩ := L ℤ_[ℓ]
    exact longExact_bijective_second ((hδ _ _ _ _ (baseChange_triple_fibreOpen he₀ t₀)).1 (Zn ℓ n)).2 (fun m => (H _).bot _ _ m rfl) m
  have u₀ : s₀ ≫ q ≫ z ≫ g = z ≫ g := by rw [← Category.assoc, w₀, Category.id_comp]
  have u₁ : s₁ ≫ q ≫ z ≫ g = z ≫ g := by rw [← Category.assoc, w₁, Category.id_comp]
  have r₀ : (s₀ ≫ h) ≫ c ≫ f = z ≫ g := by rw [Category.assoc, hh, u₀]
  have r₁ : (z ≫ e₁) ≫ c ≫ f = z ≫ g := by rw [Category.assoc, he₁]
  have r₂ : (z ≫ e₀) ≫ f = z ≫ g := by rw [Category.assoc, he₀]
  have : IsQuasiCompactSeparated (fibre (z ≫ g)) := IsQuasiCompactSeparated.of_hom (pullback.snd (z ≫ g) _)
  have j (n) : Injective (RelativeEtaleCohomology₂.forget (fibreOpen f W') (Zn ℓ n) i) := by
    refine forget (H _) L (baseChange_triple_fibreOpen (f := g) rfl (triple z W (by rw [hz, compl_compl]))) (baseChange_triple_fibreOpen (f := f) rfl (triple c W' (by rw [hc, compl_compl])))
      (Rel.bcMap_preimage_fibreOpen_le e₀ he₀ hW.le) (q := UnitarySimilitudeShimura.bcMap _ q rfl) (h := UnitarySimilitudeShimura.bcMap _ h hh) (e₁ := UnitarySimilitudeShimura.bcMap _ e₁ he₁)
      ((double_baseChangeMap_comp w₀ u₀ rfl (Category.id_comp _)).trans (Tr.bcMap_id₂ _)) ((double_baseChangeMap_comp w₁ u₁ rfl (Category.id_comp _)).trans (Tr.bcMap_id₂ _)) ?_
      ((double_baseChangeMap_comp v₁ u₁ hh r₁).trans (double_baseChangeMap_comp rfl rfl he₁ r₁).symm) _ (fun m => ?_) (fun m => (b m n).1) i
    · rw [double_baseChangeMap_comp rfl u₀ hh r₀, double_baseChangeMap_comp ((Category.assoc _ _ _).trans v₀) r₀ rfl r₂, double_baseChangeMap_comp rfl rfl he₀ r₂]
    · exact (Aff.chg (chg subs H) ℓ _ ⊤ ⊤ le_top m (fun n => (pull_top (H _) _ _ m).2
        (ac_aff ((Aff.inv ℓ CharactersWithLocalConditions.Qb).pull (pullback.snd (z ≫ g) _)) _ _ _ (hq.bc (R.preimage q rfl ⊤).2.1) m)) n).2
  obtain ⟨a, ha⟩ := (T.iso (T.symm ⟨_, R.pull e₀ he₀ W' W i hW.le, b i⟩)).1
  obtain ⟨a', ha'⟩ := (R.top f i).2
  exact filt.trans (filt.inj _ ha a.injective) (filt.trans (filt.inj _ (T.map (R.forget f W' i)) (T.inj (R.forget f W' i) j)) (filt.inj _ ha' a'.injective))

end MainClauses.ArithmeticGeometry.Mixed.Dr
