import Gln.GaussianModel.SteinbergForms.Descent.Classes.GramMatrices
import Gln.GaussianModel.SteinbergForms.Descent.Classes.GenericPoints
import Gln.GaussianModel.SteinbergForms.Descent.Classes.SaturatedConstants
import Gln.GaussianModel.SteinbergForms.Descent.Words.Main
import Gln.GaussianModel.SteinbergForms.Descent.Samples.Main
import Gln.GaussianModel.SteinbergForms.Descent.Langton
import Gln.GaussianModel.SteinbergForms.Descent.Transport.LegTransport
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Ultrapower

namespace SteinbergForms.Cyc
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass MeasureTheory Legs
open SteinbergRankThree.Constants (Enlargement exists_enlargement)
open Nullstellensatz (fEmb_congr)

variable {Ω L k K : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {F : S.Ground} [World L]
  [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Integers.Cover Θ Z} [Tensor k] [Complete k] [IsRich k] [Tensor K] [Complete K] [IsRich K]
  {j : PartialFieldEmb F.const K} {e : G → ℝ} {r : ℕ}

theorem langton {i : SitedFieldEmbedding K Ω} (T : Descent.Transports i) : Descent.Langton i := T.samples.langton

theorem FlatRankLe.values (h : FlatRankLe j e r) (t : F.Tame) (n : Integrable e) (sep : Maass.HardSubspace₂.Separating (Neutral : Class L)) {𝓔 : Enlargement N k K}
    {ξ : ℕ → PartialFieldEmb N.field k} (s : Successive N ξ) (o : ∀ n, 𝓔.Over (ξ n)) {𝒰 : Ultrafilter ℕ} (le : (𝒰 : Filter ℕ) ≤ .atTop) {i : SitedFieldEmbedding K (FieldUltrapower 𝒰 k)}
    (const : i.comp 𝓔.const = udiag 𝒰 k) (old : ∀ (ι : Type) [Finite ι] (A : L.Sub ι), N.field A → i (𝓔.old A) = ulim 𝒰 fun n => ξ n A) :
    FlatRankLe (i.compPartialFieldEmb j) e r := by
  obtain ⟨K', _, _, 𝓕, b⟩ := exists_enlargement N ((udiag 𝒰 k).compPartialFieldEmb 𝓔.base)
  have := 𝓕.isRich_holds
  obtain ⟨u, uc, uo⟩ := (genericOver_of_conjugate (j := 𝓕.const.comp (udiag 𝒰 k)) fun z => ⟨𝓕.act z, SitedFieldEmbedding.ext fun _ _ _ => 𝓕.act_const ..,
    fun _ _ _ => 𝓕.act_original z⟩).exists_emb 𝓔 fun _ _ _ x => by rw [𝓕.eq_const_base x, b]; rfl
  obtain ⟨w, wc, wo⟩ := (genericOver_of_conjugate (j := 𝓔.const.upow 𝒰) (ξ := (udiag 𝒰 K).compPartialFieldEmb 𝓔.old) fun z => ⟨(𝓔.act z).upow 𝒰,
    SitedFieldEmbedding.ext_ultralimit fun _ _ _ _ => by simp [𝓔.act_const], fun _ _ _ a => by simp [𝓔.act_original z a]⟩).exists_emb 𝓕 fun _ _ _ x => by simp [b, 𝓔.eq_const_base x]
  have diag : w.comp u = udiag 𝒰 K := enlargement_ext 𝓔 ((congrArg w.comp uc).trans (congr(($wc).comp (udiag 𝒰 k)).trans (by simp)))
    fun _ _ _ a => (congrArg (w ·) (uo _ _ a)).trans (wo _ _ a)
  have point (n) : 𝓕.Over ((udiag 𝒰 k).compPartialFieldEmb (ξ n)) := fun _ _ _ x => by rw [b]; exact congrArg (udiag 𝒰 k ·) (o n x)
  obtain ⟨v, vc, vo⟩ := Successive.exists_values (fun n => (genericAt_comp (udiag 𝒰 k)).2 (s n)) point le
  have : Unbounded (𝒰 : Filter ℕ) := ⟨id, le⟩
  have : Laurent.Products (FieldUltrapower 𝒰 k) := by
    have e : Families.supported (fun _ : ℕ => k) = ⊤ := by unfold Families.supported; congr; ext; exact iff_true_intro Families.supported_of_countable
    obtain ⟨Λ, _⟩ : ∃ Λ : UltraOn (L := fun _ => k) 𝒰 ⊤ (FieldUltrapower 𝒰 k), Λ.Termwise := e ▸ ⟨FieldUltraproduct.ultra _ _, inferInstance⟩
    exact Laurent.products_ultra Λ fun _ => IsRich.out
  have values : Descent.Transport.IsValues 𝓕 (fun n => (udiag 𝒰 k).compPartialFieldEmb (ξ n)) v := ⟨point, fEmb_congr vc, vo _ _⟩
  refine comap (fun _ _ _ _ _ f => ?_) (agrees_of_eq j (σ := (udiag 𝒰 k).upow 𝒰) (i' := v.comp u) (enlargement_ext 𝓔 ?_ fun _ _ _ a => by simp [old _ _ a, uo _ _ a, vo _ _ a]))
  · exact (h.flat (.of_comp w (diag ▸ SteinbergRankThree.Descent.flatExt_udiag K 𝒰))).wild t n (langton (values.transports sep f))
  exact (congrArg ((udiag 𝒰 k).upow 𝒰).comp const).trans
    (Eq.trans (b := (udiag 𝒰 _).comp (udiag 𝒰 k)) (by simp) ((congrArg v.comp uc).trans congr(($vc).comp (udiag 𝒰 k))).symm)

end SteinbergForms.Cyc
