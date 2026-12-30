import Gln.Reciprocity.FontaineMazur.Automorphy.WhittakerFunctions.ColumnExpansion
import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.ConstantTerms

open MeasureTheory
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (jH AdelicColumnRadical νV qV)

namespace FontaineMazurTheory.Automorphy.Forms

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

private theorem mem_iff_mem_unipotent_adele {u : LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K n} : u ∈ AdelicColumnRadical n K 1 ↔ jH u ∈ unipotent n (Adele K) := by
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_adelicColumnRadical, mem_unipotent]
  exact forall₂_congr fun i j => imp_congr (by omega) (by simp only [eq_comm (a := i)])

theorem integral_unipotent {f : G K n → ℂ} (cont : Continuous f)
    (inv : ∀ γ ∈ unipotent n K, ∀ u ∈ unipotent n (Adele K), f (rat K γ * u) = f u) :
    ∫ u in LocalHarmonicAnalysis.StrongMultiplicityOne₂.ColumnRadicalFundamentalDomain n K 1, f (jH u.1) ∂νV n K 1 = ∫ x, f (upper x) ∂matrixMeasure K n := by
  obtain ⟨haar, domain, one, -⟩ := qV (F := K) (n := n) 1
  let j : AdelicColumnRadical n K 1 →* G K n := jH.comp (AdelicColumnRadical n K 1).subtype
  have emb : MeasurableEmbedding j :=
    (LocalHarmonicAnalysis.StrongMultiplicityOne₂.isClosedEmbedding_jH.comp (LocalHarmonicAnalysis.StrongMultiplicityOne₂.isClosed_adelicUnipotentRadicalGL _).isClosedEmbedding_subtypeVal).measurableEmbedding
  have mem (u) : j u ∈ unipotent n (Adele K) := mem_iff_mem_unipotent_adele.1 u.2
  have rational (δ : (AutomorphicRepresentationsGL.Γ1 K (Fin n)).subgroupOf (AdelicColumnRadical n K 1)) : ∃ γ ∈ unipotent n K, ∀ u, j (δ • u) = rat K γ * j u := by
    obtain ⟨γ, e⟩ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_ΓL.1 δ.2
    have eq : j δ.1 = rat K γ := (congrArg jH e.symm).trans (LocalHarmonicAnalysis.StrongMultiplicityOne₂.jH_rG_eq_map γ)
    refine ⟨γ, mem_unipotent.2 fun a b le => ?_, fun u => eq ▸ map_mul j δ.1 u⟩
    have : Nontrivial (Adele K) := Prod.fst_surjective.nontrivial
    exact (LocalHarmonicAnalysis.FlathNumberField.φK K).injective ((mem_unipotent.1 (eq ▸ mem δ.1) a b le).trans (by split_ifs <;> simp))
  have box : IsFundamentalDomain ((AutomorphicRepresentationsGL.Γ1 K (Fin n)).subgroupOf (AdelicColumnRadical n K 1)) (j ⁻¹' Nil.box K n) (νV n K 1) := by
    refine .mk' (emb.measurable Nil.measurableSet_box).nullMeasurableSet fun u => ?_
    obtain ⟨γ, hγ, unique⟩ := Nil.existsUnique_box (mem u)
    obtain ⟨δ, eq⟩ : ∃ δ : (AutomorphicRepresentationsGL.Γ1 K (Fin n)).subgroupOf (AdelicColumnRadical n K 1), j (δ • u) = rat K γ.1 * j u :=
      ⟨⟨⟨LocalHarmonicAnalysis.StrongMultiplicityOne₂.rG γ.1, mem_iff_mem_unipotent_adele.2 (LocalHarmonicAnalysis.StrongMultiplicityOne₂.jH_rG_eq_map γ.1 ▸ rat_mem_unipotent γ.2)⟩, LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_ΓL.2 ⟨_, rfl⟩⟩,
        (map_mul j _ u).trans (congrArg (· * j u) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.jH_rG_eq_map γ.1))⟩
    refine ⟨δ, by simpa only [Set.mem_preimage, eq] using hγ, fun δ' h => ?_⟩
    obtain ⟨γ', hγ', eq'⟩ := rational δ'
    obtain rfl := unique ⟨γ', hγ'⟩ (by simpa only [Set.mem_preimage, eq'] using h)
    exact Subtype.ext (mul_right_cancel (b := u) (emb.injective ((eq' u).trans eq.symm)))
  obtain ⟨ν, image⟩ : ∃ ν : Measure (AdelicColumnRadical n K 1), ν.map j = unipotentMeasure K n := by
    refine ⟨_, (emb.map_comap _).trans (Measure.restrict_eq_self_of_ae_mem (ae_mem_unipotent.mono fun u hu => ?_))⟩
    have det : u.val.det = 1 := upper_val hu ▸ det_upper _
    exact ⟨⟨LocalHarmonicAnalysis.StrongMultiplicityOne₂.mk1 u det, mem_iff_mem_unipotent_adele.2 (by rwa [LocalHarmonicAnalysis.StrongMultiplicityOne₂.jH_mk1_eq_self])⟩, LocalHarmonicAnalysis.StrongMultiplicityOne₂.jH_mk1_eq_self u det⟩
  have : ν.IsMulLeftInvariant := ⟨fun u => emb.map_injective <| by
    rw [Measure.map_map emb.measurable (measurable_const_mul u), show j ∘ (u * ·) = (j u * ·) ∘ j from funext (map_mul j u),
      ← Measure.map_map (measurable_const_mul _) emb.measurable, image, (unipotentMeasure_mul_left (mem u)).map_eq]⟩
  have : SigmaFinite ν := .of_map _ emb.measurable.aemeasurable <| .of_map _ Nil.continuous_entries.aemeasurable <| by
    rw [image, unipotentMeasure, Measure.map_map Nil.continuous_entries.measurable Nil.measurable_chart]
    simp only [Function.comp_def, Nil.entries_chart, Measure.map_id']
    infer_instance
  rw [domain.measure_eq box] at one
  have eq := measure_eq_div_smul ν (νV n K 1) (one.trans_ne one_ne_zero) (one.trans_ne ENNReal.one_ne_top)
  rw [one, ← emb.map_apply, image, ← Measure.restrict_apply_univ, ← map_upper_matrixMeasure,
    Measure.map_apply measurable_upper .univ, Set.preimage_univ, measure_univ, div_one, one_smul] at eq
  rw [← integral_map measurable_upper.aemeasurable cont.aestronglyMeasurable, map_upper_matrixMeasure, ← image,
    emb.setIntegral_map, eq]
  refine domain.setIntegral_eq box (f := fun u => f (j u)) fun δ u => ?_
  obtain ⟨γ, hγ, e⟩ := rational δ
  rw [e, inv γ hγ _ (mem u)]

theorem columns_one {φ : G K n → ℂ} (aut : IsAutomorphic φ) (cont : Continuous φ) (g : G K n) :
    columns 1 φ g = whittaker φ g := by
  have h := integral_unipotent (f := fun u => φ (u * g) * psi K (superSum u.val))
    ((cont.comp (continuous_mul_const g)).mul (continuous_psi.comp (continuous_superSum.comp
      (Units.continuous_val (M := Matrix (Fin n) (Fin n) (Adele K))))))
    fun γ hγ u hu => by
      rw [mul_assoc, aut, superSum_mul (rat_mem_unipotent hγ) hu, AddChar.map_add_eq_mul,
        show superSum (rat K γ).val = _ from (map_superSum (LocalHarmonicAnalysis.FlathNumberField.φK K) γ.val).symm, psi_rat, one_mul]
  simp only [superSum_upper] at h
  refine (integral_congr_ae (.of_forall fun u => ?_)).trans h
  have : LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA u.1 = superSum (jH u.1).val := by
    unfold LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA SymplecticTransfer.supA superSum
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.covBy_iff, Order.covBy_iff_add_one_eq, eq_comm (a := j.val)]
  simp only [map_mul, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, AddChar.inv_apply, psi_neg, Complex.conj_conj, this]
  rfl

end FontaineMazurTheory.Automorphy.Forms
