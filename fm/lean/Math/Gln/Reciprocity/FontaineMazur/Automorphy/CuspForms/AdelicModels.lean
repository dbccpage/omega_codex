import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.Torus
import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.Unipotent
import Gln.Reciprocity.FontaineMazur.Automorphy.Basic.Degree
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots

open NumberField MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis.FlathNumberField (jG tG φK jG_tG_eq_self)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (adelicUnipotentRadicalGL₂ jH)

namespace FontaineMazurTheory.Automorphy.Bridges

variable {K : Type} [Field K] [NumberField K] {n N : ℕ} {β : Place K → Fin n → ℂ}

theorem eventually_not_divides (hN : 0 < N) : ∀ᶠ v : Place K in cofinite, ¬Divides v N := by
  simpa [Divides] using Ideal.finite_factors (I := Ideal.span {(N : 𝓞 K)}) (by simpa using hN.ne')

theorem eventually_off {P : Place K → Prop} (h : ∀ᶠ v in cofinite, P v) : ∀ᶠ N in divisible, ∀ v, ¬Divides v N → P v := by
  filter_upwards [(eventually_cofinite.1 h).eventually_all.2 fun v _ =>
    (tendsto_norm_natCast v).eventually_lt_const one_pos] with N hN v hv
  exact by_contra fun k => hv (norm_natCast_lt_one_iff.1 (hN v k))

theorem modelTransfer_mul (g h : G K n) : tG (g * h) = tG g * tG h :=
  LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (by simp only [map_mul, jG_tG_eq_self])

theorem modelTransfer_one : tG (1 : G K n) = 1 := LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (by simp only [map_one, jG_tG_eq_self])

theorem jG_ratG_eq_rat (γ : GL (Fin n) K) : jG (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ) = rat K γ := LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map γ

theorem modelTransfer_rat (γ : GL (Fin n) K) : tG (rat K γ) = AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ := by rw [← jG_ratG_eq_rat]; rfl

theorem tG_single_eq_jF (v : Place K) (k : GL (Fin n) (v.adicCompletion K)) : tG (single v k) = AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v k := rfl

theorem continuous_modelTransfer : Continuous (tG : G K n → _) :=
  LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.isEmbedding.continuous_iff.2 (continuous_id.congr fun g => (jG_tG_eq_self g).symm)

theorem modelComparison_scalarIdele (z : AutomorphicRepresentationsGL.IdeleGroup₃ K) : jG (AutomorphicRepresentationsGL.scA z) = GeneralLinearGroup.scalar (Fin n) (LocalHarmonicAnalysis.FlathNumberField.ideleToAdele.toHomUnits z) :=
  Units.ext (RankinSelbergTheory.vG_scA_eq_diagonal z)

theorem exists_modelTransfer_scalar_eq (z : (Adele K)ˣ) : ∃ y, tG (GeneralLinearGroup.scalar (Fin n) z) = AutomorphicRepresentationsGL.scA y := by
  obtain ⟨y, hy⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_vI_eq_of_isUnit z.isUnit
  exact ⟨y, by rw [← show LocalHarmonicAnalysis.FlathNumberField.ideleToAdele.toHomUnits y = z from Units.ext hy, ← modelComparison_scalarIdele]; rfl⟩

theorem rad_iff {b : Fin n} {u : G K n} : SymplecticTransfer.Rad (LocalHarmonicAnalysis.CuspFormDecay.wc b) u.val ↔ ∃ x, u = radical (b + 1) x := by
  have key (i j : Fin n) : LocalHarmonicAnalysis.CuspFormDecay.wc b i ≤ LocalHarmonicAnalysis.CuspFormDecay.wc b j ↔ ¬(i.val < b + 1 ∧ b + 1 ≤ j.val) := by
    simp only [LocalHarmonicAnalysis.CuspFormDecay.wc]; split_ifs <;> omega
  simp only [SymplecticTransfer.Rad, key]
  refine ⟨fun h => ⟨fun i j => u.val i j, Units.ext (Matrix.ext fun i j => ?_)⟩, ?_⟩
  · rw [radical, upper_apply]
    by_cases k : i.val < b + 1 ∧ b + 1 ≤ j.val
    · rw [if_pos (by omega), if_pos k]
    · rw [h i j k, one_apply]; split_ifs <;> first | rfl | omega
  · rintro ⟨x, rfl⟩ i j k
    rw [radical, upper_apply, one_apply]; split_ifs <;> first | rfl | omega

theorem integral_radical_eq_constantTerm {φ : G K n → ℂ} (cont : Continuous φ) (aut : IsAutomorphic φ) {C : ℝ} (le : ∀ g, ‖φ g‖ ≤ C)
    {b : Fin n} {ν E} (q : SymplecticTransfer.IsQ (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (adelicUnipotentRadicalGL₂ n K (LocalHarmonicAnalysis.CuspFormDecay.wc b)) ν E) (g : G K n) :
    ∫ u in E, φ (jH u.1 * g) ∂ν = constantTerm (b + 1) φ g := by
  have := q.prob
  have : SigmaFinite (ν.restrict E) := IsFiniteMeasure.toSigmaFinite _
  have : SFinite (ν.restrict E) := instSFiniteOfSigmaFinite
  have swap := integral_integral_swap (μ := ν.restrict E) (ν := matrixMeasure K n)
    (f := fun u x => φ (jH u.1 * radical (b + 1) x * g)) <| .of_bound (cont.comp
      ((((LocalHarmonicAnalysis.StrongMultiplicityOne₂.isClosedEmbedding_jH.continuous.comp continuous_subtype_val).comp continuous_fst).mul
        ((continuous_radical _).comp continuous_snd)).mul continuous_const)).aestronglyMeasurable C (.of_forall fun _ => le _)
  have left (u : adelicUnipotentRadicalGL₂ n K (LocalHarmonicAnalysis.CuspFormDecay.wc b)) :
      ∫ x, φ (jH u.1 * radical (b + 1) x * g) ∂matrixMeasure K n = constantTerm (b + 1) φ g := by
    obtain ⟨y, hy⟩ := rad_iff.1 (LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_adelicUnipotentRadicalGL.1 u.2)
    simp only [hy, ← radical_add, add_comm y]
    refine (isTorus_matrix (K := K) (n := n)).integral_add (f := fun x => φ (radical (b + 1) x * g)) (fun a x => ?_) y
    rw [radical_add, ← map_radical, mul_assoc]
    exact aut _ _
  have right (x : Fin n → Fin n → Adele K) :
      ∫ u in E, φ (jH u.1 * radical (b + 1) x * g) ∂ν = ∫ u in E, φ (jH u.1 * g) ∂ν := by
    have e : jH (LocalHarmonicAnalysis.StrongMultiplicityOne₂.mk1 (radical (b + 1) x) (det_upper _)) = radical (b + 1) x := jG_tG_eq_self _
    rw [← q.integral_mul_right (f := fun u => φ (jH u.1 * g)) (fun γ hγ u => ?_)
      ⟨_, LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_adelicUnipotentRadicalGL.2 (rad_iff.2 ⟨x, e⟩)⟩]
    · simp only [Subgroup.coe_mul, map_mul, e]
    · obtain ⟨δ, hδ⟩ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_ΓL.1 hγ
      simp only [Subgroup.coe_mul, map_mul, ← hδ, LocalHarmonicAnalysis.StrongMultiplicityOne₂.jH_rG_eq_map, mul_assoc]
      exact aut _ _
  simpa [left, right] using swap.symm

theorem constantTerm_eq_zero {φ : RankinSelbergTheory.G K n → ℂ} (h : RankinSelbergTheory.Cu φ) {C : ℝ} (le : ∀ g, ‖φ g‖ ≤ C) {k : ℕ} (pos : 0 < k)
    (lt : k < n) : constantTerm k (fun g => φ (tG g)) = 0 := by
  obtain ⟨b, rfl⟩ : ∃ b : Fin n, k = b + 1 := ⟨⟨k - 1, by omega⟩, by simp only; omega⟩
  obtain ⟨ν, E, q⟩ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.quot (F := K) (LocalHarmonicAnalysis.CuspFormDecay.wc b)
  ext g
  rw [← integral_radical_eq_constantTerm (φ := fun g => φ (tG g)) (h.cont.comp continuous_modelTransfer)
    (fun γ g => by simp only [modelTransfer_mul, modelTransfer_rat, h.inv]) (fun _ => le _) q]
  have := h.cuspidalTranslate (tG g) b ⟨⟨b + 1, lt⟩, Nat.lt_succ_self _⟩ ν E q 1
  simp only [mul_one, modelTransfer_mul] at this ⊢
  exact this

theorem exists_isCuspForm {φ : G K n → ℂ} (h : IsForm N β φ) {C : ℝ} (le : ∀ g, ‖φ g‖ ≤ C) {g : G K n} (ne : φ g ≠ 0) :
    ∃ ψ : RamanujanSelberg.G K n → ℂ, RamanujanSelberg.IsCuspForm ψ ∧ ∀ v, ¬Divides v N → RamanujanSelberg.Sat v ψ (AutomorphicRepresentationsGL.ms (β v)) := by
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison K n
  have fin (v k g) : jG (e (g * RamanujanSelberg.finitePlaceEmbedding v k)) = jG (e g) * single v k := by
    rw [map_mul, map_mul, (RamanujanSelberg.isoB K n e he).2.1]; rfl
  refine ⟨_, RamanujanSelberg.isoD RamanujanSelberg.isoB RamanujanSelberg.sanDom K n e (fun g => φ (jG g)) he ⟨h.continuous.comp LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.continuous,
    fun γ g => ?_, fun z => ?_, ⟨C, fun _ => le _⟩, ?_, fun k => ne ?_⟩, fun v hv => ⟨by simp, ?_, ?_⟩⟩
  · rw [map_mul, jG_ratG_eq_rat, h.automorphic]
  · obtain ⟨c, -, hc⟩ := h.central (LocalHarmonicAnalysis.FlathNumberField.ideleToAdele.toHomUnits z)
    exact ⟨c, fun g => by rw [map_mul, modelComparison_scalarIdele, hc]⟩
  · rintro U ⟨b, ⟨c, hc⟩, hU⟩
    obtain rfl : U = adelicUnipotentRadicalGL₂ n K (LocalHarmonicAnalysis.CuspFormDecay.wc b) := hU.trans (RamanujanSelberg.UnipotentRadicalParametrization.rad_eq b).symm
    intro ν E q y
    have := integral_radical_eq_constantTerm h.continuous h.automorphic le q (jH y)
    simp only [h.cuspidal (b + 1) (by omega) (by omega), ← map_mul] at this
    exact this
  · simpa only [jG_tG_eq_self, Pi.zero_apply] using congrFun k (tG g)
  · simp only [fin]
    exact fun k hk g => (h.eigen v hv).spherical k hk _
  · simp only [RamanujanSelberg.hecke, fin]
    exact fun ϖ hϖ i hi g => (h.eigen v hv).eq ϖ hϖ i hi _

theorem exists_cusp (hn : 0 < n) {ψ : RamanujanSelberg.G K n → ℂ} (h : RamanujanSelberg.IsCuspForm ψ) :
    ∃ (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (α : Place K → Fin n → ℂ), π.Unitary ∧
      ∀ v a, RamanujanSelberg.Sat v ψ a → AutomorphicRepresentationsGL.HeckeM (π.loc v) (α v) ∧ AutomorphicRepresentationsGL.ms (α v) = a := by
  obtain ⟨π, unit, link⟩ := RamanujanSelberg.down K ⟨n, hn, ψ, h⟩
  choose! α hα using fun v => (RamanujanSelberg.satakeLocalComponentProperties_holds K n π v).2.2.1.1
  refine ⟨π, α, unit, fun v a sat => ?_⟩
  obtain ⟨sph, rfl⟩ := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K n ψ π v link).1 a sat
  exact ⟨hα v sph, ((RamanujanSelberg.satakeLocalComponentProperties_holds K n π v).2.2.2 _ (hα v sph)).symm⟩

theorem _root_.FontaineMazurTheory.Automorphy.IsCuspidal.exists_cusp (h : IsCuspidal β) (hn : 0 < n) :
    ∃ (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (α : Place K → Fin n → ℂ), π.Unitary ∧
      ∀ᶠ v in cofinite, AutomorphicRepresentationsGL.HeckeM (π.loc v) (α v) ∧ AutomorphicRepresentationsGL.ms (α v) = AutomorphicRepresentationsGL.ms (β v) :=
  let ⟨_, hψ, sat⟩ := h
  let ⟨π, α, unit, k⟩ := Bridges.exists_cusp hn hψ
  ⟨π, α, unit, sat.mono fun v => k v _⟩

theorem exists_eq_of_multiset_eq {α γ : Fin n → ℂ} (h : AutomorphicRepresentationsGL.ms α = AutomorphicRepresentationsGL.ms γ) (i : Fin n) : ∃ j, α j = γ i := by
  have : γ i ∈ AutomorphicRepresentationsGL.ms α := h ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  simpa using this

end FontaineMazurTheory.Automorphy.Bridges
