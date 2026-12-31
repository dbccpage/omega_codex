import Gln.Results.Clauses.AutomorphicForms.Eigenforms.Steps
import Gln.Results.Clauses.AutomorphicForms.Eigenforms.MultisetBounds
import Gln.Results.Clauses.AutomorphicForms.Eigenforms.FormsAndRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.SatakeForm.Clauses
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.Bound
import Gln.Functoriality.SmallRank.AutomorphicForms.SatakeForm.UnramifiedParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.GlobalConverse
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.Converse

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix MeasureTheory
open NumberField.InfinitePlace.Completion
open scoped Classical

namespace MainClauses.ArithmeticGeometry.Eigen
open RamanujanSelberg (G GK RationalTimesCentre Pl IsAdelicModelComparison IsCuspForm Sat finitePlaceEmbedding q)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (cf)

theorem value_le (n : ℕ) {l : Multiset ℂ} (h : ∀ z ∈ l, z.re = 0) : ∃ x : ℝ, ((n : ℝ) ^ 3 - n) / 12 ≤ x ∧ casimirValue n l = -x := squares_le n h

variable {k : Fld} [NumberField k] {n : ℕ} (R : LocalLanglandsTheory.Ramanujan) (pos : 0 < n)
include R

theorem bounds (π : AutomorphicRepresentationsGL.UC k) : RamanujanSelberg.TpR π := (RamanujanSelberg.b3 RamanujanSelberg.parU RamanujanSelberg.jacB).1 k π (R k π)

include pos

theorem hecke : Hecke k n := fun φ v ϖ c cusp fix unif i le eig => by
  obtain ⟨σ, u, l, -⟩ := exists_link pos cusp
  obtain ⟨eq, op, -, hk⟩ := RamanujanSelberg.hkL k n v
  obtain ⟨fin, act⟩ := hk ϖ unif i le
  obtain ⟨y, y0, ann⟩ := l.1 v (Dict.isOpen_stabilizer (mem_of_superset (op.mem_nhds (one_mem _)) fix))
  have fy (g) (m : g ∈ RamanujanSelberg.KO v n) : (σ.loc v).π g y = y := by
    have := ann (Fin 2) ![1, -1] ![g, 1] fun x => by simp [fix g m x]
    simpa [add_neg_eq_zero] using this
  have sph : (σ.loc v).Sph := ⟨y, y0, fun g m => fy g (eq ▸ m)⟩
  obtain ⟨-, -, iff, sat⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds k n σ v
  obtain ⟨α, hα⟩ := iff.1 sph
  have key := ann (Option fin.toFinset) (fun x => x.elim (-c) fun _ => 1) (fun x => x.elim 1 fun h => h.1.out) fun x => by
    have := eig x
    rw [RamanujanSelberg.hecke, finsum_mem_eq_finite_toFinset_sum _ fin, ← Finset.sum_coe_sort] at this
    simp only [Fintype.sum_option, Option.elim, map_one, mul_one, one_mul, this]
    ring
  have a := act (σ.loc v) α y hα fy
  rw [finsum_mem_eq_finite_toFinset_sum _ fin, ← Finset.sum_coe_sort] at a
  simp only [Fintype.sum_option, Option.elim, map_one, one_smul, Module.End.one_apply, a, ← add_smul] at key
  have b := norm_esymm_le (sat α hα ▸ ((bounds R ⟨⟨n, σ⟩, pos, u⟩).1 v sph).2 : ∀ z ∈ AutomorphicRepresentationsGL.ms α, ‖z‖ = 1) i
  rw [neg_add_eq_zero.1 ((smul_eq_zero.1 key).resolve_right y0), norm_mul, norm_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (by simpa using b) (by positivity)

theorem tempered (E : GeneralLinearForms.MainStatements₂.OverField k) (F : Forms k n pos) (S : Spectrum k n) (L : Local k n) (C : St_casimir) (σ : AutomorphicRepresentationsGL.Cusp k (Fin n)) (u : σ.Unitary) :
    Tempered pos σ u := by
  have B := bounds R ⟨⟨n, σ⟩, pos, u⟩
  obtain ⟨⟨e, he⟩, μ, inv, -⟩ := F.models
  obtain ⟨ψ₀, m₀, ne₀, -⟩ := RamanujanSelberg.upV k n σ
  have sha (v) := RankinSelbergTheory.Main.sha k n σ v _ pos (words.2.2.1.1.2 (WeilDeligneTheory.ptV k v)).2.2.2.1.1 (words.2.2.1.1.2 (WeilDeligneTheory.ptV k v)).2.2.2.1.2
  have comp (v) : SymplecticTransfer.Admis (σ.loc v).π ∧ (∃ B, RamanujanSelberg.IsInvariantInnerProduct₂ (σ.loc v) B) ∧ AutomorphicRepresentationsGL.Generic (σ.loc v) (WeilDeligneTheory.psi (WeilDeligneTheory.ptV k v)) := by
    obtain ⟨c, -, s⟩ := Dict.s_vector k n σ e pos u he ψ₀ m₀ ne₀
    obtain ⟨a, b, h, -⟩ := RamanujanSelberg.formCoefficientToAllCoefficients_holds RamanujanSelberg.strongMultiplicityOneSatake_holds k n _ σ v μ pos c s inv.1 inv.2
    exact ⟨a, ⟨b, h⟩, (sha v).2⟩
  have sel {ψ} (m : ψ ∈ σ.fin) (ne : ψ ≠ 0) (τ) := E.ramanujan.2 τ ⟨n, pos, _, (Dict.s_vector k n σ e pos u he ψ m ne).1⟩ _
    ((RamanujanSelberg.infE RamanujanSelberg.isoB k n e ψ τ _ he).2 (RamanujanSelberg.fin_inf k n σ ψ m τ))
  obtain ⟨-, -, eR, eC, -⟩ := RamanujanSelberg.isoB k n e he
  refine ⟨R k _, comp, fun v => ⟨(L v _ (sha v).1 (comp v).2.1).2.1 (B.2.1 v), B.2.1 v⟩, fun μ φ φ' inv c c' a a' => ?_, fun v s => (B.1 v s).2, fun v => ?_,
    fun v i c => RamanujanSelberg.jacquetContractingOperatorEigenvalueBound_holds k n v _ (comp v).1.1 (B.2.1 v) i c, B.2.2, fun ⟨w, hw⟩ ψ m => ?_, fun ⟨w, hw⟩ ψ m => ?_⟩
  · obtain ⟨η, un, h⟩ := F.square σ μ u inv
    exact (S μ η φ φ' inv un (h φ a c.bdd) (h φ' a' c'.bdd)).2
  · obtain ⟨V, a, b, -, same⟩ := Dict.generate E.foundations (Dict.s_vector k) pos u he m₀ ne₀
    refine ⟨_, (E.ramanujan.1 ⟨n, pos, V, a, b⟩).finite v, fun s => (((cusp_form_definitions_comparison_holds.2 k).isobaric _ _ same).factor v s).1.trans ?_⟩
    rw [GeneralLinearForms.MainStatements₂.Isobaric.roots, Multiset.singleton_bind]
  · obtain ⟨τ, hτ, rfl⟩ : ∃ τ, τ = w.embedding ∧ InfinitePlace.mk τ = w := ⟨_, rfl, w.mk_embedding⟩
    have cas := C ℝ _ n _ ψ _ ((dif_pos hw).mp (RamanujanSelberg.fin_inf k n σ ψ m τ))
    rw [← hτ]
    refine ⟨cas, fun ne rot => ?_⟩
    have re := sel m ne τ (.inl ⟨InfinitePlace.isReal_mk_iff.1 hw, fun e' o a b g => by
      obtain rfl := RamanujanSelberg.AdelicModelIsomorphism.real_unique e' (ringEquivRealOfIsReal hw)
      show ψ (e (g * _)) = ψ (e g)
      rw [map_mul, eR ⟨_, hw⟩, rot o a b]⟩)
    obtain ⟨x, le, eq⟩ := value_le n re
    refine ⟨re, x / 2, by linarith, cas.1, fun g => ?_⟩
    rw [GeneralLinearForms.ClassicalForms.glLaplacian, cas.2, eq]
    push_cast
    ring
  · obtain ⟨τ, hτ, rfl⟩ : ∃ τ, τ = w.embedding ∧ InfinitePlace.mk τ = w := ⟨_, rfl, w.mk_embedding⟩
    have nr := InfinitePlace.not_isReal_iff_isComplex.2 hw
    have cas := C ℂ _ n _ ψ _ ((if_pos hτ).mp ((dif_neg nr).mp (RamanujanSelberg.fin_inf k n σ ψ m τ)))
    rw [← hτ]
    refine ⟨cas, fun ne rot => ?_⟩
    have re := sel m ne τ (.inr ⟨fun r => nr (InfinitePlace.isReal_mk_iff.2 r), fun e' ce ext o a g => by
      obtain rfl := RamanujanSelberg.AdelicModelIsomorphism.complex_unique _ e' (ringEquivComplexOfIsComplex hw) ce (isometryEquivComplexOfIsComplex hw).continuous fun x =>
        (ext x).trans ((DFunLike.congr_fun hτ x).trans (extensionEmbedding_coe _ ((WithAbs.equiv _).symm x)).symm)
      show ψ (e (g * _)) = ψ (e g)
      rw [map_mul, eC ⟨_, hw⟩, rot o a]⟩)
    obtain ⟨x, le, eq⟩ := value_le n re
    exact ⟨re, x, le, eq ▸ cas⟩

end MainClauses.ArithmeticGeometry.Eigen
