import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.Steps
import Gln.Results.Clauses.PadicHodgeTheory.HodgeNumbers.SatakeFromPointCounts
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.SpectralMapping
import Gln.Reciprocity.LocalLanglands.Compatibility.LocalGlobal
import Gln.GaussianModel.RankTwo.CombinedTheorems

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace MainClauses.ArithmeticGeometry.Dict
open LocalLanglandsTheory
open WeilDeligneTheory (WW)
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob satI)
open GeneralLinearForms.MainStatements₂ (Compact unitaryMatrixEigenvalues)

theorem exists_base : ∃ D : Datum, Base D ∧ Compatibility D :=
  Collection.Top.langlandsGroup.2.1.elim fun D h =>
    ⟨D, ⟨compatibilityPrerequisites_holds, h.1, s_weil D, fun k => s_reps D k _, s_reps, fun k _ => lawsTranslation_holds compatibilityPrerequisites_holds D (s_weil D) k (h.1 k _), s_circle, s_seg, s_bridge, s_chars, s_wt, s_factor⟩,
      (localGlobal.2 D h.1).1⟩

variable {D : Datum} {k : Fld} [NumberField k]

theorem roots_frobenius (W : WeilFacts D) {n : ℕ} {ρ : D.Z → Mat n} (r : D.IsRep (inc k) ρ) {v : AutomorphicTensorProduct.Pl k} {a : Multiset ℂ} (h : D.Unr (inc k) ρ v a)
    {p : Nat.Primes} {x : D.Z} {σ : GQ} (w : D.Weil (inc k) v p x σ (-1)) : (ρ (D.loc p x σ 1)).charpoly.roots = a := by
  have pw (m : ℕ) : D.Weil (inc k) v p x (σ ^ m) (-m) ∧ ρ (D.loc p x (σ ^ m) 1) = ρ (D.loc p x σ 1) ^ m := by
    induction m with
    | zero => exact ⟨⟨w.1, fun _ => rfl, by simpa using WeilAux.deg_one⟩, by rw [pow_zero, pow_zero, W.one, r.one]⟩
    | succ m ih =>
      have i := W.inW k _ _ _ _ _ _ ih.1
      have j := W.inW k _ _ _ _ _ _ w
      have d := WeilAux.deg_mul ih.1.2.2 w.2.2
      have e := W.mul p x _ _ 1 1 i.1 j.1
      rw [mul_one] at e
      rw [pow_succ, pow_succ, e, r.mul _ _ (i.2 1) (j.2 1), ih.2, Nat.cast_succ, neg_add]
      exact ⟨⟨w.1, fun b => (congrArg (σ ^ m) (w.2.1 b)).trans (ih.1.2.1 b), d⟩, rfl⟩
  refine AutomorphicRepresentationsGL.psum_inj fun m => ?_
  rw [← h p x _ m 1 (pw m).1, (pw m).2, Matrix.trace_eq_sum_roots_charpoly, ReciprocityAllWeights.EtaleCohomologyOfVarieties.ComplexEigenvalues.roots_pow]

theorem s_lifts : St_lifts := by
  intro Ed k _ s m π r P A Y hA lift hY
  obtain ⟨D, B, cA⟩ := exists_base
  have : Infinite (AutomorphicTensorProduct.Pl k) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  have H : ∀ g, D.H (inc k) g ↔ D.gal g ∈ Gal k := ((B.bridge k).2 D).1
  have ex (i) : ∃ ρ : D.Z → Mat (π i).n, IsAttachedParameter (A i) D ρ := by
    obtain ⟨v, ⟨h1, h2⟩, h3⟩ := (((hA i).2.and (Hodge.eventually_roots (Ed k) {π i})).and (LocalLanglandsTheory.Dict.sph_ae B.prerequisites₃.inn.glob (A i))).exists
    have e : AutomorphicTensorProduct.rank (A i) = (π i).n := by
      rw [← LocalLanglandsTheory.Dict.card_satake_eq_rank₄ B.prerequisites₃.inn.glob h3, h1, h2.1]
      simp [GeneralLinearForms.MainStatements₂.Isobaric.rank]
    exact e ▸ (B.lawsA k).par _ (hA i).1
  choose ρ hρ using ex
  have cρ := fun i => cA k (A i) _ (ρ i) (hρ i)
  let Φ : (Gal k).comap D.gal →* Compact π := MonoidHom.mk' (fun h i => ⟨ρ i h, Matrix.mem_unitaryGroup_iff'.2 ((hρ i).2.1.unitary _ ((H _).2 h.2))⟩)
    fun h h' => funext fun i => Subtype.ext ((hρ i).2.1.mul _ _ ((H _).2 h.2) ((H _).2 h'.2))
  have hC : Continuous Φ := continuous_pi fun i => Continuous.subtype_mk
    ((hρ i).2.1.cont.comp_continuous continuous_subtype_val fun h => (H _).2 h.2) _
  obtain ⟨R, hR, eR⟩ := FunctorialityConsequences.isRep B k (r.toMonoidHom.comp Φ) (r.continuous.comp hC)
  obtain ⟨Y', hY'⟩ := (B.lawsA k).aut m R hR
  obtain rfl : Y = Y' := by
    refine B.prerequisites₃.inn.smo k Y Y' hY.1 hY'.1 ?_
    filter_upwards [hY.2, hY'.2.2, eventually_all.2 fun i => (hA i).2, eventually_all.2 fun i => (hρ i).2.2,
      eventually_all.2 fun i => ((Ed k).foundations.invariants (π i)).unramified] with v h1 h2 h3 h4 h5
    obtain ⟨p, x, σ, w⟩ := B.weil.ex k (inc k) v (-1)
    let g : (Gal k).comap D.gal := ⟨D.loc p x σ 1, (H _).1 ((B.weil.inW k _ _ _ _ _ _ w).2 1)⟩
    have e := (lift v (Φ g) fun i => ⟨by simpa [GeneralLinearForms.MainStatements₂.Isobaric.conductor] using (h5 i).1,
      (h3 i).symm.trans (roots_frobenius B.weil (hρ i).2.1 (h4 i) w).symm⟩).2
    rw [h1, e, ← roots_frobenius B.weil hR h2 w]
    exact congrArg (fun M : Mat m => M.charpoly.roots) (eR g).symm
  have cY := cA k Y m R hY'
  refine ⟨fun 𝔓 hP => ?_, fun τ => ?_⟩
  · obtain ⟨p, x, rfl⟩ := B.weil.onto 𝔓 hP
    have W := fun σ : WW k (D.prime p x) => B.weil.inW k (inc k) _ p x σ _ ((((B.bridge k).2 D).2 p x hP _ σ _).2 ⟨rfl, σ.2, rfl⟩)
    let w : WW k (D.prime p x) × SU2 →* (Gal k).comap D.gal := MonoidHom.mk' (fun g => ⟨D.loc p x g.1 g.2, (H _).1 ((W g.1).2 g.2)⟩)
      fun g g' => Subtype.ext (B.weil.mul p x g.1 g'.1 g.2 g'.2 (W g.1).1 (W g'.1).1)
    exact ⟨Φ.comp w, fun g => ⟨fun i => (cρ i).fin p x g.2 g.1 g.1.2, (congrArg Matrix.trace (eR (w g))).symm.trans (cY.fin p x g.2 g.1 g.1.2)⟩⟩
  · obtain ⟨x, rfl⟩ := B.weil.embAll k (inc k) τ
    let w : ℂˣ →* (Gal k).comap D.gal := MonoidHom.mk' (fun u => ⟨x⁻¹ * D.ι u * x, (H _).1 (Tr.H_iota B x u)⟩)
      fun u u' => Subtype.ext (by
        change x⁻¹ * D.ι (u * u') * x = x⁻¹ * D.ι u * x * (x⁻¹ * D.ι u' * x)
        rw [map_mul]; group)
    refine ⟨Φ.comp w, fun u => ⟨fun i => (cρ i).complex x u, (congrArg Matrix.trace (eR (w u))).symm.trans (cY.complex x u)⟩, fun re => ?_⟩
    have hj := (B.weil.real k (inc k) x).2 re
    let J : (Gal k).comap D.gal := ⟨x⁻¹ * D.j * x, (H _).1 hj⟩
    have eJ : ∀ u, ((J * w u : (Gal k).comap D.gal) : D.Z) = x⁻¹ * (D.j * D.ι u) * x := fun u => by
      change x⁻¹ * D.j * x * (x⁻¹ * D.ι u * x) = _
      group
    have eΦ : ∀ u, Φ J * (Φ.comp w) u = Φ (J * w u) := fun u => (map_mul Φ _ _).symm
    refine ⟨Φ J, (map_mul Φ _ _).symm.trans (congrArg Φ (Subtype.ext ?_)), fun u u' hu => ?_, fun u => ⟨fun i => ?_, ?_⟩⟩
    · change x⁻¹ * D.j * x * (x⁻¹ * D.j * x) = x⁻¹ * D.ι (-1) * x
      rw [← D.j_sq]
      simp only [mul_assoc, mul_inv_cancel_left]
    · refine (eΦ u).trans ((congrArg Φ (Subtype.ext ?_)).trans (map_mul Φ (w u') J))
      rw [eJ, D.j_conj u u' hu]
      change _ = x⁻¹ * D.ι u' * x * (x⁻¹ * D.j * x)
      group
    · rw [eΦ, ← (cρ i).real x u hj, ← eJ]
      rfl
    · rw [eΦ, ← cY.real x u hj, ← eJ]
      exact (congrArg Matrix.trace (eR _)).symm

end MainClauses.ArithmeticGeometry.Dict
