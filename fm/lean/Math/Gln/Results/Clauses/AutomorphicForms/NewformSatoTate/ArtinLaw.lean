import Gln.Results.Clauses.AutomorphicForms.NewformSatoTate.ChebotarevDirichlet
import Gln.Results.Clauses.AutomorphicForms.NewformSatoTate.HeckeLaw
import Gln.Results.Clauses.AutomorphicForms.Newforms.UnitaryTrickEigenvalues
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.HaarMean

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain MeasureTheory Filter Polynomial FontaineMazurTheory.SatoTate Matrix
open GeneralLinearForms.MainStatements₂ (Equidistributed AllFieldsComplements ComplexUnitaryGroup₂ unitaryMatrixEigenvalues)
open GeneralLinearForms.MainStatements₂.Classical2 (nm roots two Normal Kind)
open GeneralLinearForms.MainStatements₂.Sato2 (Klein UnitaryGroupProduct₃)
open scoped ComplexOrder MatrixOrder

namespace MainClauses.ArithmeticGeometry.Law.Forms

open Elliptic.Rational (two_spec)

theorem exists_unitary {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Finite G] [DiscreteTopology G] {d : ℕ} (r : G →* GL (Fin d) ℂ)
    (inj : Function.Injective r) : ∃ u : G →* ComplexUnitaryGroup₂ d, Function.Injective u ∧ ∀ k, (u k).val.charpoly = (r k).val.charpoly := by
  obtain ⟨q, pos, fix⟩ := SatoTateMaximalCompact.Compact.exists_form ((Units.coeHom _).comp r) continuous_of_discreteTopology
  obtain ⟨_, ⟨g, rfl⟩, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 (isStrictlyPositive_iff_posDef.2 pos)
  have mem (k : G) : (g * r k * g⁻¹).val ∈ unitaryGroup (Fin d) ℂ := by
    have e : star (r k).val * (star g.val * g.val) * (r k).val = star g.val * g.val := fix k
    rw [mem_unitaryGroup_iff', Units.val_mul, Units.val_mul, star_mul, star_mul]
    calc _ = star g⁻¹.val * (star (r k).val * (star g.val * g.val) * (r k).val) * g⁻¹.val := by simp only [mul_assoc]
      _ = star (g.val * g⁻¹.val) * (g.val * g⁻¹.val) := by rw [e, star_mul]; simp only [mul_assoc]
      _ = 1 := by rw [Units.mul_inv, star_one, one_mul]
  exact ⟨((Units.coeHom _).comp ((MulAut.conj g).toMonoidHom.comp r)).codRestrict _ mem,
    fun x y e => inj ((MulAut.conj g).injective (Units.ext (congrArg Subtype.val e))), fun k => SatoTateMaximalCompact.Unitary.charpoly_conj g (r k)⟩

theorem klein_congr {Q Q' : Type} [Group Q] [Group Q'] (e : Q ≃* Q') {i j : ℕ} (h : Klein Q' i j) : Klein Q i j :=
  h.imp (fun a => ⟨a.1, a.2.1, a.2.2.map e.trans⟩) fun a => ⟨a.1, a.2.imp (fun a => ⟨a.1, a.2.map e.trans⟩)
    (Or.imp (fun a => ⟨a.1, a.2.map e.trans⟩) fun a => ⟨a.1, a.2.map e.trans⟩)⟩

theorem good_finite {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Finite G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] {g : RamanujanSelberg.Pl ℚ → G} (h : Equidistributed g) (T : G →* Matrix (Fin 2) (Fin 2) ℂ) (F : ℂ → ℂ → ℂ) :
    Good ν g fun y => F (T y).trace (T y).det := by
  classical
  have one (c : ℂ) : Good ν g fun y => if (T y).det = c then F (T y).trace c else 0 := by
    obtain ⟨R, hR⟩ := exists_polynomial (Set.finite_range fun y => (T y).det) fun d => if d = c then 1 else 0
    obtain ⟨P, hP⟩ := exists_polynomial (Set.finite_range fun y => (T y).trace) fun t => F t c
    simpa [fun y => hR _ ⟨y, rfl⟩, fun y => hP _ ⟨y, rfl⟩] using good_polynomial ν h T continuous_of_discreteTopology R P 1
  have sum (s : Finset ℂ) : Good ν g fun y => ∑ c ∈ s, if (T y).det = c then F (T y).trace c else 0 := by
    induction s using Finset.induction_on with
    | empty => simpa only [neg_one_mul, neg_add_cancel, Finset.sum_empty] using (one 0).linear (one 0) (-1)
    | insert c s no ih => simpa only [Finset.sum_insert no, one_mul] using (one c).linear ih 1
  simpa using sum (Set.finite_range fun y => (T y).det).toFinset

theorem artinLaw (M : AllFieldsComplements) {κ N} {χ : DirichletCharacter ℂ N} {f b e η} (h : Normal κ χ f b e η) (zero : κ.s = 0) : ArtinLaw χ b κ e := by
  obtain ⟨E, _, _, _, r, inj, simple, bel⟩ := M.free.classical.newforms.toArtin κ N χ f b e η h (by cases κ <;> simpa [Kind.s] using zero)
  obtain ⟨σ, equi, frob⟩ := chebotarev M E
  have root : ∀ᶠ v in cofinite, (r (σ v)).val.charpoly.roots = roots χ b (nm v) ∧ roots χ b (nm v) = two (b (nm v)) (χ (nm v)) :=
    (eventually_not_dvd h.pos).mono fun v no => by
      obtain ⟨P, prime, mem, act⟩ := frob v
      obtain ⟨st, e⟩ := (bel.1 _ P (prime_placeNorm₂ v) prime mem).2 _ act
      have two := roots_eq (χ := χ) (b := b) (prime_placeNorm₂ v) no
      exact ⟨by rw [Newform.Dual.roots_top _ _ st (by rw [e, two, (two_spec _ _).2.2]), e], two⟩
  refine ⟨E, _, _, inferInstance, r, inj, simple, bel, ?_, fun F => ?_⟩
  · obtain ⟨ρ, att, -⟩ := M.free.classical.correspondence.forth κ N χ f b e η h
    obtain ⟨u, ui, ch⟩ := exists_unitary r inj
    let U : Gal(E/ℚ) →* UnitaryGroupProduct₃ fun _ : Unit => 2 := .pi fun _ => u
    have : CompactSpace U.range := isCompact_iff_compactSpace.1 (Set.finite_range U).isCompact
    have rt : ∀ᶠ v in cofinite, ∀ i, unitaryMatrixEigenvalues ((U.rangeRestrict (σ v)).val i) = ρ.roots v := root.mono fun v m _ => by
      rw [(att.finite v).1, ← m.1, ← ch]
      rfl
    have named := (M.free.sato.groups ℚ Unit _ (fun _ => ρ.roots) U.range () ⟨this, fun v => U.rangeRestrict (σ v), rt,
      Indep.equidistributed_map equi ⟨U.rangeRestrict, continuous_of_discreteTopology⟩ U.rangeRestrict_surjective⟩
      (twist_zero ρ.roots ▸ (M.fields ℚ).sato.square ρ 0)).named
    rw [MonoidHom.map_range] at named
    obtain ⟨i, j, k, -⟩ := (named.two rfl).2.2 fun sp => by
      obtain ⟨τ, z, hz, w, hw, ne⟩ := ((M.fields ℚ).sato.spread ρ).1 sp
      simp only [att.exponents, zero, neg_zero, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self] at hz hw
      exact ne (hz.trans hw.symm)
    exact ⟨i, j, klein_congr (QuotientGroup.congr _ _ (MonoidHom.ofInjective ui) (Subgroup.map_center_eq _)) k⟩
  · have val : ∀ᶠ v in cofinite, F (r (σ v)).val.trace (r (σ v)).val.det = F (b (nm v)) (χ (nm v)) := root.mono fun v m => by
      rw [trace_eq_sum_roots_charpoly, det_eq_prod_roots_charpoly, m.1, m.2, (two_spec _ _).1, (two_spec _ _).2.1]
    intro m
    have hm : m = (∑ σ, F (r σ).val.trace (r σ).val.det) / Fintype.card Gal(E/ℚ) := by rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank]
    rw [hm]
    refine ⟨(mean_finite equi _ fun x y => ?_).congr val, ?_⟩
    · simp only [trace_eq_sum_roots_charpoly, det_eq_prod_roots_charpoly, map_mul, map_inv, SatoTateMaximalCompact.Unitary.charpoly_conj]
    · borelize Gal(E/ℚ)
      obtain ⟨ν, _, _⟩ := Indep.exists_haar Gal(E/ℚ)
      rw [← integral_finite ν]
      exact Three.primeSum_congr (good_finite ν equi ((Units.coeHom _).comp r) F).2 (val.mono fun _ => Eq.symm)

end MainClauses.ArithmeticGeometry.Law.Forms
