import Gln.Reciprocity.FontaineMazur.Automorphy.FunctionalEquations.Local
import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Lift.Places
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Main
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.TrivialCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.EulerProductComparison

noncomputable section

open NumberField Filter
open scoped Polynomial

namespace FontaineMazurTheory.Automorphy.Completion.Equations

open Character.Euler
open AutomorphicRepresentationsGL (Cusp evq)
open AutomorphicTensorProduct (ψv)
open BaseChangeAndInduction.SupportCharacterSeparation (Ent)

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {n m N : ℕ} {v : Place E} {π : Cusp E (Fin n)} {π' : Cusp E (Fin m)} {Z : System E} {Y : Multiset ℂ}

variable (E) in
def dividing (N : ℕ) : Finset (Place E) := primesAbove E N.divisors

theorem mem_dividing (hN : N ≠ 0) : v ∈ dividing E N ↔ v.residueChar ∣ N := by simp [dividing, mem_primesAbove, hN]

theorem unram (h : ¬v.residueChar ∣ (discr E).natAbs) : SymplecticTransfer.Unram v (ψv v) :=
  Eq.subst (motive := SymplecticTransfer.Unram v) (RankinSelbergTheory.standard_characters_eq (WeilDeligneTheory.ptV E v)).symm (Twists.Lift.unram_psi (mt (natCast_mem_iff v _).1 h))

theorem eulerPhase_of_gam (hn : 0 < n) (hm : 0 < m) (u : π.Unitary) (u' : π'.Unitary) {a b : ℂ → ℂ} (gam : RankinSelbergTheory.Gam π π' a b)
    {S T : Finset (Place E)} (h : LeavesOut (fun v => (factor v π π').1) Z S) (hT : ∀ v ∉ T, (factor v π π').2 = 0) :
    EulerPhase (fieldSums Z) fun t => (phase a t - phase b t) / 2 + ∑ v ∈ S, phase (evq v (factor v π π').1) t -
      (∑ v ∈ T, (factor v π π').2 * Real.log (SymplecticTransfer.qv v)) / 2 := by
  classical
  choose Pd c ne data using fun v => exists_factor v π π' hn hm
  obtain rfl : Pd = _ := funext fun v => dual_eq_conj hn hm u u' (data v)
  obtain ⟨da, db, a0, b0, gam⟩ := gam
  obtain ⟨f, g, Q, df, dg, dQ, Q0, l, l', fe⟩ := gam _ _ _ data
  have mono (v) := phase_monomial (ne v) (SymplecticTransfer.residueCard_pos₃ v) (factor v π π').2
  have trivial : ∀ᶠ v in cofinite, (fun s : ℂ => c v * (SymplecticTransfer.qv v : ℂ) ^ (-((factor v π π').2 * s))) = 1 := by
    filter_upwards [BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π, BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π',
      (finite_setOf_residueChar_dvd (Int.natAbs_ne_zero.2 (discr_ne_zero E))).eventually_cofinite_notMem] with v h h' good
    exact (BaseChangeAndInduction.SupportCharacterSeparation.lPolynomial_eq_eulerPolynomial_of_unramified BaseChangeAndInduction.Main.glob hn hm ((RamanujanSelberg.satakeLocalComponentProperties_holds E n π v).2.2.1.1 h).choose_spec ((RamanujanSelberg.satakeLocalComponentProperties_holds E m π' v).2.2.1.1 h').choose_spec
      (data v)).2.2 (unram good)
  obtain ⟨U, hU⟩ := (eventually_cofinite.1 trivial).exists_finset
  have prod := Ent.prod (T ∪ U) fun v _ => (mono v).1
  refine eulerPhase_congr (h.eulerPhase (factor_eval_zero hn hm) (Ent.mul ⟨da, a0⟩ prod) ⟨db, b0⟩ ⟨dQ, Q0⟩ df dg l l' fun s => ?_) ?_
  · rw [fe, finprod_eq_prod_of_mulSupport_subset]
    exact fun v hv => Finset.mem_union_right _ ((hU v).2 fun e => hv (congrFun e s))
  filter_upwards [phase_mul ⟨da, a0⟩ prod, phase_prod (T ∪ U) fun v => (mono v).1] with t h1 h2
  simp only [h1, h2, (mono _).2, Finset.sum_neg_distrib]
  rw [← Finset.sum_subset Finset.subset_union_left fun v _ hv => by simp [hT v hv]]
  ring

variable (E) in
abbrev trivialForm : Cusp E (Fin 1) := (AutomorphicRepresentationsGL.Hecke.one E).cusp

theorem hasSatake_trivial (v : Place E) : HasSatake v (trivialForm E) {1} := ⟨_, AutomorphicTensorProduct.one_hecke BaseChangeAndInduction.Main.glob v, rfl⟩

theorem HasSatake.standard (h : HasSatake v π Y) (hn : 0 < n) : HasRoots (factor v π (trivialForm E)).1 Y := by
  simpa [product, Multiset.bind_singleton Y fun z => z] using
    HasSatake.hasRoots (Z := fun _ => Y) (Z' := fun _ => {1}) h (hasSatake_trivial v) hn one_pos

theorem exists_standard_factor (v : Place E) (π : Cusp E (Fin n)) (hn : 0 < n) : ∃ Pd, ∃ c ≠ (0 : ℂ),
    AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.loc v) (LocalCoefficients.chr (WeilDeligneTheory.ptV E v) 1) (ψv v) (factor v π (trivialForm E)).1 Pd
      fun s => c * (SymplecticTransfer.qv v : ℂ) ^ (-((factor v π (trivialForm E)).2 * s)) := by
  obtain ⟨Pd, c, ne, h⟩ := exists_factor v π (trivialForm E) hn one_pos
  have k := (BaseChangeAndInduction.SupportCharacterSeparation.LE_loc_iff_GD_localComponent BaseChangeAndInduction.Main.glob hn one_pos).1 h
  rw [BaseChangeAndInduction.Ar.localClass_one₂] at k
  exact ⟨Pd, c, ne, BaseChangeAndInduction.G.IsClassRankinSelbergData.any (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π v) (BaseChangeAndInduction.good_chr continuous_const) k⟩

theorem norm_le_one (hn : 0 < n) (u : π.Unitary) (almost : ∀ᶠ v in cofinite, HasSatake v π (Z v)) (rh : ObeysRiemann Z)
    (roots : HasRoots (factor v π (trivialForm E)).1 Y) : ∀ z ∈ Y, ‖z‖ ≤ 1 := by
  intro z hz
  by_contra! large
  have ne : z ≠ 0 := norm_pos_iff.1 (one_pos.trans large)
  obtain ⟨s, hs⟩ := BaseChangeAndInduction.SupportCharacterSeparation.ex_s v (inv_ne_zero ne)
  have zero : evq v (factor v π (trivialForm E)).1 s = 0 :=
    (roots _).trans (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨z, hz, by simp [hs, ne]⟩))
  have pos : 0 < s.re := by
    have := inv_lt_one_of_one_lt₀ large
    rw [← norm_inv, ← hs, residueCard_cpow, Complex.norm_exp] at this
    simpa [log_residueCard_pos v] using this
  have lt : s.re < 1 / 2 := not_le.1 fun le =>
    let ⟨_, _, _, h⟩ := exists_standard_factor v π hn
    ((BaseChangeAndInduction.Main.exponentBounds_holds E n π v hn u).2.2 1 _ _ _ continuous_const (by simp) h s le).1 zero
  choose Pd c _ data using fun v => exists_factor v π (trivialForm E) hn one_pos
  obtain ⟨entire, pole⟩ := RankinSelbergTheory.Main.ent E n 1 π _ _ _ _ hn one_pos u BaseChangeAndInduction.Ar.one_unitary data
  obtain ⟨f, Q, df, dQ, l, Q0⟩ : ∃ f Q, Differentiable ℂ f ∧ Differentiable ℂ Q ∧ RankinSelbergTheory.HasEulerProductFarRight (fun v => (factor v π (trivialForm E)).1) Q f ∧ Q s ≠ 0 := by
    by_cases! h : ∃ t, RankinSelbergTheory.Du π (trivialForm E) t
    · obtain ⟨f, df, -, -, l⟩ := pole _ h.choose_spec
      exact ⟨f, _, df, by fun_prop, l, ne_of_apply_ne Complex.re (by simp; linarith)⟩
    · obtain ⟨f, df, -, l⟩ := entire h
      exact ⟨f, 1, df, differentiable_const 1, l, one_ne_zero⟩
  exact lt.ne (re_eq_of_obeysRiemann (factor_eval_zero hn one_pos) df dQ l rh (almost.mono fun _ h => h.standard hn) pos Q0 zero)

end FontaineMazurTheory.Automorphy.Completion.Equations
