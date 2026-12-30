import Gln.Reciprocity.FontaineMazur.Automorphy.FunctionalEquations.Global
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.SupportCounts

open NumberField
open scoped Classical

namespace FontaineMazurTheory.Automorphy.Completion.Equations

open AutomorphicRepresentationsGL (Cusp evq)
open AutomorphicTensorProduct (localComponentClass ψv)
open LocalHarmonicAnalysis.LinkedSegments (supp)

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {n : ℕ} {v : Place E} {π : Cusp E (Fin n)} {Y : Multiset ℂ}

private theorem count_le_order (Y : Multiset ℂ) {f g : ℂ → ℂ} {s y : ℂ} (hf : AnalyticAt ℂ f s) (hg : AnalyticAt ℂ g s)
    (hy : y * f s = 1) : ((Y.count y : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun s => g s * (Y.map (1 - · * f s)).prod) s := by
  induction Y using Multiset.induction generalizing g with
  | empty => simpa using hg.meromorphicOrderAt_nonneg
  | cons z Y ih =>
    have lin (z : ℂ) : AnalyticAt ℂ (fun s => 1 - z * f s) s := by fun_prop
    have rest (Y : Multiset ℂ) : AnalyticAt ℂ (fun s => (Y.map (1 - · * f s)).prod) s :=
      Y.induction (by simpa using analyticAt_const) fun z Y h => by simpa using (lin z).fun_mul h
    simp only [Multiset.map_cons, Multiset.prod_cons, mul_left_comm (g _)]
    refine le_of_le_of_eq ?_ (meromorphicOrderAt_mul (lin z).meromorphicAt (hg.fun_mul (rest Y)).meromorphicAt).symm
    rw [Multiset.count_cons, add_comm, Nat.cast_add, WithTop.coe_add]
    refine add_le_add ?_ (ih hg)
    split_ifs with e
    · have := (lin z).analyticOrderAt_ne_zero.2 (by rw [← e, hy, sub_self])
      rw [(lin z).meromorphicOrderAt_eq]
      generalize analyticOrderAt (fun s => 1 - z * f s) s = k at this
      cases k with
      | top => simp
      | coe k => exact WithTop.coe_le_coe.2 (Nat.cast_le.2 (Nat.one_le_iff_ne_zero.2 (mod_cast this)))
    · exact (lin z).meromorphicOrderAt_nonneg

theorem count_le_count_supp (hn : 0 < n) (u : π.Unitary) (roots : HasRoots (factor v π (trivialForm E)).1 Y) {z : ℂ}
    (hz : 0 ≤ z.re) : Y.count ((SymplecticTransfer.qv v : ℂ) ^ (-z)) ≤ (supp (localComponentClass π v)).count (BaseChangeAndInduction.ch (BaseChangeAndInduction.nu _ z)) := by
  obtain ⟨Pd, c, -, data⟩ := exists_factor v π (trivialForm E) hn one_pos
  obtain ⟨good, generic, psi, rank, -⟩ := BaseChangeAndInduction.Main.glob E n π v hn
  obtain ⟨good', generic', -, rank', -⟩ := BaseChangeAndInduction.Main.glob E 1 (trivialForm E) v one_pos
  obtain ⟨formula, -, same⟩ := BaseChangeAndInduction.g_all.1 (WeilDeligneTheory.ptV E v) n 1 _ _ _ hn one_pos psi good good' generic generic'
  have order := (same.order (-z)).trans
    ((BaseChangeAndInduction.g_all.2.2.1 _ _ _ _ psi (BaseChangeAndInduction.allCuspidal_support (hn.trans_eq rank.symm)) (BaseChangeAndInduction.allCuspidal_support (one_pos.trans_eq rank'.symm))).1 (-z))
  have ne : evq v Pd (1 - -z) ≠ 0 :=
    ((BaseChangeAndInduction.Main.exponentBounds_holds E n π v hn u).2.1 1 _ _ _ _ one_pos BaseChangeAndInduction.Ar.one_unitary data _ (by simpa)).2
  have le := count_le_order Y (f := fun s => (SymplecticTransfer.qv v : ℂ) ^ (-s)) (s := -z) (y := (SymplecticTransfer.qv v : ℂ) ^ (-z))
    (g := fun s => c * (SymplecticTransfer.qv v : ℂ) ^ (-((factor v π (trivialForm E)).2 * s)) / evq v Pd (1 - s))
    (by simp only [residueCard_cpow]; fun_prop) (.div (by simp only [residueCard_cpow]; fun_prop)
      (((BaseChangeAndInduction.G.differentiable_evalQPow (x := WeilDeligneTheory.ptV E v) Pd).comp (differentiable_id.const_sub 1)).analyticAt _) ne)
    (by simp [residueCard_cpow, ← Complex.exp_add])
  have count := TotallyRealFunctoriality.QuadraticStepLifting.supportCount_trivial_eq_count (supp (localComponentClass π v)) (-z)
  rw [neg_neg] at count
  refine le_of_le_of_eq (Int.ofNat_le.1 ((WithTop.coe_le_coe.1 (le.trans_eq (.trans ?_ order))).trans
    (sub_le_self _ (Int.natCast_nonneg _)))) count
  congr 1; funext s
  rw [← roots, div_mul_eq_mul_div]
  exact (formula _ _ _ data s).symm

theorem hasSatake_of_hasRoots (hn : 0 < n) (u : π.Unitary) (roots : HasRoots (factor v π (trivialForm E)).1 Y)
    (card : Y.card = n) (unit : ∀ y ∈ Y, ‖y‖ = 1) : HasSatake v π Y := by
  choose! z hz using fun y (hy : y ∈ Y) => BaseChangeAndInduction.SupportCharacterSeparation.ex_s v (norm_ne_zero_iff.1 ((unit y hy).trans_ne one_ne_zero))
  have re (y) (hy : y ∈ Y) : (z y).re = 0 := by
    have := (congrArg norm (hz y hy)).trans (unit y hy)
    rw [residueCard_cpow, Complex.norm_exp, Real.exp_eq_one_iff, Complex.re_ofReal_mul] at this
    exact neg_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (log_residueCard_pos v).ne')
  obtain ⟨-, -, -, rank, -, -, -, -, -, hecke, spherical, -⟩ := BaseChangeAndInduction.Main.glob E n π v hn
  have pos := hn.trans_eq rank.symm
  have eq : Y.map (fun y => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu _ (z y))) = supp (localComponentClass π v) := by
    refine Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.2 fun χ => ?_) ?_
    · by_cases mem : χ ∈ Y.map fun y => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu _ (z y))
      swap; · simp only [Multiset.count_eq_zero_of_notMem mem, zero_le]
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 mem
      rw [Multiset.count_map_eq_count (fun y => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV E v) (z y))) Y
        (fun a ha b hb e => (hz a ha).symm.trans ((BaseChangeAndInduction.CuspFormLocalComponents₂.qPow_eq_of_charClass_eq e).trans (hz b hb))) y hy]
      simpa only [hz y hy] using count_le_count_supp hn u roots (re y hy).ge
    · refine le_of_le_of_eq ?_ ((BaseChangeAndInduction.rk_supp pos).trans (rank.trans (by simp [card])))
      simpa [BaseChangeAndInduction.rk] using Multiset.sum_map_le_sum_map (fun _ => 1) LocalHarmonicAnalysis.LinkedSegments.dm fun a ha => (BaseChangeAndInduction.allCuspidal_support pos a ha).pos
  obtain ⟨sph, sat⟩ := spherical (Y.map z) (by rw [← eq, Multiset.map_map]; rfl) (by simp +contextual [re])
  obtain ⟨α, hα, e⟩ := (hecke sph).1
  exact ⟨α, hα, by rw [← e, sat, Multiset.map_map]; exact (Multiset.map_congr rfl hz).trans Y.map_id'⟩

end FontaineMazurTheory.Automorphy.Completion.Equations
