import Gln.Results.AllFields.LawsOfLifts.Statement
import Gln.Results.Clauses.AutomorphicForms.Functoriality.Main
import Gln.Results.Clauses.AutomorphicForms.Functoriality.FormalProperties
import Gln.Results.Clauses.AutomorphicForms.Functoriality.PowerEigenvalues
import Gln.Results.Clauses.GaloisRepresentations.LGroup.CliffordTheory
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.SatakeParameters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise

noncomputable section
namespace SectionsAndComplements.Close.LawsOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.FunctorialOperations MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob dualI twI satI)
open PowerSeries (coeff)
namespace PowerSums

theorem roots_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {s} : M.charpoly.roots = s ↔ ∀ j : ℕ, (M ^ j).trace = (s.map (· ^ j)).sum := by
  simp only [trace_eq_sum_roots_charpoly, Projector.Image.roots_pow]
  exact ⟨fun e _ => e ▸ rfl, AutomorphicRepresentationsGL.psum_inj⟩

theorem exists_roots {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ∃ α : Fin n → ℂ, M.charpoly.roots = Finset.univ.val.map α := by
  have c : M.charpoly.roots.card = n := by rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin]
  generalize M.charpoly.roots = s at c
  obtain ⟨l⟩ := s
  obtain rfl : l.length = n := c
  exact ⟨l.get, ((Fin.univ_val_map _).trans (congrArg _ (List.ofFn_get l))).symm⟩

theorem sum_tens {f : ℂ → ℂ} (mul : ∀ a b, f (a * b) = f a * f b) (s t : Multiset ℂ) : ((AutomorphicTensorProduct.tens s t).map f).sum = (s.map f).sum * (t.map f).sum := by
  simp only [AutomorphicTensorProduct.tens, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, Function.comp_def, mul, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]

variable {k : Fld} [NumberField k]

theorem satake_isobaric_finset_sum {ι : Type} (S : Finset ι) (Y : ι → Isob k) (v) : satI (∑ i ∈ S, Y i) v = ∑ i ∈ S, satI (Y i) v :=
  map_sum (⟨⟨fun A => satI A v, rfl⟩, fun _ _ => Multiset.add_bind ..⟩ : Isob k →+ Multiset ℂ) Y S

theorem named {P : ∀ {n m : ℕ}, (GL (Fin n) ℂ →* GL (Fin m) ℂ) → Prop} (F : Multiset ℂ → ℂ) (A : Isob k) {m₀ d} (N : Named (AutomorphicTensorProduct.rank A) m₀ d P)
    (tr : ∀ m (r : GL (Fin (AutomorphicTensorProduct.rank A)) ℂ →* GL (Fin m) ℂ) g, P r → (r g).val.trace = F g.val.charpoly.roots) :
    (∃! Y, IsLiftAlongRepWith P A Y) ∧ ∀ Y, IsLiftAlongRepWith P A Y ↔ ∀ᶠ v in cofinite, ∀ j : ℕ, F ((satI A v).map (· ^ j)) = ((satI Y v).map (· ^ j)).sum := by
  have L := exactLifts.2.2.2.2.2.1
  obtain ⟨G, h⟩ := Formal.exists_has (A := A) rfl
  have key (m) (r : _ →* GL (Fin m) ℂ) (p : P r) (Y) : IsLift r A Y ↔ ∀ᶠ v in cofinite, ∀ j : ℕ, F ((satI A v).map (· ^ j)) = ((satI Y v).map (· ^ j)).sum :=
    (Formal.lift_iff h st_alg L (N.2 m r p).2.1 rfl Y).trans (eventually_congr (h.mono fun v e => roots_iff.trans (forall_congr' fun j => by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, tr _ r _ p, Units.val_pow_eq_pow_val, Projector.Image.roots_pow, e])))
  obtain ⟨r, p⟩ := N.1
  have iff (Y) : IsLiftAlongRepWith P A Y ↔ IsLift r A Y := ⟨fun ⟨m, r', p', y⟩ => (key _ r p Y).2 ((key m r' p' Y).1 y), fun y => ⟨_, r, p, y⟩⟩
  exact ⟨(existsUnique_congr iff).2 (L k _ _ r A (N.2 _ r p).2.1 rfl).2.2.2.1, fun Y => (iff Y).trans (key _ r p Y)⟩

theorem exponential {P : ℕ → ∀ {n m : ℕ}, (GL (Fin n) ℂ →* GL (Fin m) ℂ) → Prop} (φ : ℂ → PowerSeries ℂ) {m₀ : ℕ → ℕ → ℕ} (N : ∀ n d, Named n (m₀ n d) d (P d))
    (tr : ∀ d n m (r : GL (Fin n) ℂ →* GL (Fin m) ℂ) g α, P d r → g.val.charpoly.roots = Finset.univ.val.map α → (r g).val.charpoly.roots.sum = coeff d (∏ i : Fin n, φ (α i))) :
    IsExponential P := fun k _ d A => by
  have key (d) (A : Isob k) := named (P := P d) (fun s => coeff d (s.map φ).prod) A (N _ d) fun m r g p => by
    obtain ⟨α, e⟩ := exists_roots g.val
    rw [trace_eq_sum_roots_charpoly, tr d _ m r g α p e, e, Multiset.map_map]
    rfl
  refine ⟨(key d A).1, fun A' X X' Z h => ((key d _).2 _).2 ?_⟩
  filter_upwards [(eventually_all_finset (Finset.range (d + 1))).2 fun i _ =>
    (((key i A).2 _).1 (h i).1).and ((((key (d - i) A').2 _).1 (h (d - i)).2.1).and (h i).2.2.weak)] with v e j
  rw [BaseChangeAndInduction.isobaricSatake_add₅, Multiset.map_add, Multiset.map_add, Multiset.prod_add, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, satake_isobaric_finset_sum, Transfer.multiset_map_finset_sum₃,
    Multiset.sum_sum]
  exact Finset.sum_congr rfl fun i m => by rw [(e i m).2.2, sum_tens (f := (· ^ j)) fun a b => mul_pow a b j, ← (e i m).1, ← (e i m).2.1]

theorem symmetric {n : ℕ} (d : ℕ) (α : Fin n → ℂ) : ∑ t : Sym (Fin n) d, (t.val.map α).prod = coeff d (∏ i, PowerSeries.mk (α i ^ ·)) := by
  rw [PowerSeries.coeff_prod]
  refine Finset.sum_bij (fun t _ => t.val.toFinsupp) (fun t _ => Finset.mem_finsuppAntidiag.2 ⟨(Multiset.sum_count_eq_card fun _ _ => Finset.mem_univ _).trans t.2, Finset.subset_univ _⟩)
    (fun _ _ _ _ e => Subtype.ext (Multiset.toFinsupp.injective e)) (fun l m => ⟨⟨l.toMultiset, (Finsupp.card_toMultiset l).trans (Finset.mem_finsuppAntidiag'.1 m).1⟩,
      Finset.mem_univ _, l.toMultiset_toFinsupp⟩) fun t _ => ?_
  simp only [PowerSeries.coeff_mk, Multiset.toFinsupp_apply, Finset.prod_multiset_map_count]
  exact Finset.prod_subset (Finset.subset_univ _) fun i _ m => by rw [Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.2 m), pow_zero]

theorem exterior {n : ℕ} (d : ℕ) (α : Fin n → ℂ) : ∑ t ∈ Finset.univ.powersetCard d, ∏ i ∈ t, α i = coeff d (∏ i, (1 + PowerSeries.C (α i) * PowerSeries.X)) := by
  simp only [Finset.prod_one_add, Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, Finset.powersetCard_eq_filter,
    Finset.sum_filter, mul_ite, mul_one, mul_zero, eq_comm]

theorem adjoint {n m : ℕ} (r : GL (Fin n) ℂ →* GL (Fin m) ℂ) (g) (p : IsAdjoint r) :
    (r g).val.trace = if 0 < n then g.val.charpoly.roots.sum * (g.val.charpoly.roots.map (·⁻¹)).sum - 1 else 0 := by
  split_ifs with pos
  · obtain ⟨α, e⟩ := exists_roots g.val
    have := congrArg Multiset.sum ((eigenvalues st_alg examples n m 0 r g α e).2.2 p pos)
    rw [Multiset.sum_cons] at this
    rw [trace_eq_sum_roots_charpoly, eq_sub_iff_add_eq', this, e, Multiset.map_map]
    simp only [div_eq_mul_inv]
    exact (Fintype.sum_prod_type' fun i j => α i * (α j)⁻¹).trans (Finset.sum_mul_sum _ _ α fun i => (α i)⁻¹).symm
  · obtain rfl := Nat.eq_zero_of_not_pos pos
    obtain rfl : m = 0 := ((examples 0 0).2.2.2 m r p).1
    rfl

end PowerSums
open PowerSums

theorem powers : Powers := by
  have ei := eigenvalues st_alg examples
  refine ⟨exponential (fun a => .mk (a ^ ·)) (fun n d => (examples n d).1) fun d n m r g α p e => (congrArg _ ((ei n m d r g α e).1 p)).trans (symmetric d α),
    exponential (fun a => 1 + PowerSeries.C a * PowerSeries.X) (fun n d => (examples n d).2.1) fun d n m r g α p e => (congrArg Multiset.sum ((ei n m d r g α e).2.1 p)).trans (exterior d α), fun k _ A => ?_⟩
  have key (A : Isob k) := named (P := IsAdjoint) (fun s => if 0 < AutomorphicTensorProduct.rank A then s.sum * (s.map (·⁻¹)).sum - 1 else 0) A (examples _ 0).2.2 fun _ => PowerSums.adjoint
  refine ⟨(key A).1, fun A' X X' Z a a' x x' z => ((key _).2 _).2 ?_⟩
  filter_upwards [((key _).2 _).1 x, ((key _).2 _).1 x', z.weak, BaseChangeAndInduction.ae_dual compatibilityPrerequisites_holds.inn.glob A', BaseChangeAndInduction.ae_dual compatibilityPrerequisites_holds.inn.glob Z] with v x x' z d d' j
  have i (a b : ℂ) : (a * b)⁻¹ ^ j = a⁻¹ ^ j * b⁻¹ ^ j := by rw [mul_inv, mul_pow]
  rw [ite_eq_left (GlobalCorrespondence₂.rank_pos.2 fun e => a (add_eq_zero.1 e).1), ← Multiset.singleton_add]
  simp only [BaseChangeAndInduction.isobaricSatake_add₅, Multiset.map_add, Multiset.sum_add, ← x j, ← x' j, GlobalCorrespondence₂.rank_pos.2 a, GlobalCorrespondence₂.rank_pos.2 a', ite_true, CliffordTheory.sat_one, d', z, d, Multiset.map_map, Function.comp_def,
    sum_tens (f := (·⁻¹ ^ j)) i, sum_tens (f := (· ^ j)) fun a b => mul_pow a b j, inv_inv, ← inv_pow, Multiset.map_singleton, Multiset.sum_singleton, one_pow]
  ring

end SectionsAndComplements.Close.LawsOfLifts
