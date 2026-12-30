import Gln.Results.AllFields.MackeyObstruction.Steps
import Gln.Results.AllFields.MackeyObstruction.CliffordCounting

set_option autoImplicit false

open NumberField Multiset
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.Gu
open MainClauses.ArithmeticGeometry.DescentOverNumberFields
namespace Clif
variable {rec : LocalCorrespondence.Rec} (L : Laws rec) (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

def act : Gal(K/F) →* Equiv.Perm (CuspidalRepresentation K) := (L.extension F K).action.choose
def BaseChangeHom₂ : Sum F →+ Sum K := hom (bc rec K) (L.extension F K).baseChange_map_add
def AutomorphicInductionHom : Sum K →+ Sum F := hom (ai rec F) (L.extension F K).compatible_with_add
variable {K} in
def orb (π : CuspidalRepresentation K) : Sum K := (Finset.univ.image fun g => act L F K g π).val
variable {F K}

theorem rank_one (π : CuspidalRepresentation K) : rank {π} = π.1.1 := by simp [rank]
theorem rank_smul (m : ℕ) (B : Sum K) : rank (m • B) = m * rank B := by simp [rank, Multiset.map_nsmul, sum_nsmul]

omit [NumberField F] in
theorem invariant_iff (M : IntermediateField F K) (B : Sum K) : IsInvariant rec M B ↔ ∀ g ∈ M.fixingSubgroup, IsConjugate rec g B B :=
  ⟨fun h g m => h (M.fixingSubgroupEquiv ⟨g, m⟩), fun h g => h (g.restrictScalars F) fun x => g.commutes x⟩

theorem conj (g : Gal(K/F)) (B B' : Sum K) : IsConjugate rec g B B' ↔ B' = B.map (act L F K g) := ((L.extension F K).action.choose_spec g).1 B B'
theorem conj_one (g : Gal(K/F)) (π π' : CuspidalRepresentation K) : IsConjugate rec g {π} {π'} ↔ π' = act L F K g π := (conj L ..).trans singleton_inj
theorem act_mul (g : Gal(K/F)) (B B' : Sum K) : mul rec (B.map (act L F K g)) (B'.map (act L F K g)) = (mul rec B B').map (act L F K g) :=
  ((L.extension F K).action.choose_spec g).2.1 B B'
theorem act_rank (g : Gal(K/F)) (π : CuspidalRepresentation K) : (act L F K g π).1.1 = π.1.1 ∧ (IsFinite rec π → IsFinite rec (act L F K g π)) := ((L.extension F K).action.choose_spec g).2.2 π
theorem orbit_eq (π : CuspidalRepresentation K) : orbit rec F π = Set.range fun g => act L F K g π := Set.ext fun _ => exists_congr fun _ => (conj_one L ..).trans eq_comm
theorem count_act {B : Sum K} : IsInvariant rec F B ↔ ∀ g π, B.count (act L F K g π) = B.count π := forall_congr' fun _ => (conj L ..).trans (map_eq_iff ..)
theorem mem_orb {π π' : CuspidalRepresentation K} : π' ∈ orb L F π ↔ π' ∈ orbit rec F π := by simp [orb, orbit_eq L]
theorem self_mem (π : CuspidalRepresentation K) : π ∈ orb L F π := Finset.mem_image.2 ⟨1, Finset.mem_univ _, by simp⟩

theorem eq_orb {π : CuspidalRepresentation K} {m : ℕ} {B : Sum K} : (∀ π', B.count π' = if π' ∈ orbit rec F π then m else 0) ↔ B = m • orb L F π := by
  simp only [ext, count_nsmul, count_eq_of_nodup (show (orb L F π).Nodup from Finset.nodup _), mem_orb, mul_ite, mul_one, mul_zero]

theorem rank_orb (π : CuspidalRepresentation K) : rank (orb L F π) = (orbit rec F π).ncard * π.1.1 := by
  have e : orbit rec F π = Finset.univ.image fun g => act L F K g π := by simp [orbit_eq L]
  rw [e, Set.ncard_coe_finset]
  refine Finset.sum_const_nat fun ρ m => ?_
  obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 m
  exact (act_rank L g π).1

theorem orb_eq {π : CuspidalRepresentation K} (h : IsInvariant rec F {π}) : orb L F π = {π} :=
  congrArg Finset.val (Finset.eq_singleton_iff_unique_mem.2 ⟨self_mem L π, fun _ m => let ⟨g, _, e⟩ := Finset.mem_image.1 m; e.symm.trans ((conj_one L ..).1 (h g)).symm⟩)

theorem isBaseChange_iff_baseChangeHom_eq {A : Sum F} {B : Sum K} : IsBaseChange rec A B ↔ BaseChangeHom₂ L F K A = B := ((L.extension F K).bc_iff ..).trans eq_comm
theorem isInvariant_baseChange (A : Sum F) : IsInvariant rec F (BaseChangeHom₂ L F K A) := (((L.descents F).2 K).kind A _ ((isBaseChange_iff_baseChangeHom_eq L).2 rfl)).1
theorem frobenius (τ : CuspidalRepresentation F) (π : CuspidalRepresentation K) : (BaseChangeHom₂ L F K {τ}).count π = (AutomorphicInductionHom L F K {π}).count τ := (L.extension F K).frobenius τ π
theorem stages (M : IntermediateField F K) (B : Sum K) : AutomorphicInductionHom L F M (AutomorphicInductionHom L M K B) = AutomorphicInductionHom L F K B := ((L.extension F K).tower M fun _ => rfl).2 B

variable [N : IsGalois F K]

theorem clifford {π : CuspidalRepresentation K} {τ : CuspidalRepresentation F} (m : τ ∈ AutomorphicInductionHom L F K {π}) : BaseChangeHom₂ L F K {τ} = (AutomorphicInductionHom L F K {π}).count τ • orb L F π := by
  rw [← count_ne_zero, ← frobenius, count_ne_zero] at m
  rw [← frobenius]
  exact (eq_orb L).1 fun ρ => ((((((L.descents F).2 K).clifford N π).2.2.1 τ _ _ ((isBaseChange_iff_baseChangeHom_eq L).2 rfl) (((L.extension F K).predicate_iff_characterization ..).2 rfl)).2 m).1 ρ).trans
    (if_congr .rfl rfl rfl)

theorem rank_over {π : CuspidalRepresentation K} (τ : CuspidalRepresentation F) (m : τ ∈ AutomorphicInductionHom L F K {π}) : τ.1.1 = (AutomorphicInductionHom L F K {π}).count τ * rank (orb L F π) := by
  rw [← rank_smul, ← clifford L m]
  exact (((L.extension F K).rank_base_change _).trans (rank_one τ)).symm

theorem baseChange_eq_smul_orbit {π : CuspidalRepresentation K} {A : Sum F} (h : A ⊆ AutomorphicInductionHom L F K {π}) : BaseChangeHom₂ L F K A = (A.map ((AutomorphicInductionHom L F K {π}).count ·)).sum • orb L F π := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons τ A ih => rw [map_cons, sum_cons, add_smul, ← singleton_add, _root_.map_add, clifford L (cons_subset.1 h).1, ih (cons_subset.1 h).2]

theorem fibre (π : CuspidalRepresentation K) (m : ℕ) (A : Sum F) : IsBaseChange rec A (m • orb L F π) ↔ Over (AutomorphicInductionHom L F K {π}) m A := by
  refine (isBaseChange_iff_baseChangeHom_eq L).trans ⟨fun e => ?_, fun h => h.2 ▸ baseChange_eq_smul_orbit L h.1⟩
  have h : A ⊆ AutomorphicInductionHom L F K {π} := fun τ n => by
    obtain ⟨ρ, r⟩ := exists_mem_of_ne_zero (s := BaseChangeHom₂ L F K {τ}) fun z =>
      ((L.field F).pos τ).ne ((congrArg rank z).symm.trans (((L.extension F K).rank_base_change _).trans (rank_one τ)))
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 (mem_of_mem_nsmul (e ▸ mem_of_le (mono _ (singleton_le.2 n)) r))
    rwa [← count_ne_zero, (count_act L).1 (isInvariant_baseChange L _), frobenius, count_ne_zero] at r
  have := congrArg (count π) ((baseChange_eq_smul_orbit L h).symm.trans e)
  rw [count_nsmul, count_nsmul] at this
  exact ⟨h, Nat.eq_of_mul_eq_mul_right (count_pos.2 (self_mem L π)) this⟩

end Clif
open Clif

theorem st_clifford : St_clifford := fun rec L F K _ _ _ _ _ _ => by
  have s (π : CuspidalRepresentation K) : ∃ M : IntermediateField F K, (∀ M', IsStabiliser rec π M' ↔ M' = M) ∧ IsInvariant rec M {π} ∧ (orbit rec F π).ncard = Module.finrank F M := by
    obtain ⟨M, h, n⟩ := stabiliser (act L F K) π
    simp only [← conj_one] at h
    exact ⟨M, h, (invariant_iff ..).2 fun g => ((h M).2 rfl g).2, orbit_eq L (F := F) π ▸ n⟩
  have := (L.field F).one.nonempty
  refine ⟨s, fun π M m B h b => ?_, fun τ π₀ χ π m t i p => ?_⟩
  · obtain ⟨M', u, i, n⟩ := s π
    obtain rfl := (u M).1 h
    obtain rfl := (eq_orb L).1 b
    have := (L.field M).one.nonempty
    obtain ⟨e, he⟩ := bijection (AutomorphicInductionHom L F M) (·.1.1) (L.field F).pos _ (stages L M {π}) (by rw [rank_orb, n]; exact Nat.mul_pos Module.finrank_pos ((L.field K).pos π))
      (fun ξ x => ((L.extension F M).rank_automorphicInduction₂ _).trans (by rw [rank_one, rank_over L ξ x, orb_eq L i, rank_orb, n, rank_one]; ring)) (rank_over L) m
      (fun A => orb_eq L i ▸ fibre L π m A : ∀ A : Sum M, IsBaseChange rec A (m • {π}) ↔ _) (fibre L π m)
    exact ⟨e, fun A => ⟨((L.extension F M).predicate_iff_characterization ..).2 (he A).1, (he A).2⟩⟩
  · replace p := ((L.field K).mul_iff ..).1 p
    replace t := (isBaseChange_iff_baseChangeHom_eq L).1 t
    have j : IsInvariant rec F {π} := fun g => by
      rw [conj L, p, ← act_mul, ← (conj L ..).1 (i g), ← t, ← (conj L ..).1 (isInvariant_baseChange L _ g)]
    have r : rank {π} = rank {τ} * rank {χ} := by
      rw [p, (L.field K).rank_mul, ← t]
      exact congrArg (· * _) ((L.extension F K).rank_base_change _)
    obtain ⟨e, he⟩ := bijection (hom (mul rec {τ}) fun _ _ => by simp only [(L.field F).comm {τ}, (L.field F).add_mul]) (·.1.1) (L.field F).pos (AutomorphicInductionHom L F K {χ}) (Y := AutomorphicInductionHom L F K {π})
      (by rw [p, ← t]; exact ((L.extension F K).projection ..).symm) (by rw [orb_eq L j, rank_one]; exact (L.field K).pos π)
      (fun ξ x => ((L.field F).rank_mul ..).trans (by rw [rank_one ξ, rank_over L ξ x, orb_eq L i, orb_eq L j, r]; ring)) (rank_over L) m
      (fun A => orb_eq L i ▸ fibre L χ m A : ∀ A : Sum F, IsBaseChange rec A (m • {χ}) ↔ _) (fun A => orb_eq L j ▸ fibre L π m A : ∀ A : Sum F, IsBaseChange rec A (m • {π}) ↔ _)
    exact ⟨e, fun A => ⟨((L.field F).mul_iff ..).2 (he A).1, (he A).2⟩⟩

end SectionsAndComplements.Close.Gu
