import Gln.Results.AllFields.MackeyObstruction.CliffordCorrespondence

set_option autoImplicit false

open NumberField Multiset
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.Gu
open MainClauses.ArithmeticGeometry.DescentOverNumberFields
namespace Clif
variable {rec : LocalCorrespondence.Rec} (L : Laws rec) {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem descends_iff {B : Sum K} : Descends rec F B ↔ B ∈ AddMonoidHom.mrange (BaseChangeHom₂ L F K) := exists_congr fun _ => isBaseChange_iff_baseChangeHom_eq L

theorem orbit_act (g : Gal(K/F)) (π : CuspidalRepresentation K) : orbit rec F (act L F K g π) = orbit rec F π := by rw [orbit_eq L, orbit_eq L, range_eq]

theorem orbit_eq_iff {π π' : CuspidalRepresentation K} : orbit rec F π' = orbit rec F π ↔ π' ∈ orb L F π :=
  ⟨fun e => (mem_orb L).2 (e ▸ (mem_orb L).1 (self_mem L π')), fun m => by
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 m
    exact orbit_act ..⟩

theorem part {B : Sum K} (i : IsInvariant rec F B) (π : CuspidalRepresentation K) : B.filter (orbit rec F · = orbit rec F π) = B.count π • orb L F π :=
  (eq_orb L).1 fun ρ => by
    rw [count_filter]
    refine if_ctx_congr ((orbit_eq_iff L).trans (mem_orb L)) (fun m => ?_) fun _ => rfl
    obtain ⟨g, rfl⟩ := orbit_eq L (F := F) π ▸ m
    exact (count_act L).1 i g π

theorem orbits (S : AddSubmonoid (Sum K)) {B : Sum K} (i : IsInvariant rec F B) (h : ∀ π, B.count π • orb L F π ∈ S) : B ∈ S :=
  fibres (orbit rec F) (· ∈ S) S.zero_mem (fun _ _ => S.add_mem) B fun π => part L i π ▸ h π

theorem orb_act (g : Gal(K/F)) (π : CuspidalRepresentation K) : orb L F (act L F K g π) = orb L F π :=
  congrArg Finset.val (Finset.coe_injective (by simpa using range_eq _ g π))

theorem map_orb (g : Gal(K/F)) (π : CuspidalRepresentation K) : (orb L F π).map (act L F K g) = orb L F π :=
  ((map_eq_iff ..).2 fun ρ => by simp only [count_eq_of_nodup (show (orb L F π).Nodup from Finset.nodup _), ← orbit_eq_iff, orbit_act]).symm

theorem isotypic [IsGalois F K] {π : CuspidalRepresentation K} (i : IsInvariant rec F {π}) (A : Sum F) : (BaseChangeHom₂ L F K A).count π • {π} ∈ AddMonoidHom.mrange (BaseChangeHom₂ L F K) := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons τ A ih =>
    rw [← singleton_add, _root_.map_add, count_add, add_smul, frobenius]
    refine add_mem ?_ ih
    by_cases m : τ ∈ AutomorphicInductionHom L F K {π}
    · exact ⟨_, orb_eq L i ▸ clifford L m⟩
    · simp [m]

end Clif
open Clif

theorem st_onSums : St_onSums := fun rec L C F K _ _ _ _ _ N => by
  have c := C F K N
  refine ⟨fun B => ⟨fun d => ?_, fun ⟨i, h⟩ => (descends_iff L).2 (orbits L _ i fun π => ?_)⟩, ?_, fun χ B Y r i p d g => ?_⟩
  · obtain ⟨A, rfl⟩ := (descends_iff L).1 d
    refine ⟨isInvariant_baseChange L A, fun π M h => (descends_iff L).2 ?_⟩
    rw [show BaseChangeHom₂ L F K A = BaseChangeHom₂ L M K (BaseChangeHom₂ L F M A) from (((L.extension F K).tower M fun _ => rfl).1 A).symm]
    exact isotypic L ((invariant_iff ..).2 fun g => (h g).2) _
  · obtain ⟨M, u, -⟩ := c.stabiliser π
    obtain ⟨A, a⟩ := h π M ((u M).2 rfl)
    obtain ⟨e, -⟩ := c.correspondence π M _ _ ((u M).2 rfl) ((eq_orb L).2 rfl)
    exact ⟨_, (isBaseChange_iff_baseChangeHom_eq L).1 (e ⟨A, a⟩).2⟩
  · obtain ⟨χ, e, q⟩ := family (act L F K) (fun ρ χ => IsFinite rec χ ∧ ∃ (M : IntermediateField F K) (τ : CuspidalRepresentation M),
        (orbit rec F ρ).ncard = Module.finrank F M ∧ τ.1.1 = ρ.1.1 ∧ BaseChangeHom₂ L M K {τ} = mul rec {ρ} {χ}) fun ρ => by
      obtain ⟨M, u, i, n⟩ := c.stabiliser ρ
      obtain ⟨χ, π, r, τ, a, j, d, -, p, b⟩ := ((L.descents M).2 K).twisted inferInstance ρ i
      exact ⟨χ, ⟨⟨r, a⟩, M, τ, n, d, ((isBaseChange_iff_baseChangeHom_eq L).1 b).trans (((L.field K).mul_iff ..).1 p)⟩,
        fun g s => ((conj_one L ..).1 ((invariant_iff ..).1 j g (((u M).2 rfl g).1 ((conj_one L ..).2 s.symm)))).symm⟩
    have f (π) : IsFinite rec (χ π) := by
      obtain ⟨g, ρ, rfl, f, -⟩ := q π
      exact e g ρ ▸ (act_rank L g _).2 f
    have o (π) : (χ π).1.1 = 1 := let ⟨r, a⟩ := f π; (rank_one _).symm.trans ((L.field K).pair _ r _ a).1
    choose t ht using fun π => (L.field K).twist π _ (o π)
    have rt (π) : (t π).1.1 = π.1.1 := by rw [← rank_one, ← ht, (L.field K).rank_mul, rank_one, rank_one, o, mul_one]
    have et (g π) : t (act L F K g π) = act L F K g (t π) := singleton_inj.1 (by rw [← ht, e, ← map_singleton, ← map_singleton, act_mul, ht, map_singleton])
    refine ⟨χ, t, fun π => ⟨f π, ((L.field K).mul_iff ..).2 (ht π).symm, fun g π' h => (conj_one L ..).2 (by rw [(conj_one L ..).1 h, e])⟩,
      fun B i => (descends_iff L).2 ((AddSubmonoid.mem_comap (f := mapAddMonoidHom t)).1 (orbits L _ i fun π => nsmul_mem ?_ _))⟩
    obtain ⟨g, ρ, rfl, -, M, τ, n, d, b⟩ := q π
    have m : τ ∈ AutomorphicInductionHom L M K {t ρ} := by rw [← count_ne_zero, ← Clif.frobenius, b, ht, count_singleton_self]; exact one_ne_zero
    have x := baseChange_eq_smul_orbit L (stages L M _ ▸ subset_of_le (mono (AutomorphicInductionHom L F M) (singleton_le.2 m)))
    have y := part L (F := F) (B := (orb L F ρ).map t) (fun g => (conj L ..).2 (by
      conv_lhs => rw [← map_orb L g ρ]
      rw [map_map, map_map]
      exact map_congr rfl fun π _ => et g π)) (t ρ)
    rw [filter_eq_self.2 fun σ s => by
      obtain ⟨π, j, rfl⟩ := mem_map.1 s
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 j
      rw [et, orbit_act]] at y
    have r : rank (BaseChangeHom₂ L F K (AutomorphicInductionHom L F M {τ})) = rank ((orb L F ρ).map t) := ((L.extension F K).rank_base_change _).trans (((L.extension F M).rank_automorphicInduction₂ _).trans (by
      rw [rank_one, d, ← n, mul_comm, ← rank_orb L, rank, rank, map_map]
      exact congrArg _ (map_congr rfl fun π _ => (rt π).symm)))
    rw [x, y, rank_smul, rank_smul] at r
    exact orb_act L g ρ ▸ ⟨_, x.trans ((congrArg (· • _) (Nat.eq_of_mul_eq_mul_right
      (((L.field K).pos _).trans_le (le_sum_of_mem (mem_map_of_mem (·.1.1) (self_mem L (F := F) (t ρ))))) r)).trans y.symm)⟩
  · obtain ⟨A, rfl⟩ := (descends_iff L).1 d
    obtain ⟨ν, -, u, v⟩ := (L.field K).one
    obtain ⟨χ', -, w⟩ := v χ r
    have := congrArg (mul rec · {χ'}) (act_mul L g B {χ})
    simp only [← ((L.field K).mul_iff ..).1 p, ← (conj L ..).1 (i g), ← (conj L ..).1 (isInvariant_baseChange L A g)] at this
    simpa only [conj L, ((L.field K).mul_iff ..).1 p, (L.field K).assoc, w, u] using this.symm

end SectionsAndComplements.Close.Gu
