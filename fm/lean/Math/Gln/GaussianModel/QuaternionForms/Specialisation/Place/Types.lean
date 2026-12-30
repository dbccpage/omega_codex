import Gln.GaussianModel.QuaternionForms.Specialisation.Place.EntireOperators
import Gln.GaussianModel.QuaternionForms.Specialisation.Subfield.Field

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology Special.Place

variable {L L' E E' : Type} [CField L] [CField L'] [OpField E] [OpField E'] {a : L}

namespace Special

variable (z : Special L E)

theorem Place.isClosed_range : IsClosed (range (res z)) := by
  refine (completeSpace_coe_iff_isComplete.1 (?_ : CompleteSpace (res z).toRingHom.range.toAddSubgroup)).isClosed
  refine NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun x h => ?_
  have k (n) : ∃ a ∈ z.finite, z a = x n ∧ ‖a‖ ≤ ‖(x n : E)‖ := by
    obtain ⟨a, e : z a = _⟩ := (x n).2
    obtain ⟨b, m, -, c, r⟩ := z.exists_quasi a.mem
    exact ⟨a * b * a, by member, c.trans e, e ▸ r ▸ rank_mul_le_mid ..⟩
  choose a m e l using k
  have t := (h.of_norm_bounded l).hasSum.tendsto_sum_nat
  have f : ∀ᶠ n in atTop, ∑ i ∈ .range n, a i ∈ z.finite := .of_forall fun _ => sum_mem fun i _ => m i
  have n := z.isClosed_finite.mem_of_tendsto t f
  exact ⟨⟨_, .mk _ n, rfl⟩, tendsto_subtype_rng.2 (((z.continuousOn _ n).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨t, f⟩)).congr
    (by simp [z.map_sum fun i _ => m i, e]))⟩

theorem exists_residue : ∃ (F : Type) (_ : CField F) (j : F →ₒ E) (y : Special L F), y.map j = z ∧ Surjective y ∧ ↑(consts F) = range y.const := by
  obtain ⟨F, _, j, r, c⟩ : ∃ (F : Type) (_ : CField F) (j : F →ₒ E), range j = range (res z) ∧ ∀ a, a ∈ consts F ↔ ∃ c : Const L, z c = j a := by
    have r : range (res z).range.incl = range (res z) := Subtype.range_coe
    let := SubAux.cField (z.finite.serves.comp_surjective (ψ := (res z).codRestrict (res z).range fun a => ⟨a, rfl⟩) fun ⟨_, a, e⟩ => ⟨a, Subtype.ext e⟩)
      (res z).range.incl Subtype.val_injective (r ▸ Place.isClosed_range z) <| by
        rintro ⟨_, a, rfl⟩
        change Ring.inverse (z a) ∈ _
        rw [r]; by_cases u : IsUnit (z a)
        exacts [⟨.mk _ (z.isUnit_iff.1 u).2.2, z.map_inverse u⟩, ⟨0, by simp [u]⟩]
    exact ⟨_, this, ⟨(res z).range.incl.toRingHom, fun _ _ => rfl, fun _ => rfl⟩, r, fun _ => exists_congr fun _ => Subtype.ext_iff⟩
  obtain ⟨y, rfl⟩ := z.exists_map_eq j fun a m => r ▸ ⟨.mk a (z.entire_le m), rfl⟩
  exact ⟨F, _, j, y, rfl, fun b => let ⟨a, e⟩ := r.le ⟨b, rfl⟩; ⟨a, j.injective ((y.map_apply j).symm.trans e)⟩, by ext; simp [c, j.injective.eq_iff]⟩

theorem type_comp_eq_comap (φ : L' →ₒ L) (h : ∀ c ∈ consts L', φ c ∈ consts L) {k} : (z.comp φ k).tp = z.tp.comap (Entire.map φ h) := by ext; simp

theorem Place.rank_mono {z' : Special L E'} (l : z.finite ≤ z'.finite) (a : L) : ‖z a‖ ≤ ‖z' a‖ := by
  by_cases h : a ∈ z.finite
  · obtain ⟨b, m, q, -, r⟩ := z.exists_quasi h
    exact r ▸ rank_quasi z' (l h) (l m) q ▸ rank_mul_le_left ..
  · simp [z.junk h]

theorem type_eq_iff_finite_eq {z' : Special L E'} : z.tp = z'.tp ↔ z.finite = z'.finite := by
  refine ⟨fun e => ?_, fun e => by ext a; exact (rank_mono z e.le a).antisymm (rank_mono z' e.ge a)⟩
  ext a
  obtain ⟨γ, m, ρ, n, r⟩ := resolves_entire L a
  rw [mem_iff_resolvent z (z.finite.const_mem m) (n _ z) r, mem_iff_resolvent z' (z'.finite.const_mem m) (n _ z') r, isUnit_iff_rank, isUnit_iff_rank,
    show ‖z ρ‖ = ‖z' ρ‖ from congrArg (·.rank (.mk ρ n)) e]

theorem exists_map_of_type_eq (s : Surjective z) {z' : Special L E'} (e : z'.tp = z.tp) : ∃ j : E →ₒ E', z.map j = z' := by
  rw [type_eq_iff_finite_eq] at e
  have : Surjective (res z) := s.forall.2 fun a => by by_cases h : a ∈ z.finite; exacts [⟨.mk a h, rfl⟩, ⟨0, by simp [z.junk h]⟩]
  obtain ⟨j, h⟩ := (res z).exists_descend this (z'.restrict e.ge) fun a (h : z a = 0) => by simpa [h] using rank_mono z' e.le a
  exact ⟨j.toOpHom, ext_entire fun a m => (z.map_apply _).trans (h (.mk a (m _ z)))⟩

theorem exists_pol_eq (a : L) : ∃ q : Entire L, IsUnit (q : L) ∧ ∀ (E : Type) [OpField E] (z : Special L E), z.pol a = 1 - ‖z q‖ :=
  let ⟨_, m, ρ, n, r⟩ := resolves_entire L a
  ⟨.mk ρ n, .of_mul_eq_one_right _ r, fun _ _ z => pol_resolvent z (z.finite.const_mem m) (n _ z) r⟩

end Special

namespace RankType

theorem exists_special (τ : RankType (Entire L)) : ∃ (E : Type) (_ : OpField E) (z : Special L E), τ = z.tp :=
  let ⟨E, _, x, e⟩ := τ.exists_eq_type; ⟨E, _, .ofEntire x, by simpa⟩

theorem rank_le (τ : RankType (Entire L)) (a : Entire L) : τ.rank a ≤ ‖(a : L)‖ := by obtain ⟨E, _, z, rfl⟩ := τ.exists_special; exact z.rank_le a

theorem abs_rank_sub_le (τ : RankType (Entire L)) (a b : Entire L) : |τ.rank a - τ.rank b| ≤ ‖(a : L) - b‖ := by
  refine le_trans ?_ (τ.rank_le (a - b))
  obtain ⟨E, _, x, rfl⟩ := τ.exists_eq_type
  simpa using abs_norm_sub_norm_le (x a) (x b)

theorem continuous_comap₂ {A : Type} [NRing A] {X : Type*} [TopologicalSpace X] {φ : X → A →ᵣ Entire L} (c : ∀ a, Continuous fun x => (φ x a : L)) :
    Continuous fun p : X × RankType (Entire L) => p.2.comap (φ p.1) := continuous_iff.2 fun a => continuous_iff_continuousAt.2 fun p =>
  (((continuous_rank (φ p.1 a)).comp continuous_snd).tendsto p).congr_dist <| squeeze_zero (fun _ => dist_nonneg)
    (fun q => (dist_comm ..).trans_le (q.2.abs_rank_sub_le (φ q.1 a) (φ p.1 a))) (tendsto_iff_norm_sub_tendsto_zero.1 (((c a).comp continuous_fst).tendsto p))

end QuaternionForms.RankType
