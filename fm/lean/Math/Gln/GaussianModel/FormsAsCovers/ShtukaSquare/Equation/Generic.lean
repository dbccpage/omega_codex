import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.UnitInequalities
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Volume.BoundingPolytope
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Lattices
import Gln.GaussianModel.AllRanks.Values.FixedChain
namespace FormsAsCovers.Blur.Equation
open Grand Chain 𝔸 Hodge MeasureTheory Set Filter

variable (n : ℕ) [HasField n]

theorem exists_generic_criterion : ∃ 𝓘 : Set (Set (Exponent n)), 𝓘.Countable ∧ (∀ Φ ∈ 𝓘, Φ.Finite ∧ ∀ᶠ c in Blur.Volume.remote n, ∃ ψ ∈ Φ, c.1.val ψ ≤ 0) ∧
    ∀ c : Chain n, (∀ Φ ∈ 𝓘, ∃ ψ ∈ Φ, c.val ψ ≤ 0) → Hodge.IsGeneric c := by
  obtain ⟨𝓘, count, valid, tube⟩ := exists_criterion n
  obtain ⟨B⟩ := Exponent.HasBasis.out n
  have : Countable (Fld n) := (fieldBasis n).repr.injective.countable
  have : Countable (Fld n)ˣ := Units.val_injective.countable
  have (N : {N : ℕ // N ≠ 0}) : ∃ ψ ψ' : Exponent n, ∀ c : Chain n, c.val ψ = c.anomaly N.1 ∧ c.val ψ' = c.mirror.anomaly N.1 := by
    have z : (N.1 : ℚ) ≠ 0 := mod_cast N.2
    let ψ : Exponent n := ⟨shrink N.1 (origin n) - origin n, by simp [shrink_apply z],
      (integral_sub (Test.integrable _) (Test.integrable _)).trans (sub_eq_zero.2 (integral_shrink z _))⟩
    have e (c : Chain n) : c.val ψ = c.anomaly N.1 := by simp [ψ, val_apply, anomaly]
    exact ⟨ψ, ψ.mirror, fun c => ⟨e c, by rw [← e]; exact (mirror_G c ψ.val).symm⟩⟩
  choose ψ ψ' e using this
  obtain ⟨Z, count', zero, all⟩ : ∃ Z : Set (Exponent n), Z.Countable ∧ (∀ ψ ∈ Z, ∀ᶠ c in Blur.Volume.remote n, c.1.val ψ = 0) ∧
      ∀ c : Chain n, (∀ ψ ∈ Z, c.val ψ = 0) → c.IsFixed ∧ (∀ k, c.anomaly k = 0) ∧ ∀ k, c.mirror.anomaly k = 0 := by
    refine ⟨_, (countable_range fun k : _ × _ => multGL n k.1 • B.fn k.2 - B.fn k.2).union ((countable_range ψ).union (countable_range ψ')), ?_, fun c h =>
      ⟨Value.isFixed_of_basis B fun a i => sub_eq_zero.1 ((map_sub ..).symm.trans (h _ (.inl ⟨(a, i), rfl⟩))),
        anomaly_of_nat fun N z => (e ⟨N, z⟩ c).1.symm.trans (h _ (.inr (.inl ⟨_, rfl⟩))), anomaly_of_nat fun N z => (e ⟨N, z⟩ c).2.symm.trans (h _ (.inr (.inr ⟨_, rfl⟩)))⟩⟩
    rintro _ (⟨k, rfl⟩ | ⟨N, rfl⟩ | ⟨N, rfl⟩)
    · exact .of_forall fun c => by rw [map_sub, c.2.1, sub_self]
    · exact (Blur.Volume.eventually_anomaly N.2).mono fun c h => (e N c).1.trans h.1
    exact (Blur.Volume.eventually_anomaly N.2).mono fun c h => (e N c).2.trans h.2
  refine ⟨_, count.union ((count'.image fun ψ => {ψ}).union (count'.image fun ψ => {-ψ})), ?_, fun c h => ?_⟩
  · rintro _ (m | ⟨ψ, m, rfl⟩ | ⟨ψ, m, rfl⟩)
    · exact ⟨(valid _ m).1, .of_forall fun c => (valid _ m).2 c c.2.2⟩
    · exact ⟨finite_singleton _, (zero ψ m).mono fun c e => ⟨_, rfl, e.le⟩⟩
    exact ⟨finite_singleton _, (zero ψ m).mono fun c e => ⟨_, rfl, by rw [map_neg, e, neg_zero]⟩⟩
  obtain ⟨f, a, b⟩ := all c fun ψ m => by
    obtain ⟨_, rfl, k⟩ := h _ (.inr (.inr ⟨ψ, m, rfl⟩))
    obtain ⟨_, rfl, l⟩ := h _ (.inr (.inl ⟨ψ, m, rfl⟩))
    rw [map_neg] at k; linarith
  exact ⟨f, a, b, tube c a b fun Φ m => h Φ (.inl m)⟩

def criterion : Set (Set (Exponent n)) := (exists_generic_criterion n).choose

end FormsAsCovers.Blur.Equation
