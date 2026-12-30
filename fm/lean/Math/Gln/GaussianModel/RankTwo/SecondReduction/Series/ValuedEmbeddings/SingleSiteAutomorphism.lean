import Gln.GaussianModel.RankTwo.SecondReduction.Series.BoundedFunctions
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Taylor.Basic
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.MergingSites
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.ExchangeableFamilies
import Gln.GaussianModel.MaassForms.RichFields.CompositumEmbedding

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Set

variable {ι : Type} [Finite ι]

theorem ValuedPow.turn_lim {K : Lin} [Tensor K] [ValuedField K] {𝒰 : Ultrafilter ℕ} (V : ValuedPow 𝒰 1 K) {Ξ : K.Sub (Unit ⊕ Unit)} (p : IsPacking Ξ)
    (X : ℕ → K.Sub ι) : turn (V.diag one_pos Ξ) (V.lim X) = V.lim fun n => turn Ξ (X n) := by
  have e : (V.point.toPPoint ⊤).Over (udiag 𝒰 K) (V.diag one_pos) := ⟨fun _ => trivial, fun _ => rfl⟩
  have k : ulim 𝒰 (fun n => turn Ξ (X n)) = turn (udiag 𝒰 K Ξ) (ulim 𝒰 X) := by rw [← ulim_const_eq_ultrapowerDiagonal]; simp [turn, -ulim_const_eq_ultrapowerDiagonal]
  have := turn_value e.extends ((udiag 𝒰 K).range_self Ξ) (p.hom (udiag 𝒰 K).toHom) (X := ulim 𝒰 X) trivial
  rw [SitedFieldEmbedding.transfer_apply, ← k] at this
  exact this

theorem exists_class_eventually {T : Type*} (l : Filter T) [CountableInterFilter l] {Ω : Lin} [Ranked Ω] {P : T → Class Ω} (c : ∀ x, (P x).Closed) :
    ∃ D : Class Ω, D.Closed ∧ ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, D X ↔ ∀ᶠ x in l, P x X :=
  ⟨⟨fun X => ∀ᶠ x in l, P x X, .of_forall fun x => (P x).top, fun h k => (h.and k).mono fun x h => (P x).inf h.1 h.2, (·.mono fun x => (P x).map),
    (·.mono fun x => (P x).comap)⟩, fun _ _ => IsSeqClosed.isClosed fun _ _ h y =>
      (eventually_countable_forall.2 h).mono fun x h => (c x).of_tendsto y (.of_forall h), .rfl⟩

namespace Integers.HugePrime
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {W : AllFields τ L}
  (Φ : HugePrime Q W)

theorem exists_merge [HasCopies L] {I : Type} [Countable I] {s : I → Type} [∀ i, Finite (s i)] {X : ∀ i, Φ.Star.Sub (s i)} (b : ∀ i, Φ.bounded (X i))
    {R : Set Site} (r : R.Countable) {t : Site} (n : t ∉ R) :
    ∃ Ξ, Neutral Ξ ∧ On Rᶜ Ξ ∧ IsPacking Ξ ∧ ∀ i, On (insert t R) (turn (Φ.diag (Φ.old Ξ)) (X i)) := by
  have old {ι : Type} [Finite ι] (X : L.Sub ι) : Φ.old X = Φ.baseSubspaceEmb X := (Φ.limit.diagPoint_apply X).symm
  let P := {Ξ : L.Sub (Unit ⊕ Unit) // IsPacking Ξ}
  let φ (Ξ : P) := turnEmb (Θ := Φ.diag (Φ.baseSubspaceEmb Ξ.1)) ((Ξ.2.hom Φ.baseSubspaceEmb.toHom).hom Φ.diag.toHom)
  let l : Filter (P × Set Site) := countableGenerate {E | ∃ (ι : Type) (_ : Finite ι) (Z : L.Sub ι), {x | On x.2 (turn x.1.1 Z)} = E}
  obtain ⟨D, closed, mem⟩ := exists_class_eventually l fun x => (On.closed x.2).preimage (φ x.1)
  have consts : Φ.consts ≤ ⟨⨅ g, D.preimage (perm g).toHom, Class.closed_iInf fun g => closed.preimage (perm g), fun g _ h =>
      Class.iInf_apply.2 fun k => by simpa [perm_mul] using Class.iInf_apply.1 h (k * g)⟩ := sInf_le fun ι _ C _ => Class.iInf_apply.2 fun g => by
    refine mem.2 <| (eventually_countable_forall.2 fun n => CountableGenerateSets.basic ⟨ι, ‹_›, perm g (C n), rfl⟩ :
      ∀ᶠ x in l, ∀ n, On x.2 (turn x.1.1 (perm g (C n)))).mono fun x h => ?_
    change On x.2 (turnEmb _ (perm g _))
    rw [turnEmb_apply, ← Φ.pow.lim_perm, ValuedPow.turn_lim _ (x.1.2.hom Φ.baseSubspaceEmb.toHom)]
    exact Φ.pow.on_lim (.of_forall fun n => by rw [old, ← Φ.baseSubspaceEmb.map_perm, ← Galois.map_turn]; exact Φ.baseSubspaceEmb.on (h n))
  obtain ⟨S, c, sub, o⟩ := Site.exists_large ((Site.eventually_subset (r.insert t)).and (eventually_countable_forall.2 fun i => eventually_on (X i)))
  choose κ μ _ _ A Y a y near using fun i : I × ℕ => Nullstellensatz.Constants.baseConstantPart_iff.1
    ((sInf_le fun _ _ _ => IsBounded.old : Φ.bounded ≤ Maass.old Φ.consts) (b i.1)) S c _ (Nat.one_div_pos_of_nat (n := i.2))
  obtain ⟨T, d, c, y⟩ := On.exists_countable_family y
  obtain ⟨E, e, count, all⟩ := mem_countableGenerate_iff.1 (eventually_countable_forall.2 fun i =>
    mem.1 (by simpa using Class.iInf_apply.1 (consts (a i)) 1 : D (A i)))
  have := count.to_subtype
  choose ν _ Z z using fun x : E => e x.2
  obtain ⟨Ξ, neutral, off, p, h⟩ := RankTwoForms.exists_merge Z (r.union c) (t := t) (·.elim n (d · (sub (mem_insert ..))))
  have a := @all (⟨Ξ, p⟩, insert t (R ∪ T)) fun x m => (z ⟨x, m⟩).le (h _)
  refine ⟨Ξ, neutral, On.mono off (by simp), p, fun i => ?_⟩
  replace off := Φ.diag.on (Φ.baseSubspaceEmb.on off)
  have k : On (insert t (R ∪ T)) (φ ⟨Ξ, p⟩ (X i)) := (on_iff ((r.union c).insert t)).2 fun g f =>
    dist_le_zero.1 <| ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun m => by
      have o := y (i, m)
      have e : φ ⟨Ξ, p⟩ (Y (i, m)) = Y (i, m) := turnEmb_of_indep _ ⟨T, o, On.mono off (by simp)⟩
      simpa [On.fixed (a (i, m)) f, e, On.fixed o fun s m => f s (.inr (.inr m))]
        using near (i, m) ((perm g).comp (φ ⟨Ξ, p⟩)) (φ ⟨Ξ, p⟩)
  rw [turnEmb_apply] at k; rw [old]
  exact On.mono (On.inter k ((On Tᶜ).turn (On.mono off (by simp)) (On.mono (o i) (subset_compl_comm.1 d)))) (by grind)

end Integers.HugePrime
end RankTwoForms
