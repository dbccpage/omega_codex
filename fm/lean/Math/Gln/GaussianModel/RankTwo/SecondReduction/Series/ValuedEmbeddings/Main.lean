import Gln.GaussianModel.RankTwo.SecondReduction.Series.ValuedEmbeddings.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.Series.ValuedEmbeddings.CountableTests
import Gln.GaussianModel.RankTwo.Points.RandomPoints.TypicalPrimes
import Gln.GaussianModel.RankTwo.Square.FarImages.LiouvilleInequality
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Saturation

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Points Planes Filter Topology ValuedField Set
open Maass.Reduction.ValuationRanks.Valuations (ord Numbers)

variable {ι C G J : Type} [Finite ι] {s : G → Type} [∀ g, Finite (s g)]

theorem BlockTest.tendsto_value {I : Type} {𝒰 : Ultrafilter I} {F : I → Lin} [∀ i, Tensor (F i)] {t} (V : ValuedLimit 𝒰 F t) (T : BlockTest ι J s) (p) {θ : ℝ}
    (h : 0 < θ) {X : ∀ g i, (F i).Sub (s g)} (_ : ∀ g, HasLim (X g)) :
    Tendsto (fun i => T.value p (t i) θ (X · i)) 𝒰 (𝓝 (T.value p (.of V.K) θ fun g => V.lim (X g))) := by
  simpa [value, blockOf, Tests.of] using V.tendsto_test_lim _ (fun i => blockOf (X · i) (fun a : T => p a.1.2.1 a.1.1) (·.1.2.1)) h

theorem IsPart.exists_family {Ω : Lin} [Sited Ω] {P : SubField Ω} (h : IsPart P) {V : Set Site} (v : V.Infinite) :
    ∃ X : ∀ k : ℕ × Finset V × ℕ, Ω.Sub (Fin k.1), (∀ k, On (Subtype.val '' (k.2.1 : Set V)) (X k)) ∧ P ≤ .gen X := by
  obtain ⟨I, _, s, _, A, f, rfl⟩ := h
  obtain ⟨c, inj⟩ := Countable.exists_injective_nat I
  have move (i : I) : ∃ (g : _) (S : Finset V), On (Subtype.val '' (S : Set V)) (perm g (A i)) := by
    obtain ⟨S, f, o⟩ := f i
    obtain ⟨g, -, l⟩ := exists_perm_into countable_empty f.countable v (empty_disjoint _)
    exact ⟨g, ((f.image g).preimage Subtype.val_injective.injOn).toFinset, On.mono (On.image o g) fun x m => ⟨⟨x, by simpa using l m⟩, by rwa [Finite.coe_toFinset], rfl⟩⟩
  choose g S o using move
  have (k : ℕ × Finset V × ℕ) : ∃ X : Ω.Sub (Fin k.1), On (Subtype.val '' (k.2.1 : Set V)) X ∧ ∀ i, (Nat.card (s i), S i, c i) = k → ∀ E : SubField Ω, E X → E (A i) := by
    obtain ⟨i, rfl⟩ | n := em (∃ i, (Nat.card (s i), S i, c i) = k)
    · exact ⟨_, Class.reindex _ (e := Finite.equivFin _) (o i), fun j e => inj (congrArg (·.2.2) e) ▸ by simp⟩
    · exact ⟨⊤, Class.top _, fun i e => (n ⟨i, e⟩).elim⟩
  choose X o h using this
  exact ⟨X, o, SubField.gen_le.2 fun i => h _ i rfl _ (SubField.gen_self X _)⟩

namespace Integers
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings] {W : AllFields τ L}

variable {Q} in
theorem HugePrime.exists_terms {Φ : HugePrime Q W} {X : Φ.Star.Sub ι} {S V : Set Site} (o : On S X) (c : S.Countable) (v : V.Infinite) (d : Disjoint S V) :
    ∃ Y : ℕ → Φ.I → L.Sub ι, (∀ n i, On (S ∪ V) (Y n i)) ∧ Φ.pow.lim (fun n => Φ.limit.lim (Y n)) = X := by
  obtain ⟨Z, -, rfl⟩ := Φ.pow.exists_lim X
  choose Y _ e using fun n => Φ.limit.exists_lim (Z n)
  choose T t y using fun n => HasLim.exists_on (Y n)
  obtain ⟨g, f, l⟩ := exists_perm_into c (countable_iUnion t) v d
  exact ⟨fun n i => perm g (Y n i), fun n i => On.mono (On.image (On.mono (y n i) (subset_iUnion T n)) g) l, by simpa [e] using On.fixed o f⟩

end Integers
end RankTwoForms
