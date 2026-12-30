import Gln.GaussianModel.SteinbergForms.Sheets.Splitting.Main
import Gln.GaussianModel.SteinbergForms.Sheets.Lines.Main
import Gln.GaussianModel.SteinbergForms.Sheets.Tightness.Main
import Gln.GaussianModel.SteinbergForms.Sheets.Valuations.RankPreservation
import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.GroundFields.GenericTranslates

noncomputable section

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree Sheets
open GaussianFoundations.Motives (Qbar)

variable {O : Origin} {Z : GaussianFoundations.Flow} (N : GaussianFoundations.Integers.Cover O.codes.Θ Z)

structure GroundField.Splits [SteinbergRankThree.Datum] {S : O.Stretch} {𝒱} (𝔊 : GroundField S 𝒱) (φ : Z) : Prop extends 𝔊.Typical N φ where
  sheet (𝒦) : ∃ s : Sheet N (𝔊.leg N) φ 𝒦, s.FromLines
  larger {𝔊' : GroundField S 𝒱} : 𝔊.Hom 𝔊' → ∀ 𝒦, ∃ s : Sheet N (𝔊'.leg N) φ 𝒦, s.FromLines
  tight : ∃ 𝒥 : Ultrafilter ℕ, (𝒥 : Filter ℕ) ≤ atTop ∧ (∀ {𝒦} (s : Sheet N (𝔊.leg N) φ 𝒦), s.FromLines → s.IsTight 𝒥) ∧
    ∀ {𝔊' : GroundField S 𝒱}, 𝔊.Hom 𝔊' → ∀ {𝒦} (s : Sheet N (𝔊'.leg N) φ 𝒦), s.FromLines → s.IsTight 𝒥

namespace Sheets

theorem hasFrobenius_base [SteinbergRankThree.Datum] {S : O.Stretch} {𝒱} {𝔊 : GroundField S 𝒱} {φ u} {X : O.L.Sub Unit} (h : 𝔊.Typical N φ) (m : O.codes.Θ.field X)
    (ne : red (𝔊.leg O.codes.Θ.cover (O.codes.Θ.cover.act u X)) ≠ red (𝔊.leg O.codes.Θ.cover X)) :
    HasFrobenius O.codes.Θ.cover (𝔊.leg _) (Flow.line.real (Real.log ℓ)) := by
  have flat : Flat O.codes.Θ.cover (𝔊.leg _) := fun _ _ _ _ f C n => by rw [𝔊.leg_theta N _ (O.codes.Θ.constants_le n)]; exact h.frobenius.flat f n
  have per : Flow.line.real (Real.log ℓ) ∈ flat.reduce.periods := fun _ _ X m => by
    rw [Flat.reduce_apply, Flat.reduce_apply, 𝔊.leg_theta N _ (O.codes.Θ.cover.act.mem _ m), 𝔊.leg_theta N _ m,
      O.codes.Θ.cover.apply_eq N.toAbove (u' := φ) (by simp [h.pos]) m]
    exact h.frobenius.period _ _ (N.le m)
  exact ⟨flat, per, flat.reduce.hasLength Fact.out per (Flow.line.pos_real _) fun all =>
    let ⟨_, k, e⟩ := all (Flow.line.pos u); ne (Flow.line.ext e ▸ k _ _ m), Legs.CoverPoint.unramified_line _⟩

theorem exists_splits [Sheaves O.L] [Places O.L] (lie : Z.Lie) {F : Type} [Field F] [NumberField F] (i : F →+* Qbar) {Q : GaussianFoundations.Integers.PrimePlace O.L → Prop}
    (q : ∀ᶠ x in GaussianFoundations.Integers.likely O.codes.Θ.primes, Q x) : ∀ᶠ p : Nat.Primes in cofinite, ∀ [SteinbergRankThree.Datum], ℓ = p.1 →
      ∀ {k : Lin} [Tensor k] [Complete k] [IsRich k] {e : PartialFieldEmb (GaussianFoundations.Integers.constants O.L) k}, AbsoluteOver e → ∀ {σ : F →+* Half.Cl} {𝔭 : Ideles.Place F},
        ((ℓ : NumberField.RingOfIntegers F) ∈ 𝔭.asIdeal ∧ ∀ a, ‖σ a‖ ≤ 1 → Spot.abs (some 𝔭) a ≤ 1) →
          ∃ S : O.Stretch, (∀ n : ℕ+, ∀ᶠ t in S.𝒯, n ∣ S.e t) ∧ ∀ ⦃𝒱 : Ultrafilter ℕ⦄, (𝒱 : Filter ℕ) ≤ atTop → ∀ ⦃s : Set (RankTest S.L)⦄, s.Countable →
            ∃ (𝔊 : GroundField S 𝒱) (_ : 𝔊.Contains e), ∃ φ ∈ frobeniusAt N i Q p 𝔭, 𝔊.Splits N φ ∧ KeepsRanks (fun Y => 𝔊.point Y) s ∧ 𝔊.deep.num.comp i = σ := by
  obtain ⟨X, u, m, ne, sheet⟩ := exists_sheet O
  have m' := O.codes.Θ.cover.act.mem u m
  obtain ⟨ε, pos, far⟩ := exists_pos_mul_lt (dist_pos.2 ne) 17
  obtain ⟨θ, z, δ, d, H, sheet⟩ := sheet ε pos
  have small : ∀ᶠ p : Nat.Primes in cofinite, 8 * Module.finrank ℚ F * (H + 1) / (θ * Real.log p.1) ≤ δ :=
    ((GaussianFoundations.Integers.tendsto_log_prime.const_mul_atTop z).const_div_atTop _).eventually_le_const d
  filter_upwards [exists_typical N lie i q, eventually_dist_red N (N.le m') (N.le m) pos, small] with p typical moved small _ eq k _ _ _ e abs σ 𝔭 prime
  obtain ⟨S, dvd, typical⟩ := typical eq abs prime
  obtain ⟨s', t, c', b, low, sheet⟩ := sheet S
  refine ⟨S, dvd, fun 𝒱 free s c => ?_⟩
  obtain ⟨_, _, tests, heights, r, cr, tight⟩ := exists_tight S
  obtain ⟨E, rare, often⟩ := Tight.exists_low heights (δ := .ofReal (16 * Module.finrank ℚ F)⁻¹) (by simpa using (Module.finrank_pos (R := ℚ) (M := F)).ne')
  obtain ⟨𝔊, con, φ, frob, h, all, num, ⟨𝒰, lim, off⟩, loss⟩ := typical free ((c.union c').union cr) t.2.2.1 b (low.trans_lt (lt_add_one H)) rare
  obtain ⟨𝒥, far', often⟩ := often lim off
  have keeps (t m) := all t (.inl m)
  have more : KeepsRanks (fun Y => 𝔊.point Y) r := fun t m => all t (.inr m)
  replace loss := (loss θ z).trans (add_le_add_right (eq ▸ small) _)
  have main {𝔊 : GroundField S 𝒱} (h : 𝔊.Typical N φ) (keeps : KeepsRanks (fun Y => 𝔊.point Y) s')
      (loss : rk (t.2.2.2.map t.2.2.1) ≤ test θ t.2.2.1 (𝔊.point t.2.2.2) + δ) (𝒦) : ∃ s : Sheet N (𝔊.leg N) φ 𝒦, s.FromLines := by
    obtain ⟨x, a, b, gen⟩ := sheet 𝔊 𝒦 keeps loss ⟨h.leg O.codes.Θ.cover, fun _ _ _ _ => rfl⟩
    replace moved := moved h.frobenius (eq ▸ h.pos)
    rw [𝔊.leg_theta O.codes.Θ.cover N m, 𝔊.leg_theta O.codes.Θ.cover N m'] at moved
    have split : Split.Unramified x (𝔊.leg N) φ := ⟨Split.steady (hasFrobenius_base N h m (u := u) (dist_pos.1 (by linarith))) h.contracts m pos a b (by linarith),
      𝔊.leg_theta _ N, h.frobenius, h.pos⟩
    exact ⟨split.sheet, gen.fromLines rfl ⟨h.leg N, fun _ _ _ _ => rfl⟩ (fun X m j => (𝔊.leg_theta _ N (N.apply_mem _ m)).trans
      (congrArg (𝔊.leg _ ·) (N.apply_eq O.codes.Θ.cover.toAbove (by simp [h.pos]) m))) fun _ m _ F => split.leg_base F m⟩
  exact ⟨𝔊, con, φ, frob, ⟨h, main h (fun t m => keeps t (.inr m)) loss, fun f => main (h.map f) (f.keepsRanks fun t m => keeps t (.inr m))
    (by rwa [GroundField.point_apply, ← f.map_hat, f.isScalingEmbedding₂.test_eq _ _ z, mul_one]), 𝒥, far', tight ⟨_, 𝔊⟩ more 𝒥 far' often h,
    fun {𝔊'} f => tight ⟨_, 𝔊'⟩ (f.keepsRanks more) 𝒥 far' (often.map f) (h.map f)⟩, fun t m => keeps t (.inl m), num⟩

end Sheets
end SteinbergForms
