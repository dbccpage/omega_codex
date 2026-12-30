import Gln.GaussianModel.QuaternionForms.Cone.GaloisExtensionPlaces
import Gln.GaussianModel.QuaternionForms.Cone.WeightTwoForms.HeckeCharacter
import Gln.GaussianModel.QuaternionForms.Cone.WeightTwoForms.TateCurve
import Gln.GaussianModel.QuaternionForms.WeilGroup.NumberFields.Defs

noncomputable section
namespace QuaternionForms.Translations
open GaussianFoundations.Laurent Set Function Filter MeasureTheory Cone Polynomial
open GaussianFoundations (Flow)
open GaussianFoundations.Zeros (URep)
open GaussianFoundations.Motives (GalQ IsFrobenius)
open GaussianFoundations.Motives.Conductors (slice)
variable {K : Type} [CField K] {α : Translations K Flow.line} {Z : Flow} {κ : Measure Z} {E : α.Extension Z}

theorem Extension.Frobenius.ae {M : Type} [Monoid M] {f : Z →* M} {P} (h : E.Frobenius f P) (A : Arithmetic E.β κ) : ∀ᶠ p : ℕ in atTop, p.Prime →
    ∃ θ, P p (f θ) ∧ ∀ j > 0, ∀ s, MeasurableSet s → (∀ g z, f z = f θ ^ j → g * z * g⁻¹ ∈ s) → ∀ᵐ z ∂slice κ p j, z ∈ s := h.mono fun p h hp => by
  obtain ⟨o, k, one, θ, m, e, P⟩ := h hp
  obtain ⟨D, μ, S, d, -⟩ := A.exists_splits (v := some ⟨p, hp⟩) k (A.nonempty_completion o).some
  refine ⟨θ, P, fun j l s ms h => ?_⟩
  have := S.sigmaFinite
  rw [show slice κ p j = _ from S.restrict_prime ⟨p, hp⟩ (n := j) (by omega), conjMean, ae_map_iff (p := (· ∈ s)) (by fun_prop) ms]
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae ((ae_restrict_of_ae (S.mem (some ⟨p, hp⟩))).and (ae_restrict_mem (Z.measurable_pos (.singleton _))))]
    with x ⟨⟨n, _⟩, q⟩
  refine h _ _ ?_
  rw [← mul_inv_cancel_left (θ ^ j) x.2, map_mul, one (_ * x.2) (mul_mem (inv_mem (pow_mem m j)) (d ▸ n)) (by simp [e, show Z.pos x.2 = _ from q])]; simp

variable (α) in
def HasSpin (v : Spot) : Prop := ∃ (Z : Flow) (E : α.Extension Z) (κ : Measure Z) (c : ℕ → ℂ) (N : ℕ),
  Arithmetic E.β κ ∧ HasForm κ c ∧ WeightTwo c N ∧ ∀ p : Nat.Primes, v = p → p.1 ∣ N ∧ ‖c p‖ = 1

variable (α) in
def Gives (c : ℕ → ℂ) : Prop := ∃ (Z : Flow) (E : α.Extension Z) (n : ℕ) (π : Z →ₜ* Matrix.unitaryGroup (Fin n) ℂ),
  0 < n ∧ (∀ t, π (Z.real t) = 1) ∧ E.Frobenius π fun q g => ∀ z ∈ g.1.charpoly.roots, z + z⁻¹ = c q / √q

variable [α.Integral]

theorem Gives.hasSpin {a c N} (h : α.Gives a) {v : Spot} (w : WeightTwo c N) (e : ∀ᶠ q in atTop, q.Prime → c q = a q)
    (bad : ∀ p : Nat.Primes, v = p → p.1 ∣ N ∧ ‖c p‖ = 1) : α.HasSpin v := by
  obtain ⟨Z, E, n, π, pos, real, f⟩ := h
  obtain ⟨κ, A⟩ := Integral.out E
  obtain ⟨M, k⟩ := eventually_atTop.1 (Extension.Frobenius.ae (f := π.1) f A)
  choose! θ poly k using k
  let ρ : URep Z := ⟨Fin n, (Submonoid.subtype _).comp π.1, continuous_subtype_val.comp π.2, fun z => congrArg Subtype.val (map_inv π z),
    fun t => congrArg Subtype.val (real t)⟩
  refine ⟨Z, E, κ, c, N, A, ⟨ρ, θ, pos.trans_eq (Fintype.card_fin n).symm, eventually_atTop.2 ⟨M, fun p l hp j z => k p l hp j z _
    (ρ.continuous_char.measurable (.singleton _)) fun g z q => ?_⟩, (e.and (eventually_ge_atTop M)).mono fun q ⟨e, l⟩ hq => e hq ▸ poly q l hq⟩, w, bad⟩
  · change ρ.char _ = _
    rw [ρ.char_comm, inv_mul_cancel_left]; exact congr(Matrix.trace $(q.trans (map_pow ..).symm).1)

namespace Hypothesis
variable (h : α.Hypothesis)
include h

theorem infinity : α.HasSpin none := Gives.hasSpin (h.curves _ Forms.cubic_ne) Forms.weightTwo_cubic (by simp) nofun

theorem prime (m : Modularity) (p : Nat.Primes) : α.HasSpin p :=
  let ⟨_, _, w, d, n, e⟩ := Forms.exists_weightTwo m p.2; Gives.hasSpin (h.curves _ (Forms.tate_ne p.2)) w e fun | _, rfl => ⟨d, n⟩

theorem exists_tower : ∃ (E : α.Extension (.prod GalQ)) (κ : Measure (Flow.prod GalQ)), Arithmetic E.β κ ∧
    ∀ D μ, Cone.Splits κ D μ → Weil.IsTower (Flow.snd GalQ) D μ := by
  obtain ⟨E, f⟩ := h.numbers
  obtain ⟨κ, A⟩ := Integral.out E
  obtain ⟨S, ⟨𝓔, c, g⟩, i⟩ := A.crossing
  refine ⟨E, κ, A, fun D μ s => ⟨⟨mapsTo_univ .., fun _ a _ b => Prod.ext (a.trans b.symm), fun g _ => ⟨(1, g), rfl, rfl⟩⟩, 𝓔, κ, S, ⟨c, g, i, fun V o => ?_⟩, s⟩⟩
  obtain ⟨U, le⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one ⟨V.isClosed_of_isOpen o, o⟩ V.one_mem
  have := QuotientGroup.discreteTopology U.isOpen'
  refine (Extension.Frobenius.ae (f := (QuotientGroup.mk' U.toSubgroup).comp (Flow.snd GalQ).1) (f _ U.isOpen') A).mono fun p k hp j l => ?_
  obtain ⟨θ, ⟨σ, fr, e⟩, k⟩ := k hp
  refine (k j l (Flow.snd GalQ ⁻¹' (QuotientGroup.mk ⁻¹' {x : GalQ ⧸ U.toSubgroup | ∃ σ, IsFrobenius p σ ∧ ↑(σ ^ j) = x}))
    (((isOpen_discrete _).preimage (QuotientGroup.continuous_mk (N := U.toSubgroup))).preimage (map_continuous _)).measurableSet fun g z q => ⟨_, fr.conj (Flow.snd GalQ g), ?_⟩).mono
      fun _ => .imp fun _ => .imp_right fun e => le (QuotientGroup.eq.1 e)
  replace q : (Flow.snd GalQ z : GalQ ⧸ U.toSubgroup) = ↑σ ^ j := e ▸ q
  simp [q]

end Hypothesis
end QuaternionForms.Translations
