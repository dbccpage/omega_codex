import Gln.Reciprocity.RegularWeight.Families.Patching.AutomorphicDataStatements
import Gln.Reciprocity.RegularWeight.Families.Patching.UltraproductAnnihilation

open IsLocalRing Filter AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace NearbyCycles
namespace SupportPointKillsSequences

theorem mem_integers_iff_norm_le_one₂₈ {l : ℕ} [Fact l.Prime] {x : Ql l} : x ∈ Ol l ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← PadicAlgCl.valuation_coe]; exact_mod_cast Iff.rfl

theorem exDiv {l : ℕ} [Fact l.Prime] (E : Cf l) (y : OE E) (k : ℕ)
    (hy : ‖(y : Ql l)‖ < ‖(l : Ql l)‖ ^ k) : ∃ c : OE E, y = (l : OE E) ^ k * c := by
  have hl : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have hlk : (0 : ℝ) < ‖(l : Ql l)‖ ^ k := pow_pos (norm_pos_iff.2 hl) k
  have hE : (y : Ql l) / (l : Ql l) ^ k ∈ E :=
    E.div_mem (Subring.mem_inf.1 y.2).1 (pow_mem (E.natCast_mem l) k)
  have hO : (y : Ql l) / (l : Ql l) ^ k ∈ Ol l := by
    rw [mem_integers_iff_norm_le_one₂₈, norm_div, norm_pow]
    exact ((div_lt_one hlk).2 hy).le
  refine ⟨⟨_, Subring.mem_inf.2 ⟨hE, hO⟩⟩, Subtype.ext ?_⟩
  simp only [Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast]
  field_simp

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}

theorem smulZero (𝔇 : ChangeOfWeight.PatchedFunctor A Δ Tp U) (n : ℕ) (a : ChangeOfWeight.FiniteCoefficientModule A Δ) (k : ℕ)
    (hk : (𝔇.I ^ k • ⊤ : Submodule A a.X) = ⊥) (hn : k ≤ 𝔇.κ n) (y : A) (hy : y ∈ 𝔇.I ^ k) (j : ℕ)
    (v : (𝔇.D n a).X j) : 𝔇.s n y • v = 0 := by
  have hκ : (𝔇.I ^ 𝔇.κ n • ⊤ : Submodule A a.X) = ⊥ :=
    le_bot_iff.1 (hk ▸ Submodule.smul_mono_left (Ideal.pow_le_pow_right hn))
  have e : ChangeOfWeight.FiniteCoefficientModule.smulHom₂ a y = ChangeOfWeight.FiniteCoefficientModule.smulHom₂ a 0 := by
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    simp only [ChangeOfWeight.FiniteCoefficientModule.smulHom₂, LinearMap.smul_apply, LinearMap.id_apply, zero_smul]
    have := Submodule.smul_mem_smul hy (Submodule.mem_top (x := w))
    rw [hk] at this
    exact (Submodule.mem_bot A).1 this
  rw [← 𝔇.map_smul n a y j v hκ, e, 𝔇.map_smul n a 0 j v hκ, map_zero, zero_smul]

end

end SupportPointKillsSequences
end NearbyCycles

namespace ChangeOfWeight
namespace CharpolyCoefficientIndex

theorem limZHolds : SupportPointLimit := by
  intro l _ E A _ _ _ Δ Tp _ _ U 𝔇 𝒦₀ M j z hI hl h0 hz hzo
  have AK := (ChangeOfWeight.anchored_killing_holds A Δ Tp U 𝔇 l (Fact.out : l.Prime) 1 0 𝒦₀ (Or.inr h0)).1 M
  have key : ∀ f : ∀ n, 𝔇.H n, (∀ W : Pk.OpenStableSubmodule M, ∀ᶠ n in (U : Filter ℕ),
      ∀ j (v : (𝔇.D n (Pk.finiteQuotientModule M W)).X j), f n • v = 0) → z (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l) f) = 0 :=
    fun f hf => hz _ (fun v => AK f hf j v)
  refine ⟨fun f hf => key f fun W => ?_, fun o x ho => ?_⟩
  · filter_upwards [hf] with n hn
    intro j' v
    rw [hn, zero_smul]
  · have hsplit : (fun n => 𝔇.s n (algebraMap (OE E) A (o n))) =
        (fun n => 𝔇.s n (algebraMap (OE E) A (o n - x))) + (RingHom.pi fun n => 𝔇.s n) (algebraMap (OE E) A x) := by
      funext n
      simp only [Pi.add_apply, map_sub]
      exact (sub_add_cancel _ _).symm
    have halg : algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l) ((RingHom.pi fun n => 𝔇.s n) (algebraMap (OE E) A x)) =
        𝔇.alg l (algebraMap (OE E) A x) := rfl
    rw [hsplit, map_add, map_add, halg, hzo x, key, zero_add]
    intro W
    obtain ⟨k, hk⟩ := 𝔇.nil (Pk.finiteQuotientModule M W)
    have hl0 : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
    have hε : (0 : ℝ) < ‖(l : Ql l)‖ ^ k := pow_pos (norm_pos_iff.2 hl0) k
    filter_upwards [𝔇.lim.eventually_ge_atTop k, Metric.tendsto_nhds.1 ho _ hε] with n hn hd
    intro j' v
    rw [dist_eq_norm] at hd
    obtain ⟨c, hc⟩ := NearbyCycles.SupportPointKillsSequences.exDiv E (o n - x) k (by simpa using hd)
    refine NearbyCycles.SupportPointKillsSequences.smulZero 𝔇 n _ k hk hn _ ?_ j' v
    rw [hc, map_mul, map_pow, map_natCast, hI]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hl k)

end CharpolyCoefficientIndex
end ChangeOfWeight
