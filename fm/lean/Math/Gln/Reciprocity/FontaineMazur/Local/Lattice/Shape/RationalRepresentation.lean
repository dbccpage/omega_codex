import Gln.Reciprocity.FontaineMazur.Local.Lattice.RepresentationBoxes
import Gln.Reciprocity.FontaineMazur.Local.Monodromy.IntegralForm
import Gln.Reciprocity.FontaineMazur.Local.Towers.Frobenius

noncomputable section

open Real NumberField Filter FontaineMazurTheory.Boxes FontaineMazurTheory.Local.Lattice

namespace FontaineMazurTheory.Local

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} (T : Tower K Ω G) {ℓ : ℕ} [Fact ℓ.Prime] {B : Character.AdicBase ℓ} {bad : Finset ℕ} {w r : ℕ}
  {R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) B.Adic}

namespace IsIntegralForm

variable (h : IsIntegralForm B bad w R) (n : ℕ)

variable (R) in
def reduce : Gal(Ω/ℚ) →* (Matrix (Fin r) (Fin r) (Res B.toBase n))ˣ := ((Ideal.Quotient.mk _).mapMatrix.toMonoidHom.comp R).toHomUnits

theorem reduce_eq_one {g} : reduce R n g = 1 ↔ ∀ j l, B.gen ^ n ∣ (R g - 1) j l := by
  rw [Units.ext_iff, Units.val_one, ← (Ideal.Quotient.mk (.span {B.gen ^ n})).mapMatrix.map_one, ← Matrix.ext_iff]
  exact forall₂_congr fun _ _ => Ideal.Quotient.eq.trans Ideal.mem_span_singleton

def level : Level Ω where
  toSubgroup := (reduce R n).ker
  isOpen' := (reduce R n).ker.isOpen_of_mem_nhds (g := 1) ((h.eventually_dvd n).mono fun _ => (reduce_eq_one n).2)

theorem mem_level {g} : g ∈ h.level n ↔ ∀ j l, B.gen ^ n ∣ (R g - 1) j l := reduce_eq_one n

theorem ramified_level : Primes.ramified (h.level n).Fixed ⊆ bad :=
  (Lifting.ramified_subset_iff _).2 fun g hg => (h.mem_level n).2 (by simp [h.unramified g hg])

theorem logRootDiscr_level : logRootDiscr (h.level n).Fixed ≤ (∑ p ∈ bad, (log p + r ^ 2 * B.unit)) * (n + 1) := by
  have le : log (Module.finrank ℚ (h.level n).Fixed) ≤ r ^ 2 * (n * B.unit) := by
    rw [Level.finrank_eq, show (h.level n).toSubgroup.index = _ from Subgroup.index_ker (reduce R n), ← log_card_res]
    refine (Fine.Scale.log_natCast_mono (Nat.card_le_card_of_injective _
      (Units.val_injective.comp (reduce R n).range.subtype_injective))).trans_eq ?_
    rw [← Nat.card_congr Matrix.of, Nat.card_fun, Nat.card_fun]; simp; ring
  rw [Finset.sum_mul]
  refine (Primes.logRootDiscr_le_sum _).trans ((Finset.sum_le_sum_of_subset_of_nonneg (h.ramified_level n) fun _ _ _ => by positivity).trans
    (Finset.sum_le_sum fun p _ => ?_))
  have := B.unit_pos
  nlinarith [show 0 ≤ log p * n by positivity, show 0 ≤ r ^ 2 * B.unit by positivity]

@[simps] def rep : Lattice.Rep T B.toBase (Fin r) where
  sub := ⊤
  adic := R
  adic_one := R.map_one
  adic_mul _ _ := R.map_mul ..
  span := h.span.imp fun _ k X => Submodule.span_mono (Set.range_subset_iff.2 fun g => by exact ⟨⟨g, trivial⟩, rfl⟩) (k X)
  level := h.level
  antitone _ _ le _ m := (h.mem_level _).2 fun j l => (pow_dvd_pow _ le).trans ((h.mem_level _).1 m j l)
  of_mem m := ⟨trivial, (h.mem_level _).1 m⟩
  β := w / 2
  real _ := 1
  real_one := rfl
  real_mul _ _ := (one_mul _).symm
  norm_le _ _ _ := by rw [Matrix.one_apply]; split_ifs <;> simp
  lipschitz := ⟨0, by simp⟩

theorem exp_half_mul {p : ℕ} (hp : p.Prime) : exp (w / 2 * log p) = √p ^ w := by
  rw [div_mul_comm, mul_comm, exp_nat_mul, exp_half, exp_log (Nat.cast_pos.2 hp.pos)]

include h in
theorem exists_trace {v : T.Place} (hp : (T.prime v).Prime) (good : T.prime v ∉ bad) (κ : K) : ∃ a : 𝓞 B.E,
    (R (T.gal (κ⁻¹ * T.sheet v * κ))).trace = algebraMap _ _ a ∧ ‖B.emb a‖ ≤ r * exp (w / 2 * log (T.prime v)) :=
  (h.trace (Character.IsGoodFrobenius.conj ⟨hp, good, T.isFrobenius v hp⟩ (T.gal κ)) 1).imp fun a k =>
    ⟨by simp [k.1], by simpa [exp_half_mul hp] using k.2⟩

variable [Registers G] [NeZero r]

theorem nonempty_far (σ) : Nonempty (Far (h.rep T) σ False) :=
  Lattice.Rep.nonempty_far False.elim ⟨r, fun v hp good κ _ => by simpa using h.exists_trace T hp good κ⟩ h.ramified_level
    (by have := B.unit_pos; positivity) h.logRootDiscr_level

variable {T} {σ : PadicAlgCl ℓ →+* ℂ} {U : K → Matrix (Fin r) (Fin r) ℂ} (hU : T.Realises σ ⊤ w (fun g => B.toCl (R g).trace) U)

@[simps!] def realRep : Lattice.Rep T B.toBase (Fin r) :=
  have one : U 1 = 1 := (Unitary.toUnits ⟨_, hU.unitary (a := 1) trivial⟩).isUnit.mul_eq_left.1 <|
    (hU.map_mul (a := 1) (b := 1) trivial trivial).symm.trans (congrArg U (one_mul 1))
  { h.rep T with
    real := U
    real_one := one
    real_mul := hU.map_mul
    norm_le m := entry_norm_bound_of_unitary (hU.unitary m)
    lipschitz := hU.lipschitz.imp fun _ k a => one ▸ k a 1 }

theorem nonempty_far_real (conductor : T.LogConductor) {τ} (emb : B.embedding τ = σ.comp B.j) : Nonempty (Far (h.realRep hU) τ True) := by
  refine Lattice.Rep.nonempty_far (bad := T.bad ∪ bad) (fun _ => conductor) ⟨r, fun v hp good κ _ => ?_⟩ (fun n => (h.ramified_level n).trans Finset.subset_union_right)
    (by have := B.unit_pos; positivity) h.logRootDiscr_level
  rw [Finset.notMem_union] at good
  obtain ⟨a, eq, le⟩ := h.exists_trace T hp good.2 κ
  have tr := hU.trace_eq v hp good.1 κ 1
  rw [pow_one, one_mul, eq, B.toCl_algebraMap] at tr
  refine ⟨a, by simpa [realRep] using eq, by simpa using le, fun _ => ?_⟩
  change (exp (w / 2 * _) : ℝ) * (U _).trace * _ = _
  rw [exp_half_mul hp, tr, Complex.ofReal_pow, mul_div_cancel₀ _ (by simp [hp.ne_zero]), B.emb_apply, emb]; simp

end IsIntegralForm

end FontaineMazurTheory.Local
