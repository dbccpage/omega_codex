import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.UniformiserPowers
import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.Frobenius
import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.Langton

namespace Maass.Reduction.ValuationRanks.Valuations
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Lin.Sub Filter Topology MeasureTheory
noncomputable section

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Z : Flow} {ι κ : Type} [Finite ι] [Finite κ] {v : L.Place} {ϖ : Powers v} {p : ℕ}

def numbersOf {τ : Scale} (𝓦 : Wide τ ℚ L) (h : ∀ p, Θ.primes.div p = 𝓦.div (spot p)) (p) : Numbers (Θ.primes.div p) := h p ▸ numbers p 𝓦

theorem ae_ord_pos (p) : ∀ᵐ v ∂placesOver Θ.primes p, 0 < ord (Θ.primes.div p) v :=
  (Motives.ae_liesOver Θ.primes p).mono fun v h => by simp [ord, h.hasOrder.ordAt, h.pos.le, h.pos]

variable [Integers.Large L]

theorem ae_sound (N : ∀ p, Numbers (Θ.primes.div p)) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ᵐ v ∂placesOver Θ.primes p, OnOrbit Θ p v → ∃ o : 0 < ord _ v, Sound Θ p ((N p).powers o) := by
  filter_upwards [(Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite).eventually (eventually_oneOrbit Θ)] with p h
  filter_upwards [ae_ord_pos p, (placesOver_ac _ p).ae_le ((N p).ae_sound Θ p.2.one_lt (h p.2))] with v o h k using ⟨o, h o k⟩

theorem likely_sound (N : ∀ p, Numbers (Θ.primes.div p)) :
    ∀ᶠ x : PrimePlace L in likely Θ.primes, ∃ o : 0 < ord (Θ.primes.div x.1) x.2, Sound Θ x.1 ((N x.1).powers o) := by
  have := likely_of_ae (Q := fun x : PrimePlace L => OnOrbit Θ x.1 x.2 → ∃ o : 0 < ord (Θ.primes.div x.1) x.2, Sound Θ x.1 ((N x.1).powers o)) (ae_sound N)
  filter_upwards [this, Primes.likely_moved Θ, ThetaPeriods.period Θ.cover.toAbove] with x h a b using h ⟨a, b _ _⟩

namespace Sound
variable (h : Sound Θ p ϖ) {N : SubField L} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
include h

theorem frobenius_closure (l : 1 < p) (E : GalExt Θ.field N G) (c : IsClosure Θ.field N) : ∃ θ : PartialFieldEmb N L, ϖ.Multiplies ϖ θ p ∧
    ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, (Θ.field X → θ X = Fr Θ (Real.log p) X) ∧ (N X → N (θ X) ∧ ϖ.Agree (θ X) X) := by
  obtain ⟨β, theta, k, -⟩ := (theorem4 Θ).automorphisms E c
  have e {ι : Type} [Finite ι] {X : L.Sub ι} : Θ.field X → β (Real.log p) X = Fr Θ (Real.log p) X := fieldOf_ext _ _ E.le le_rfl
    (fun n => (((k _ _ (E.le (Θ.constants_le n))).2.2 _).2.1 n).trans (Θ.cover.act.const _ n).symm) fun t => (theta ..).trans (Fr_theta ..).symm
  obtain ⟨g, a⟩ := h.exists_frobenius E _ e
  have e' {ι : Type} [Finite ι] {X : L.Sub ι} (m : Θ.field X) := (congrArg (β (Real.log p) ·) ((E.fixed_iff.1 m).2 g)).trans (e m)
  exact ⟨_, (h.multiplies l E.le ((β _).comp (E g) fun _ _ _ => E.mem g) e' a).2, e', fun m => ⟨((k _ _ (E.mem g m)).2.2 _).1, a m⟩⟩

theorem frobenius (l : 1 < p) (N : Cover Θ Z) : ∃ z ∈ N.act.periods v, Z.pos z = Real.log p ∧ ϖ.Multiplies ϖ (N.act z) p ∧
    ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N.field X → ϖ.Agree (N.act z X) X := by
  have e {z} (e : Z.pos z = Real.log p) {ι : Type} [Finite ι] {X : L.Sub ι} : Θ.field X → N.act z X = Fr Θ (Real.log p) X := N.apply_eq Θ.cover.toAbove e
  obtain ⟨g, a⟩ := h.exists_frobenius N.galExt _ (e (Z.pos_real _))
  have pos : Z.pos (g * Z.real (Real.log p)) = Real.log p := by rw [Z.pos_mul, Z.pos_real, show Z.pos g = 0 from g.2, zero_add]
  have a {ι : Type} [Finite ι] {X : L.Sub ι} (m : N.field X) : ϖ.Agree (N.act (g * Z.real (Real.log p)) X) X := N.act.mul_apply _ _ m ▸ a m
  exact ⟨_, fun _ _ _ m => (a m).val_eq, pos, (h.multiplies l N.le _ (e pos) a).2, a⟩

theorem langton (E : GalExt Θ.field N G) {A J : Type} [Fintype A] [Fintype J] {K : A → J → L.Sub Unit} (m : ∀ a j, N (K a j))
    (dec : ∀ a, Finset.univ.sup (K a) = ⊤ ∧ ∑ j, rk (K a j) = 1) {η : ℝ} (pos : 0 < η) {k : Lin} [Tensor k] {𝒰 : Ultrafilter ℕ}
    (u : ↑𝒰 ≤ (atTop : Filter ℕ)) {x : Galois.Point (FieldUltrapower 𝒰 L) k} (r : ϖ.depths.IsReduction (𝓝[>] 0) x) :
    ∃ T : ℕ → Aut L, (∀ n, T n ∈ autOver N.toClass) ∧ ∀ X, N.upow 𝒰 X →
      Fintype.card A * (1 - rk X - η) ≤ ∑ a, ∑ j, exc (x (ulim 𝒰 fun n => (T n).1.image (K a j))) (x X) :=
  Valuations.langton (Θ.constants_le.trans E.le) (fun _ _ l => (h.scale l).imp fun _ k => ⟨E.le k.1, k.2⟩)
    (fun φ m => by simpa using (h.finite E m (Lin.Map.isUnit_iff.1 φ.isUnit)).1) m dec pos u r

end Sound

theorem eventually_reduces (N : Cover Θ Z) (f : Mat ι κ) {A : L.Sub ι} (m : N.field A) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ p : Nat.Primes in cofinite,
    ∀ v, OnOrbit Θ p v → ∀ (ϖ : Powers v) (k : Lin) [Tensor k] (x : Galois.Point L k), ϖ.Reduces (𝓝[>] 0) x →
      ∀ z, rk ((x (N.act z A)).map f) ∈ Set.Icc (rk (A.map f) - ε) (rk (A.map f)) := by
  filter_upwards [Primes.eventually_place N m (N.field.comap (f := f) N.field.bot) pos] with p h v o ϖ k _ x r z
  obtain ⟨g, e⟩ := N.galExt.conjugate_point (N.act (Z.real (Real.log p))) (.refl _) ⟨val v, val_perm v⟩ ⟨val v, val_perm v⟩ fun _ _ X m =>
    (o.period m).symm.trans (congrArg _ (N.apply_eq Θ.cover.toAbove (Z.pos_real _) m).symm)
  replace h := h v o.moved (g * Z.real (Real.log p)) (fun _ _ X m => N.act.mul_apply _ _ m ▸ (e m).symm)
    (by rw [Z.pos_mul, Z.pos_real, show Z.pos g = 0 from g.2, zero_add]) z
  have exc {K : Lin} [Ranked K] (A : K.Sub ι) : exc A (ker f) = rk (A.map f) := by linarith [excess_eq_rank_sub_rank_inf₂ A (ker f), rk_exact f A]
  rw [N.act.const z (Neutral.comap Neutral.bot), val_comap _ _ Neutral.bot, Lax.map_bot, exc, exc] at h
  refine isClosed_Icc.mem_of_tendsto (r _ _) (eventually_nhdsWithin_of_forall fun s p =>
    ⟨le_trans (by simpa) (ϖ.rk_le_rOn _ (.ofMat f) p), (ϖ.rOn_le_rk ..).trans ?_⟩)
  rw [Lin.Map.image_ofMat, ← (N.act z).map_map f m, (N.act z).rk_eq (N.field.map m)]

end
end Maass.Reduction.ValuationRanks.Valuations
