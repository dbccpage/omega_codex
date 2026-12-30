import Gln.Motives.AbelianVarieties.Model.UltraMatrices
import Gln.Motives.AbelianVarieties.BaseExistence.PlacesBelow
import Gln.Motives.AbelianVarieties.BaseExistence.MorphismsToTwists

noncomputable section
namespace AbelianMotives.BaseExistence₄
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Motives.Fields NumberField MeasureTheory Filter Topology
open GaussianFoundations.Integers (Cover Realisation placesOver)
open Maass RankTwoForms.Planes ShtukaTheory.ModelOverPrimes
open ShtukaTheory (AlgebraicPrime)
open GaussianFoundations.Large (Same)
variable {τ : Scale} {L L' : Lin} [World L] [World L'] {W : AllFields τ L}

structure Fits (W : AllFields τ L) (Zn : Zones L) : Prop where
  primes (p) : Zn.primes.div p = W.splitting.div p
  part (n 𝔭) : Same (Zn.div (overIdeal 𝔭)) (W.splitting.part n 𝔭)

def Zoned (W : AllFields τ L) : Prop := ∃ Zn : Zones L, Nonempty (Mx Zn) ∧ Fits W Zn

def zonesMap (Zn : Zones L) (φ : Ext L L') : Zones L' where
  div f := φ.div (Zn.div f)
  div_add h k := by rw [Zn.div_add h k, map_add]
  div_smul c _ h := by rw [Zn.div_smul c h, map_smul]
  div_inf h k := by rw [Zn.div_inf h k, φ.div_inf]
  divisorDegree_div h := by rw [φ.divisorDegree_div, Zn.divisorDegree_div h]

def matrixRuleMap {Zn : Zones L} (M : Mx Zn) (φ : Ext L L') : Mx (zonesMap Zn φ) where
  ultra := M.ultra
  le_atTop := M.le_atTop
  sites := M.sites
  countable := M.countable
  op a := φ.onMap (M.op a)
  op_one := by rw [M.op_one, φ.onMap_one]
  op_add h k := by rw [M.op_add h k, φ.onMap_add]
  op_mul h k := by rw [M.op_mul h k, φ.onMap_mul]
  op_congr h e := by rw [M.op_congr h e]
  on_op h := by rw [← φ.map_graph]; exact φ.on_iff.2 (M.on_op h)
  mor h := mor_map (M.mor h) φ
  rk_diagonal s := by
    convert M.rk_diagonal s using 2
    rw [← φ.rk_eq, φ.map_image, φ.map_top]

theorem Fits.map {Zn} (h : Fits W Zn) (φ : Ext L L') : Fits (W.map φ) (zonesMap Zn φ) where
  primes p := congrArg φ.div (h.primes p)
  part n 𝔭 := by
    have e : (W.map φ).splitting.part n 𝔭 = φ.div (W.splitting.part n 𝔭) := (map_smul φ.div _ _).symm
    rw [e]
    exact (Same.div_iff φ).2 (h.part n 𝔭)

theorem Zoned.map (h : Zoned W) (φ : Ext L L') : Zoned (W.map φ) :=
  let ⟨Zn, ⟨M⟩, f⟩ := h
  ⟨zonesMap Zn φ, ⟨matrixRuleMap M φ⟩, f.map φ⟩

theorem countable_place (n : ℕ) : Countable (Ideles.Place (layer n)) := by
  have : Countable (𝓞 (layer n)) := (Module.Free.chooseBasis ℤ (𝓞 (layer n))).equivFun.injective.countable
  have : Countable (Ideal (𝓞 (layer n))) :=
    Function.Surjective.countable (f := fun s : Finset (𝓞 (layer n)) => Ideal.span (s : Set (𝓞 (layer n)))) fun I => IsNoetherian.noetherian I
  exact Function.Injective.countable (f := fun 𝔭 : Ideles.Place (layer n) => 𝔭.asIdeal) fun _ _ => IsDedekindDomain.HeightOneSpectrum.ext

theorem Fits.ae_selects_prime_eq_of_fits [Sheaves L] [Places L] {Zn} (h : Fits W Zn) (p : Nat.Primes) :
    ∀ᵐ v ∂placesOver Zn.primes p, ∀ u, Zn.Selects v u → u.p = p ∧ SelectsPrimeBelow W.splitting v u := by
  have := countable_place
  have z {n} (𝔭 : Ideles.Place (layer n)) : 0 ≤ overIdeal 𝔭 := Set.indicator_nonneg fun _ _ => zero_le_one
  have key n (𝔭 : Ideles.Place (layer n)) : ∀ᵐ v, HasOrder v (Zn.div (overIdeal 𝔭)) (order (W.splitting.part n 𝔭) v) := by
    have d := Zn.div_nonneg (simple_overIdeal 𝔭) (z 𝔭)
    filter_upwards [ae_hasOrder d, (same_iff d (W.splitting.part_nonneg n 𝔭)).1 (h.part n 𝔭)] with v a e using e ▸ a
  filter_upwards [ae_liesOver Zn.primes p, (Integers.placesOver_ac Zn.primes p).ae_le (ae_all_iff.2 fun n => ae_all_iff.2 (key n))]
    with v l k u ⟨t, pos, s⟩
  have up : u.p = p := by
    have e := l.hasOrder.unique (s _ (simple_over p) (oneOn_univ p ▸ oneOn_nonneg _ _))
    by_contra n
    rw [oneOver, Set.indicator_of_notMem (by exact n), zero_mul] at e
    exact l.pos.ne' e
  refine ⟨up, fun n => (exists_lies n (up ▸ p.2)).imp fun 𝔭 m => ⟨?_, m⟩⟩
  rw [(k n 𝔭).unique (s _ (simple_overIdeal 𝔭) (z 𝔭)), overIdeal, Set.indicator_of_mem (by exact m), Pi.one_apply, one_mul]
  exact pos

structure Bounded {Q : Width τ} (a : ∀ i, Matrix (Fin (Q i)) (Fin (Q i)) Qbar) (f : AlgebraicPrime → ℝ) : Prop where
  simple : AlgebraicPrime.Simple f
  field : ∃ K : IntermediateField ℚ Qbar, FiniteDimensional ℚ K ∧ ∀ᶠ i in τ.𝒰, ∀ x y, a i x y ∈ K
  integral : ∃ S : Finset ℕ, ∀ᶠ i in τ.𝒰, ∀ v : AlgebraicPrime, v.p ∉ S → ∀ x y, v.abs (a i x y) ≤ 1
  le (v : AlgebraicPrime) : ∀ s > f v, ∀ᶠ i in τ.𝒰, ∀ x y, v.abs (a i x y) ≤ Real.exp (s * τ.N i)

structure Stages (W : AllFields τ L) (Δ : ℕ → (AlgebraicPrime → ℝ) → L.Div) : Prop where
  add (n) {f g} : AlgebraicPrime.Simple f → AlgebraicPrime.Simple g → Δ n (f + g) = Δ n f + Δ n g
  smul (n) (c : ℝ) {f} : AlgebraicPrime.Simple f → Δ n (c • f) = c • Δ n f
  inf (n) {f g} : AlgebraicPrime.Simple f → AlgebraicPrime.Simple g → Δ n (f ⊓ g) = Δ n f ⊓ Δ n g
  degree_eq₂ {f} : AlgebraicPrime.Simple f → ∀ᶠ n in atTop, ddeg (Δ n f) = ∫ u, f u
  primes (n) (p : Nat.Primes) : Δ n (oneOver p) = W.splitting.div p
  part (m 𝔭) : ∀ᶠ n in atTop, Δ n (overIdeal 𝔭) = W.splitting.part m 𝔭
  adm {Q : Width τ} {a : ∀ i, Matrix (Fin (Q i)) (Fin (Q i)) Qbar} {f} : Bounded a f → Entries Adm a
  mor {Q} (F : Frame W Q) {a f} : Bounded a f → ∀ᶠ n in atTop, (F.act a).Mor 0 fun _ => Δ n f

end AbelianMotives.BaseExistence₄
