import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Nat.Find
import Mathlib
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.WildInertia
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.SmallExtensions
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData
section

noncomputable section
namespace NearbyCycles
namespace SlowIndex
open Filter
def kap (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.findGreatest (fun k => f k ≤ n) n
theorem kap_spec (f : ℕ → ℕ) (n : ℕ) : kap f n = 0 ∨ f (kap f n) ≤ n := by
  by_cases h : kap f n = 0
  · exact Or.inl h
  · exact Or.inr (Nat.findGreatest_of_ne_zero (P := fun k => f k ≤ n) (n := n) rfl h)
theorem kap_tendsto (f : ℕ → ℕ) : Tendsto (kap f) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun K => ⟨max K (f K), fun n hn => ?_⟩
  exact Nat.le_findGreatest (le_of_max_le_left hn) (le_of_max_le_right hn)
end SlowIndex
end NearbyCycles
end
end
section

open IsLocalRing

namespace NearbyCycles
namespace ResidueFiniteness₂

theorem resFin {O A : Type} [CommRing O] [IsLocalRing O] [CommRing A] [IsLocalRing A] [Algebra O A]
    (res : ∀ x : A, ∃ o : O, x - algebraMap O A o ∈ maximalIdeal A) (hf : Finite (ResidueField O)) :
    Finite (A ⧸ maximalIdeal A) := by
  letI : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field _
  let f : O →+* A ⧸ maximalIdeal A := (Ideal.Quotient.mk _).comp (algebraMap O A)
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨o, ho⟩ := res x
    exact ⟨o, (Ideal.Quotient.eq.2 ho).symm⟩
  have hk : RingHom.ker f = maximalIdeal O :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective f hs)
  have h2 : Finite (O ⧸ RingHom.ker f) := by rw [hk]; exact hf
  exact Finite.of_equiv _ (RingHom.quotientKerEquivOfSurjective hs).toEquiv

end ResidueFiniteness₂
end NearbyCycles
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Filter

noncomputable section
namespace NearbyCycles.ExistsGaloisFieldSequence

theorem fn_ex (l : ℕ) (hl : 0 < l) (L : Fld) [FiniteDimensional ℚ L] (F : ℕ → Fld)
    (hF : ∀ n, FiniteDimensional ℚ (F n)) : ∃ Fn : ℕ → Fld, ∀ n, FiniteDimensional ℚ (Fn n) ∧ GalOver ⊥ (Fn n) ∧
      L ≤ Fn n ∧ cyc (l ^ n) ≤ Fn n ∧ F n ≤ Fn n := by
  have key : ∀ n, ∃ N : Fld, FiniteDimensional ℚ N ∧ GalOver ⊥ N ∧ L ≤ N ∧ cyc (l ^ n) ≤ N ∧ F n ≤ N := by
    intro n
    have := hF n
    have : FiniteDimensional ℚ (cyc (l ^ n)) := fd_cyc (pow_pos hl n)
    obtain ⟨N, fN, leN, nN⟩ := CharactersWithLocalConditions.exists_normal (F n ⊔ L ⊔ cyc (l ^ n))
    exact ⟨N, fN, ⟨bot_le, fun g _ h hh => nN g h hh⟩, le_trans (le_trans le_sup_right le_sup_left) leN,
      le_trans le_sup_right leN, le_trans (le_trans le_sup_left le_sup_left) leN⟩
  choose Fn hFn using key
  exact ⟨Fn, hFn⟩

theorem lim_ex {l : ℕ} [Fact l.Prime] {E : Cf l} (fd : FiniteDimensional ℚ_[l] E) (U : Ultrafilter ℕ)
    (a : G → OE E) : ∃ x : (ℕ → G) → OE E, ∀ γ : ℕ → G,
      Tendsto (fun n => ((a (γ n) : OE E) : Ql l)) (U : Filter ℕ) (nhds ((x γ : OE E) : Ql l)) := by
  have hc := isCompact_coefficientRing fd
  have key : ∀ γ : ℕ → G, ∃ o : OE E,
      Tendsto (fun n => ((a (γ n) : OE E) : Ql l)) (U : Filter ℕ) (nhds (o : Ql l)) := by
    intro γ
    obtain ⟨y, hy, hl⟩ := hc.ultrafilter_le_nhds
      (U.map fun n => ((a (γ n) : OE E) : Ql l)) (by
        rw [Ultrafilter.coe_map, Filter.le_principal_iff]
        exact Filter.mem_map.2 (Filter.univ_mem' fun n => (a (γ n)).2))
    exact ⟨⟨y, hy⟩, hl⟩
  choose x hx using key
  exact ⟨x, hx⟩

end NearbyCycles.ExistsGaloisFieldSequence
end
end
section

open CharactersWithLocalConditions

noncomputable section
namespace NearbyCycles
namespace ExistsTransversal

theorem trans_ex (L : Fld) [FiniteDimensional ℚ L] (cx : G) :
    ∃ (dL : ℕ) (cc : Fin dL → Fin dL) (σk : Fin dL → G), (∀ g : G, ∃! k, g * (σk k)⁻¹ ∈ Gal L) ∧
      ∀ k, cx * σk k * (σk (cc k))⁻¹ ∈ Gal L := by
  have : Finite (G ⧸ Gal L) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal L)
  let e : G ⧸ Gal L ≃ Fin (Nat.card (G ⧸ Gal L)) := Finite.equivFin _
  let σk : Fin (Nat.card (G ⧸ Gal L)) → G := fun k => ((e.symm k).out)⁻¹
  have key : ∀ (g : G) k, g * (σk k)⁻¹ ∈ Gal L ↔ e ((g⁻¹ : G) : G ⧸ Gal L) = k := by
    intro g k
    simp only [σk, inv_inv]
    rw [show g * (e.symm k).out = (g⁻¹)⁻¹ * (e.symm k).out by rw [inv_inv], ← QuotientGroup.eq,
      QuotientGroup.out_eq', Equiv.eq_symm_apply]
  refine ⟨_, fun k => e (((cx * σk k)⁻¹ : G) : G ⧸ Gal L), σk, fun g => ⟨_, (key g _).2 rfl, fun k hk => ((key g k).1 hk).symm⟩,
    fun k => (key _ _).2 rfl⟩

end ExistsTransversal
end NearbyCycles
end
end
section

open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace NearbyCycles
namespace CyclotomicCharacterFrobeniusBound

variable {l : ℕ} [hl : Fact l.Prime]

theorem norm_le_of {K : ℕ} {y : ℤ_[l]} (h : PadicInt.toZModPow K y = 0) :
    ‖algebraMap ℚ_[l] (Ql l) (y : ℚ_[l])‖ ≤ ‖(l : Ql l)‖ ^ K := by
  have e2 : y ∈ Ideal.span {(l : ℤ_[l]) ^ K} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, h]
  have e3 := (PadicInt.norm_le_pow_iff_mem_span_pow _ K).2 e2
  calc ‖algebraMap ℚ_[l] (Ql l) (y : ℚ_[l])‖ = ‖y‖ := by
        rw [norm_algebraMap']; exact PadicInt.norm_def.symm
    _ ≤ (l : ℝ) ^ (-(K : ℤ)) := e3
    _ = ‖(l : Ql l)‖ ^ K := by
        rw [← map_natCast (algebraMap ℚ_[l] (Ql l)), norm_algebraMap', Padic.norm_p, zpow_neg, zpow_natCast,
          inv_pow]

theorem cyclotomic_toZModPow_eq_one {K : ℕ} {h : G} (hh : h ∈ Gal (cyc (l ^ K))) :
    PadicInt.toZModPow K (WeilDeligneTheory.padicCyclotomicCharacter₃ l h).val = 1 := by
  have l0 : l ^ K ≠ 0 := pow_ne_zero _ hl.out.ne_zero
  have : NeZero (l ^ K) := ⟨l0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (l ^ K)
  have h1 : h ζ = ζ := mem_Gal_cyc.1 hh ζ hζ.pow_eq_one
  rw [WeilDeligneTheory.padicCyclotomicCharacter_spec h hζ.pow_eq_one] at h1
  have h2 := (WeilDeligneTheory.prim_pow_eq hζ l0 (PadicInt.toZModPow K (WeilDeligneTheory.padicCyclotomicCharacter₃ l h).val).val 1).1 (by rw [h1, pow_one])
  rwa [ZMod.natCast_zmod_val, Nat.cast_one] at h2

theorem eps_def (g : G) : eps l g = algebraMap ℚ_[l] (Ql l) (((WeilDeligneTheory.padicCyclotomicCharacter₃ l g : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) := rfl

theorem cong {m cP : ℕ} {N : Fld} (hcyc : cyc (l ^ (cP + 1)) ≤ N) {g₀ : G}
    (heps : ∀ k, 0 < k → k ≤ m → ‖(l : Ql l)‖ ^ (cP + 1) < ‖eps l g₀ ^ (2 * k) - 1‖)
    {ℓ : ℕ} (hℓ : ℓ.Prime) {P : Ideal Zb} (hP : P.IsMaximal) (hℓP : (ℓ : Zb) ∈ P)
    (hF : ∀ φ, IsFrob ⊥ P φ → ∃ h ∈ Gal N, φ⁻¹ = g₀ * h) :
    ∀ k, 0 < k → k ≤ m → ¬ l ^ (cP + 1) ∣ ℓ ^ (2 * k) - 1 := by
  intro k hk hkm hd
  by_cases hle : ℓ = l
  · subst hle
    have h1 : ℓ ∣ ℓ ^ (2 * k) - 1 := (dvd_pow_self ℓ (by omega : cP + 1 ≠ 0)).trans hd
    have h2 : ℓ ∣ ℓ ^ (2 * k) := dvd_pow_self ℓ (by omega)
    have h3 := Nat.dvd_sub h2 h1
    have h4 : ℓ ^ (2 * k) - (ℓ ^ (2 * k) - 1) = 1 := by
      have := Nat.one_le_pow (2 * k) ℓ hℓ.pos; omega
    rw [h4] at h3
    exact hℓ.one_lt.ne' (Nat.dvd_one.1 h3)
  have hlP : (l : Zb) ∉ P := fun h => by
    have h' : ((l : ℤ) : Zb) ∈ P := by exact_mod_cast h
    have := (int_mem hℓ hP hℓP (l : ℤ)).1 h'
    exact hle ((Nat.prime_dvd_prime_iff_eq hℓ hl.out).1 (by exact_mod_cast this))
  have := nf ⊥
  haveI := hP
  obtain ⟨φ, hφ⟩ := exists_frob ⊥ P
  obtain ⟨h, hh, e⟩ := hF φ hφ
  have hφv : (WeilDeligneTheory.padicCyclotomicCharacter₃ l φ).val = ℓ := by
    rw [WeilDeligneTheory.padicCyclotomicCharacter_frobenius₂ hlP hφ, GaloisComparison.qq, card_bot hℓ hP hℓP]
  have hhv : PadicInt.toZModPow (cP + 1) (WeilDeligneTheory.padicCyclotomicCharacter₃ l h).val = 1 := cyclotomic_toZModPow_eq_one (Gal_anti hcyc hh)
  have e1 : g₀ * h * φ = 1 := by rw [← e, inv_mul_cancel]
  have e2 : (WeilDeligneTheory.padicCyclotomicCharacter₃ l g₀).val * (WeilDeligneTheory.padicCyclotomicCharacter₃ l h).val * (WeilDeligneTheory.padicCyclotomicCharacter₃ l φ).val = 1 := by
    have := congrArg (fun u : ℤ_[l]ˣ => (u : ℤ_[l])) (congrArg (WeilDeligneTheory.padicCyclotomicCharacter₃ l) e1)
    simpa [map_mul] using this
  have e3 : PadicInt.toZModPow (cP + 1) (WeilDeligneTheory.padicCyclotomicCharacter₃ l g₀).val * (ℓ : ZMod (l ^ (cP + 1))) = 1 := by
    have := congrArg (PadicInt.toZModPow (cP + 1)) e2
    rwa [map_mul, map_mul, hhv, hφv, map_natCast, mul_one, map_one] at this
  have e4 : (ℓ : ZMod (l ^ (cP + 1))) ^ (2 * k) = 1 := by
    have := (CharP.cast_eq_zero_iff (ZMod (l ^ (cP + 1))) (l ^ (cP + 1)) (ℓ ^ (2 * k) - 1)).2 hd
    rwa [Nat.cast_sub (Nat.one_le_pow _ _ hℓ.pos), Nat.cast_pow, Nat.cast_one, sub_eq_zero] at this
  have e5 : PadicInt.toZModPow (cP + 1) ((WeilDeligneTheory.padicCyclotomicCharacter₃ l g₀).val ^ (2 * k) - 1) = 0 := by
    rw [map_sub, map_pow, map_one, sub_eq_zero]
    calc PadicInt.toZModPow (cP + 1) (WeilDeligneTheory.padicCyclotomicCharacter₃ l g₀).val ^ (2 * k)
        = PadicInt.toZModPow (cP + 1) (WeilDeligneTheory.padicCyclotomicCharacter₃ l g₀).val ^ (2 * k) * (ℓ : ZMod (l ^ (cP + 1))) ^ (2 * k) := by
          rw [e4, mul_one]
      _ = (PadicInt.toZModPow (cP + 1) (WeilDeligneTheory.padicCyclotomicCharacter₃ l g₀).val * (ℓ : ZMod (l ^ (cP + 1)))) ^ (2 * k) := by
          rw [mul_pow]
      _ = 1 := by rw [e3, one_pow]
  have e6 : eps l g₀ ^ (2 * k) - 1 =
      algebraMap ℚ_[l] (Ql l) ((((WeilDeligneTheory.padicCyclotomicCharacter₃ l g₀).val ^ (2 * k) - 1 : ℤ_[l])) : ℚ_[l]) := by
    rw [eps_def, ← map_pow, ← map_one (algebraMap ℚ_[l] (Ql l)), ← map_sub, PadicInt.coe_sub, PadicInt.coe_pow,
      PadicInt.coe_one]
  have := heps k hk hkm
  rw [e6] at this
  exact absurd (norm_le_of e5) (not_le.2 this)

end CyclotomicCharacterFrobeniusBound
end NearbyCycles
end
end
section

open scoped NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement Filter Topology

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace NearbyCycles
namespace CyclotomicCharacterFrobeniusNorm
variable {l : ℕ} [Fact l.Prime]

theorem norm_sub_one {K : ℕ} {u : ℤ_[l]} (h : PadicInt.toZModPow K u = 1) :
    ‖algebraMap ℚ_[l] (Ql l) (u : ℚ_[l]) - 1‖ ≤ ‖(l : Ql l)‖ ^ K := by
  have e2 : u - 1 ∈ Ideal.span {(l : ℤ_[l]) ^ K} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, h, map_one, sub_self]
  have e3 := (PadicInt.norm_le_pow_iff_mem_span_pow _ K).2 e2
  calc ‖algebraMap ℚ_[l] (Ql l) (u : ℚ_[l]) - 1‖ = ‖((u - 1 : ℤ_[l]) : ℚ_[l])‖ := by
        rw [← map_one (algebraMap ℚ_[l] (Ql l)), ← map_sub, norm_algebraMap', PadicInt.coe_sub, PadicInt.coe_one]
    _ = ‖u - 1‖ := PadicInt.norm_def.symm
    _ ≤ (l : ℝ) ^ (-(K : ℤ)) := e3
    _ = ‖(l : Ql l)‖ ^ K := by
        rw [← map_natCast (algebraMap ℚ_[l] (Ql l)), norm_algebraMap', Padic.norm_p, zpow_neg, zpow_natCast,
          inv_pow]

theorem eps_mod {K : ℕ} {g : G} (hg : g ∈ Gal (cyc (l ^ K))) :
    PadicInt.toZModPow K ((WeilDeligneTheory.padicCyclotomicCharacter₃ l g : ℤ_[l]ˣ) : ℤ_[l]) = 1 := by
  have := congrArg (fun u : (ZMod (l ^ K))ˣ => (u : ZMod (l ^ K))) (PolarisedDeformation.df3.mem_cyc_iff.1 hg)
  simpa [PolarisedDeformation.df3.kap, WeilDeligneTheory.padicCyclotomicCharacter₃] using this

theorem eps_near {K : ℕ} {g : G} (hg : g ∈ Gal (cyc (l ^ K))) : ‖eps l g - 1‖ ≤ ‖(l : Ql l)‖ ^ K :=
  norm_sub_one (eps_mod hg)

theorem norm_l_lt : ‖(l : Ql l)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[l] (Ql l)), norm_algebraMap', Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)

theorem eps_one : eps l 1 = 1 := by
  have h := LocalLiftingRing.B.eps_mul (l := l) 1 1
  rw [one_mul] at h
  have h0 : eps l 1 ≠ 0 := by
    unfold eps; rw [map_ne_zero_iff _ (algebraMap ℚ_[l] (Ql l)).injective]
    intro h'; exact (Units.ne_zero _) (PadicInt.coe_eq_zero.1 h')
  have := mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)
  exact this

theorem eps_inv (g : G) : eps l g⁻¹ * eps l g = 1 := by
  rw [← LocalLiftingRing.B.eps_mul, inv_mul_cancel, eps_one]

theorem l_notin {L : Fld} [NumberField L] {w : TameTaylorWilesSystems.Pl L} {P : Ideal Zb} (hw : TameTaylorWilesSystems.Ov w P)
    (hl : ¬ l ∣ Ideal.absNorm w.asIdeal) : (l : Zb) ∉ P := by
  intro h
  have h1 : ((l : 𝓞 L)) ∈ w.asIdeal := by
    rw [← hw.2]; show algebraMap (𝓞 L) Zb (l : 𝓞 L) ∈ P; simpa using h
  apply hl
  have h2 : Ideal.absNorm w.asIdeal ∣ Ideal.absNorm (Ideal.span {((l : ℤ) : 𝓞 L)}) :=
    Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.2 (by simpa using h1))
  rw [Ideal.absNorm_span_singleton, show ((l : ℤ) : 𝓞 L) = algebraMap ℤ (𝓞 L) (l : ℤ) from rfl,
    Algebra.norm_algebraMap, Int.natAbs_pow, Int.natAbs_natCast] at h2
  obtain ⟨i, -, he⟩ := (Nat.dvd_prime_pow (Fact.out : l.Prime)).1 h2
  rcases i with _ | i
  · rw [pow_zero, Ideal.absNorm_eq_one_iff] at he; exact absurd he w.isPrime.ne_top
  · rw [he]; exact dvd_pow_self l (Nat.succ_ne_zero i)

theorem cyclotomic_frobenius_eq_absNorm {L : Fld} [NumberField L] {w : TameTaylorWilesSystems.Pl L} {P : Ideal Zb} {γ : G} (hw : TameTaylorWilesSystems.Ov w P)
    (hl : ¬ l ∣ Ideal.absNorm w.asIdeal) (hγ : IsFrob L P γ⁻¹) : eps l γ⁻¹ = (Ideal.absNorm w.asIdeal : Ql l) := by
  haveI := hw.1
  rw [LocalLiftingRing.B.eps_frob hw.1 (l_notin hw hl) hγ, GaloisComparison.qq, Ideal.absNorm_apply, Submodule.cardQuot_apply, hw.2]

theorem limit_mul_eps_eq_one {L : Fld} [NumberField L] {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) {Fn : ℕ → Fld}
    (hF : ∀ n, cyc (l ^ n) ≤ Fn n) {g σ : G} {γ : ℕ → G} {ℓ : ℕ → ℕ} {qL : Ql l}
    (hγ : ∀ n, ∃ h ∈ Gal (Fn n), γ n = σ * (g * h) * σ⁻¹)
    (hw : ∀ n, ∃ w : TameTaylorWilesSystems.Pl L, (∃ P, TameTaylorWilesSystems.Ov w P ∧ IsFrob L P (γ n)⁻¹) ∧ Ideal.absNorm w.asIdeal = ℓ n)
    (hl : ∀ n, ¬ l ∣ ℓ n) (ht : Tendsto (fun n => (ℓ n : Ql l)) (U : Filter ℕ) (nhds qL)) : qL * eps l g = 1 := by
  choose hs hsm hse using hγ
  have key : ∀ n, (ℓ n : Ql l) * eps l g = (eps l (hs n))⁻¹ := fun n => by
    obtain ⟨w, ⟨P, hP, hφ⟩, hn⟩ := hw n
    have e1 := cyclotomic_frobenius_eq_absNorm hP (hn ▸ hl n) hφ
    rw [hn] at e1
    have e2 := eps_inv (l := l) (γ n)
    rw [e1, hse n, LocalLiftingRing.B.eps_mul, LocalLiftingRing.B.eps_mul, LocalLiftingRing.B.eps_mul] at e2
    have e3 := eps_inv (l := l) σ
    have hne : eps l (hs n) ≠ 0 := fun h0 => by rw [h0] at e2; simp at e2
    refine eq_inv_of_mul_eq_one_left ?_
    calc (ℓ n : Ql l) * eps l g * eps l (hs n) = (ℓ n : Ql l) * (eps l σ * (eps l g * eps l (hs n)) * eps l σ⁻¹) := by
          linear_combination (-((ℓ n : Ql l) * eps l g * eps l (hs n))) * e3
      _ = 1 := e2
  have h1 : Tendsto (fun n => eps l (hs n)) atTop (nhds 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => eps_near (Gal_anti (hF n) (hsm n))) ?_
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) norm_l_lt
  have h2 : Tendsto (fun n => (eps l (hs n))⁻¹) (U : Filter ℕ) (nhds 1) := by
    have := (h1.inv₀ one_ne_zero).mono_left hU
    simpa using this
  have h3 := ht.mul_const (eps l g)
  simp only [key] at h3
  exact tendsto_nhds_unique h3 h2

end CyclotomicCharacterFrobeniusNorm
end NearbyCycles
end
end
