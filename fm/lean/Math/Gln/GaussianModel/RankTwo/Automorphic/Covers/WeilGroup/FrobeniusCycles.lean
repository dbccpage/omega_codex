import Gln.GaussianModel.RankTwo.BaseField.RayClass.DegreeOnePrimes

noncomputable section
namespace Automorphic.Tower
open GaussianFoundations.Motives RayClassTheory Equiv Equiv.Perm MulAction NumberField Filter Maass.Legs
variable {X X' ι : Type} [Finite X] [Finite X']

def cycles (σ : Perm X) : ℕ := Nat.card (Quotient (SameCycle.setoid σ))

theorem sum_fixed {Γ : Type} [Group Γ] (γ : Γ) [Fintype (Subgroup.zpowers γ)] (α : Γ →* Perm X) :
    ∑ g : Subgroup.zpowers γ, fixed (α g) = cycles (α γ) * Nat.card (Subgroup.zpowers γ) := by
  classical
  have := Fintype.ofFinite X
  let : MulAction Γ X := .compHom _ α
  have e : SameCycle.setoid (α γ) = orbitRel (Subgroup.zpowers γ) X := Setoid.ext fun x y => sameCycle_comm.trans <| by
    simp only [SameCycle, ← map_zpow]; exact (Subgroup.exists_zpowers (x := γ) (p := fun g => α g y = x)).symm
  simpa only [Fintype.card_eq_nat_card, cycles, e] using! sum_card_fixedBy_eq_card_orbits_mul_card_group (Subgroup.zpowers γ) X

theorem cycles_eq {σ : Perm X} {τ : Perm X'} (h : ∀ j : ℤ, fixed (σ ^ j) = fixed (τ ^ j)) : cycles σ = cycles τ := by
  have := Fintype.ofFinite (Subgroup.zpowers (σ, τ))
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos <| (sum_fixed (σ, τ) (.fst ..)).symm.trans <|
    (Fintype.sum_congr _ _ (Subgroup.forall_zpowers.2 h)).trans (sum_fixed (σ, τ) (.snd ..))

theorem bijective_cycles [Fintype ι] {τ : Perm X} {c : ι → X} {f : ι → ℕ} (pos : ∀ i, 0 < f i) (per : ∀ i, (τ ^ f i) (c i) = c i)
    (sep : ∀ i j, τ.SameCycle (c i) (c j) → i = j) (few : cycles τ ≤ Nat.card ι) (sum : ∑ i, f i = Nat.card X) :
    Function.Bijective fun x : Σ i, Fin (f i) => (τ ^ x.2.1) (c x.1) := by
  refine Function.Surjective.bijective_of_nat_card_le (fun y => ?_) (by simp [sum])
  obtain ⟨i, e⟩ := (Function.Injective.bijective_of_nat_card_le (f := fun i => (⟦c i⟧ : Quotient (SameCycle.setoid τ)))
    (fun i j e => sep i j (Quotient.exact e)) few).2 ⟦y⟧
  obtain ⟨k, rfl⟩ := SameCycle.exists_nat_pow_eq (f := τ) (Quotient.exact e)
  exact ⟨⟨i, k % f i, k.mod_lt (pos i)⟩, Function.IsPeriodicPt.iterate_mod_apply (f := τ) (per i) k⟩

theorem exists_eq_pow {k D : Type} [Field k] [Finite k] [Field D] (p : ℕ) [Fact p.Prime] [CharP D p] (f g : k →+* D) : ∃ j, ∀ x, g x = f x ^ p ^ j := by
  have := f.charP f.injective p
  let := ZMod.algebra k p; let := ZMod.algebra D p; let := f.toAlgebra
  have : IsScalarTower (ZMod p) k D := .of_algebraMap_eq' (Subsingleton.elim ..)
  let g' : k →ₐ[ZMod p] D := ⟨g, RingHom.congr_fun (Subsingleton.elim (g.comp (algebraMap ..)) _)⟩
  obtain ⟨j, e⟩ := FiniteField.exists_forall_apply_eq_pow (ZMod p) p k (g'.restrictNormal' k)
  exact ⟨j, fun x => (g'.restrictNormal_commutes k x).symm.trans ((congrArg f (e x)).trans (by simp))⟩

theorem cycles_embPerm_le (F : Type) [Field F] [NumberField F] :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ σ, IsFrobenius p σ → cycles (embPerm F σ) ≤ Nat.card (primesAbove F p) := by
  have apart (f g : F →+* Qbar) : ∀ᶠ p : Nat.Primes in cofinite, ∀ P : Ideal (𝓞 Qbar), P.IsPrime → (p.1 : 𝓞 Qbar) ∈ P →
      (∀ x, RingOfIntegers.mapRingHom f x - RingOfIntegers.mapRingHom g x ∈ P) → f = g := by
    by_cases! e : ∀ x, RingOfIntegers.mapRingHom f x = RingOfIntegers.mapRingHom g x
    · exact .of_forall fun _ _ _ _ _ => IsFractionRing.ringHom_ext (A := 𝓞 F) fun x => congrArg Subtype.val (e x)
    obtain ⟨x, ne⟩ := e
    obtain ⟨n, z, d⟩ := (RingOfIntegers.isIntegral _).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.2 ne))
    filter_upwards [(Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite).eventually_gt_atTop n.natAbs] with p l P h m k
    have := (Arithmetic.liesOver p.2 m).1.ge (P.mem_of_dvd d (k x))
    exact (l.not_ge (Nat.le_of_dvd (by simpa) (Int.natCast_dvd.1 (Ideal.mem_span_singleton.1 this)))).elim
  filter_upwards [eventually_all.2 fun f => eventually_all.2 (apart f)] with p apart σ ⟨P, h, m, frob⟩
  have := Fact.mk p.2
  let r := (algebraMap _ (FractionRing (𝓞 Qbar ⧸ P))).comp (Ideal.Quotient.mk P)
  have ker {x} : r x = 0 ↔ x ∈ P := (IsFractionRing.to_map_eq_zero_iff (R := 𝓞 Qbar ⧸ P)).trans Ideal.Quotient.eq_zero_iff_mem
  have : CharP (FractionRing (𝓞 Qbar ⧸ P)) p := (CharP.charP_iff_prime_eq_zero p.2).2 (by simpa only [map_natCast] using ker.2 m)
  have mem (f : F →+* Qbar) : (p.1 : 𝓞 F) ∈ P.comap (RingOfIntegers.mapRingHom f) := by simpa
  let π (f : F →+* Qbar) : primesAbove F p :=
    ⟨⟨P.comap (RingOfIntegers.mapRingHom f), inferInstance, fun e => p.2.ne_zero (by simpa using e.le (mem f))⟩, mem_primesAbove.2 (mem f)⟩
  have pow (f : F →+* Qbar) (j : ℕ) x : r (RingOfIntegers.mapRingHom ((embPerm F σ ^ j) f) x) = r (RingOfIntegers.mapRingHom f x) ^ p.1 ^ j := by
    induction j with
    | zero => simp
    | succ j e => rw [pow_succ', pow_succ, pow_mul, ← e, ← map_pow r, ← sub_eq_zero, ← map_sub, ker]; exact frob _
  suffices ∀ f g, π f = π g → (embPerm F σ).SameCycle f g from
    Nat.card_le_card_of_injective (π ·.out) fun _ _ e => Quotient.out_equiv_out.1 (this _ _ e)
  intro f g e
  have := (π f).1.isMaximal
  let := Ideal.Quotient.field (π f).1.asIdeal
  obtain ⟨j, k⟩ := exists_eq_pow p (Ideal.Quotient.lift (π f).1.asIdeal (r.comp (RingOfIntegers.mapRingHom f)) fun _ => ker.2)
    (Ideal.Quotient.lift _ (r.comp (RingOfIntegers.mapRingHom g)) fun x m => ker.2 (congr(x ∈ ($e).1.asIdeal).mp m))
  exact ⟨j, apart _ _ P h m fun x => by rw [← ker, map_sub, sub_eq_zero, zpow_natCast, pow]; exact (k (Ideal.Quotient.mk _ x)).symm⟩

end Automorphic.Tower
