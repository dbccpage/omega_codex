import Gln.ZilberPink.SiegelEffective.EffectiveHeightBound.PowerBounds
import Gln.ZilberPink.SiegelEffective.EffectiveStatements.Height.Part04
import Gln.ZilberPink.SiegelEffective.EffectiveStatements.Height.Part03
import Gln.ZilberPink.SiegelEffective.EffectiveStatements.Height.Relations
import Gln.ZilberPink.Siegel.ThetaNullArithmetic.DiscriminantBound
import Gln.ZilberPink.Siegel.ThetaNullArithmetic.DiscriminantSize
import Gln.ZilberPink.Siegel.AuxiliaryFunction.Steps.Part01
import Gln.ZilberPink.Siegel.HeightBound.Classes.Height
import Gln.ZilberPink.Siegel.HeightBound.Orbits.Relations
import Gln.ZilberPink.Siegel.HeightBound.Fractions.Equations
import Gln.ZilberPink.Siegel.HeightBound.Orbits.ModelCovering
import Gln.ZilberPink.Siegel.HeightBound.Branches.RationalPoints
import Gln.ZilberPink.Siegel.HeightBound.Branches.FunctionsAlongBranch
import Gln.ZilberPink.Siegel.GaloisAction.Degree
set_option autoImplicit false
noncomputable section
section
namespace SiegelZilberPink.ThetaNullArithmetic
open MvPolynomial SiegelZilberPink.ScaleAuxiliaryFunction
theorem effectiveDiscriminantBound_holds : SiegelZilberPink.SiegelHeightBound.EffectiveDiscriminantBound := fun _ hR => ⟨2, le_trans (by norm_num) hR, fun k _ _ => SiegelZilberPink.ThetaNullArithmetic.DiscriminantBound₂.P.P7 k⟩
theorem effectiveDerivationSizeBound_of_parts (H : P3) (H3' : H3) : EffectiveDerivationSizeBound := by
  intro R₀ hR
  refine ⟨18, le_trans (by norm_num) hR, fun σ L _ _ _ _ T hT δ i₀ h1 h0 u X q Λ X2 hu hd hq hΛ hp => ?_⟩
  obtain ⟨p, -, pd, pm, pc⟩ := H3' σ L T hT u hu.1
  obtain ⟨s, hs⟩ : ∃ s, s = X ^ 4 := ⟨_, rfl⟩
  have s0 : 4 * (X * X) ≤ s := by
    rw [hs, show X ^ 4 = X * X * (X * X) by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul X2 X2)
  have x0 : 2 * X ≤ X * X := Nat.mul_le_mul_right _ X2
  have hP : PolynomialSizeBound (PolynomialToOptionMvPolynomial p) s s := by
    rw [p.as_sum_range, map_sum]
    refine (PS.sum _ (D := s) (B := 2 ^ (X * X + X)) fun k hk => ?_).mono le_rfl ?_
    · have k1 := Finset.mem_range.1 hk
      have c : PolynomialSizeBound (rename some (p.coeff k)) (X * X) (X * X + X) := fun t ρ r1 r2 => by
        rw [aeval_rename]
        refine (pc X _ (one_le_pow₀ (by norm_num)) hu k).mono (Nat.mul_le_mul_right _ (by omega)) ?_ _ ρ r1
          fun i => r2 _
        rw [← pow_succ', ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_left _ hd).trans (le_of_eq (by ring)))
      rw [ph_monomial₂]
      exact (c.mul (PolynomialSizeBound.pow none k)).mono (by omega) le_rfl
    · have : ((Finset.range (p.natDegree + 1)).card : ℝ) ≤ 2 ^ X := by
        rw [Finset.card_range]
        exact_mod_cast (by omega : p.natDegree + 1 ≤ X + 1).trans Nat.lt_two_pow_self
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  let x : Option σ → L := fun o => o.elim u T
  have e0 : aeval x (PolynomialToOptionMvPolynomial p) = 0 := by rw [aeval_ph, pm, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  have e1 : aeval x (pderiv none (PolynomialToOptionMvPolynomial p)) = dif T u := by
    rw [pderiv_none_ph, aeval_ph, ← Polynomial.derivative_map, pm, Polynomial.derivative_map, Polynomial.eval_map,
      ← Polynomial.aeval_def, dif]
  have key : ∃ g, PolynomialSizeBound g ((Λ.card + 1) * (3 * s)) ((Λ.card + 1) * (17 * (s * s))) ∧
      dif T u ^ (2 * Λ.card) * DD δ Λ (aeval x q) = aeval x g := by
    have ss : s ≤ s * s := Nat.le_mul_self s
    induction Λ using Finset.induction_on with
    | empty => exact ⟨q, PolynomialSizeBound.mono hq (by simp; omega) (by simp; omega), by simp [DD]⟩
    | insert a Λ ha ih =>
      rw [Finset.card_insert_of_notMem ha] at hΛ ⊢
      obtain ⟨g, g1, g2⟩ := ih (by omega) fun p h => hp p (Finset.mem_insert_of_mem h)
      obtain ⟨a1, a2⟩ := hp a (Finset.mem_insert_self _ _)
      have b : (Λ.card + 1) * (3 * s) ≤ 3 * (s * s) :=
        (Nat.mul_le_mul_right _ (by omega : Λ.card + 1 ≤ s)).trans (le_of_eq (by ring))
      refine ⟨_, (PolynomialSizeBound.st H none (some i₀) hP (m := 2 * Λ.card) (e := a.1) (k := a.2) (by omega) (by omega) (by omega)
        (by omega) g1).mono (le_of_eq (by ring)) (by rw [add_mul (Λ.card + 1) 1, one_mul]; omega), ?_⟩
      rw [← step δ x (a := none) (b := some i₀) (y := DD δ Λ (aeval x q)) (by simp) h1 (fun i n1 n2 => by
        obtain _ | i := i
        · exact (n1 rfl).elim
        · exact h0 i fun c => n2 (congrArg some c)) e0 _ _ _ (by rw [e1]; exact g2), e1]
      congr 1
      rw [DD, Finset.prod_insert ha, map_mul, Module.End.mul_apply]
      simp [DD]
  obtain ⟨g, g1, g2⟩ := key
  rw [g2]
  have c1 : Λ.card + 1 ≤ s := by omega
  have t : X ^ 18 = X ^ 6 * (s * (s * s)) := by rw [hs]; ring
  have t6 : 64 * (s * (s * s)) ≤ X ^ 18 := t ▸ Nat.mul_le_mul_right _ (Nat.pow_le_pow_left X2 6)
  have b1 : X * ((Λ.card + 1) * (3 * s)) ≤ 3 * (s * (s * s)) :=
    (Nat.mul_le_mul (by omega : X ≤ s) (Nat.mul_le_mul_right _ c1)).trans (le_of_eq (by ring))
  have b2 : (Λ.card + 1) * (17 * (s * s)) ≤ 17 * (s * (s * s)) :=
    (Nat.mul_le_mul_right _ c1).trans (le_of_eq (by ring))
  refine (HasPolyHouseBound.comp (T := T) (x := x) (E := X) (W := 2 ^ X) g1 (one_le_pow₀ (by norm_num)) fun o => ?_).mono (by omega) ?_
  · obtain _ | i := o
    · exact hu
    · exact (HasPolyHouseBound.var i).mono (by omega) (one_le_pow₀ (by norm_num))
  · rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
end SiegelZilberPink.ThetaNullArithmetic
end

section
namespace SiegelZilberPink.ScaleAuxiliaryFunction
open Polynomial
theorem ax_n (p1 : P1) (p3 : P3) (sg : SiegelLemmaRows) (refl : InversionAlgebraicIndependent) (ext : IntegralHomExtension₂) (h4 : H4) (h6 : H6) (prim : SmallPrimitiveElement₂)
    (disc : DiscriminantAsResultant) (aux_existence_result : DerivationExtensionExists) (dsz : EffectiveDerivationSizeBound) : AXn := by
  intro n R₀ hR hn₀
  obtain ⟨c₀, b₀, dsz⟩ := dsz R₀ hR
  let fX : ℕ → ℕ := fun W => (n + 4) * W ^ 3
  let f1 : ℕ → ℕ := fun W => (fX W + 1) * fX W * (2 * fX W) + fX W ^ c₀
  let f2 : ℕ → ℕ := fun W => fX W + (fX W + (f1 W + 1) * fX W)
  let fν : ℕ → ℕ := fun W => W ^ (n + 1) * W
  let f3 : ℕ → ℕ := fun W => fν W + ((fν W + f2 W) * fν W + fX W * fX W) + (fX W + 1) * fX W
  have bX : SiegelEffective.BoundedByPower _ fX := (SiegelEffective.BoundedByPower.const _).mul (SiegelEffective.BoundedByPower.id.pow 3)
  have b1 : SiegelEffective.BoundedByPower _ f1 := (((bX.add (SiegelEffective.BoundedByPower.const 1)).mul bX).mul ((SiegelEffective.BoundedByPower.const 2).mul bX)).add (bX.pow c₀)
  have b2 : SiegelEffective.BoundedByPower _ f2 := bX.add (bX.add ((b1.add (SiegelEffective.BoundedByPower.const 1)).mul bX))
  have bν : SiegelEffective.BoundedByPower _ fν := (SiegelEffective.BoundedByPower.id.pow _).mul SiegelEffective.BoundedByPower.id
  have b3 : SiegelEffective.BoundedByPower _ f3 := (bν.add (((bν.add b2).mul bν).add (bX.mul bX))).add ((bX.add (SiegelEffective.BoundedByPower.const 1)).mul bX)
  obtain ⟨c, e₁, hc⟩ := b3.ex
  refine ⟨c, (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 0 hn₀)
    have b1 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 0) b₀)
    refine SiegelEffective.up (SiegelEffective.step (k := 0) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact b0 _
      | with_reducible exact b1 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)), ?_⟩
  clear e₁ b3
  intro L _ _ _ T hT κ _ x X₂ C D₀ M N J O KK B hKK hN hκ hx hJ hC hS hO hB cnt
  classical
  have := hT.isAlgebraic_field
  obtain ⟨e, he, hu⟩ := prim (K0 T) L κ x
  rw [← hKK] at he hu
  set u := ∑ i, (e i : L) * x i with hue
  have hi : IsIntegral (K0 T) u := Algebra.IsIntegral.isIntegral u
  have : FiniteDimensional (K0 T) KK := hu ▸ IntermediateField.adjoin.finiteDimensional hi
  have hN' : deg T u = N := by rw [← hN, ← hu, IntermediateField.adjoin.finrank hi]; rfl
  have uK : u ∈ KK := hu ▸ IntermediateField.mem_adjoin_simple_self _ u
  have TK : ∀ i, T i ∈ KK := fun i => KK.algebraMap_mem ⟨T i, T_K0 T i⟩
  set W := X₂ + N + D₀ + M + 2 with hW
  have hc := hc W (by omega)
  obtain ⟨X, hX⟩ : ∃ X, X = fX W := ⟨_, rfl⟩
  have w1 : (n + 4) * W ≤ X := hX ▸ Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) W)
  have w3 : ∀ a b d, a ≤ W → b ≤ W → d ≤ W → a * (b * d) ≤ X := fun a b d ha hb hd => by
    calc _ ≤ W * (W * W) := Nat.mul_le_mul ha (Nat.mul_le_mul hb hd)
      _ = 1 * W ^ 3 := by ring
      _ ≤ X := hX ▸ Nat.mul_le_mul_right _ (by omega)
  have w4 : 4 * W ≤ X := (Nat.mul_le_mul_right W (by omega)).trans w1
  have w5 : (n + 1) * D₀ + 2 * N ≤ X := by
    have := Nat.mul_le_mul_left (n + 1) (show D₀ ≤ W by omega)
    have e : (n + 4) * W = (n + 1) * W + 3 * W := by ring
    omega
  have o2 : ∀ Y : ℕ, (1 : ℝ) ≤ 2 ^ Y := fun Y => one_le_pow₀ one_le_two
  have su : HasPolyHouseBound T u X₂ (2 ^ X) := (HasPolyHouseBound.sum Finset.univ fun i _ => (((HasPolyHouseBound.natCast (e i)).mono le_rfl (B' := (N : ℝ) ^ 2)
    (by exact_mod_cast hN ▸ he i)).mul (hx i))).mono (by omega)
    ((Bd.mul (a := X₂) ⟨by positivity, by exact_mod_cast hκ⟩ (((Bd.nat le_rfl).pow le_rfl).mul (Bd.tp X₂))).le (by omega))
  obtain ⟨sd, Δ, Δ0, -, ⟨b, sb, hb⟩, -⟩ := disc _ L T hT u X₂ _ (o2 X) su
  rw [hN'] at sd sb
  obtain ⟨a, Δ', rfl, hΔ'⟩ := (p3 _ Δ 0 0 0).2.2 Δ0
  obtain ⟨δ, hδ⟩ := aux_existence_result _ L T hT (Pi.single 0 (T 0))
  have d0 : δ (T 0) = T 0 := by rw [hδ, Pi.single_eq_same]
  have d1 : ∀ i, i ≠ 0 → δ (T i) = 0 := fun i hi => by rw [hδ, Pi.single_eq_of_ne hi]
  choose g hg using lift_aut KK
  have cB : B.card ≤ N := (Finset.card_le_univ B).trans_eq ((AlgHom.card (K0 T) KK L).trans hN)
  let μ := (Fin (n + 1) → Fin D₀) × Fin (deg T u)
  let mon : μ → L := fun m => (∏ i, T i ^ (m.1 i : ℕ)) * u ^ (m.2 : ℕ)
  have mK : ∀ m, mon m ∈ KK := fun m => mul_mem (prod_mem fun i _ => pow_mem (TK i) _) (pow_mem uK _)
  have sp : ∀ k ≤ N, HasPolyHouseBound T (u ^ k) (N * X₂) (2 ^ (X * X)) := fun k hk =>
    (su.pow k).mono (Nat.mul_le_mul_right _ hk) ((Bd.tp X).pow (by omega)).2
  have sm : ∀ m, HasPolyHouseBound T (mon m) ((n + 1) * D₀ + N * X₂) (2 ^ (X * X)) := fun m => by
    simpa using (HasPolyHouseBound.prod Finset.univ fun i _ => ((HasPolyHouseBound.var (T := T) i).pow (m.1 i)).mono (D' := D₀) (B' := 1)
      (by simp) (by simp)).mul (sp m.2 (hN' ▸ m.2.2.le))
  have main := fun (m : μ) (t : Fin M × Fin B.card) => lj δ ext refl h4 h6 hT d0 d1 hN hJ hC hS hO hB g hg
    (Δ' ^ (2 * (Lam N t.1).card)) (mul_mem (mK m) (pow_mem uK t.2)) (D := (n + 1) * D₀ + 2 * N * X₂)
    (D₁ := 2 * (Lam N t.1).card * (N ^ 2 * X₂) + X ^ c₀) (e := a * (2 * (Lam N t.1).card)) (k := t.1)
    (one_le_mul_of_one_le_of_one_le (o2 _) (o2 _)) (o2 (f1 W))
    (((sm m).mul (sp t.2 (t.2.2.le.trans cB))).mono (le_of_eq (by ring)) le_rfl) (by
      have cl : (Lam N t.1).card ≤ X := (card_Lam N t.1).trans (w3 _ _ _ (by omega) (by omega) (by omega))
      have hq : PS ((∏ i, MvPolynomial.X (some i) ^ (m.1 i : ℕ)) * MvPolynomial.X none ^ (m.2 + t.2 : ℕ)) X (2 ^ X) :=
        fun s ρ r1 r2 => by
          simp only [map_mul, map_prod, map_pow, MvPolynomial.aeval_X, norm_mul, norm_prod, norm_pow]
          have k1 : ∏ i, ‖s (some i)‖ ^ (m.1 i : ℕ) ≤ ρ ^ ((n + 1) * D₀) :=
            calc _ ≤ ∏ _i : Fin (n + 1), ρ ^ D₀ := by
                  gcongr ∏ _, ?_ with i
                  exact (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _).trans (pow_le_pow_right₀ r1 (m.1 i).2.le)
              _ = _ := by simp [← pow_mul, mul_comm]
          have k2 : ‖s none‖ ^ (m.2 + t.2 : ℕ) ≤ ρ ^ (2 * N) := (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _).trans
            (pow_le_pow_right₀ r1 (by have := m.2.2; have := t.2.2; omega))
          refine bd_mono (B := 1) (by positivity) ?_ r1 w5 (o2 X)
          rw [one_mul, pow_add ρ]; exact mul_le_mul k1 k2 (by positivity) (by positivity)
      have s1 := dsz _ L T hT δ 0 d0 d1 u X _ (Lam N t.1) (by omega) (su.mono (by omega) le_rfl) (by omega) hq cl
        fun p hp => by
          obtain ⟨-, q1, q2⟩ := (mem_Lam (e := p.1) (m := p.2)).1 hp
          have := w3 1 p.1 t.1 (by omega) (by omega) (by omega)
          omega
      have s2 := ((sb.pow (2 * (Lam N t.1).card)).mul s1).mono le_rfl (B' := 2 ^ f1 W)
        (((((Bd.two X).pow (m := X) (by have := w3 1 N N (by omega) (by omega) (by omega); rw [sq]; omega)).pow
          (m := 2 * X) (by omega)).mul (Bd.tp _)).le (le_of_eq (by rw [hX])))
      rw [← mul_assoc, ← mul_pow, mul_comm b, hb] at s2
      simpa [mon, pow_add, mul_pow, pow_mul, mul_assoc] using s2)
  choose cc G F l hG1 hG2 hF1 hF2 using main
  have hκ' := frac_jZ_of_algebraicIndependent (algebraicIndependent_yy hT.1)
  have cμ : Fintype.card μ = N * D₀ ^ (n + 1) := by simp [μ, hN', mul_comm]
  have cν : Fintype.card μ ≤ fν W := by
    rw [cμ, mul_comm]; exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
  obtain ⟨z, z0, hz, zb⟩ := lin sg (algebraicIndependent_yy hT.1) cc G F _ _ (fun t => pow_ne_zero _ (hκ'.ne (k0_ne hJ)))
    (fun t => hκ'.ne (by rw [map_pow]; exact pow_ne_zero _ (k0_ne hΔ'))) hG2 hF2
    (D := (n + 1) * D₀ + 2 * N * X₂ + (C + 1) * M) (B := 2 ^ f2 W)
    (fun m t i => (hG1 m t i).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ t.1.2.le) _)) Nat.one_le_two_pow
    (fun m t s => by
      have := ((p1 _ _ _ _ (hF1 m t)).2 s).trans (((Bd.nat (Y := X) (by omega)).mul ((Bd.nat (Y := X) (by omega)).mul
        ((Bd.two _).pow (m := X) (by omega)))).le (b := f2 W) (le_of_eq (by rw [hX])))
      exact_mod_cast this) (by rw [cμ]; simpa using cnt)
  set Ψ := ∑ m, (z m : L) * mon m with hΨ
  have ΨK : Ψ ∈ KK := sum_mem fun m _ => mul_mem (intCast_mem _ _) (mK m)
  have dK : dif T u ∈ KK := by
    rw [dif, aeval_sum]; exact sum_mem fun i _ => mul_mem (KK.algebraMap_mem _) (pow_mem uK i)
  have Ψ0 : Ψ ≠ 0 := fun e => z0 (mon_zero hT.1 u D₀ z e)
  have sΨ := HasPolyHouseBound.sum Finset.univ fun m _ => ((HasPolyHouseBound.intCast (T := T) (z m)).mono le_rfl
    (B' := (Fintype.card μ * 2 ^ f2 W) ^ Fintype.card μ) (by exact_mod_cast zb m)).mul (sm m)
  refine ⟨⟨Ψ * dif T u, mul_mem ΨK dK⟩, fun e => mul_ne_zero Ψ0 (dif_ne u) (congrArg Subtype.val e),
    (sΨ.mul sd).mono (le_of_eq (by ring)) ((((Bd.nat cν).mul ((((Bd.nat cν).mul (Bd.tp _)).pow cν).mul (Bd.tp _))).mul
      ((Bd.two X).pow (m := X) (by omega))).le (le_trans (le_of_eq (by rw [hX])) hc)), fun ι hι => ?_⟩
  have d := disc_valuation_of_over hT.1 hO
  obtain ⟨hK, hL, hL'⟩ := hO.ld δ hT.1 d0 d1
  have vO : ∀ (g : L ≃ₐ[K0 T] L), ∀ a ∈ AZ T, O.valuation (g a) ≤ 1 := fun g a ha =>
    (O.valuation_le_one_iff _).2 (hO.mem_of_mem_integralClosureInt (map_mem_integralClosureInt (g : L →+* L) (aut_T g) ha))
  have van := vandermonde_auxiliary (v := O.valuation) B (fun σ => g σ Ψ) (fun σ => g σ u) (fun σ => vO _ _ su.1)
    (γ := O.valuation (T 0) ^ M) (fun i hi => by
      have m1 : Ψ * u ^ i ∈ AZ T := mul_mem sΨ.1 (pow_mem su.1 i)
      obtain ⟨b, hb⟩ := d.rat hB M ⟨_, mul_mem ΨK (pow_mem uK i)⟩ fun σ => hO.mem_of_mem_integralClosureInt (algHom_mem_integralClosureInt σ m1)
      simp only [← hg] at hb
      simp only [← map_pow (g _), ← map_mul (g _)]
      refine d.vanish δ d0 hL hL' N M (O.valuation.map_sum_le fun σ _ => vO _ _ m1) hb fun k hk => ?_
      have e1 : DD δ (Lam N k) (Ψ * u ^ i) = ∑ m, (z m : L) * DD δ (Lam N k) (mon m * u ^ i) := by
        rw [hΨ, Finset.sum_mul, map_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [mul_assoc, DD_const_mul δ (δ.map_intCast _)]
      have e2 : DD δ (Lam N k) (∑ σ ∈ B, g σ (Ψ * u ^ i)) / T 0 ^ k = ∑ m, (z m : L) *
          (∑ σ ∈ B, g σ (DD δ (Lam N k) (mon m * u ^ i)) / T 0 ^ k - cc m (⟨k, hk⟩, ⟨i, hi⟩)) := by
        simp only [mul_sub, Finset.sum_sub_distrib, hz, sub_zero, Finset.mul_sum]
        rw [Finset.sum_comm, map_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [DD_map_algEquiv δ _ (der_aut δ hK _), e1, map_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun m _ => by rw [map_mul, map_intCast, mul_div_assoc]
      refine (div_lt_one₀ (pow_pos d.pos k)).1 ?_
      change _ / O.valuation (T 0) ^ k < 1
      rw [← map_pow, ← map_div₀, e2]
      refine O.valuation.map_sum_lt one_ne_zero fun m _ => ?_
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (v_int_le _ _)) (l m (⟨k, hk⟩, ⟨i, hi⟩))) hι
  have inj : Function.Injective fun σ => g σ u := fun σ σ' e =>
    IntermediateField.algHom_ext_of_eq_adjoin _ hu.symm fun y hy => by
      obtain rfl : y = u := hy
      rw [← hg, ← hg]; exact e
  obtain ⟨s, es, hs⟩ := dif_prod (K := K0 T) (g ι u)
  obtain ⟨s', rfl⟩ := Multiset.le_iff_exists_add.1 ((Multiset.le_iff_subset (((B.erase ι).nodup).map inj)).2
    (show (B.erase ι).val.map (fun σ => g σ u) ⊆ s from fun y hy => by
      obtain ⟨σ, hσ, rfl⟩ := Multiset.mem_map.1 hy
      exact (hs _).2 ⟨fun e => Finset.ne_of_mem_erase hσ (inj e), g σ * (g ι)⁻¹, by simp⟩))
  rw [minpoly.algEquiv_eq, aeval_algHom_apply, Multiset.map_add, Multiset.prod_add, Multiset.map_map] at es
  rw [← hg]
  change O.valuation (g ι (Ψ * aeval u _)) ≤ _
  rw [map_mul (g ι), es, ← mul_assoc, map_mul]
  refine (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (multiset_prod_mem _ fun y hy => ?_))).trans van
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hy
  obtain ⟨-, g', rfl⟩ := (hs r).1 (Multiset.mem_add.2 (.inr hr))
  exact sub_mem ((O.valuation_le_one_iff _).1 (vO _ _ su.1)) ((O.valuation_le_one_iff _).1 (vO (g' * g ι) _ su.1))
end SiegelZilberPink.ScaleAuxiliaryFunction
end

section
namespace SiegelZilberPink.SiegelHeightBound.OneClassEstimate
open NumberField
theorem effectiveAuxiliaryPrime_holds : EffectiveAuxiliaryPrime := by
  intro R₀ hR
  refine ⟨7, le_trans (by norm_num) hR, fun Y Nb Y2 N0 hN => by_contra fun h => ?_⟩
  push Not at h
  have n0 : Y ^ 7 ≠ 0 := by positivity
  have c1 : Nb.primeFactors.card ≤ Y := by
    refine (Nat.pow_le_pow_iff_right one_lt_two).1 (le_trans ?_
      ((Nat.le_of_dvd N0 (Nat.prod_primeFactors_dvd Nb)).trans hN))
    exact Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have c2 : (Nat.primesLE (Y ^ 7)).card ≤ 2 * Y + 1 := by
    have sub : Nat.primesLE (Y ^ 7) ⊆ Finset.range (Y + 1) ∪ Nb.primeFactors := fun p hp => by
      obtain ⟨a, b⟩ := Nat.mem_primesLE.1 hp
      rcases le_or_gt p Y with c | c
      · exact Finset.mem_union_left _ (Finset.mem_range.2 (by omega))
      · exact Finset.mem_union_right _ (b.mem_primeFactors (h p b c a) N0.ne')
    have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at this
    omega
  have c3 : Y ^ 7 + 1 ≤ 2 ^ (Y * 7) := by
    rw [pow_mul]; exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by norm_num)
  have c4 : Nat.lcmUpto (Y ^ 7) ≤ (2 ^ (Y * 7)) ^ (2 * Y + 1) := by
    rw [Nat.lcmUpto_eq_prod_pow_log]
    exact (Finset.prod_le_pow_card _ _ _ fun p _ => (Nat.pow_log_le_self p n0).trans ((Nat.le_succ _).trans c3)).trans
      (Nat.pow_le_pow_right (by positivity) c2)
  have c5 := (Chebyshev.two_pow_le_mul_lcmUpto (Y ^ 7)).trans (Nat.mul_le_mul c3 c4)
  rw [← pow_succ', ← pow_mul, Nat.pow_le_pow_iff_right one_lt_two] at c5
  have c6 : 2 ^ 5 * Y ^ 2 ≤ Y ^ 7 := by
    rw [show Y ^ 7 = Y ^ 5 * Y ^ 2 by ring]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Y2 5)
  nlinarith
end SiegelZilberPink.SiegelHeightBound.OneClassEstimate
end

section
namespace SiegelZilberPink.SiegelHeightBound.I
open MvPolynomial
open SiegelZilberPink.ScaleAuxiliaryFunction
theorem rel_n (p1 : ScaleAuxiliaryFunction.P1) (st : ScaleAuxiliaryFunction.MinpolyConstantTermBound) : EffectiveRelationBound := fun m R₀ hR _ => ⟨5, SiegelEffective.up0 1 (le_trans (by norm_num) hR),
    fun σ _ L _ _ _ S X Y Z T ξ ev N h y2 hX hZ f hf e => by
  have a1 := model_coord_mem_ratIntegralClosure h
  have v : ∀ φ : IntegralClosureRat T →+* ℂ, val φ (N ^ Y * aeval ξ f) = N ^ Y * aeval (fun i => val φ (ξ i)) f := fun φ => by
    rw [val_mul φ (pow_mem (natCast_mem _ N) _) (aeval_mem _ a1 f), val_pow φ (natCast_mem _ N),
      val_aeval φ a1]
    simp
  have k1 := Nat.mul_le_mul_right Y hX
  have k2 : X * (X * Y + (Y + X * Y) + 1) ≤ Z := (Nat.mul_le_mul hX (show _ ≤ Y ^ 4 by
    have := Nat.mul_le_mul_right (Y * Y) (Nat.mul_le_mul y2 y2)
    nlinarith)).trans (pow_succ' Y 4 ▸ hZ)
  refine (mul_eq_zero.1 (st σ L T h.basis ℂ ev (N ^ Y * aeval ξ f) (X * Y) (X * Y + (Y + X * Y)) X Z h.indep
    ⟨?_, fun φ ρ h1 h2 => ?_⟩ (deg_le h (mul_mem (pow_mem (natCast_mem _ N) _) (aeval_mem _ (fun i =>
      IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)) f))) ((Nat.mul_le_mul_left X (by omega)).trans k2) k2
    (by rw [v, funext h.ev_eq, e, mul_zero]))).resolve_left
      (pow_ne_zero _ (Nat.cast_ne_zero.2 h.pos.ne'))
  · rw [aeval_def, eval₂_eq, Finset.mul_sum]
    refine sum_mem fun μ hμ => ?_
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ((le_totalDegree hμ).trans (p1 _ f _ _ hf).1)
    rw [pow_add, mul_mul_mul_comm, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact mul_mem (mul_mem (pow_mem (natCast_mem _ N) _) (intCast_mem _ _))
      (prod_mem fun i _ => mul_pow (N : L) _ _ ▸ pow_mem (h.hs i).1 _)
  · have := hf _ _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ h1))
      (xi_bd h φ h1 h2)
    rw [v, norm_mul, norm_pow, Complex.norm_natCast, pow_add, pow_add, pow_mul, pow_mul, mul_assoc,
      mul_assoc, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ N.cast_nonneg (by exact_mod_cast h.le) _) this (norm_nonneg _)
      (by positivity)⟩
theorem effectiveThetaRelationBound_of_effectiveRelationBound (r : EffectiveRelationBound) : EffectiveThetaRelationBound := fun g M m R₀ hR hg₀ _ hm₀ => by
  obtain ⟨c, b₁, H⟩ := r m R₀ hR hm₀
  refine ⟨(2 * g + 2) * c, (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 1 hg₀)
    have b1 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 1) b₁)
    refine SiegelEffective.up (SiegelEffective.step (k := 1) hR ?_)
    repeat' first
      | with_reducible exact b0 _
      | with_reducible exact b1 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)), fun σ _ L _ _ _ S X Z T ξ ev N I t h x2 hZ => ?_⟩
  obtain ⟨Y, y1, y2, y3⟩ : ∃ Y, 4 ^ g + 1 ≤ Y ∧ X + 1 ≤ Y ∧ Y ^ c ≤ Z := by
    have a1 : 4 ^ g ≤ X ^ (2 * g) := pow_mul X 2 g ▸ Nat.pow_le_pow_left (by nlinarith) g
    have a2 := Nat.one_le_pow g 4 (by norm_num)
    have a3 : X + 2 ≤ X ^ 2 := by nlinarith
    have := Nat.mul_le_mul a1 a3
    exact ⟨X ^ (2 * g + 2), by rw [pow_add]; nlinarith, by rw [pow_add]; nlinarith, pow_mul X _ c ▸ hZ⟩
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, PS f D B → PS f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H σ L S X Y Z T ξ ev N h (by omega) (by omega) y3 _ (((p.mono d le_rfl).sub (p'.mono d' le_rfl)).mono
      le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := PS.X (σ := Fin m)
  obtain ⟨T, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · rintro ⟨q, h1, h2, h3, h4⟩
    have := q.1
    refine ⟨q, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using K ((x I.χ).mul (ps_prod T I.u)) PS.one (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K ((x I.χ').mul (ps_prod T I.u')) PS.one (by omega) (by omega) (by norm_num)
        (by simpa using h2)
    · simpa using K (x I.z) ((x (I.u c₁)).sub (x (I.u' c₁))) (by omega) (by omega) (by norm_num)
        (by simpa using h3)
    · simpa using K ((x (I.u c)).sub (x (I.u' c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using h4 c)
  · rintro ⟨q1, q2, q3, h1, h2, h3, h4, q⟩
    refine ⟨q1, q2, q3, ?_, fun c => ?_, fun c hc => ?_, fun c hc => ⟨?_, ?_⟩, q⟩
    · simpa using K (x I.z) (x (I.u c₁)) (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K (x (I.u' c)) (x (I.u c)) (by omega) (by omega) (by norm_num) (by simpa using h2 c)
    · simpa using K (x (I.u c)) (PS.C 0) (by omega) (by omega) (by norm_num) (by simpa using h3 c hc)
    · have := q3 c
      have := q3 c₁
      simpa using K ((x (I.u c)).pow (a c₁)) (((x I.z).pow (a c)).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using (h4 c hc).1)
    · simpa using K ((x (I.ρ c)).mul (x (I.ρ' c))) PS.one (by omega) (by omega) (by norm_num)
        (by simpa using (h4 c hc).2)
end SiegelZilberPink.SiegelHeightBound.I
end

section
namespace SiegelZilberPink.SiegelHeightBound.HeightFractionEquations
open SiegelZilberPink.ScaleAuxiliaryFunction MvPolynomial Filter Topology
theorem effectiveEquationsBound_of (p3 : ScaleAuxiliaryFunction.P3) (h3 : ScaleAuxiliaryFunction.H3) (disc : ScaleAuxiliaryFunction.DiscriminantAsResultant) : EffectiveEquationsBound := by
  intro n q R₀ hR _ hq₀
  refine ⟨q + 4, (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 0 hq₀)
    refine SiegelEffective.up (SiegelEffective.step (k := 0) hR ?_)
    repeat' first
      | with_reducible exact b0 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)), ?_⟩
  intro L _ _ _ T hT κ _ b N e Y hq hY h
  classical
  have := hT.isAlgebraic_field
  have one : (1 : ℝ) ≤ 2 ^ Y := one_le_pow₀ one_le_two
  let s : κ → MvPolynomial (Fin (n + 1)) ℤ := fun k => (N k : MvPolynomial (Fin (n + 1)) ℤ) * X 0 ^ e k
  have js : ∀ {F : Type} [Field F] (t : Fin (n + 1) → F) k, intPolyEval t (s k) = N k * t 0 ^ e k := fun t k => by simp [s]
  have s0 : ∀ k, s k ≠ 0 := fun k => mul_ne_zero (Nat.cast_ne_zero.2 (h k).1.ne') (pow_ne_zero _ (X_ne_zero _))
  have sK : ∀ k, (N k * T 0 ^ e k : L) ∈ K0 T := fun k => mul_mem (natCast_mem _ _) (pow_mem (T_K0 T 0) _)
  set u : κ → L := fun k => N k * T 0 ^ e k * b k with hu
  have du : ∀ k, ScaleAuxiliaryFunction.deg T (u k) ≤ Y := fun k => by
    refine le_trans ?_ (h k).2.2
    unfold ScaleAuxiliaryFunction.deg
    have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K0 T) (b k))
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _),
      ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
    exact IntermediateField.finrank_le_of_le_right (IntermediateField.adjoin_simple_le_iff.2
      (mul_mem ((IntermediateField.adjoin (K0 T) {b k}).algebraMap_mem ⟨_, sK k⟩)
         (IntermediateField.mem_adjoin_simple_self _ _)))
  choose p pm pd pe _ using fun k => h3 _ L T hT (u k) (h k).2.1.1
  choose Δ Δ0 Δs Δb Δe using fun k => (disc _ L T hT (u k) Y _ one (h k).2.1).2
  obtain ⟨a₀, J, eJ, hJ⟩ := (p3 _ (∏ k, Δ k) 0 0 0).2.2 (Finset.prod_ne_zero_iff.2 fun k _ => Δ0 k)
  have J0 : J ≠ 0 := fun h => hJ (h ▸ dvd_zero _)
  have ΔJ : ∀ k, Δ k ∣ X 0 ^ a₀ * J := fun k => eJ ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  let a := a₀ + ∑ k, e k * (Y + 1)
  have ea : ∀ k, e k * (Y + 1) + a₀ ≤ a := fun k => by
    have := Finset.single_le_sum (f := fun k => e k * (Y + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  have sd : ∀ k, intPolyToOptionComplexPoly n (s k) ∣ intPolyToOptionComplexPoly n (X 0) ^ e k := fun k => by
    have : IsUnit (intPolyToOptionComplexPoly n (N k)) := by
      rw [map_natCast, ← map_natCast (C : ℂ →+* _)]
      exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (h k).1.ne')).map _
    simp only [s]
    rw [map_mul, map_pow, this.mul_left_dvd]
  have big : ∀ k i, i ≤ Y + 1 → intPolyToOptionComplexPoly n (s k) ^ i * intPolyToOptionComplexPoly n (Δ k) ∣ intPolyToOptionComplexPoly n (X 0 * J) ^ (a + 1) := fun k i hi => by
    refine (mul_dvd_mul (pow_dvd_pow_of_dvd (sd k) i) (map_dvd _ (ΔJ k))).trans ?_
    rw [map_mul, map_mul, map_pow, ← pow_mul, ← mul_assoc, ← pow_add, mul_pow]
    refine mul_dvd_mul (pow_dvd_pow _ ?_) (dvd_pow_self _ (by omega))
    have := Nat.mul_le_mul_left (e k) hi
    have := ea k
    omega
  have fs : ∀ k, intPolyToOptionComplexPoly n (s k) ≠ 0 := fun k => (map_ne_zero_iff _ (intPolyToOptionComplexPoly_injective n)).2 (s0 k)
  have nd : ∀ k, (Polynomial.C (intPolyToOptionComplexPoly n (s k)) * Polynomial.X).natDegree = 1 := fun k =>
    Polynomial.natDegree_C_mul_X _ (fs k)
  let jA : MvPolynomial (Fin (n + 1)) ℤ →+* IntegralClosureRat T := (intPolyEval T).codRestrict _ (aeval_mem _ (apply_mem_integralClosureRat T))
  have ev : ∀ k (x : IntegralClosureRat T), ((((p k).map jA).eval x : IntegralClosureRat T) : L) = Polynomial.aeval (x : L) (minpoly (K0 T) (u k)) ∧
      (((Polynomial.derivative ((p k).map jA)).eval x : IntegralClosureRat T) : L) =
        Polynomial.aeval (x : L) (Polynomial.derivative (minpoly (K0 T) (u k))) := fun k x => by
    rw [← Polynomial.eval_map_algebraMap, ← Polynomial.eval_map_algebraMap, ← Polynomial.derivative_map, ← pe,
      Polynomial.derivative_map, Polynomial.derivative_map]
    simp only [Polynomial.eval_map]
    exact ⟨Polynomial.hom_eval₂ _ jA (IntegralClosureRat T).subtype x, Polynomial.hom_eval₂ _ jA (IntegralClosureRat T).subtype x⟩
  have rt : ∀ k, ((p k).map jA).eval ⟨u k, (h k).2.1.aq⟩ = 0 := fun k =>
    Subtype.ext ((ev k _).1.trans (minpoly.aeval _ _))
  refine ⟨J, a, ⟨fun k => ((p k).map (intPolyToOptionComplexPoly n)).comp (Polynomial.C (intPolyToOptionComplexPoly n (s k)) * Polynomial.X),
    intPolyToOptionComplexPoly n (X 0 * J) ^ (a + 1), pow_ne_zero _ ((map_ne_zero_iff _ (intPolyToOptionComplexPoly_injective n)).2 (mul_ne_zero (X_ne_zero _) J0)),
    fun k => ?_, fun k => ?_⟩, hJ, ?_, rfl, fun k => ?_, fun φ k y hy => ?_, fun g k hg => ?_⟩
  · rw [Polynomial.leadingCoeff_comp (by rw [nd]; exact one_ne_zero), ((pm k).map _).leadingCoeff, one_mul,
      Polynomial.leadingCoeff_C_mul_X, (pm k).natDegree_map, pd]
    exact (Dvd.intro _ rfl).trans (big k _ ((du k).trans (Nat.le_succ _)))
  · obtain ⟨A, B, hAB⟩ := Δe k (p k) (pe k)
    obtain ⟨c, hc⟩ := big k 1 (by omega)
    have := congrArg (fun r => (r.map (intPolyToOptionComplexPoly n)).comp (Polynomial.C (intPolyToOptionComplexPoly n (s k)) * Polynomial.X)) hAB
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.C_comp] at this
    refine ⟨Polynomial.C c * Polynomial.C (intPolyToOptionComplexPoly n (s k)) * (A.map (intPolyToOptionComplexPoly n)).comp (Polynomial.C (intPolyToOptionComplexPoly n (s k)) * Polynomial.X),
      Polynomial.C c * (B.map (intPolyToOptionComplexPoly n)).comp (Polynomial.C (intPolyToOptionComplexPoly n (s k)) * Polynomial.X), ?_⟩
    rw [Polynomial.derivative_comp, Polynomial.derivative_C_mul_X, Polynomial.derivative_map, hc, pow_one,
      Polynomial.C_mul, Polynomial.C_mul, ← this]
    ring
  · have b1 : ∀ k, PS (Δ k) (Y ^ 4) (2 ^ Y ^ 4) := fun k => by
      have d2 : ScaleAuxiliaryFunction.deg T (u k) ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left (du k) 2
      have y2 : Y + 1 ≤ Y ^ 2 := by nlinarith
      have := Nat.mul_le_mul y2 d2
      refine (Δs k).mono (by nlinarith) ?_
      rw [← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ one_le_two (by nlinarith)
    have b2 : Fintype.card κ * Y ^ 4 ≤ Y ^ (q + 4) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (hq.trans (Nat.lt_pow_self (by omega)).le)
    refine (p3 _ J _ _ 0).2.1 a₀ (eJ ▸ (ps_prod Finset.univ b1).mono b2 ?_)
    rw [← pow_mul, mul_comm]
    exact pow_le_pow_right₀ one_le_two b2
  · simp only []
    rw [Polynomial.natDegree_comp, nd, mul_one, (pm k).natDegree_map, pd]; exact du k
  · have e1 : φ.comp jA = intPolyEval fun i => val φ (T i) := ringHom_ext' (RingHom.ext_int _ _) fun i => by
      rw [jZ_eq_aeval, aeval_X, val_of φ (apply_mem_integralClosureRat T i)]; exact congrArg φ (Subtype.ext (aeval_X (R := ℤ) T i))
    have e2 := congrArg φ (rt k)
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, e1, ← val_of φ (h k).2.1.aq, ← hy, map_zero] at e2
    have e3 : eval (cw fun i => val φ (T i)) (intPolyToOptionComplexPoly n (s k)) = N k * val φ (T 0) ^ e k :=
      (RingHom.congr_fun (eval_intPolyToOptionComplexPoly _) _).trans (js _ k)
    simp only [AxSchanuelOnArc.evP, Polynomial.map_comp, Polynomial.eval_comp, Polynomial.map_map, eval_intPolyToOptionComplexPoly, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, e3]
    rwa [Polynomial.eval_map]
  · have gA : g (u k) ∈ IntegralClosureRat T := map_mem_integralClosureRat (g : L →+* L) (aut_T g) (h k).2.1.aq
    have gu : g (u k) - u k = (g (b k) - b k) * (N k * T 0 ^ e k) := by
      simp only [hu, map_mul, map_natCast, map_pow, aut_T]; ring
    have g0 : g (u k) - u k ≠ 0 := by
      rw [gu, ← js]; exact mul_ne_zero (sub_ne_zero.2 hg) ((frac_jZ_of_algebraicIndependent hT.1).ne (s0 k))
    obtain ⟨c, hc⟩ := ((p k).map jA).binomExpansion ⟨u k, (h k).2.1.aq⟩ (⟨_, gA⟩ - ⟨u k, (h k).2.1.aq⟩)
    rw [add_sub_cancel, rt] at hc
    have hc' := congrArg Subtype.val hc
    push_cast at hc'
    rw [(ev k _).1, (ev k _).2, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero] at hc'
    have df : ScaleAuxiliaryFunction.dif T (u k) = -(c * (g (u k) - u k)) :=
      mul_right_cancel₀ g0 (by unfold ScaleAuxiliaryFunction.dif; linear_combination -hc')
    obtain ⟨b', hb', eb⟩ := Δb k
    obtain ⟨r, hr⟩ := ΔJ k
    have e4 := congrArg (intPolyEval T) hr
    simp only [map_mul, map_pow, jZ_eq_aeval, aeval_X] at e4
    refine ⟨-(intPolyEval T (s k * r * X 0 * J ^ a₀) * c * b'), neg_mem (mul_mem (mul_mem (aeval_mem _ (apply_mem_integralClosureRat T) _) c.2) hb'.aq),
      a₀ + 1, ?_⟩
    rw [df, gu] at eb
    simp only [map_mul, map_pow, js]
    simp only [jZ_eq_aeval, aeval_X]
    linear_combination (aeval T r * T 0 * aeval T J ^ a₀) * eb - (T 0 * aeval T J ^ a₀) * e4
end SiegelZilberPink.SiegelHeightBound.HeightFractionEquations
end

section
namespace SiegelZilberPink.SiegelHeightBound.I
open Filter Topology Matrix MvPolynomial
open SiegelZilberPink.AxSchanuelOnArc SiegelZilberPink.ScaleAuxiliaryFunction
variable {g M : ℕ}
theorem cov_n (l2 : L2) (a2 : SiegelZilberPink.A2) (j2 : AxSchanuelOnArc.J2) (jg : AxSchanuelOnArc.J2g) (c0 : AxSchanuelOnArc.C0) (ca : AxSchanuelOnArc.C1a) (c2 : AxSchanuelOnArc.C2a) (m2 : AxSchanuelOnArc.M2) (p1 : ScaleAuxiliaryFunction.P1)
    (xt : ScaleAuxiliaryFunction.IntegralHomExtension₂) (d1 : DoublingMatrixAlgebra) (d2 : DoublingSiegelSpace) (pr : SectionPairSeparation) (re : EffectiveRelationBound) (eqs : EffectiveEquationsBound) (op : ModelPointsNearby) : EffectiveCoveringBound :=
    fun g M m n lv R₀ hR hL₀ hm₀ hn₀ => by
  classical
  choose 𝓔 E0 E1 E2 using hL₀.2.2
  obtain ⟨-, ⟨𝒯, lv, hT⟩, -⟩ := lv
  obtain ⟨cR, b₁, R⟩ := re m R₀ hR hm₀
  obtain ⟨c, b₂, Eq⟩ := eqs n m R₀ hR hn₀ hm₀
  obtain ⟨k, e₁, hk⟩ : ∃ k, k = R₀ + 8 * M ^ 2 + 1 ∧ ∀ Y ≥ k, PS (MvPolynomial.X (none : Option (LevelCharacteristic g M)) ^ (8 * M ^ 2) - 1) Y (2 ^ Y) ∧
      ∀ c₀, ∀ f ∈ 𝓔 c₀, PS f Y (2 ^ Y) := ⟨_, rfl, fun Y hY => ⟨SiegelEffective.ps_cyc _ (by omega), fun c₀ f hf =>
        SiegelEffective.ps_mono (E0 c₀ f hf) (by omega)⟩⟩
  refine ⟨n + 2 + (c + 1) + (m + (k + 1) * cR), (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 1 hn₀)
    have b1 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 1 hm₀)
    have b2 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 1 hL₀.1.le.1)
    have b3 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 1 (le_refl R₀))
    have b4 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 1) b₁)
    have b5 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 1) b₂)
    refine SiegelEffective.up (SiegelEffective.step (k := 1) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact b0 _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible exact b3 _
      | with_reducible exact b4 _
      | with_reducible exact b5 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)), fun L _ _ _ I c₀ t τ τ' S X Z T ξ ev N D hZ => ?_⟩
  have x2 := D.two
  have mo : ∀ {a}, a ≤ n + 2 + (c + 1) + (m + (k + 1) * cR) → X ^ a ≤ X ^ _ :=
    Nat.pow_le_pow_right (by omega)
  have a1 := model_coord_mem_ratIntegralClosure D.mod
  have M8 : 0 < 8 * M ^ 2 := by have := lv.1; positivity
  have at' : ∀ j, cond j τ' τ ∈ siegel g ∧ thetaNull₂ M (cond j τ' τ) c₀ ≠ 0 ∧
      ratio M c₀ (cond j τ' τ) = fun c => S (cond j I.u' I.u c) := fun j => j.rec
    ⟨D.loc.1, D.loc.2.2.1, funext fun c => (D.loc.2.2.2.2.2 c).1.symm⟩
    ⟨D.loc.2.1, D.loc.2.2.2.1, funext fun c => (D.loc.2.2.2.2.2 c).2.symm⟩
  have sζ := D.loc.2.2.2.2.1
  obtain ⟨y1, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self x2).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : LevelCharacteristic g M → Fin m) f h => R _ L S X _ Z T ξ ev N D.mod (x2.trans xl) xl
    (pow_mul X _ cR ▸ (mo (by omega)).trans hZ) _ (ps_rename (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, q1, q2, q3, q4, q5, q6⟩ := Eq L T D.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le x2 fun i => ⟨D.mod.pos, by simpa using D.mod.hs i,
      deg_le D.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have xc : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; nlinarith
  have q7 := fun Y (h : X ^ (c + 1) ≤ Y) => ((PS.X 0).mul q2).mono (xc.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  have b := bas xt op D.mod (Q := Q) (fun φ i => q5 φ i _ (by
    simp [val_mul φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) M8 (sub_eq_zero.1 (by
      simpa using R I.u _ y1 (by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 lv.1.ne'
        simp only [map_sub, map_pow, rename_X, map_one, aeval_X, Option.elim, sζ, ex, sub_eq_zero]
        rw [← Complex.exp_nat_mul]
        convert Complex.exp_two_pi_mul_I using 2
        push_cast
        field_simp)))
  obtain ⟨T₀, t1', t2'⟩ := nz D.ty a1
  obtain ⟨U, u1, u2, u3⟩ := m2 g M 𝒯 lv c₀ T₀ ((hT _).2 t1')
  have n0 : ∀ p ∈ Pts T ξ, eval p.1 (intPolynomialToComplex (hO J)) ≠ 0 → ∀ j, ∀ c ∈ T₀, p.2 (cond j I.u' I.u c) ≠ 0 := by
    rintro p ⟨φ, h1, h2⟩ h j c hc
    obtain ⟨G, -, e⟩ := D.div
    rw [h1, ev_hO, map_mul, aeval_X, e, val_mul φ (a1 _) (aeval_mem _ a1 G)] at h
    exact h2 _ ▸ t2' φ (left_ne_zero_of_mul (left_ne_zero_of_mul h)) j c hc
  have cv := fun j => b.cover c0 ca jg U (Γ := G4 g M) (u1 ▸ inf_le_left) (by
    rw [u2, u3]; exact fun _ h _ h' => exists_levelFour_act_of_thetaAffineCoord_eq l2 a2 j2 lv h h') q3
    (fun s o => o.elim (∏ c ∈ T₀, s (cond j I.u' I.u c))⁻¹ fun c => s (cond j I.u' I.u c)) fun p hp h => by
      have an : ∀ i, AnalyticAt ℂ (fun s : Fin m → ℂ => s i) p.2 := analyticAt_pi_iff.1 analyticAt_id
      refine ⟨analyticAt_pi_iff.2 fun o => o.rec ((Finset.analyticAt_fun_prod _ fun c _ => an _).fun_inv
        (Finset.prod_ne_zero_iff.2 (n0 p hp.2 h j))) fun c => an _, ?_⟩
      obtain ⟨τ₁, h1, h2, h3⟩ := E2 c₀ (fun c => p.2 (cond j I.u' I.u c)) (fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (cond j I.u' I.u) f (y2 c₀ f hf) (by
          rw [aeval_rename, ← E1 c₀ _ (at' j).1 (at' j).2.1 f hf, (at' j).2.2, ← sζ]
          exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [val_aeval φ a1, ← funext h2, val_zero, aeval_rename] at this
        rw [← this, ← sζ, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)) ⟨T₀, t1', n0 p hp.2 h j⟩
      rw [u2, u3]
      exact ⟨_, coord_mem_and_thetaAffineCoord_eq_of_ratio j2 t1'.1 h1 h2 h3 (n0 p hp.2 h j)⟩
  rw [u2, u3] at cv
  have p0 : (cw fun i => val ev (T i), S) ∈ Pts T ξ := ⟨ev, rfl, fun i => (D.mod.ev_eq i).symm⟩
  have p1' : eval (cw fun i => val ev (T i)) (intPolynomialToComplex (hO J)) ≠ 0 := fun h => q1 (by
    rw [(mul_eq_zero.1 (D.mod.indep _ (q7 Z ((mo (by omega)).trans hZ)) ((ev_hO _ J).symm.trans
      h))).resolve_left (X_ne_zero 0)]
    exact dvd_zero _)
  obtain ⟨𝒮, Γ, ρ, h1, h2⟩ := glue l2 a2 j2 jg c0 c2 d1 d2 pr lv q1 (size p1 (ps_rename (q7 _ le_rfl) _)
    (le_trans (by
      rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
      exact Nat.mul_le_mul_right _ (Nat.lt_pow_self x2).le) (mo (Nat.le_add_right _ _))))
    ((p1 _ J _ _ q2).1.trans (mo (by omega))) q3 q4 (mo (by rw [Fintype.card_fin]; omega)) q6 b
    (fun p hp => ⟨hp.1.trans sζ, hp.2⟩) cv (v₀ := fun j => upperTriangleCoords (cond j τ' τ)) (s₀ := S) fun j =>
      ⟨p1', ⟨rfl, p0⟩, coord_mem_and_thetaAffineCoord_eq_of_ratio j2 t1'.1 (at' j).1 (at' j).2.1 (at' j).2.2 (n0 _ p0 p1' j)⟩
  have db := ((d2 g).2.2.2 fun j => upperTriangleCoords (cond j τ' τ)).1
  exact ⟨J, 𝒮, Γ, ρ, h1, _, h2, rfl, (congrArg sym (db false)).trans ((j2 g).1 τ D.loc.1),
    (congrArg sym (db true)).trans ((j2 g).1 τ' D.loc.2.1), rfl⟩
end SiegelZilberPink.SiegelHeightBound.I
end

section
namespace SiegelZilberPink.SiegelHeightBound.R
open Matrix Complex Filter Topology
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace sym upperTriangleCoords HS Tot Fib IsCov UpperHalfPlaneSet₃ actF actV SiegelComplexStructureOfCoords)
open SiegelZilberPink.ScaleAuxiliaryFunction (IC AZ IntegralClosureRat K0 val intPolyEval Model HasPolyHouseBound PS)
variable {g M m n : ℕ}
theorem exists_exponent_le_add_pow (m c : ℕ) (C : ℝ) : ∃ e : ℕ,
    e = (1 * m + 5 + 1 + 1 + 1) * c + (⌈C⌉₊ + (1 * m + 0 + 1 + 5 + 0 + 1)) ∧ ∀ (X Y d : ℕ) (Z : ℝ), 2 ≤ X → X ≤ Y → 0 ≤ Z → d ≤ X ^ m →
    (d + (X + 2 * (X * Z)) + 2) ^ c ≤ (Y + Z) ^ e ∧ C * ((d + 1) * (X + 2 * (X * Z)) + 1) ≤ (Y + Z) ^ e := by
  obtain ⟨k, e₁, hk⟩ : ∃ k : ℕ, k = ⌈C⌉₊ ∧ C ≤ k := ⟨_, rfl, Nat.le_ceil C⟩
  refine ⟨(1 * m + 5 + 1 + 1 + 1) * c + (k + (1 * m + 0 + 1 + 5 + 0 + 1)), by rw [e₁], fun X Y d Z h1 h2 h3 h4 => ?_⟩
  have a1 : (2 : ℝ) ≤ X := by exact_mod_cast h1
  have a2 : (X : ℝ) ≤ Y := by exact_mod_cast h2
  have hW : (2 : ℝ) ≤ Y + Z := by linarith
  have b1 : (X : ℝ) ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have b2 : Z ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have b3 : (2 : ℝ) ≤ (Y + Z) ^ 1 := by rwa [pow_one]
  have b4 : (d : ℝ) ≤ (Y + Z) ^ (1 * m) := le_trans (by exact_mod_cast h4) (ThetaGaloisAction.pow_le_pow_mul_of_le_pow (by positivity) b1 m)
  have b5 : X + 2 * (X * Z) ≤ (Y + Z) ^ 5 := ThetaGaloisAction.add_le_pow_add_succ_of_le_pow hW b1 (ThetaGaloisAction.mul_le_pow_add_of_le_pow hW (by positivity) b3 (ThetaGaloisAction.mul_le_pow_add_of_le_pow hW h3 b1 b2))
  have b6 : (1 : ℝ) ≤ (Y + Z) ^ 0 := by simp
  exact ⟨ThetaGaloisAction.le_pow_of_le_pow_of_le hW (ThetaGaloisAction.pow_le_pow_mul_of_le_pow (by positivity) (ThetaGaloisAction.add_le_pow_add_succ_of_le_pow hW (ThetaGaloisAction.add_le_pow_add_succ_of_le_pow hW b4 b5) b3) c) (Nat.le_add_right _ _),
    ThetaGaloisAction.le_pow_of_le_pow_of_le hW (ThetaGaloisAction.mul_le_pow_add_of_le_pow hW (by positivity) (hk.trans (ThetaGaloisAction.natCast_le_pow_of_two_le₄ hW k))
      (ThetaGaloisAction.add_le_pow_add_succ_of_le_pow hW (ThetaGaloisAction.mul_le_pow_add_of_le_pow hW (by positivity) (ThetaGaloisAction.add_le_pow_add_succ_of_le_pow hW b4 b6) b5) b6)) (Nat.le_add_left _ _)⟩
theorem effectiveArithmeticBound_of_parts (l2 : L2) (p1 : ScaleAuxiliaryFunction.P1) (h3 : ScaleAuxiliaryFunction.H3) (g4 : MumfordTateComplexityBound.G4) (g5 : SiegelEffective.G5n) : EffectiveRelationStatement := by
  rintro g M m n - R₀ hR ⟨gd, est, -⟩ hm₀ -
  have hM := gd.pos
  have hC := g5 g M R₀ gd
  obtain ⟨e, e₁, he⟩ := exists_exponent_le_add_pow m R₀ (SiegelEffective.E 4 R₀)
  refine ⟨e, (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 4 hm₀)
    have b1 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 4 (le_refl R₀))
    have b2 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 4) (le_refl (SiegelEffective.E 4 R₀)))
    refine SiegelEffective.up (SiegelEffective.step (k := 4) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact b0 _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)), fun L _ _ _ I c₀ S X Z T ξ ev N Y J 𝒮 Γ ρ Mo hX hY Cv W hW p hp ⟨q, a, q0, q1, ha⟩ => ?_⟩
  obtain ⟨⟨hτ, -, h0, -, hz, hr⟩, φ, f1, f2⟩ := Cv.pts p hp
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by
    rw [← (ha _).2, f1, optionCoord_finSuccEquiv]
  have hv : ∀ i, val φ (N * ξ i) = N * p.2.2 i := fun i => by
    rw [ScaleAuxiliaryFunction.val_mul φ (natCast_mem _ N) (mem_ratIntegralClosure_of_natCast_mul_mem Mo.pos (Mo.hs i).1), ScaleAuxiliaryFunction.val_natCast, f2]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * p.2.2 i)) ∧ (minpoly ℚ ((q : ℂ) ^ X * (N * p.2.2 i))).natDegree ≤ X :=
    fun i => by
      obtain ⟨P, a1, a2, a3, a4⟩ := h3 _ L T Mo.basis _ (Mo.hs i).1
      have a5 := root_val φ (Mo.hs i).aq (P := P) (by
        rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
      simp only [hT, hv] at a5
      have := ThetaGaloisAction.scale_int a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (a4 _ _ (one_le_pow₀ one_le_two) (Mo.hs i) k)).1) _ a5
      exact ⟨this.1, this.2.trans (a2 ▸ deg_le Mo i)⟩
  obtain ⟨k, k1, k2, k3⟩ := ThetaGaloisAction.small_field _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast Mo.pos.ne')
  have k4 : ∀ i, p.2.2 i ∈ k := fun i => by
    have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (k3 i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  have hin : MumfordTateComplexityBound.ThetaPointInField M k (t1 p.2) := ⟨hτ, k1, hz ▸ k4 _, fun c₁ c => by
    have := div_mem (k4 (I.u c)) (k4 (I.u c₁))
    rwa [(hr c).1, (hr c₁).1, ratio, ratio, div_div_div_cancel_right₀ h0] at this⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have ho : MumfordTateComplexityBound.House M k (t1 p.2) (X + 2 * (X * W)) := by
    refine ⟨by positivity, (q : ℂ) ^ X * N / thetaNull₂ M (t1 p.2) c₀, div_ne_zero s0 h0, fun c => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc, ← ratio, ← (hr c).1, mul_assoc]
    refine ⟨k3 _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
    have sv : ∀ x ∈ IntegralClosureRat T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
      rw [ScaleAuxiliaryFunction.val_of _ hx, ScaleAuxiliaryFunction.val_of _ hx]; rfl
    have b1 := (Mo.hs (I.u c)).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
      rw [sv _ (ScaleAuxiliaryFunction.apply_mem_integralClosureRat T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
      exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
    rw [sv _ (Mo.hs _).aq, hv] at b1
    have b2 : (2 : ℝ) ^ X ≤ Real.exp X := by
      rw [← mul_one (X : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
      Real.exp_add, Real.exp_nat_mul, mul_comm]
    exact mul_le_mul (b1.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
  obtain ⟨n1, n2⟩ := he X Y _ W hX hY hW (by simpa using k2)
  obtain ⟨N', ⟨𝔥, d1, d2⟩, d3⟩ := est _ k _ hin ho
  obtain ⟨γ, hγ⟩ := gd.red.1 _ hτ
  obtain ⟨i1, i2⟩ := (g4 g γ _).2 M _ _ k gd.base hM hin
  refine ⟨⟨𝔥, N', d1, d2, d3.trans n1⟩, γ, fun i j => ?_⟩
  rw [SiegelComplexStructureOfCoords, show sym (actV γ (prV false p.2.1)) = _ from sym_coord_of_isSymm (ThetaGaloisAction.complexStructure_act_int l2 γ hτ).1.1]
  exact ((hC _ k _ (gd.red.2.1 _ hγ) i1 (i2 _ ho) i j).trans n2).trans (by linarith [Real.add_one_le_exp ((Y + W) ^ e)])
end SiegelZilberPink.SiegelHeightBound.R
end

section
namespace SiegelZilberPink.SiegelHeightBound.R
open Matrix Complex Filter Topology
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace sym upperTriangleCoords HS Tot Fib IsCov UpperHalfPlaneSet₃ actF actV SiegelComplexStructureOfCoords)
open SiegelZilberPink.ScaleAuxiliaryFunction (IC AZ IntegralClosureRat K0 val intPolyEval Model HasPolyHouseBound PS)
variable {g M m n : ℕ}
theorem exists_exponent_four_mul_pow_le (g m : ℕ) : ∃ c : ℕ,
    c = (m + 1 + ((4 + 1) * (g + g) + (4 + 1) * (g + g) + 1) + 1) + (g + g + 1 + 1) ∧ ∀ X l : ℕ, 2 ≤ X → m + 1 + ((4 * l) ^ (g + g) + (4 * l) ^ (g + g)) ≤ (X + l) ^ c ∧
    g + g + X ≤ X ^ c := by
  refine ⟨(m + 1 + ((4 + 1) * (g + g) + (4 + 1) * (g + g) + 1) + 1) + (g + g + 1 + 1), rfl, fun X l hX => ⟨?_, ?_⟩⟩
  · have hW : (2 : ℝ) ≤ X + l := by exact_mod_cast hX.trans (Nat.le_add_right X l)
    have a := ThetaGaloisAction.pow_le_pow_mul_of_le_pow (by positivity) (ThetaGaloisAction.mul_le_pow_add_of_le_pow hW (Nat.cast_nonneg l) (ThetaGaloisAction.natCast_le_pow_of_two_le₄ hW 4) (n := 1) (by simp)) (g + g)
    exact_mod_cast ThetaGaloisAction.le_pow_of_le_pow_of_le hW (ThetaGaloisAction.add_le_pow_add_succ_of_le_pow hW (ThetaGaloisAction.natCast_le_pow_of_two_le₄ hW (m + 1)) (ThetaGaloisAction.add_le_pow_add_succ_of_le_pow hW a a)) (Nat.le_add_right _ _)
  · have hW : (2 : ℝ) ≤ X := by exact_mod_cast hX
    exact_mod_cast ThetaGaloisAction.le_pow_of_le_pow_of_le hW (ThetaGaloisAction.add_le_pow_add_succ_of_le_pow hW (ThetaGaloisAction.natCast_le_pow_of_two_le₄ hW (g + g)) (pow_one _).ge) (Nat.le_add_left _ _)
theorem effectiveRelationSystemBound_of_system (H : SiegelNullsSystem) : EffectiveThetaSystemHouseBound := by
  intro g M m n h16 hM R₀ hR hg₀ _ hm₀ _
  obtain ⟨c, e₁, hc⟩ := exists_exponent_four_mul_pow_le g m
  refine ⟨c, (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 0 hg₀)
    have b1 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 0 hm₀)
    refine SiegelEffective.up (SiegelEffective.step (k := 0) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact b0 _
      | with_reducible exact b1 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)), fun L _ _ _ I c₀ S X Z T ξ ev N l G Mo hX ho ok => ?_⟩
  have hl := ho.pos
  have h4 : 4 ∣ M := Dvd.dvd.trans ⟨4, rfl⟩ h16
  obtain ⟨a1, a2, -, -, -, a3⟩ := ok.loc
  obtain ⟨s1, s2⟩ := sys_gen H hM hl G.j a1 ok.root (fun a => (ok.sys a).1) fun c => (a3 c).1
  obtain ⟨t1, t2⟩ := sys_gen H hM hl G.j a2 ok.root (fun a => (ok.sys a).2) fun c => (a3 c).2
  obtain ⟨z, p⟩ := hs_sys hM h4 hl (ThetaNullArithmetic.sys_smul s1 N) fun b c hc => by rw [s2 b c hc]; exact Mo.hs _
  obtain ⟨-, p'⟩ := hs_sys hM h4 hl (ThetaNullArithmetic.sys_smul t1 N) fun b c hc => by rw [t2 b c hc]; exact Mo.hs _
  obtain ⟨n1, n2⟩ := hc X l hX
  have n3 : (2 : ℝ) ^ g * 2 ^ g * 2 ^ X ≤ 2 ^ X ^ c := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ one_le_two n2
  let x : (Fin m ⊕ Unit) ⊕ ((SymplecticIndex g → Fin (4 * l)) ⊕ (SymplecticIndex g → Fin (4 * l))) → L :=
    Sum.elim (Sum.elim (fun i => N * ξ i) fun _ => G.ζ 1)
      (Sum.elim (fun a => 2 ^ g * (N * G.U fun i => (a i : ℕ))) fun a => 2 ^ g * (N * G.U' fun i => (a i : ℕ)))
  refine ⟨fun k => (z k).1, fun a => ⟨mul_assoc (2 ^ g : L) N _ ▸ (p a).1, mul_assoc (2 ^ g : L) N _ ▸ (p' a).1⟩,
    _, inferInstance, x, by simpa using n1, le_antisymm ?_ ?_, ?_⟩
  · have hx : ∀ i, x i ∈ IntermediateField.adjoin (K0 T) (Set.range x) := fun i =>
      IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    generalize IntermediateField.adjoin (K0 T) (Set.range x) = E at hx ⊢
    have d : ∀ (k : ℕ) (a : L), 0 < k → k * a ∈ E → a ∈ E := fun k a hk h => by
      have := mul_mem (inv_mem (natCast_mem E k)) h
      rwa [inv_mul_cancel_left₀ (by exact_mod_cast hk.ne')] at this
    have d2 : ∀ a : L, 2 ^ g * (N * a) ∈ E → a ∈ E := fun a h =>
      d N a Mo.pos (d (2 ^ g) _ (by positivity) (by exact_mod_cast h))
    obtain ⟨b1, b2⟩ := sys_mem hl s1 E (hx (.inl (.inr ()))) fun a => d2 _ (hx (.inr (.inl a)))
    obtain ⟨-, b3⟩ := sys_mem hl t1 E (hx (.inl (.inr ()))) fun a => d2 _ (hx (.inr (.inr a)))
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    exacts [d N _ Mo.pos (hx (.inl (.inl i))), b1 k, b2 a, b3 a]
  · refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨(i | i) | (a | a), rfl⟩
    · exact mul_mem (natCast_mem _ N) (G.x T ξ i).2
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inr ⟨1, rfl⟩)))
    · exact mul_mem (pow_mem (ofNat_mem _ 2) g) (mul_mem (natCast_mem _ N) (G.a T ξ _).2)
    · exact mul_mem (pow_mem (ofNat_mem _ 2) g) (mul_mem (natCast_mem _ N) (G.b T ξ _).2)
  · rintro ((i | i) | (a | a))
    · exact (Mo.hs i).mono (by omega) (pow_le_pow_right₀ one_le_two (by omega))
    · exact (z 1).mono (Nat.zero_le _) (one_le_pow₀ one_le_two)
    · exact (p _).mono (by omega) n3
    · exact (p' _).mono (by omega) n3
end SiegelZilberPink.SiegelHeightBound.R
end

section
namespace SiegelZilberPink.MarkingGaloisAction
open Matrix Complex SiegelZilberPink.P1
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open SiegelZilberPink.SiegelHeightBound
open SiegelZilberPink.ScaleAuxiliaryFunction (K0)
theorem deg_n (smk : MarkingOfThetaConjugate) (aut : F.ComplexAutomorphismExtension₂) (t0 : ThetaCharacteristicShift) : EffectiveDegreeBound := by
  intro g M m n lv R₀ hR hL₀ _ _
  refine ⟨1 + (7 + ((8 * M ^ 2 + 7 * Fintype.card (SymplecticIndex g × SymplecticIndex g)) + (8 * M ^ 2 + 7 * Fintype.card (SymplecticIndex g × SymplecticIndex g)))), (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 0 hL₀.1.g_le)
    have b1 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 0 hL₀.1.le.1)
    refine SiegelEffective.up (SiegelEffective.step (k := 0) hR ?_)
    repeat' first
      | with_reducible exact b0 _
      | with_reducible exact b1 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)), ?_⟩
  intro L _ _ _ I c₀ S X Z T ξ ev N l G mo X2 l0 ⟨⟨s1, s2, n1, n2, ez, eu⟩, rt, sy⟩
  have pL : 0 < 32 * l ^ 2 := by positivity
  have : NeZero (32 * l ^ 2) := ⟨pL.ne'⟩
  have pr := ex_prim pL
  have al : Algebra.IsAlgebraic (K0 T) L := mo.basis.isAlgebraic_field
  have cK : Countable (K0 T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  have cL : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (K0 T) L).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  have f1 : (Set.range G.ζ).Finite := (Set.finite_range fun i : Fin (32 * l ^ 2) => G.ζ i.1).subset (by
    rintro _ ⟨k, rfl⟩
    obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := ex (1 / (32 * l ^ 2 : ℕ)) ^ k) (by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm k, _root_.zpow_mul, zpow_natCast, pr.pow_eq_one, _root_.one_zpow])
    exact ⟨⟨i, hi⟩, G.j.injective (by rw [rt, rt, zC_two_mul_eq_ex_zpow, zC_two_mul_eq_ex_zpow, zpow_natCast, e])⟩)
  have f2 : ∀ (U : SymplecticIntVec g → L) τ, (∀ a, G.j (U a) = un l c₀ τ a) → (Set.range U).Finite := fun U τ h =>
    ThetaNullArithmetic.fin_range U (N := (32 * l ^ 2 : ℕ)) (by positivity) fun a b => G.j.injective (by
      rw [h, h]; exact un_eq_of_dvd_sub t0 l0 _ _ fun i => ⟨b i, by simp⟩)
  have f3 := ((f1.union (f2 _ _ fun a => (sy a).1)).union (f2 _ _ fun a => (sy a).2)).to_subtype
  let E := IntermediateField.adjoin (K0 T) (Set.range ξ)
  let K := IntermediateField.adjoin E (Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
  have e : G.K T ξ = K.restrictScalars (K0 T) := by
    rw [IntermediateField.adjoin_adjoin_left, Gen.K, ← Set.union_assoc, ← Set.union_assoc]
  have dE : FiniteDimensional (K0 T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  have dK : FiniteDimensional E K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral.tower_top
  have sub := IntermediateField.subset_adjoin E (Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
  have rk := rank_le (D := Fin (32 * l ^ 2) × LevelTwistData g M l × LevelTwistData g M l) K (fun ι d =>
      (∀ k h, G.j (ι ⟨G.ζ k, h⟩) = (ex (1 / (32 * l ^ 2 : ℕ)) ^ d.1.1) ^ k) ∧
      (∀ a h, G.j (ι ⟨G.U a, h⟩) = tw c₀ G.τ d.2.1 a) ∧ ∀ a h, G.j (ι ⟨G.U' a, h⟩) = tw c₀ G.τ' d.2.2 a)
    (fun ι => by
      obtain ⟨s, hs⟩ := ext_aut aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
      replace hs : ∀ x h, G.j (ι ⟨x, h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
      have fx : ∀ i, s (G.j (ξ i)) = G.j (ξ i) := fun i => by
        have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
        exact (hs _ (K.algebraMap_mem ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
      obtain ⟨d, hd⟩ := exists_datum_map_un_eq_tw smk t0 lv l0 s1 n1 (σ := s) (ez ▸ fx _) fun c => (eu c).1 ▸ fx _
      obtain ⟨d', hd'⟩ := exists_datum_map_un_eq_tw smk t0 lv l0 s2 n2 (σ := s) (ez ▸ fx _) fun c => (eu c).2 ▸ fx _
      obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := s (ex (1 / (32 * l ^ 2 : ℕ)))) (by
        rw [← map_pow, pr.pow_eq_one, map_one])
      exact ⟨(⟨i, hi⟩, d, d'), fun k h => by rw [hs, rt, zC_two_mul_eq_ex_zpow, map_zpow₀, e],
        fun a h => by rw [hs, (sy a).1, hd], fun a h => by rw [hs, (sy a).2, hd']⟩)
    fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
      rintro _ ((⟨k, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
      exacts [G.j.injective ((h.1 _ _).trans (h'.1 _ _).symm), G.j.injective ((h.2.1 _ _).trans (h'.2.1 _ _).symm),
        G.j.injective ((h.2.2 _ _).trans (h'.2.2 _ _).symm)])
  rw [e]
  refine ⟨FiniteDimensional.trans (K0 T) E K, (Module.finrank_mul_finrank (K0 T) E K).ge.trans ?_⟩
  have b1 : 32 * l ^ 2 ≤ (X + l) ^ 7 := by
    rw [show (X + l) ^ 7 = (X + l) ^ 5 * (X + l) ^ 2 by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (show 2 ≤ X + l by omega) 5) (Nat.pow_le_pow_left (by omega) 2)
  have b2 : Fintype.card (LevelTwistData g M l) ≤ (X + l) ^ (8 * M ^ 2 + 7 * Fintype.card (SymplecticIndex g × SymplecticIndex g)) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_add, pow_mul _ 7]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left b1 _)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod] at rk
  rw [pow_add, pow_add, pow_add, pow_one]
  exact Nat.mul_le_mul (mo.rank.trans (by omega)) (rk.trans (Nat.mul_le_mul b1 (Nat.mul_le_mul b2 b2)))
end SiegelZilberPink.MarkingGaloisAction
end
