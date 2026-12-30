import Gln.Reciprocity.RegularWeight.Families.MonomialModules.Quotients
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.KernelMaps
import Gln.Reciprocity.RegularWeight.Families.Classicality.FreeModelExactness
import Gln.Reciprocity.RegularWeight.Families.MonomialModules.AntitoneExponents
import Gln.Reciprocity.RegularWeight.Families.Classicality.BinomialInterpolation
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.ModuleTwist
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.LeviOccurrence
import Gln.Reciprocity.RegularWeight.Families.MonomialModules.PointExistenceStatements
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace IndexChangeNonvanishing
open MonomialRescaling ReindexTwistNonvanishing
theorem completeLocalCoefficient_integers {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)] {ϖ : OE E} (hO : CoefficientRingConditions l (OE E) E ϖ) :
    CompleteLocalCoefficient (OE E) (PowerSeries.constantCoeff (PowerSeries.C ϖ)) := by
  rw [PowerSeries.constantCoeff_C]
  exact ⟨inferInstance, hO.cpl, hO.fin, hO.irr.not_isUnit, mem_nonZeroDivisors_of_ne_zero hO.irr.ne_zero⟩
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)] {ϖ : OE E} {Γ 𝒢 σ σ' Y Mo : Type} [Group Γ] [Group 𝒢]
  [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor (OE E) Γ U R)
theorem sees (hO : CoefficientRingConditions l (OE E) E ϖ) (hI : 𝒳.I = Ideal.span {ϖ}) {Δ : Type} [Monoid Δ] {deg : Mo → ℕ} {C : ℕ}
    (𝔞 : MonoidActionMatrices (PowerSeries (OE E)) Δ Mo (PowerSeries.C ϖ) deg C) (M : ProfiniteCoefficientModule (OE E) Δ) (hM : IsMono 𝔞 PowerSeries.constantCoeff Set.univ M) :
    𝒳.Sees M := by
  obtain ⟨-, -, h3, -⟩ := monoA_holds _ (OE E) _ _ _ _ _ 𝔞 PowerSeries.constantCoeff (completeLocalCoefficient_integers hO)
  intro i
  obtain ⟨k, hk⟩ := (h3 _ M hM).1 i
  refine ⟨k, fun x hx v => hk (Submodule.smul_mem_smul ?_ trivial)⟩
  rwa [hO.irr.maximalIdeal_eq, ← hI]
theorem lift (fd : FiniteDimensional ℚ_[l] E) (hO : CoefficientRingConditions l (OE E) E ϖ) {S S₀ : ℕ → Type} [∀ n, CommRing (S n)] [∀ n, CommRing (S₀ n)]
    (T₀ : ComplexTower₂ S₀) (T₁ : ComplexTower₂ S) (ρ : ∀ n, S₀ n →+* S n) (f : (∀ n, S₀ n) →+* ∀ n, S n) (hf : ∀ b n, f b n = ρ n (b n))
    (g : T₀.Hom (T₁.res ρ)) (hg : g.IsEventualQuasiIso U) (α₀ : OE E →+* ∀ n, S₀ n) (α : OE E →+* ∀ n, S n) (hα : f.comp α₀ = α) (θ : ∀ n, S₀ n)
    (x : ∀ n, S n) (c u : OE E) (hc : c ≠ 0) (hu : u ≠ 0) (hθ : f θ = α c * x - α u) (hB : T₁.Bdd U) (hN : T₁.Nil U (α ϖ)) (D : ℕ)
    (hF : ∀ (h : ℕ) (u₀ : (OE E)ˣ), (T₁.cone (x - α (ϖ ^ h * u₀))).Top U D ∧ (∀ j, IsFiniteUpToPower α l ((T₁.cone (x - α (ϖ ^ h * u₀))).L U j)) ∧
      LevAt (T₁.cone (x - α (ϖ ^ h * u₀))) U (α ((ϖ ^ h * u₀) ^ 2)))
    (ζ₀ : (∀ n, S₀ n) →+* Ql l) (hcon : ∀ o, ζ₀ (α₀ o) = o) (hn : ∃ j, ¬ ZeroAt (RingHom.ker ζ₀) ((T₀.cone θ).L U j)) :
    ∃ (ζ : (∀ n, S n) →+* Ql l) (h : ℕ) (u₀ : (OE E)ˣ), (∀ o, ζ (α o) = o) ∧ ζ.comp f = ζ₀ ∧
      ∃ j, ¬ ZeroAt (RingHom.ker ζ) ((T₁.cone (x - α (ϖ ^ h * u₀))).L U j) := by
  haveI := RingHom.ker_isPrime ζ₀
  obtain ⟨z, z1, z2, z3⟩ := prime_tw T₀ T₁ ρ f hf g hg θ (RingHom.ker ζ₀) hn
  rw [hθ] at z2
  obtain ⟨h, u₀, -, j, hj⟩ := exists_eq_mul_and_cone_nonzero ϖ c u hO.irr hc hu α T₁ hB hN x z (fun o ho => by
    have := z3 (α₀ o) (by rw [← hα] at ho; exact ho)
    rw [RingHom.mem_ker, hcon] at this
    exact_mod_cast this) z2
  obtain ⟨h1, h2, h3⟩ := hF h u₀
  have hfe : ∀ b, f b = fun n => ρ n (b n) := fun b => funext (hf b)
  have hr := fun j b => ((twLaw_holds S U).2.2.2.2.2.2 S₀ ρ (T₁.cone (x - α (ϖ ^ h * u₀)))).2.2.1 j b
  obtain ⟨ζ, k1, k2, k3⟩ := StandardPointLift.lift_pt extPt_holds ptOf_holds finiteQuotient_holds fd U ((T₁.cone (x - α (ϖ ^ h * u₀))).res ρ) _ ρ f hf α₀ α hα _
    (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero h hO.irr.ne_zero) u₀.ne_zero)) D h1 h2 h3
    (fun j b hb => (hr j b).2 (by rw [← hfe]; exact hb)) ζ₀ hcon (fun b hb => z3 b (by
      by_contra hbz
      exact hj fun y => ⟨f b, hbz, (twLaw_holds S U).2.2.2.1 _ j _ (by rw [hfe]; exact (hr j b).1 (hb j)) y⟩))
  exact ⟨ζ, h, u₀, k1.con, k2, k3⟩
theorem core (fd : FiniteDimensional ℚ_[l] E) (hO : CoefficientRingConditions l (OE E) E ϖ) (hI : 𝒳.I = Ideal.span {ϖ}) (P : HeckeMonoidDatum Γ 𝒢 σ) (Q : HeckeMonoidDatum Γ 𝒢 σ')
    {Kp Km : Subgroup 𝒢} {Tp : Submonoid 𝒢} (φ : P.Δ →* Q.Δ) (χ : P.Δ →* OE E) {deg : Mo → ℕ} {C : ℕ}
    (𝔞 : MonoidActionMatrices (PowerSeries (OE E)) Q.Δ Mo (PowerSeries.C ϖ) deg C) (M : ProfiniteCoefficientModule (OE E) Q.Δ) (a : σ) (a' : σ') (u : OE E)
    (ζ₀ : (∀ n, MvPolynomial σ (R n)) →+* Ql l) (ls : σ → List σ') (D : ℕ) (hF : FinAll (Y := Y) 𝒳 Q IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D)
    (hι : P.ι = Q.ι) (hK : P.K = Q.K) (hIw : IwahoriFactorization Q.K Kp Km Tp) (ht : ∀ b, (Q.t b : 𝒢) ∈ Tp) (hφ : ∀ δ, (φ δ : 𝒢) = δ)
    (hχ : ∀ δ : P.Δ, (δ : 𝒢) ∈ Q.K → χ δ = 1) (hls : ∀ t, (P.t t : 𝒢) = ((ls t).map fun b => (Q.t b : 𝒢)).prod) (ha : ls a = [a'])
    (hc : χ (P.t a) ≠ 0) (hd : ∀ j i, j ≠ i → 𝔞.a (Q.t a') j i = 0) (hv : ∀ j, PowerSeries.C ϖ ^ deg j ∣ 𝔞.a (Q.t a') j j)
    (hM : IsMono 𝔞 PowerSeries.constantCoeff Set.univ M) (hcon : ∀ o, ζ₀ (𝒳.al σ o) = o) (hu : u ≠ 0)
    (hn : TowerConeNonzeroAt Y 𝒳 P (twP χ (resP φ M)) a u ζ₀) :
    ∃ (ζ : (∀ n, MvPolynomial σ' (R n)) →+* Ql l) (h : ℕ) (u₀ : (OE E)ˣ), TowerConeNonzeroAt Y 𝒳 Q M a' (ϖ ^ h * u₀) ζ ∧ (∀ r, ζ (cR _ r) = ζ₀ (cR _ r)) ∧
      (∀ t, ζ₀ (fun _ => X t) = (χ (P.t t) : Ql l) * ζ (listMonomial R (ls t))) ∧
      ∀ k k' : List σ', (k.map fun b => (Q.t b : 𝒢)).prod = (k'.map fun b => (Q.t b : 𝒢)).prod → ζ (listMonomial R k) = ζ (listMonomial R k') := by
  obtain ⟨g, hg⟩ := reidx_holds (OE E) Γ 𝒢 σ' Y U R 𝒳 Q IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp σ P Kp Km Tp φ χ
    (fun t => Multiset.toFinsupp (ls t : Multiset σ')) M hι hK hIw ht hφ hχ fun t => ⟨ls t, rfl, hls t⟩
  generalize hρ : monomialSubstitution₂ 𝒳 (fun a => χ (P.t a)) (fun t => Multiset.toFinsupp (ls t : Multiset σ')) = ρ at g hg
  have hρX : ∀ n t, ρ n (X t) = MvPolynomial.C (𝒳.s n (χ (P.t t))) * listMonomial R (ls t) n := fun n t => by
    rw [← hρ, ← monomial_toFinsupp_eq_listMonomial]; simp only [monomialSubstitution₂, eval₂Hom_X']
  have hρC : ∀ n r, ρ n (MvPolynomial.C r) = MvPolynomial.C r := fun n r => by simp [← hρ, monomialSubstitution₂]
  let f : (∀ n, MvPolynomial σ (R n)) →+* ∀ n, MvPolynomial σ' (R n) := RingHom.pi fun n => (ρ n).comp (Pi.evalRingHom _ n)
  have fX : ∀ t, f (fun _ => X t) = 𝒳.al σ' (χ (P.t t)) * listMonomial R (ls t) := fun t => funext fun n => hρX n t
  have fC : ∀ r, f (cR σ r) = cR σ' r := fun r => funext fun n => hρC n _
  have fA : f.comp (𝒳.al σ) = 𝒳.al σ' := RingHom.ext fun o => funext fun n => hρC n _
  have hS := sees 𝒳 hO hI 𝔞 M hM
  obtain ⟨ζ, h, u₀, k1, k2, k3⟩ := lift fd hO _ (𝒳.cy (Y := Y) Q IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M) ρ f (fun _ _ => rfl) g.hom hg (𝒳.al σ) (𝒳.al σ') fA
    (𝒳.th a u) (fun _ => X a') (χ (P.t a)) u hc hu (by
      rw [PrimeToPFunctor.th, map_sub, fX, ha, listMonomial_singleton, ← fA]; rfl)
    ((coef_holds (OE E) Γ 𝒢 σ' Y U R 𝒳 Q _ _).2.2.2 D hF M hS).1
    (((twMaps_holds (OE E) Γ 𝒢 σ' Y U R 𝒳 Q _ _).1 M hS).2.1 ϖ (hI ▸ Ideal.mem_span_singleton_self ϖ)) (D + 1)
    (fun h u₀ => SiegelCochainTowers.fibreTowerFinite_holds l E ϖ Γ 𝒢 σ' Y Mo U R 𝒳 Q _ _ D deg C 𝔞 M a' h u₀ hO hI hF hM hd hv) ζ₀ hcon hn
  refine ⟨ζ, h, u₀, k3, fun r => by rw [← k2, RingHom.comp_apply, fC], fun t => by rw [← k2, RingHom.comp_apply, fX, map_mul, k1],
    fun k k' e => ?_⟩
  haveI := RingHom.ker_isPrime ζ
  rw [← sub_eq_zero, ← map_sub]
  exact mem_prime_of_kills _ _ _ (RingHom.ker ζ) (kills_of_smul_eq_zero 𝒳 Q _ _ M _ fun n N x => by
    rw [Pi.sub_apply, sub_smul, sub_eq_zero]; exact mulL 𝒳 Q hIw ht k k' e n N x) k3
end
theorem not_zeroAt_cone_of_quasiIso {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ} {T₀ T₁ : ComplexTower₂ R} (g : T₀.Hom T₁) (hg : g.IsEventualQuasiIso U) (θ : ∀ n, R n)
    (z : Ideal (∀ n, R n)) (h : ∃ j, ¬ ZeroAt z ((T₀.cone θ).L U j)) : ∃ j, ¬ ZeroAt z ((T₁.cone θ).L U j) := by
  obtain ⟨j, hj⟩ := h
  have hb := ((twLaw_holds R U).2.2.1 _ _ _ (((twLaw_holds R U).2.2.1 _ _ g hg).2.2.2.2 θ)).1 j
  exact ⟨j, fun h => hj (zero_of _ hb.1 _ h)⟩
end IndexChangeNonvanishing
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ReindexUntwist
open MonomialRescaling AntitoneExponentSums IndexChangeNonvanishing ReindexTwistNonvanishing
section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {LA Lc : LocalDataAtPrime p O E} {N : ℕ}
  (e : Lc.dbl.V ≃ LA.V) (α : LA.G N ≃* Lc.dbl.G N) (htor : ∀ x, α (LA.tor x) = Lc.dbl.tor (fwd e x)) (s : IxG Lc.V N → LA.G N)
  (hs : ∀ b, α (s b) = Lc.dbl.tor (exG b))
include htor hs
theorem s_tor (b : IxG Lc.V N) : ∃ x, (∀ w, Antitone (x w)) ∧ s b = LA.tor x := by
  obtain ⟨x, h1, h2⟩ := fwd_surj e (exG b) (antitone_generatorExponent b)
  exact ⟨x, h1, α.injective (by rw [hs, htor, h2])⟩
theorem s_eq (b : IxG Lc.V N) (x) (h : fwd e x = exG b) : LA.tor x = s b := α.injective (by rw [hs, htor, h])
theorem s_gen (x : LA.V → Fin N → ℤ) (h : ∀ w, Antitone (x w)) : ∃ k : List (IxG Lc.V N), LA.tor x = (k.map s).prod := by
  obtain ⟨k, hk⟩ := gen (fwd e x) (fwd_anti e x h)
  refine ⟨k, α.injective ?_⟩
  rw [htor, hk, map_list_prod, List.map_map]
  refine (tor_sum Lc.dbl exG k).trans ?_
  congr 2
  exact funext fun b => (hs b).symm
theorem s_pos (b : IxG Lc.V N) : ∃ (x : LA.V → Fin N → ℤ) (k : List (IxG Lc.V N)), (∀ v, Antitone (x v) ∧ 0 ≤ x v) ∧
    LA.tor x = ((b :: k).map s).prod := by
  obtain ⟨x, h1, h2⟩ := s_tor e α htor s hs b
  obtain ⟨c, hc⟩ := exists_nat_bound_of_finite fun y : LA.V × Fin N => x y.1 y.2
  obtain ⟨k, hk⟩ := s_gen e α htor s hs (fun _ _ => (c : ℤ)) fun _ _ _ _ => le_rfl
  refine ⟨x + fun _ _ => (c : ℤ), k, fun v => ⟨fun i j h => ?_, fun i => ?_⟩, ?_⟩
  · have := h1 v h
    simp only [Pi.add_apply]; omega
  · have := hc (v, i)
    simp only [Pi.add_apply, Pi.zero_apply] at this ⊢; omega
  · rw [PhiModuleTheory.IwahoriTorusMembership.tor_add, List.map_cons, List.prod_cons, hk, h2]
theorem exists_list_prod_factorisation {σ : Type} (t : σ → LA.G N) (a : σ) (ht : ∀ b, ∃ x : LA.V → Fin N → ℤ, (∀ v, Antitone (x v) ∧ 0 ≤ x v) ∧ t b = LA.tor x)
    (ha : t a = LA.tor (fun _ k => (N : ℤ) - 1 - k.val)) : ∃ ls : σ → List (IxG Lc.V N), (∀ b, t b = ((ls b).map s).prod) ∧ ls a = [.inl ()] := by
  have : ∀ b, ∃ k : List (IxG Lc.V N), t b = (k.map s).prod ∧ (b = a → k = [.inl ()]) := fun b => by
    by_cases h : b = a
    · exact ⟨[.inl ()], by rw [h, ha, s_eq e α htor s hs _ _ (fwd_t0 e)]; simp, fun _ => rfl⟩
    · obtain ⟨x, h1, h2⟩ := ht b
      obtain ⟨k, hk⟩ := s_gen e α htor s hs x fun v => (h1 v).1
      exact ⟨k, h2.trans hk, fun h' => (h h').elim⟩
  choose ls h1 h2 using this
  exact ⟨ls, h1, h2 a rfl⟩
end
end ReindexUntwist
set_option maxHeartbeats 1600000 in
open MonomialRescaling AntitoneExponentSums IndexChangeNonvanishing ReindexTwistNonvanishing ReindexUntwist in
theorem ReindexUntwist.reTw : ReindexTwistNonvanishing.ReTw := by
  intro l _ E _ ϖ N Γ σ Y _ _ U R _ 𝒳 LA Lc I P PG φ χ C D β 𝔞 M₀ a u ζ₀ fd hO hN hI hF hK hφ ht hta hχ hχ0 hGK hGΔ hGt hGι hp hM hcon hu hn
  obtain ⟨α, hα, hαK, htor, φ', hφ', -, hOut⟩ := IwahoriTowerComparison.outerAutomorphismModules_holds l (OE E) E ϖ LA hO Lc.dbl I N {v | v.2 = true}
  replace htor : ∀ x, α (LA.tor x) = Lc.dbl.tor (fwd I.pv x) := fun x => by
    rw [htor]; congr 1; funext v i; by_cases hv : v.2 = true <;> simp [fwd, hv]
  have hs : ∀ b, α (α.symm (PG.t b)) = Lc.dbl.tor (exG b) := fun b => by rw [α.apply_symm_apply, hGt]
  obtain ⟨-, hTp, -, ⟨Kp, Km, hIw, -⟩, -⟩ := locIw_holds l (OE E) E ϖ LA hO N
  have hsT : ∀ b, α.symm (PG.t b) ∈ LA.Tp N := fun b => (hTp _).2 (s_tor I.pv α htor _ hs b)
  have hι : ∀ γ, α (P.ι γ) = PG.ι γ := fun γ => funext fun v => _root_.Units.ext (Matrix.ext fun i j => by
    rw [hα, hGι]; by_cases hv : v.2 = true <;> simp [hv])
  obtain ⟨ls, hls, hla⟩ := exists_list_prod_factorisation I.pv α htor _ hs (fun b => (P.t b : LA.G N)) a ht hta
  obtain ⟨⟨ιA, KA, ΔA, leA, tA, repA, dcA, uA, cA⟩, h1, h2, h3, h4⟩ := datum_of_iwahoriFactorization Γ (LA.G N) (IxG Lc.V N) P.ι (LA.SemilocalIwahoriSubgroup N) Kp Km (LA.Tp N) (LA.IwahoriDominantMonoid N)
    (fun b => α.symm (PG.t b)) hIw hsT (fun k hk => Submonoid.mem_sup_left hk) le_sup_right
  obtain ⟨ιG, KG, ΔG, leG, tG, repG, dcG, uG, cG⟩ := PG
  dsimp only at h1 h2 h3 h4 hGK hGΔ hGt hs hsT hι hls
  subst h1 h2 h3 hGK hGΔ
  obtain ⟨C₁, m₁, -, H₁⟩ := modEx_holds l (OE E) E ϖ LA hO N
  obtain ⟨C₂, m₂, -, H₂⟩ := modEx_holds l (OE E) E ϖ Lc.dbl hO N
  obtain ⟨𝔞', hp'⟩ := H₁ (max C₁ C₂) (le_max_left _ _) β (fun _ _ => 0) fun _ _ => dvd_zero _
  obtain ⟨𝔟, hb⟩ := H₂ (max C₁ C₂) (le_max_right _ _) (dualWeightOn {v : Lc.dbl.V | v.2 = true} fun e => β (I.em e))
    (dualWeightOn {v : Lc.dbl.V | v.2 = true} fun e _ => 0) fun _ _ => by simp [dualWeightOn]
  obtain ⟨⟨M₀', hM'⟩, -⟩ := monoA_holds _ (OE E) _ _ _ _ _ 𝔞' PowerSeries.constantCoeff (completeLocalCoefficient_integers hO)
  obtain ⟨⟨M₁, hM₁⟩, -⟩ := monoA_holds _ (OE E) _ _ _ _ _ 𝔟 PowerSeries.constantCoeff (completeLocalCoefficient_integers hO)
  have hiso := hOut _ β (fun _ _ => 0) 𝔞' 𝔟 (OE E) PowerSeries.constantCoeff M₀' M₁ (completeLocalCoefficient_integers hO) hp' hb hM' hM₁
  let PA : HeckeMonoidDatum Γ (LA.G N) (IxG Lc.V N) := ⟨P.ι, LA.SemilocalIwahoriSubgroup N, LA.IwahoriDominantMonoid N, leA, tA, repA, dcA, uA, cA⟩
  let PG : HeckeMonoidDatum Γ (Lc.dbl.G N) (IxG Lc.V N) := ⟨ιG, Lc.dbl.SemilocalIwahoriSubgroup N, Lc.dbl.IwahoriDominantMonoid N, leG, tG, repG, dcG, uG, cG⟩
  have e4 : (fun b => (PA.t b : LA.G N)) = fun b => α.symm (tG b) := funext h4
  obtain ⟨⟨g, hg⟩, hFin⟩ := towerTransportAlongIso_holds (OE E) Γ _ _ Y U R 𝒳 PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (LA.G N) PA α φ' M₁ hι hαK hφ'
    fun b => Subtype.ext ((hφ' _).trans (by rw [h4, α.apply_symm_apply]))
  obtain ⟨hd, hv⟩ := DiagonalOccurrence.diag_of locIw_holds ptsId_holds hO LA N _ rfl _ _ 𝔞 hp (tA (.inl ())) (fun _ k => (N : ℤ) - 1 - k.val)
    ((h4 _).trans (s_eq I.pv α htor _ hs _ _ (fwd_t0 I.pv)).symm) fun v i j h => by
      have : i.val < j.val := h
      dsimp only; omega
  obtain ⟨ζ, h, u₀, k1, k2, k3, k4⟩ := core 𝒳 fd hO hI P PA φ χ 𝔞 M₀ a (.inl ()) u ζ₀ ls D ((hFin D).1 hF) rfl hK hIw
    (fun b => (h4 b).symm ▸ hsT b) hφ (fun δ h => hχ δ (hK ▸ h)) (by rw [e4]; exact hls) hla (hχ0 a) hd hv hM hcon hu hn
  rw [e4] at k4
  refine ⟨ζ, h, u₀, _, _, 𝔟, M₁, hb, hM₁, ?_, k2, fun t v k e => ?_, fun H1 H2 b => ?_⟩
  · obtain ⟨j, hj⟩ := k1
    obtain ⟨e⟩ := modC_holds l (OE E) E ϖ LA hO N Γ _ Y PA U R 𝒳 IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp C _ β _ _ 𝔞 𝔞' M₀ M₀'
      (𝒳.th (.inl ()) (ϖ ^ h * u₀)) j hp hp' hM hM'
    obtain ⟨g', hg'⟩ := ((coef_holds (OE E) Γ _ _ Y U R 𝒳 PA IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).2.1 M₀' (resP φ' M₁) hiso).2
    exact not_zeroAt_cone_of_quasiIso g.hom hg _ _ (not_zeroAt_cone_of_quasiIso g'.hom hg' _ _ ⟨j, fun hz => hj (zero_of e.toLinearMap e.injective _ hz)⟩)
  · rw [k3, ← listMonomial_singleton, k4 (ls t) [.inr (.inl ((v, false), k))] (by
      rw [← hls, e, s_eq I.pv α htor _ hs _ _ (fwd_ind I.pv v k)]; simp)]
  · obtain ⟨x, k, x1, x2⟩ := s_pos I.pv α htor _ hs b
    obtain ⟨t, e⟩ := H2 x x1
    have := H1 t
    rw [k3, k4 (ls t) (b :: k) (by rewrite [← hls, e]; exact x2), listMonomial_cons, map_mul] at this
    exact left_ne_zero_of_mul (right_ne_zero_of_mul this)
end Classicality

end
end
section

namespace Classicality
theorem reTw_holds : PointExistenceSteps.ReTw := ReindexUntwist.reTw
end Classicality

end
