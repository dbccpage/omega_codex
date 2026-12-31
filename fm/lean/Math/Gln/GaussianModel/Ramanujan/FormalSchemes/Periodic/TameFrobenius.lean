import Gln.GaussianModel.Ramanujan.FormalSchemes.Periodic.NearbyMultiplier
import Gln.GaussianModel.Ramanujan.FormalSchemes.Periodic.LinearMultipliers
import Gln.GaussianModel.Ramanujan.FormalSchemes.Periodic.ChangeOfCoefficients

namespace RamanujanBound.Formal.Periodic
open TensorProduct Function Filter

variable {R K : Type} [Ring R] [IsRankRing R] {p d : ℕ} [pr : Fact p.Prime] (hp : (p : R) = 0) [Field K]
include hp

theorem exists_laurent {g w a b : Laurent R d} (hg : IsScalar p g) (h : g * w = b * up p w * a) :
    ∃ (m : ℕ) (x : Laurent R d), up p w * a * x * b * up p w = g ^ m * up p w := by
  let := IsRankRing.toRankRing R
  have self := Ideal.mem_span_singleton_self w
  obtain ⟨r, near⟩ := exists_near hg pr.out.two_le h (mem_moved hg h self) ((density_moved hg.regular).trans (density_map_up p))
  obtain ⟨m, x, e⟩ := exists_inner_of_near pr.out.pos hp hg.comm fun v m => near v ((Ideal.span_singleton_le_iff_mem _).2 (mem_moved hg h self) m)
  obtain ⟨u, -, eu⟩ := near _ (up_mem_moved hg self)
  refine ⟨m + 1, x, cancel_right hg h self le_rfl self ?_⟩
  calc _ = up p w * a * x * (g * w) := by simp only [h, mul_assoc]
    _ = u * (w * x * w) := by rw [← (hg.comm _).left_comm, ← mul_assoc, ← mul_assoc, ← eu]; simp only [mul_assoc]
    _ = _ := by rw [e, ← mul_assoc, eu, ← (hg.pow m).comm _]; simp only [pow_succ, mul_assoc]

theorem tame_of_laurent {A : Type} [Ring A] [Algebra K A] {F : A → A} (ψ : Laurent R d →+* A) (inj : Injective ψ) (c : ∀ z, ψ (up p z) = F (ψ z))
    (semi : ∀ (c : K) z, F (c • z) = c ^ p • F z) (den : ∀ z, ∃ c ≠ (0 : K), ∃ g n, ψ g = c • 1 ∧ ψ n = c • z) : Tame F := fun w a b h => by
  choose γ ne g n eg en using den
  have one : F 1 = 1 := by simpa using (c 1).symm
  obtain ⟨δ, e⟩ : ∃ δ, δ = γ w ^ (p - 1) * γ a * γ b := ⟨_, rfl⟩
  have δ0 : δ ≠ 0 := by simp [e, ne]
  obtain ⟨G, eG⟩ : ∃ G, ψ G = δ • 1 := ⟨g w ^ (p - 1) * g a * g b, by simp only [e, map_mul, map_pow, eg, ← Algebra.algebraMap_eq_smul_one]⟩
  obtain ⟨m, x, k⟩ := exists_laurent hp (g := G) (w := n w) (a := n a) (b := n b)
    ⟨fun f => inj (by simp [eG]), fun f z => inj (by simpa [eG, δ0] using congrArg ψ z), inj (by simp [c, eG, semi, one, smul_pow])⟩
    (inj (by
      simp only [map_mul, c, en, eG, semi, smul_mul_smul_comm, ← h, one_mul, e, ← pow_sub_one_mul pr.out.ne_zero]; congr 1; ring))
  have k := congrArg ψ k
  simp only [map_mul, map_pow, c, en, eG, semi, smul_pow, one_pow, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul] at k
  rw [← inv_smul_eq_iff₀ (by simp [ne, δ0]), smul_smul] at k
  exact ⟨(_ : K) • ψ x, .trans (by rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc]) k⟩

variable [CharP K p]

omit hp [CharP K p] in
theorem linearIndependent_laurent {F : Type} [Field F] [Algebra F K] {x : Fin d → K} (h : AlgebraicIndependent F x) :
    LinearIndependent F fun α : Grid d => ∏ i, x i ^ α i := by
  refine linearIndependent_iff_finset_linearIndependent.2 fun s => ?_
  obtain ⟨β, l⟩ := s.bddBelow
  have l (α : s) (i) : 0 ≤ α.1 i - β i := sub_nonneg.2 (l α.2 i)
  refine .of_comp (LinearMap.mulRight F (∏ i, x i ^ β i)⁻¹) ?_
  convert ((MvPolynomial.basisMonomials (Fin d) F).linearIndependent.map' (MvPolynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.2 h)).comp
    (fun α : s => Finsupp.equivFunOnFinite.symm fun i => (α.1 i - β i).toNat) fun α γ e => ?_ using 1
  · ext α
    simp [MvPolynomial.aeval_monomial, ← zpow_natCast, Int.toNat_of_nonneg (l α _), zpow_sub₀ (h.ne_zero _), ← div_eq_mul_inv, Finsupp.prod_fintype]
  · ext i
    have : (α.1 i - β i).toNat = (γ.1 i - β i).toNat := DFunLike.congr_fun e i
    have := And.intro (l α i) (l γ i)
    omega

open MvPolynomial in
theorem tame_of_rational [Algebra (ZMod p) K] {x : Fin d → K} (h : AlgebraicIndependent (ZMod p) x)
    (gen : ∀ f, ∃ n c : MvPolynomial (Fin d) (ZMod p), f = aeval x n / aeval x c) : Tame (frob p R K) := by
  obtain ⟨ψ, e⟩ : ∃ ψ : Laurent R d →+* R ⊗[ℤ] K, ∀ α r, ψ (.single α r) = r ⊗ₜ ∏ i, x i ^ α i :=
    ⟨AddMonoidAlgebra.liftNCRingHom Algebra.TensorProduct.includeLeftRingHom ((scalar R).toMonoidHom.comp
      ⟨⟨fun α => ∏ i, x i ^ α.toAdd i, by simp⟩, by simp [zpow_add₀ (h.ne_zero _), Finset.prod_mul_distrib]⟩) fun _ _ => commute_scalar _ _,
      by simp [scalar_apply]⟩
  let φ := (aeval (R := ZMod p) x).toRingHom
  have ran (n) : lift R φ n ∈ ψ.range := by
    induction n with
    | add _ _ a b => rw [map_add]; exact add_mem a b
    | tmul r f => induction f using MvPolynomial.induction_on with
      | C c =>
        obtain ⟨c, rfl⟩ := ZMod.intCast_surjective c
        exact ⟨.single 0 (c • r), by rw [e, smul_tmul]; simp⟩
      | add _ _ a b => rw [tmul_add, map_add]; exact add_mem a b
      | mul_X f i a => obtain ⟨z, a⟩ := a; exact ⟨z * .single (Pi.single i 1) 1, by simp [a, e, φ, Pi.single_apply]⟩
  let := (scalar R (O := K)).toAlgebra' fun c z => (commute_scalar c z).symm
  refine tame_of_laurent (K := K) hp ψ (fun z z' k => ?_) (fun z => ?_) (fun c z => map_mul (frob p R K) _ z) fun z => ?_
  · ext α
    have li := linearIndependent_laurent h
    obtain ⟨l, hl⟩ := LinearMap.exists_extend ((Module.Basis.span li).coord α)
    have hl (β : Grid d) : l (∏ i, x i ^ β i) = Finsupp.single β 1 α := by simpa using LinearMap.congr_fun hl (Module.Basis.span li β)
    let ι : ZMod p →+* R := ZMod.castHom (ringChar.dvd hp) R
    have (z : Laurent R d) : LinearMap.mul' ℤ R ((ι.toAddMonoidHom.comp l.toAddMonoidHom).toIntLinearMap.lTensor R (ψ z)) = z.coeff α := by
      induction z using AddMonoidAlgebra.induction_linear with
      | add _ _ a b => simp only [map_add, a, b]; rfl
      | _ => simp [e, hl, Finsupp.single_apply]
    rw [← this, k, this]
  · induction z using AddMonoidAlgebra.induction_linear with
    | add _ _ a b => simp only [map_add, a, b]
    | _ => simp [e, zpow_mul', Finset.prod_pow]
  · obtain ⟨c, n, ne, k⟩ := exists_denominator φ (fun f => by
      obtain ⟨n, c, rfl⟩ := gen f
      by_cases z : aeval x c = 0
      exacts [⟨1, 0, by simp [z]⟩, ⟨c, n, z, mul_div_cancel₀ _ z⟩]) z
    obtain ⟨⟨g, a⟩, n, b⟩ := And.intro (ran (scalar R c)) (ran n)
    exact ⟨φ c, ne, g, n, a.trans (mul_one _).symm, b.trans k⟩

open IntermediateField

theorem tame_of_finite [Algebra (ZMod p) K] [Algebra.EssFiniteType (ZMod p) K] : Tame (frob p R K) := by
  obtain ⟨s, b, sep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField (ZMod p) K
  obtain ⟨d, x, h, e⟩ : ∃ (d : ℕ) (x : Fin d → K), AlgebraicIndependent (ZMod p) x ∧ (s : Set K) = .range x :=
    ⟨_, _, b.1.comp _ s.equivFin.symm.injective, by simp⟩
  rw [e] at sep
  let F := adjoin (ZMod p) (.range x)
  have : Algebra.EssFiniteType F K := .of_comp (ZMod p) F K
  have : FiniteDimensional F K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  refine tame_of_separable F K (fun S _ _ hp => tame_of_rational hp (x := fun i => ⟨x i, subset_adjoin _ _ ⟨i, rfl⟩⟩) (.of_comp F.val h) fun f => ?_) hp
  obtain ⟨n, c, e⟩ := (mem_adjoin_range_iff _ x f).1 f.2
  exact ⟨n, c, F.val.injective (show F.val _ = F.val _ by rwa [map_div₀, MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply])⟩

variable (K) in
theorem tame : Tame (frob p R K) := fun w a b h => by
  classical
  let := ZMod.algebra K p
  have k (z : R ⊗[ℤ] K) : ∃ s : Finset K, ∀ (F : Type) [Field F] (φ : F →+* K), (∀ f ∈ s, f ∈ φ.range) → z ∈ (lift R φ).range := by
    induction z with
    | tmul r f => exact ⟨{f}, fun F _ φ m => let ⟨g, e⟩ := m f (by simp); ⟨r ⊗ₜ g, by simp [e]⟩⟩
    | add _ _ a b =>
      obtain ⟨⟨s, a⟩, t, b⟩ := And.intro a b
      exact ⟨s ∪ t, fun F _ φ m => add_mem (a F φ (by grind)) (b F φ (by grind))⟩
  choose s k using k
  obtain ⟨F, _, _, φ, t, m⟩ : ∃ (F : Type) (_ : Field F) (_ : CharP F p) (φ : F →+* K), Tame (frob p R F) ∧ ∀ f ∈ s w ∪ s a ∪ s b, f ∈ φ.range := by
    let F := adjoin (ZMod p) (↑(s w ∪ s a ∪ s b) : Set K)
    have : Algebra.EssFiniteType (ZMod p) F := essFiniteType_iff.2 (fg_adjoin_finset _)
    exact ⟨F, _, inferInstance, F.val, tame_of_finite hp, fun f m => ⟨⟨f, subset_adjoin _ _ m⟩, rfl⟩⟩
  obtain ⟨⟨w, rfl⟩, ⟨a, rfl⟩, b, rfl⟩ := And.intro (k w F φ (by grind)) (And.intro (k a F φ (by grind)) (k b F φ (by grind)))
  obtain ⟨x, e⟩ := t w a b (lift_injective R p φ.injective (by simpa only [map_mul, lift_frob] using h))
  exact ⟨lift R φ x, by simpa only [map_mul, lift_frob] using congrArg (lift R φ) e⟩

end RamanujanBound.Formal.Periodic
