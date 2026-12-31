import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.Polarisation
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.IsogenyPullback
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.PolarisationRoot
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.GoodReduction
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.Defs
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyCriterion
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.DiscreteValuationCompletion
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BirigidifiedClasses
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
section
open CategoryTheory AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS ClCalc RatModInt)
open AbS
namespace LevelGroupActionPolarization
open _root_.UnitaryShimuraModels.LevelGroupActionPolarization
export _root_.UnitaryShimuraModels.LevelGroupActionPolarization (PolPull)

theorem sim_calc {k : Type} [Field k] [NumberField k] (D : Dat k) (δ : D.G) (c : ℚ) (u : RatModInt ≃+ RatModInt)
    (hu : ∀ y y', D.ψ (δ • y) (δ • y') = u (D.ψ (c • y) y')) (hc : 0 < c) (n r : ℕ) (y y' : D.V) :
    D.ψ ((1 * r) • ((c.den * n) • δ • y)) ((c.den * n) • δ • y') =
      u (D.ψ ((c.num.toNat * c.den * n ^ 2 * r) • y) y') := by
  rw [one_mul, smul_smul, ← g_nsmul, ← g_nsmul, hu, psi_move]
  congr 2
  have hnum : 0 ≤ c.num := (Rat.num_pos.2 hc).le
  have hS : ((c.num.toNat : ℕ) : ℚ) = (c.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hnum
  have hcq : c * (c.den : ℚ) = c.num := Rat.mul_den_eq_num c
  simp only [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 2
  push_cast
  rw [hS]
  linear_combination ((c.den : ℚ) * (n : ℚ) ^ 2 * (r : ℚ)) * hcq

end LevelGroupActionPolarization
end SG

end
end
section
open CategoryTheory AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS ClCalc RatModInt spm)
open AbS
namespace LevelGroupActionPolarization
open _root_.UnitaryShimuraModels.LevelGroupActionPolarization
export _root_.UnitaryShimuraModels.LevelGroupActionPolarization (PolPull app_id app_nsmul)

theorem pol_of (hCl : ClCalc) (h1 : PolPull) (h2 : PolRoot) : Pol := by
  intro k _ _ D Ω _ _ _ s p δ m X' i' φ ψ n η' hm hn hOL hψφ hφψ hlin hker hsur hrel
  obtain ⟨c, u, hc, hu⟩ := D.G_sim δ
  have hqpos : 0 < c.den := c.den_pos
  have hnum : 0 < c.num := Rat.num_pos.2 hc
  have hKpos : 0 < m * c.den := Nat.mul_pos hm hqpos
  have hn'pos : 0 < m * c.den * n := Nat.mul_pos hKpos hn
  have e1 : Hom.comp ((m * c.den) • ψ) φ = (m * c.den * n) • Hom.id p.X := by
    rw [comp_nsmul_left, hψφ, smul_smul]
  have e2 : Hom.comp φ ((m * c.den) • ψ) = (m * c.den * n) • Hom.id X' := by
    rw [comp_nsmul_right, hφψ, smul_smul]
  obtain ⟨hRos, hPos, hSame1, hpair⟩ :=
    h1 Ω D.g p.X X' D.O p.i i' φ ((m * c.den) • ψ) (m * c.den * n) p.L hn'pos hOL e1 e2 p.inv p.ros p.pos
  have hψη : ∀ y, Hom.app ((m * c.den) • ψ) (spm (algebraMap Ω Ω)) (η' y) =
      p.μ.η ((c.den * n) • δ • y) := by
    intro y
    have hy : η' y = η' (m • ((m : ℚ)⁻¹ • y)) := by rw [nsmul_inv D m hm]
    rw [hy, ← hrel, ← Hom.comp_app, e1, app_nsmul, app_id, ← map_nsmul, g_rat]
    congr 1
    rw [show m * c.den * n = c.den * n * m by ring, ← smul_smul, nsmul_inv D m hm]
  have tors : ∀ (r : ℕ) y, r • y ∈ D.Λ → r • η' y = 0 := fun r y hy => by
    rw [← map_nsmul, (hker _).2 hy]
  have memΛ : ∀ (r : ℕ) y, r • y ∈ D.Λ → r • ((c.den * n) • δ • y) ∈ D.Λ := fun r y hy => by
    rw [← p.μ.ker, map_nsmul, ← hψη, ← map_nsmul, tors r y hy, map_zero]
  obtain ⟨ζ, hζ, hw⟩ := p.μ.weil
  let ζ' : Multiplicative RatModInt →* Ωˣ := ζ.comp (AddEquiv.toMultiplicative u).toMonoidHom
  have hζ' : Function.Injective ζ' := hζ.comp (AddEquiv.toMultiplicative u).injective
  have hSpos : 0 < c.num.toNat * c.den * n ^ 2 :=
    Nat.mul_pos (Nat.mul_pos (Int.lt_toNat.2 hnum) hqpos) (pow_pos hn 2)
  have hwN : ∀ (r : ℕ) (y y' : D.V), 0 < r → r • y ∈ D.Λ → r • y' ∈ D.Λ →
      RiemannForm.IsLevelPairingValue X'.f X'.L (pb (Hom.m ((m * c.den) • ψ)) p.L) r (η' y) (η' y')
        (ζ' (Multiplicative.ofAdd (D.ψ ((c.num.toNat * c.den * n ^ 2 * r) • y) y')) : Ωˣ) := by
    intro r y y' hr hy hy'
    apply hpair r _ _ _ hr (tors r y hy) (tors r y' hy')
    rw [hψη, hψη]
    have hv : (ζ' (Multiplicative.ofAdd (D.ψ ((c.num.toNat * c.den * n ^ 2 * r) • y) y')) : Ωˣ) =
        ζ (Multiplicative.ofAdd (D.ψ ((1 * r) • ((c.den * n) • δ • y)) ((c.den * n) • δ • y'))) := by
      rw [sim_calc D δ c u hu hc n r y y']; rfl
    rw [hv]
    exact hw r _ _ hr (memΛ r y hy) (memΛ r y' hy')
  obtain ⟨L', hinv', hK1, hnrm, hros', hpos', hsame2, ζ'', hζ'', hw''⟩ :=
    h2 k D Ω X' i' _ η' _ ζ' hSpos (Cl.invertible_pullback _ p.inv) hRos hPos hlin hker hsur hζ' hwN
  refine ⟨L', (m * c.den * n) ^ 2, c.num.toNat * c.den * n ^ 2, hinv', hK1, hnrm, hros', hpos',
    pow_pos hn'pos 2, hSpos, ?_, ζ'', hζ'', hw''⟩
  exact (hCl Ω D.g D.g p.X p.X).1.trans (x := ⟨_, Cl.invertible_tensorPower (Cl.invertible_pullback _ hinv') _⟩)
    (y := ⟨_, Cl.invertible_pullback _ (Cl.invertible_pullback _ p.inv)⟩) (z := ⟨_, Cl.invertible_tensorPower p.inv _⟩) (hsame2 D.g p.X φ) hSame1

end LevelGroupActionPolarization
end SG

end
end
section
open CategoryTheory AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS Inv RatModInt)
open AbS
namespace LevelGroupActionPolarization
open _root_.UnitaryShimuraModels.LevelGroupActionPolarization

def WeilPairingKernelEqTorsion : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  [CharZero Ω] (X : AbS Ω D.g) (M : X.A.Modules) (η : D.V →+ X.P Ω) (t : ℕ) (ζ : Multiplicative RatModInt →* Ωˣ),
  0 < t → Inv M → (∀ y, η y = 0 ↔ y ∈ D.Λ) → (∀ (x : X.P Ω) (N : ℕ), 0 < N → N • x = 0 → ∃ y, η y = x) →
  Function.Injective ζ →
  (∀ (r : ℕ) (y y' : D.V), 0 < r → r • y ∈ D.Λ → r • y' ∈ D.Λ →
    RiemannForm.IsLevelPairingValue X.f X.L M r (η y) (η y') (ζ (Multiplicative.ofAdd (D.ψ ((t * r) • y) y')) : Ωˣ)) →
  ∀ x : X.P Ω, MemPolarisationKernel X M x ↔ t • x = 0




end LevelGroupActionPolarization
end SG

end
end
section
open CategoryTheory AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS ClCalc Root Ros RosatiCalculus tp)
open AbS
namespace LevelGroupActionPolarization
open _root_.UnitaryShimuraModels.LevelGroupActionPolarization
export _root_.UnitaryShimuraModels.LevelGroupActionPolarization (PairCl PairDesc PullbackTensorPower)

theorem polRoot_of (hCl : ClCalc) (hRoot : Root) (hRos : RosatiCalculus) (hK : WeilPairingKernelEqTorsion) (hPC : PairCl)
    (hPD : PairDesc) (hPT : PullbackTensorPower) : PolRoot := by
  intro k _ _ D Ω _ _ _ X i N η s ζ hs hN hRosN hPosN hlin hker hsur hζ hw
  have hC := hCl Ω D.g D.g X X
  have hKN := hK k D Ω X N η s ζ hs hN hker hsur hζ hw
  obtain ⟨M₀, hM₀, hNM₀⟩ := (hRoot Ω D.g X).1 N s hN hs (fun x hx => (hKN x).2 hx)
  have hRC := hRos Ω D.g X D.O i
  have hRosM₀ : Ros X i M₀ := (hRC.2.1 M₀ s hM₀ hs).1 (hRC.1 N _ hN (Cl.invertible_tensorPower hM₀ s) hNM₀ hRosN)
  obtain ⟨M', hM', hM₀M', hnrm⟩ :=
    (hRC.2.2.2.2 (D.a : D.O) D.t₀ D.a.2 D.odd D.a_tr).2.2 M₀ hM₀ hRosM₀
  have hRosM' := hRC.1 M₀ M' hM₀ hM' hM₀M' hRosM₀
  have hNM' : SameCl X N (tp M' s) := hC.1.trans (x := ⟨N, hN⟩) (y := ⟨_, Cl.invertible_tensorPower hM₀ s⟩)
    (z := ⟨_, Cl.invertible_tensorPower hM' s⟩) hNM₀ ((hC.2.2.2.1 M₀ M' s hM₀ hM' hs).2 hM₀M')
  have hw' : ∀ (r : ℕ) (y y' : D.V), 0 < r → r • y ∈ D.Λ → r • y' ∈ D.Λ →
      RiemannForm.IsLevelPairingValue X.f X.L M' r (η y) (η y')
        (ζ (Multiplicative.ofAdd (D.ψ ((1 * r) • y) y')) : Ωˣ) := by
    intro r y y' hr hy hy'
    have e1 : s • η ((s : ℚ)⁻¹ • y) = η y := by rw [← map_nsmul, nsmul_inv D s hs]
    have e2 : s • η ((s : ℚ)⁻¹ • y') = η y' := by rw [← map_nsmul, nsmul_inv D s hs]
    have m1 : (r * s) • ((s : ℚ)⁻¹ • y) ∈ D.Λ := by rw [← smul_smul, nsmul_inv D s hs]; exact hy
    have m2 : (r * s) • ((s : ℚ)⁻¹ • y') ∈ D.Λ := by rw [← smul_smul, nsmul_inv D s hs]; exact hy'
    have hv : D.ψ ((s * (r * s)) • ((s : ℚ)⁻¹ • y)) ((s : ℚ)⁻¹ • y') = D.ψ ((1 * r) • y) y' := by
      rw [show s * (r * s) = s * r * s by ring, ← smul_smul (s * r) s, nsmul_inv D s hs, ← smul_smul,
        ← psi_move, nsmul_inv D s hs, one_mul]
    rw [← e1, ← e2, ← hv]
    exact hPD Ω D.g X M' r s _ _ _ hM' hr hs (by rw [← map_nsmul, (hker _).2 m1])
      (by rw [← map_nsmul, (hker _).2 m2]) (hPC Ω D.g X N (tp M' s) (r * s) _ _ _ hN (Cl.invertible_tensorPower hM' s) hNM' (Nat.mul_pos hr hs)
        (by rw [← map_nsmul, (hker _).2 m1]) (by rw [← map_nsmul, (hker _).2 m2])
        (hw _ _ _ (Nat.mul_pos hr hs) m1 m2))
  have hKEq1 := (hRoot Ω D.g X).2.1 M' 1 hM' one_pos (hK k D Ω X M' η 1 ζ one_pos hM' hker hsur hζ hw')
  have hKEqN := (hRoot Ω D.g X).2.1 N s hN hs hKN
  have hPos' := ((hRoot Ω D.g X).2.2 N M' s s hN hM' hs hs hKEqN hNM').1 hPosN
  refine ⟨M', hM', hKEq1, hnrm, hRosM', hPos', fun g' Y φ => ?_, ζ, hζ, hw'⟩
  have hY := hCl Ω g' g' Y Y
  have h6 : SameCl Y (pb (Hom.m φ) (tp M' s)) (pb (Hom.m φ) N) :=
    (hCl Ω g' D.g Y X).2.2.2.2.2.1 φ _ _ (Cl.invertible_tensorPower hM' s) hN
      (hC.1.symm (x := ⟨N, hN⟩) (y := ⟨_, Cl.invertible_tensorPower hM' s⟩) hNM')
  obtain ⟨e⟩ := hPT _ _ (Hom.m φ) M' s hM'
  have h7 : SameCl Y (tp (pb (Hom.m φ) M') s) (pb (Hom.m φ) (tp M' s)) :=
    hY.2.1 _ _ (Cl.invertible_tensorPower (Cl.invertible_pullback _ hM') s) (Cl.invertible_pullback _ (Cl.invertible_tensorPower hM' s)) (Cl.locIso_of_iso Y.f ⟨e.symm⟩)
  exact hY.1.trans (x := ⟨_, Cl.invertible_tensorPower (Cl.invertible_pullback _ hM') s⟩) (y := ⟨_, Cl.invertible_pullback _ (Cl.invertible_tensorPower hM' s)⟩)
    (z := ⟨_, Cl.invertible_pullback _ hN⟩) h7 h6

end LevelGroupActionPolarization
end SG

end
end
section
open CategoryTheory AlgebraicGeometry GoodReductionJacobian NumberField
open RelativeGroupLaw.AlgPoints (toPoint ofPoint)
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS Inv RatModInt)
open AbS
namespace LevelGroupActionPolarization
open _root_.UnitaryShimuraModels.LevelGroupActionPolarization

theorem torsion_weilPairing_mem_kernel_iff_smul_mem_lattice {k : Type} [Field k] [NumberField k] (D : Dat k) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    [CharZero Ω] (X : AbS Ω D.g) (M : X.A.Modules) (η : D.V →+ X.P Ω) (t : ℕ) (ζ : Multiplicative RatModInt →* Ωˣ)
    (ht : 0 < t) (hM : Inv M) (hker : ∀ y, η y = 0 ↔ y ∈ D.Λ)
    (hsur : ∀ (x : X.P Ω) (N : ℕ), 0 < N → N • x = 0 → ∃ y, η y = x) (hζ : Function.Injective ζ)
    (hw : ∀ (r : ℕ) (y y' : D.V), 0 < r → r • y ∈ D.Λ → r • y' ∈ D.Λ →
      RiemannForm.IsLevelPairingValue X.f X.L M r (η y) (η y') (ζ (Multiplicative.ofAdd (D.ψ ((t * r) • y) y')) : Ωˣ))
    (n : ℕ) (y : D.V) (hn : 0 < n) (hny : n • y ∈ D.Λ) : MemPolarisationKernel X M (η y) ↔ t • y ∈ D.Λ := by
  have htr : ∀ (n : ℕ) (z : X.P Ω), n • z = 0 → n • (ofPoint z : X.L.AlgPoints X.comm Ω) = 0 :=
    fun n z hz => RelativeGroupLaw.AlgPoints.toPoint_injective (by
      rw [RelativeGroupLaw.AlgPoints.toPoint_nsmul]; exact hz)
  have hζ1 : ∀ a : RatModInt, (ζ (Multiplicative.ofAdd a) : Ω) = 1 → a = 0 := fun a h => by
    have h1 : ζ (Multiplicative.ofAdd a) = 1 := Units.ext h
    have h2 := hζ (h1.trans (map_one ζ).symm)
    exact Multiplicative.ofAdd.injective (h2.trans ofAdd_zero.symm)
  have hN : 0 < t * n := Nat.mul_pos ht hn
  have hN' : ((t * n : ℕ) : Ω) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hNy : (t * n) • y ∈ D.Λ := by rw [← smul_smul]; exact nsmul_mem hny t
  have hxN : (t * n) • (ofPoint (η y) : X.L.AlgPoints X.comm Ω) = 0 :=
    htr _ _ (by rw [← map_nsmul, (hker _).2 hNy])
  have key := RiemannForm.forall_isLevelPairingValue_one_iff_nonempty_pullback_translation_iso Ω X.f X.L X.comm
    X.bundle M hM D.g X.dim (t * n) hN' _ hxN
  have mk := Polarisation.memKernel_iff_nonempty_pullback_translation_iso_of_isAlgClosed Ω X.f X.L X.comm M hM
    (ofPoint (η y))
  refine mk.trans (key.symm.trans ⟨fun h => (D.perf (t • y)).2 fun z hz => ?_, fun hty P hP => ?_⟩)
  · have hy' : (t * n) • (((t * n : ℕ) : ℚ)⁻¹ • z) = z := nsmul_inv D _ hN z
    have hP : (t * n) • (ofPoint (η (((t * n : ℕ) : ℚ)⁻¹ • z)) : X.L.AlgPoints X.comm Ω) = 0 :=
      htr _ _ (by rw [← map_nsmul, hy', (hker _).2 hz])
    have h1 := h _ hP
    have h2 := hw (t * n) y _ hN hNy (by rw [hy']; exact hz)
    have h3 := RiemannForm.mul_eq_one_of_isLevelPairingValue_of_isLevelPairingValue_swap Ω X.f X.L X.comm X.bundle
      M hM (t * n) hN' _ _ hxN hP _ _ h2 h1
    rw [mul_one] at h3
    have h4 := hζ1 _ h3
    rw [← hy', psi_move, smul_smul, mul_comm]
    exact h4
  · have hPt : (t * n) • (show X.P Ω from toPoint P) = 0 := by
      have := congrArg toPoint hP
      rw [RelativeGroupLaw.AlgPoints.toPoint_nsmul] at this
      exact this
    obtain ⟨y', hy'⟩ := hsur (show X.P Ω from toPoint P) (t * n) hN hPt
    have hNy' : (t * n) • y' ∈ D.Λ := (hker _).1 (by rw [map_nsmul, hy']; exact hPt)
    have h2 := hw (t * n) y' y hN hNy' hNy
    have hv : D.ψ ((t * (t * n)) • y') y = 0 := by
      rw [← smul_smul, ← psi_move]; exact (D.perf _).1 hNy' _ hty
    rw [hv, ofAdd_zero, map_one, Units.val_one] at h2
    have hP' : P = ofPoint (η y') := by rw [hy']; rfl
    rw [hP']; exact h2

end LevelGroupActionPolarization
end SG

end
end
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
section
open CategoryTheory AlgebraicGeometry GoodReductionJacobian NumberField
open RelativeGroupLaw.AlgPoints (toPoint ofPoint)
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS)
open AbS
namespace LevelGroupActionPolarization
open _root_.UnitaryShimuraModels.LevelGroupActionPolarization

theorem weilPairingKernelEqTorsion_holds : WeilPairingKernelEqTorsion := by
  intro k _ _ D Ω _ _ _ X M η t ζ ht hM hker hsur hζ hw x
  have hT := torsion_weilPairing_mem_kernel_iff_smul_mem_lattice D X M η t ζ ht hM hker hsur hζ hw
  have mk := fun z : X.P Ω =>
    Polarisation.memKernel_iff_nonempty_pullback_translation_iso_of_isAlgClosed Ω X.f X.L X.comm M hM (ofPoint z)
  have hfin := RiemannForm.finite_setOf_nonempty_pullback_translation_iso_of_finite_torsion Ω X.f X.L X.comm
    X.bundle M hM D.g X.dim 2 (by norm_num) (((RosatiCalculusLemmas.fin_tors (X := X) t ht).image ofPoint).subset ?_)
  swap
  · rintro Q ⟨⟨m, hm⟩, hQ⟩
    have hz : (2 ^ m) • (show X.P Ω from toPoint Q) = 0 := by
      have := congrArg toPoint hm
      rw [RelativeGroupLaw.AlgPoints.toPoint_nsmul] at this
      exact this
    obtain ⟨y, hy⟩ := hsur _ (2 ^ m) (by positivity) hz
    have h2y : (2 ^ m) • y ∈ D.Λ := (hker _).1 (by rw [map_nsmul, hy]; exact hz)
    have hK : MemPolarisationKernel X M (η y) := (mk (η y)).2 (by rw [hy]; exact hQ)
    have hty := (hT _ y (by positivity) h2y).1 hK
    refine ⟨toPoint Q, ?_, rfl⟩
    show t • (show X.P Ω from toPoint Q) = 0
    rw [← hy, ← map_nsmul, (hker _).2 hty]
  constructor
  · intro hx
    have hall : ∀ m : ℕ, ofPoint (m • x) ∈ {Q : X.L.AlgPoints X.comm Ω |
        Nonempty ((Scheme.Modules.pullback (RiemannForm.translation X.f X.L (toPoint Q))).obj M ≅ M)} :=
      fun m => (mk (m • x)).1 ((Cl.inK_iff_pairing_eq_zero hM (m • x)).2 fun T ψ y => by
        rw [map_nsmul, Cl.bil_nsmul_right, (Cl.inK_iff_pairing_eq_zero hM x).1 hx T ψ y, smul_zero])
    obtain ⟨a, b, hab, heq⟩ := hfin.exists_lt_map_eq_of_forall_mem hall
    have heq' : a • x = b • x := RelativeGroupLaw.AlgPoints.ofPoint_injective heq
    have h0 : (b - a) • x = 0 := by
      have h1 : (b - a) • x + a • x = a • x := by rw [← add_nsmul, Nat.sub_add_cancel hab.le, heq']
      simpa using h1
    obtain ⟨y, rfl⟩ := hsur x (b - a) (by omega) h0
    have hy : (b - a) • y ∈ D.Λ := (hker _).1 (by rw [map_nsmul]; exact h0)
    rw [← map_nsmul, (hker _).2 ((hT _ y (by omega) hy).1 hx)]
  · intro htx
    obtain ⟨y, rfl⟩ := hsur x t ht htx
    have hty : t • y ∈ D.Λ := (hker _).1 (by rw [map_nsmul]; exact htx)
    exact (hT t y ht hty).2 hty

end LevelGroupActionPolarization
end SG

end
end
section
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbelianSchemeBaseChangeExists ClCalc clCalc_of_bcEx root_holds₃ rosatiCalculus_of_clCalc)

theorem Act_of (bc : AbelianSchemeBaseChangeExists) (hQ : LevelGroupActionPolarization.Quot) (hR : LevelGroupActionPolarization.RosatiPullbackIsogeny) (hPo : LevelGroupActionPolarization.PullPos)
    (hPa : LevelGroupActionPolarization.PullPair) : SG.Act :=
  Act_of_quot_pol hQ (LevelGroupActionPolarization.pol_of (clCalc_of_bcEx bc) (LevelGroupActionPolarization.polPull_of (clCalc_of_bcEx bc) hR hPo hPa)
    (LevelGroupActionPolarization.polRoot_of (clCalc_of_bcEx bc) root_holds₃ (rosatiCalculus_of_clCalc (clCalc_of_bcEx bc)) LevelGroupActionPolarization.weilPairingKernelEqTorsion_holds LevelGroupActionPolarization.pairCl_holds
      LevelGroupActionPolarization.pairDesc_holds LevelGroupActionPolarization.pullbackTensorPower_holds))

end SG

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS bcEx_holds)
open AbS
namespace LevelGroupActionPolarization
open _root_.UnitaryShimuraModels.LevelGroupActionPolarization
export _root_.UnitaryShimuraModels.LevelGroupActionPolarization (Quot)
variable {R : Type} [CommRing R] {g g' g'' : ℕ} {X : AbS R g} {Y : AbS R g'} {Z : AbS R g''}



end LevelGroupActionPolarization

theorem action_holds : Act :=
  Act_of bcEx_holds LevelGroupActionPolarization.quot_holds LevelGroupActionPolarization.rosatiPullbackIsogeny_holds LevelGroupActionPolarization.pullPos_holds LevelGroupActionPolarization.pullPair_holds

end SG

end
end
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace IwahoriModel
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace AbelianVarietyQuotientPoints

theorem alg_of {κ A : Type} [CommRing κ] [CommRing A] (q : Sp A ⟶ Sp κ) :
    ∃ _ : Algebra κ A, spm (algebraMap κ A) = q :=
  ⟨(Spec.preimage q).hom.toAlgebra, Spec.map_preimage q⟩

theorem hom_of_over {κ 𝒯 T : Type} [CommRing κ] [CommRing 𝒯] [Algebra κ 𝒯] [CommRing T] [Algebra κ T]
    (e : Sp T ⟶ Sp 𝒯) (h : e ≫ spm (algebraMap κ 𝒯) = spm (algebraMap κ T)) :
    ∃ u : 𝒯 →ₐ[κ] T, spm u.toRingHom = e := by
  have hρ : Spec.map (Spec.preimage e) = e := Spec.map_preimage e
  have h2 : CommRingCat.ofHom (algebraMap κ 𝒯) ≫ Spec.preimage e = CommRingCat.ofHom (algebraMap κ T) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hρ]
    exact h
  refine ⟨{ (Spec.preimage e).hom with commutes' := fun r => ?_ }, hρ⟩
  exact congrArg (fun f => f.hom r) h2

theorem aff_ext {Z E : SmallScheme₄} (a b : Z ⟶ E)
    (h : ∀ (A : Type) [CommRing A] (ψ : Sp A ⟶ Z), ψ ≫ a = ψ ≫ b) : a = b := by
  refine Scheme.Cover.hom_ext Z.affineCover a b fun i => ?_
  have : IsAffine (Z.affineCover.X i) := by dsimp [Scheme.affineCover]; infer_instance
  have h1 := h Γ(Z.affineCover.X i, ⊤) ((Z.affineCover.X i).isoSpec.inv ≫ Z.affineCover.f i)
  rw [Category.assoc, Category.assoc] at h1
  exact (cancel_epi _).1 h1

theorem aff_lift {E Y T : SmallScheme₄} (ι : E ⟶ Y) [Mono ι] (x : T ⟶ Y)
    (h : ∀ (A : Type) [CommRing A] (ψ : Sp A ⟶ T), ∃ e : Sp A ⟶ E, e ≫ ι = ψ ≫ x) :
    ∃ e : T ⟶ E, e ≫ ι = x := by
  have hi : ∀ i, ∃ e : T.affineCover.X i ⟶ E, e ≫ ι = T.affineCover.f i ≫ x := fun i => by
    have : IsAffine (T.affineCover.X i) := by dsimp [Scheme.affineCover]; infer_instance
    obtain ⟨e, he⟩ := h Γ(T.affineCover.X i, ⊤) ((T.affineCover.X i).isoSpec.inv ≫ T.affineCover.f i)
    refine ⟨(T.affineCover.X i).isoSpec.hom ≫ e, (Category.assoc _ _ _).trans
      ((congrArg (fun m => (T.affineCover.X i).isoSpec.hom ≫ m) he).trans ?_)⟩
    simp only [Category.assoc]
    exact Iso.hom_inv_id_assoc (T.affineCover.X i).isoSpec _
  choose e he using hi
  have hc : ∀ i j, pullback.fst (T.affineCover.f i) (T.affineCover.f j) ≫ e i =
      pullback.snd (T.affineCover.f i) (T.affineCover.f j) ≫ e j := fun i j => by
    rw [← cancel_mono ι, Category.assoc, Category.assoc, he, he, ← Category.assoc, ← Category.assoc,
      pullback.condition]
  refine ⟨Scheme.Cover.glueMorphisms T.affineCover e hc, ?_⟩
  refine Scheme.Cover.hom_ext T.affineCover _ _ fun i => ?_
  rw [← Category.assoc, Scheme.Cover.ι_glueMorphisms, he]

variable {κ : Type} [Field κ] {g : ℕ} {X : AbS κ g} {𝒯 : Type} [CommRing 𝒯] [Algebra κ 𝒯]

theorem mono_pt (x₀ : X.P 𝒯) (hu : ∀ (T : Type) [CommRing T] [Algebra κ T] (h h' : 𝒯 →ₐ[κ] T),
    P.map X h x₀ = P.map X h' x₀ → h = h') : Mono x₀.1 := by
  refine ⟨fun {Z} a b hab => aff_ext a b fun A _ ψ => ?_⟩
  have e1 : (ψ ≫ a) ≫ x₀.1 = (ψ ≫ b) ≫ x₀.1 := by rw [Category.assoc, Category.assoc, hab]
  obtain ⟨_, hq⟩ := alg_of ((ψ ≫ a) ≫ spm (algebraMap κ 𝒯))
  have e2 : (ψ ≫ b) ≫ spm (algebraMap κ 𝒯) = spm (algebraMap κ A) := by
    rw [hq, ← x₀.2, ← Category.assoc, ← Category.assoc, e1]
  obtain ⟨u, hu1⟩ := hom_of_over (ψ ≫ a) hq.symm
  obtain ⟨v, hv1⟩ := hom_of_over (ψ ≫ b) e2
  have e3 := hu A u v (Subtype.ext (by
    show spm u.toRingHom ≫ x₀.1 = spm v.toRingHom ≫ x₀.1
    rw [hu1, hv1, e1]))
  rw [← hu1, ← hv1, e3]

theorem lift_iff {S : PointSubfunctor X} (x₀ : X.P 𝒯) [Mono x₀.1]
    (hS : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.P T), S T x ↔ ∃ h : 𝒯 →ₐ[κ] T, P.map X h x₀ = x)
    {T : SmallScheme₄} (t : T ⟶ Sp κ) (x : X.Pt t) :
    (∃ e : T ⟶ Sp 𝒯, e ≫ x₀.1 = x.1) ↔
      ∀ (A : Type) [CommRing A] [Algebra κ A] (ψ : Sp A ⟶ T) (h : ψ ≫ t = spm (algebraMap κ A)),
        S A (Pt.res X ψ h x) := by
  constructor
  · rintro ⟨e, he⟩ A _ _ ψ h
    have e1 : (ψ ≫ e) ≫ spm (algebraMap κ 𝒯) = spm (algebraMap κ A) := by
      rw [← x₀.2, ← h, ← x.2, ← he]
      simp only [Category.assoc]
    obtain ⟨u, hu⟩ := hom_of_over (ψ ≫ e) e1
    refine (hS A _).2 ⟨u, Subtype.ext ?_⟩
    show spm u.toRingHom ≫ x₀.1 = ψ ≫ x.1
    rw [hu, Category.assoc, he]
  · intro hA
    refine aff_lift x₀.1 x.1 fun A _ ψ => ?_
    obtain ⟨_, hq⟩ := alg_of (ψ ≫ t)
    obtain ⟨u, hu⟩ := (hS A _).1 (hA A ψ hq.symm)
    exact ⟨spm u.toRingHom, congrArg Subtype.val hu⟩

theorem pt_iff {S : PointSubfunctor X} (x₀ : X.P 𝒯)
    (hS : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.P T), S T x ↔ ∃ h : 𝒯 →ₐ[κ] T, P.map X h x₀ = x)
    (T : Type) [CommRing T] [Algebra κ T] (x : X.P T) : (∃ e : Sp T ⟶ Sp 𝒯, e ≫ x₀.1 = x.1) ↔ S T x := by
  constructor
  · rintro ⟨e, he⟩
    have e1 : e ≫ spm (algebraMap κ 𝒯) = spm (algebraMap κ T) := by
      rw [← x₀.2, ← x.2, ← he, Category.assoc]
    obtain ⟨u, hu⟩ := hom_of_over e e1
    refine (hS T x).2 ⟨u, Subtype.ext ?_⟩
    show spm u.toRingHom ≫ x₀.1 = x.1
    rw [hu, he]
  · intro hx
    obtain ⟨u, hu⟩ := (hS T x).1 hx
    exact ⟨spm u.toRingHom, congrArg Subtype.val hu⟩

theorem quot_core [IsAlgClosed κ] (S : PointSubfunctor X) (n : ℕ) (hg : S.IsGrp) (ho : Ord X S n) :
    ∃ (X' : AbS κ g) (φ : Hom X X'), IsIsog φ ∧
      ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.P T), Hom.app φ _ x = 0 ↔ S T x := by
  obtain ⟨𝒯, _, _, x₀, hfin, hfree, -, hu⟩ := ho
  have hS : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.P T),
      S T x ↔ ∃ h : 𝒯 →ₐ[κ] T, P.map X h x₀ = x := fun T _ _ x => (hu T x).1
  have hmono : Mono x₀.1 := mono_pt x₀ fun T _ _ => (hu T 0).2
  have := X.bundle.proper
  have h1 : IsFinite (x₀.1 ≫ X.f) := by
    rw [x₀.2]
    exact (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 hfin)
  have h2 : Flat (x₀.1 ≫ X.f) := by
    rw [x₀.2]
    exact Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance)
  have h3 : LocallyOfFinitePresentation (x₀.1 ≫ X.f) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 inferInstance
  have h4 : IsFinite x₀.1 := IsFinite.of_comp x₀.1 X.f
  have h5 : IsClosedImmersion x₀.1 := (IsClosedImmersion.iff_isFinite_and_mono _).2 ⟨h4, hmono⟩
  have h0 : ∀ {T : SmallScheme₄} (t : T ⟶ Sp κ), ∃ e : T ⟶ Sp 𝒯, e ≫ x₀.1 = (0 : X.Pt t).1 := fun t =>
    (lift_iff x₀ hS t 0).2 fun A _ _ ψ h => by rw [map_zero]; exact (hg A).1
  have hneg : ∀ {T : SmallScheme₄} (t : T ⟶ Sp κ) (x : X.Pt t), (∃ e : T ⟶ Sp 𝒯, e ≫ x₀.1 = x.1) →
      ∃ e : T ⟶ Sp 𝒯, e ≫ x₀.1 = (-x).1 := fun t x hx =>
    (lift_iff x₀ hS t (-x)).2 fun A _ _ ψ h => by
      have := (hg A).2 _ _ (hg A).1 ((lift_iff x₀ hS t x).1 hx A ψ h)
      rwa [zero_sub, ← map_neg] at this
  have hadd : ∀ {T : SmallScheme₄} (t : T ⟶ Sp κ) (x y : X.Pt t), (∃ e : T ⟶ Sp 𝒯, e ≫ x₀.1 = x.1) →
      (∃ e : T ⟶ Sp 𝒯, e ≫ x₀.1 = y.1) → ∃ e : T ⟶ Sp 𝒯, e ≫ x₀.1 = (x + y).1 := fun t x y hx hy =>
    (lift_iff x₀ hS t (x + y)).2 fun A _ _ ψ h => by
      have := (hg A).2 _ _ ((lift_iff x₀ hS t x).1 hx A ψ h) ((lift_iff x₀ hS t (-y)).1 (hneg t y hy) A ψ h)
      rwa [map_neg, sub_neg_eq_add, ← map_add] at this
  obtain ⟨P, gP, LP, p, hgP, w, hb, hc, hpf, hpfl, hplf, hps, hm, hk, -, -⟩ :=
    X.L.exists_quotient_abelianSchemePropertyBundle_of_finiteFlat_subgroup X.bundle (fun t x y => X.comm t x y)
      (X.L.forall_finset_exists_isAffineOpen_of_isAlgClosed X.bundle) x₀.1 (fun t => h0 t)
      (fun t x y a b => hadd t x y a b) (fun t x a => hneg t x a)
  let X' : AbS κ g := ⟨P, gP, LP, fun t x y => hc t x y, hb, fun s =>
    (topologicalKrullDim_preimage_eq_of_isFinite_of_surjective X.f gP p hgP s).trans (X.dim s)⟩
  let φ : Hom X X' := ⟨⟨p, hgP⟩, fun t x y => hm t x y⟩
  have hk' : ∀ {T : SmallScheme₄} (t : T ⟶ Sp κ) (x : X.Pt t), Hom.app φ t x = 0 ↔ ∃ e : T ⟶ Sp 𝒯, e ≫ x₀.1 = x.1 :=
    fun t x => hk t x
  exact ⟨X', φ, ⟨hpf, hpfl, hps⟩, fun T _ _ x => (hk' _ x).trans (pt_iff x₀ hS T x)⟩

end AbelianVarietyQuotientPoints

open _root_.UnitaryShimuraModels.LevelGroupActionPolarization in
theorem quotientExistence_holds : QuotEx := by
  intro O _ _ g κ _ _ X S n N hg ho hN hst
  obtain ⟨X', φ, hi, hk⟩ := AbelianVarietyQuotientPoints.quot_core S n hg ho
  obtain ⟨ψ, e1, -⟩ := factor_holds κ g g g X.X X' X.X φ (N • Hom.id X.X) hi (fun T _ _ x hx => by
    rw [Cl.app_nsmul_id]; exact (hst T x ((hk T x).1 hx)).1)
  have hb : ∀ b : O, ∃ c : End X', Hom.comp (End.h c) φ = Hom.comp φ (End.h (X.i b)) := fun b => by
    obtain ⟨c, hc, -⟩ := factor_holds κ g g g X.X X' X' φ (Hom.comp φ (End.h (X.i b))) hi (fun T _ _ x hx => by
      rw [Hom.comp_app]; exact (hk T _).2 ((hst T x ((hk T x).1 hx)).2 b))
    exact ⟨c, hc⟩
  choose f hf using hb
  have c : ∀ {a b : End X'}, Hom.comp (End.h a) φ = Hom.comp (End.h b) φ → a = b :=
    fun h => cancel_right φ ψ N hN e1 h
  have m1 : f 1 = 1 := c ((hf 1).trans (by rw [map_one]; exact (comp_id φ).trans (id_comp φ).symm))
  have mm : ∀ a b, f (a * b) = f a * f b := fun a b => by
    have e : Hom.comp (End.h (f a * f b)) φ = Hom.comp φ (Hom.comp (End.h (X.i a)) (End.h (X.i b))) := by
      show Hom.comp (Hom.comp (End.h (f a)) (End.h (f b))) φ = _
      rw [comp_assoc, hf, ← comp_assoc, hf, comp_assoc]
    exact c (((hf _).trans (by rw [map_mul]; rfl)).trans e.symm)
  have ma : ∀ a b, f (a + b) = f a + f b := fun a b => by
    have e : Hom.comp (End.h (f a + f b)) φ = Hom.comp φ (End.h (X.i a) + End.h (X.i b)) := by
      show Hom.comp (End.h (f a) + End.h (f b)) φ = _
      rw [LevelGroupActionPolarization.comp_add_left, LevelGroupActionPolarization.comp_add_right, hf, hf]
    exact c (((hf _).trans (by rw [map_add]; rfl)).trans e.symm)
  exact ⟨⟨X', RingHom.mk' ⟨⟨f, m1⟩, mm⟩ ma⟩, φ, ψ, fun b => (hf b).symm, e1, hk⟩

end IwahoriModel
end
end
