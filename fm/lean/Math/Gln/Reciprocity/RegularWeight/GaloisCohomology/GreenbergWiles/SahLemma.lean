import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.DualModulePairing
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.SplittingField
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.NumberFields.SUnits.Hermite
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.CohomologyModPrimePower
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField

noncomputable section
namespace FramedDeformation.GreenbergWiles₄.SahLemmaDualCocycle

section abs
variable {Γ Λ V : Type} [Group Γ] [CommRing Λ] [AddCommGroup V] [Module Λ V]

theorem cocycle_apply_one₃ (r : Γ →* Module.End Λ V) (x : Γ → V)
    (hx : ∀ g h, x (g * h) = x g + r g (x h)) : x 1 = 0 := by
  have := hx 1 1
  simpa using this

theorem cocycle_mul_left_of_mem (r : Γ →* Module.End Λ V) (y : Γ → V)
    (hy : ∀ g h, y (g * h) = y g + r g (y h)) (Hg : Subgroup Γ)
    (h1 : ∀ h ∈ Hg, r h = 1) (h0 : ∀ h ∈ Hg, y h = 0) (h : Γ) (hh : h ∈ Hg) (g : Γ) :
    y (h * g) = y g := by
  rw [hy, h0 h hh, h1 h hh]; simp

theorem sah_lemma (r : Γ →* Module.End Λ V) (y : Γ → V)
    (hy : ∀ g h, y (g * h) = y g + r g (y h)) (Hg : Subgroup Γ)
    (h1 : ∀ h ∈ Hg, r h = 1) (h0 : ∀ h ∈ Hg, y h = 0) (s g : Γ)
    (hc : s * g * s⁻¹ * g⁻¹ ∈ Hg) (c : Λ) (hs : r s = c • 1) :
    (c - 1) • y g = r g (y s) - y s := by
  have e : s * g = (s * g * s⁻¹ * g⁻¹) * (g * s) := by group
  have e1 := cocycle_mul_left_of_mem r y hy Hg h1 h0 _ hc (g * s)
  rw [← e, hy, hy, hs] at e1
  simp only [LinearMap.smul_apply, Module.End.one_apply] at e1
  rw [sub_smul, one_smul]
  rw [sub_eq_sub_iff_add_eq_add, add_comm (c • y g), e1, add_comm]

theorem index_two (r : Γ →* Module.End Λ V) (z : Γ → V)
    (hz : ∀ g h, z (g * h) = z g + r g (z h)) (Lg : Subgroup Γ)
    (h0 : ∀ g ∈ Lg, z g = 0) (hind : ∀ g h, g ∉ Lg → h ∉ Lg → g * h ∈ Lg) :
    ∃ m : V, ∀ g, (2 : ℕ) • z g = r g m - m := by
  by_cases hall : ∀ g, g ∈ Lg
  · exact ⟨0, fun g => by simp [h0 g (hall g)]⟩
  simp only [not_forall] at hall
  obtain ⟨s, hs⟩ := hall
  have hsi : s⁻¹ ∉ Lg := fun h => hs (by simpa using Lg.inv_mem h)
  have fix : ∀ g ∈ Lg, r g (z s) = z s := fun g hg => by
    have hsg : s⁻¹ * g ∉ Lg := fun h => hsi (by simpa using Lg.mul_mem h (Lg.inv_mem hg))
    have hc : s⁻¹ * g * s ∈ Lg := hind _ _ hsg hs
    have e : g * s = s * (s⁻¹ * g * s) := by group
    have e1 := hz g s
    rw [e, hz s, h0 _ hc, h0 g hg] at e1
    simpa using e1.symm
  have sq : r s (z s) = - z s := by
    have := hz s s
    rw [h0 _ (hind s s hs hs)] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  refine ⟨- z s, fun g => ?_⟩
  by_cases hg : g ∈ Lg
  · rw [h0 g hg, map_neg, fix g hg]; simp
  · have hl : s⁻¹ * g ∈ Lg := hind _ _ hsi hg
    have e : g = s * (s⁻¹ * g) := by group
    have zg : z g = z s := by
      have := hz s (s⁻¹ * g)
      rw [← e, h0 _ hl] at this
      simpa using this
    have rg : r g (z s) = - z s := by
      conv_lhs => rw [e]
      rw [map_mul, Module.End.mul_apply, fix _ hl, sq]
    rw [zg, map_neg, rg, two_nsmul]; abel

theorem core (r : Γ →* Module.End Λ V) (x : Γ → V)
    (hx : ∀ g h, x (g * h) = x g + r g (x h)) (Lg Hg : Subgroup Γ)
    (h1 : ∀ h ∈ Hg, r h = 1) (β : Λ) (hβ : ∀ h ∈ Hg, β • x h = 0)
    (hind : ∀ g h, g ∉ Lg → h ∉ Lg → g * h ∈ Lg) (s : Γ)
    (hc : ∀ g ∈ Lg, s * g * s⁻¹ * g⁻¹ ∈ Hg) (c d : Λ) (hs : r s = c • 1)
    (hd : β = (c - 1) * d) :
    ∃ m : V, ∀ g, (2 * β) ^ 3 • x g = r g m - m := by
  obtain ⟨y, hyd⟩ : ∃ y : Γ → V, ∀ g, y g = β • x g := ⟨_, fun _ => rfl⟩
  have hy : ∀ g h, y (g * h) = y g + r g (y h) := fun g h => by
    simp only [hyd, hx, smul_add, map_smul]
  have hy0 : ∀ h ∈ Hg, y h = 0 := fun h hh => by rw [hyd]; exact hβ h hh
  obtain ⟨m₁, hL⟩ : ∃ m₁ : V, ∀ g ∈ Lg, β • y g = r g m₁ - m₁ := ⟨d • y s, fun g hg => by
    have e := sah_lemma r y hy Hg h1 hy0 s g (hc g hg) c hs
    have e3 : β • y g = d • ((c - 1) • y g) := by rw [smul_smul, mul_comm d, ← hd]
    rw [e3, e, map_smul, smul_sub]⟩
  let z : Γ → V := fun g => β • y g - (r g m₁ - m₁)
  have hz : ∀ g h, z (g * h) = z g + r g (z h) := fun g h => by
    simp only [z, hy, smul_add, map_smul, map_sub, map_mul, Module.End.mul_apply]
    abel
  obtain ⟨m₂, h2⟩ := index_two r z hz Lg (fun g hg => sub_eq_zero.2 (hL g hg)) hind
  refine ⟨(4 * β) • ((2 : ℕ) • m₁ + m₂), fun g => ?_⟩
  have e : (2 * β) ^ 3 • x g = (4 * β) • ((2 : ℕ) • (β • y g)) := by
    rw [hyd]
    simp only [smul_smul, two_nsmul, ← add_smul]
    congr 1
    ring
  have e2 : (2 : ℕ) • (β • y g) = (2 : ℕ) • z g + (2 : ℕ) • (r g m₁ - m₁) := by
    simp only [z, ← smul_add, sub_add_cancel]
  rw [e, e2, h2 g, map_smul, ← smul_sub]
  congr 1
  rw [map_add, map_nsmul, nsmul_sub]
  abel

theorem cocycle_conj₃ (r : Γ →* Module.End Λ V) (x : Γ → V)
    (hx : ∀ g h, x (g * h) = x g + r g (x h)) (γ h : Γ) (hh : r h = 1) :
    x (γ * h * γ⁻¹) = r γ (x h) := by
  have e0 : x γ + r γ (x γ⁻¹) = 0 := by
    rw [← hx, mul_inv_cancel, cocycle_apply_one₃ r x hx]
  rw [hx, hx, map_mul, hh, mul_one, add_right_comm, e0, zero_add]

end abs

section conc
variable {Λ ω D : Type} [CommRing Λ] [Fintype ω] [DecidableEq ω] [AddCommGroup D] [Module Λ D]

theorem act_mul (X Y : Matrix ω ω Λ) (v : ω → D) : act (X * Y) v = act X (act Y v) := by
  funext i
  simp only [act, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

theorem act_one (v : ω → D) : act (1 : Matrix ω ω Λ) v = v := by
  funext i
  simp [act, Matrix.one_apply, ite_smul]

def matrixActLinearMap (X : Matrix ω ω Λ) : (ω → D) →ₗ[Λ] (ω → D) where
  toFun := act X
  map_add' v w := by funext i; simp [act, Finset.sum_add_distrib]
  map_smul' c v := by funext i; simp [act, Finset.smul_sum, smul_comm c]

def matrixFamilyRepresentation {Γ : Type} [Group Γ] (ρ : Γ → Matrix ω ω Λ) (h1 : ρ 1 = 1)
    (hm : ∀ g h, ρ (g * h) = ρ g * ρ h) : Γ →* Module.End Λ (ω → D) where
  toFun g := matrixActLinearMap (ρ g)
  map_one' := by rw [h1]; exact LinearMap.ext fun v => act_one v
  map_mul' g h := by rw [hm]; exact LinearMap.ext fun v => act_mul _ _ v

def pairingLinearMap (v : ω → D) : (ω → Λ) →ₗ[Λ] D where
  toFun w := ∑ k, w k • v k
  map_add' w w' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c w := by simp [Finset.smul_sum, smul_smul]

theorem pair_act (a : G → Matrix ω ω Λ) (ε : G → Λ) (γ : G) (e : ω → Λ) (v : ω → D) :
    ∑ j, e j • act (twistedDualAction₂ a ε γ) v j = ε γ • pairingLinearMap v (a γ⁻¹ *ᵥ e) := by
  simp only [pairingLinearMap, LinearMap.coe_mk, AddHom.coe_mk, act, twistedDualAction₂, Matrix.smul_apply,
    Matrix.transpose_apply, Matrix.mulVec, dotProduct, Finset.smul_sum, Finset.sum_smul, smul_smul,
    smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

theorem pair_single (v : ω → D) (β : Λ) (j : ω) : pairingLinearMap v (β • (Pi.single j (1 : Λ) : ω → Λ)) = β • v j := by
  simp [pairingLinearMap, Pi.single_apply, ite_smul]

end conc

theorem kill : FramedDeformation.GreenbergWiles₄.TaylorWilesStatements.Kill := by
  intro F L Λ ω _ _ _ a ε u k e β σ₀ H D _ _ x hx hm hLF hind hHL hnorm hH1 hU he hspan hσ hcomm ha hdvd
  let ρ : Gal F → Matrix ω ω Λ := fun g => twistedDualAction₂ a ε g
  have hρ1 : ρ 1 = 1 := hH1 1 H.one_mem
  have hρm : ∀ g h, ρ (g * h) = ρ g * ρ h := fun g h => hm g g.2 h h.2
  let r : Gal F →* Module.End Λ (ω → D) := matrixFamilyRepresentation ρ hρ1 hρm
  have hx' : ∀ g h, x (g * h) = x g + r g (x h) := hx
  have h1 : ∀ h ∈ H.subgroupOf (Gal F), r h = 1 := fun h hh => by
    have e1 : ρ h = 1 := hH1 _ (Subgroup.mem_subgroupOf.1 hh)
    exact LinearMap.ext fun v => by
      change act (ρ h) v = v
      rw [e1, act_one]
  have hβ : ∀ h ∈ H.subgroupOf (Gal F), β • x h = 0 := fun h hh => by
    have hG : ∀ (g : Gal F) (i : Fin u) (b : Fin k), pairingLinearMap (x h) (a g *ᵥ e i b) = 0 := fun g i b => by
      let γ : Gal F := g⁻¹
      have hc : ((γ * h * γ⁻¹ : Gal F) : G) ∈ H := hnorm γ γ.2 h (Subgroup.mem_subgroupOf.1 hh)
      have e1 := he (γ * h * γ⁻¹) hc i b
      rw [cocycle_conj₃ r x hx' γ h (h1 h hh)] at e1
      have e2 : ∑ j, e i b j • act (twistedDualAction₂ a ε γ) (x h) j = 0 := e1
      rw [pair_act] at e2
      have e3 : (γ : G)⁻¹ = g := by simp [γ]
      rw [e3] at e2
      exact (hU γ γ.2).smul_eq_zero.1 e2
    funext j
    have hle : Submodule.span Λ {x | ∃ g ∈ Gal F, ∃ i b, x = a g *ᵥ e i b} ≤
        LinearMap.ker (pairingLinearMap (x h)) := Submodule.span_le.2 (by
      rintro _ ⟨g, hg, i, b, rfl⟩
      exact hG ⟨g, hg⟩ i b)
    have e1 := hle (hspan (Pi.single j (1 : Λ)))
    rw [LinearMap.mem_ker, pair_single] at e1
    exact e1
  obtain ⟨d, hd⟩ := hdvd
  refine core r x hx' ((Gal L).subgroupOf (Gal F)) (H.subgroupOf (Gal F)) h1 β hβ
    (fun g h hg hh => Subgroup.mem_subgroupOf.2 (hind g g.2 h h.2
      (fun c => hg (Subgroup.mem_subgroupOf.2 c)) (fun c => hh (Subgroup.mem_subgroupOf.2 c))))
    ⟨σ₀, hLF hσ⟩ (fun g hg => Subgroup.mem_subgroupOf.2 (hcomm g (Subgroup.mem_subgroupOf.1 hg)))
    (ε σ₀) d ?_ hd
  refine LinearMap.ext fun v => ?_
  change act (twistedDualAction₂ a ε σ₀) v = _
  have e1 : twistedDualAction₂ a ε σ₀ = ε σ₀ • (1 : Matrix ω ω Λ) := by simp [twistedDualAction₂, ha]
  funext i
  rw [e1]
  simp [act, Matrix.smul_apply, Matrix.one_apply, ite_smul, smul_smul]

end FramedDeformation.GreenbergWiles₄.SahLemmaDualCocycle
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField

noncomputable section
namespace FramedDeformation.GreenbergWiles₄.RootsOfUnityCharacterSeparation

theorem char_sep {V : Type} [AddCommGroup V] [Finite V] (n : ℕ) [NeZero n] (hn : ∀ v : V, n • v = 0)
    (v : V) (hv : v ≠ 0) : ∃ χ : V →+ Additive (rootsOfUnity n ℂ), χ v ≠ 0 := by
  obtain ⟨ψ, hψ⟩ := (AddChar.exists_apply_ne_zero).2 hv
  have hm : ∀ w, (ψ.val_isUnit w).unit ∈ rootsOfUnity n ℂ := fun w =>
    (mem_rootsOfUnity _ _).2 (Units.ext (by
      rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, ← AddChar.map_nsmul_eq_pow, hn,
        AddChar.map_zero_eq_one, Units.val_one]))
  refine ⟨AddMonoidHom.mk' (fun w => Additive.ofMul ⟨(ψ.val_isUnit w).unit, hm w⟩) fun w w' => ?_, ?_⟩
  · apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    simp [AddChar.map_add_eq_mul]
  · intro h
    have e := congrArg (fun u => (((Additive.toMul u : rootsOfUnity n ℂ) : ℂˣ) : ℂ)) h
    exact hψ (by simpa using e)

theorem ltEx : FramedDeformation.GreenbergWiles₄.TaylorWilesStatements.LtEx := by
  intro p N F Λ ω _ _ _ a ε T c M hS fM hFM haM
  have hpos : 0 < p ^ N := pow_pos hS.prime.pos N
  haveI : NeZero (p ^ N) := ⟨hpos.ne'⟩
  have fC : FiniteDimensional ℚ (cyc (p ^ N)) := fd_cyc hpos
  let K : Fld := M ⊔ cyc (p ^ N)
  have fK : FiniteDimensional ℚ K := inferInstance
  obtain ⟨B, hB⟩ := PolarisedDeformation.GreenbergWilesCohomology.U.ex_B F T hS.reps.1
  obtain ⟨NB, fNB, hNB⟩ := WeilDeligneTheory.hermite K B (Nat.card (Additive (rootsOfUnity (p ^ N) ℂ))) fK
  have fS : FiniteDimensional ℚ (NB ⊔ K : Fld) := inferInstance
  obtain ⟨Lt, fLt, hle, hnrm⟩ := exists_normal (NB ⊔ K)
  have hKL : K ≤ Lt := le_sup_right.trans hle
  have hFK : F ≤ K := hFM.1.trans le_sup_left
  refine ⟨Lt, fLt, ⟨hFK.trans hKL, fun g _ h hh => hnrm g h hh⟩, le_sup_left.trans hKL,
    le_sup_right.trans hKL, ?_⟩
  intro D _ _ _ x hx g hg
  obtain ⟨hco, ⟨N₀, fN₀, hN₀⟩, hun⟩ := hx
  have hGK : Gal K ≤ Gal F := Gal_anti hFK
  have triv : ∀ h ∈ Gal K, twistedDualAction₂ a ε h = 1 := fun h hh => by
    have hh' := hh
    rw [Gal_sup] at hh'
    have e1 : ε h = 1 := by
      have := hS.cyc h (hGK hh) 1 fun ζ hζ => by
        simpa using mem_Gal_cyc.1 hh'.2 ζ hζ
      simpa using this
    have e2 : a h⁻¹ = 1 := haM _ (inv_mem hh'.1)
    simp [twistedDualAction₂, e1, e2]
  have tors : ∀ v : ω → D, (p ^ N) • v = 0 := fun v => by
    funext i
    have e : ((p : Λ) ^ N) • v i = 0 := by rw [hS.char, zero_smul]
    rw [Pi.smul_apply, ← Nat.cast_smul_eq_nsmul Λ]
    simpa using e
  by_contra hne
  obtain ⟨χ, hχ⟩ := char_sep (p ^ N) tors (x g) hne
  let f : Gal K → Additive (rootsOfUnity (p ^ N) ℂ) := fun h => χ (x ⟨h, hGK h.2⟩)
  have hadd : ∀ g h, f (g * h) = f g + f h := fun g h => by
    have e := hco ⟨g, hGK g.2⟩ ⟨h, hGK h.2⟩
    rw [triv g g.2, SahLemmaDualCocycle.act_one] at e
    change χ (x (⟨g, hGK g.2⟩ * ⟨h, hGK h.2⟩)) = _
    rw [e, map_add]
  have hNf : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal K, (g : G) ∈ Gal N → f g = 0 :=
    ⟨N₀, fN₀, fun h hh => by
      change χ _ = 0
      rw [hN₀ ⟨h, hGK h.2⟩ hh, map_zero]⟩
  have hI : ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g : Gal K, (g : G) ∈ Ine P → f g = 0 :=
    fun P hP off h hh => by
      change χ _ = 0
      rw [hun P hP (hB P off) (fun i => i.elim0) ⟨h, hGK h.2⟩ hh, map_zero]
  have hgL : (g : G) ∈ Gal K := Gal_anti hKL hg
  exact hχ (PolarisedDeformation.GreenbergWilesCohomology.ContinuousAuxiliaryCharacter.van fK B hNB f hadd hNf hI ⟨g, hgL⟩ (Gal_anti (le_sup_left.trans hle) hg))

end FramedDeformation.GreenbergWiles₄.RootsOfUnityCharacterSeparation
end
end
section

namespace FramedDeformation.GreenbergWiles₄

theorem ltEx_holds : FramedDeformation.GreenbergWiles₄.TaylorWilesStatements.LtEx := RootsOfUnityCharacterSeparation.ltEx

theorem kill_holds : FramedDeformation.GreenbergWiles₄.TaylorWilesStatements.Kill := SahLemmaDualCocycle.kill

end FramedDeformation.GreenbergWiles₄

end
section

open scoped Classical Matrix

noncomputable section
namespace FramedDeformation.GreenbergWiles₄.SplittingAuxiliary

theorem split_aux (Λ T : Type) [CommRing Λ] [Finite Λ] [IsLocalRing Λ] [Fintype T] [DecidableEq T]
    (ε : Matrix T T Λ) (hε : ε * ε = ε) :
    ∃ (r : ℕ) (A : Matrix T (Fin r) Λ) (B : Matrix (Fin r) T Λ), A * B = ε ∧ B * A = 1 := by
  set f : (T → Λ) →ₗ[Λ] (T → Λ) := Matrix.mulVecLin ε with hf
  have hff : ∀ x, f (f x) = f x := fun x => by
    simp only [hf, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hε]
  set R := LinearMap.range f
  let p : (T → Λ) →ₗ[Λ] R := f.rangeRestrict
  have hp : p ∘ₗ R.subtype = LinearMap.id := by
    ext ⟨y, hy⟩ : 1
    obtain ⟨x, rfl⟩ := hy
    exact Subtype.ext (hff x)
  have : Module.Projective Λ R := Module.Projective.of_split R.subtype p hp
  have : IsNoetherianRing Λ := inferInstance
  have : Module.Finite Λ R := inferInstance
  have : Module.Free Λ R := Module.free_of_flat_of_isLocalRing
  let b := Module.finBasis Λ R
  refine ⟨Module.finrank Λ R, LinearMap.toMatrix' (R.subtype ∘ₗ b.equivFun.symm.toLinearMap),
    LinearMap.toMatrix' (b.equivFun.toLinearMap ∘ₗ p), ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    have : (R.subtype ∘ₗ b.equivFun.symm.toLinearMap) ∘ₗ (b.equivFun.toLinearMap ∘ₗ p) = f := by
      refine LinearMap.ext fun x => ?_
      simp [p]
    rw [this, hf]; exact LinearMap.toMatrix'_toLin' ε
  · rw [← LinearMap.toMatrix'_comp]
    have : (b.equivFun.toLinearMap ∘ₗ p) ∘ₗ (R.subtype ∘ₗ b.equivFun.symm.toLinearMap) = LinearMap.id := by
      refine LinearMap.ext fun x => ?_
      change b.equivFun ((p ∘ₗ R.subtype) (b.equivFun.symm x)) = x
      rw [hp, LinearMap.id_apply, LinearEquiv.apply_symm_apply]
    rw [this, LinearMap.toMatrix'_id]

end FramedDeformation.GreenbergWiles₄.SplittingAuxiliary
end
end
section

open scoped Classical Matrix
open PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll FramedDeformation.GreenbergWiles₄.SelmerAlgebraStatements

noncomputable section
namespace FramedDeformation.GreenbergWiles₄.DualFixedPointCard

theorem matrixMulVecModule_mul {Λ X Y Z D : Type} [CommRing Λ] [Fintype Y] [Fintype Z] [AddCommGroup D] [Module Λ D]
    (M : Matrix X Y Λ) (N : Matrix Y Z Λ) (v : Z → D) : matrixMulVecModule (M * N) v = matrixMulVecModule M (matrixMulVecModule N v) := by
  funext x
  simp only [matrixMulVecModule, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem matrixMulVecModule_one {Λ Y D : Type} [CommRing Λ] [Fintype Y] [DecidableEq Y] [AddCommGroup D] [Module Λ D]
    (v : Y → D) : matrixMulVecModule (1 : Matrix Y Y Λ) v = v := by
  funext x
  simp [matrixMulVecModule, Matrix.one_apply]

theorem card_fix {Λ Y D : Type} [CommRing Λ] [Fintype Y] [AddCommGroup D] [Module Λ D] {r : ℕ}
    (A : Matrix Y (Fin r) Λ) (B : Matrix (Fin r) Y Λ) (hBA : B * A = 1) :
    Nat.card {v : Y → D // matrixMulVecModule (A * B) v = v} = Nat.card (Fin r → D) := by
  refine Nat.card_eq_of_bijective (fun v => matrixMulVecModule B v.1) ⟨fun v w e => ?_, fun u => ?_⟩
  · have hv := v.2; have hw := w.2
    rw [matrixMulVecModule_mul] at hv hw
    refine Subtype.ext ?_
    rw [← hv, ← hw]
    exact congrArg (matrixMulVecModule A) e
  · refine ⟨⟨matrixMulVecModule A u, ?_⟩, ?_⟩
    · rw [matrixMulVecModule_mul, ← matrixMulVecModule_mul B A, hBA, matrixMulVecModule_one]
    · change matrixMulVecModule B (matrixMulVecModule A u) = u
      rw [← matrixMulVecModule_mul, hBA, matrixMulVecModule_one]

section
variable {Γ : Type} [Group Γ]

theorem card_retract {P X M : Type} [AddCommGroup P] [Module (IntegralGroupRing₂ Γ) P] [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X]
    [AddCommGroup M] [Module (IntegralGroupRing₂ Γ) M] (ρ : X →ₗ[IntegralGroupRing₂ Γ] P) (ι' : P →ₗ[IntegralGroupRing₂ Γ] X)
    (h : ρ ∘ₗ ι' = LinearMap.id) :
    Nat.card (P →ₗ[IntegralGroupRing₂ Γ] M) = Nat.card {f : X →ₗ[IntegralGroupRing₂ Γ] M // f ∘ₗ (ι' ∘ₗ ρ) = f} := by
  have hh : ∀ y, ρ (ι' y) = y := fun y => by simpa using LinearMap.congr_fun h y
  refine Nat.card_eq_of_bijective (fun g => ⟨g ∘ₗ ρ, LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply]; rw [hh]⟩) ⟨fun g g' e => ?_, fun f => ?_⟩
  · refine LinearMap.ext fun y => ?_
    have := LinearMap.congr_fun (congrArg Subtype.val e) (ι' y)
    simpa [hh] using this
  · exact ⟨f.1 ∘ₗ ι', Subtype.ext (by
      change (f.1 ∘ₗ ι') ∘ₗ ρ = f.1
      rw [LinearMap.comp_assoc]; exact f.2)⟩

theorem card_fixed_hom_quotient {L : ℕ} {X M : Type} [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X] [AddCommGroup M]
    [Module (IntegralGroupRing₂ Γ) M] (hM : ∀ z : M, L • z = 0) (j : X →ₗ[IntegralGroupRing₂ Γ] X) :
    Nat.card {f : Q Γ L X →ₗ[IntegralGroupRing₂ Γ] M // f ∘ₗ qm L j = f} =
      Nat.card {h : X →ₗ[IntegralGroupRing₂ Γ] M // h ∘ₗ j = h} := by
  refine Nat.card_eq_of_bijective (fun f => ⟨f.1 ∘ₗ mq Γ L X, LinearMap.ext fun x =>
    LinearMap.congr_fun f.2 (mq Γ L X x)⟩) ⟨fun f f' e => ?_, fun h => ?_⟩
  · exact Subtype.ext ((LinearMap.cancel_right mq_surjective).1 (congrArg Subtype.val e))
  · obtain ⟨t, ht⟩ := descQL hM h.1
    refine ⟨⟨t, LinearMap.ext fun y => ?_⟩, Subtype.ext (LinearMap.ext ht)⟩
    obtain ⟨x, rfl⟩ := mq_surjective y
    change t (mq Γ L X (j x)) = t (mq Γ L X x)
    rw [ht, ht]
    exact LinearMap.congr_fun h.2 x
end

theorem cardEq_main (hMat : CoordinatesOfComposite) (hC : HomCoordinatesBijective) : CardEq := by
  intro l N Γ _ _ Λ ω _ _ _ _ _ a m n t r P P' _ _ _ _ ρ ι' j A B hN hρ hj hAB hBA hPP' hEq
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp at hN
  have : Finite (IsLocalRing.ResidueField Λ) :=
    Finite.of_surjective _ IsLocalRing.residue_surjective
  have hl : (l : IsLocalRing.ResidueField Λ) = 0 := by
    have h1 := congrArg (IsLocalRing.residue Λ) hN
    rw [map_pow, map_natCast, map_zero] at h1
    exact (pow_eq_zero_iff hN0).1 h1
  have hkill : ∀ z : MatrixActionModule a (IsLocalRing.ResidueField Λ), l • z = 0 := fun z => by
    funext i
    show l • z i = 0
    rw [nsmul_eq_mul, hl, zero_mul]
  have hkillN : ∀ z : MatrixActionModule a (IsLocalRing.ResidueField Λ), (l ^ N) • z = 0 := fun z => by
    funext i
    show (l ^ N) • z i = 0
    rw [nsmul_eq_mul, Nat.cast_pow, hl, zero_pow hN0, zero_mul]
  have hfree : ∀ s, Nat.card ((Fin s → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a (IsLocalRing.ResidueField Λ)) =
      Nat.card (IsLocalRing.ResidueField Λ) ^ (s * Fintype.card ω) := fun s => by
    rw [Nat.card_eq_of_bijective _ (hC Γ Λ ω a (IsLocalRing.ResidueField Λ) s), Nat.card_fun,
      Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card (α := ω)]
  have hW : Nat.card (MatrixActionModule a (IsLocalRing.ResidueField Λ)) =
      Nat.card (IsLocalRing.ResidueField Λ) ^ Fintype.card ω := by
    rw [show Nat.card (MatrixActionModule a (IsLocalRing.ResidueField Λ)) = Nat.card (ω → IsLocalRing.ResidueField Λ)
      from rfl, Nat.card_fun, Nat.card_eq_fintype_card (α := ω)]
  have hc : Nat.card {h : (Fin t → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a (IsLocalRing.ResidueField Λ) // h ∘ₗ j = h} =
      Nat.card {v : Fin t × ω → IsLocalRing.ResidueField Λ // matrixMulVecModule (PrecompMatrix a j) v = v} := by
    refine Nat.card_eq_of_bijective (fun h => ⟨homCoordinates a h.1, by rw [← hMat, h.2]⟩)
      ⟨fun h h' e => Subtype.ext ((hC Γ Λ ω a _ t).1 (congrArg Subtype.val e)), fun v => ?_⟩
    obtain ⟨h, hh⟩ := (hC Γ Λ ω a _ t).2 v.1
    refine ⟨⟨h, (hC Γ Λ ω a _ t).1 ?_⟩, Subtype.ext hh⟩
    rw [hMat, hh]
    exact v.2
  have hP : Nat.card (P →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a (IsLocalRing.ResidueField Λ)) =
      Nat.card (IsLocalRing.ResidueField Λ) ^ r := by
    rw [card_retract ρ ι' hρ, ← hj, card_fixed_hom_quotient hkillN j, hc, ← hAB, card_fix A B hBA, Nat.card_fun,
      Nat.card_fin]
  rw [card_Q hkill, card_Q hkill, hfree, hfree, ← hPP', hP, hW, ← pow_add, ← pow_add] at hEq
  exact Nat.pow_right_injective Finite.one_lt_card hEq

end FramedDeformation.GreenbergWiles₄.DualFixedPointCard
end
end
section

theorem FramedDeformation.GreenbergWiles₄.split_holds : FramedDeformation.GreenbergWiles₄.SelmerAlgebraStatements.Split :=
  fun Λ T _ _ _ _ _ ε hε => FramedDeformation.GreenbergWiles₄.SplittingAuxiliary.split_aux Λ T ε hε

theorem FramedDeformation.GreenbergWiles₄.cardEq_holds (hMat : FramedDeformation.GreenbergWiles₄.SelmerAlgebraStatements.CoordinatesOfComposite) (hC : FramedDeformation.GreenbergWiles₄.SelmerAlgebraStatements.HomCoordinatesBijective) :
    FramedDeformation.GreenbergWiles₄.SelmerAlgebraStatements.CardEq :=
  FramedDeformation.GreenbergWiles₄.DualFixedPointCard.cardEq_main hMat hC

end
section

open scoped Classical Matrix
open PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll

noncomputable section
namespace FramedDeformation.GreenbergWiles₄.CocycleScalarAnnihilation

section
variable {Γ Λ ω : Type} [Group Γ] [CommRing Λ] [Fintype ω] [DecidableEq ω]
def smulEquivariantMap (a : Γ →* Matrix ω ω Λ) (D : Type) [AddCommGroup D] [Module Λ D] (β : Λ) :
    MatrixActionModule a D →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a D :=
  PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll.mkLin (DistribSMul.toAddMonoidHom (MatrixActionModule a D) β) fun g x => by
    rw [DistribSMul.toAddMonoidHom_apply, DistribSMul.toAddMonoidHom_apply, MatrixActionModule.smul, MatrixActionModule.smul]
    funext i
    change β • (∑ j, a g i j • x j) = ∑ j, a g i j • (β • x) j
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

theorem smulEquivariantMap_apply (a : Γ →* Matrix ω ω Λ) (D : Type) [AddCommGroup D] [Module Λ D] (β : Λ)
    (x : MatrixActionModule a D) : smulEquivariantMap a D β x = β • x := rfl

theorem kill (a : Γ →* Matrix ω ω Λ) (L : ℕ) (hL : (L : Λ) = 0) (x : MatrixActionModule a Λ) : L • x = 0 := by
  funext i
  change L • x i = 0
  rw [nsmul_eq_mul, hL, zero_mul]
end

end FramedDeformation.GreenbergWiles₄.CocycleScalarAnnihilation

end
end
section

open scoped Classical Matrix
open PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll

noncomputable section
namespace FramedDeformation.GreenbergWiles₄.EquivariantMapFormulas

section
variable {Γ : Type} [Group Γ] {X Y : Type} [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X]

theorem fix_zpow (g : Γ) (x : X) (h : o g • x = x) (k : ℤ) : o (g ^ k) • x = x := by
  have h' : o g⁻¹ • x = x := by
    calc o g⁻¹ • x = o g⁻¹ • (o g • x) := by rw [h]
      _ = x := io g x
  induction k using Int.induction_on with
  | zero => rw [zpow_zero, o1]
  | succ k ih => rw [zpow_add_one, ← oo, h, ih]
  | pred k ih => rw [zpow_sub_one, ← oo, h', ih]

theorem inv_zpow (g : Γ) (F : X → Y) (h : ∀ x, F (o g • x) = F x) (k : ℤ) (x : X) :
    F (o (g ^ k) • x) = F x := by
  have h' : ∀ x, F (o g⁻¹ • x) = F x := fun x => by
    calc F (o g⁻¹ • x) = F (o g • o g⁻¹ • x) := (h _).symm
      _ = F x := by rw [oi]
  induction k using Int.induction_on generalizing x with
  | zero => rw [zpow_zero, o1]
  | succ k ih => rw [zpow_add_one, ← oo, ih, h]
  | pred k ih => rw [zpow_sub_one, ← oo, ih, h']
end

section
variable {Γ Λ ω : Type} [Group Γ] [CommRing Λ] [Fintype ω] [DecidableEq ω]

theorem ev_sum {D κ' : Type} [AddCommGroup D] [Module Λ D] (a : Γ →* Matrix ω ω Λ) (s : Finset κ')
    (F : κ' → MatrixActionModule a D) (j : ω) : (∑ r ∈ s, F r) j = ∑ r ∈ s, F r j := Finset.sum_apply j s F

theorem act_eq_mulVec₂ (X : Matrix ω ω Λ) (v : ω → Λ) : FramedDeformation.act X v = X *ᵥ v := by
  funext i; simp [FramedDeformation.act, Matrix.mulVec, dotProduct]

theorem fix_e (a : Γ →* Matrix ω ω Λ) (g : Γ) (e0 : ω → Λ) (he : a g *ᵥ e0 = e0) (u : Λ)
    (e' : MatrixActionModule a Λ) (he' : ∀ j, e' j = u * e0 j) (k : ℤ) : o (g ^ k) • e' = e' := by
  have : e' = u • e0 := funext he'
  refine fix_zpow g _ ?_ k
  rw [MatrixActionModule.smul]
  exact (act_eq_mulVec₂ _ _).trans (by rw [this, Matrix.mulVec_smul, he])

theorem formula {n L : ℕ} {C' : Type} [AddCommGroup C'] [Module (IntegralGroupRing₂ Γ) C'] (a : Γ →* Matrix ω ω Λ)
    (Ψ0 : C' →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ) (χ0 : C' →+ ZMod L) (R : Finset Γ) (e0 : ω → Λ)
    (hΨ : ∀ c' j, Ψ0 c' j = ∑ r ∈ R, (χ0 (o r⁻¹ • c')).val • (a r *ᵥ e0) j)
    (h : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] C') (u : Λ) (e' : MatrixActionModule a Λ) (he' : ∀ j, e' j = u * e0 j)
    (x : Fin n → IntegralGroupRing₂ Γ) :
    (FramedDeformation.GreenbergWiles₄.CocycleScalarAnnihilation.smulEquivariantMap a Λ u ∘ₗ (Ψ0 ∘ₗ h)) x =
      ∑ r ∈ R, ((χ0.comp h.toAddMonoidHom) (o r⁻¹ • x)).val • o r • e' := by
  have he2 : e' = u • e0 := funext he'
  funext j
  rw [ev_sum]
  change u * Ψ0 (h x) j = _
  rw [hΨ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, map_smul h]
  change _ = (χ0 (o r⁻¹ • h x)).val • (o r • e') j
  rw [MatrixActionModule.smul]
  subst he2
  change u * ((χ0 _).val • (a r *ᵥ e0) j) = (χ0 _).val • (a r *ᵥ (u • e0)) j
  rw [Matrix.mulVec_smul, mul_smul_comm]
  rfl

def Tm (a : Γ →* Matrix ω ω Λ) {C A I : Type} [AddCommGroup C] [Module (IntegralGroupRing₂ Γ) C] [AddCommGroup A]
    [Module (IntegralGroupRing₂ Γ) A] [Fintype I] {m n : ℕ} (φ : A →ₗ[IntegralGroupRing₂ Γ] (Fin m → IntegralGroupRing₂ Γ))
    (π : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] A) (c : A →ₗ[IntegralGroupRing₂ Γ] C) (Ψ : I → C →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ) :
    ((Fin m → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ) × (I → Λ) →+ ((Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ) :=
  AddMonoidHom.mk' (fun q => q.1 ∘ₗ (φ ∘ₗ π) - ∑ i, FramedDeformation.GreenbergWiles₄.CocycleScalarAnnihilation.smulEquivariantMap a Λ (q.2 i) ∘ₗ (Ψ i ∘ₗ c ∘ₗ π))
    fun q q' => LinearMap.ext fun v => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.comp_apply, LinearMap.sum_apply, FramedDeformation.GreenbergWiles₄.CocycleScalarAnnihilation.smulEquivariantMap_apply, add_smul,
        Finset.sum_add_distrib]
      abel

theorem differenceMap_apply (a : Γ →* Matrix ω ω Λ) {C A I : Type} [AddCommGroup C] [Module (IntegralGroupRing₂ Γ) C]
    [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A] [Fintype I] {m n : ℕ} (φ : A →ₗ[IntegralGroupRing₂ Γ] (Fin m → IntegralGroupRing₂ Γ))
    (π : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] A) (c : A →ₗ[IntegralGroupRing₂ Γ] C) (Ψ : I → C →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ) q v :
    Tm a φ π c Ψ q v = q.1 (φ (π v)) - ∑ i, q.2 i • Ψ i (c (π v)) := by
  simp [Tm, LinearMap.sum_apply, FramedDeformation.GreenbergWiles₄.CocycleScalarAnnihilation.smulEquivariantMap_apply]
end

end FramedDeformation.GreenbergWiles₄.EquivariantMapFormulas
end
end
section

open scoped Classical Matrix
open PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll

noncomputable section

theorem FramedDeformation.GreenbergWiles₄.ex2_holds : FramedDeformation.GreenbergWiles₄.SelmerAlgebraStatements.ExactnessDegreeTwo := by
  intro hH hP l N Γ _ _ 𝔅 Cb Kx _ _ _ _ _ _ C d ι Λ ω I _ _ _ _ _ a H Ω _ _ _ p κ s R χ e Ψ m n A _ _
    φ₀ c φ π t ρ ι' g β hT hR hK hl hN hRu hfix hχ hΨ hΦ hρ hg f hf
  have hl0 : 0 < l ^ N := pow_pos hT.prime.pos N
  have : Finite (MatrixActionModule a Λ) := inferInstanceAs (Finite (ω → Λ))
  have hk : ∀ x : MatrixActionModule a Λ, l ^ N • x = 0 := FramedDeformation.GreenbergWiles₄.CocycleScalarAnnihilation.kill a _ (by push_cast; exact hl)
  obtain ⟨Bp, h1, h2, h3, h4, h5⟩ := hP (l ^ N) Γ (MatrixActionModule a Λ) hl0 hk
  let bL := FramedDeformation.GreenbergWiles₄.CocycleScalarAnnihilation.smulEquivariantMap a Λ β
  let T := FramedDeformation.GreenbergWiles₄.EquivariantMapFormulas.Tm a φ π c Ψ
  have hmem : bL ∘ₗ f ∈ T.range := by
    refine h1 n _ _ fun z hz => ?_
    have hz1 : qm (l ^ N) (φ ∘ₗ π) ∘ₗ z = 0 := h2 m _ fun f'' => by
      rw [← h3]
      exact hz _ ⟨(f'', 0), LinearMap.ext fun v => by simp [T, FramedDeformation.GreenbergWiles₄.EquivariantMapFormulas.differenceMap_apply]⟩
    obtain ⟨Φ, hKC, hKV, hex⟩ :=
      (hH l N Γ 𝔅 Cb Kx C d ι m n A φ₀ c φ π (MatrixActionModule a Λ) H Ω p κ bL hT hR hK hk).2 z hz1
    have hKV' : ∀ i (u : Λ), ∃ c', χ i c' = 0 ∧
        IsNormValueAtFixedVector (M := MatrixActionModule a Λ) (l ^ N) C ι p κ Φ (s i) (u • e i) c' := by
      intro i u
      let e' : MatrixActionModule a Λ := u • e i
      let χ' : (Fin n → IntegralGroupRing₂ Γ) →+ ZMod (l ^ N) := (χ i).comp (c ∘ₗ π).toAddMonoidHom
      have he' : ∀ j, e' j = u * e i j := fun j => rfl
      have hfx : ∀ r ∈ Subgroup.zpowers (p (s i)), o r • e' = e' := fun r hr => by
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hr
        exact FramedDeformation.GreenbergWiles₄.EquivariantMapFormulas.fix_e a _ (e i) (hfix i) u e' he' k
      have hinv : ∀ r ∈ Subgroup.zpowers (p (s i)), ∀ x, χ' (o r • x) = χ' x := fun r hr x => by
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hr
        refine FramedDeformation.GreenbergWiles₄.EquivariantMapFormulas.inv_zpow _ χ' (fun x => ?_) k x
        change χ i (c (π (o (p (s i)) • x))) = χ i (c (π x))
        rw [map_smul π, map_smul c]
        exact hχ i _
      obtain ⟨y, hy1, hy2⟩ := h5 n (Subgroup.zpowers (p (s i))) (R i) χ' e'
        (FramedDeformation.GreenbergWiles₄.CocycleScalarAnnihilation.smulEquivariantMap a Λ u ∘ₗ (Ψ i ∘ₗ c ∘ₗ π)) z (hRu i) hfx hinv
        (FramedDeformation.GreenbergWiles₄.EquivariantMapFormulas.formula a (Ψ i) (χ i) (R i) (e i) (hΨ i) (c ∘ₗ π) u e' he')
      have hB : Bp n (FramedDeformation.GreenbergWiles₄.CocycleScalarAnnihilation.smulEquivariantMap a Λ u ∘ₗ (Ψ i ∘ₗ c ∘ₗ π)) z = 0 := by
        refine hz _ ⟨(0, -Pi.single i u), LinearMap.ext fun v => ?_⟩
        rw [FramedDeformation.GreenbergWiles₄.EquivariantMapFormulas.differenceMap_apply]
        simp [Pi.single_apply, FramedDeformation.GreenbergWiles₄.CocycleScalarAnnihilation.smulEquivariantMap_apply]
      exact ⟨c (π y), hy2.symm.trans hB,
        hKV (s i) e' y (hfx _ (Subgroup.mem_zpowers _)) hy1⟩
    obtain ⟨μ, hμ⟩ := hΦ Φ hKC hKV'
    obtain ⟨t', ht'⟩ := hex ⟨μ, hμ⟩
    rw [h4, ← ht']
    have h6 : q1 (l ^ N) π ∘ₗ t' = qm (l ^ N) g ∘ₗ (ι' ∘ₗ t') := by
      rw [hg]
      show _ = q1 (l ^ N) π ∘ₗ ((ρ ∘ₗ ι') ∘ₗ t')
      rw [hρ, LinearMap.id_comp]
    rw [h6, ← h3, hf, map_zero, AddMonoidHom.zero_apply]
  obtain ⟨q, hq⟩ := hmem
  refine ⟨q.1, q.2, fun v => ?_⟩
  have := (LinearMap.congr_fun hq v).symm
  rw [FramedDeformation.GreenbergWiles₄.EquivariantMapFormulas.differenceMap_apply] at this
  exact this

theorem FramedDeformation.GreenbergWiles₄.ex3_holds : FramedDeformation.GreenbergWiles₄.SelmerAlgebraStatements.ExactnessDegreeThree := by
  intro hH hP l N Γ _ _ 𝔅 Cb Kx _ _ _ _ _ _ C d ι Λ ω _ _ _ _ a H Ω _ _ _ p κ m n A _ _ φ₀ c φ π t ρ ι' g j β
    hT hR hK hl hN hμ hρ hg hj y
  have hl0 : 0 < l ^ N := pow_pos hT.prime.pos N
  have : Finite (MatrixActionModule a Λ) := inferInstanceAs (Finite (ω → Λ))
  have hk : ∀ x : MatrixActionModule a Λ, l ^ N • x = 0 := FramedDeformation.GreenbergWiles₄.CocycleScalarAnnihilation.kill a _ (by push_cast; exact hl)
  obtain ⟨Bp, h1, h2, h3, h4, -⟩ := hP (l ^ N) Γ (MatrixActionModule a Λ) hl0 hk
  let bL := FramedDeformation.GreenbergWiles₄.CocycleScalarAnnihilation.smulEquivariantMap a Λ β
  let U : AddSubgroup ((Fin t → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ) :=
    (AddMonoidHom.mk' (fun x : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ => x ∘ₗ g)
      fun x x' => LinearMap.ext fun _ => rfl).range
  have hmem : bL ∘ₗ y ∘ₗ j ∈ U := by
    refine h1 t U _ fun z hz => ?_
    have hz' : qm (l ^ N) g ∘ₗ z = 0 := h2 n _ fun f => by rw [← h3]; exact hz _ ⟨f, rfl⟩
    have hq : q1 (l ^ N) π ∘ₗ (ρ ∘ₗ z) = 0 := by rw [← LinearMap.comp_assoc, ← hg]; exact hz'
    have hT0 := (hH l N Γ 𝔅 Cb Kx C d ι m n A φ₀ c φ π (MatrixActionModule a Λ) H Ω p κ bL hT hR hK hk).1 (ρ ∘ₗ z) hq
      fun μ hμ' x => hμ μ hμ' x
    rw [h4, h3, hj]
    have : (ι' ∘ₗ ρ) ∘ₗ (z ∘ₗ bL) = ι' ∘ₗ ((ρ ∘ₗ z) ∘ₗ bL) := rfl
    rw [this, hT0, LinearMap.comp_zero, map_zero]
  obtain ⟨x, hx⟩ := hmem
  exact ⟨x, fun v => LinearMap.congr_fun hx v⟩

end
end
section

open scoped Classical Matrix
open PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll FramedDeformation.GreenbergWiles₄.SelmerAlgebraStatements

noncomputable section
namespace FramedDeformation.GreenbergWiles₄.SelmerEvaluationForms

theorem evalLem (hM : CoordinatesOfComposite) {Γ Λ ω : Type} [Group Γ] [CommRing Λ] [Fintype ω] [DecidableEq ω]
    (a : Γ →* Matrix ω ω Λ) {D : Type} [AddCommGroup D] [Module Λ D] {m : ℕ}
    (g : (Fin m → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a D) (y : Fin m → IntegralGroupRing₂ Γ) (w : ω) :
    g y w = ∑ q : Fin m × ω, groupRingActionMatrix a (y q.1) w q.2 • g (Pi.single q.1 1) q.2 := by
  have h := congrFun (hM Γ Λ ω a D 1 m ((LinearMap.proj (0 : Fin 1)).smulRight y) g) (0, w)
  simpa [homCoordinates, matrixMulVecModule, PrecompMatrix] using h

theorem surjective_mod_pow_of_surjective_mod {Γ : Type} [Group Γ] {A : Type} [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A] {n l : ℕ}
    (π : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] A) (h : ∀ a, ∃ p b, a = π p + l • b) (N : ℕ) :
    ∀ a, ∃ p b, a = π p + l ^ N • b := by
  induction N with
  | zero => intro a; exact ⟨0, a, by simp⟩
  | succ N ih =>
    intro a
    obtain ⟨p, b, rfl⟩ := ih a
    obtain ⟨p', b', rfl⟩ := h b
    exact ⟨p + l ^ N • p', b', by rw [map_add, map_nsmul, smul_add, pow_succ, mul_smul]; abel⟩

theorem evf_single_one {Λ J D : Type} [CommRing Λ] [AddCommGroup D] [Module Λ D] (x : J) (σ : J → D) :
    FramedDeformation.GreenbergWiles₄.evalFinsupp (Finsupp.single x (1 : Λ)) σ = σ x := by
  simp [FramedDeformation.GreenbergWiles₄.evalFinsupp, Finsupp.sum_single_index]

section
variable {Γ : Type} [Group Γ] {𝔅 Cb : Type} [AddCommGroup 𝔅] [Module (IntegralGroupRing₂ Γ) 𝔅] [AddCommGroup Cb]
  [Module (IntegralGroupRing₂ Γ) Cb] {C : Submodule (IntegralGroupRing₂ Γ) Cb} {Λ ω I : Type} [CommRing Λ] [Fintype ω] [DecidableEq ω]
  [Fintype I] {m : ℕ}

def selmerCoeffMatrix (a : Γ →* Matrix ω ω Λ) (Ψ : I → C →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ) (xb : 𝔅 → C) (fb : 𝔅 → Fin m → IntegralGroupRing₂ Γ) :
    (𝔅 × ω) ⊕ I → (Fin m × ω) ⊕ I → Λ :=
  Sum.elim (fun p => Sum.elim (fun q => -groupRingActionMatrix a (fb p.1 q.1) p.2 q.2) (fun i => Ψ i (xb p.1) p.2))
    (fun i j => if j = Sum.inr i then 1 else 0)

def selmerLinearForms (Λ ω I : Type) [CommRing Λ] (φ₀ : (Fin m → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] 𝔅) :
    (Fin m × ω) ⊕ I → ((𝔅 × ω) ⊕ I) →₀ Λ :=
  Sum.elim (fun q => Finsupp.single (Sum.inl (φ₀ (Pi.single q.1 1), q.2)) 1)
    (fun i => Finsupp.single (Sum.inr i) 1)

theorem part2 (hM : CoordinatesOfComposite) [Fintype Γ] {l : ℕ} {d : Cb →ₗ[IntegralGroupRing₂ Γ] 𝔅} (a : Γ →* Matrix ω ω Λ) {n : ℕ}
    {A : Type} [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A] {φ₀ : (Fin m → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] 𝔅} {c : A →ₗ[IntegralGroupRing₂ Γ] C}
    {φ : A →ₗ[IntegralGroupRing₂ Γ] (Fin m → IntegralGroupRing₂ Γ)} {π : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] A} (Ψ : I → C →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ)
    (hR : Res l C d φ₀ c φ π) (xb : 𝔅 → C) (fb : 𝔅 → Fin m → IntegralGroupRing₂ Γ)
    (hb : ∀ b, d (xb b : Cb) - φ₀ (fb b) = b) (D : Type) [AddCommGroup D] [Module Λ D]
    (σ : (𝔅 × ω) ⊕ I → D) (hσ : σ ∈ TateSelmerFunctor a C d (fun i c' j => Ψ i c' j) D) :
    (∀ x, ∑ j, dOne a φ π c Ψ x j • FramedDeformation.GreenbergWiles₄.evalFinsupp (selmerLinearForms Λ ω I φ₀ j) σ = 0) ∧
      ∀ b, σ b = ∑ j, selmerCoeffMatrix a Ψ xb fb b j • FramedDeformation.GreenbergWiles₄.evalFinsupp (selmerLinearForms Λ ω I φ₀ j) σ := by
  obtain ⟨X, hX1, hX2⟩ := hσ
  have ev : ∀ j, FramedDeformation.GreenbergWiles₄.evalFinsupp (selmerLinearForms Λ ω I φ₀ j) σ =
      Sum.elim (fun q => X (φ₀ (Pi.single q.1 1)) q.2) (fun i => σ (Sum.inr i)) j := by
    rintro (q | i) <;> simp [selmerLinearForms, evf_single_one, hX1]
  refine ⟨fun x => ?_, fun b => ?_⟩
  · obtain ⟨k, w⟩ := x
    have e1 := evalLem hM a (X ∘ₗ φ₀) (φ (π (Pi.single k 1))) w
    simp only [LinearMap.comp_apply] at e1
    rw [← hR.sq, hX2] at e1
    simp only [ev, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, dOne, PrecompMatrix, LinearMap.comp_apply]
    rw [← e1]
    simp [neg_smul, Finset.sum_neg_distrib]
  · rcases b with ⟨b, w⟩ | i
    · have hsub : ∀ u v : MatrixActionModule a D, (u - v) w = u w - v w := fun _ _ => rfl
      have e2 := congrArg (fun z => X z w) (hb b)
      simp only [map_sub, hsub, hX2] at e2
      have e3 := evalLem hM a (X ∘ₗ φ₀) (fb b) w
      simp only [LinearMap.comp_apply] at e3
      rw [e3] at e2
      simp only [ev, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, selmerCoeffMatrix, hX1, LinearMap.comp_apply,
        neg_smul, Finset.sum_neg_distrib]
      rw [← e2]; abel
    · simp [ev, selmerCoeffMatrix]
end

end FramedDeformation.GreenbergWiles₄.SelmerEvaluationForms
end
end
section

open scoped Classical Matrix
open PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll FramedDeformation.GreenbergWiles₄.SelmerAlgebraStatements

noncomputable section
namespace FramedDeformation.GreenbergWiles₄.SelmerCombinationMap

theorem smulComm {Γ Λ ω : Type} [Group Γ] [CommRing Λ] [Fintype ω] [DecidableEq ω]
    (a : Γ →* Matrix ω ω Λ) (r : IntegralGroupRing₂ Γ) (t : Λ) (v : MatrixActionModule a Λ) : r • (t • v) = t • (r • v) := by
  induction r using MonoidAlgebra.induction_on with
  | of g =>
    change o g • (t • v) = t • (o g • v)
    rw [MatrixActionModule.smul, MatrixActionModule.smul]
    funext i
    change ∑ x, a g i x • (t • v x) = t • ∑ x, a g i x • v x
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  | add f g hf hg => rw [add_smul, add_smul, hf, hg, smul_add]
  | smul k f hf => rw [smul_assoc, smul_assoc, hf, smul_comm]

theorem pow_smul_eq_zero_of_pow_eq_zero {Γ Λ ω : Type} [Group Γ] [CommRing Λ] [Fintype ω] [DecidableEq ω]
    (a : Γ →* Matrix ω ω Λ) {l N : ℕ} (hl : (l : Λ) ^ N = 0) (v : MatrixActionModule a Λ) : l ^ N • v = 0 := by
  funext w
  change (l ^ N) • v w = 0
  rw [nsmul_eq_mul]; simp [hl]

def tMap {Γ Λ ω I : Type} [Group Γ] [CommRing Λ] [Fintype ω] [DecidableEq ω] [Fintype I]
    (a : Γ →* Matrix ω ω Λ) {C : Type} [AddCommGroup C] [Module (IntegralGroupRing₂ Γ) C]
    (Ψ : I → C →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ) (η : I → Λ) : C →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ where
  toFun c' := ∑ i, η i • Ψ i c'
  map_add' x y := by simp [smul_add, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.smul_sum, smulComm]

theorem tMap_apply {Γ Λ ω I : Type} [Group Γ] [CommRing Λ] [Fintype ω] [DecidableEq ω] [Fintype I]
    (a : Γ →* Matrix ω ω Λ) {C : Type} [AddCommGroup C] [Module (IntegralGroupRing₂ Γ) C]
    (Ψ : I → C →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ) (η : I → Λ) (c' : C) (w : ω) :
    tMap a Ψ η c' w = ∑ i, Ψ i c' w * η i := by
  have h1 : (∑ i, η i • Ψ i c') w = ∑ i, (η i • Ψ i c') w :=
    Finset.sum_apply w Finset.univ (fun i => (η i • Ψ i c' : ω → Λ))
  change (∑ i, η i • Ψ i c') w = _
  rw [h1]
  exact Finset.sum_congr rfl fun i _ => by
    change η i * Ψ i c' w = Ψ i c' w * η i; exact mul_comm _ _

end FramedDeformation.GreenbergWiles₄.SelmerCombinationMap
end
end
section

open scoped Classical Matrix
open PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll FramedDeformation.GreenbergWiles₄.SelmerAlgebraStatements FramedDeformation.GreenbergWiles₄.SelmerEvaluationForms FramedDeformation.GreenbergWiles₄.SelmerCombinationMap

noncomputable section
namespace FramedDeformation.GreenbergWiles₄.SelmerDifferenceMaps

section
variable {Γ : Type} [Group Γ] {𝔅 Cb : Type} [AddCommGroup 𝔅] [Module (IntegralGroupRing₂ Γ) 𝔅] [AddCommGroup Cb]
  [Module (IntegralGroupRing₂ Γ) Cb] {C : Submodule (IntegralGroupRing₂ Γ) Cb} {Λ ω I : Type} [CommRing Λ] [Fintype ω]
  [DecidableEq ω] [Fintype I] {m : ℕ}

def pMap (d : Cb →ₗ[IntegralGroupRing₂ Γ] 𝔅) (φ₀ : (Fin m → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] 𝔅) : C × (Fin m → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] 𝔅 :=
  d ∘ₗ C.subtype ∘ₗ LinearMap.fst _ _ _ - φ₀ ∘ₗ LinearMap.snd _ _ _

theorem pMap_apply (d : Cb →ₗ[IntegralGroupRing₂ Γ] 𝔅) (φ₀ : (Fin m → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] 𝔅) (z : C × (Fin m → IntegralGroupRing₂ Γ)) :
    pMap d φ₀ z = d (z.1 : Cb) - φ₀ z.2 := rfl

def tT (a : Γ →* Matrix ω ω Λ) (Ψ : I → C →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ) (F : (Fin m → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ)
    (η : I → Λ) : C × (Fin m → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ :=
  tMap a Ψ η ∘ₗ LinearMap.fst _ _ _ - F ∘ₗ LinearMap.snd _ _ _

theorem tT_apply (a : Γ →* Matrix ω ω Λ) (Ψ : I → C →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ)
    (F : (Fin m → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ) (η : I → Λ) (z : C × (Fin m → IntegralGroupRing₂ Γ)) (w : ω) :
    tT a Ψ F η z w = ∑ i, Ψ i z.1 w * η i - F z.2 w := by
  rw [← tMap_apply]; rfl
end

theorem part1 (hM : CoordinatesOfComposite) (hC : HomCoordinatesBijective) {Γ : Type} [Group Γ] [Fintype Γ] {𝔅 Cb : Type}
    [AddCommGroup 𝔅] [Module (IntegralGroupRing₂ Γ) 𝔅] [AddCommGroup Cb] [Module (IntegralGroupRing₂ Γ) Cb] {C : Submodule (IntegralGroupRing₂ Γ) Cb}
    {d : Cb →ₗ[IntegralGroupRing₂ Γ] 𝔅} {Λ ω I : Type} [CommRing Λ] [Fintype ω] [DecidableEq ω] [Fintype I]
    (a : Γ →* Matrix ω ω Λ) {m n : ℕ} {A : Type} [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A]
    {φ₀ : (Fin m → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] 𝔅} {c : A →ₗ[IntegralGroupRing₂ Γ] C} {φ : A →ₗ[IntegralGroupRing₂ Γ] (Fin m → IntegralGroupRing₂ Γ)}
    {π : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] A} {l N : ℕ} (Ψ : I → C →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ)
    (hR : Res l C d φ₀ c φ π) (hl : (l : Λ) ^ N = 0) (xb : 𝔅 → C) (fb : 𝔅 → Fin m → IntegralGroupRing₂ Γ)
    (hb : ∀ b, d (xb b : Cb) - φ₀ (fb b) = b) (v : (Fin m × ω) ⊕ I → Λ)
    (hv : dOne a φ π c Ψ *ᵥ v = 0) :
    (fun b => ∑ j, selmerCoeffMatrix a Ψ xb fb b j • v j) ∈ TateSelmerFunctor a C d (fun i c' j => Ψ i c' j) Λ := by
  obtain ⟨F, hF⟩ := (hC Γ Λ ω a Λ m).2 (fun q => v (Sum.inl q))
  have hFq : ∀ q : Fin m × ω, F (Pi.single q.1 1) q.2 = v (Sum.inl q) := fun q => congrFun hF q
  have hFy : ∀ y w, F y w = ∑ q : Fin m × ω, groupRingActionMatrix a (y q.1) w q.2 * v (Sum.inl q) := by
    intro y w; rw [evalLem hM a F y w]
    exact Finset.sum_congr rfl fun q _ => by rw [hFq, smul_eq_mul]
  have hG0 : ∀ k : Fin n, tT a Ψ F (fun i => v (Sum.inr i))
      (c (π (Pi.single k 1)), φ (π (Pi.single k 1))) = 0 := by
    intro k; funext w
    have h := congrFun hv (k, w)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, dOne, Sum.elim_inl, Sum.elim_inr, PrecompMatrix,
      LinearMap.comp_apply, Pi.zero_apply, neg_mul, Finset.sum_neg_distrib] at h
    change tT a Ψ F (fun i => v (Sum.inr i)) _ w = 0
    rw [tT_apply, hFy]
    linear_combination -h
  have hG : tT a Ψ F (fun i => v (Sum.inr i)) ∘ₗ (c.prod φ) ∘ₗ π = 0 := by
    refine LinearMap.pi_ext' fun k => LinearMap.ext_ring ?_
    simpa using hG0 k
  have hA : ∀ x : A, tT a Ψ F (fun i => v (Sum.inr i)) (c x, φ x) = 0 := by
    intro x
    obtain ⟨p, b, rfl⟩ := surjective_mod_pow_of_surjective_mod π hR.existsEqAddSmul₂ N x
    have h1 : tT a Ψ F (fun i => v (Sum.inr i)) (c (π p), φ (π p)) = 0 := LinearMap.congr_fun hG p
    have h2 : tT a Ψ F (fun i => v (Sum.inr i)) (c (l ^ N • b), φ (l ^ N • b)) = 0 := by
      rw [map_nsmul, map_nsmul, ← Prod.smul_mk, map_nsmul]; exact pow_smul_eq_zero_of_pow_eq_zero a hl _
    rw [map_add, map_add, ← Prod.mk_add_mk, map_add, h1, h2, add_zero]
  have hker : LinearMap.ker (pMap (C := C) d φ₀) ≤ LinearMap.ker (tT a Ψ F (fun i => v (Sum.inr i))) := by
    rintro ⟨x, y⟩ hz
    rw [LinearMap.mem_ker, pMap_apply, sub_eq_zero] at hz
    obtain ⟨z, rfl, rfl⟩ := hR.ex x y hz
    exact hA z
  have hPs : Function.Surjective (pMap (C := C) d φ₀) := fun b => ⟨(xb b, fb b), hb b⟩
  obtain ⟨X, hXP⟩ : ∃ X : 𝔅 →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ,
      ∀ z, X (pMap d φ₀ z) = tT a Ψ F (fun i => v (Sum.inr i)) z := by
    refine ⟨(LinearMap.ker (pMap (C := C) d φ₀)).liftQ _ hker ∘ₗ
      ((pMap (C := C) d φ₀).quotKerEquivOfSurjective hPs).symm.toLinearMap, fun z => ?_⟩
    have : ((pMap (C := C) d φ₀).quotKerEquivOfSurjective hPs).symm (pMap d φ₀ z) =
        Submodule.Quotient.mk z := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, this, Submodule.liftQ_apply]
  refine ⟨X, fun b w => ?_, fun c' w => ?_⟩
  · have e := congrArg (fun u : MatrixActionModule a Λ => u w) (hXP (xb b, fb b))
    have hP : pMap (C := C) d φ₀ (xb b, fb b) = b := hb b
    simp only [hP, tT_apply, hFy] at e
    rw [e]
    simp only [Fintype.sum_sum_type, selmerCoeffMatrix, Sum.elim_inl, Sum.elim_inr, smul_eq_mul, neg_mul,
      Finset.sum_neg_distrib]
    ring
  · have e := congrArg (fun u : MatrixActionModule a Λ => u w) (hXP (c', 0))
    have hz0 : (0 : MatrixActionModule a Λ) w = 0 := rfl
    simp only [pMap_apply, map_zero, sub_zero, tT_apply] at e
    rw [hz0, sub_zero] at e
    rw [e]
    simp [selmerCoeffMatrix, Fintype.sum_sum_type]

end FramedDeformation.GreenbergWiles₄.SelmerDifferenceMaps
end
end
section

open scoped Classical Matrix
open PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll FramedDeformation.GreenbergWiles₄.SelmerAlgebraStatements FramedDeformation.GreenbergWiles₄.SelmerEvaluationForms FramedDeformation.GreenbergWiles₄.SelmerDifferenceMaps

theorem FramedDeformation.GreenbergWiles₄.selmerEqKerDifferential_holds (hM : CoordinatesOfComposite) (hC : HomCoordinatesBijective) : SelmerEqKerDifferential := by
  intro l N Γ _ _ 𝔅 Cb _ _ _ _ C d Λ ω I _ _ _ _ a m n A _ _ φ₀ c φ π Ψ hR hl
  choose xb fb hb using hR.onto
  exact ⟨selmerCoeffMatrix a Ψ xb fb, selmerLinearForms Λ ω I φ₀, fun v hv => part1 hM hC a Ψ hR hl xb fb hb v hv,
    fun D _ _ _ σ hσ => part2 hM a Ψ hR xb fb hb D σ hσ⟩

end
section

open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A NumberField PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.SplittingFieldTranslation IsDedekindDomain

noncomputable section
namespace FramedDeformation.GreenbergWiles₄
namespace FrobeniusStabilizer

theorem frob_mem {l : ℕ} (E : Dat l) {P : Ideal Zb} (hP : P.IsMaximal) {φ : Gal E.F}
    (hφ : IsFrob E.F P φ) : E.p φ ∈ MulAction.stabilizer E.Γ (IsPerfectModEll.ptK E P hP) := by
  have : P.IsMaximal := hP
  have hd : (φ : G) • P = P := MulAction.mem_stabilizer_iff.1 (frob_Dec hφ)
  rw [MulAction.mem_stabilizer_iff, IsPerfectModEll.smul_pt]
  exact IsPerfectModEll.pt_congr E _ _ hd

theorem stab_le {l : ℕ} (E : Dat l) {P : Ideal Zb} (hP : P.IsMaximal) {φ : Gal E.F}
    (hO : Out E.F E.T P) (hφ : IsFrob E.F P φ) :
    MulAction.stabilizer E.Γ (IsPerfectModEll.ptK E P hP) ≤ Subgroup.zpowers (E.p φ) := by
  intro δ hδ
  obtain ⟨s, hs⟩ := E.p_surj δ
  have e1 := MulAction.mem_stabilizer_iff.1 hδ
  rw [← hs, IsPerfectModEll.smul_pt] at e1
  obtain ⟨κ, hκ, e2⟩ := IsPerfectModEll.pt_same E _ _ e1
  let t : Gal E.F := ⟨κ, IsPerfectModEll.gal_le hκ⟩ * s
  have htD : (t : G) ∈ AutomorphyLiftingStatement.loc E.F P := ⟨by
    change ((κ * s : G)) • P = P
    rw [mul_smul]; exact e2.symm, t.2⟩
  have hpt : E.p t = δ := by
    rw [map_mul, (E.p_one (g := ⟨κ, IsPerfectModEll.gal_le hκ⟩)).2 hκ, one_mul, hs]
  obtain ⟨a, σ, u, hσ, hu, huK, e⟩ := (LocalLiftingRing.unr E.F P φ E.tr.1 hP hφ).1 E.K E.fd t htD
  have hσK : σ ∈ Gal E.K := E.unr P hP hO hσ
  have e3 : t = ⟨σ, hσ.2⟩ * φ ^ a * ⟨u, hu.2⟩ := Subtype.ext (by simpa using e)
  refine ⟨(a : ℤ), ?_⟩
  rw [← hpt, e3, map_mul, map_mul, (E.p_one (g := ⟨σ, hσ.2⟩)).2 hσK,
    (E.p_one (g := ⟨u, hu.2⟩)).2 huK, one_mul, mul_one, map_pow]
  exact zpow_natCast _ _

end FrobeniusStabilizer

end FramedDeformation.GreenbergWiles₄
end
end
section

open scoped NumberField Pointwise Classical WithZeroTopology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A NumberField PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.SplittingFieldTranslation IsDedekindDomain

noncomputable section
namespace FramedDeformation.GreenbergWiles₄
namespace FrobeniusValuation

theorem natCast_pow_notMem {l : ℕ} (E : Dat l) {P : Ideal Zb} (hP : P.IsMaximal) (hO : Out E.F E.T P) (N : ℕ) :
    ((l ^ N : ℕ) : Zb) ∉ P := by
  rw [Nat.cast_pow]
  exact fun h => E.ell P hP hO (hP.isPrime.mem_of_pow_mem N h)

theorem q_mod {l N : ℕ} (E : Dat l) {P : Ideal Zb} (hP : P.IsMaximal) {φ : Gal E.F}
    (hO : Out E.F E.T P) (hc : AutomorphyLiftingStatement.loc E.F P ≤ Gal (cyc (l ^ (N + 2)))) (hφ : IsFrob E.F P φ) :
    l ^ N ∣ GaloisComparison.qq E.F P - 1 := by
  have : P.IsMaximal := hP
  have : NeZero (l ^ N) := ⟨pow_ne_zero _ E.prime.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (l ^ N)
  have h1 : ζ ^ (l ^ (N + 2)) = 1 := by
    rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow]
  have hmem : ζ ∈ cyc (l ^ (N + 2)) := IntermediateField.subset_adjoin _ _ h1
  have hloc : (φ : G) ∈ AutomorphyLiftingStatement.loc E.F P := ⟨frob_Dec hφ, hφ.1⟩
  have h2 : (φ : G) ζ = ζ := (IntermediateField.mem_fixingSubgroup_iff _ _).1 (hc hloc) ζ hmem
  have h3 := frob_root (natCast_pow_notMem E hP hO N) hζ.pow_eq_one hφ
  rw [h2] at h3
  have hq : 1 ≤ GaloisComparison.qq E.F P := (one_lt_residueCard₁₃ E.F P).le
  apply hζ.dvd_of_pow_eq_one
  have h4 : ζ ^ (GaloisComparison.qq E.F P - 1) * ζ = ζ := by
    rw [← pow_succ, Nat.sub_add_cancel hq]; exact h3.symm
  exact mul_eq_right₀ (hζ.ne_zero (NeZero.ne _)) |>.1 h4


theorem int_sub {l : ℕ} (E : Dat l) {P : Ideal Zb} (hP : P.IsMaximal) {φ : Gal E.F}
    (hφ : IsFrob E.F P φ) (a : 𝓞 E.K) :
    Valued.v (algebraMap E.K (FinitePlaceCompletion (IsPerfectModEll.ptK E P hP)) ((E.p φ).1 (a : E.K) - (a : E.K) ^ GaloisComparison.qq E.F P)) < 1 := by
  let y : 𝓞 E.K := RingOfIntegers.mapRingHom (E.p φ).1.toRingHom a - a ^ GaloisComparison.qq E.F P
  have hy : ((y : 𝓞 E.K) : E.K) = (E.p φ).1 (a : E.K) - (a : E.K) ^ GaloisComparison.qq E.F P := by
    simp [y]
  rw [← hy, val_alg, HeightOneSpectrum.valuation_lt_one_iff_mem]
  change algebraMap (𝓞 E.K) Zb y ∈ P
  have e : algebraMap (𝓞 E.K) Zb y = (φ : G) • algebraMap (𝓞 E.K) Zb a - (algebraMap (𝓞 E.K) Zb a) ^ GaloisComparison.qq E.F P := by
    have h1 : algebraMap (𝓞 E.K) Zb (RingOfIntegers.mapRingHom (E.p φ).1.toRingHom a) =
        (φ : G) • algebraMap (𝓞 E.K) Zb a := RingOfIntegers.ext (E.p_val φ (a : E.K))
    simp only [y, map_sub, map_pow, h1]
  rw [e]; exact hφ.2 _

theorem val_f {l : ℕ} (E : Dat l) {P : Ideal Zb} (hP : P.IsMaximal) {φ : Gal E.F}
    (hφ : IsFrob E.F P φ) {f : FinitePlaceCompletion (IsPerfectModEll.ptK E P hP) →+* FinitePlaceCompletion (IsPerfectModEll.ptK E P hP)}
    (hf : Ex (E.p φ).1.toRingHom f) (x : FinitePlaceCompletion (IsPerfectModEll.ptK E P hP)) : Valued.v (f x) = Valued.v x := by
  have hs : (E.p φ)⁻¹ • IsPerfectModEll.ptK E P hP = IsPerfectModEll.ptK E P hP :=
    inv_smul_eq_iff.2 (MulAction.mem_stabilizer_iff.1 (FrobeniusStabilizer.frob_mem E hP hφ)).symm
  refine dense_ext (f := fun x => Valued.v (f x)) (g := Valued.v) ((cont_val _).comp hf.1) (cont_val _)
    (fun a => ?_) x
  change Valued.v (f (algebraMap E.K _ a)) = _
  rw [hf.2, val_alg, val_alg]
  have := E.val_smul (E.p φ)⁻¹ (IsPerfectModEll.ptK E P hP) a
  rw [hs, inv_inv] at this
  exact this.symm

theorem frob_val {l : ℕ} (E : Dat l) {P : Ideal Zb} (hP : P.IsMaximal) {φ : Gal E.F}
    (hφ : IsFrob E.F P φ) {f : FinitePlaceCompletion (IsPerfectModEll.ptK E P hP) →+* FinitePlaceCompletion (IsPerfectModEll.ptK E P hP)}
    (hf : Ex (E.p φ).1.toRingHom f) (b : FinitePlaceCompletion (IsPerfectModEll.ptK E P hP)) (hb : Valued.v b ≤ 1) :
    Valued.v (f b - b ^ GaloisComparison.qq E.F P) < 1 := by
  obtain ⟨a, ha⟩ := AutomorphyLiftingStatement.approx_int _ b hb
  set A := algebraMap E.K (FinitePlaceCompletion (IsPerfectModEll.ptK E P hP)) (a : E.K) with hA
  set q := GaloisComparison.qq E.F P
  have hA1 : Valued.v A ≤ 1 := by
    rw [← sub_add_cancel A b]
    exact Valuation.map_add_le _ ha.le hb
  have e : f b - b ^ q = f (b - A) + (f A - A ^ q) + (A - b) * ∑ i ∈ Finset.range q, A ^ i * b ^ (q - 1 - i) := by
    rw [mul_comm (A - b), geom_sum₂_mul, map_sub]; ring
  have h1 : Valued.v (f (b - A)) < 1 := by
    rw [val_f E hP hφ hf, ← Valuation.map_neg, neg_sub]; exact ha
  have h2 : Valued.v (f A - A ^ q) < 1 := by
    rw [hA, hf.2, ← map_pow, ← map_sub]; exact int_sub E hP hφ a
  have h3 : Valued.v ((A - b) * ∑ i ∈ Finset.range q, A ^ i * b ^ (q - 1 - i)) < 1 := by
    rw [Valuation.map_mul]
    have hs : Valued.v (∑ i ∈ Finset.range q, A ^ i * b ^ (q - 1 - i)) ≤ 1 :=
      Valuation.map_sum_le _ fun i _ => by
        rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
        exact mul_le_one' (pow_le_one' hA1 _) (pow_le_one' hb _)
    calc _ ≤ Valued.v (A - b) * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact ha
  rw [e]
  exact Valuation.map_add_lt _ (Valuation.map_add_lt _ h1 h2) h3

end FrobeniusValuation
end FramedDeformation.GreenbergWiles₄
end
end
section

open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A NumberField PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.SplittingFieldTranslation IsDedekindDomain

noncomputable section
namespace FramedDeformation.GreenbergWiles₄

theorem stab_holds : TameCharacterStatements.Stab := by
  intro l E P hP φ hO hφ
  refine le_antisymm (FrobeniusStabilizer.stab_le E hP hO hφ) ?_
  exact (Subgroup.zpowers_le).2 (FrobeniusStabilizer.frob_mem E hP hφ)

theorem inv_holds (h : TameCharacterStatements.Hens) : TameCharacterStatements.Inv := by
  intro l N E P hP φ hN hO hc hφ f hf b hb
  obtain ⟨m, hm⟩ := FrobeniusValuation.q_mod E hP hO hc hφ
  set q := GaloisComparison.qq E.F P with hq
  have hq1 : 1 ≤ q := (one_lt_residueCard₁₃ E.F P).le
  have hb1 : Valued.v (b : FinitePlaceCompletion (IsPerfectModEll.ptK E P hP)) = 1 := mem_completionUnits_iff_valued.1 hb
  let c : (FinitePlaceCompletion (IsPerfectModEll.ptK E P hP))ˣ := un f b * (b ^ q)⁻¹
  have hc1 : Valued.v ((c : FinitePlaceCompletion (IsPerfectModEll.ptK E P hP)) - 1) < 1 := by
    have e : (c : FinitePlaceCompletion (IsPerfectModEll.ptK E P hP)) - 1 = (f b - (b : FinitePlaceCompletion (IsPerfectModEll.ptK E P hP)) ^ q) * (((b ^ q)⁻¹ : (FinitePlaceCompletion (IsPerfectModEll.ptK E P hP))ˣ) : FinitePlaceCompletion (IsPerfectModEll.ptK E P hP)) := by
      have : ((b ^ q : (FinitePlaceCompletion (IsPerfectModEll.ptK E P hP))ˣ) : FinitePlaceCompletion (IsPerfectModEll.ptK E P hP)) * (((b ^ q)⁻¹ : (FinitePlaceCompletion (IsPerfectModEll.ptK E P hP))ˣ) : FinitePlaceCompletion (IsPerfectModEll.ptK E P hP)) = 1 := Units.mul_inv _
      simp only [c, Units.val_mul, Units.val_pow_eq_pow_val] at this ⊢
      rw [sub_mul, this]; rfl
    rw [e, Valuation.map_mul]
    have hv : Valued.v (((b ^ q)⁻¹ : (FinitePlaceCompletion (IsPerfectModEll.ptK E P hP))ˣ) : FinitePlaceCompletion (IsPerfectModEll.ptK E P hP)) = 1 := by
      rw [Units.val_inv_eq_inv_val, map_inv₀, Units.val_pow_eq_pow_val, map_pow, hb1, one_pow, inv_one]
    rw [hv, mul_one]
    exact FrobeniusValuation.frob_val E hP hφ hf _ hb1.le
  have hL : ((l ^ N : ℕ) : 𝓞 E.K) ∉ (IsPerfectModEll.ptK E P hP).asIdeal := fun hm' => by
    have : algebraMap (𝓞 E.K) Zb ((l ^ N : ℕ) : 𝓞 E.K) ∈ P := hm'
    rw [map_natCast] at this
    exact FrobeniusValuation.natCast_pow_notMem E hP hO N this
  obtain ⟨z, hz⟩ := h E.K (IsPerfectModEll.ptK E P hP) (l ^ N) (pow_pos E.prime.pos N) hL c hc1
  refine ⟨b ^ m * z, ?_⟩
  have e1 : un f b = c * b ^ q := by simp [c]
  have e2 : b ^ q = b * (b ^ m) ^ (l ^ N) := by
    rw [← pow_mul, mul_comm m, ← hm, ← pow_succ', Nat.sub_add_cancel hq1]
  rw [e1, e2, hz, mul_pow, mul_comm, mul_assoc]

end FramedDeformation.GreenbergWiles₄

end
end
section

open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A NumberField PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.SplittingFieldTranslation IsDedekindDomain

noncomputable section
namespace FramedDeformation.GreenbergWiles₄
namespace ReciprocityLocalUnits
variable {l : ℕ} {E : Dat l}

abbrev xP (E : Dat l) (P : Ideal Zb) (hP : P.IsMaximal) : Pt := ptP E.K E.fd P hP

theorem reciprocity_mem_units_of_mem_inertia (P : Ideal Zb) (hP : P.IsMaximal) (w : (xP E P hP).W) (hw : (w : G) ∈ LocalInertiaGroup E.K P) :
    weilReciprocityMap (xP E P hP) w ∈ CompletionUnits (IsPerfectModEll.ptK E P hP) := by
  have e := ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity (xP E P hP) w
  have d := (isDeg_deg w.2).uniq (isDeg_zero.2 hw)
  rw [d, neg_zero] at e
  exact e

theorem mem_II_of_recL_mem_OU (P : Ideal Zb) (hP : P.IsMaximal) (w : (xP E P hP).W)
    (h : weilReciprocityMap (xP E P hP) w ∈ CompletionUnits (IsPerfectModEll.ptK E P hP)) : (w : G) ∈ LocalInertiaGroup E.K P := by
  have e := ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity (xP E P hP) w
  have h0 : od (weilReciprocityMap (xP E P hP) w) = 0 := h
  have e2 : -deg (xP E P hP).k (xP E P hP).P (w : G) = 0 := e.symm.trans h0
  have h2 := isDeg_deg w.2
  rw [show deg (xP E P hP).k (xP E P hP).P (w : G) = 0 by omega] at h2
  exact isDeg_zero.1 h2

def uT (P : Ideal Zb) (hP : P.IsMaximal) : LocalInertiaGroup E.K P →* CompletionUnits (IsPerfectModEll.ptK E P hP) where
  toFun g := ⟨weilReciprocityMap (xP E P hP) ⟨g, localInertiaGroup_le_weilGroup g.2⟩, reciprocity_mem_units_of_mem_inertia P hP _ g.2⟩
  map_one' := Subtype.ext (map_one (weilReciprocityMap (xP E P hP)))
  map_mul' a b := Subtype.ext (map_mul (weilReciprocityMap (xP E P hP)) ⟨a, localInertiaGroup_le_weilGroup a.2⟩ ⟨b, localInertiaGroup_le_weilGroup b.2⟩)

def fT (P : Ideal Zb) (hP : P.IsMaximal) {L : ℕ} (χ : CompletionUnits (IsPerfectModEll.ptK E P hP) →* Multiplicative (ZMod L))
    (g : G) : Multiplicative (ZMod L) :=
  if h : g ∈ LocalInertiaGroup E.K P then (χ (uT P hP ⟨g, h⟩))⁻¹ else 1

theorem fT_eq_inv_of_mem_II (P : Ideal Zb) (hP : P.IsMaximal) {L : ℕ} (χ : CompletionUnits (IsPerfectModEll.ptK E P hP) →* Multiplicative (ZMod L))
    {g : G} (h : g ∈ LocalInertiaGroup E.K P) : fT P hP χ g = (χ (uT P hP ⟨g, h⟩))⁻¹ := dif_pos h

end ReciprocityLocalUnits
end FramedDeformation.GreenbergWiles₄
end
end
section

open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A NumberField PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.SplittingFieldTranslation IsDedekindDomain

noncomputable section
namespace FramedDeformation.GreenbergWiles₄
namespace TameGeneratorReciprocity

open ReciprocityLocalUnits

theorem tau_core (h : TameCharacterStatements.Hens) : TameCharacterStatements.Tau := by
  intro l N E O P hP τ hN hout hτ χ hχs hχ
  have hl := E.prime
  have : NeZero (l ^ N) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hK : (τ : G) ∈ Gal E.K := E.unr P hP hout hτ.1
  have hII : (τ : G) ∈ LocalInertiaGroup E.K P := ⟨hτ.1.1, hK⟩
  let wτ : (xP E P hP).W := ⟨τ, localInertiaGroup_le_weilGroup hII⟩
  have hlv : ((l ^ N : ℕ) : 𝓞 E.K) ∉ (IsPerfectModEll.ptK E P hP).asIdeal := by
    intro hm
    rw [Nat.cast_pow] at hm
    exact E.ell P hP hout ((CharactersWithLocalConditions.nat_mem_under E.K P l).1
      ((IsPerfectModEll.ptK E P hP).isPrime.mem_of_pow_mem N hm))
  have hHom : IsHom (Ine P ⊓ Gal E.F) (fT P hP χ) := by
    intro a ha c hc
    have ha' : a ∈ LocalInertiaGroup E.K P := ⟨ha.1, E.unr P hP hout ha⟩
    have hc' : c ∈ LocalInertiaGroup E.K P := ⟨hc.1, E.unr P hP hout hc⟩
    rw [fT_eq_inv_of_mem_II P hP χ ha', fT_eq_inv_of_mem_II P hP χ hc', fT_eq_inv_of_mem_II P hP χ (mul_mem ha' hc'),
      show (⟨a * c, mul_mem ha' hc'⟩ : LocalInertiaGroup E.K P) = ⟨a, ha'⟩ * ⟨c, hc'⟩ from rfl, map_mul, map_mul, mul_inv]
  have hexp : (WithZero.exp (-1 : ℤ) : WithZero (Multiplicative ℤ)) < 1 := by
    rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num)
  have hSm : LocalLiftingRing.Sm (Ine P ⊓ Gal E.F) (fT P hP χ) := by
    obtain ⟨M, hM, hMs⟩ := rec_small (x := xP E P hP) ClassFieldsTheory.classFieldTheory_of_reciprocity (isOpen_principalUnits₃ (IsPerfectModEll.ptK E P hP) (-1))
    refine ⟨M, hM, fun g hg hgM => ?_⟩
    have hg' : g ∈ LocalInertiaGroup E.K P := ⟨hg.1, E.unr P hP hout hg⟩
    rw [fT_eq_inv_of_mem_II P hP χ hg']
    have hpu := hMs ⟨g, localInertiaGroup_le_weilGroup hg'⟩ hg' hgM
    obtain ⟨z, hz⟩ := h E.K (IsPerfectModEll.ptK E P hP) (l ^ N) (pow_pos hl.pos N) hlv
      ((uT P hP ⟨g, hg'⟩ : CompletionUnits (IsPerfectModEll.ptK E P hP)) : (FinitePlaceCompletion (IsPerfectModEll.ptK E P hP))ˣ) (lt_of_le_of_lt hpu.2 hexp)
    rw [hχ _ ⟨z, hz⟩, inv_one]
  have hcard : Nat.card (Multiplicative (ZMod (l ^ N))) = l ^ N :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _)
  have htor : ∀ g ∈ Ine P ⊓ Gal E.F, ∃ a : ℕ, fT P hP χ g ^ l ^ a = 1 := fun g _ =>
    ⟨N, by have := pow_card_eq_one' (G := Multiplicative (ZMod (l ^ N))) (x := fT P hP χ g); rwa [hcard] at this⟩
  have key := hτ.2 (Multiplicative (ZMod (l ^ N))) (fT P hP χ) hHom hSm htor
  have hbm : weilReciprocityMap (xP E P hP) wτ⁻¹ ∈ CompletionUnits (IsPerfectModEll.ptK E P hP) :=
    reciprocity_mem_units_of_mem_inertia P hP wτ⁻¹ (inv_mem hII)
  let b : CompletionUnits (IsPerfectModEll.ptK E P hP) := ⟨weilReciprocityMap (xP E P hP) wτ⁻¹, hbm⟩
  have hfτ : fT P hP χ (τ : G) = χ b := by
    rw [fT_eq_inv_of_mem_II P hP χ hII, ← map_inv]
    exact congrArg χ (Subtype.ext (map_inv (weilReciprocityMap (xP E P hP)) wτ).symm)
  refine ⟨b, ?_, fun c => ?_⟩
  · have e1 : localArtinMap₂ (xP E P hP) (weilReciprocityMap (xP E P hP) wτ⁻¹) = toAb (weilGroupInclusion (xP E P hP) wτ) := by
      rw [localArtinMap_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity (xP E P hP), map_inv, inv_inv]
    have e2 := (globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr E.K).2.1 (IsPerfectModEll.ptK E P hP) P hP rfl (weilReciprocityMap (xP E P hP) wτ⁻¹) _
      (weilGroupInclusion (xP E P hP) wτ) (isLocalIdeleAtFinitePlace_localIdele _ _) e1
    rw [IsPerfectModEll.r_of O τ hK]
    refine GroupRingModuleOfAction.ext ?_
    rw [O.hΦ, GroupRingModuleOfAction.val_mk, GroupRingModuleOfAction.val_mk]
    have e3 : ((1, (atI (IsPerfectModEll.ptK E P hP) (b : (FinitePlaceCompletion (IsPerfectModEll.ptK E P hP))ˣ)).2) : IdeleGroup₄ E.K) =
        atI (IsPerfectModEll.ptK E P hP) (weilReciprocityMap (xP E P hP) wτ⁻¹) :=
      Prod.ext (isLocalIdeleAtFinitePlace_localIdele (IsPerfectModEll.ptK E P hP) (weilReciprocityMap (xP E P hP) wτ⁻¹)).1.symm rfl
    rw [e3, e2]; rfl
  · obtain ⟨w0, hw0⟩ := rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity (xP E P hP) (c : (FinitePlaceCompletion (IsPerfectModEll.ptK E P hP))ˣ)
    have hc : weilReciprocityMap (xP E P hP) w0 ∈ CompletionUnits (IsPerfectModEll.ptK E P hP) := hw0 ▸ c.2
    have hg := mem_II_of_recL_mem_OU P hP w0 hc
    have hmem : (w0 : G) ∈ Ine P ⊓ Gal E.F := ⟨hg.1, IsPerfectModEll.gal_le (E := E) hg.2⟩
    have k1 := key (w0 : G) hmem
    rw [hfτ, fT_eq_inv_of_mem_II P hP χ hg] at k1
    have e4 : uT P hP ⟨(w0 : G), hg⟩ = c := Subtype.ext hw0
    rw [e4] at k1
    have k2 := inv_mem k1
    rw [inv_inv] at k2
    obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.2 k2
    exact ⟨k, hk.symm⟩

end TameGeneratorReciprocity
end FramedDeformation.GreenbergWiles₄
end
end
section

theorem FramedDeformation.GreenbergWiles₄.tau_holds (h : FramedDeformation.GreenbergWiles₄.TameCharacterStatements.Hens) : FramedDeformation.GreenbergWiles₄.TameCharacterStatements.Tau := FramedDeformation.GreenbergWiles₄.TameGeneratorReciprocity.tau_core h

end
section

open scoped Matrix

noncomputable section
namespace FramedDeformation.GreenbergWiles₄.ComplexRankInequality

section
variable {A : Type} [CommRing A]

theorem kr {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Finite M]
    [Finite N] (f : M →ₗ[A] N) (P : Submodule A M) :
    Nat.card P = Nat.card (P ⊓ LinearMap.ker f : Submodule A M) * Nat.card (P.map f) := by
  have e1 : Nat.card P = Nat.card (LinearMap.ker (f.domRestrict P)) *
      Nat.card (LinearMap.range (f.domRestrict P)) := by
    rw [← Nat.card_congr (f.domRestrict P).quotKerEquivRange.toEquiv]
    exact Submodule.card_eq_card_quotient_mul_card (LinearMap.ker (f.domRestrict P))
  have e2 : Nat.card (LinearMap.ker (f.domRestrict P)) =
      Nat.card (P ⊓ LinearMap.ker f : Submodule A M) := by
    refine Nat.card_congr ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩, fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩, ?_, ?_⟩
    · intro x; rfl
    · intro x; rfl
  rw [e1, e2, LinearMap.range_domRestrict]

theorem cle {M : Type} [AddCommGroup M] [Module A M] [Finite M] {P Q : Submodule A M} (h : P ≤ Q) :
    Nat.card P ≤ Nat.card Q :=
  Nat.card_le_card_of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

def mu (n : Type) (a : A) : (n → A) →ₗ[A] (n → A) := a • LinearMap.id

theorem mu_apply (n : Type) (a : A) (x : n → A) (i : n) : mu n a x i = a * x i := rfl

theorem card_ker (n : Type) [Fintype n] [Finite A] (a : A) :
    Nat.card (LinearMap.ker (mu n a)) = Nat.card {x : A // a * x = 0} ^ Fintype.card n := by
  have e : Nat.card (LinearMap.ker (mu n a)) = Nat.card {x : n → A // ∀ i, a * x i = 0} := by
    refine Nat.card_congr ⟨fun x => ⟨x.1, fun i => congrFun x.2 i⟩, fun x => ⟨x.1, funext x.2⟩, ?_, ?_⟩
    · intro x; rfl
    · intro x; rfl
  rw [e, Nat.card_congr (Equiv.subtypePiEquivPi (p := fun _ x => a * x = 0)), Nat.card_fun,
    Nat.card_eq_fintype_card (α := n)]

variable [Finite A] {w c : A}

theorem key {n m : Type} [Fintype n] [Fintype m] (hk : ∀ x : A, c * x = 0 ↔ w ∣ x)
    (d : (n → A) →ₗ[A] (m → A)) :
    Nat.card (LinearMap.range d ⊓ LinearMap.ker (mu m w) : Submodule A (m → A)) *
      Nat.card ((LinearMap.ker d).map (mu n c)) = Nat.card {x : A // w * x = 0} ^ Fintype.card n := by
  set K := LinearMap.ker d
  set K' : Submodule A (n → A) := (LinearMap.ker (mu m w)).comap d
  set Z : Submodule A (n → A) := K ⊓ LinearMap.ker (mu n c)
  have hKK : K ≤ K' := by
    intro x hx
    have : d x = 0 := hx
    simp [K', this]
  have a1 : Nat.card K = Nat.card Z * Nat.card (K.map (mu n c)) := kr _ _
  have a2 : Nat.card K' = Nat.card K * Nat.card (LinearMap.range d ⊓ LinearMap.ker (mu m w) :
      Submodule A (m → A)) := by
    have h := kr d K'
    have e1 : K' ⊓ LinearMap.ker d = K := inf_eq_right.2 hKK
    have e2 : K'.map d = LinearMap.range d ⊓ LinearMap.ker (mu m w) := by
      rw [Submodule.map_comap_eq]
    rw [h, e1, e2]
  have a3 : Nat.card K' = Nat.card (LinearMap.ker (mu n w)) * Nat.card Z := by
    have h := kr (mu n w) K'
    have hle : LinearMap.ker (mu n w) ≤ K' := by
      intro x hx
      have hx' : w • x = 0 := hx
      have : mu m w (d x) = 0 := by
        change w • d x = 0
        rw [← map_smul, hx', map_zero]
      exact this
    have e1 : K' ⊓ LinearMap.ker (mu n w) = LinearMap.ker (mu n w) := inf_eq_right.2 hle
    have e2 : K'.map (mu n w) = Z := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨?_, ?_⟩
        · have : mu m w (d x) = 0 := hx
          change d (w • x) = 0
          rw [map_smul]; exact this
        · change c • w • x = 0
          funext i
          exact (hk _).2 ⟨x i, by simp⟩ 
      · rintro ⟨h1, h2⟩
        have h3 : ∀ i, w ∣ y i := fun i => (hk _).1 (congrFun h2 i)
        choose x hx using h3
        have hy : y = w • x := funext hx
        refine ⟨x, ?_, hy.symm⟩
        change mu m w (d x) = 0
        have h1' : d y = 0 := h1
        rw [hy, map_smul] at h1'
        exact h1'
    rw [h, e1, e2]
  have hZ : 0 < Nat.card Z := Nat.card_pos
  rw [card_ker] at a3
  have : Nat.card Z * (Nat.card (LinearMap.range d ⊓ LinearMap.ker (mu m w) : Submodule A (m → A)) *
      Nat.card (K.map (mu n c))) = Nat.card Z * Nat.card {x : A // w * x = 0} ^ Fintype.card n := by
    calc _ = (Nat.card Z * Nat.card (K.map (mu n c))) *
          Nat.card (LinearMap.range d ⊓ LinearMap.ker (mu m w) : Submodule A (m → A)) := by ring
      _ = _ := by rw [← a1, ← a2, a3]; ring
  exact Nat.eq_of_mul_eq_mul_left hZ this

theorem card_top {n : Type} [Fintype n] (hk : ∀ x : A, c * x = 0 ↔ w ∣ x) :
    Nat.card ((⊤ : Submodule A (n → A)).map (mu n c)) =
      Nat.card {x : A // w * x = 0} ^ Fintype.card n := by
  have h := key (n := n) (m := Unit) hk 0
  rw [LinearMap.ker_zero, LinearMap.range_zero, bot_inf_eq] at h
  simpa using h

theorem core {f₁ f₂ f₃ : Type} [Fintype f₁] [Fintype f₂] [Fintype f₃]
    (hk : ∀ x : A, c * x = 0 ↔ w ∣ x) (hc : c ≠ 0) (hwc : w * c = 0) (t b : A) (hcb : c = t * b)
    (d₁ : Matrix f₂ f₁ A) (d₂ : Matrix f₃ f₂ A) (s₂ : Matrix f₁ f₂ A) (s₃ : Matrix f₂ f₃ A)
    [DecidableEq f₂] (hb : d₁ * s₂ + s₃ * d₂ = b • (1 : Matrix f₂ f₂ A)) (r : ℕ)
    (v : Matrix f₁ (Fin r) A) (hv : d₁ * v = 0) (P : Matrix (Fin r) f₁ A) (hP : P * v = 1) :
    Fintype.card f₂ + r ≤ Fintype.card f₁ + Fintype.card f₃ := by
  set q := Nat.card {x : A // w * x = 0} with hqd
  have hq : 1 < q := by
    have : Nontrivial {x : A // w * x = 0} :=
      ⟨⟨0, mul_zero _⟩, ⟨c, hwc⟩, fun h => hc (congrArg Subtype.val h).symm⟩
    exact Finite.one_lt_card
  have k1 := key hk d₁.mulVecLin
  have k2 := key hk d₂.mulVecLin
  have k3 : Nat.card ((⊤ : Submodule A (Fin r → A)).map (mu _ c)) = q ^ r := by
    rw [card_top hk, Fintype.card_fin]
  have l1 : Nat.card (LinearMap.range d₂.mulVecLin ⊓ LinearMap.ker (mu f₃ w) :
      Submodule A (f₃ → A)) ≤ q ^ Fintype.card f₃ := by
    rw [hqd, ← card_ker]
    exact cle inf_le_right
  have l2 : Nat.card ((LinearMap.ker d₂.mulVecLin).map (mu f₂ c)) ≤
      Nat.card (LinearMap.range d₁.mulVecLin ⊓ LinearMap.ker (mu f₂ w) : Submodule A (f₂ → A)) := by
    refine cle ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx' : d₂ *ᵥ x = 0 := hx
    refine ⟨⟨t • (s₂ *ᵥ x), ?_⟩, ?_⟩
    · have h := congrArg (fun M => M *ᵥ x) hb
      simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hx', Matrix.mulVec_zero, add_zero,
        Matrix.smul_mulVec, Matrix.one_mulVec] at h
      change d₁ *ᵥ (t • (s₂ *ᵥ x)) = c • x
      rw [Matrix.mulVec_smul, h, hcb, smul_smul]
    · change w • c • x = 0
      rw [smul_smul, hwc, zero_smul]
  have l3 : Nat.card ((⊤ : Submodule A (Fin r → A)).map (mu _ c)) ≤
      Nat.card ((LinearMap.ker d₁.mulVecLin).map (mu f₁ c)) := by
    refine Nat.card_le_card_of_injective (fun y => ⟨v *ᵥ y.1, ?_⟩) ?_
    · obtain ⟨y, hy⟩ := y
      obtain ⟨x, -, rfl⟩ := hy
      refine ⟨v *ᵥ x, ?_, ?_⟩
      · change d₁ *ᵥ (v *ᵥ x) = 0
        rw [Matrix.mulVec_mulVec, hv, Matrix.zero_mulVec]
      · change c • (v *ᵥ x) = v *ᵥ (c • x)
        rw [Matrix.mulVec_smul]
    · intro y y' h
      have h' : v *ᵥ y.1 = v *ᵥ y'.1 := congrArg Subtype.val h
      have := congrArg (fun z => P *ᵥ z) h'
      simp only [Matrix.mulVec_mulVec, hP, Matrix.one_mulVec] at this
      exact Subtype.ext this
  have m1 : q ^ (Fintype.card f₂ + r) ≤ q ^ (Fintype.card f₁ + Fintype.card f₃) := by
    rw [pow_add, pow_add, ← k1, ← k2, ← k3]
    calc _ ≤ q ^ Fintype.card f₃ * Nat.card (LinearMap.range d₁.mulVecLin ⊓
            LinearMap.ker (mu f₂ w) : Submodule A (f₂ → A)) *
            Nat.card ((LinearMap.ker d₁.mulVecLin).map (mu f₁ c)) :=
          Nat.mul_le_mul (Nat.mul_le_mul l1 l2) l3
      _ = _ := by ring
  exact (Nat.pow_le_pow_iff_right hq).1 m1

end

theorem exists_annihilator_generator {A : Type} [CommRing A] [Finite A] [IsLocalRing A] [IsPrincipalIdealRing A] {b : A}
    (hb : b ≠ 0) : ∃ w c t : A, (∀ x : A, c * x = 0 ↔ w ∣ x) ∧ c ≠ 0 ∧ w * c = 0 ∧ c = t * b := by
  obtain ⟨w, hw⟩ := (IsPrincipalIdealRing.principal (IsLocalRing.maximalIdeal A)).principal
  have hmem : ∀ x, x ∈ IsLocalRing.maximalIdeal A ↔ w ∣ x := fun x => by
    rw [hw]; exact Ideal.mem_span_singleton
  obtain ⟨N, hN⟩ : IsNilpotent (IsLocalRing.maximalIdeal A) := by
    have h := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
    rwa [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top] at h
  have hwN : w ^ N = 0 := by
    have h1 : w ∈ IsLocalRing.maximalIdeal A := (hmem w).2 dvd_rfl
    have h2 := Ideal.pow_mem_pow h1 N
    rw [hN] at h2
    simpa using h2
  classical
  have hex : ∃ e, w ^ e * b = 0 := ⟨N, by rw [hwN, zero_mul]⟩
  set e := Nat.find hex
  have he : w ^ e * b = 0 := Nat.find_spec hex
  have he0 : e ≠ 0 := by
    intro h
    rw [h, pow_zero, one_mul] at he
    exact hb he
  obtain ⟨g, hg⟩ := Nat.exists_eq_succ_of_ne_zero he0
  have hne : w ^ g * b ≠ 0 := Nat.find_min hex (by omega)
  have hwc : w * (w ^ g * b) = 0 := by
    rw [← mul_assoc, ← pow_succ', ← Nat.succ_eq_add_one, ← hg, he]
  refine ⟨w, w ^ g * b, w ^ g, fun x => ⟨fun h => ?_, ?_⟩, hne, hwc, rfl⟩
  · rw [← hmem]
    by_contra hx
    have hu : IsUnit x := by simpa using hx
    exact hne (hu.mul_left_eq_zero.1 h)
  · rintro ⟨y, rfl⟩
    rw [← mul_assoc, mul_comm _ w, hwc, zero_mul]

end FramedDeformation.GreenbergWiles₄.ComplexRankInequality
end
end
