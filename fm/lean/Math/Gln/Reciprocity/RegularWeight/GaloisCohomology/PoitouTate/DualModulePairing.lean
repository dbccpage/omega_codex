import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.ArithmeticSide
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.UnramifiedPlaces
import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.CohomologyModPrimePower
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.TameGenerator
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement PolarisedDeformation.GreenbergWilesCohomology

set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.GreenbergWiles₄.RootsOfUnityCharacter

section
variable {L : ℕ} [NeZero L] (ζ : Qbˣ) (hζ : IsPrimitiveRoot ζ L)

def zmodToRootsOfUnity₂ : ZMod L →+ Additive Qbˣ :=
  ZMod.lift L ⟨zmultiplesHom _ (Additive.ofMul ζ), by
    change ((L : ℤ)) • Additive.ofMul ζ = 0
    rw [← ofMul_zpow, zpow_natCast, hζ.pow_eq_one]; rfl⟩

theorem zmodToRootsOfUnity_intCast (x : ℤ) : zmodToRootsOfUnity₂ ζ hζ (x : ZMod L) = Additive.ofMul (ζ ^ x) := by
  simp [zmodToRootsOfUnity₂, ZMod.lift_coe, ofMul_zpow]

theorem zmodToRootsOfUnity_natCast (n : ℕ) : zmodToRootsOfUnity₂ ζ hζ (n : ZMod L) = Additive.ofMul (ζ ^ n) := by
  have := zmodToRootsOfUnity_intCast ζ hζ n
  rwa [Int.cast_natCast, zpow_natCast] at this

theorem zmodToRootsOfUnity_injective : Function.Injective (zmodToRootsOfUnity₂ ζ hζ) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  rw [← ZMod.natCast_zmod_val x, zmodToRootsOfUnity_natCast] at hx
  have h1 : ζ ^ x.val = 1 := by
    have := congrArg Additive.toMul hx; simpa using this
  rw [← ZMod.natCast_zmod_val x]
  exact (ZMod.natCast_eq_zero_iff _ _).2 ((hζ.pow_eq_one_iff_dvd _).1 h1)

theorem mem_range_zmodToRootsOfUnity (y : Additive Qbˣ) (hy : L • y = 0) : y ∈ (zmodToRootsOfUnity₂ ζ hζ).range := by
  have h1 : (Additive.toMul y) ^ L = 1 := by
    have := congrArg Additive.toMul hy; simpa using this
  have h2 : ((Additive.toMul y : Qbˣ) : Qb) ^ L = 1 := by
    rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
  obtain ⟨i, -, hi⟩ := (IsPrimitiveRoot.coe_units_iff.2 hζ).eq_pow_of_pow_eq_one h2
  refine ⟨i, ?_⟩
  rw [zmodToRootsOfUnity_natCast]
  exact congrArg Additive.ofMul (Units.ext (by rw [Units.val_pow_eq_pow_val, hi]; rfl))

theorem zmodToRootsOfUnity_pow_eq_one (z : ZMod L) : ((Additive.toMul (zmodToRootsOfUnity₂ ζ hζ z) : Qbˣ) : Qb) ^ L = 1 := by
  have h : L • zmodToRootsOfUnity₂ ζ hζ z = 0 := by
    rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
  rw [← Units.val_pow_eq_pow_val, ← toMul_nsmul, h]; rfl

include hζ in
theorem galPowL (g : G) : ∃ n : ℕ, ∀ x : Qb, x ^ L = 1 → g x = x ^ n := by
  have hz := IsPrimitiveRoot.coe_units_iff.2 hζ
  obtain ⟨n, -, hn⟩ := hz.eq_pow_of_pow_eq_one (ξ := g (ζ : Qb))
    (by rw [← map_pow, hz.pow_eq_one, map_one])
  refine ⟨n, fun x hx => ?_⟩
  obtain ⟨j, -, rfl⟩ := hz.eq_pow_of_pow_eq_one hx
  rw [map_pow, ← hn, ← pow_mul, ← pow_mul, mul_comm]

theorem gal_smul_zmodToRootsOfUnity {F : Fld} (g : Gal F) (n : ℕ) (hn : ∀ x : Qb, x ^ L = 1 → (g : G) x = x ^ n)
    (z : ZMod L) : g • zmodToRootsOfUnity₂ ζ hζ z = n • zmodToRootsOfUnity₂ ζ hζ z := by
  apply Additive.toMul.injective
  apply Units.ext
  rw [SplittingFieldTranslation.smul_val, toMul_nsmul, Units.val_pow_eq_pow_val]
  exact hn _ (zmodToRootsOfUnity_pow_eq_one ζ hζ z)

def rest {M : Type} [AddCommGroup M] (f : M →+ Additive Qbˣ) (hf : ∀ m, L • f m = 0) : M →+ ZMod L :=
  (AddMonoidHom.ofInjective (zmodToRootsOfUnity_injective ζ hζ)).symm.toAddMonoidHom.comp
    (f.codRestrict _ fun m => mem_range_zmodToRootsOfUnity ζ hζ _ (hf m))

theorem zmodToRootsOfUnity_rest {M : Type} [AddCommGroup M] (f : M →+ Additive Qbˣ) (hf : ∀ m, L • f m = 0) (m : M) :
    zmodToRootsOfUnity₂ ζ hζ (rest ζ hζ f hf m) = f m := by
  have := (AddMonoidHom.ofInjective (zmodToRootsOfUnity_injective ζ hζ)).apply_symm_apply
    ⟨f m, mem_range_zmodToRootsOfUnity ζ hζ _ (hf m)⟩
  exact congrArg Subtype.val this
end
end FramedDeformation.GreenbergWiles₄.RootsOfUnityCharacter
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement PolarisedDeformation.GreenbergWilesCohomology FramedDeformation.GreenbergWiles₄.RootsOfUnityCharacter

set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.GreenbergWiles₄.DualModulePairing

def DualModule₂ (Λ : Type) [CommRing Λ] (L : ℕ) : Type := Λ →+ ZMod L

section
variable {Λ : Type} [CommRing Λ] {L : ℕ}
instance : AddCommGroup (DualModule₂ Λ L) := inferInstanceAs (AddCommGroup (Λ →+ ZMod L))
def DualModule₂.hom (ξ : DualModule₂ Λ L) : Λ →+ ZMod L := ξ
def DualModule₂.mk (f : Λ →+ ZMod L) : DualModule₂ Λ L := f
theorem DualModule₂.mk_hom (f : Λ →+ ZMod L) : (DualModule₂.mk f).hom = f := rfl
theorem DualModule₂.add_hom (ξ η : DualModule₂ Λ L) : (ξ + η).hom = ξ.hom + η.hom := rfl
theorem DualModule₂.sum_hom {ι : Type} (S : Finset ι) (f : ι → DualModule₂ Λ L) :
    (∑ i ∈ S, f i).hom = ∑ i ∈ S, (f i).hom := by
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DualModule₂.add_hom, ih]
theorem DualModule₂.ext' {ξ η : DualModule₂ Λ L} (h : ∀ s, ξ.hom s = η.hom s) : ξ = η := AddMonoidHom.ext h

instance : Module Λ (DualModule₂ Λ L) where
  smul t ξ := (DualModule₂.hom ξ).comp (AddMonoidHom.mulLeft t)
  one_smul ξ := AddMonoidHom.ext fun s => by
    change ξ.hom (1 * s) = ξ.hom s
    rw [one_mul]
  mul_smul t t' ξ := AddMonoidHom.ext fun s => by
    change ξ.hom (t * t' * s) = ξ.hom (t' * (t * s))
    congr 1; ring
  smul_zero t := rfl
  smul_add t ξ η := rfl
  add_smul t t' ξ := AddMonoidHom.ext fun s => by
    change ξ.hom ((t + t') * s) = ξ.hom (t * s) + ξ.hom (t' * s)
    rw [add_mul, map_add]
  zero_smul ξ := AddMonoidHom.ext fun s => by
    change ξ.hom (0 * s) = 0
    rw [zero_mul, map_zero]

theorem DualModule₂.smul_hom (t : Λ) (ξ : DualModule₂ Λ L) (s : Λ) : (t • ξ).hom s = ξ.hom (t * s) := rfl

instance [Finite Λ] [NeZero L] : Finite (DualModule₂ Λ L) :=
  Finite.of_injective (fun ξ : DualModule₂ Λ L => (ξ.hom : Λ → ZMod L)) fun _ _ h =>
    AddMonoidHom.ext (congrFun h)
end

section
variable {L : ℕ} [NeZero L] (ζ : Qbˣ) (hζ : IsPrimitiveRoot ζ L) {Λ ω : Type} [CommRing Λ] [Fintype ω]
  [DecidableEq ω]

def pair (m : ω → DualModule₂ Λ L) : (ω → Λ) →+ Additive Qbˣ :=
  ∑ j, (zmodToRootsOfUnity₂ ζ hζ).comp ((m j).hom.comp (Pi.evalAddMonoidHom (fun _ => Λ) j))

theorem pair_apply (m : ω → DualModule₂ Λ L) (x : ω → Λ) :
    pair ζ hζ m x = ∑ j, zmodToRootsOfUnity₂ ζ hζ ((m j).hom (x j)) := by
  simp [pair]

theorem pair_add (m m' : ω → DualModule₂ Λ L) : pair ζ hζ (m + m') = pair ζ hζ m + pair ζ hζ m' := by
  refine AddMonoidHom.ext fun x => ?_
  rw [AddMonoidHom.add_apply, pair_apply, pair_apply, pair_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_add]; rfl

def pairingHom : (ω → DualModule₂ Λ L) →+ ((ω → Λ) →+ Additive Qbˣ) := AddMonoidHom.mk' (pair ζ hζ) (pair_add ζ hζ)

theorem pairingHom_apply (m : ω → DualModule₂ Λ L) : pairingHom ζ hζ m = pair ζ hζ m := rfl

theorem pair_single (m : ω → DualModule₂ Λ L) (j : ω) (s : Λ) :
    pair ζ hζ m (Pi.single j s) = zmodToRootsOfUnity₂ ζ hζ ((m j).hom s) := by
  rw [pair_apply, Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, map_zero, map_zero])
    (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same]

theorem pair_inj (m : ω → DualModule₂ Λ L) (h : pair ζ hζ m = 0) : m = 0 := by
  funext j
  refine DualModule₂.ext' fun s => ?_
  have := pair_single ζ hζ m j s
  rw [h, AddMonoidHom.zero_apply, ← map_zero (zmodToRootsOfUnity₂ ζ hζ)] at this
  exact (zmodToRootsOfUnity_injective ζ hζ this).symm

theorem pair_surj (μ : (ω → Λ) →+ Additive Qbˣ) (hμ : ∀ x, L • μ x = 0) : ∃ m, pair ζ hζ m = μ := by
  refine ⟨fun j => DualModule₂.mk <| rest ζ hζ (μ.comp (AddMonoidHom.single (fun _ => Λ) j)) fun s => hμ _, ?_⟩
  refine AddMonoidHom.ext fun x => ?_
  rw [pair_apply]
  simp_rw [DualModule₂.mk_hom, zmodToRootsOfUnity_rest]
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.single_apply]
  rw [← map_sum, Finset.univ_sum_single]
end
end FramedDeformation.GreenbergWiles₄.DualModulePairing
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement PolarisedDeformation.GreenbergWilesCohomology FramedDeformation.GreenbergWiles₄.RootsOfUnityCharacter FramedDeformation.GreenbergWiles₄.DualModulePairing

set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.GreenbergWiles₄.PairingEquivariance

section
variable {L : ℕ} [NeZero L] (ζ : Qbˣ) (hζ : IsPrimitiveRoot ζ L) {Λ ω : Type} [CommRing Λ] [Fintype ω]
  [DecidableEq ω]

theorem act_hom (M : Matrix ω ω Λ) (m : ω → DualModule₂ Λ L) (i : ω) (s : Λ) :
    (FramedDeformation.act M m i).hom s = ∑ j, (m j).hom (M i j * s) := by
  simp only [FramedDeformation.act]
  rw [DualModule₂.sum_hom, AddMonoidHom.finsetSum_apply]
  rfl

theorem pair_act {F : Fld} (g : Gal F) (n : ℕ) (hn : ∀ z, g • zmodToRootsOfUnity₂ ζ hζ z = n • zmodToRootsOfUnity₂ ζ hζ z)
    (X : Matrix ω ω Λ) (m : ω → DualModule₂ Λ L) (x : ω → Λ) :
    pair ζ hζ (FramedDeformation.act ((n : Λ) • Xᵀ) m) x = g • pair ζ hζ m (FramedDeformation.act X x) := by
  rw [pair_apply, pair_apply, Finset.smul_sum]
  simp only [act_hom, map_sum]
  simp only [FramedDeformation.act, map_sum, hn, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← map_nsmul, ← map_nsmul, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, smul_eq_mul,
    nsmul_eq_mul, mul_assoc]

theorem pair_smul (β : Λ) (m : ω → DualModule₂ Λ L) (x : ω → Λ) :
    pair ζ hζ (β • m) x = pair ζ hζ m (β • x) := by
  rw [pair_apply, pair_apply]; rfl

theorem pair_eq {m m' : ω → DualModule₂ Λ L} (h : ∀ x, pair ζ hζ m x = pair ζ hζ m' x) : m = m' := by
  have : pair ζ hζ (m - m') = 0 := by
    rw [← pairingHom_apply, map_sub, pairingHom_apply, pairingHom_apply]
    exact AddMonoidHom.ext fun x => by rw [AddMonoidHom.sub_apply, h, sub_self]; rfl
  exact sub_eq_zero.1 (pair_inj ζ hζ _ this)

theorem pair_sub (m m' : ω → DualModule₂ Λ L) (x : ω → Λ) :
    pair ζ hζ (m - m') x = pair ζ hζ m x - pair ζ hζ m' x := by
  rw [← pairingHom_apply, map_sub, pairingHom_apply, pairingHom_apply]; rfl

theorem pair_add' (m m' : ω → DualModule₂ Λ L) (x : ω → Λ) :
    pair ζ hζ (m + m') x = pair ζ hζ m x + pair ζ hζ m' x := by
  rw [pair_add]; rfl

theorem comb_hom (v : ω → Λ) (m : ω → DualModule₂ Λ L) (s : Λ) :
    zmodToRootsOfUnity₂ ζ hζ ((∑ j, v j • m j).hom s) = pair ζ hζ m (s • v) := by
  rw [DualModule₂.sum_hom, AddMonoidHom.finsetSum_apply, map_sum, pair_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [DualModule₂.smul_hom, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem mulVec_act (X : Matrix ω ω Λ) (x : ω → Λ) : FramedDeformation.act X x = X *ᵥ x := by
  funext i; simp [FramedDeformation.act, Matrix.mulVec, dotProduct]
end
end FramedDeformation.GreenbergWiles₄.PairingEquivariance
end
end
section

open scoped NumberField Pointwise Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A NumberField PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.SplittingFieldTranslation FramedDeformation.GreenbergWiles₄.RootsOfUnityCharacter FramedDeformation.GreenbergWiles₄.DualModulePairing FramedDeformation.GreenbergWiles₄.PairingEquivariance

set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.GreenbergWiles₄.RootOfUnityTwist

theorem exZeta {l : ℕ} (N : ℕ) (hl : l.Prime) : ∃ ζ : Qbˣ, IsPrimitiveRoot ζ (l ^ N) := by
  have h0 : l ^ N ≠ 0 := pow_ne_zero _ hl.ne_zero
  have : NeZero ((l ^ N : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.2 h0⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (l ^ N)
  exact ⟨(hz.isUnit h0).unit, IsPrimitiveRoot.coe_units_iff.1 (by simpa using hz)⟩

section
variable {l N : ℕ} {E : Dat l} {Λ ω : Type} [CommRing Λ] [Fintype ω] [DecidableEq ω]
  {a : G → Matrix ω ω Λ} {ε : G → Λ}

theorem twist [NeZero (l ^ N)] (gs : IsUnramifiedTorsionGaloisModule l N E.F a ε E.T E.c) (ζ : Qbˣ) (hζ : IsPrimitiveRoot ζ (l ^ N))
    {g : G} (hg : g ∈ Gal E.F) (m : ω → DualModule₂ Λ (l ^ N)) (x : ω → Λ) :
    pair ζ hζ (FramedDeformation.act (FramedDeformation.twistedDualAction₂ a ε g) m) x = (⟨g, hg⟩ : Gal E.F) • pair ζ hζ m (FramedDeformation.act (a g⁻¹) x) := by
  obtain ⟨n, hn⟩ := galPowL ζ hζ g
  have hε := gs.cyc g hg n hn
  rw [FramedDeformation.twistedDualAction₂, hε]
  exact pair_act ζ hζ (⟨g, hg⟩ : Gal E.F) n (gal_smul_zmodToRootsOfUnity ζ hζ _ n hn) _ m x

theorem actInv (gs : IsUnramifiedTorsionGaloisModule l N E.F a ε E.T E.c) {g : G} (hg : g ∈ Gal E.F) (x : ω → Λ) :
    FramedDeformation.act (a g) (FramedDeformation.act (a g⁻¹) x) = x := by
  rw [mulVec_act, mulVec_act, Matrix.mulVec_mulVec, ← gs.hom g hg _ (inv_mem hg), mul_inv_cancel,
    gs.one, Matrix.one_mulVec]
end

end FramedDeformation.GreenbergWiles₄.RootOfUnityTwist
end
end
section

open scoped NumberField Pointwise Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.SplittingFieldTranslation FramedDeformation.GreenbergWiles₄.RootsOfUnityCharacter FramedDeformation.GreenbergWiles₄.DualModulePairing FramedDeformation.GreenbergWiles₄.PairingEquivariance FramedDeformation.GreenbergWiles₄.RootOfUnityTwist

set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.GreenbergWiles₄.TorsionDualityFirstPart

section
variable {l N : ℕ} {E : Dat l} {O : Obj E} {Λ ω : Type} [CommRing Λ] [Fintype ω] [DecidableEq ω]
  {a : G → Matrix ω ω Λ} {ε : G → Λ} {a' : E.Γ →* Matrix ω ω Λ} {q k : ℕ} {Q : TaylorWilesPrimes q}
  {e : Fin q → Fin k → ω → Λ} {φ τ : Fin q → Gal E.F} {χJ : Fin q → GroupRingModuleOfAction O.aJ →+ ZMod (l ^ N)}
  {χ : Fin q → TateDataModule O →+ ZMod (l ^ N)} {u : Fin q → GroupRingModuleOfAction O.aJ} {R : Fin q → Finset E.Γ}

theorem oFwd (ts : TrSet O N a ε a' Q e φ τ χJ χ u R) (g : Gal E.F) (x : MatrixActionModule a' Λ) :
    o (E.p g) • x = FramedDeformation.act (a g) x := by
  rw [MatrixActionModule.smul, ts.ha]

theorem oInv (ts : TrSet O N a ε a' Q e φ τ χJ χ u R) (g : Gal E.F) (x : MatrixActionModule a' Λ) :
    o (E.p g)⁻¹ • x = FramedDeformation.act (a (g : G)⁻¹) x := by
  rw [← map_inv, oFwd ts]; rfl

theorem prime_pow_smul_eq_zero_of_galoisModule (gs : IsUnramifiedTorsionGaloisModule l N E.F a ε E.T E.c) (v : ω → Λ) : (l ^ N) • v = 0 := funext fun j => by
  rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, gs.char, zero_mul]; rfl

theorem clause1 (ts : TrSet O N a ε a' Q e φ τ χJ χ u R) {β : Λ} (hD : DualKill E.F a ε E.T Q e β)
    (μ : MatrixActionModule a' Λ →+ Additive Qbˣ) (hμ : ∀ g x, μ (o (E.p g) • x) = g • μ x) (x : MatrixActionModule a' Λ) :
    μ (β • x) = 0 := by
  have gs := ts.gs
  have := gs.fin
  haveI : NeZero (l ^ N) := ⟨pow_ne_zero _ gs.prime.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := exZeta N gs.prime
  let μ' : (ω → Λ) →+ Additive Qbˣ := μ
  obtain ⟨m, hm⟩ := pair_surj ζ hζ μ' fun v => by
    rw [← map_nsmul, prime_pow_smul_eq_zero_of_galoisModule gs v, map_zero]
  have key : ∀ v, pair ζ hζ m v = μ' v := fun v => DFunLike.congr_fun hm v
  have hμ' : ∀ (g : Gal E.F) (y : ω → Λ), μ' (FramedDeformation.act (a g) y) = g • μ' y := fun g y => by
    exact (congrArg μ (oFwd ts g y)).symm.trans (hμ g y)
  have hinv : ∀ g ∈ Gal E.F, FramedDeformation.act (FramedDeformation.twistedDualAction₂ a ε g) m = m := by
    intro g hg
    refine pair_eq ζ hζ fun v => ?_
    rw [twist gs ζ hζ hg m v, key, key, ← hμ' ⟨g, hg⟩]
    exact congrArg μ' (actInv gs hg v)
  have hβ := ((hD (DualModule₂ Λ (l ^ N))).1 m hinv)
  have hx : ∀ v : ω → Λ, pair ζ hζ m (β • v) = 0 := fun v => by
    rw [← pair_smul, hβ, ← pairingHom_apply, map_zero]; rfl
  exact (key _).symm.trans (hx x)
end

end FramedDeformation.GreenbergWiles₄.TorsionDualityFirstPart
end
end
section

open scoped NumberField Pointwise Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.SplittingFieldTranslation FramedDeformation.GreenbergWiles₄.RootsOfUnityCharacter FramedDeformation.GreenbergWiles₄.DualModulePairing FramedDeformation.GreenbergWiles₄.PairingEquivariance FramedDeformation.GreenbergWiles₄.RootOfUnityTwist
  FramedDeformation.GreenbergWiles₄.TorsionDualityFirstPart

set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.GreenbergWiles₄.TorsionDualitySecondPart

section
variable {l N : ℕ} {E : Dat l} {O : Obj E} {Λ ω : Type} [CommRing Λ] [Fintype ω] [DecidableEq ω]
  {a : G → Matrix ω ω Λ} {ε : G → Λ} {a' : E.Γ →* Matrix ω ω Λ} {q k : ℕ} {Q : TaylorWilesPrimes q}
  {e : Fin q → Fin k → ω → Λ} {φ τ : Fin q → Gal E.F} {χJ : Fin q → GroupRingModuleOfAction O.aJ →+ ZMod (l ^ N)}
  {χ : Fin q → TateDataModule O →+ ZMod (l ^ N)} {u : Fin q → GroupRingModuleOfAction O.aJ} {R : Fin q → Finset E.Γ}

theorem clause2 (hF : O.IsClassFieldData) (ts : TrSet O N a ε a' Q e φ τ χJ χ u R) {β : Λ}
    (hD : DualKill E.F a ε E.T Q e β) (Φ : Gal E.F → MatrixActionModule a' Λ →+ Additive Qbˣ)
    (hK : IsKummerCocycle₃ (l ^ N) (TateDataModule O) (iE O) E.p (kap E) Φ)
    (hΦ : ∀ i b (t : Λ), Φ (φ i) (t • (e i b : MatrixActionModule a' Λ)) = 0) :
    ∃ μ : MatrixActionModule a' Λ →+ Additive Qbˣ, ∀ h x, Φ h (β • x) = h • μ (o (E.p h)⁻¹ • x) - μ x := by
  have gs := ts.gs
  have := gs.fin
  have := E.fd
  have : NeZero (l ^ N) := ⟨pow_ne_zero _ gs.prime.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := exZeta N gs.prime
  let Φ' : Gal E.F → (ω → Λ) →+ Additive Qbˣ := Φ
  have hex : ∀ g, ∃ m, pair ζ hζ m = Φ' g := fun g => pair_surj ζ hζ _ fun v => by
    rw [← map_nsmul, prime_pow_smul_eq_zero_of_galoisModule gs v, map_zero]
  choose xg hxg0 using hex
  have hxg : ∀ g v, pair ζ hζ (xg g) v = Φ' g v := fun g v => DFunLike.congr_fun (hxg0 g) v
  have pz : ∀ v : ω → Λ, pair ζ hζ (0 : ω → DualModule₂ Λ (l ^ N)) v = 0 := fun v => by
    rw [← pairingHom_apply, map_zero]; rfl
  have kill' : ∀ g, (∀ v, Φ' g v = 0) → xg g = 0 := fun g h =>
    pair_eq ζ hζ fun v => by rw [hxg, h, pz]
  choose α b c y hαb hc hg using hK.2
  have kill : ∀ (g : Gal E.F) v, E.p g = 1 → g • α v = α v → Φ' g v = 0 := fun g v h1 h2 => by
    change Φ g v = 0
    rw [hg v g h1, h2, sub_self]
  have hcoc : FramedDeformation.Coc E.F (FramedDeformation.twistedDualAction₂ a ε) E.T (Fin.elim0 : Fin 0 → Ideal Zb) xg := by
    refine ⟨fun g h => pair_eq ζ hζ fun v => ?_, ?_, fun P hP hout _ g hgI => ?_⟩
    · rw [pair_add', twist gs ζ hζ g.2, hxg, hxg, hxg]
      change Φ (g * h) v = Φ g v + g • Φ h (FramedDeformation.act (a (g : G)⁻¹) v)
      rw [hK.1 g h v]
      exact congrArg (fun z => Φ g v + g • Φ h z) (oInv ts g v)
    · have : Finite (MatrixActionModule a' Λ) := inferInstanceAs (Finite (ω → Λ))
      have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ
          (Set.range fun v => ((Additive.toMul (α v) : Qbˣ) : Qb))) :=
        IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
      refine ⟨E.K ⊔ IntermediateField.adjoin ℚ (Set.range fun v => ((Additive.toMul (α v) : Qbˣ) : Qb)),
        inferInstance, fun g hgN => ?_⟩
      have hgK : (g : G) ∈ Gal E.K := Gal_anti le_sup_left hgN
      refine kill' g fun v => kill g v (E.p_one.2 hgK) ?_
      apply Additive.toMul.injective
      apply Units.ext
      rw [smul_val]
      exact mem_Gal.1 (Gal_anti le_sup_right hgN) _ (IntermediateField.subset_adjoin _ _ ⟨v, rfl⟩)
    · have := hP
      exact kill' g fun v => kill g v (E.p_one.2 (E.unr P hP hout ⟨hgI, g.2⟩))
        (KummerOrderModL.inertia_smul_kummer_root_eq N hF hP hout (b v) (c v) (y v) (hc v) (α v) (hαb v) g hgI)
  have hfr : ∀ (i : Fin q) (g : Gal E.F), (g : G) = Q.φ i → ∀ b',
      ∑ j, e i b' j • xg g j = 0 := by
    intro i g hgi b'
    obtain rfl : g = φ i := Subtype.ext (hgi.trans (ts.hφ i).symm)
    refine DualModule₂.ext' fun s => zmodToRootsOfUnity_injective ζ hζ ?_
    rw [comb_hom, hxg]
    exact (hΦ i b' s).trans (map_zero (zmodToRootsOfUnity₂ ζ hζ)).symm
  obtain ⟨m, hm⟩ := (hD (DualModule₂ Λ (l ^ N))).2 xg hcoc hfr
  refine ⟨pair ζ hζ m, fun h x => ?_⟩
  have e1 : ∀ v : ω → Λ, Φ' h (β • v) = h • pair ζ hζ m (FramedDeformation.act (a (h : G)⁻¹) v) - pair ζ hζ m v :=
    fun v => by rw [← hxg, ← pair_smul, hm h, pair_sub, twist gs ζ hζ h.2]
  rw [oInv ts]
  exact e1 x
end

end FramedDeformation.GreenbergWiles₄.TorsionDualitySecondPart
end
end
section

open PolarisedDeformation.GreenbergWilesCohomology

noncomputable section

theorem FramedDeformation.GreenbergWiles₄.dualTr_holds : FramedDeformation.GreenbergWiles₄.DualTr := by
  intro l N E O hF Λ ω _ _ _ a ε a' q k Q e φ τ χJ χ u R β ts hD
  exact ⟨fun μ hμ x => FramedDeformation.GreenbergWiles₄.TorsionDualityFirstPart.clause1 ts hD μ hμ x,
    fun Φ hK hΦ => FramedDeformation.GreenbergWiles₄.TorsionDualitySecondPart.clause2 hF ts hD Φ hK hΦ⟩

end

end
section

open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A NumberField PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.SplittingFieldTranslation IsDedekindDomain

noncomputable section
namespace FramedDeformation.GreenbergWiles₄.TameCharacterStatements

def Hens : Prop := ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (L : ℕ),
  0 < L → (L : 𝓞 K) ∉ v.asIdeal → ∀ a : (FinitePlaceCompletion v)ˣ, Valued.v ((a : FinitePlaceCompletion v) - 1) < 1 →
    ∃ z : (FinitePlaceCompletion v)ˣ, a = z ^ L

def TameCharacterModPrimePow : Prop := ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (l N : ℕ),
  l.Prime → Nat.card {z : FinitePlaceCompletion v // z ^ l = 1} = l → Nat.card {z : FinitePlaceCompletion v // z ^ (l ^ N) = 1} = l ^ N →
  (l : 𝓞 K) ∉ v.asIdeal →
  ∃ χ : CompletionUnits v →* Multiplicative (ZMod (l ^ N)), Function.Surjective χ ∧
    ∀ u, χ u = 1 ↔ ∃ z : (FinitePlaceCompletion v)ˣ, (u : (FinitePlaceCompletion v)ˣ) = z ^ (l ^ N)

def Stab : Prop := ∀ (l : ℕ) (E : Dat l) (P : Ideal Zb) (hP : P.IsMaximal) (φ : Gal E.F),
  Out E.F E.T P → IsFrob E.F P φ → MulAction.stabilizer E.Γ (IsPerfectModEll.ptK E P hP) = Subgroup.zpowers (E.p φ)

def Inv : Prop := ∀ (l N : ℕ) (E : Dat l) (P : Ideal Zb) (hP : P.IsMaximal) (φ : Gal E.F),
  0 < N → Out E.F E.T P → AutomorphyLiftingStatement.loc E.F P ≤ Gal (cyc (l ^ (N + 2))) → IsFrob E.F P φ →
  ∀ f : FinitePlaceCompletion (IsPerfectModEll.ptK E P hP) →+* FinitePlaceCompletion (IsPerfectModEll.ptK E P hP), Ex (E.p φ).1.toRingHom f →
  ∀ b : (FinitePlaceCompletion (IsPerfectModEll.ptK E P hP))ˣ, b ∈ CompletionUnits (IsPerfectModEll.ptK E P hP) →
    ∃ z : (FinitePlaceCompletion (IsPerfectModEll.ptK E P hP))ˣ, un f b = b * z ^ (l ^ N)

def Tau : Prop := ∀ (l N : ℕ) (E : Dat l) (O : Obj E) (P : Ideal Zb) (hP : P.IsMaximal) (τ : Gal E.F),
  0 < N → Out E.F E.T P → TameGen l E.F P τ →
  ∀ χ : CompletionUnits (IsPerfectModEll.ptK E P hP) →* Multiplicative (ZMod (l ^ N)), Function.Surjective χ →
  (∀ u : CompletionUnits (IsPerfectModEll.ptK E P hP), (∃ z : (FinitePlaceCompletion (IsPerfectModEll.ptK E P hP))ˣ, (u : (FinitePlaceCompletion (IsPerfectModEll.ptK E P hP))ˣ) = z ^ (l ^ N)) → χ u = 1) →
  ∃ b : CompletionUnits (IsPerfectModEll.ptK E P hP), O.r τ = O.Φ (GroupRingModuleOfAction.mk _ (atI (IsPerfectModEll.ptK E P hP) b).2) ∧
    ∀ c, ∃ k : ℕ, χ c = χ b ^ k

end FramedDeformation.GreenbergWiles₄.TameCharacterStatements
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A NumberField PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.SplittingFieldTranslation IsDedekindDomain

noncomputable section
namespace FramedDeformation.GreenbergWiles₄.TameCharacterOnUnits
variable {l : ℕ} {E : Dat l} (O : Obj E) {w : ClassFieldsTheory.Pl E.K} {L : ℕ}

def extendUnitCharacter₂ (χ : CompletionUnits w →* Multiplicative (ZMod L)) : (FinitePlaceCompletion w)ˣ →* Multiplicative (ZMod L) where
  toFun b := χ ⟨b * (ex_pi w).choose ^ (-od b), split (ex_pi w).choose_spec b⟩
  map_one' := by
    rw [← map_one χ]; congr 1; apply Subtype.ext
    simp [od]
  map_mul' b c := by
    rw [← map_mul]; congr 1; apply Subtype.ext
    simp only [Subgroup.coe_mul, completion_ord_mul, neg_add, zpow_add]
    rw [mul_mul_mul_comm, ← mul_assoc]

theorem extendUnitCharacter_unit (χ : CompletionUnits w →* Multiplicative (ZMod L)) (b : CompletionUnits w) : extendUnitCharacter₂ χ b = χ b := by
  change χ _ = χ b; congr 1; apply Subtype.ext
  simp [mem_completionUnits_iff_ord.1 b.2]

theorem extendUnitCharacter_pow (χ : CompletionUnits w →* Multiplicative (ZMod L)) (z : (FinitePlaceCompletion w)ˣ) : extendUnitCharacter₂ χ (z ^ L) = 1 := by
  rw [map_pow, ← ofAdd_toAdd (extendUnitCharacter₂ χ z), ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    ofAdd_zero]

def psiL (χ : CompletionUnits w →* Multiplicative (ZMod L)) : GroupRingModuleOfAction O.aJ →+ ZMod L where
  toFun a := Multiplicative.toAdd (extendUnitCharacter₂ χ (evI w (1, a.val)))
  map_zero' := by rw [IsPerfectModEll.evI_zero, map_one]; rfl
  map_add' a b := by
    rw [← toAdd_mul, ← map_mul, ← map_mul]; congr 3

variable {O} (hF : O.IsClassFieldData) (hw : ∀ i (γ : E.Γ), γ • E.y i ≠ w) (χ : CompletionUnits w →* Multiplicative (ZMod L))

include hF hw in
theorem exPsiL : ∃ F : LocalPresentationModule O →+ ZMod L, (∀ a, F (inJ E.p E.D O.ρ a) = psiL O χ a) ∧
    ∀ (γ : E.Γ) i g, F (o γ • dd E.p E.D O.ρ i g) = 0 :=
  Sp.exists_addMonoidHom_from_Sp (psiL O χ) (fun _ _ _ => 0) (fun _ _ _ _ => by rw [add_zero]) fun γ i n hn => by
    have e1 : O.pr (E.y i) (O.ρ i n) = O.ρ i n := (hF.ρ_range i _).2 ⟨n, n.2, hn, rfl⟩
    rw [← e1, hF.projectionSmul₂]
    change (0 : ZMod L) = Multiplicative.toAdd (extendUnitCharacter₂ χ (evI w (1, (O.pr _ _).val)))
    rw [IsPerfectModEll.ideleComponent_proj_of_ne O (hw i γ).symm, map_one]; rfl

def localCharacterOnSp : LocalPresentationModule O →+ ZMod L := (exPsiL hF hw χ).choose
theorem localCharacterOnSp_inJ (a) : localCharacterOnSp hF hw χ (inJ E.p E.D O.ρ a) = psiL O χ a := (exPsiL hF hw χ).choose_spec.1 a

theorem localCharacterOnSp_eq_zero_of_mem_span (s : LocalPresentationModule O) (hs : s ∈ Submodule.span (IntegralGroupRing₂ E.Γ) {w | ∃ i g, w = dd E.p E.D O.ρ i g}) :
    localCharacterOnSp hF hw χ s = 0 := by
  have key : ∀ γ : E.Γ, localCharacterOnSp hF hw χ (o γ • s) = 0 := by
    induction hs using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, g, rfl⟩ := hx
      exact fun γ => (exPsiL hF hw χ).choose_spec.2 γ i g
    | zero => intro γ; rw [smul_zero]; exact map_zero _
    | add x y _ _ hx hy => intro γ; rw [smul_add, map_add, hx, hy, add_zero]
    | smul a x _ hx =>
      intro γ
      rw [smul_smul]
      induction a using MonoidAlgebra.induction_on with
      | of δ =>
        change localCharacterOnSp hF hw χ ((o γ * o δ) • x) = 0
        rw [← map_mul]; exact hx _
      | add a b ha hb => rw [mul_add, add_smul, map_add, ha, hb, add_zero]
      | smul n a ha => rw [mul_smul_comm, smul_assoc, map_zsmul, ha, smul_zero]
  have := key 1
  rwa [map_one, one_smul] at this

end FramedDeformation.GreenbergWiles₄.TameCharacterOnUnits
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A NumberField PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.SplittingFieldTranslation IsDedekindDomain FramedDeformation.GreenbergWiles₄.TameCharacterOnUnits

noncomputable section
namespace FramedDeformation.GreenbergWiles₄.TameCharacterExistence
variable {l : ℕ}

theorem card_roots {E : Dat l} {n : ℕ} (hn : 0 < n) (hmu : ClassFieldsTheory.ContainsRootsOfUnity₂ E.K n) (v : ClassFieldsTheory.Pl E.K) :
    Nat.card {z : FinitePlaceCompletion v // z ^ n = 1} = n := by
  obtain ⟨ζ, hζ⟩ := ClassFieldsTheory.K.ex_prim hn hmu
  have hζ' := hζ.map_of_injective (f := algebraMap E.K (FinitePlaceCompletion v)) (RingHom.injective _)
  refine (Nat.card_congr (Equiv.subtypeEquivRight fun z =>
    (Polynomial.mem_nthRootsFinset hn (1 : FinitePlaceCompletion v) (x := z)).symm)).trans ?_
  rw [Nat.card_eq_finsetCard]; exact hζ'.card_nthRootsFinset

theorem mu_of {E : Dat l} {n m : ℕ} (hK : Gal E.K ≤ Gal (cyc m)) (hnm : n ∣ m) : ClassFieldsTheory.ContainsRootsOfUnity₂ E.K n :=
  fun z hz => mem_of_fixed fun g hg => mem_Gal.1 (hK hg) z (IntermediateField.subset_adjoin _ _
    (show z ^ m = 1 by obtain ⟨c, rfl⟩ := hnm; rw [pow_mul, hz, one_pow]))

theorem mu_l (E : Dat l) : ClassFieldsTheory.ContainsRootsOfUnity₂ E.K l := fun z hz => E.mu z (by rw [pow_two, pow_mul, hz, one_pow])

theorem ev_at (E : Dat l) (w : ClassFieldsTheory.Pl E.K) (x : (FinitePlaceCompletion w)ˣ) : evI w (1, (atI w x).2) = x := by
  rw [IsPerfectModEll.one_at]; exact (isLocalIdeleAtFinitePlace_localIdele w x).self

theorem ev_ne (E : Dat l) {w w' : ClassFieldsTheory.Pl E.K} (h : w' ≠ w) (x : (FinitePlaceCompletion w)ˣ) : evI w' (1, (atI w x).2) = 1 := by
  rw [IsPerfectModEll.one_at]; exact (isLocalIdeleAtFinitePlace_localIdele w x).ne h

theorem ev_mul (E : Dat l) (w : ClassFieldsTheory.Pl E.K) (a c : E.FiniteIdeles₂) : evI w (1, a * c) = evI w (1, a) * evI w (1, c) := by
  rw [← map_mul, Prod.mk_mul_mk, one_mul]

theorem ev_pow (E : Dat l) (w : ClassFieldsTheory.Pl E.K) (a : E.FiniteIdeles₂) (n : ℕ) : evI w (1, a ^ n) = evI w (1, a) ^ n := by
  rw [← map_pow, Prod.pow_mk, one_pow]

theorem inv_aux {E : Dat l} (O : Obj E) {w : ClassFieldsTheory.Pl E.K} {L : ℕ} (σ : E.Γ) (hσw : σ • w = w)
    (hI : ∀ f : FinitePlaceCompletion w →+* FinitePlaceCompletion w, Ex σ.1.toRingHom f → ∀ b : (FinitePlaceCompletion w)ˣ, b ∈ CompletionUnits w →
      ∃ z : (FinitePlaceCompletion w)ˣ, un f b = b * z ^ L)
    (v : GroupRingModuleOfAction O.aJ) (hv : evI w (1, v.val) ∈ CompletionUnits w) :
    ∃ z : (FinitePlaceCompletion w)ˣ, evI w (1, (o σ • v).val) = evI w (1, v.val) * z ^ L := by
  obtain ⟨f, hf⟩ := (IsPerfectModEll.ovS E σ w).ex
  have h := IsPerfectModEll.ideleComponent_smul O σ w hf v.val
  rw [GroupRingModuleOfAction.val_smul]
  revert f
  rw [hσw]
  intro f hf h
  obtain ⟨z, hz⟩ := hI f hf _ hv
  exact ⟨z, h.trans hz⟩

section fields
variable {E : Dat l} (O : Obj E) {w : ClassFieldsTheory.Pl E.K} {L : ℕ}

theorem f_loc (χ1 : CompletionUnits w →* Multiplicative (ZMod L)) (v : GroupRingModuleOfAction O.aJ) :
    psiL O χ1 (O.pr w v) = psiL O χ1 v := by
  change Multiplicative.toAdd (extendUnitCharacter₂ χ1 (evI w (1, (O.pr w v).val))) =
    Multiplicative.toAdd (extendUnitCharacter₂ χ1 (evI w (1, v.val)))
  rw [IsPerfectModEll.ideleComponent_proj]

theorem f_chi {O} (hF : O.IsClassFieldData) (hw : ∀ i (γ : E.Γ), γ • E.y i ≠ w) (χ1 : CompletionUnits w →* Multiplicative (ZMod L))
    (c : TateDataModule O) (v : GroupRingModuleOfAction O.aJ) (h : (c : LocalPresentationModule O) - inJ E.p E.D O.ρ v ∈
      Submodule.span (IntegralGroupRing₂ E.Γ) {w | ∃ i g, w = dd E.p E.D O.ρ i g}) :
    (localCharacterOnSp hF hw χ1).comp (TateDataModule O).toAddSubgroup.subtype c = psiL O χ1 v := by
  change localCharacterOnSp hF hw χ1 c = psiL O χ1 v
  rw [← localCharacterOnSp_inJ hF hw χ1 v, ← sub_eq_zero, ← map_sub]; exact localCharacterOnSp_eq_zero_of_mem_span hF hw χ1 _ h

theorem f_supp (b : CompletionUnits w) : O.pr w (GroupRingModuleOfAction.mk _ (atI w b).2) = GroupRingModuleOfAction.mk _ (atI w b).2 :=
  GroupRingModuleOfAction.ext (by rw [O.hpr, GroupRingModuleOfAction.val_mk, ev_at])

theorem f_mem (b : CompletionUnits w) : GroupRingModuleOfAction.mk O.aJ (atI w b).2 ∈ O.U := by
  refine (O.hU _).2 fun w' _ => ?_
  by_cases e : w' = w
  · subst e; rw [GroupRingModuleOfAction.val_mk, ev_at]; exact b.2
  · rw [GroupRingModuleOfAction.val_mk, ev_ne E e]; exact one_mem _

theorem f_one (χ1 : CompletionUnits w →* Multiplicative (ZMod L)) (b : CompletionUnits w) (h1b : χ1 b = Multiplicative.ofAdd 1) :
    psiL O χ1 (GroupRingModuleOfAction.mk _ (atI w b).2) = 1 := by
  change Multiplicative.toAdd (extendUnitCharacter₂ χ1 (evI w (1, (atI w b).2))) = 1
  rw [ev_at, extendUnitCharacter_unit, h1b]; rfl

theorem f_hv0 (hw : ∀ i (γ : E.Γ), γ • E.y i ≠ w) (v : GroupRingModuleOfAction O.aJ) (hv : v ∈ O.U) :
    evI w (1, v.val) ∈ CompletionUnits w := (O.hU v).1 hv w hw

theorem f_ker (hw : ∀ i (γ : E.Γ), γ • E.y i ≠ w) (χ1 : CompletionUnits w →* Multiplicative (ZMod L))
    (hker : ∀ u, χ1 u = 1 → ∃ z : (FinitePlaceCompletion w)ˣ, (u : (FinitePlaceCompletion w)ˣ) = z ^ L) (v : GroupRingModuleOfAction O.aJ) (hv : v ∈ O.U)
    (h0 : psiL O χ1 v = 0) : ∃ z : (FinitePlaceCompletion w)ˣ, evI w (1, v.val) = z ^ L := by
  have e1 : χ1 ⟨_, f_hv0 O hw v hv⟩ = 1 := by
    rw [← ofAdd_toAdd (χ1 _), ← extendUnitCharacter_unit, ← ofAdd_zero]
    exact congrArg Multiplicative.ofAdd h0
  exact hker _ e1

theorem f_gen [NeZero L] (hw : ∀ i (γ : E.Γ), γ • E.y i ≠ w) (χ1 : CompletionUnits w →* Multiplicative (ZMod L))
    (b : CompletionUnits w) (h1b : χ1 b = Multiplicative.ofAdd 1)
    (hker : ∀ u, χ1 u = 1 → ∃ z : (FinitePlaceCompletion w)ˣ, (u : (FinitePlaceCompletion w)ˣ) = z ^ L) (v : GroupRingModuleOfAction O.aJ) (hv : v ∈ O.U) :
    ∃ v', O.pr w v = (psiL O χ1 v).val • GroupRingModuleOfAction.mk _ (atI w b).2 + L • v' := by
  have ht : psiL O χ1 v = Multiplicative.toAdd (χ1 ⟨_, f_hv0 O hw v hv⟩) :=
    congrArg Multiplicative.toAdd (extendUnitCharacter_unit χ1 ⟨_, f_hv0 O hw v hv⟩)
  generalize psiL O χ1 v = t at ht ⊢
  have e1 : χ1 (⟨_, f_hv0 O hw v hv⟩ * (b ^ t.val)⁻¹) = 1 := by
    rw [map_mul, map_inv, map_pow, h1b, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ht,
      ofAdd_toAdd, mul_inv_cancel]
  obtain ⟨z, hz⟩ := hker _ e1
  have e2 : evI w (1, v.val) = (b : (FinitePlaceCompletion w)ˣ) ^ t.val * z ^ L := by
    rw [← hz]; simp
  refine ⟨GroupRingModuleOfAction.mk _ (atI w z).2, IsPerfectModEll.idele_ext₅ O fun w' => ?_⟩
  rw [GroupRingModuleOfAction.val_add, GroupRingModuleOfAction.val_nsmul, GroupRingModuleOfAction.val_nsmul, GroupRingModuleOfAction.val_mk, GroupRingModuleOfAction.val_mk, ev_mul, ev_pow, ev_pow]
  by_cases e : w' = w
  · subst e; rw [IsPerfectModEll.ideleComponent_proj, e2, ev_at, ev_at]
  · rw [IsPerfectModEll.ideleComponent_proj_of_ne O e, ev_ne E e, ev_ne E e, one_pow, one_pow, mul_one]

theorem localCharacterOnSp_smul_invariant {O} (hF : O.IsClassFieldData) (hw : ∀ i (γ : E.Γ), γ • E.y i ≠ w) (χ1 : CompletionUnits w →* Multiplicative (ZMod L))
    (σ : E.Γ) (hinv : ∀ v ∈ O.U, psiL O χ1 (o σ • v) = psiL O χ1 v) (c : TateDataModule O) :
    (localCharacterOnSp hF hw χ1).comp (TateDataModule O).toAddSubgroup.subtype (o σ • c) =
      (localCharacterOnSp hF hw χ1).comp (TateDataModule O).toAddSubgroup.subtype c := by
  obtain ⟨y, hy, s, hs, hys⟩ := Submodule.mem_sup.1 (mem_SpU.1 c.2)
  obtain ⟨v, hv, rfl⟩ := hy
  change localCharacterOnSp hF hw χ1 (o σ • (c : LocalPresentationModule O)) = localCharacterOnSp hF hw χ1 c
  rw [← hys, smul_add, map_add, map_add, localCharacterOnSp_eq_zero_of_mem_span hF hw χ1 _ hs,
    localCharacterOnSp_eq_zero_of_mem_span hF hw χ1 _ (Submodule.smul_mem _ _ hs), ← map_smul, localCharacterOnSp_inJ, localCharacterOnSp_inJ, hinv v hv]

end fields

theorem chiEx_of (hC : TameCharacterStatements.TameCharacterModPrimePow) (hS : TameCharacterStatements.Stab) (hI : TameCharacterStatements.Inv) (hT : TameCharacterStatements.Tau) : ChiEx := by
  intro l N E O P hP φ τ hF hN hK hOut hloc hφ hτ
  have hl := E.prime
  have : NeZero (l ^ N) := ⟨(pow_pos hl.pos N).ne'⟩
  set w := IsPerfectModEll.ptK E P hP
  have hw : ∀ i (γ : E.Γ), γ • E.y i ≠ w := fun i γ => U.off hP hOut i γ
  have hlw : (l : 𝓞 E.K) ∉ w.asIdeal := fun h => E.ell P hP hOut ((nat_mem_under E.K P l).1 h)
  obtain ⟨χ0, hs0, hk0⟩ := hC E.K w l N hl (card_roots hl.pos (mu_l E) w)
    (card_roots (pow_pos hl.pos N) (mu_of hK (pow_dvd_pow l (Nat.le_add_right N 2))) w) hlw
  obtain ⟨b, htau, hgen⟩ := hT l N E O P hP τ hN hOut hτ χ0 hs0 fun u h => (hk0 u).2 h
  obtain ⟨c1, hc1⟩ := hs0 (Multiplicative.ofAdd 1)
  obtain ⟨k, hk⟩ := hgen c1
  let χ1 : CompletionUnits w →* Multiplicative (ZMod (l ^ N)) := (powMonoidHom k).comp χ0
  have h1b : χ1 b = Multiplicative.ofAdd 1 := by
    change χ0 b ^ k = _; rw [← hk, hc1]
  have hkt : ((k : ℕ) : ZMod (l ^ N)) * Multiplicative.toAdd (χ0 b) = 1 := by
    have := congrArg Multiplicative.toAdd h1b
    change Multiplicative.toAdd (χ0 b ^ k) = _ at this
    rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at this; exact this
  have hker : ∀ u, χ1 u = 1 → ∃ z : (FinitePlaceCompletion w)ˣ, (u : (FinitePlaceCompletion w)ˣ) = z ^ (l ^ N) := fun u hu => by
    refine (hk0 u).1 ?_
    have e := congrArg Multiplicative.toAdd hu
    change Multiplicative.toAdd (χ0 u ^ k) = _ at e
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul] at e
    apply Multiplicative.toAdd.injective
    rw [toAdd_one]
    calc Multiplicative.toAdd (χ0 u) = ((k : ZMod (l ^ N)) * Multiplicative.toAdd (χ0 b)) *
          Multiplicative.toAdd (χ0 u) := by rw [hkt, one_mul]
      _ = Multiplicative.toAdd (χ0 b) * ((k : ZMod (l ^ N)) * Multiplicative.toAdd (χ0 u)) := by ring
      _ = 0 := by rw [e, mul_zero]
  have hv0 : ∀ v ∈ O.U, evI w (1, v.val) ∈ CompletionUnits w := fun v hv => (O.hU v).1 hv w hw
  have hσw : E.p φ • w = w :=
    MulAction.mem_stabilizer_iff.1 ((hS l E P hP φ hOut hφ).symm ▸ Subgroup.mem_zpowers (E.p φ))
  have hinv : ∀ v ∈ O.U, psiL O χ1 (o (E.p φ) • v) = psiL O χ1 v := fun v hv => by
    obtain ⟨z, hz⟩ := inv_aux O (E.p φ) hσw (hI l N E P hP φ hN hOut hloc hφ) v (hv0 v hv)
    change Multiplicative.toAdd (extendUnitCharacter₂ χ1 (evI w (1, (o (E.p φ) • v).val))) =
      Multiplicative.toAdd (extendUnitCharacter₂ χ1 (evI w (1, v.val)))
    rw [hz, map_mul, extendUnitCharacter_pow, mul_one]
  refine ⟨psiL O χ1, (localCharacterOnSp hF hw χ1).comp (TateDataModule O).toAddSubgroup.subtype,
    GroupRingModuleOfAction.mk _ (atI w b).2, ?_⟩
  exact
    { loc := f_loc O χ1
      chi := f_chi hF hw χ1
      supp := f_supp O b
      mem := f_mem O b
      one := f_one O χ1 b h1b
      tau := ⟨E.p_one.2 (E.unr P hP hOut hτ.1), 0, by rw [smul_zero, add_zero]; exact htau⟩
      gen := f_gen O hw χ1 b h1b hker
      ker := f_ker O hw χ1 hker
      stab := hS l E P hP φ hOut hφ
      inv := hinv
      invC := localCharacterOnSp_smul_invariant hF hw χ1 (E.p φ) hinv }

end FramedDeformation.GreenbergWiles₄.TameCharacterExistence
end
end
section

theorem FramedDeformation.GreenbergWiles₄.chiEx_holds (h1 : FramedDeformation.GreenbergWiles₄.TameCharacterStatements.TameCharacterModPrimePow) (h2 : FramedDeformation.GreenbergWiles₄.TameCharacterStatements.Stab) (h3 : FramedDeformation.GreenbergWiles₄.TameCharacterStatements.Inv)
    (h4 : FramedDeformation.GreenbergWiles₄.TameCharacterStatements.Tau) : FramedDeformation.GreenbergWiles₄.ChiEx :=
  FramedDeformation.GreenbergWiles₄.TameCharacterExistence.chiEx_of h1 h2 h3 h4

end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F NumberField IsDedekindDomain PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.SplittingFieldTranslation WithZero
noncomputable section
namespace FramedDeformation.GreenbergWiles₄
namespace HenselUnitRoot
variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem lt_one_le {x : WithZero (Multiplicative ℤ)} (h : x < 1) : x ≤ exp (-1) := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp
  · rw [← exp_log h0] at h ⊢
    rw [← exp_zero, exp_lt_exp] at h
    rw [exp_le_exp]; omega

theorem step {p : ℕ} (hp : Valued.v (p : FinitePlaceCompletion v) < 1) (a : FinitePlaceCompletion v) (ha : Valued.v (a - 1) < 1) :
    Valued.v (a ^ p - 1) ≤ Valued.v (a - 1) * exp (-1) := by
  have h1 : Valued.v a = 1 := by
    rw [← add_sub_cancel 1 a]; exact Valuation.map_one_add_of_lt _ ha
  have h2 : ∀ i : ℕ, Valued.v (a ^ i - 1) < 1 := fun i => by
    rw [← mul_geom_sum, map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right' ?_) ha
    exact Valuation.map_sum_le _ fun j _ => by rw [map_pow, h1, one_pow]
  rw [← mul_geom_sum, map_mul]
  refine mul_le_mul_right (lt_one_le ?_) _
  have e : ∑ i ∈ Finset.range p, a ^ i = (p : FinitePlaceCompletion v) + ∑ i ∈ Finset.range p, (a ^ i - 1) := by
    simp [Finset.sum_sub_distrib]
  rw [e]
  exact Valuation.map_add_lt _ hp (Valuation.map_sum_lt _ one_ne_zero fun i _ => h2 i)

theorem iter {p : ℕ} (hp : Valued.v (p : FinitePlaceCompletion v) < 1) (a : FinitePlaceCompletion v) (ha : Valued.v (a - 1) < 1) (k : ℕ) :
    Valued.v (a ^ p ^ k - 1) ≤ exp (-(k : ℤ)) ∧ Valued.v (a ^ p ^ k - 1) < 1 := by
  induction k with
  | zero => simpa using ⟨ha.le, ha⟩
  | succ k ih =>
    have h := step v hp _ ih.2
    rw [← pow_mul, ← pow_succ] at h
    have h' : Valued.v (a ^ p ^ (k + 1) - 1) ≤ exp (-((k + 1 : ℕ) : ℤ)) := by
      refine h.trans ((mul_le_mul_left ih.1 _).trans (le_of_eq ?_))
      rw [← exp_add]; congr 1; push_cast; ring
    exact ⟨h', lt_of_le_of_lt h' (by rw [← exp_zero, exp_lt_exp]; omega)⟩

theorem idx {n : ℕ} (hn : 0 < n) (hμ : Nat.card {z : FinitePlaceCompletion v // z ^ n = 1} = n) (hlv : (n : 𝓞 K) ∉ v.asIdeal) :
    Nat.card (CompletionUnits v ⧸ ((powMonoidHom n : (FinitePlaceCompletion v)ˣ →* (FinitePlaceCompletion v)ˣ).range).subgroupOf (CompletionUnits v)) = n := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨m, hm, hm0⟩ := exists_unit_natCast_order_zero v hn.ne' hlv
  have hP := ClassFieldsTheory.locPow ClassFieldsTheory.herbrandQuotientProperties_holds K v n m hm
  rw [hμ, hm0] at hP
  simp only [Int.toNat_zero, pow_zero, mul_one] at hP
  set P : Subgroup (FinitePlaceCompletion v)ˣ := (powMonoidHom n : (FinitePlaceCompletion v)ˣ →* (FinitePlaceCompletion v)ˣ).range
  obtain ⟨π, hπ⟩ := ex_pi v
  have hs : Function.Surjective (valuationModEll v n) := fun t => by
    refine ⟨π ^ (Multiplicative.toAdd t).val, ?_⟩
    simp [valuationModEll, completion_ord_zpow, ← zpow_natCast, hπ]
  have hker : (valuationModEll v n).ker = CompletionUnits v ⊔ P := by
    ext a
    constructor
    · intro ha
      change Multiplicative.ofAdd _ = 1 at ha
      rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff, ZMod.intCast_zmod_eq_zero_iff_dvd] at ha
      obtain ⟨j, hj⟩ := ha
      refine Subgroup.mem_sup.2 ⟨a * π ^ (-od a), split hπ a, (π ^ j) ^ n, ⟨π ^ j, rfl⟩, ?_⟩
      rw [hj, ← zpow_natCast, ← zpow_mul, mul_assoc, ← zpow_add, show -((n : ℤ) * j) + j * n = 0 by ring,
        zpow_zero, mul_one]
    · intro ha
      obtain ⟨u, hu, y, ⟨z, rfl⟩, rfl⟩ := Subgroup.mem_sup.1 ha
      change Multiplicative.ofAdd _ = 1
      rw [completion_ord_mul, mem_completionUnits_iff_ord.1 hu, zero_add, powMonoidHom_apply, ← zpow_natCast, completion_ord_zpow]
      simp
  have h1 : (CompletionUnits v ⊔ P).index = n := by
    rw [← hker, Subgroup.index_ker, MonoidHom.range_eq_top.2 hs, Subgroup.card_top]
    exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod n)
  have h2 := Subgroup.relIndex_mul_index (le_sup_right : P ≤ CompletionUnits v ⊔ P)
  rw [h1, hP, Subgroup.relIndex_sup_right] at h2
  have h3 : P.relIndex (CompletionUnits v) = n := Nat.eq_of_mul_eq_mul_right hn h2
  rw [← Subgroup.index_eq_card]; exact h3

theorem root_unit {n : ℕ} (hn : 0 < n) (u : CompletionUnits v) (z : (FinitePlaceCompletion v)ˣ) (h : (u : (FinitePlaceCompletion v)ˣ) = z ^ n) : z ∈ CompletionUnits v := by
  have h1 : od (z ^ (n : ℤ)) = 0 := by rw [zpow_natCast, ← h]; exact mem_completionUnits_iff_ord.1 u.2
  rw [completion_ord_zpow] at h1
  exact mem_completionUnits_iff_ord.2 ((mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hn.ne'))
end HenselUnitRoot
open HenselUnitRoot

theorem hens_holds : TameCharacterStatements.Hens := by
  intro K _ _ v L hL hLv a ha
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  have := v.isPrime
  obtain ⟨p, hc⟩ := CharP.exists (𝓞 K ⧸ v.asIdeal)
  have : IsDomain (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.isDomain _
  have hp : p.Prime := CharP.char_is_prime (𝓞 K ⧸ v.asIdeal) p
  have hpv : (p : 𝓞 K) ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]; exact CharP.cast_eq_zero _ p
  have hco : p.Coprime L := (Nat.Prime.coprime_iff_not_dvd hp).2 fun ⟨c, e⟩ =>
    hLv (by rw [e, Nat.cast_mul]; exact v.asIdeal.mul_mem_right _ hpv)
  have hv : Valued.v (p : FinitePlaceCompletion v) < 1 := by
    have h1 : Valued.v (algebraMap K (FinitePlaceCompletion v) (algebraMap (𝓞 K) K (p : 𝓞 K))) < 1 := by
      rw [val_alg, HeightOneSpectrum.valuation_of_algebraMap]
      exact (v.intValuation_lt_one_iff_mem _).2 hpv
    rwa [map_natCast, map_natCast] at h1
  set P : Subgroup (FinitePlaceCompletion v)ˣ := (powMonoidHom L : (FinitePlaceCompletion v)ˣ →* (FinitePlaceCompletion v)ˣ).range
  have ho : (P : Set (FinitePlaceCompletion v)ˣ) ∈ 𝓝 1 := (IsPerfectModEll.pow_open v hL).mem_nhds P.one_mem
  have hemb : Topology.IsInducing (Units.val : (FinitePlaceCompletion v)ˣ → FinitePlaceCompletion v) := Units.isEmbedding_val₀.isInducing
  rw [hemb.nhds_eq_comap, Filter.mem_comap] at ho
  obtain ⟨s, hs, hsP⟩ := ho
  have hs' : (fun x : FinitePlaceCompletion v => x + 1) ⁻¹' s ∈ 𝓝 (0 : FinitePlaceCompletion v) :=
    (continuous_add_right 1).continuousAt.preimage_mem_nhds (by simpa using hs)
  obtain ⟨N, hN⟩ := small v hs'
  obtain ⟨k, hk⟩ : ∃ k : ℕ, -(k : ℤ) ≤ N := ⟨(-N).toNat, by omega⟩
  have h1 : a ^ p ^ k ∈ P := hsP (by
    have := hN _ ((iter v hv a ha k).1.trans (exp_le_exp.2 hk))
    simpa using this)
  have h2 : a ^ L ∈ P := ⟨a, rfl⟩
  have h3 : a ∈ P := by
    have e := Nat.gcd_eq_gcd_ab (p ^ k) L
    rw [(Nat.Coprime.pow_left k hco).gcd_eq_one] at e
    have : a = (a ^ p ^ k) ^ Nat.gcdA (p ^ k) L * (a ^ L) ^ Nat.gcdB (p ^ k) L := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← e]; simp
    rw [this]
    exact P.mul_mem (P.zpow_mem h1 _) (P.zpow_mem h2 _)
  obtain ⟨z, hz⟩ := h3
  exact ⟨z, hz.symm⟩

theorem tameCharacterModPrimePow_holds : TameCharacterStatements.TameCharacterModPrimePow := by
  intro K _ _ v l N hl h1 hN hlv
  have : Fact l.Prime := ⟨hl⟩
  have hLv : ((l ^ N : ℕ) : 𝓞 K) ∉ v.asIdeal := fun h => by
    rw [Nat.cast_pow] at h
    exact hlv (v.isPrime.mem_of_pow_mem _ h)
  have c1 := idx v hl.pos h1 hlv
  have cN := idx v (pow_pos hl.pos N) hN hLv
  set P1 := ((powMonoidHom l : (FinitePlaceCompletion v)ˣ →* (FinitePlaceCompletion v)ˣ).range).subgroupOf (CompletionUnits v) with hP1
  set PN := ((powMonoidHom (l ^ N) : (FinitePlaceCompletion v)ˣ →* (FinitePlaceCompletion v)ˣ).range).subgroupOf (CompletionUnits v) with hPN
  have : Finite (CompletionUnits v ⧸ P1) := Nat.finite_of_card_ne_zero (c1 ▸ hl.ne_zero)
  have : IsCyclic (CompletionUnits v ⧸ P1) := isCyclic_of_prime_card c1
  obtain ⟨g0, hg0⟩ := IsCyclic.exists_generator (α := CompletionUnits v ⧸ P1)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g0
  have key : ∀ (j : ℕ) (a : CompletionUnits v), ∃ (k : ℤ) (b : CompletionUnits v), a = g ^ k * b ^ l ^ j := fun j => by
    induction j with
    | zero => exact fun a => ⟨0, a, by simp⟩
    | succ j ih =>
      intro a
      obtain ⟨k, b, e⟩ := ih a
      obtain ⟨i, hi⟩ := hg0 (b : CompletionUnits v ⧸ P1)
      have : (g ^ i)⁻¹ * b ∈ P1 := QuotientGroup.eq.1 (by rw [← hi]; rfl)
      obtain ⟨z, hz⟩ := Subgroup.mem_subgroupOf.1 this
      have hzu := root_unit v hl.pos _ z hz.symm
      have e2 : b = g ^ i * (⟨z, hzu⟩ : CompletionUnits v) ^ l := by
        rw [← inv_mul_eq_iff_eq_mul]; exact Subtype.ext hz.symm
      refine ⟨k + i * (l ^ j : ℕ), ⟨z, hzu⟩, ?_⟩
      rw [e, e2, mul_pow, ← pow_mul, ← pow_succ', zpow_add, zpow_mul, zpow_natCast, mul_assoc]
  have : IsCyclic (CompletionUnits v ⧸ PN) := ⟨⟨(g : CompletionUnits v ⧸ PN), fun x => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨k, b, e⟩ := key N a
    refine ⟨k, QuotientGroup.eq.2 ?_⟩
    rw [e, inv_mul_cancel_left]
    exact Subgroup.mem_subgroupOf.2 ⟨b, rfl⟩⟩⟩
  have : NeZero (l ^ N) := ⟨(pow_pos hl.pos N).ne'⟩
  let e : (CompletionUnits v ⧸ PN) ≃* Multiplicative (ZMod (l ^ N)) :=
    mulEquivOfCyclicCardEq (cN.trans ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _)).symm)
  refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' _), e.surjective.comp (QuotientGroup.mk'_surjective _),
    fun u => ?_⟩
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.map_eq_one_iff, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  exact ⟨fun ⟨z, hz⟩ => ⟨z, hz.symm⟩, fun ⟨z, hz⟩ => ⟨z, hz.symm⟩⟩

end FramedDeformation.GreenbergWiles₄
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField

noncomputable section
namespace FramedDeformation.GreenbergWiles₄.TaylorWilesStatements

def EpsChar : Prop := ∀ (p N : ℕ) (F : Fld) (Λ : Type) [CommRing Λ] (ε : G → Λ), p.Prime → (p : Λ) ^ N = 0 →
  (∀ g ∈ Gal F, ∀ n : ℕ, (∀ ζ : Qb, ζ ^ p ^ N = 1 → g ζ = ζ ^ n) → ε g = n) →
  ∀ g ∈ Gal F, IsUnit (ε g) ∧ ∀ h ∈ Gal F, ε (g * h) = ε g * ε h

def LtEx : Prop := ∀ (p N : ℕ) (F : Fld) (Λ ω : Type) [CommRing Λ] [Fintype ω] [DecidableEq ω]
  (a : G → Matrix ω ω Λ) (ε : G → Λ) (T : Finset (Ideal Zb)) (c : InfinitePlace F → Gal F) (M : Fld),
  IsUnramifiedTorsionGaloisModule p N F a ε T c → FiniteDimensional ℚ M → GalOver F M → (∀ g ∈ Gal M, a g = 1) →
  ∃ Lt : Fld, FiniteDimensional ℚ Lt ∧ GalOver F Lt ∧ M ≤ Lt ∧ cyc (p ^ N) ≤ Lt ∧
    ∀ (D : Type) [AddCommGroup D] [Module Λ D] [Finite D] (x : Gal F → ω → D),
      Coc F (twistedDualAction₂ a ε) T (Fin.elim0 : Fin 0 → Ideal Zb) x → ∀ g : Gal F, (g : G) ∈ Gal Lt → x g = 0

def Kill : Prop := ∀ (F L : Fld) (Λ ω : Type) [CommRing Λ] [Fintype ω] [DecidableEq ω]
  (a : G → Matrix ω ω Λ) (ε : G → Λ) (u k : ℕ) (e : Fin u → Fin k → ω → Λ) (β : Λ) (σ₀ : G)
  (H : Subgroup G) (D : Type) [AddCommGroup D] [Module Λ D] (x : Gal F → ω → D),
  (∀ g h : Gal F, x (g * h) = x g + act (twistedDualAction₂ a ε g) (x h)) →
  (∀ g ∈ Gal F, ∀ h ∈ Gal F, twistedDualAction₂ a ε (g * h) = twistedDualAction₂ a ε g * twistedDualAction₂ a ε h) → Gal L ≤ Gal F →
  (∀ g ∈ Gal F, ∀ h ∈ Gal F, g ∉ Gal L → h ∉ Gal L → g * h ∈ Gal L) →
  H ≤ Gal L → (∀ γ ∈ Gal F, ∀ g ∈ H, γ * g * γ⁻¹ ∈ H) → (∀ g ∈ H, twistedDualAction₂ a ε g = 1) →
  (∀ γ ∈ Gal F, IsUnit (ε γ)) →
  (∀ g : Gal F, (g : G) ∈ H → ∀ i b, ∑ j, e i b j • x g j = 0) →
  (∀ w : ω → Λ, β • w ∈ Submodule.span Λ {x | ∃ g ∈ Gal F, ∃ i b, x = a g *ᵥ e i b}) →
  σ₀ ∈ Gal L → (∀ g ∈ Gal L, σ₀ * g * σ₀⁻¹ * g⁻¹ ∈ H) → a σ₀⁻¹ = 1 → ε σ₀ - 1 ∣ β →
  ∃ m : ω → D, ∀ g : Gal F, (2 * β) ^ 3 • x g = act (twistedDualAction₂ a ε g) m - m

def SelmerChebotarevTamePrimes : Prop := ∀ (p : ℕ) (F N1 Nf : Fld) (B : Finset ℕ) (g : G), p.Prime → TR F → FiniteDimensional ℚ N1 →
  FiniteDimensional ℚ Nf → GalOver ⊥ Nf → F ≤ N1 → N1 ≤ Nf → g ∈ Gal N1 → (∀ q ∈ B, q.Prime) → p ∈ B →
  FramedDeformation.T.TameEx → ∃ (P : Ideal Zb) (φ τ : G), P.IsMaximal ∧ Off B P ∧ Dec P ≤ Gal N1 ∧ IsFrob F P φ ∧
    φ⁻¹ * g ∈ Gal Nf ∧ TameGen p F P τ

end FramedDeformation.GreenbergWiles₄.TaylorWilesStatements
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField

noncomputable section
namespace FramedDeformation.GreenbergWiles₄.CyclotomicNormalClosureAction

theorem galOver_normalClosure {k N : Fld} (h : k ≤ N) : GalOver k (IntermediateField.normalClosure ℚ N Qb) := by
  have : Normal ℚ (IntermediateField.normalClosure ℚ N Qb) := normalClosure.normal ℚ N Qb
  have hm : ∀ (σ : G) (y : Qb), y ∈ IntermediateField.normalClosure ℚ N Qb →
      σ y ∈ IntermediateField.normalClosure ℚ N Qb := fun σ y hy => by
    rw [show σ y = algebraMap (IntermediateField.normalClosure ℚ N Qb) Qb
      (σ.restrictNormal (IntermediateField.normalClosure ℚ N Qb) (⟨y, hy⟩ : IntermediateField.normalClosure ℚ N Qb)) from
        (AlgEquiv.restrictNormal_commutes σ _ (⟨y, hy⟩ : IntermediateField.normalClosure ℚ N Qb)).symm]
    exact SetLike.coe_mem _
  refine ⟨h.trans (IntermediateField.le_normalClosure N), fun s _ t ht => mem_Gal.2 fun x hx => ?_⟩
  show s (t (s⁻¹ x)) = x
  rw [mem_Gal.1 ht _ (hm _ _ hx)]
  show (s * s⁻¹) x = x
  rw [mul_inv_cancel]; rfl

theorem cyc_ab {n : ℕ} (h0 : 0 < n) (a b : G) : a * b * a⁻¹ * b⁻¹ ∈ Gal (cyc n) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb n
  have k : ∀ g : G, ∃ i, ∀ z : Qb, z ^ n = 1 → g z = z ^ i := fun g => by
    obtain ⟨i, -, e⟩ := hζ.eq_pow_of_pow_eq_one (ξ := g ζ) (by rw [← map_pow, hζ.pow_eq_one, map_one])
    refine ⟨i, fun z hz => ?_⟩
    obtain ⟨m, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    rw [map_pow, ← e, ← pow_mul, ← pow_mul, mul_comm]
  obtain ⟨i, hi⟩ := k a
  obtain ⟨j, hj⟩ := k b
  refine mem_Gal_cyc.2 fun z hz => ?_
  have y : (a⁻¹ (b⁻¹ z)) ^ n = 1 := by rw [← map_pow, ← map_pow, hz, map_one, map_one]
  have e : a (b (a⁻¹ (b⁻¹ z))) = b (a (a⁻¹ (b⁻¹ z))) := by
    rw [hj _ y, hi _ y, map_pow, map_pow, hj _ y, hi _ y, ← pow_mul, ← pow_mul, mul_comm]
  simp only [AlgEquiv.mul_apply]
  rw [e]; simp

theorem conj_mem_gal_cyclotomic₂ (n : ℕ) (s t : G) (ht : t ∈ Gal (cyc n)) : s * t * s⁻¹ ∈ Gal (cyc n) :=
  mem_Gal_cyc.2 fun z hz => by
    have e := mem_Gal_cyc.1 ht (s⁻¹ z) (by rw [← map_pow, hz, map_one])
    simp only [AlgEquiv.mul_apply]
    rw [e]; exact AlgEquiv.apply_symm_apply s z

theorem exists_nf (F Lt K Y : Fld) [FiniteDimensional ℚ Lt] [FiniteDimensional ℚ K]
    [FiniteDimensional ℚ Y] (h : F ≤ Lt) : ∃ Nf : Fld, FiniteDimensional ℚ Nf ∧ GalOver F Nf ∧
    Lt ≤ Nf ∧ K ≤ Nf ∧ Y ≤ Nf := by
  have hl := IntermediateField.le_normalClosure ((Lt ⊔ K ⊔ Y : Fld))
  exact ⟨IntermediateField.normalClosure ℚ ((Lt ⊔ K ⊔ Y : Fld)) Qb, inferInstance,
    galOver_normalClosure (h.trans (le_sup_left.trans le_sup_left)), (le_sup_left.trans le_sup_left).trans hl,
    (le_sup_right.trans le_sup_left).trans hl, le_sup_right.trans hl⟩

def GaloisCoreIntersection (M K c1 c2 F : Fld) : Subgroup G where
  carrier := {g | g ∈ Gal M ∧ g ∈ Gal c1 ∧ g ∈ Gal c2 ∧ ∀ γ ∈ Gal F, γ * g * γ⁻¹ ∈ Gal K}
  mul_mem' := by
    rintro a b ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
    refine ⟨mul_mem a1 b1, mul_mem a2 b2, mul_mem a3 b3, fun γ hγ => ?_⟩
    have := mul_mem (a4 γ hγ) (b4 γ hγ)
    convert this using 1; group
  one_mem' := ⟨one_mem _, one_mem _, one_mem _, fun γ _ => by simp⟩
  inv_mem' := by
    rintro a ⟨a1, a2, a3, a4⟩
    refine ⟨inv_mem a1, inv_mem a2, inv_mem a3, fun γ hγ => ?_⟩
    have := inv_mem (a4 γ hγ)
    convert this using 1; group

theorem same_nat {k : Fld} {P P' : Ideal Zb} (h : Same k P P') {r : ℕ} (hr : (r : Zb) ∈ P) :
    (r : Zb) ∈ P' := by
  obtain ⟨g, -, rfl⟩ := h
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have e : g⁻¹ • (r : Zb) = (r : Zb) := map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) r
  rw [e]; exact hr

theorem act_one {Λ ω D : Type} [CommRing Λ] [Fintype ω] [DecidableEq ω] [AddCommGroup D] [Module Λ D]
    (v : ω → D) : act (1 : Matrix ω ω Λ) v = v := by
  funext i
  simp [act, Matrix.one_apply, ite_smul]

theorem act_smul_one {Λ ω D : Type} [CommRing Λ] [Fintype ω] [DecidableEq ω] [AddCommGroup D]
    [Module Λ D] (t : Λ) (v : ω → D) : act (t • (1 : Matrix ω ω Λ)) v = t • v := by
  funext i
  simp [act, Matrix.one_apply, ite_smul]

end FramedDeformation.GreenbergWiles₄.CyclotomicNormalClosureAction
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField FramedDeformation.GreenbergWiles₄.CyclotomicNormalClosureAction

noncomputable section
namespace FramedDeformation.GreenbergWiles₄.TaylorWilesExistence

theorem twEx (hE : TaylorWilesStatements.EpsChar) (hL : TaylorWilesStatements.LtEx) (hK : TaylorWilesStatements.Kill) (hS : TaylorWilesStatements.SelmerChebotarevTamePrimes)
    (hT : FramedDeformation.T.TameEx) : FramedDeformation.T.ExistsTaylorWilesPrimes := by
  intro p N F L Λ ω _ _ _ a ε T c u k h e β σ₀ M K gs cm fM gM hLM haM fK hcomm hh hspan hσL hσc haσ hdiv
  classical
  obtain ⟨Lt, fLt, gLt, hMLt, hcLt, hxLt⟩ := hL p N F Λ ω a ε T c M gs fM gM haM
  have hp := gs.prime
  have hFL : Gal L ≤ Gal F := Gal_anti cm.le
  have hLMg : Gal M ≤ Gal L := Gal_anti hLM
  have hMLtg : Gal Lt ≤ Gal M := Gal_anti hMLt
  have hLF : ∀ γ ∈ Gal F, ∀ l ∈ Gal L, γ * l * γ⁻¹ ∈ Gal L := fun γ hγ l hl => by
    by_cases h1 : γ ∈ Gal L
    · exact mul_mem (mul_mem h1 hl) (inv_mem h1)
    · have h2 : γ * l ∉ Gal L := fun h3 => h1 (by simpa using mul_mem h3 (inv_mem hl))
      have h3 : γ⁻¹ ∉ Gal L := fun h4 => h1 (by simpa using inv_mem h4)
      exact cm.two _ (mul_mem hγ (hFL hl)) _ (inv_mem hγ) h2 h3
  have : (Gal Lt).FiniteIndex := WeilDeligneTheory.finiteIndex_gal_of_finiteDimensional Lt
  have : Finite (Gal F ⧸ (Gal Lt).subgroupOf (Gal F)) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨q, ι, cl, hιcl⟩ : ∃ (q : ℕ) (ι : Fin q → Fin u) (cl : Fin q → Gal F ⧸ (Gal Lt).subgroupOf (Gal F)),
      ∀ i x, ∃ j, ι j = i ∧ cl j = x := by
    let eC := (Finite.equivFin (Gal F ⧸ (Gal Lt).subgroupOf (Gal F))).symm
    refine ⟨u * Nat.card (Gal F ⧸ (Gal Lt).subgroupOf (Gal F)), fun j => (finProdFinEquiv.symm j).1,
      fun j => eC (finProdFinEquiv.symm j).2, fun i x => ⟨finProdFinEquiv (i, eC.symm x), by simp, by simp⟩⟩
  obtain ⟨H, hH⟩ : ∃ H : ℕ → Subgroup G, ∀ n g, g ∈ H n ↔ g ∈ Gal M ∧ g ∈ Gal (cyc (p ^ N)) ∧
      g ∈ Gal (cyc (p ^ (N + n + 2))) ∧ ∀ γ ∈ Gal F, γ * g * γ⁻¹ ∈ Gal (K n) :=
    ⟨fun n => GaloisCoreIntersection M (K n) (cyc (p ^ N)) (cyc (p ^ (N + n + 2))) F, fun _ _ => Iff.rfl⟩
  have hsel : ∀ n (j : Fin q), ∃ g' : Gal F, (g' : G) ∈ H n ∧
      ((∃ g : Gal F, (g : G) ∈ H n ∧ (g : Gal F ⧸ (Gal Lt).subgroupOf (Gal F)) = cl j) →
        (g' : Gal F ⧸ (Gal Lt).subgroupOf (Gal F)) = cl j) := by
    intro n j
    by_cases hx : ∃ g : Gal F, (g : G) ∈ H n ∧ (g : Gal F ⧸ (Gal Lt).subgroupOf (Gal F)) = cl j
    · obtain ⟨g, h1, h2⟩ := hx; exact ⟨g, h1, fun _ => h2⟩
    · exact ⟨1, one_mem _, fun h => (hx h).elim⟩
  choose gsl hgsl using hsel
  have fc : ∀ m : ℕ, FiniteDimensional ℚ (cyc (p ^ m)) := fun m => AutomorphyLiftingStatement.fd_cyc (pow_pos hp.pos m)
  have hnf : ∀ n : ℕ, ∃ Nf : Fld, FiniteDimensional ℚ Nf ∧ GalOver ⊥ Nf ∧ Lt ≤ Nf ∧ K n ≤ Nf ∧
      L ⊔ cyc (p ^ (N + n + 2)) ≤ Nf := fun n => by
    have := fK n; have := fc (N + n + 2); have := cm.fd
    exact exists_nf ⊥ Lt (K n) (L ⊔ cyc (p ^ (N + n + 2))) bot_le
  choose Nf fNf gNf hNf1 hNf2 hNf3 using hnf
  have hrr : ∀ P : Ideal Zb, ∃ r : ℕ, P.IsMaximal → r.Prime ∧ (r : Zb) ∈ P := fun P => by
    by_cases hP : P.IsMaximal
    · obtain ⟨r, h1, h2⟩ := CharactersWithLocalConditions.exists_prime_under P; exact ⟨r, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => (hP h).elim⟩
  choose rr hrr using hrr
  obtain ⟨B0, hB0, hpB0, hTB0⟩ : ∃ B0 : Finset ℕ, (∀ r ∈ B0, r.Prime) ∧ p ∈ B0 ∧ ∀ P ∈ T, rr P ∈ B0 := by
    refine ⟨insert p (T.image rr), fun r hr => ?_, Finset.mem_insert_self _ _,
      fun P hP => Finset.mem_insert_of_mem (Finset.mem_image_of_mem rr hP)⟩
    rcases Finset.mem_insert.1 hr with rfl | hr
    · exact hp
    · obtain ⟨P', hP', rfl⟩ := Finset.mem_image.1 hr
      exact (hrr P' (gs.reps.1 P' hP')).1
  have hgF : ∀ n (j : Fin q), (gsl n j : G) ∈ Gal F := fun n j => (gsl n j).2
  have hhF : ∀ i, h i ∈ Gal F := fun i => hFL (hh i).1
  obtain ⟨tg, htgj, htgN1⟩ : ∃ tg : ℕ → ℕ → G, (∀ n (j : Fin q), tg n j = (gsl n j : G) * h (ι j)) ∧
      ∀ n m, tg n m ∈ Gal (L ⊔ cyc (p ^ (N + n + 2))) := by
    refine ⟨fun n m => if hm : m < q then (gsl n ⟨m, hm⟩ : G) * h (ι ⟨m, hm⟩) else 1,
      fun n j => by simp [j.2], fun n m => ?_⟩
    by_cases hm : m < q
    · simp only [dif_pos hm]
      obtain ⟨g1, -, g3, -⟩ := (hH n _).1 (hgsl n ⟨m, hm⟩).1
      exact mem_Gal_sup.2 ⟨mul_mem (hLMg g1) (hh _).1, mul_mem g3 ((hh _).2 _)⟩
    · simp only [dif_neg hm]; exact one_mem _
  have hpick : ∀ n (B : Finset ℕ) (g : G), ∃ (P : Ideal Zb) (φ τ : G), (∀ r ∈ B, r.Prime) → p ∈ B →
      g ∈ Gal (L ⊔ cyc (p ^ (N + n + 2))) → P.IsMaximal ∧ Off B P ∧
      Dec P ≤ Gal (L ⊔ cyc (p ^ (N + n + 2))) ∧ IsFrob F P φ ∧ φ⁻¹ * g ∈ Gal (Nf n) ∧ TameGen p F P τ := by
    intro n B g
    by_cases hB : (∀ r ∈ B, r.Prime) ∧ p ∈ B ∧ g ∈ Gal (L ⊔ cyc (p ^ (N + n + 2)))
    · have := fc (N + n + 2); have := cm.fd
      obtain ⟨P, φ, τ, hh'⟩ := hS p F (L ⊔ cyc (p ^ (N + n + 2))) (Nf n) B g hp gs.tr inferInstance
        (fNf n) (gNf n) (cm.le.trans le_sup_left) (hNf3 n) hB.2.2 hB.1 hB.2.1 hT
      exact ⟨P, φ, τ, fun _ _ _ => hh'⟩
    · exact ⟨⊥, 1, 1, fun h1 h2 h3 => (hB ⟨h1, h2, h3⟩).elim⟩
  choose Pf φf τf hpf using hpick
  obtain ⟨Bs, hBs0, hBsS⟩ : ∃ Bs : ℕ → ℕ → Finset ℕ, (∀ n, Bs n 0 = B0) ∧
      ∀ n m, Bs n (m + 1) = insert (rr (Pf n (Bs n m) (tg n m))) (Bs n m) :=
    ⟨fun n m => Nat.rec (motive := fun _ => Finset ℕ) B0 (fun m B => insert (rr (Pf n B (tg n m))) B) m,
      fun _ => rfl, fun _ _ => rfl⟩
  have hgood : ∀ n m, (∀ r ∈ Bs n m, r.Prime) ∧ p ∈ Bs n m := by
    intro n m
    induction m with
    | zero => rw [hBs0]; exact ⟨hB0, hpB0⟩
    | succ m ih =>
      rw [hBsS]
      have := (hpf n (Bs n m) (tg n m) ih.1 ih.2 (htgN1 n m)).1
      refine ⟨fun r hr => ?_, Finset.mem_insert_of_mem ih.2⟩
      rcases Finset.mem_insert.1 hr with rfl | hr
      · exact (hrr _ this).1
      · exact ih.1 r hr
  have hspec := fun n m => hpf n (Bs n m) (tg n m) (hgood n m).1 (hgood n m).2 (htgN1 n m)
  have hmono : ∀ n m m', m ≤ m' → Bs n m ⊆ Bs n m' := by
    intro n m m' hmm
    induction hmm with
    | refl => exact Finset.Subset.refl _
    | step _ ih => rw [hBsS]; exact ih.trans (Finset.subset_insert _ _)
  have hB0s : ∀ n m, B0 ⊆ Bs n m := fun n m => hBs0 n ▸ hmono n 0 m (Nat.zero_le _)
  refine ⟨q, ι, fun n => ⟨fun j => Pf n (Bs n j) (tg n j), fun j => φf n (Bs n j) (tg n j),
    fun j => τf n (Bs n j) (tg n j)⟩, fun n => ⟨⟨fun j => (hspec n j).1, ?_, ?_, ?_,
    fun j => (hspec n j).2.2.2.1, fun j => (hspec n j).2.2.2.2.2⟩, fun j => ⟨?_, ?_⟩, ?_⟩⟩
  · intro j P' hP' hs
    have hm := hrr P' (gs.reps.1 P' hP')
    exact (hspec n j).2.1 (rr P') (hB0s n j (hTB0 P' hP')) hm.1 (same_nat hs hm.2)
  · intro i j hs
    by_contra hij
    have key : ∀ i j : Fin q, (i : ℕ) < j → Same F (Pf n (Bs n i) (tg n i)) (Pf n (Bs n j) (tg n j)) → False :=
      fun i j hlt hs => by
        have hr := hrr _ (hspec n i).1
        have hmem : rr (Pf n (Bs n i) (tg n i)) ∈ Bs n j :=
          hmono n (i + 1) j hlt (by rw [hBsS]; exact Finset.mem_insert_self _ _)
        exact (hspec n j).2.1 _ hmem hr.1 (same_nat hs hr.2)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · exact key i j hlt hs
    · exact key j i hlt hs.symm
  · intro j g hg
    obtain ⟨h1, h2⟩ := mem_Gal_sup.1 ((hspec n j).2.2.1 hg.1)
    exact Subgroup.mem_inf.2 ⟨h1, h2⟩
  · exact fun g hg => (mem_Gal_sup.1 ((hspec n j).2.2.1 hg)).1
  · have h1 : (φf n (Bs n j) (tg n j))⁻¹ * ((gsl n j : G) * h (ι j)) ∈ Gal (Nf n) := by
      have := (hspec n j).2.2.2.2.1; nth_rewrite 2 [htgj n j] at this; exact this
    have hr1 : _ ∈ Gal Lt := Gal_anti (hNf1 n) h1
    have hr2 : _ ∈ Gal (K n) := Gal_anti (hNf2 n) h1
    obtain ⟨g1, -, -, g4⟩ := (hH n _).1 (hgsl n j).1
    have e : (h (ι j))⁻¹ * φf n (Bs n j) (tg n j) = ((h (ι j))⁻¹ * (gsl n j : G) * (h (ι j))⁻¹⁻¹) *
        ((φf n (Bs n j) (tg n j))⁻¹ * ((gsl n j : G) * h (ι j)))⁻¹ := by group
    show (h (ι j))⁻¹ * φf n (Bs n j) (tg n j) ∈ Gal M ⊓ Gal (K n)
    rw [e]
    exact Subgroup.mem_inf.2 ⟨mul_mem (gM.2 _ (inv_mem (hhF _)) _ g1) (inv_mem (hMLtg hr1)),
      mul_mem (g4 _ (inv_mem (hhF _))) (inv_mem hr2)⟩
  · intro D _ _ _
    have hσF : σ₀ ∈ Gal F := hFL hσL
    have haσ' : a σ₀⁻¹ = 1 := by
      have := gs.hom σ₀ hσF σ₀⁻¹ (inv_mem hσF)
      rw [mul_inv_cancel, gs.one, haσ, one_mul] at this; exact this.symm
    refine ⟨fun m hm => ?_, fun x hx hvan => ?_⟩
    · have h1 := hm σ₀ hσF
      rw [twistedDualAction₂, haσ', Matrix.transpose_one, act_smul_one] at h1
      obtain ⟨t, ht⟩ := hdiv
      have h2 : β • m = 0 := by rw [ht, mul_comm, mul_smul, sub_smul, h1, one_smul, sub_self, smul_zero]
      rw [show (2 * β) ^ 3 = ((2 * β) ^ 2 * 2) * β by ring, mul_smul, h2, smul_zero]
    have hdm : ∀ g ∈ Gal F, ∀ g' ∈ Gal F, twistedDualAction₂ a ε (g * g') = twistedDualAction₂ a ε g * twistedDualAction₂ a ε g' := by
      intro g hg g' hg'
      simp only [twistedDualAction₂]
      rw [mul_inv_rev, gs.hom _ (inv_mem hg') _ (inv_mem hg), Matrix.transpose_mul,
        (hE p N F Λ ε hp gs.char gs.cyc g hg).2 g' hg', smul_mul_smul_comm]
    have hHd : ∀ g ∈ H n, twistedDualAction₂ a ε g = 1 := by
      intro g hg
      obtain ⟨g1, g2, -, -⟩ := (hH n g).1 hg
      have he : ε g = 1 := by
        have := gs.cyc g (hFL (hLMg g1)) 1 (fun ζ hζ => by rw [pow_one]; exact mem_Gal_cyc.1 g2 ζ hζ)
        rw [this, Nat.cast_one]
      simp only [twistedDualAction₂, he, haM _ (inv_mem g1), Matrix.transpose_one, one_smul]
    have hx0 : ∀ g : Gal F, (g : G) ∈ Gal Lt → x g = 0 := hxLt D x hx
    have hcoc := hx.1
    have hmulH : ∀ g g' : Gal F, (g : G) ∈ H n → x (g * g') = x g + x g' := fun g g' hg => by
      rw [hcoc, hHd _ hg, act_one]
    have hmul0 : ∀ g g' : Gal F, (g' : G) ∈ Gal Lt → x (g * g') = x g := fun g g' hg' => by
      rw [hcoc, hx0 _ hg']
      funext i; simp [act]
    refine hK F L Λ ω a ε u k e β σ₀ (H n) D x hcoc hdm hFL cm.two
      (fun g hg => hLMg ((hH n g).1 hg).1) ?_ hHd
      (fun γ hγ => (hE p N F Λ ε hp gs.char gs.cyc γ hγ).1) ?_ hspan hσL ?_ haσ' hdiv
    · intro γ hγ g hg
      obtain ⟨g1, g2, g3, g4⟩ := (hH n g).1 hg
      refine (hH n _).2 ⟨gM.2 γ hγ g g1, conj_mem_gal_cyclotomic₂ _ γ g g2, conj_mem_gal_cyclotomic₂ _ γ g g3, fun δ hδ => ?_⟩
      have := g4 (δ * γ) (mul_mem hδ hγ)
      convert this using 1; group
    · intro g hgH i b
      have key : ∀ (jj : Fin q) (φ' : Gal F), (φ' : G) = φf n (Bs n jj) (tg n jj) →
          x φ' = x (gsl n jj) + x ⟨h (ι jj), hhF _⟩ := by
        intro jj φ' hφ'
        have h1 : (φf n (Bs n jj) (tg n jj))⁻¹ * ((gsl n jj : G) * h (ι jj)) ∈ Gal (Nf n) := by
          have := (hspec n jj).2.2.2.2.1; nth_rewrite 2 [htgj n jj] at this; exact this
        have hr : (φf n (Bs n jj) (tg n jj))⁻¹ * ((gsl n jj : G) * h (ι jj)) ∈ Gal Lt :=
          Gal_anti (hNf1 n) h1
        let r : Gal F := ⟨_, mul_mem (inv_mem (φ'.2)) (mul_mem (hgF n jj) (hhF (ι jj)))⟩
        have e1 : φ' = gsl n jj * ⟨h (ι jj), hhF _⟩ * r⁻¹ := by
          apply Subtype.ext
          simp only [Subgroup.coe_mul, Subgroup.coe_inv, r, hφ']
          group
        have hr' : ((r⁻¹ : Gal F) : G) ∈ Gal Lt := inv_mem (by simpa [r, hφ'] using hr)
        rw [e1, hmul0 _ _ hr', hmulH _ _ (hgsl n jj).1]
      obtain ⟨j, hιj, hclj⟩ := hιcl i (g : Gal F ⧸ (Gal Lt).subgroupOf (Gal F))
      obtain ⟨j0, hιj0, hclj0⟩ := hιcl i ((1 : Gal F) : Gal F ⧸ (Gal Lt).subgroupOf (Gal F))
      have hc : ((gsl n j : Gal F) : Gal F ⧸ (Gal Lt).subgroupOf (Gal F)) = g :=
        ((hgsl n j).2 ⟨g, hgH, hclj.symm⟩).trans hclj
      have hc0 : ((gsl n j0 : Gal F) : Gal F ⧸ (Gal Lt).subgroupOf (Gal F)) = ((1 : Gal F) : Gal F ⧸ (Gal Lt).subgroupOf (Gal F)) :=
        ((hgsl n j0).2 ⟨1, one_mem _, hclj0.symm⟩).trans hclj0
      have hxg : x g = x (gsl n j) := by
        have hq := QuotientGroup.eq.1 hc
        rw [Subgroup.mem_subgroupOf] at hq
        have : g = gsl n j * ((gsl n j)⁻¹ * g) := by group
        rw [this, hmul0 _ _ hq]
      have hx00 : x (gsl n j0) = 0 := by
        have hq := QuotientGroup.eq.1 hc0
        rw [Subgroup.mem_subgroupOf] at hq
        exact hx0 _ (by simpa using inv_mem hq)
      have v1 := hvan j ⟨_, (hspec n j).2.2.2.1.1⟩ rfl b
      have v0 := hvan j0 ⟨_, (hspec n j0).2.2.2.1.1⟩ rfl b
      rw [key j _ rfl] at v1
      rw [key j0 _ rfl, hx00, zero_add] at v0
      simp only [hιj, hιj0, Pi.add_apply, smul_add, Finset.sum_add_distrib] at v1 v0
      rw [v0, add_zero] at v1
      rw [hxg]; exact v1
    · intro g hg
      refine (hH n _).2 ⟨hσc g hg, cyc_ab (pow_pos hp.pos _) _ _, cyc_ab (pow_pos hp.pos _) _ _,
        fun γ hγ => ?_⟩
      have := hcomm n (γ * σ₀ * γ⁻¹) (hLF γ hγ σ₀ hσL) (γ * g * γ⁻¹) (hLF γ hγ g hg)
      convert this using 1; group

end FramedDeformation.GreenbergWiles₄.TaylorWilesExistence
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace FramedDeformation
namespace GreenbergWiles₄
namespace TameGeneratorExistence

lemma prime_in {P : Ideal Zb} (hP : P.IsMaximal) : ∃ q : ℕ, q.Prime ∧ (q : Zb) ∈ P := by
  have := hP
  have hm : (P.under ℤ).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  obtain ⟨q, hq, e⟩ := (Ideal.isPrime_int_iff.1 hm.isPrime).resolve_left
    (Ring.ne_bot_of_isMaximal_of_not_isField hm Int.not_isField)
  refine ⟨q, hq, ?_⟩
  have : (q : ℤ) ∈ P.under ℤ := e ▸ Ideal.mem_span_singleton_self _
  simpa [Ideal.mem_comap] using this

def TameGeneratorCondition (P : Ideal Zb) (F : Fld) (q : ℕ) (N : Fld) : Set G :=
  {t | ∀ τ ∈ Ine P ⊓ Gal F, ∃ i j : ℕ, (τ * (t ^ i)⁻¹) ^ q ^ j ∈ Gal N}
def TameGeneratorCandidates (P : Ideal Zb) (F : Fld) (q : ℕ) (N : Fld) : Set G :=
  ((Ine P ⊓ Gal F : Subgroup G) : Set G) ∩ TameGeneratorCondition P F q N

lemma closed_inv (U : Subgroup G) (hU : IsOpen (U : Set G)) (S : Set G)
    (h : ∀ x ∈ S, ∀ u ∈ U, x * u ∈ S) : IsClosed S := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have o := hU.preimage (continuous_const_mul x⁻¹)
  refine Filter.mem_of_superset (o.mem_nhds (by simp)) fun y hy hyS => hx ?_
  have hy' : x⁻¹ * y ∈ U := hy
  have := h y hyS _ (inv_mem hy')
  simpa using this

lemma step {N : Fld} (nN : IsGaloisOverRat₂ N) {q : ℕ} {x u τ : G} (hu : u ∈ Gal N) (i j : ℕ)
    (h : (τ * (x ^ i)⁻¹) ^ q ^ j ∈ Gal N) : (τ * ((x * u) ^ i)⁻¹) ^ q ^ j ∈ Gal N := by
  have : (Gal N).Normal := ⟨fun a ha g => nN g a ha⟩
  let π := QuotientGroup.mk' (Gal N)
  have hu' : π u = 1 := (QuotientGroup.eq_one_iff _).2 hu
  have h' : π ((τ * (x ^ i)⁻¹) ^ q ^ j) = 1 := (QuotientGroup.eq_one_iff _).2 h
  refine (QuotientGroup.eq_one_iff _).1 (?_ : π _ = 1)
  simpa only [map_pow, map_mul, map_inv, hu', mul_one] using h'

lemma closed_Cs (P : Ideal Zb) (F : Fld) (q : ℕ) {N : Fld} (fN : FiniteDimensional ℚ N) (nN : IsGaloisOverRat₂ N) :
    IsClosed (TameGeneratorCandidates P F q N) := by
  refine IsClosed.inter ?_ (closed_inv (Gal N) (isOpen_Gal N) _ fun x hx u hu τ hτ => ?_)
  · rw [Subgroup.coe_inf]
    exact (LarsenPink.closed_Ine P).inter (isClosed_Gal F)
  · obtain ⟨i, j, e⟩ := hx τ hτ
    exact ⟨i, j, step nN hu i j e⟩

lemma Cs_anti (P : Ideal Zb) (F : Fld) (q : ℕ) {N N' : Fld} (h : N ≤ N') :
    TameGeneratorCandidates P F q N' ⊆ TameGeneratorCandidates P F q N := fun _ ht => ⟨ht.1, fun τ hτ => by
  obtain ⟨i, j, e⟩ := ht.2 τ hτ
  exact ⟨i, j, Gal_anti h e⟩⟩

lemma exists_all {P : Ideal Zb} (hP : P.IsMaximal) (F : Fld) {q : ℕ} (hq : q.Prime)
    (h : (q : Zb) ∈ P) :
    ∃ t, ∀ N : Fld, FiniteDimensional ℚ N → IsGaloisOverRat₂ N → t ∈ TameGeneratorCandidates P F q N := by
  let ι := {N : Fld // FiniteDimensional ℚ N ∧ IsGaloisOverRat₂ N}
  have : Nonempty ι := by
    obtain ⟨N, a, -, c⟩ := exists_normal (⊥ : Fld)
    exact ⟨⟨N, a, c⟩⟩
  have cF : IsCompact (Gal F : Set G) := isCompact_iff_compactSpace.2 (compGal F)
  have cl : ∀ N : ι, IsClosed (TameGeneratorCandidates P F q N.1) := fun N => closed_Cs P F q N.2.1 N.2.2
  have ne := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun N : ι => TameGeneratorCandidates P F q N.1) (fun a b => by
      have := a.2.1
      have := b.2.1
      obtain ⟨N, x, y, z⟩ := exists_normal (a.1 ⊔ b.1)
      exact ⟨⟨N, x, z⟩, Cs_anti P F q (le_sup_left.trans y), Cs_anti P F q (le_sup_right.trans y)⟩)
    (fun N => by
      obtain ⟨t, ht, H⟩ := (LocalLiftingRing.tm q P N.1 hq hP h N.2.1).2 F
      exact ⟨t, ht, H⟩)
    (fun N => cF.of_isClosed_subset (cl N) fun _ ht => ht.1.2) cl
  obtain ⟨t, ht⟩ := ne
  exact ⟨t, fun N a b => Set.mem_iInter.1 ht ⟨N, a, b⟩⟩

lemma hom_pow {H : Subgroup G} {Δ : Type} [Group Δ] {f : G → Δ} (hf : IsHom H f) {g : G}
    (hg : g ∈ H) (n : ℕ) : f (g ^ n) = f g ^ n := by
  have h1 : f 1 = 1 := by
    have := hf 1 (one_mem _) 1 (one_mem _)
    simpa using this
  induction n with
  | zero => simpa using h1
  | succ n ih => rw [pow_succ, hf _ (pow_mem hg n) _ hg, ih, pow_succ]

end TameGeneratorExistence
end GreenbergWiles₄

open GreenbergWiles₄.TameGeneratorExistence in
theorem tameEx_holds : T.TameEx := by
  intro p F P hp _ hP hpP
  obtain ⟨q, hq, hqP⟩ := prime_in hP
  have hne : q ≠ p := fun e => hpP (e ▸ hqP)
  obtain ⟨t, ht⟩ := exists_all hP F hq hqP
  obtain ⟨N₀, a₀, -, c₀⟩ := exists_normal (⊥ : Fld)
  refine ⟨t, (ht N₀ a₀ c₀).1, fun Δ _ f hf ⟨N, fN, hN⟩ hpow g hg => ?_⟩
  obtain ⟨N', a, b, c⟩ := exists_normal N
  have tI := (ht N' a c).1
  obtain ⟨i, j, e⟩ := (ht N' a c).2 g hg
  have hw : g * (t ^ i)⁻¹ ∈ Ine P ⊓ Gal F := mul_mem hg (inv_mem (pow_mem tI i))
  have k1 : f (g * (t ^ i)⁻¹) ^ q ^ j = 1 := by
    rw [← hom_pow hf hw]
    exact hN _ (pow_mem hw _) (Gal_anti b e)
  obtain ⟨m, k2⟩ := hpow _ hw
  have cop : Nat.Coprime (q ^ j) (p ^ m) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hq hp).2 hne)
  have k3 : f (g * (t ^ i)⁻¹) = 1 := by
    have := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one k1) (orderOf_dvd_of_pow_eq_one k2)
    rw [cop.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at this
    exact this
  have k4 : f g = f (g * (t ^ i)⁻¹) * f (t ^ i) := by
    rw [← hf _ hw _ (pow_mem tI i)]
    simp
  rw [k4, k3, one_mul, hom_pow hf tI]
  exact Subgroup.npow_mem_zpowers _ _
end FramedDeformation
end

end
