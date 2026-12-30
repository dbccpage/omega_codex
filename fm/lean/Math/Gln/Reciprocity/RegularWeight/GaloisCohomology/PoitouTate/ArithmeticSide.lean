import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.CohomologyModPrimePower
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.ArtinImages
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.Main
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.GroupRingModules
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.EulerCharacteristic
section

open scoped NumberField Pointwise Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A NumberField PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.SplittingFieldTranslation

noncomputable section
namespace FramedDeformation.GreenbergWiles₄
variable {l : ℕ} {E : Dat l} (O : Obj E)

abbrev TateDataModule : Submodule (IntegralGroupRing₂ E.Γ) (LocalPresentationModule O) := SpU E.p E.D O.ρ O.U
abbrev iE : GroupRingModuleOfAction E.aK →ₗ[IntegralGroupRing₂ E.Γ] LocalPresentationModule O := inJ E.p E.D O.ρ ∘ₗ O.κ

structure IsTameCharacterMod (L : ℕ) (P : Ideal Zb) (hP : P.IsMaximal) (φ τ : Gal E.F) (χJ : GroupRingModuleOfAction O.aJ →+ ZMod L)
    (χ : TateDataModule O →+ ZMod L) (u : GroupRingModuleOfAction O.aJ) : Prop where
  loc : ∀ v, χJ (O.pr (IsPerfectModEll.ptK E P hP) v) = χJ v
  chi : ∀ (c : TateDataModule O) v, (c : LocalPresentationModule O) - inJ E.p E.D O.ρ v ∈
    Submodule.span (IntegralGroupRing₂ E.Γ) {w | ∃ i g, w = dd E.p E.D O.ρ i g} → χ c = χJ v
  supp : O.pr (IsPerfectModEll.ptK E P hP) u = u
  mem : u ∈ O.U
  one : χJ u = 1
  tau : E.p τ = 1 ∧ ∃ x, O.r τ = O.Φ u + L • x
  gen : ∀ v ∈ O.U, ∃ v', O.pr (IsPerfectModEll.ptK E P hP) v = (χJ v).val • u + L • v'
  ker : ∀ v ∈ O.U, χJ v = 0 → ∃ z : (FinitePlaceCompletion (IsPerfectModEll.ptK E P hP))ˣ, evI (IsPerfectModEll.ptK E P hP) (1, v.val) = z ^ L
  stab : MulAction.stabilizer E.Γ (IsPerfectModEll.ptK E P hP) = Subgroup.zpowers (E.p φ)
  inv : ∀ v ∈ O.U, χJ (o (E.p φ) • v) = χJ v
  invC : ∀ c : TateDataModule O, χ (o (E.p φ) • c) = χ c

def DatEx : Prop := ∀ (p N : ℕ) (F : Fld) (Λ ω : Type) [CommRing Λ] [Fintype ω] [DecidableEq ω]
  (a : G → Matrix ω ω Λ) (ε : G → Λ) (T : Finset (Ideal Zb)) (c : InfinitePlace F → Gal F),
  IsUnramifiedTorsionGaloisModule p N F a ε T c → ∃ K : Fld, FiniteDimensional ℚ K ∧ GalOver F K ∧ ClassFieldsTheory.ContainsRootsOfUnity₂ K (p ^ 2) ∧
    (∀ P : Ideal Zb, P.IsMaximal → Out F T P → LocalInertiaGroup F P ≤ Gal K) ∧ (∀ g ∈ Gal K, a g = 1) ∧
    Gal K ≤ Gal (cyc (p ^ (N + 2)))
def ExistsKummerData : Prop := ∀ (l : ℕ) (E : Dat l), KummerData₂ E.p (kap E) ∧
  (∀ (Λ ω : Type) [CommRing Λ] [Fintype ω] [DecidableEq ω] (a : G → Matrix ω ω Λ), IsHom (Gal E.F) a →
    a 1 = 1 → (∀ g ∈ Gal E.K, a g = 1) → ∃ a' : E.Γ →* Matrix ω ω Λ, ∀ g : Gal E.F, a' (E.p g) = a g) ∧
  ∀ S : Subgroup E.Γ, ∃ R : Finset E.Γ, ∀ γ, ∃! r, r ∈ R ∧ r⁻¹ * γ ∈ S
def ChiEx : Prop := ∀ (l N : ℕ) (E : Dat l) (O : Obj E) (P : Ideal Zb) (hP : P.IsMaximal) (φ τ : Gal E.F),
  O.IsClassFieldData → 0 < N → Gal E.K ≤ Gal (cyc (l ^ (N + 2))) → Out E.F E.T P →
  AutomorphyLiftingStatement.loc E.F P ≤ Gal (cyc (l ^ (N + 2))) → IsFrob E.F P φ → TameGen l E.F P τ →
  ∃ χJ χ u, IsTameCharacterMod O (l ^ N) P hP φ τ χJ χ u
def ChiVal : Prop := ∀ (l N : ℕ) (E : Dat l) (O : Obj E) (P : Ideal Zb) (hP : P.IsMaximal) (φ τ : Gal E.F)
  χJ χ u (M : Type) [AddCommGroup M] (Φ : Gal E.F → M →+ Additive Qbˣ) (m : M) (c' : TateDataModule O),
  O.IsClassFieldData → Out E.F E.T P → AutomorphyLiftingStatement.loc E.F P ≤ Gal (cyc (l ^ (N + 2))) → IsFrob E.F P φ →
  IsTameCharacterMod O (l ^ N) P hP φ τ χJ χ u → l ^ N • m = 0 → χ c' = 0 →
  IsNormValueAtFixedVector (l ^ N) (TateDataModule O) (iE O) E.p (kap E) Φ φ m c' → Φ φ m = 0

structure TrSet {Λ ω : Type} [CommRing Λ] [Fintype ω] [DecidableEq ω] (N : ℕ) (a : G → Matrix ω ω Λ)
    (ε : G → Λ) (a' : E.Γ →* Matrix ω ω Λ) {q k : ℕ} (Q : TaylorWilesPrimes q) (e : Fin q → Fin k → ω → Λ)
    (φ τ : Fin q → Gal E.F) (χJ : Fin q → GroupRingModuleOfAction O.aJ →+ ZMod (l ^ N)) (χ : Fin q → TateDataModule O →+ ZMod (l ^ N))
    (u : Fin q → GroupRingModuleOfAction O.aJ) (R : Fin q → Finset E.Γ) : Prop where
  gs : IsUnramifiedTorsionGaloisModule l N E.F a ε E.T E.c
  ok : Q.Ok l N E.F E.F E.T
  cyc : Gal E.K ≤ Gal (cyc (l ^ (N + 2)))
  ha : ∀ g : Gal E.F, a' (E.p g) = a g
  hφ : ∀ i, (φ i : G) = Q.φ i
  hτ : ∀ i, (τ i : G) = Q.τ i
  he : ∀ i b, ∀ g ∈ AutomorphyLiftingStatement.loc E.F (Q.P i), a g *ᵥ e i b = e i b
  chi : ∀ i, IsTameCharacterMod O (l ^ N) (Q.P i) (ok.max i) (φ i) (τ i) (χJ i) (χ i) (u i)
  hR : ∀ i γ, ∃! r, r ∈ R i ∧ r⁻¹ * γ ∈ Subgroup.zpowers (E.p (φ i))
def Psi {Λ ω : Type} [CommRing Λ] [Fintype ω] [DecidableEq ω] {L q k : ℕ} (a' : E.Γ →* Matrix ω ω Λ)
    (e : Fin q → Fin k → ω → Λ) (χ : Fin q → TateDataModule O →+ ZMod L) (R : Fin q → Finset E.Γ)
    (i : Fin q × Fin k) (c : TateDataModule O) : ω → Λ :=
  ∑ r ∈ R i.1, (χ i.1 (o r⁻¹ • c)).val • (a' r *ᵥ e i.1 i.2)

def SelmerToMaps : Prop := ∀ (l N : ℕ) (E : Dat l) (O : Obj E) (hF : O.IsClassFieldData) (Λ ω : Type) [CommRing Λ] [Fintype ω]
  [DecidableEq ω] a ε (a' : E.Γ →* Matrix ω ω Λ) (q k : ℕ) (Q : TaylorWilesPrimes q) (e : Fin q → Fin k → ω → Λ)
  φ τ χJ χ u R, TrSet O N a ε a' Q e φ τ χJ χ u R →
  ∀ (D : Type) [AddCommGroup D] [Module Λ D], ∀ σ ∈ SelmerFunctor E.F a E.T E.c Q e D,
    ∃ x : GlobalPresentationModule O →ₗ[IntegralGroupRing₂ E.Γ] MatrixActionModule a' D, (∀ g j, x (bd E.p O.r E.c E.T g) j = σ (Sum.inl (g, j))) ∧
      (∀ v j, x (bb E.p O.r E.c E.T v) j = σ (Sum.inr (Sum.inl (v, j)))) ∧
      ∀ (c : TateDataModule O) j, x (dm O hF c) j = ∑ i, Psi O a' e χ R i c j • σ (Sum.inr (Sum.inr i))
def SelmerFromMaps : Prop := ∀ (l N : ℕ) (E : Dat l) (O : Obj E) (hF : O.IsClassFieldData) (Λ ω : Type) [CommRing Λ] [Fintype ω]
  [DecidableEq ω] a ε (a' : E.Γ →* Matrix ω ω Λ) (q k : ℕ) (Q : TaylorWilesPrimes q) (e : Fin q → Fin k → ω → Λ)
  φ τ χJ χ u R, TrSet O N a ε a' Q e φ τ χJ χ u R →
  ∀ (x : GlobalPresentationModule O →ₗ[IntegralGroupRing₂ E.Γ] MatrixActionModule a' Λ) (σ : SelmerCoordinate E.F E.T ω q k → Λ),
    (∀ g j, x (bd E.p O.r E.c E.T g) j = σ (Sum.inl (g, j))) →
    (∀ v j, x (bb E.p O.r E.c E.T v) j = σ (Sum.inr (Sum.inl (v, j)))) →
    (∀ (c : TateDataModule O) j, x (dm O hF c) j = ∑ i, Psi O a' e χ R i c j • σ (Sum.inr (Sum.inr i))) →
    σ ∈ SelmerFunctor E.F a E.T E.c Q e Λ
def ValuesLinearInGenerators : Prop := ∀ (l : ℕ) (E : Dat l) (O : Obj E), O.IsClassFieldData → ∀ (Λ ω : Type) [CommRing Λ] [Fintype ω]
  [DecidableEq ω] (a' : E.Γ →* Matrix ω ω Λ) (q k : ℕ) (b : GlobalPresentationModule O) (j : ω),
  ∃ w : SelmerCoordinate E.F E.T ω q k →₀ Λ, ∀ (D : Type) [AddCommGroup D] [Module Λ D]
    (x : GlobalPresentationModule O →ₗ[IntegralGroupRing₂ E.Γ] MatrixActionModule a' D) (σ : SelmerCoordinate E.F E.T ω q k → D),
    (∀ g j, x (bd E.p O.r E.c E.T g) j = σ (Sum.inl (g, j))) →
    (∀ v j, x (bb E.p O.r E.c E.T v) j = σ (Sum.inr (Sum.inl (v, j)))) → x b j = evalFinsupp w σ
def DualTr : Prop := ∀ (l N : ℕ) (E : Dat l) (O : Obj E), O.IsClassFieldData → ∀ (Λ ω : Type) [CommRing Λ] [Fintype ω]
  [DecidableEq ω] a ε (a' : E.Γ →* Matrix ω ω Λ) (q k : ℕ) (Q : TaylorWilesPrimes q) (e : Fin q → Fin k → ω → Λ)
  φ τ χJ χ u R (β : Λ), TrSet O N a ε a' Q e φ τ χJ χ u R → DualKill E.F a ε E.T Q e β →
  (∀ μ : MatrixActionModule a' Λ →+ Additive Qbˣ, (∀ g x, μ (o (E.p g) • x) = g • μ x) → ∀ x, μ (β • x) = 0) ∧
  ∀ Φ : Gal E.F → MatrixActionModule a' Λ →+ Additive Qbˣ, IsKummerCocycle₃ (l ^ N) (TateDataModule O) (iE O) E.p (kap E) Φ →
    (∀ i b (t : Λ), Φ (φ i) (t • (e i b : MatrixActionModule a' Λ)) = 0) →
    ∃ μ : MatrixActionModule a' Λ →+ Additive Qbˣ, ∀ h x, Φ h (β • x) = h • μ (o (E.p h)⁻¹ • x) - μ x

end FramedDeformation.GreenbergWiles₄
end
end
section

open scoped NumberField Pointwise Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A NumberField PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.SplittingFieldTranslation

noncomputable section
namespace FramedDeformation.GreenbergWiles₄.PoitouTateAssembly

theorem evalFinsupp_single_one {Λ I D : Type} [CommRing Λ] [AddCommGroup D] [Module Λ D] (b : I) (σ : I → D) :
    evalFinsupp (Finsupp.single b (1 : Λ)) σ = σ b := by
  simp [evalFinsupp, Finsupp.sum_single_index]

set_option maxHeartbeats 2000000 in
theorem core (h1 : AlgebraicTateTheorem) (h2 : QTr) (h4 : ExistsKummerData) (h5 : ChiEx) (h6 : ChiVal) (h7 : SelmerToMaps)
    (h8 : SelmerFromMaps) (h9 : ValuesLinearInGenerators) (h10 : DualTr) {p N : ℕ} (E : Dat p) {Λ ω : Type} [CommRing Λ]
    [Fintype ω] [DecidableEq ω] {a : G → Matrix ω ω Λ} {ε : G → Λ} {q k : ℕ} {Q : TaylorWilesPrimes q}
    {e : Fin q → Fin k → ω → Λ} {β : Λ} (hS : IsUnramifiedTorsionGaloisModule p N E.F a ε E.T E.c) (hQ : Q.Ok p N E.F E.F E.T)
    (he : ∀ i b, ∀ g ∈ AutomorphyLiftingStatement.loc E.F (Q.P i), a g *ᵥ e i b = e i b) (hD : DualKill E.F a ε E.T Q e β)
    (triv : ∀ g ∈ Gal E.K, a g = 1) (cy : Gal E.K ≤ Gal (cyc (p ^ (N + 2)))) :
    QuasiProjectiveRepresenting Λ (SelmerFunctor E.F a E.T E.c Q e) ((2 * β) ^ 6) (Nat.card ω + q * k) := by
  obtain ⟨O⟩ := objEx p E
  have hF : O.IsClassFieldData := formAll p E O
  have hT := build' p E.Γ (Gal E.F) E.p (GroupRingModuleOfAction O.aX) (GroupRingModuleOfAction O.aJ) (GroupRingModuleOfAction E.aK) (ClassFieldsTheory.Pl E.K) E.T (InfinitePlace E.F) O.r
    O.Φ O.κ O.pr O.U E.D E.y O.ρ E.c hF (dm O hF) (localToPresentation_inclusion O hF) (localToPresentation_localCocycle O hF)
  obtain ⟨hK, ha', hR⟩ := h4 p E
  obtain ⟨a', ha⟩ := ha' Λ ω a hS.hom hS.one triv
  have := hS.fin
  have := hS.loc
  have hN : 0 < N := Nat.pos_of_ne_zero fun h => by
    have := hS.char
    rw [h, pow_zero] at this
    exact one_ne_zero this
  let φ : Fin q → Gal E.F := fun i => ⟨Q.φ i, (hQ.frob i).1⟩
  let τ : Fin q → Gal E.F := fun i => ⟨Q.τ i, (hQ.tame i).1.2⟩
  have hc : ∀ i, AutomorphyLiftingStatement.loc E.F (Q.P i) ≤ Gal (cyc (p ^ (N + 2))) := fun i => (hQ.split i).trans inf_le_right
  choose χJ χ u hχ using fun i => h5 p N E O (Q.P i) (hQ.max i) (φ i) (τ i) hF hN cy (hQ.out i) (hc i)
    (hQ.frob i) (hQ.tame i)
  choose R hR' using fun i => hR (Subgroup.zpowers (E.p (φ i)))
  have tr : TrSet O N a ε a' Q e φ τ χJ χ u R :=
    ⟨hS, hQ, cy, ha, fun _ => rfl, fun _ => rfl, he, hχ, hR'⟩
  obtain ⟨d3, d2⟩ := h10 p N E O hF Λ ω a ε a' q k Q e φ τ χJ χ u R β tr hD
  have hφ : ∀ i, Q.φ i ∈ AutomorphyLiftingStatement.loc E.F (Q.P i) := fun i => by
    have := hQ.max i
    have := hS.tr.1
    exact WeilDeligneTheory.frob_loc (hQ.frob i)
  have kill : ∀ m : MatrixActionModule a' Λ, p ^ N • m = 0 := fun m => by
    rw [← Nat.cast_smul_eq_nsmul Λ, Nat.cast_pow, hS.char, zero_smul]
  have A := h1 p N E.Γ (GlobalPresentationModule O) (LocalPresentationModule O) (GroupRingModuleOfAction E.aK) (TateDataModule O) (dm O hF) (iE O) Λ ω (Fin q × Fin k) a' (Gal E.F)
    (Additive Qbˣ) E.p (kap E) (fun i => φ i.1) (fun i => R i.1) (fun i => χ i.1) (fun i => e i.1 i.2) β
    ((2 * β) ^ 6) hT hK hS.char ⟨2 ^ 6 * β ^ 4, by ring⟩ (fun i => hR' i.1)
    (fun i => by rw [ha]; exact he i.1 i.2 _ (hφ i.1)) (fun i => (hχ i.1).invC) d3
    (fun Φ h h' => d2 Φ h fun i b t => by
      obtain ⟨c', e0, hv⟩ := h' (i, b) t
      exact h6 p N E O (Q.P i) (hQ.max i) (φ i) (τ i) (χJ i) (χ i) (u i) _ Φ _ c' hF (hQ.out i) (hc i)
        (hQ.frob i) (hχ i) (kill _) e0 hv)
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin q), Nat.card_eq_fintype_card (α := Fin k),
    Fintype.card_fin, Fintype.card_fin] at A
  choose w hw using h9 p E O hF Λ ω a' q k
  let uu : SelmerCoordinate E.F E.T ω q k → (GlobalPresentationModule O × ω) ⊕ (Fin q × Fin k) →₀ Λ := fun x => Finsupp.single
    (match x with
      | Sum.inl (g, j) => Sum.inl (bd E.p O.r E.c E.T g, j)
      | Sum.inr (Sum.inl (v, j)) => Sum.inl (bb E.p O.r E.c E.T v, j)
      | Sum.inr (Sum.inr i) => Sum.inr i) 1
  let uv : (GlobalPresentationModule O × ω) ⊕ (Fin q × Fin k) → SelmerCoordinate E.F E.T ω q k →₀ Λ := fun x =>
    match x with
      | Sum.inl (b, j) => w b j
      | Sum.inr i => Finsupp.single (Sum.inr (Sum.inr i)) 1
  refine h2 Λ _ _ _ _ _ _ uu uv ?_ ?_ A
  · rintro σ' ⟨x, hx, hx'⟩
    refine h8 p N E O hF Λ ω a ε a' q k Q e φ τ χJ χ u R tr x _ (fun g j => ?_) (fun v j => ?_) fun c j => ?_
    · simp only [uu, evalFinsupp_single_one, hx]
    · simp only [uu, evalFinsupp_single_one, hx]
    · simp only [uu, evalFinsupp_single_one]; exact hx' c j
  · intro D _ _ _ σ hσ
    obtain ⟨x, x1, x2, x3⟩ := h7 p N E O hF Λ ω a ε a' q k Q e φ τ χJ χ u R tr D σ hσ
    have hb : ∀ b j, evalFinsupp (uv (Sum.inl (b, j))) σ = x b j := fun b j => (hw b j D x σ x1 x2).symm
    refine ⟨⟨x, hb, fun c j => ?_⟩, ?_⟩
    · simp only [uv, evalFinsupp_single_one]; exact x3 c j
    · rintro (⟨g, j⟩ | ⟨v, j⟩ | i)
      · simp only [uu, evalFinsupp_single_one]; rw [hb, x1]
      · simp only [uu, evalFinsupp_single_one]; rw [hb, x2]
      · simp only [uu, uv, evalFinsupp_single_one]

theorem gWN (h1 : AlgebraicTateTheorem) (h2 : QTr) (h3 : DatEx) (h4 : ExistsKummerData) (h5 : ChiEx) (h6 : ChiVal) (h7 : SelmerToMaps)
    (h8 : SelmerFromMaps) (h9 : ValuesLinearInGenerators) (h10 : DualTr) : FramedDeformation.T.PoitouTateModPrimePow := by
  intro p N F Λ ω _ _ _ a ε T c q k Q e β hS hQ he hD
  obtain ⟨K, fd, gal, mu, unr, triv, cy⟩ := h3 p N F Λ ω a ε T c hS
  exact core h1 h2 h4 h5 h6 h7 h8 h9 h10
    ⟨F, K, T, hS.prime, hS.tr, fd, gal, mu, hS.reps, hS.ell, unr, c, hS.conj⟩ hS hQ he hD triv cy

end FramedDeformation.GreenbergWiles₄.PoitouTateAssembly
end
end
section

open scoped Classical Matrix
open PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll FramedDeformation.GreenbergWiles₄.SelmerAlgebraStatements

noncomputable section
namespace FramedDeformation.GreenbergWiles₄.SelmerMatrixAssembly

theorem matrixMulVecModule_eq_mulVec {Λ X Y : Type} [CommRing Λ] [Fintype Y] (M : Matrix X Y Λ) (v : Y → Λ) :
    matrixMulVecModule M v = M *ᵥ v := by
  funext x; simp [matrixMulVecModule, Matrix.mulVec, dotProduct]

theorem sum_at {Γ Λ ω I : Type} [Group Γ] [CommRing Λ] [Fintype ω] [DecidableEq ω] [Fintype I]
    (a : Γ →* Matrix ω ω Λ) (η : I → Λ) (w : I → MatrixActionModule a Λ) (j : ω) :
    (∑ i, η i • w i) j = ∑ i, η i * w i j := by
  let ev : MatrixActionModule a Λ →+ Λ := { toFun := fun w => w j, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact (map_sum ev (fun i => η i • w i) Finset.univ).trans (Finset.sum_congr rfl fun i _ => rfl)

theorem precompMatrix_solvable_degree_three (hMO : CoordinatesOfComposite) (hCB : HomCoordinatesBijective) {Γ Λ ω : Type} [Group Γ] [CommRing Λ] [Fintype ω]
    [DecidableEq ω] (a : Γ →* Matrix ω ω Λ) {t n : ℕ} (g : (Fin t → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] (Fin n → IntegralGroupRing₂ Γ))
    (j : (Fin t → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] (Fin t → IntegralGroupRing₂ Γ)) (β : Λ)
    (h : ∀ y : (Fin t → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ, ∃ x : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ,
      ∀ v, x (g v) = β • y (j v)) :
    ∀ y : Fin t × ω → Λ, ∃ x, PrecompMatrix a g *ᵥ x = β • (PrecompMatrix a j *ᵥ y) := by
  intro y
  obtain ⟨Y, rfl⟩ := (hCB Γ Λ ω a Λ t).2 y
  obtain ⟨X, hX⟩ := h Y
  refine ⟨homCoordinates a X, ?_⟩
  rw [← matrixMulVecModule_eq_mulVec, ← matrixMulVecModule_eq_mulVec, ← hMO Γ Λ ω a Λ t n g X, ← hMO Γ Λ ω a Λ t t j Y]
  funext z
  change X (g (Pi.single z.1 1)) z.2 = β * Y (j (Pi.single z.1 1)) z.2
  rw [hX]; rfl

theorem precompMatrix_ker_smul_mem_range_dOne (hMO : CoordinatesOfComposite) (hCB : HomCoordinatesBijective) {Γ Λ ω C A I : Type} [Group Γ] [CommRing Λ] [Fintype ω]
    [DecidableEq ω] [Fintype I] [AddCommGroup C] [Module (IntegralGroupRing₂ Γ) C] [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A]
    (a : Γ →* Matrix ω ω Λ) {m n t : ℕ} (φ : A →ₗ[IntegralGroupRing₂ Γ] (Fin m → IntegralGroupRing₂ Γ)) (π : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] A)
    (c : A →ₗ[IntegralGroupRing₂ Γ] C) (Ψ : I → C →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ) (g : (Fin t → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] (Fin n → IntegralGroupRing₂ Γ)) (β : Λ)
    (h : ∀ f : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ, f ∘ₗ g = 0 →
      ∃ (f' : (Fin m → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] MatrixActionModule a Λ) (η : I → Λ),
        ∀ v, β • f v = f' (φ (π v)) - ∑ i, η i • Ψ i (c (π v))) :
    ∀ f : Fin n × ω → Λ, PrecompMatrix a g *ᵥ f = 0 → ∃ v, dOne a φ π c Ψ *ᵥ v = β • f := by
  intro f hf
  obtain ⟨F, rfl⟩ := (hCB Γ Λ ω a Λ n).2 f
  have h0 : F ∘ₗ g = 0 := by
    apply (hCB Γ Λ ω a Λ t).1
    rw [hMO Γ Λ ω a Λ t n g F, matrixMulVecModule_eq_mulVec, hf]
    funext z; rfl
  obtain ⟨f', η, hv⟩ := h F h0
  refine ⟨Sum.elim (homCoordinates a f') η, ?_⟩
  funext x
  have e1 := congrFun (hMO Γ Λ ω a Λ n m (φ ∘ₗ π) f') x
  have hx := congrArg (fun w : MatrixActionModule a Λ => w x.2) (hv (Pi.single x.1 1))
  change _ = β * F (Pi.single x.1 1) x.2
  change β • F (Pi.single x.1 1) x.2 = _ at hx
  rw [smul_eq_mul] at hx
  rw [hx]
  change _ = f' (φ (π (Pi.single x.1 1))) x.2 - (∑ i, η i • Ψ i (c (π (Pi.single x.1 1)))) x.2
  rw [sum_at]
  change f' (φ (π (Pi.single x.1 1))) x.2 = _ at e1
  rw [e1]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, dOne, Sum.elim_inl, Sum.elim_inr, matrixMulVecModule,
    smul_eq_mul, neg_mul, Finset.sum_neg_distrib, mul_comm (η _)]
  ring

theorem algebraicTateTheorem_of_substatements (h1 : CxQ) (h2 : HomologyDegreesTwoThree) (h3 : ProjectiveModPrimePow) (h4 : Pair) (sMO : CoordinatesOfComposite) (sCB : HomCoordinatesBijective) (sSp : Split)
    (sMA : MatAsm) (sEq : InducedCharacterLinear) (sSI : SelmerEqKerDifferential) (s3 : ExactnessDegreeThree) (s2 : ExactnessDegreeTwo) (sGl : Glue) (sCE : CardEq) :
    AlgebraicTateTheorem := by
  intro l N Γ _ _ 𝔅 Cb Kx _ _ _ _ _ _ C d ι Λ ω I _ _ _ _ _ _ a H Ω _ _ _ p κ s R χ e β β' hT hK hl hβ
    hR he hχ hμ hΦ
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0; simp at hl
    · exact h0
  have : Finite (IsLocalRing.ResidueField Λ) :=
    Finite.of_surjective _ (IsLocalRing.residue_surjective (R := Λ))
  have : Finite (MatrixActionModule a (IsLocalRing.ResidueField Λ)) := inferInstanceAs (Finite (ω → IsLocalRing.ResidueField Λ))
  have hWk : ∀ x : MatrixActionModule a (IsLocalRing.ResidueField Λ), l • x = 0 := by
    have hm : (l : Λ) ∈ IsLocalRing.maximalIdeal Λ :=
      (IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 fun hu => by
        have := hu.pow N; rw [hl] at this; exact not_isUnit_zero this)
    have h0 : (l : IsLocalRing.ResidueField Λ) = 0 := by
      rw [← map_natCast (IsLocalRing.residue Λ)]; exact (IsLocalRing.residue_eq_zero_iff _).2 hm
    intro x; funext j
    change l • x j = 0
    rw [nsmul_eq_mul, h0, zero_mul]
  obtain ⟨m, n, A, _, _, φ₀, c, φ, π, hRes, hcard⟩ :=
    setup pDker cartan euler hT (MatrixActionModule a (IsLocalRing.ResidueField Λ)) hWk
  obtain ⟨⟨t, ρ, ι', hρ⟩, hPL⟩ := h3 l N Γ n A π hT.prime hN hRes.existsEqAddSmul₂ hRes.hig hRes.fin
  have hL0 : ((l ^ N : ℕ) : Λ) = 0 := by push_cast; exact hl
  choose Ψ hΨ using fun i => sEq (l ^ N) Γ Λ ω C a (p (s i)) (R i) (χ i) (e i)
    (pow_pos hT.prime.pos N) hL0 (hR i) (he i) (hχ i)
  obtain ⟨g, j, hg, hj, hjj, hjg, hgd⟩ := sGl l N Γ Λ ω I C a m n A c φ π Ψ t ρ ι' hl hρ
  obtain ⟨r, A', B', hAB, hBA⟩ := sSp Λ (Fin t × ω) (PrecompMatrix a j) hjj
  obtain ⟨u, ω', hu, hω⟩ := sSI l N Γ 𝔅 Cb C d Λ ω I a m n A φ₀ c φ π Ψ hRes hl
  have H3 := precompMatrix_solvable_degree_three sMO sCB a g j β
    (s3 h2 h4 l N Γ 𝔅 Cb Kx C d ι Λ ω a H Ω p κ m n A φ₀ c φ π t ρ ι' g j β hT hRes hK hl hN hμ hρ hg hj)
  have H2 := precompMatrix_ker_smul_mem_range_dOne sMO sCB a φ π c Ψ g β
    (s2 h2 h4 l N Γ 𝔅 Cb Kx C d ι Λ ω I a H Ω p κ s R χ e Ψ m n A φ₀ c φ π t ρ ι' g β hT hRes hK hl hN
      hR he hχ hΨ hΦ hρ hg)
  obtain ⟨s₂, s₃, hd, hs⟩ := sMA Λ ((Fin m × ω) ⊕ I) (Fin n × ω) (Fin t × ω) r (dOne a φ π c Ψ) (PrecompMatrix a g)
    (PrecompMatrix a j) A' B' β hgd hjg hAB hBA H3 H2
  have hc := sCE l N Γ Λ ω a m n t r (P1 (l ^ N) π) (P1 l π) ρ ι' j A' B' hl hρ hj hAB hBA
    (hPL (MatrixActionModule a (IsLocalRing.ResidueField Λ)) hWk) hcard
  have hfun : (fun i (c' : C) => ∑ r ∈ R i, (χ i (o r⁻¹ • c')).val • (a r *ᵥ e i)) =
      fun i c' j => Ψ i c' j := by
    funext i c' j
    rw [hΨ, Finset.sum_apply]; rfl
  rw [hfun]
  refine h1 Λ ((𝔅 × ω) ⊕ I) ((Fin m × ω) ⊕ I) (Fin n × ω) (Fin r) _ (β ^ 2) β' (Nat.card ω + Nat.card I)
    (dOne a φ π c Ψ) (B' * PrecompMatrix a g) s₂ s₃ u ω' hd (by convert hs) ?_ hβ hu hω
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  linarith

end FramedDeformation.GreenbergWiles₄.SelmerMatrixAssembly
end
end
section

namespace FramedDeformation.GreenbergWiles₄.SelmerAlgebraOfParts

theorem algebraicTateTheorem_of_parts (h1 : CxQ) (h2 : HomologyDegreesTwoThree) (h3 : ProjectiveModPrimePow) (h4 : Pair) (sSp : SelmerAlgebraStatements.Split)
    (sSI : SelmerAlgebraStatements.SelmerEqKerDifferential) (s3 : SelmerAlgebraStatements.ExactnessDegreeThree) (s2 : SelmerAlgebraStatements.ExactnessDegreeTwo) (sCE : SelmerAlgebraStatements.CardEq) : AlgebraicTateTheorem :=
  SelmerMatrixAssembly.algebraicTateTheorem_of_substatements h1 h2 h3 h4 HomCoordinateMatrices.coordinatesOfComposite_holds HomCoordinateMatrices.crdBij sSp MatrixColumnAssembly.matAsm FramedDeformation.GreenbergWiles₄.selmerAlgebra_statement_holds sSI s3 s2
    QuotientLiftGluing.glue sCE

end FramedDeformation.GreenbergWiles₄.SelmerAlgebraOfParts

end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A NumberField PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.SplittingFieldTranslation

set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.GreenbergWiles₄.KummerOrderModL
variable {l : ℕ} {E : Dat l} {O : Obj E} {w : ClassFieldsTheory.Pl E.K}

def orderModL (L : ℕ) (O : Obj E) (w : ClassFieldsTheory.Pl E.K) : GroupRingModuleOfAction O.aJ →+ ZMod L where
  toFun a := (od (evI w (1, a.val)) : ℤ)
  map_zero' := by rw [IsPerfectModEll.evI_zero]; simp [od]
  map_add' a b := by
    rw [← Int.cast_add, ← completion_ord_mul, ← map_mul, Prod.mk_mul_mk, one_mul]; rfl

theorem dvd_order_of_kummer (L : ℕ) (hF : O.IsClassFieldData) (hw : ∀ i (γ : E.Γ), γ • E.y i ≠ w) (b : GroupRingModuleOfAction E.aK)
    (c : SpU E.p E.D O.ρ O.U) (y : LocalPresentationModule O) (e : inJ E.p E.D O.ρ (O.κ b) = c - L • y) :
    (L : ℤ) ∣ od (evI w (principalIdele₄ E.K b.val)) := by
  have ev : evI w (1, (O.κ b).val) = evI w (principalIdele₄ E.K b.val) := by rw [O.hκ]; rfl
  have lz : ∀ x : ZMod L, L • x = 0 := fun x => by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  obtain ⟨F, F1, F2⟩ : ∃ F : LocalPresentationModule O →+ ZMod L, (∀ a, F (inJ E.p E.D O.ρ a) = orderModL L O w a) ∧
      ∀ (γ : E.Γ) i g, F (o γ • dd E.p E.D O.ρ i g) = 0 :=
    Sp.exists_addMonoidHom_from_Sp (orderModL L O w) (fun _ _ _ => 0) (fun _ _ _ _ => by rw [add_zero]) fun γ i n hn => by
      have e1 : O.pr (E.y i) (O.ρ i n) = O.ρ i n := (hF.ρ_range i _).2 ⟨n, n.2, hn, rfl⟩
      rw [← e1, hF.projectionSmul₂]
      change (0 : ZMod L) = (od (evI w (1, (O.pr _ _).val)) : ℤ)
      rw [IsPerfectModEll.ideleComponent_proj_of_ne O (hw i γ).symm]; simp [od]
  have Fc : F c = 0 := by
    obtain ⟨_, ⟨a, ha, rfl⟩, z, hz, h⟩ := Submodule.mem_sup.1 (mem_SpU.1 c.2)
    have h1 : ∀ γ : E.Γ, F (o γ • z) = 0 := by
      clear h
      induction hz using Submodule.span_induction with
      | mem x hx => obtain ⟨i, g, rfl⟩ := hx; exact fun γ => F2 γ i g
      | zero => intro γ; rw [smul_zero, map_zero]
      | add x y _ _ hx hy => intro γ; rw [smul_add, map_add, hx, hy, add_zero]
      | smul t x _ hx =>
        intro γ
        refine IntegralGroupRing₂.ind (q := fun t => F (o γ • t • x) = 0) t (fun g => by rw [o_smul_smul, hx])
          (fun s t hs ht => by rw [add_smul, smul_add, map_add, hs, ht, add_zero]) fun n s hs => ?_
        rw [smul_assoc, smul_comm, map_zsmul, hs, smul_zero]
    have h2 := h1 1
    rw [o_one_smul] at h2
    rw [← h, map_add, h2, F1, add_zero]
    change ((od (evI w (1, a.val)) : ℤ) : ZMod L) = 0
    rw [show od (evI w (1, a.val)) = 0 from (O.hU a).1 ha w hw, Int.cast_zero]
  have := congrArg F e
  rw [F1, map_sub, Fc, map_nsmul, lz, sub_zero] at this
  rw [← ev]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this

theorem inertia_smul_kummer_root_eq (N : ℕ) (hF : O.IsClassFieldData) {P : Ideal Zb} (hP : P.IsMaximal) (hout : Out E.F E.T P) (b : GroupRingModuleOfAction E.aK)
    (c : SpU E.p E.D O.ρ O.U) (y : LocalPresentationModule O) (e : inJ E.p E.D O.ρ (O.κ b) = c - (l ^ N) • y)
    (α : Additive Qbˣ) (hα : (l ^ N) • α = kap E b) (g : Gal E.F) (hg : (g : G) ∈ Ine P) :
    g • α = α := by
  have hgK : (g : G) ∈ Gal E.K := E.unr P hP hout ⟨hg, g.2⟩
  have hL : ((l ^ N : ℕ) : Zb) ∉ P := fun h => by
    rw [Nat.cast_pow] at h
    exact E.ell P hP hout (hP.isPrime.mem_of_pow_mem N h)
  have hd := dvd_order_of_kummer (l ^ N) hF (w := IsPerfectModEll.ptK E P hP) (fun i γ => U.off hP hout i γ) b c y e
  rw [GroupRingAuxiliaryCharacter.od_evI_prin] at hd
  have hy : ((Additive.toMul α : Qbˣ) : Qb) ^ (l ^ N) = (((b.val : E.Kˣ) : E.K) : Qb) := by
    rw [← Units.val_pow_eq_pow_val, ← toMul_nsmul, hα, kap_val]
  have := hP
  have hfix := GroupRingAuxiliaryCharacter.inertia_fixes_root_of_dvd_ord₃ hL b.val hd hy hgK hg
  apply Additive.toMul.injective
  apply Units.ext
  rw [smul_val]; exact hfix

end FramedDeformation.GreenbergWiles₄.KummerOrderModL
end
end
