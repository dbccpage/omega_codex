import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.CohomologyModPrimePower
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.LocalFamily
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.FullComponents
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace ChangeOfWeight
variable {p : ℕ} [Fact p.Prime]

def LimLoc (H : Subgroup (Γ p)) (f : ℕ) (T : Finset (Γ p)) (π : Γ p → Qp p) {E' : PadicCoeffField p} {m : ℕ}
    (ρ₁ : Γ p → GL (Fin m) (PadicHodge.OE E')) (w₁ : Γ p → Fin m → ℤ) (a : ℕ → Qp p) : Prop :=
  ∃ (ρ' : Γ p → GL (Fin m) (PadicHodge.OE E')) (wt wt' : Γ p → Fin m → ℤ),
    PeriodModule.Rp H (fun h => (ρ₁ h).val) ∧ PeriodModule.Rp H (fun h => (ρ' h).val) ∧
    (∀ δ, PhiModuleTheory.T.DBs (toL ρ₁) δ (wt δ) ∧ PhiModuleTheory.T.DBs (toL ρ') δ (wt' δ)) ∧
    ∀ M₀ : ℕ, 0 < M₀ → ∀ Z : Finset ℤ, ∃ j ∉ Z, ∃ (n : ℤ) (M : ℕ) (w s : Γ p → Fin (m + m) → ℤ) (A' : ℕ → Qp p),
      M₀ ∣ M ∧ (∀ δ δ', Classicality.SameFixedFieldEmbedding H δ δ' → w δ = w δ' ∧ s δ = s δ') ∧ (∀ δ l, w δ (Fin.castAdd m l) = w₁ δ l + n) ∧
      (∀ δ l l', w δ (Fin.castAdd m l) < w δ (Fin.natAdd m l') ∧ wt δ l < wt' δ l' - j) ∧
      Classicality.LimPts H f T π m M (PeriodModule.twistedBlockSum n j (fun h => (ρ₁ h).val) fun h => (ρ' h).val) w s A' ∧
      ∀ i, 1 ≤ i → i ≤ m → A' i = (((p : Qp p) ^ f) ^ n) ^ i * a i
def LimAt (H : Subgroup (Γ p)) (f : ℕ) (T : Finset (Γ p)) (π : Γ p → Qp p) {m : ℕ}
    (ρ : Γ p → Matrix (Fin m) (Fin m) (Qp p)) (w₁ : Γ p → Fin m → ℤ) (a : ℕ → Qp p) : Prop :=
  ∃ (E' : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E') (ρ₁ : Γ p → GL (Fin m) (PadicHodge.OE E')) (β : GL (Fin m) (Qp p)),
    (∀ h ∈ H, ρ h * β.val = β.val * (ρ₁ h).val.map (PadicHodge.OE E').val) ∧ LimLoc H f T π ρ₁ w₁ a

structure PlacesOverPData (p : ℕ) [Fact p.Prime] (m : ℕ) (R Em Tp : Type) [CommRing R] : Type 1 where
  V : Type
  [fV : Fintype V]
  k : Fld
  P : V → Ideal Zb
  j : V → Qb →+* Qp p
  f : V → ℕ
  T : V → Finset (Γ p)
  π : V → Γ p → Qp p
  em : V → Γ p → Em
  tU : V → ℕ → Tp
  ex : Tp → V → Fin (m + 1) → ℕ
  ρ : V → G → Matrix (Fin m) (Fin m) R
attribute [instance] PlacesOverPData.fV

section
variable {m : ℕ} {R Em Tp : Type} [CommRing R] (Pd : PlacesOverPData p m R Em Tp)
abbrev PlacesOverPData.H (v : Pd.V) : Subgroup (Γ p) := localGaloisComap (Pd.j v) Pd.k (Pd.P v)
structure PlacesOverPData.Ok (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] : Prop where
  ind : ∀ v, PadicHodge.Ind (Pd.j v) (Pd.P v)
  fd : FiniteDimensional ℚ Pd.k
  big : ∀ v, PeriodModule.Big (Pd.H v) E
  emb : ∀ v, Classicality.EmbeddingRepresentatives (Pd.H v) (Pd.f v) (Pd.T v) (Pd.π v)
  mem : ∀ v, ∀ δ ∈ Pd.T v, Pd.π v δ ∈ E
  same : ∀ v δ δ', Classicality.SameFixedFieldEmbedding (Pd.H v) δ δ' → Pd.em v δ = Pd.em v δ'
def PlacesOverPData.hw (w : Em → Fin m → ℤ) (v : Pd.V) (δ : Γ p) (l : Fin m) : ℤ := w (Pd.em v δ) l.rev + l.val
def PlacesOverPData.aU (lam : Em → Fin m → ℤ) (u : Tp → Qp p) (v : Pd.V) (i : ℕ) : Qp p :=
  ((p : Qp p) ^ Pd.f v) ^ (i * (i - 1) / 2) * u (Pd.tU v i) *
    ∏ δ ∈ Pd.T v, Pd.π v δ ^ PeriodModule.partialWeightSum (fun a : Fin m => lam (Pd.em v δ) a.rev) i
def PlacesOverPData.IsLimitOfRefinedPoints (Φ : (Em → Fin m → ℤ) → Prop) (lam : Em → Fin m → ℤ) (y : R →+* Qp p) (u : Tp → Qp p) : Prop :=
  ∃ w, Φ w ∧ ∀ v, LimAt (Pd.H v) (Pd.f v) (Pd.T v) (Pd.π v) (fun γ => (Pd.ρ v (res (Pd.j v) γ)).map y) (Pd.hw w v)
    (Pd.aU lam u v)
def PlacesOverPData.IsMultiplicativelyDetermined (u : Tp → Qp p) : Prop :=
  (∀ v, u (Pd.tU v 0) = 1) ∧ ∀ t, u t = ∏ v, ∏ i : Fin (m + 1), u (Pd.tU v i) ^ Pd.ex t v i
def PlacesOverPData.IsAdjacentSwap (lam : Em → Fin m → ℤ) (u u' : Tp → Qp p) : Prop :=
  Pd.IsMultiplicativelyDetermined u ∧ Pd.IsMultiplicativelyDetermined u' ∧ (∀ v, ∀ k ≤ m, u (Pd.tU v k) ≠ 0) ∧ ∃ v i, 1 ≤ i ∧ i < m ∧
    (∀ e : ℤ, -1 ≤ e → e ≤ 1 → Pd.aU lam u v i ^ 2 ≠ ((p : Qp p) ^ Pd.f v) ^ e * (Pd.aU lam u v (i - 1) * Pd.aU lam u v (i + 1))) ∧
    Pd.aU lam u' v i * Pd.aU lam u v i = Pd.aU lam u v (i - 1) * Pd.aU lam u v (i + 1) ∧
    ∀ v', ∀ k ≤ m, (v', k) ≠ (v, i) → u' (Pd.tU v' k) = u (Pd.tU v' k)
def PlacesOverPData.Ind (α : Pd.V → Fin m → Qp p) : Prop := ∀ v, (∀ l, α v l ≠ 0) ∧
  ∀ (c : Fin m → ℤ) (e : ℤ), ∏ l, α v l ^ c l = ((p : Qp p) ^ Pd.f v) ^ e → c = 0
def PlacesOverPData.Ord (lam : Em → Fin m → ℤ) (α : Pd.V → Fin m → Qp p) (o : Pd.V → Equiv.Perm (Fin m)) (u : Tp → Qp p) : Prop :=
  Pd.IsMultiplicativelyDetermined u ∧ ∀ v, ∀ i ≤ m, Pd.aU lam u v i = ∏ l : Fin m, if l.val < i then α v (o v l) else 1
end

namespace T
variable (p)
def LimitRefinedPointTransfer : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (m g : ℕ) (R₀ Rt : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (Em Tp : Type)
  (Pd : PlacesOverPData p m R₀.R Em Tp) (ιR : R₀.R →ₐ[LocalLiftingRing.OE E] Rt.R) (η : Pd.V → ℕ → G → Rt.Rˣ) (kB : Pd.V → ℕ → Sg E → ℕ)
  (IsA : Pd.V → Γ p → Prop) (lo hi : Pd.V → Γ p → ℤ) (ew : Pd.V → ℕ → Γ p → ℤ) (Φ : (Em → Fin m → ℤ) → Prop)
  (lam : Em → Fin m → ℤ) (y : PolarisedDeformation.Pt R₀) (x : PolarisedDeformation.Pt Rt) (u : Tp → Qp p) (E₁ : PadicCoeffField p) (x₁ : Rt.R →+* PadicHodge.OE E₁),
  Pd.Ok E → Pd.IsLimitOfRefinedPoints Φ lam (y : R₀.R →+* Qp p) u → E ≤ E₁ → PeriodModule.FinPt Rt x E₁ x₁ →
  (∀ v, ∃ β : GL (Fin m) (Qp p), ∀ h ∈ loc Pd.k (Pd.P v),
    (Pd.ρ v h).map (x.comp ιR) * β.val = β.val * (Pd.ρ v h).map y) →
  (∀ v i, 1 ≤ i → i ≤ m → Classicality.IsCrystallineCharacter (Pd.H v) (Pd.f v)
    (fun γ => Units.map x₁.toMonoidHom (η v i (res (Pd.j v) γ))) (Pd.aU lam u v i) (ew v i)) →
  (∀ w, Φ w → ∀ v, (∀ i δ, 1 ≤ i → i ≤ m → ew v i δ ≤ g + PeriodModule.partialWeightSum (Pd.hw w v δ) i) ∧
    (∀ i δ σ, 1 ≤ i → i ≤ m → PeriodModule.Cmp δ σ → (kB v i σ : ℤ) ≤ g + PeriodModule.partialWeightSum (Pd.hw w v δ) i - ew v i δ) ∧
    ∀ δ, IsA v δ → ∀ l, lo v δ ≤ Pd.hw w v δ l ∧ Pd.hw w v δ l ≤ hi v δ) →
  ∀ v, PeriodModule.IsPeriodDeRhamPoint Rt Pd.k (Pd.P v) (Pd.j v) (fun h => (Pd.ρ v h).map ιR) (η v) g (kB v) (IsA v) (lo v) (hi v) x
def IdentLoc : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (m : ℕ) (R Em Tp : Type) [CommRing R]
  (Pd : PlacesOverPData p m R Em Tp) (Φ : (Em → Fin m → ℤ) → Prop) (lam : Em → Fin m → ℤ) (y : R →+* Qp p) (u : Tp → Qp p)
  (χ : Pd.V → Fin m → Γ p → (PadicHodge.OE E)ˣ) (α : Pd.V → Fin m → Qp p) (wt : Pd.V → Γ p → Fin m → ℤ),
  Pd.Ok E → Pd.IsLimitOfRefinedPoints Φ lam y u → (∀ v, ∀ i ≤ m, u (Pd.tU v i) ≠ 0) →
  (∀ v l, Classicality.IsCrystallineCharacter (Pd.H v) (Pd.f v) (χ v l) (α v l) fun δ => wt v δ l) →
  (∀ v, ∃ β : GL (Fin m) (Qp p), ∀ γ ∈ Pd.H v, (Pd.ρ v (res (Pd.j v) γ)).map y * β.val =
    β.val * Matrix.diagonal fun l => (((χ v l γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p)) →
  ∀ v i, 1 ≤ i → i ≤ m → ∃ I : Finset (Fin m), I.card = i ∧ Pd.aU lam u v i = ∏ l ∈ I, α v l
def SwapsConnectOrderings : Prop := ∀ (m : ℕ) (R Em Tp : Type) [CommRing R] (Pd : PlacesOverPData p m R Em Tp) (lam : Em → Fin m → ℤ)
  (α : Pd.V → Fin m → Qp p) (o o' : Pd.V → Equiv.Perm (Fin m)) (u u' : Tp → Qp p),
  (∀ v, ∀ δ ∈ Pd.T v, Pd.π v δ ≠ 0) → (∀ v v' (i i' : Fin (m + 1)), 0 < i.val → Pd.tU v i = Pd.tU v' i' → v = v' ∧ i = i') →
  (∀ v (i : Fin (m + 1)) v' i', 0 < i.val → Pd.ex (Pd.tU v i) v' i' = if v' = v ∧ i' = i then 1 else 0) →
  (∀ v v' i', Pd.ex (Pd.tU v 0) v' i' = 0) →
  Pd.Ind α → Pd.Ord lam α o u → Pd.Ord lam α o' u' → Relation.ReflTransGen (Pd.IsAdjacentSwap lam) u u'
def IdentC : Prop := ∀ (m : ℕ) (R Em Tp : Type) [CommRing R] (Pd : PlacesOverPData p m R Em Tp) (lam : Em → Fin m → ℤ)
  (α : Pd.V → Fin m → Qp p) (𝒮 : Set (Tp → Qp p)),
  (∀ v, ∀ δ ∈ Pd.T v, Pd.π v δ ≠ 0) → (∀ v v' (i i' : Fin (m + 1)), 0 < i.val → Pd.tU v i = Pd.tU v' i' → v = v' ∧ i = i') →
  (∀ v (i : Fin (m + 1)) v' i', 0 < i.val → Pd.ex (Pd.tU v i) v' i' = if v' = v ∧ i' = i then 1 else 0) →
  (∀ v v' i', Pd.ex (Pd.tU v 0) v' i' = 0) → Pd.Ind α →
  (∀ u ∈ 𝒮, ∀ u', Pd.IsAdjacentSwap lam u u' → u' ∈ 𝒮) →
  (∀ u ∈ 𝒮, Pd.IsMultiplicativelyDetermined u ∧ ∀ v i, 1 ≤ i → i ≤ m → ∃ I : Finset (Fin m), I.card = i ∧ Pd.aU lam u v i = ∏ l ∈ I, α v l) →
  ∀ u ∈ 𝒮, ∃ o, Pd.Ord lam α o u
end T
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing
noncomputable section
namespace ChangeOfWeight
namespace T
def PowerSeriesAccumulation : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) (Em : Type) [Fintype Em] (m r h c₁ : ℕ) (S : Finset Em)
  (ν₀ : Em → Fin m → ℤ) (δ : Fin r → Em → Fin m → ℤ) (n₀ : Fin r → ℕ) (t M : ℕ), FiniteDimensional ℚ_[l] E → Unif ϖ →
  (∀ e, Antitone (ν₀ e)) → (∀ i, ∀ e ∉ S, δ i e = 0) → (∀ i : Fin r, (i : ℕ) + 1 = r → ∀ e ∈ S, StrictAnti (δ i e)) →
  t < r → ∀ f : PolarisedDeformation.PS E (r - t), f ≠ 0 → ∃ (n : Fin r → ℕ) (y : PolarisedDeformation.PS E (r - t) →ₐ[OE E] OE E),
    IsDominantWithGaps S h (wtN ν₀ δ n) ∧ (∀ i : Fin r, (i : ℕ) < t → n i = n₀ i) ∧
    (∀ (j : Fin (r - t)) (i : Fin r), (i : ℕ) = t + j →
      ϖ ^ c₁ * (n i : OE E) - ϖ ^ c₁ * (n₀ i : OE E) = ϖ ^ M * y (MvPowerSeries.X j)) ∧ y f ≠ 0
end T
end ChangeOfWeight
end
end
