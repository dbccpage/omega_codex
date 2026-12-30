import Gln.Reciprocity.FontaineMazur.JetTransfer.Line.FirstGround
import Gln.Reciprocity.FontaineMazur.JetTransfer.Line.LimitOfGrounds
import Gln.Reciprocity.FontaineMazur.GrowingRank.GroundExistence
import Gln.Reciprocity.FontaineMazur.GrowingRank.PolynomialLine.Main

open Filter Topology
noncomputable section
namespace FontaineMazurTheory.Transfer

open NumberField IsDedekindDomain FontaineMazurTheory.Window LineFamily

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {Λ Λ' : DepthSpace} {G : Ground Λ} {G' : Ground Λ'}
  [Registers G] {φ : DepthHom Λ Λ'} {M : Models}

section

variable {P : PrimeDepths Λ} {V : FieldDepths P F} {W : ReceivesPaths X G V} {Φ : Formats G V}

variable (W Φ) in
def HasLines : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∀ 𝔩 ∈ primeSupport (ℓ : 𝓞 F), ∀ ⦃n : ℝ⦄ (pos : 0 < n),
  HasBounds W ℓ 𝔩 (Φ.line pos)

theorem HasLines.hasFamily (h : HasLines W Φ) {ℓ : ℕ} [Fact ℓ.Prime] {𝔩 : HeightOneSpectrum (𝓞 F)}
    (mem : 𝔩 ∈ primeSupport (ℓ : 𝓞 F)) {n : ℝ} (pos : 0 < n) : Plane.HasFamily W ℓ 𝔩 (Φ.line pos) :=
  (h ℓ 𝔩 mem pos).hasFamily

theorem hasLines_first {π : Model.ReceivesFamilies G.toBundle V X.toAdelicModel} (keeps : π.toReceives.KeepsRegisters)
    (beside : ∀ n : ℝ, Nonempty (Φ.Beside π (α := fun h => Fin (⌊n * h⌋₊ + 1)) fun _ => default)) :
    HasLines (.first _ keeps) Φ := fun ℓ prime 𝔩 mem n pos => by
  have eq : 𝔩.point.p = ℓ := (Nat.prime_dvd_prime_iff_eq 𝔩.point.prime.out prime.out).1
    ((Model.FieldTower.mem_primeSupport_natCast prime.out.ne_zero).1 mem)
  rw [← 𝔩.ideal_point]
  exact hasBounds_first (beside n).some (fun _ => rfl) (Φ.line_sub pos) 𝔩.point eq

end

variable (G) in
def HasAllLines (V : Places Λ) (M : Models) : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* AlgebraicClosure ℚ),
  ∃ (W : ReceivesPaths (M F σ) G (V.field σ)) (Φ : Formats G (V.field σ)), HasLines W Φ

variable {V : Places Λ}

theorem HasAllLines.hasWindows (h : HasAllLines G V M) : HasWindows G V M := fun F _ _ σ => (h F σ).nonempty

theorem HasAllLines.limit {ι : Type} {c : Scales ι} {Λs : ι → DepthSpace} {D : c.DepthLimit Λs Λ'} {H : ∀ i, Ground (Λs i)}
    (L : c.GroundLimit D H G') [∀ i, Registers (H i)] [Registers G'] [L.KeepsRegisters] {φs : ∀ i, DepthHom Λ (Λs i)}
    (h : ∀ i, HasAllLines (H i) (V.map (φs i)) M) (lim : ∀ δ, D.Lim (fun i => c.factor i • φs i δ) (φ δ)) :
    HasAllLines G' (V.map φ) M := fun F _ _ σ => by
  choose W Φ h using fun i => h i F σ
  replace lim (𝔭) : D.Lim (fun i => c.factor i • (V.map (φs i)).field σ 𝔭) ((V.map φ).field σ 𝔭) := lim _
  obtain ⟨W', hW⟩ := ReceivesPaths.exists_limit L W lim
  refine ⟨W', .limit L Φ lim, fun ℓ _ 𝔩 mem n pos =>
    HasBounds.limit hW (lim 𝔩) (fun z s => ?_) fun i => h i ℓ 𝔩 mem (mul_pos pos (c.factor_pos i))⟩
  simpa only [Formats.line_sub] using Formats.subLim_lineSub L Φ lim n z s

theorem HasAllLines.hasAllLines_of_iteratedLimit (h : HasAllLines G V M) (later : G.IsIteratedLimit G' φ) : ∃ _ : Registers G', HasAllLines G' (V.map φ) M := by
  induction later with
  | refl => exact ⟨_, h⟩
  | limit L _ lim _ ih =>
    choose _ ih using ih
    obtain ⟨_, _⟩ := L.exists_keepsRegisters
    exact ⟨_, .limit L ih lim⟩

theorem exists_hasAllLines : ∃ (Λ : DepthSpace) (G : Ground Λ) (V : Places Λ) (_ : Registers G) (M : Models),
    G.ReceivesAll V ∧ HasAllLines G V M := by
  obtain ⟨T⟩ := Model.nonempty_tower
  obtain ⟨G, _, J, formats⟩ := T.exists_formats
  obtain ⟨_, -, ⟨R₀⟩⟩ := T.exists_isGood_towerReading (Rat.castHom _)
  let := J.registers R₀
  have reading (F : Type) [Field F] [NumberField F] (σ : F →+* AlgebraicClosure ℚ) :
      ∃ X : FiltrationCone F, Nonempty (Model.TowerReading T σ X.toAdelicModel) :=
    let ⟨X, _, R⟩ := T.exists_isGood_towerReading σ; ⟨⟨X⟩, R⟩
  choose M R using reading
  refine ⟨_, G, T.places.map (.id _), inferInstance, M, fun F _ _ σ => ⟨M F σ, ⟨(J.families (R F σ).some).toReceives⟩⟩, fun F _ _ σ => ?_⟩
  obtain ⟨Φ, beside⟩ := formats (R F σ).some
  exact ⟨_, Φ, hasLines_first (J.keepsRegisters R₀ (R F σ).some) fun _ => beside _⟩

end FontaineMazurTheory.Transfer
