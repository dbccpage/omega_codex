import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.PeriodicMeanZeroBound
import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
import Gln.Reciprocity.FontaineMazur.Automorphy.Hecke.Algebra

noncomputable section

open NumberField IsDedekindDomain MeasureTheory Matrix Filter

namespace FontaineMazurTheory.Automorphy

variable (K : Type) [Field K] [NumberField K] {n : ℕ}

abbrev Adele := LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K

abbrev Place := HeightOneSpectrum (𝓞 K)

abbrev G (n : ℕ) := GL (Fin n) (Adele K)

def rat : GL (Fin n) K →* G K n := GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.φK K)

abbrev psi : AddChar (Adele K) ℂ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK K

variable {K}

def at_ (v : Place K) : Adele K →+* v.adicCompletion K := (AutomorphicRepresentationsGL.ev v).comp (RingHom.snd _ _)

def component (v : Place K) : G K n →* GL (Fin n) (v.adicCompletion K) := GeneralLinearGroup.map (at_ v)

def single (v : Place K) : GL (Fin n) (v.adicCompletion K) →* G K n := LocalHarmonicAnalysis.FlathNumberField.jG.comp (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v)

def Divides (v : Place K) (N : ℕ) : Prop := (N : 𝓞 K) ∈ v.asIdeal

def dual {R : Type} [CommRing R] : GL (Fin n) R →* GL (Fin n) R :=
  MonoidHom.toHomUnits ⟨⟨fun g => (g⁻¹).valᵀ, by simp⟩, fun g h => by
    simp only [_root_.mul_inv_rev, Units.val_mul, transpose_mul]⟩

def degree (g : G K n) : ℝ := -Real.log (RankinSelbergTheory.ad (LocalHarmonicAnalysis.FlathNumberField.tG g))

def height {ι : Type} [Fintype ι] (x : ι → Adele K) : ℝ :=
  (∏ w, ‖fun i => (x i).1.1 w‖) * (∏ w, ‖fun i => (x i).1.2 w‖ ^ 2) * ∏ᶠ v, ‖fun i => at_ v (x i)‖

def SlopesLE (μ : ℝ) (g : G K n) : Prop :=
  ∀ ξ : Fin n → K, ξ ≠ 0 → Real.exp (-μ) ≤ height ((fun i => LocalHarmonicAnalysis.FlathNumberField.φK K (ξ i)) ᵥ* g.val)

def SlopesGE (μ : ℝ) (g : G K n) : Prop := SlopesLE (-μ) (dual g)

def archNorm (x : Matrix (Fin n) (Fin n) (Adele K)) : ℝ := ‖fun i => ∑ j, ‖(x i j).1‖‖

def IsIntegral (x : Matrix (Fin n) (Fin n) (Adele K)) : Prop := ∀ v i j, ‖at_ v (x i j)‖ ≤ 1

structure SizeLE (N : ℕ) (x : Matrix (Fin n) (Fin n) (Adele K)) : Prop where
  integral : IsIntegral (N • x)
  norm_le : archNorm x ≤ N

variable (K n) in
def ball (N : ℕ) : Set (G K n) := {g | SizeLE N g.val ∧ SizeLE N (g⁻¹).val}

structure HasLevel (N : ℕ) (g : G K n) : Prop where
  le : ∀ v i j, ‖at_ v ((g.val - 1) i j)‖ ≤ ‖(N : v.adicCompletion K)‖
  inv : IsIntegral (g⁻¹).val

def displacement (g : G K n) : ℝ := archNorm (g.val - 1)

variable (K n) in
def near (N : ℕ) : Set (G K n) := {g | HasLevel N g ∧ N * displacement g ≤ 1}

def HasOscillation (N : ℕ) : ℕ → ℝ → (G K n → ℂ) → Prop
  | 0, M, F => ∀ g, ‖F g‖ ≤ M
  | m + 1, M, F => (∀ g, ‖F g‖ ≤ M) ∧
      ∀ u ∈ near K n N, HasOscillation N m (N * displacement u * M) fun g => F (g * u) - F g

section

variable {R : Type} [CommRing R]

def upper (x : Fin n → Fin n → R) : GL (Fin n) R :=
  GeneralLinearGroup.mk'' (of fun i j => if i < j then x i j else if i = j then 1 else 0) <| by
    rw [det_of_upperTriangular fun i j (h : j < i) => by simp [h.not_gt, h.ne']]; simp

def radical (k : ℕ) (x : Fin n → Fin n → R) : GL (Fin n) R :=
  upper fun i j => if i.val < k ∧ k ≤ j.val then x i j else 0

def superSum (x : Fin n → Fin n → R) : R := ∑ i : Fin n, ∑ j : Fin n, if j.val = i.val + 1 then x i j else 0

def lastRow (g : GL (Fin n) R) (j : Fin n) : R := g.val ⟨n - 1, Nat.sub_one_lt_of_lt j.2⟩ j

def levi {k l : ℕ} : GL (Fin k) R × GL (Fin l) R →* GL (Fin (k + l)) R :=
  MonoidHom.toHomUnits ⟨⟨fun g => (fromBlocks g.1.val 0 0 g.2.val).submatrix finSumFinEquiv.symm finSumFinEquiv.symm,
    by simp⟩, fun g h => by simp [fromBlocks_multiply]⟩

variable (R n) in
def unipotent : Subgroup (GL (Fin n) R) := .closure (Set.range upper)

end

variable (K) in
def torusMeasure : Measure (Adele K) :=
  ((RankinSelbergTheory.μR K).prod (RankinSelbergTheory.μF K)).restrict {x | x.1 ∈ ZSpan.fundamentalDomain (RankinSelbergTheory.bR K) ∧ ∀ v, ‖at_ v x‖ ≤ 1}

variable (K n) in
def matrixMeasure : Measure (Fin n → Fin n → Adele K) := .pi fun _ => .pi fun _ => torusMeasure K

def IsAutomorphic (F : G K n → ℂ) : Prop := ∀ γ g, F (rat K γ * g) = F g

def constantTerm (k : ℕ) (F : G K n → ℂ) (g : G K n) : ℂ := ∫ x, F (radical k x * g) ∂matrixMeasure K n

def whittaker (F : G K n → ℂ) (g : G K n) : ℂ := ∫ x, F (upper x * g) * psi K (superSum x) ∂matrixMeasure K n

def IsWhittaker (W : G K n → ℂ) : Prop := ∀ x g, W (upper x * g) = psi K (superSum x) * W g

def series (W : G K n → ℂ) (u : Fin n → Adele K) (h : G K n) : ℂ :=
  ∑' γ : GL (Fin n) K ⧸ unipotent n K, W (rat K γ.out⁻¹ * h) * psi K (lastRow (rat K γ.out⁻¹ * h) ⬝ᵥ u)

variable (K n) in
def cosets : Set (G K n) := {r | IsIntegral r.val ∧ displacement r = 0 ∧
  ∀ v, Hecke.rep (component v r : _ ⧸ RamanujanSelberg.KO v n) = component v r}

def detOrder (v : Place K) (g : G K n) : ℤ := -WithZero.log (Valued.v (at_ v g.val.det))

def cosetWeight (b : Place K → ℂ) (r : G K n) : ℂ :=
  Real.exp (-((n : ℝ) - 1) / 2 * degree r) * ∏ᶠ v, b v ^ (detOrder v r).toNat

def raiseBy (b : Place K → ℂ) (F : G K n → ℂ) (g : G K n) : ℂ := ∑ᶠ r ∈ cosets K n, cosetWeight b r * F (g * r)

def lowerBy (b : Place K → ℂ) (F : G K n → ℂ) (g : G K n) : ℂ := ∑ᶠ r ∈ cosets K n, cosetWeight b r * F (g * dual r)

def raise {k : ℕ} (a : Place K → Fin k → ℂ) (F : G K n → ℂ) : G K n → ℂ :=
  (List.ofFn fun i v => a v i).foldr raiseBy F

def lower {k : ℕ} (a : Place K → Fin k → ℂ) (F : G K n → ℂ) : G K n → ℂ :=
  (List.ofFn fun i v => a v i).foldr lowerBy F

def heckeAt (v : Place K) (t : GL (Fin n) (v.adicCompletion K)) (φ : G K n → ℂ) (g : G K n) : ℂ :=
  ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO v n) (t : _ ⧸ RamanujanSelberg.KO v n), φ (g * single v h.out)

structure IsEigenAt (v : Place K) (β : Fin n → ℂ) (φ : G K n → ℂ) : Prop where
  spherical : ∀ k ∈ RamanujanSelberg.KO v n, ∀ g, φ (g * single v k) = φ g
  eq : ∀ ϖ, RamanujanSelberg.Unif v ϖ → ∀ i ≤ n, ∀ g,
    heckeAt v (RamanujanSelberg.blockScalarDiagonal i ϖ) φ g = √(RamanujanSelberg.q v) ^ (i * (n - i)) * (Finset.univ.val.map β).esymm i * φ g

end FontaineMazurTheory.Automorphy
