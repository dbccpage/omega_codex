import Gln.GaussianModel.RankTwo.Leaf.Tube.Basic
import Gln.GaussianModel.RankTwo.Congruence.Rows.Defs
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.SignedVolume
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Multiplication

noncomputable section
namespace RankTwoForms.Leaf.Column
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Lattices Filter Topology MeasureTheory Finset Congruence Rows
open scoped BigOperators

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜}

variable (𝓛 K) in
structure Setting where
  {V : Place 𝓛.toFunctions K}
  {H : Heights 𝓛.toFunctions}
  {O : Origin V}
  S : Sheets H O
  ρ : ℚ
  inside : S.critical < ρ
  𝒰 : Ultrafilter ℝ
  le : (𝒰 : Filter ℝ) ≤ atTop

@[fun_prop] structure Tame (f : G → ℝ) : Prop where
  measurable : Measurable f
  bdd : Bdd f
  periodic (g) (a : FldInt) : f (g * slide (a : Adele)) = f g

@[ext] structure Spin where
  card : ℕ
  step : Adele
  ne_zero : card ≠ 0
  closed : ∃ a : FldInt, card * step = a
attribute [simp] Spin.ne_zero

@[simps!] instance : One Spin := ⟨1, 1, one_ne_zero, 1, by simp⟩
@[simps!] instance : Mul Spin := ⟨fun k m => ⟨k.1 * m.1, k.2 * m.2, mul_ne_zero k.3 m.3,
  have ⟨a, e⟩ := k.4; have ⟨b, e'⟩ := m.4; ⟨a * b, by rw [map_mul, ← e, ← e']; push_cast; ring⟩⟩⟩

instance : Monoid Spin where
  mul_assoc _ _ _ := Spin.ext (mul_assoc ..) (mul_assoc ..)
  one_mul _ := Spin.ext (one_mul _) (one_mul _)
  mul_one _ := Spin.ext (mul_one _) (mul_one _)

@[coe] abbrev spin (p : RayPrime) : Spin := ⟨p.1, p.inv, p.2.ne_zero, by simpa [eq_comm] using p.mul_inv_int.2 (p.natCast_mem.2 dvd_rfl)⟩

instance : Coe RayPrime Spin := ⟨spin⟩

def avg (k : Spin) (f : G → ℝ) (g : G) : ℝ := (∑ b ∈ range k.card, f (g * slide (b * k.step))) / k.card

def reach (ε : ℝ) : ℚ := (⌊(√ε)⁻¹⌋₊ : ℚ)⁻¹

theorem tendsto_reach : Tendsto (fun ε => (reach ε : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
  simpa [reach, Function.comp_def] using (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ)).comp <| tendsto_natCast_atTop_atTop.comp <|
    tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_inv_nhdsGT_zero)

theorem le_reach {ε : ℝ} (p : (0 : ℝ) < reach ε) : ε ≤ (reach ε : ℝ) ^ 2 := by
  refine (Real.sqrt_le_left p.le).1 ?_
  simp only [reach, Rat.cast_inv, Rat.cast_natCast, inv_pos] at p ⊢
  exact le_inv_of_le_inv₀ p (Nat.floor_le (by positivity))

namespace Setting
variable (T : Setting K 𝓛)

def κ : ℝ := T.ρ - T.S.critical

abbrev length (X : Marked 𝓛) (L L' : K.Mod Unit) : G → ℝ := tubeLen (T.S.point T.ρ) (T.V.tube X) L L'

abbrev above (U : Set Lattices.Lat) : Weight G := (mean T.𝒰).restrict (neighbour T.V.p ⁻¹' U)

structure Sized (X : Marked 𝓛) (r : ℝ) (n : G → ℝ) : Prop where
  pos : 0 < r
  rank : (mean T.𝒰 fun g => |X.r g - r|) = 0
  sharp : X.Sharp T.H n

def Rebased (I : G × Pt → K.Sub Unit) (v n : ℝ) : Prop := ∃ C σ, ∃ (Λ : K.Mod Unit) (b : Basis Λ (⊤ : K.Sub Unit)),
  T.Sized C v (fun _ => n) ∧ Λ ≋ ball 0 ∧ I = fun z => b.rel.relPreimage (perm σ (T.V.tube C z))

structure Outer (t : ℚ) (δ : ℝ) : Prop where
  eq : T.ρ - t = δ
  pos : 0 < δ
  le : δ ≤ 1 / 2
  κ_le : T.κ ≤ δ ^ 2

def System (A : G × Pt → K.Sub Unit) (r n : ℝ) : Prop := ∃ X σ ν, T.Sized X r ν ∧ Tame ν ∧ mean T.𝒰 ν ≤ n ∧ A = fun z => perm σ (T.V.tube X z)

structure Aux (R : G × Pt → K.Sub Unit) (ϱ n : ℝ) (Λ : K.Mod Unit) (S : Set Site) : Prop where
  system : T.System R ϱ n
  countable : S.Countable
  on (z) : On S (R z)
  lies : Lies S Λ
  lattice : Λ ≋ ball 0

def Lifts (I R : G × Pt → K.Sub Unit) (ϱ : ℝ) (Λ : K.Mod Unit) (U : Set Lattices.Lat) (t : ℚ) (s c η : ℝ) : Prop := ∃ Y ≤ Λ,
  (T.above U fun g => min (tubeLen (T.S.point T.ρ) R Λ (Y ⊔ twist s Λ) g) (c * ϱ)) +
    T.above U (tubeLen (T.S.point t) (fun z => I z ⊔ R z) Y (twist s Λ)) ≤ η * ϱ

def HasColumnDegreeAtLeast (I : G × Pt → K.Sub Unit) (v D : ℝ) (U : Set Lattices.Lat) (η δ : ℝ) : Prop := ∀ t, T.Outer t δ →
  ∃ R ϱ Λ S, T.Aux R ϱ η Λ S ∧ (∀ z, On Sᶜ (I z)) ∧ T.Lifts I R ϱ Λ U t (D * δ) (D * (D * δ) * v) (η * (D * δ) * v)

def order (X : Marked 𝓛) (Y : F.Sub Unit) (m : ℝ) (g : G) : ℝ := m * X.r g - T.O.short (X.fn g) Y m 0

structure Typed (X : Marked 𝓛) (r : ℝ) (o : G → ℝ) (η : ℝ) (M : K.Mod Unit) : Prop where
  bounded : M ≲ ball 0
  tame : Tame o
  order : ∃ Y m, 0 ≤ m ∧ T.V.emb Y = span M ∧ (mean T.𝒰 fun g => max 0 (r * o g - T.order X Y m g)) ≤ η * r ∧
    ∃ k, (m + 1) * mean T.𝒰 (T.length X (ball k) (M ⊔ ball (k + 1))) ≤ η * r

structure Probe (X : Marked 𝓛) (M : K.Mod Unit) (U : Set Lattices.Lat) (w η B ε : ℝ) where
  I : G × Pt → K.Sub Unit
  (v D e : ℝ)
  Z : Witness M (T.V.tube X) I η
  rebased : T.Rebased I v B
  calibrated : T.HasColumnDegreeAtLeast I v D U η (reach ε)
  width : Z.length * (D * v) ≤ w
  length : Z.length ≤ B
  degree : D ∈ Set.Icc B⁻¹ B
  cell : volume.real U ∈ Set.Icc B⁻¹ (1 - B⁻¹)
  le_e : B⁻¹ ≤ e

variable {T} in
def Probe.gain {X M U w η B ε} (P : T.Probe X M U w η B ε) (g : G) : ℝ :=
  P.D * ultrafilterLimitMean (T.S.point T.ρ) fun q => P.Z.gain P.e (T.V.tube X (g, q)) (P.I (g, q))

structure Types (X : Marked 𝓛) (r : ℝ) (M : Bool → K.Mod Unit) (s d : G → ℝ) (n₂ C η : ℝ) : Prop where
  typed : ∃ n o, Tame n ∧ T.Sized X r n ∧ T.Typed X r (fun g => o g - s g) η (M true) ∧ T.Typed X r o η (M false) ∧ mean T.𝒰 n - mean T.𝒰 o ≤ n₂
  le : n₂ ≤ C
  abs_le (g) : |d g| ≤ C
  near (g) : |avg T.V.p s g - d g| ≤ η

end Setting

class ColumnsHalf : Prop where
  out (C w : ℝ) (c : ℕ) {γ : ℝ} : 0 < γ → ∀ᶠ η in 𝓝[>] 0, ∀ B > 0, ∀ H ≥ 0, ∀ᶠ ε in 𝓝[>] 0, ∀ᶠ p : RayPrime in cofinite,
    ∀ {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} (T : Setting K 𝓛) X r M s d n₂,
      T.V.p = p → T.κ ≤ ε → T.Types X r M s d n₂ C η → ∀ᶠ k in atTop, ∀ (W : G → ℝ) (t : ℝ), Tame W →
      (mean T.𝒰 fun g => |tubeExp (T.S.point T.ρ) (T.V.tube X) (M true ⊔ ball k) (M false ⊔ ball k) g / r + T.κ * s g + t - W g|) ≤ η →
        OnColumns p T.𝒰 (fun g => clip H (W g)) γ ∧
        ∀ (cell : Lattices.Lat → Fin c) (χ : Fin c → Bool) (P : ∀ i, T.Probe X (M (χ i)) (cell ⁻¹' {i}) w η B ε), Measurable cell →
          (mean T.𝒰 fun g => if |W g| ≤ H then (P (cell (neighbour p g))).gain g / r else -C) ≤ n₂ + γ +
            mean T.𝒰 fun g => (χ (cell (neighbour p g))).toNat * d g +
              ((χ (cell (neighbour p g))).toNat - volume.real {Λ | χ (cell Λ)}) * clip H (W g)

end RankTwoForms.Leaf.Column
