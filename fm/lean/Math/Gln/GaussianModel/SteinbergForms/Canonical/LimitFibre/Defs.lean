import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Fibre.Defs
import Gln.GaussianModel.SteinbergForms.Crossing.Gauge.FarNumber

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Lifting CategoryTheory
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {G : Type} [Group G] {Z : Y.Pt → Bool} {S : Set Site}

def Divisor.term (q : ℕ) (k : Fin n) : Divisor n := .single (.coord 0 k) q + .single (.coord 1 k) 1

omit [NeZero n] in
@[simp] theorem Divisor.deg_term (q : ℕ) (k : Fin n) : deg (term q k) = ![(q : ℝ), 1] := by ext j; fin_cases j <;> simp [term]

structure Fibre.Toric.Peaks (T : Y.Toric G) (q : ℕ) (R : ℝ) (k : Fin n) (σ : Y.Pt → Bop K) : Prop where
  deep {r : Fin 2 → Fin n → ℝ} : (∀ j i, |r j i| ≤ R) → (∀ j, r j k = 0) → (∀ l, 0 ≤ q * r 0 l + r 1 l) → ∀ᶠ y in (T.vertex 1 r).mean.ae, Deep 0 (σ y)
  unit {ρ : ℝ} : ρ ∈ Set.Ioc 0 R → (T.vertex 1 fun _ i => if i = k then 0 else ρ).length 0 1 σ = 1

def Fibre.Toric.Separated (T : Y.Toric G) (Z : Y.Pt → Bool) (q : ℕ) (R : ℝ) : Prop := ∀ δ > (0 : ℝ), ∀ k, ∃ s : Bool → Y.Pt → Bop K,
  (∀ p, Y.Integral ((2 * δ) • Divisor.term q k) (s p) ∧ Y.Low (if Z · = p then δ * R else 0) (s p)) ∧ T.Peaks q R k (s true + s false)

variable [HasRationals K]

variable (Y S) in
abbrev Fibre.widths : Degrees (Y.germs S) (Fin 2 → ℝ) where
  hom v w := { (Y.sec S (.std n (w - v))).comap (Y.germs S).subtype.toAddMonoidHom with
    smul_mem' := fun x _ m => Y.mul_mem_sec ⟨_, .const (HasRationals.out.choose_spec x), fun _ => FilledFibreForms.on_rat .., rfl⟩ m }
  one_mem _ := by simpa using Y.one_mem_sec
  mul_mem a b := Y.mul_mem_sec a b (by simp)

abbrev Gauge.res (𝒢 : Gauge Y Z S) {C : Type*} [Category* C] [Preadditive C] (N : (Y.widths S).Mod C) : 𝒢.A.Mod C :=
  N.comap _ (𝒢.φ.codRestrict _ 𝒢.germ) (fun a k => a k) fun h => by simpa [Divisor.hodge] using 𝒢.mem_hom 0 h

abbrev farSides (n q : ℕ) : Nets.Sides Unit (Fin 2) := fun p => if p () then beta n q else 0

variable (Y Z S) in
def Fibre.Slight {C : RamanujanBound.LenCat ℚ} (N : (Y.widths S).Mod C) (p : Bool) (T W : ℕ) (t e : ℝ) : Prop := ∀ a, ∀ d ≥ 1, a + d ∈ Nets.window (Fin 2) W →
  ∀ s ∈ (Y.widths S).hom (T * a ·) (T * (a + d) ·), Y.Low (if Z · = p then t else 0) s → RamanujanBound.rank (N.act (T * a ·) (T * (a + d) ·) s) ≤ e

variable (Y Z) in
def Fibre.Sided {A : Nets (Fin 2) n} {P : A.Parts} {q W} (F : Nets.Functional (fun _ => P) (farSides n q) W) (c : ℝ) (T : ℕ) (φ : A.B →+* Y.germs S) : Prop :=
  ∀ (mem : ∀ {a b s}, s ∈ A.hom a b → φ s ∈ (Y.widths S).hom (T * a ·) (T * b ·)) (p e) {C : RamanujanBound.LenCat ℚ} (N : (Y.widths S).Mod C), letI N' := N.comap A.degrees φ _ mem
    N'.Torsion P.ϖ → Y.Slight Z S N p T W (T * c / W) e → |F N'.ranks - farSides n q (fun _ => p) fun a => RamanujanBound.len (N'.obj a)| ≤ W * (A.defect W N' + e)

variable (Y Z S) in
structure Fibre.Wide (q W : ℕ) (c : ℝ) (T : ℕ) where
  A : Nets (Fin 2) n
  parts : A.Parts
  φ : A.B →+* Y.germs S
  mem {a b s} : s ∈ A.hom a b → φ s ∈ (Y.widths S).hom (T * a ·) (T * b ·)
  unit (k i) : ∃ u : Y.Germˣ, u = (φ (A.x k i)).1 ∧ u.1 ∈ Y.sec S (T • (Poles.axis k i).gap) ∧ u⁻¹.1 ∈ Y.sec S (-(T • (Poles.axis k i).gap))
  scalar : ∃ δ > 0, (φ parts.ϖ).1 = (pw δ : Y.Pt → Bop K)
  number : Nets.Functional (fun _ => parts) (farSides n q) W
  side : Y.Sided Z number c T φ

abbrev Fibre.Wide.res {q W c T} (F : Y.Wide Z S q W c T) {C : Type*} [CategoryTheory.Category C] [CategoryTheory.Preadditive C] (N : (Y.widths S).Mod C) := N.comap F.A.degrees F.φ _ F.mem
end SteinbergForms.Filling

namespace SteinbergForms.Canonical.Sequence.Limit
open GaussianFoundations Maass RankTwoForms Filter Topology Filling Lifting Nets CategoryTheory
open SteinbergRankThree (Bop)
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {M : I → ℝ}
  {V : ValuedProd 𝒰 K M} {𝒴 : Sequence n V} (L : 𝒴.Limit) (Z : ∀ i, (𝒴.Y i).Pt → Bool) [HasRationals V.K]

open Classical in
def side (x : L.Pt) : Bool := ∀ᶠ i in 𝒰, Z i (L.pt x i) = true

structure Far (q W : ℕ) [NeZero q] (c : ℝ) (S : Set Site) extends Gauge L.toFibre (L.side Z) S where
  number : Functional toGauge.sides (farSides n q) W
  long : number.IsLong
  power : φ parts.ϖ = (pw δ : L.Pt → Bop V.K)
  side : L.Sided (L.side Z) number c 1 (φ.codRestrict _ germ)
  near (a : ∀ i, (𝒴.Y i).Pt → Bop (K i)) (b : L.Arrow S) (t : ℝ) : (∀ i, (𝒴.Y i).gauss.height (b.target - b.source) = 0 ∧
    (𝒴.Y i).gauss.Vanishes (b.target - b.source) (t * M i) (a i) ∧ Off L.sites (a i) ∧ (∀ y, (a i y).On S) ∧
      Nonempty ((𝒴.Y i).ImageMeasurementData (Z i) q b.source b.target (a i))) →
    (∀ᶠ x in L.gauss.mean.ae, Goes V (fun i => a i (L.pt x i)) (b.form x)) → ∀ ε > 0, ∀ᶠ i in 𝒰,
      |L.unit * (𝒴.Y i).number (Z i) q b.source b.target (a i) - (toGauge.image b).number number| ≤
        W * ((toGauge.image b).defect W + L.unit * (𝒴.Y i).defect (Z i) q b.source b.target (a i) W + ∑ d ∈ window (Fin 2) W,
        |rk ((𝒴.Y i).act (b.source + .hodge n d) (b.target + .hodge n d) (a i)).range - rk (b.map d).range|) + ε

variable {L Z} {q W : ℕ} [NeZero q] {c : ℝ} {S : Set Site} (F : L.Far Z q W c S)

abbrev Far.wide : L.Wide (L.side Z) S q W c 1 := ⟨F.A, F.parts, F.φ.codRestrict _ F.germ,
  fun h => by simpa [Divisor.hodge] using F.mem_hom 0 h, by simpa using F.unit, ⟨_, F.pos, F.power⟩, F.number, F.side⟩

theorem Far.wide_res {C : RamanujanBound.LenCat ℚ} (N : (L.widths S).Mod C) : F.wide.res N = F.res N := by unfold Fibre.Wide.res Gauge.res; congr! 1; simp

end SteinbergForms.Canonical.Sequence.Limit
