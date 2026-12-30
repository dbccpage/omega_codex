import Gln.Motives.AbelianVarieties.Shtukas.PrimesAndReadings.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Fibre.Index
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology

@[simps] def shear {X X' : Type} [AddCommGroup X] [AddCommGroup X'] (f : X →+ X') : X × X' ≃ X × X' where
  toFun x := (x.1, x.2 + f x.1)
  invFun x := (x.1, x.2 - f x.1)
  left_inv _ := by simp
  right_inv _ := by simp

namespace Spaces
variable (S : Spaces) {X X' : Type} [AddCommGroup X] [AddCommGroup X']

def quot (D : AddSubgroup X) : S.Flag X := S.read (QuotientAddGroup.leftRel D)

open Classical in
def along (j : X →+ X') (y : S.Flag X) : S.Flag X' :=
  if h : ∃ e : X × (X' ⧸ j.range) ≃+ X', ∀ x, e (x, 0) = j x then S.move h.choose.toEquiv (flagImage₂ (S.inl _) y) else 0

variable (R : Type) [CommRing R] [Adic R]

abbrev Boxes (M : Type) [AddCommGroup M] [Module R M] := ∀ n : ℕ, ℕ → S.Flag (Res R M n)

def β : S.Boxes R R := fun _ t =>
  S.chart ![Setoid.ker fun x => Res.val x % Adic.L R ^ t, Setoid.ker fun x => Res.val x / Adic.L R ^ t] ![-1, 0]

end Spaces

structure Fibre (I : Index) (S : I → System) where
  base (i : I) : (S i).Exact
  R : ℝ → I → System
  red (c : ℝ) (i : I) : (S i).Hom (R c i)
  antitone (i : I) {Ω : Type} [Finite Ω] [Nonempty Ω] (X Y : (S i).L Ω) :
    AntitoneOn (fun c => GaussianFoundations.rk ((red c i).sub X ⊓ (red c i).sub Y)) (.Ioi 0)
  exact {Ω Ω' : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)]
      (p : Formula (∀ i, (S i).L (Ω i))) (q : Formula (∀ i, (S i).L (Ω' i))) : ∀ ε > 0, ∀ᶠ c in 𝓝[>] 0, ∀ᶠ i in I.𝒰,
    let X := p.eval fun X => (red c i).sub (X i)
    let Y := q.eval fun Y => (red c i).sub (Y i)
    |GaussianFoundations.rk ((R c i).inl (Ω' i) X ⊓ (R c i).inr (Ω i) Y) - GaussianFoundations.rk X * GaussianFoundations.rk Y| ≤ ε

def Fibre.self (I : Index) (S : I → System) (h : ∀ i, (S i).Exact) : Fibre I S where
  base := h
  R _ := S
  red _ i := .id (h i)
  antitone _ _ _ _ _ _ _ _ _ _ _ := le_rfl
  exact p q ε hε := .of_forall fun _ => .of_forall fun i => by
    intro X Y
    rw [h i X Y, sub_self, abs_zero]
    exact hε.le

def Index.Tame (I : Index) {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, GaussianFoundations.RankLattice (L i)] [∀ i, CompleteSpace (L i)] (y : ∀ i, GaussianFoundations.Flag (L i)) : Prop :=
  ∀ ε > 0, ∃ b > 0, ∀ᶠ i in I.𝒰, dist (y i) (clip (y i) (-(b * √(I.U i))) (b * √(I.U i))) ≤ ε * √(I.U i)

namespace Fibre
variable {I : Index} {S : I → System} (φ : Fibre I S) {Ω X X' : I → Type}
  [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)]

def Same (y z : ∀ i, (S i).Flag (Ω i)) : Prop :=
  ∀ ε > 0, ∀ᶠ c in 𝓝[>] 0, ∀ᶠ i in I.𝒰, dist ((φ.red c i).flag (y i)) ((φ.red c i).flag (z i)) ≤ ε * √(I.U i)

def pairing (y z : ∀ i, (S i).Flag (Ω i)) : ℝ :=
  limUnder (𝓝[>] 0) fun c => I.lim fun i => GaussianFoundations.Flag.pair ((φ.red c i).flag (y i)) ((φ.red c i).flag (z i)) / I.U i

def Mor (Y : ∀ i, (S i).Flag (X i)) (Y' : ∀ i, (S i).Flag (X' i)) (f : ∀ i, X i →+ X' i) : Prop :=
  φ.Same (fun i => (S i).move (shear (f i)) ((S i).oplus (Y i) (Y' i))) fun i => (S i).oplus (Y i) (Y' i)

structure State (Y : ∀ i, (S i).Flag (X i)) : Prop where
  finite (i) : Finite (X i)
  sample : I.Sample X
  tame : I.Tame Y
  mean : Tendsto (fun i => GaussianFoundations.Flag.mean (Y i) / √(I.U i)) I.𝒰 (𝓝 0)
  self : φ.Mor Y Y fun _ => .id _
  zero : φ.Mor (fun _ => 0) Y fun _ => .id _
  whole : ∃ b > 0, φ.Mor Y (fun i => (S i).whole (X i) (-b)) fun _ => .id _
  cancel : φ.pairing Y (fun i => (S i).whole (X i) 1) + φ.pairing Y (fun i => (S i).whole (X i) (-1)) = 0

def rk (Y : ∀ i, (S i).Flag (X i)) (f : ∀ i, X i →+ X' i) : ℝ := -φ.pairing Y fun i => (S i).quot (f i).ker

structure Box (Y : ∀ i, (S i).Flag (X i)) (D : ∀ i, AddSubgroup (X i)) : Prop extends φ.State Y where
  opp : let Λ i := (S i).quot (D i); φ.pairing Y Y + 2 * φ.pairing Y Λ + φ.pairing Λ Λ = 0

variable {R M M' : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

def Bdd (Y : ∀ i, (S i).Boxes R M) (Y' : ∀ i, (S i).Boxes R M') (f : I → M →ₗ[R] M') (a : ℝ) : Prop :=
  ∀ n t t' : I → ℕ, I.Modulus n → t ≤ n → t' ≤ n →
    I.SizeLE (fun i => (Adic.L R : ℝ) ^ t i / (Adic.L R : ℝ) ^ t' i) (-a) →
    φ.Mor (fun i => Y i (n i) (t i)) (fun i => Y' i (n i) (t' i)) fun i => Res.map (n i) (f i)

def Vec (Y : ∀ i, (S i).Boxes R M) (x : I → M) (a : ℝ) : Prop :=
  φ.Bdd (fun i => (S i).β R) Y (fun i => .toSpanSingleton R M (x i)) a

structure IsLattice (Y : ∀ i, (S i).Boxes R M) : Prop where
  box (n t : I → ℕ) : I.Modulus n → t ≤ n →
    φ.Box (fun i => Y i (n i) (t i)) fun i => (Res.down R M (n i) (t i)).ker
  smul (m : I → ℤ) (a : ℝ) : I.SizeLE (fun i => m i) a → φ.Bdd Y Y (fun i => m i • .id) a
  down (n n' t : I → ℕ) : I.Modulus n → n' ≤ n → t ≤ n' →
    φ.Mor (fun i => Y i (n i) (t i)) (fun i => Y i (n' i) (t i)) fun i => Res.down R M (n i) (n' i)

end Fibre

namespace HeightedPlaceSystem
variable (W : HeightedPlaceSystem) (I : Index)

abbrev Fibre := ShtukaTheory.Fibre I fun _ => W.toSystem

def generic : W.Fibre I := .self I _ fun _ => W.exact

def fibre (ω : I → W.Place) (Δ : I → ℝ) : W.Fibre I where
  base _ := W.exact
  R c i := W.R (ω i) (c * Δ i)
  red c i := W.red (ω i) (c * Δ i)
  antitone i _ _ _ X Y c hc c' hc' le := by
    rcases le_total 0 (Δ i) with h | h
    · exact W.antitone_meet (ω i) X Y (mul_le_mul_of_nonneg_right le h)
    · exact (tendsto_nhds_unique (W.tendsto_meet (ω i) X Y (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc') h))
        (W.tendsto_meet (ω i) X Y (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc) h))).le
  exact p q := W.exact_limit I.𝒰 ω Δ p q

variable {I} {Ω : I → Type}

def HeightLE (y : ∀ i, W.Flag (Ω i)) (H : I → ℝ) : Prop :=
  ∃ z, (W.generic I).Same y z ∧ ∀ᶠ i in I.𝒰, W.height (z i) ≤ .ofReal (H i * √(I.U i))

def Low (y : ∀ i, W.Flag (Ω i)) (s : I → ℝ) : Prop := ∀ m, I.HasSize m 0 → W.HeightLE y fun i => s i / m i

variable {R M : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M]

structure LowLattice (Y : I → W.Boxes R M) (s : I → ℝ) : Prop extends (W.generic I).IsLattice Y where
  low (n t : I → ℕ) : I.Modulus n → t ≤ n → W.Low (fun i => Y i (n i) (t i)) s

end HeightedPlaceSystem
end ShtukaTheory
