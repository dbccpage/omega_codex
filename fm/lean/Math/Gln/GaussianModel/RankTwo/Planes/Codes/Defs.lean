import Gln.GaussianModel.RankTwo.Planes.Codes.ColouredCells
import Gln.GaussianModel.RankTwo.Planes.Shadows.Defs
import Gln.GaussianModel.RankTwo.Planes.Matrices.AdditiveFunctor

noncomputable section
namespace RankTwoForms.Planes.Codes
open GaussianFoundations Maass Lattices Pascal Shadow Filter Topology
open GaussianFoundations.Motives (Qbar)
open scoped BigOperators
variable (τ : Scale)

def area : Width τ := (Width.N τ).mul (.N τ)

variable {τ}

theorem ratio_area {n : ℕ → ℕ} {t : ℝ} (h : Tendsto (fun N : ℕ => (n N / N ^ 2 : ℝ)) atTop (𝓝 t)) : (area τ).Ratio (fun i => n (τ.N i)) t :=
  (h.comp τ.tendsto_N).congr fun i => by simp [area, sq]

theorem nonempty_space_of_le {Q : Width τ} {ι : τ → Type} [∀ i, Fintype (ι i)] {t r : ℝ} (h : Q.Ratio (fun i => Fintype.card (ι i)) t) (l : t ≤ r) :
    Nonempty (Space Q ι (Fin (⌊r⌋₊ + 1))) :=
  Space.nonempty ((h.eventually_lt_const (l.trans_lt (Nat.lt_floor_add_one r))).mono fun i h => by
    rw [div_lt_iff₀ (mod_cast Q.pos i)] at h; rw [Nat.card_fin]; exact_mod_cast h.le)

theorem nonempty_space {Q : Width τ} {ι : τ → Type} [∀ i, Fintype (ι i)] {t : ℝ} (h : Q.Ratio (fun i => Fintype.card (ι i)) t) :
    Nonempty (Space Q ι (Fin (⌊t⌋₊ + 1))) := nonempty_space_of_le h le_rfl

variable (τ) in
def triSpace [Basics] (P : Board) : Space (area τ) (fun i => triangle (P.s * τ.N i) (P.w * τ.N i)) (Fin (⌊(P.s * P.w / 2 : ℝ)⌋₊ + 1)) :=
  (nonempty_space (by simpa only [Fintype.card_coe] using ratio_area (Basics.tendsto_card P.s.pos P.w.pos))).some

namespace Grid
variable (Γ : Grid) {n : Ideal FldInt} [Letters.Clear n] (k : Letters.Level n) (P : Board)

def lastBlock : ℕ := ⌊Γ.unit P⌋₊
abbrev Block := Fin (Γ.lastBlock P + 1)

theorem ratio_tile (t) : (area τ).Ratio (fun i => (Γ.tile k P (τ.N i) t).card) (Γ.unit P / Fintype.card (Γ.Tile n)) :=
  ratio_area (n := fun N => (Γ.tile k P N t).card) (Γ.tendsto_tile k P t)

variable (τ) in
def space (t : Γ.Tile n) : Space (area τ) (fun i => Γ.tile k P (τ.N i) t) (Γ.Block P) :=
  (nonempty_space_of_le (by simpa only [Fintype.card_coe] using Γ.ratio_tile k P t)
    (div_le_self (Γ.unit_pos P).le (Nat.one_le_cast.2 (Fintype.card_pos (α := Γ.Tile n))))).some

end Grid
end RankTwoForms.Planes.Codes
