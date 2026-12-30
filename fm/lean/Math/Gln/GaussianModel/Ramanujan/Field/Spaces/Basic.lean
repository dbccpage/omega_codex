import Gln.GaussianModel.Ramanujan.Field.Spaces.Category

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits
open GaussianFoundations.Laurent (OpField)

variable (K R : Type) [Field K] [OpField R] [Algebra K R]

def Space : LenCat K := (Spaces.nonempty K R).some.cat

namespace Space

def W : Space K R := (Spaces.nonempty K R).some.W

variable {R}

def op : R ≃ₐ[K] End (W K R) := (Spaces.nonempty K R).some.op

variable {K}

@[simp] theorem rank_op (x : R) : rank (op K x) = ‖x‖ := (Spaces.nonempty K R).some.rank_op x

instance : IsSplit (Space K R) := (Spaces.nonempty K R).some.isSplit

@[simp] theorem len_W : len (W K R) = 1 := by simpa [End.one_def] using rank_op (K := K) (1 : R)

@[reassoc] theorem op_comp (x y : R) : op K y ≫ op K x = op K (x * y) := (map_mul (op K) x y).symm

theorem exists_retract {X Y : Space K R} (h : len X ≤ len Y) : ∃ (i : X ⟶ Y) (p : Y ⟶ X), i ≫ p = 𝟙 X :=
  have : ∃ i : X ⟶ Y, Mono i := (Spaces.nonempty K R).some.exists_mono h
  let ⟨i, _⟩ := this; ⟨i, IsSplit.exists_retraction i⟩

theorem nonempty_iso {X Y : Space K R} (h : len X = len Y) : Nonempty (X ≅ Y) := by
  obtain ⟨i, p, e⟩ := exists_retract h.le
  have := mono_of_mono_fac e
  have := isIso_of_mono_of_len_le i h.ge
  exact ⟨asIso i⟩

end Space
end RamanujanBound
