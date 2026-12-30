import Gln.GaussianModel.Ramanujan.Primitive.LatticeCount

noncomputable section

namespace RamanujanBound.Lat

open Finset

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] {n a : ℕ}
  {A A' B B' : Lat O K n} {g : GL (Fin n) K}

def gens (B A : Lat O K n) : ℕ := index (B ⊔ A.scale 1) A

theorem gens_eq (h : B ≤ A) : gens B A = A.level - (B ⊔ A.scale 1).level := by
  rw [level_eq_add (sup_le h A.scale_one_le_self), gens]; simp

theorem gens_eq' (h : B ≤ A) : gens B A = (B.scale (-1) ⊓ A).level - B.level := by
  have e : (B ⊓ A.scale 1).scale (-1) = B.scale (-1) ⊓ A := by simp [scale_inf]
  have := level_sup_add_inf B (A.scale 1)
  rw [gens_eq h, ← e]; simp only [level_scale] at *; omega

theorem gens_mono (b : B' ≤ B) (h : B ≤ A) (a : A ≤ A') : gens B A ≤ gens B' A' := by
  have := gens_eq h
  have := gens_eq (b.trans h)
  have := gens_eq' (b.trans h)
  have := gens_eq' (b.trans (h.trans a))
  have := level_mono (sup_le_sup_right b (A.scale 1))
  have := level_mono (inf_le_inf_left (B'.scale (-1)) a)
  omega

theorem gens_le (h : B ≤ A) : gens B A ≤ A.level - B.level := by
  have := level_mono (le_sup_left : B ≤ B ⊔ A.scale 1)
  rw [gens_eq h]; omega

theorem gens_eq_zero (h : B ≤ A) : gens B A = 0 ↔ B = A := by
  refine ⟨fun e => h.antisymm (le_of_le_sup_scale_one (eq_of_level_le (sup_le h A.scale_one_le_self) ?_).ge), ?_⟩
  · have := gens_eq h; omega
  · rintro rfl; simpa using gens_le h

@[simp] theorem gens_smul : gens (g • B) (g • A) = gens B A := by rw [gens, ← smul_scale, ← smul_sup, index_smul, gens]

variable [Finite (IsLocalRing.ResidueField O)]

def below (a : ℕ) (A : Lat O K n) : Finset (Lat O K n) := between (A.scale a) A (A.level - a)

def above (a : ℕ) (B : Lat O K n) : Finset (Lat O K n) := between B (B.scale (-a)) (B.level + a)

def cyclicBelow (a : ℕ) (A : Lat O K n) : Finset (Lat O K n) := {B ∈ below a A | gens B A ≤ 1}

def cyclicAbove (a : ℕ) (B : Lat O K n) : Finset (Lat O K n) := {A ∈ above a B | gens B A ≤ 1}

theorem mem_below : B ∈ below a A ↔ B ≤ A ∧ A.level = B.level + a := by
  rw [below, mem_between]
  exact ⟨fun h => ⟨h.2.1, by omega⟩, fun h => ⟨scale_le_of_level h.1 h.2.le, h.1, by omega⟩⟩

theorem mem_above : A ∈ above a B ↔ B ≤ A ∧ A.level = B.level + a := by
  rw [above, mem_between, ← scale_le_iff]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, scale_le_of_level h.1 h.2.le, h.2⟩⟩

theorem mem_cyclicBelow : B ∈ cyclicBelow a A ↔ B ≤ A ∧ A.level = B.level + a ∧ gens B A ≤ 1 := by
  rw [cyclicBelow, mem_filter, mem_below, and_assoc]

theorem mem_cyclicAbove : A ∈ cyclicAbove a B ↔ B ≤ A ∧ A.level = B.level + a ∧ gens B A ≤ 1 := by
  rw [cyclicAbove, mem_filter, mem_above, and_assoc]

theorem mem_up_one : A ∈ up 1 B ↔ B ≤ A ∧ A.level = B.level + 1 := mem_above (a := 1)

@[simp] theorem below_zero : below 0 A = {A} := by simp [below, between]

theorem cyclicAbove_one : cyclicAbove 1 B = up 1 B := filter_true_of_mem fun A m => by
  obtain ⟨l, e⟩ := mem_above.1 m
  have := gens_le l
  omega

theorem smul_mem_cyclicAbove : g • A ∈ cyclicAbove a (g • B) ↔ A ∈ cyclicAbove a B := by
  simp [mem_cyclicAbove, level_smul g A, level_smul g B, add_assoc]

theorem sup_scale_mem (m : A ∈ cyclicAbove (a + 1) B) : B ⊔ A.scale 1 ∈ cyclicAbove a B ∧ A ∈ up 1 (B ⊔ A.scale 1) := by
  obtain ⟨l, e, c⟩ := mem_cyclicAbove.1 m
  have l' := sup_le l A.scale_one_le_self
  have := gens_eq l
  have := (gens_eq_zero l).not.2 (by rintro rfl; omega)
  exact ⟨mem_cyclicAbove.2 ⟨le_sup_left, by omega, (gens_mono le_rfl le_sup_left l').trans c⟩, mem_up_one.2 ⟨l', by omega⟩⟩

theorem sum_cyclicAbove {M : Type*} [AddCommMonoid M] [DecidableLE (Lat O K n)] (F : Lat O K n → Lat O K n → M) (a : ℕ) (B : Lat O K n) :
    ∑ A ∈ cyclicAbove (a + 1) B, ∑ A' ∈ up 1 A with ¬A'.scale 1 ≤ B ⊔ A.scale 1, F A A' =
      ∑ A' ∈ cyclicAbove (a + 1 + 1) B, F (B ⊔ A'.scale 1) A' := by
  rw [sum_comm' (t' := cyclicAbove (a + 1 + 1) B) (s' := fun A' : Lat O K n => {B ⊔ A'.scale 1})]
  · simp only [sum_singleton]
  intro A A'
  rw [mem_filter, mem_singleton]
  constructor
  · rintro ⟨m, u, h⟩
    obtain ⟨l, e, c⟩ := mem_cyclicAbove.1 m
    obtain ⟨l', s, e'⟩ := mem_up.1 u
    have : B ⊔ A.scale 1 < B ⊔ A'.scale 1 := lt_of_le_not_ge (sup_le_sup_left (scale_le_scale.2 l') B) (by simpa using h)
    have := level_strictMono this
    have := gens_eq l
    have := gens_eq (l.trans l')
    exact ⟨(eq_of_level_le (sup_le l s) (by omega)).symm, mem_cyclicAbove.2 ⟨l.trans l', by omega, by omega⟩⟩
  · rintro ⟨rfl, m⟩
    obtain ⟨m', u⟩ := sup_scale_mem m
    refine ⟨m', u, fun h => ?_⟩
    have := (mem_up_one.1 (sup_scale_mem m').2).2
    have := level_mono (sup_le (le_sup_left (a := B)) h)
    omega

end RamanujanBound.Lat
