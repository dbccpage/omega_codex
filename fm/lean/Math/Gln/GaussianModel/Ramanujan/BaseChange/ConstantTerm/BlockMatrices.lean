import Gln.GaussianModel.Ramanujan.BaseChange.HermitianMatrices

noncomputable section
namespace RamanujanBound.Change.Constant
open Matrix
variable {a b : ℕ} {R S : Type} [CommRing R] [CommRing S]

section
variable (A A' : Matrix (Fin a) (Fin a) R) (B B' : Matrix (Fin a) (Fin b) R) (C C' : Matrix (Fin b) (Fin a) R) (D D' : Matrix (Fin b) (Fin b) R)

def blocks : Matrix (Fin (a + b)) (Fin (a + b)) R := (fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

omit [CommRing R] in
@[simp] theorem blocks_apply : (∀ i j, blocks A B C D (.castAdd b i) (.castAdd b j) = A i j) ∧ (∀ i j, blocks A B C D (.castAdd b i) (.natAdd a j) = B i j) ∧
    (∀ i j, blocks A B C D (.natAdd a i) (.castAdd b j) = C i j) ∧ ∀ i j, blocks A B C D (.natAdd a i) (.natAdd a j) = D i j := by simp [blocks]

@[simp] theorem blocks_mul : blocks A B C D * blocks A' B' C' D' = blocks (A * A' + B * C') (A * B' + B * D') (C * A' + D * C') (C * B' + D * D') := by
  simp [blocks, fromBlocks_multiply]

theorem blocks_one : (blocks 1 0 0 1 : Matrix (Fin (a + b)) _ R) = 1 := by simp [blocks]

omit [CommRing R] in
@[simp] theorem blocks_inj : blocks A B C D = blocks A' B' C' D' ↔ A = A' ∧ B = B' ∧ C = C' ∧ D = D' :=
  (reindex finSumFinEquiv finSumFinEquiv).injective.eq_iff.trans fromBlocks_inj

omit [CommRing R] in
theorem exists_blocks (X : Matrix (Fin (a + b)) (Fin (a + b)) R) : ∃ A B C D, X = blocks A B C D :=
  ⟨_, _, _, _, by rw [blocks, fromBlocks_toBlocks (X.submatrix finSumFinEquiv finSumFinEquiv)]; simp⟩

omit [CommRing R] [CommRing S] in
theorem map_blocks (f : R → S) : (blocks A B C D).map f = blocks (A.map f) (B.map f) (C.map f) (D.map f) := by
  simp [blocks, ← submatrix_map, fromBlocks_map]

end

def levi : GL (Fin a) R × GL (Fin b) R →* GL (Fin (a + b)) R :=
  MonoidHom.toHomUnits ⟨⟨fun m => blocks m.1 0 0 m.2, blocks_one⟩, by simp⟩

def radical (x : Fin a × Fin b → R) : GL (Fin (a + b)) R :=
  ⟨blocks 1 (of x.curry) 0 1, blocks 1 (-of x.curry) 0 1, by simp [-neg_of, blocks_one], by simp [-neg_of, blocks_one]⟩

variable (a b) in
def turn : Equiv.Perm (Fin (a + b)) := finAddFlip.trans (finCongr (add_comm b a))

variable (a b R) in
def weyl : GL (Fin (a + b)) R :=
  ⟨submatrix 1 (turn a b).symm (Equiv.refl _), submatrix 1 (Equiv.refl _) (turn a b).symm, by rw [submatrix_mul_equiv]; simp, by rw [submatrix_mul_equiv]; simp⟩

@[simp] theorem coe_levi (m : GL (Fin a) R × GL (Fin b) R) : (levi m).1 = blocks m.1.1 0 0 m.2.1 := rfl

@[simp] theorem coe_radical (x : Fin a × Fin b → R) : (radical x).1 = blocks 1 (of x.curry) 0 1 := rfl

@[simp] theorem turn_castAdd (i) : (turn a b (.castAdd b i)).1 = b + i := by simp [turn, add_comm]

@[simp] theorem turn_natAdd (i) : (turn a b (.natAdd a i)).1 = i := by simp [turn]

theorem weyl_mul (X : Matrix (Fin (a + b)) (Fin (a + b)) R) : (weyl a b R).1 * X = X.submatrix (turn a b).symm id := by
  ext; simp [weyl, mul_apply, one_apply]

theorem mul_weyl (X : Matrix (Fin (a + b)) (Fin (a + b)) R) : X * (weyl a b R).1 = X.submatrix id (turn a b) := by
  ext; simp [weyl, mul_apply, one_apply, Equiv.symm_apply_eq]

end RamanujanBound.Change.Constant
