import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.ConstantExtension

namespace FormsAsCovers.Summit.Near
open GaussianFoundations.Laurent QuaternionForms Matrix

variable {A B R ι : Type} [OpField A] [OpField B] [Ring R] [Fintype ι]

theorem rk_mid (a b c : Matrix ι ι A) : Mx.rk (a * b * c) ≤ Mx.rk b := (Mx.rk_mul_le_left ..).trans (Mx.rk_mul_le_right ..)

theorem rk_complement [DecidableEq ι] {U V : Matrix ι ι A} (p : U * V = 1) (q : V * U = 1) (c d X : Matrix ι ι A) :
    Mx.rk (fromBlocks U d c X) = Fintype.card ι + Mx.rk (X - c * V * d) := by
  rw [← Mx.rk_one (A := A), ← Mx.rk_fromBlocks]
  refine le_antisymm (le_trans (le_of_eq (congrArg _ ?_)) (rk_mid (fromBlocks U 0 c 1) _ (fromBlocks 1 (V * d) 0 1)))
    (le_trans (le_of_eq (congrArg _ ?_)) (rk_mid (fromBlocks V 0 (-c * V) 1) _ (fromBlocks 1 (-V * d) 0 1)))
  · simp [fromBlocks_multiply, ← mul_assoc, p]
  · simp [fromBlocks_multiply, mul_assoc, q, neg_add_eq_sub]

theorem rk_fold [DecidableEq ι] {E : ι → ι → R} (mul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (sum : ∑ i, E i i = 1) {a : Matrix ι ι R}
    (comm : ∀ i j k l, Commute (E i j) (a k l)) (f : R →+* A) : Mx.rk (a.map f) = Fintype.card ι * ‖f (∑ i, ∑ j, a i j * E i j)‖ := by
  let T : Matrix ι ι R := .of fun i j => E j i
  have one : T * T = 1 := by ext i j; simp [T, mul_apply, mul, one_apply, sum]
  have key : T * a * T = diagonal fun _ => ∑ i, ∑ j, a i j * E i j := by
    ext i j
    simp only [T, mul_apply, of_apply, fun i j k l => (comm i j k l).eq, Finset.sum_mul, mul_assoc, mul, diagonal_apply]
    rw [Finset.sum_comm]; split <;> simp
  have e : Mx.rk ((T * a * T).map f) = Fintype.card ι * ‖f (∑ i, ∑ j, a i j * E i j)‖ := by
    rw [key, diagonal_map (map_zero f), Mx.rk_diagonal]; simp [-map_sum]
  have le (a : Matrix ι ι R) : Mx.rk ((T * a * T).map f) ≤ Mx.rk (a.map f) := by simpa only [Matrix.map_mul] using rk_mid ..
  refine .trans (le_antisymm (le_trans ?_ (le _)) (le a)) e
  rw [← mul_assoc, ← mul_assoc, one, one_mul, mul_assoc, one, mul_one]

def HasEqualMatrixRanks (S : Set (A × B)) : Prop := ∀ ⦃ι : Type⦄ [Fintype ι] (a : Matrix ι ι (A × B)), (∀ i j, a i j ∈ S) → Mx.rk (a.map Prod.fst) = Mx.rk (a.map Prod.snd)

structure IsGraph (R : Subring (A × B)) : Prop where
  norm {z} : z ∈ R → ‖z.1‖ = ‖z.2‖
  inv {z : (A × B)ˣ} : z.1 ∈ R → z⁻¹.1 ∈ R

theorem IsGraph.isUnit {R : Subring (A × B)} (h : IsGraph R) {z} (m : z ∈ R) (u : IsUnit z.1) : IsUnit z :=
  Prod.isUnit_iff.2 ⟨u, isUnit_iff_rank.2 (h.norm m ▸ isUnit_iff_rank.1 u)⟩

theorem HasEqualMatrixRanks.exists_graph {S : AddSubgroup (A × B)} (h : HasEqualMatrixRanks (S : Set (A × B))) (one : 1 ∈ S) : ∃ R, IsGraph R ∧ ∀ z ∈ S, z ∈ R := by
  classical
  obtain ⟨M, le, fair, max⟩ := zorn_le_nonempty₀ {M : AddSubgroup (A × B) | HasEqualMatrixRanks (M : Set (A × B))} (fun c sub ch y m => ⟨sSup c, fun ι _ a k => by
    have : Nonempty c := ⟨y, m⟩
    choose T t i using fun p : ι × ι => (AddSubgroup.mem_sSup_of_directedOn ⟨y, m⟩ ch.directedOn).1 (k p.1 p.2)
    obtain ⟨U, l⟩ := ch.directedOn.directed_val.finite_le fun p => ⟨T p, t p⟩
    exact sub U.2 a fun x y => l (x, y) (i (x, y)), fun _ => le_sSup⟩) S h
  have key {u v} {a : (A × B)ˣ} (p : u ∈ M) (q : a.1 ∈ M) (r : v ∈ M) : u * a⁻¹.1 * v ∈ M := by
    refine max (y := M ⊔ .zmultiples (u * a⁻¹.1 * v)) (fun ι _ b k => ?_) le_sup_left (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _))
    simp only [SetLike.mem_coe, AddSubgroup.mem_sup, AddSubgroup.exists_mem_zmultiples] at k
    choose X x n e using k
    let Z := fromBlocks (diagonal fun _ : ι => a.1) (.of fun i j => -(n i j • v)) (diagonal fun _ : ι => u) (.of X)
    have rk {K : Type} [OpField K] (f : A × B →+* K) : Mx.rk (Z.map f) = Fintype.card ι + Mx.rk (b.map f) := by
      rw [fromBlocks_map, diagonal_map (map_zero f), diagonal_map (map_zero f), rk_complement (V := diagonal fun _ => f a⁻¹.1) (by simp [← map_mul])
        (by simp [← map_mul])]
      congr 2; ext i j
      simp [← e, -zsmul_eq_mul, mul_smul_comm]
    refine add_left_cancel ((rk (.fst A B)).symm.trans ((fair Z ?_).trans (rk (.snd A B))))
    rintro (i | i) (j | j)
    exacts [show ite .. ∈ M by split; exacts [q, zero_mem M], M.neg_mem (M.zsmul_mem r _), show ite .. ∈ M by split; exacts [p, zero_mem M], x i j]
  replace one := le one
  exact ⟨{ M with one_mem' := one, mul_mem' := fun p q => by simpa using key (a := 1) p one q },
    ⟨fun {z} m => by simpa [Mx.rk_unit] using fair (ι := Unit) (.of fun _ _ => z) fun _ _ => m, fun m => by simpa using! key one m one⟩, le⟩

end FormsAsCovers.Summit.Near
