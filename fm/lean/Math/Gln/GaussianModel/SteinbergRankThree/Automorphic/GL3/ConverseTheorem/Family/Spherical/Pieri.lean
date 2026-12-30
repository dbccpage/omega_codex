import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Spherical.Schur
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke.Pieri
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke.Action
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup

noncomputable section
namespace AutomorphicGLn.Family.Spherical
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField
open scoped Matrix

variable {k : Type} [Field k] [NumberField k] {n r s : ℕ} {v : Place k} {j : ℕ}
  {ψ : AddChar (Adele k) Circle} {W : G k n → ℂ}

def flip : Matrix (Fin n) (Fin n) (Adele k) := .of fun i j => if i.rev = j then 1 else 0

theorem flip_mul_flip : (flip * flip : Matrix (Fin n) (Fin n) (Adele k)) = 1 := Matrix.ext fun i j => by
  rw [Matrix.mul_apply, Fintype.sum_eq_single i.rev]
  · simp [flip, Matrix.one_apply]
  · intro a ha; simp [flip, ha.symm]

def longest : G k n := ⟨flip, flip, flip_mul_flip, flip_mul_flip⟩

def dual : G k n →* G k n := (MulAut.conj longest).toMonoidHom.comp invTranspose₃

theorem coe_dual (g : G k n) : (dual g).1 = (longest : G k n).1 * (g⁻¹).1ᵀ * (longest⁻¹ : G k n).1 := rfl

theorem dual_apply (g : G k n) (i j) : dual g i j = g⁻¹ j.rev i.rev := by
  have h1 (a b : Fin n) : (longest : G k n).1 a b = if a.rev = b then 1 else 0 := rfl
  have h2 (a b : Fin n) : (longest⁻¹ : G k n).1 a b = if a = b.rev then 1 else 0 := (h1 a b).trans (by simp [Fin.rev_eq_iff])
  simp only [coe_dual, Matrix.mul_apply, h1, h2]
  simp

theorem hasOrder_longest : HasOrder (longest : G k n) v 0 :=
  hasOrder_zero_iff.2 ⟨fun i j => (hasOrder_one (n := n) v).1 i.rev j, fun i j => (hasOrder_one (n := n) v).1 i.rev j⟩

theorem dual_mem_At {S} {g : G k n} (h : g ∈ SubgroupAtPlaces k n S) : dual g ∈ SubgroupAtPlaces k n S := fun w hw => by
  have := ((Agree.rfl (g := longest)).mul (transp_mem_At (inv_mem h) w hw)).mul (Agree.rfl (g := longest⁻¹))
  rwa [mul_one, mul_inv_cancel] at this

theorem dual_torus (t : Fin n → (Adele k)ˣ) : dual (torus t) = torus fun i => (t i.rev)⁻¹ :=
  Units.ext <| Matrix.ext fun i j => by
    rw [dual_apply, ← map_inv, torus_apply, torus_apply]
    by_cases h : i = j <;> simp [h, eq_comm (a := j)]

theorem isWhittakerAt_dual (h : IsWhittakerAt v ψ W) : IsWhittakerAt v ψ⁻¹ (W ∘ dual) where
  char x h1 h2 := by simpa [AddChar.map_neg_eq_inv] using h.char x h1 h2
  left u hu g := by
    have hi : u⁻¹ ∈ Uni k n := inv_mem hu.1
    have mem : dual u ∈ unipotent k n := fun i j le => by
      rw [dual_apply, hi _ _ (Fin.rev_le_rev.2 le)]; simp [Matrix.one_apply, eq_comm]
    have e : generic ψ (dual u) = generic ψ u⁻¹ := by
      simp only [generic, dual_apply, Finset.sum_filter]
      congr 2
      rw [Finset.sum_comm]
      refine Fintype.sum_equiv Fin.revPerm _ _ fun i => Fintype.sum_equiv Fin.revPerm _ _ fun j => if_congr ?_ rfl rfl
      simp only [Fin.revPerm_apply, Fin.val_rev]; omega
    rw [Function.comp, map_mul, h.left _ ⟨mem, dual_mem_At hu.2⟩, e, generic_inv hu.1]
    simp only [generic, AddChar.inv_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, Function.comp]
  fixed a ha g := by
    obtain ⟨h1, h2⟩ := mem_Cong_single.1 ha
    rw [Function.comp, map_mul]
    exact h.fixed _ (mem_Cong_single.2 ⟨dual_mem_At h1, (hasOrder_longest.mul h2.inv.transp).mul hasOrder_longest.inv⟩) _

def diag (v : Place k) (l : Fin n → ℤ) : G k n := torus fun i => unif v ^ l i

theorem val_zpow (t : (Adele k)ˣ) (l : ℤ) : Valued.v ((t ^ l).1.2 v) = Valued.v (t.1.2 v) ^ l :=
  map_zpow (((Valued.v : Valuation (v.adicCompletion k) _).toMonoidHom.comp (compAt v).toMonoidHom).comp (Units.coeHom _)) t l

theorem val_unif_zpow (l : ℤ) : Valued.v ((unif v ^ l).1.2 v) = WithZero.exp (-l) := by
  rw [val_zpow, val_unif, ← WithZero.exp_zsmul]; simp

def root (v : Place k) : ℂ := (√(ResidueFieldSize v) : ℝ)

theorem root_ne_zero (v : Place k) : root v ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (placeNorm_pos₈ v)).ne'

variable {N : ℕ}

def value (v : Place k) (W : G k (N + 1) → ℂ) (c : ℤ) (l : ℕ → ℕ) : ℂ :=
  root v ^ (∑ i : Fin (N + 1), l i * (N - 2 * i.1) : ℤ) * W (diag v fun i => l i + c)

def pad (d : Fin n → ℕ) (i : ℕ) : ℕ := if h : i < n then d ⟨i, h⟩ else 0

@[simp] theorem pad_val (d : Fin n → ℕ) (i : Fin n) : pad d i = d i := by simp [pad]

theorem pad_of_le (d : Fin n → ℕ) {i : ℕ} (h : n ≤ i) : pad d i = 0 := by simp [pad, h.not_gt]

theorem hecke_diag {W : G k (N + 1) → ℂ} (h : IsWhittakerAt v ψ W) (c : ℤ) {l : ℕ → ℕ} (hl : Short N l) (j : ℕ) :
    up N j (value v W c) l = (root v ^ (j * N))⁻¹ * value v (hecke v j W) c l := by
  have e := (isWhittakerAt_dual h).pieri (ϖ := unif v) ⟨unif_fst v, fun _ => unif_of_ne, val_unif v⟩
    (l := fun i => -(l i.rev + c)) (fun i => val_unif_zpow _) (g := 1) .rfl j
  rw [heckeT_comp_dual hasOrder_longest coe_dual h.fixed] at e
  simp only [mul_one, Pi.smul_apply, Function.comp, dual_torus, Fin.rev_rev, zpow_neg, inv_inv, smul_eq_mul, Nat.add_sub_cancel,
    ← root.eq_1, mul_inv, ← zpow_natCast (unif v), ← zpow_add] at e
  rw [value, mul_left_comm, diag, e, Finset.mul_sum, up]
  symm
  have size (d : Fin (N + 1) → ℕ) : wt N (pad fun i => d i.rev) = ∑ i, d i := by
    rw [wt, Finset.sum_range]; exact Fintype.sum_equiv Fin.revPerm _ _ fun i => pad_val _ _
  refine Finset.sum_nbij (fun d i => l i + pad (fun i => d i.rev) i) (fun d hd => ?_) (fun d _ d' _ e => ?_) (fun μ hμ => ?_) fun d _ => ?_
  · rw [Finset.mem_filter, Finset.mem_piAntidiag] at hd
    refine mem_larger.2 ⟨fun i hi => by simp [hl i hi, pad_of_le _ hi], by rw [wt_add, size, ← hd.1.1], fun i => ⟨by simp, ?_⟩⟩
    by_cases hi : i < N
    · have := hd.2 (Fin.rev ⟨i + 1, by omega⟩) (Fin.rev ⟨i, by omega⟩) (by simp only [Fin.val_rev]; omega)
      simp only [Fin.rev_rev] at this
      simp only [pad, Nat.add_lt_add_iff_right, hi, dite_true]; omega
    · simp [hl (i + 1) (by omega), pad, hi]
  · exact funext fun i => by simpa only [pad_val, Fin.rev_rev, add_right_inj] using congrFun e i.rev
  · obtain ⟨sh, e, s⟩ := mem_larger.1 hμ
    have eq : (fun i => l i + pad (fun i : Fin (N + 1) => μ i.rev.rev - l i.rev.rev) i) = μ := funext fun i => by
      have := s i; have := sh i; simp only [pad, Fin.rev_rev]; split_ifs <;> omega
    refine ⟨fun i => μ i.rev - l i.rev, Finset.mem_filter.2 ⟨Finset.mem_piAntidiag.2 ⟨?_, by simp⟩, fun i i' hi => ?_⟩, eq⟩
    · rw [← eq, wt_add, size fun i => μ i.rev - l i.rev] at e; exact Nat.add_left_cancel e
    · have : i.rev.1 = i'.rev + 1 := by simp only [Fin.val_rev]; omega
      have := s i'.rev; have := s (i'.rev + 1)
      simp only [‹i.rev.1 = _›]; omega
  · simp only [value, pad_val, diag, ← mul_assoc, ← zpow_add₀ (root_ne_zero v), Nat.cast_add, add_mul, Finset.sum_add_distrib]
    congr 3
    · refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
      simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]; congr 1; omega
    · funext i; rw [add_right_comm]

theorem mul_right (h : IsWhittakerAt v ψ W) (loc : IsLocal (some v) W) {κ : G k n} (hκ : HasOrder κ v 0) (g) : W (g * κ) = W g :=
  have a := agree_part (Set.mem_singleton (some v)) κ
  (loc _ _ (Agree.rfl.mul a.symm)).trans (h.fixed _ (mem_Cong_single.2 ⟨part_mem_At _ _, hκ.of_agree a⟩) g)

theorem mul_left (h : IsWhittakerAt v ψ W) (loc : IsLocal (some v) W) {u : G k n} (hu : u ∈ Uni k n) (g) :
    W (u * g) = generic ψ (part {some v} u) * W g :=
  (loc _ _ ((agree_part (Set.mem_singleton (some v)) u).symm.mul .rfl)).trans (h.left _ ⟨part_mem_Uni _ hu, part_mem_At _ _⟩ g)

theorem torus_eq (h : IsWhittakerAt v ψ W) (loc : IsLocal (some v) W) {t : Fin n → (Adele k)ˣ} {l : Fin n → ℤ}
    (ht : ∀ i, Valued.v ((t i).1.2 v) = WithZero.exp (-l i)) : W (torus t) = W (diag v l) := by
  have val (i) : Valued.v ((unif v ^ (-l i) * t i).1.2 v) = 1 := by
    rw [Units.val_mul, Prod.snd_mul, fin_mul_apply, map_mul, val_unif_zpow, ht, ← WithZero.exp_add]; simp
  have : HasOrder (torus fun i => unif v ^ (-l i) * t i) v 0 := by
    refine ⟨fun i j => ?_, ?_⟩
    · rw [torus_apply]; split_ifs
      · exact (val i).le
      · simp [Divides]
    · simp only [det_torus, Prod.snd_prod, fin_prod_apply, map_prod, val]; simp
  rw [← mul_right h loc this (diag v l), diag, ← map_mul]
  congr 2; funext i; simp

theorem continuous (h : IsWhittakerAt v ψ W) (loc : IsLocal (some v) W) : Continuous W := by
  have o : IsOpen {κ : G k n | HasOrder κ v 0} := by
    simp only [HasOrder, Set.ofPred_and, Set.ofPred_forall]
    exact (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      (isClopen_divides v 0).2.preimage (continuous_entry i j)).inter ((isClopen_val_eq v _).2.preimage Units.continuous_val.matrix_det)
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun g =>
    ⟨_, o.preimage (continuous_const_mul g⁻¹), by simpa using hasOrder_one v, fun a ha => ?_⟩)
  simpa using mul_right h loc ha g

end AutomorphicGLn.Family.Spherical
