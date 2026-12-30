import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.Defs
import Gln.GaussianModel.SteinbergRankThree.Adic.SupportDisjointness

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms ValuedField Half Filter Matrix

variable [Datum] {σ : Scale} {ι l m n : σ → Type} {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {K : Lin} [Tensor K] [ValuedField K]

namespace Bop
variable (a b : Matrix α β (Bop K))

theorem toMap_apply (x u) : toMap a x u = ∑ v, val (a u v) (fun _ => x v) () := by simp [toMap]

theorem onMap_toMap_apply {L} (φ : Hom K L) (x u) : φ.onMap (toMap a) x u = ∑ v, φ.onMap (val (a u v)) (fun _ => x v) () := by simp [toMap]

theorem toMap_add : toMap (a + b) = toMap a + toMap b := by ext; simp [toMap_apply, Finset.sum_add_distrib]

theorem toMap_mul (b : Matrix β γ (Bop K)) : toMap (a * b) = (toMap a).comp (toMap b) := by
  ext x u
  have this (v) : (fun _ => toMap b x v) = ∑ w, val (b v w) fun _ => x w := by ext; simp [toMap_apply]
  rw [Lin.Map.comp_apply, toMap_apply, toMap_apply]
  simpa [this, mul_apply] using Finset.sum_comm

@[simp] theorem toMap_unit (a : Matrix Unit Unit (Bop K)) : toMap a = val (a () ()) := by ext; simp [toMap_apply]

theorem perm_toMap (g) : (perm g).onMap (toMap a) = toMap (a.map (g • ·)) := by ext; simp [toMap_apply, onMap_toMap_apply]

variable {a} in
theorem act_toMap_le {t : ℝ} (h : ∀ u v, ‖a u v‖ ≤ (ℓ : ℝ) ^ (-t)) : (toMap a).act (ball 0) ≤ ball t := fun _ k => by
  obtain ⟨x, m, rfl⟩ := (mem_act _).1 k
  refine mem_ball_iff.2 fun u => ?_
  convert sum_mem (t := .univ) fun v _ => norm_le_iff.1 (h u v) ((mem_act _).2 ⟨_, mem_ball_iff.1 m v, rfl⟩)
  simp [onMap_toMap_apply]

theorem act_toMap_within : (toMap a).act (ball 0) ≲ ball 0 := by
  obtain ⟨t, h⟩ := (eventually_all.2 fun u => eventually_all.2 fun v =>
    (a u v).exists_divisible.elim fun t h => (eventually_le_atBot t).mono fun _ => h.mono).exists
  exact ⟨-t, by grw [act_toMap_le fun u v => norm_le_iff.2 (h u v)]; simp⟩

theorem len_toMap_diagonal [DecidableEq α] {a b : α → Bop K} (w : ∀ u, (a u).lattice ≲ (b u).lattice) :
    len ((toMap (diagonal a)).act (ball 0)) ((toMap (diagonal b)).act (ball 0)) = ∑ u, len (a u).lattice (b u).lattice := by
  have e (a : α → Bop K) : (toMap (diagonal a)).act (ball 0) = (Lin.Sub.pi fun u => (a u).lattice).map (.pull (·, ())) := by
    have : toMap (diagonal a) = (Lin.Map.ofMat (.pull (·, ()))).comp ((Lin.Map.pi fun u => val (a u)).comp (.ofMat (.pull Prod.fst))) := by
      ext x u; rw [toMap_apply, Fintype.sum_eq_single u fun v h => by simp [h.symm]]; simp
    rw [this, act_comp, act_comp, act_ofMat, act_ofMat, map_ball_of_section (.pull (·, ())) (by simp), ← pi_ball, act_pi]; rfl
  rw [e, e, len_map_eq (fun x _ h => funext fun u => by simpa using congrFun h u.1) (.pi w), len_pi _ _ w]

theorem norm_mulVec_le {a : Matrix α β (Bop K)} {x : β → Bop K} {r s : ℝ} (p : 0 ≤ r) (q : 0 ≤ s) (h : ∀ u v, ‖a u v‖ ≤ r) (k : ∀ v, ‖x v‖ ≤ s) (u) :
    ‖(a *ᵥ x) u‖ ≤ r * s := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg p q) fun v _ => norm_mul_le_of_le (h u v) (k v)

end Bop

variable [AdicField σ K] (R : Chart ι) [A : Blocks ι m α] [B : Blocks ι n β] [C : Blocks ι l γ] {a b : ∀ i, Matrix (m i) (n i) Cl}

theorem ordBlocks_congr (e : ∀ᶠ i in σ.𝒰, a i = b i) : ordBlocks K R a = ordBlocks K R b :=
  Matrix.ext fun _ _ => ordOp_congr R (e.mono fun _ e => by rw [e])

theorem ordBlocks_add (h : Ordinary a := by fun_prop) (k : Ordinary b := by fun_prop) :
    (ordBlocks K R fun i => a i + b i) = ordBlocks K R a + ordBlocks K R b := Matrix.ext fun _ _ => ordOp_add R (h.submatrix ..) (k.submatrix ..)

theorem ordBlocks_mul [∀ i, Fintype (ι i)] [∀ i, Fintype (n i)] {b : ∀ i, Matrix (n i) (l i) Cl} (h : Ordinary a := by fun_prop)
    (k : Ordinary b := by fun_prop) : (ordBlocks K R fun i => a i * b i) = ordBlocks K R a * ordBlocks K R b := Matrix.ext fun x z => by
  simp only [ordBlocks, mul_apply, of_apply, ← ordOp_mul R (h.submatrix ..) (k.submatrix ..)]
  rw [← ordOp_sum R fun _ _ => (h.submatrix ..).mul (k.submatrix ..)]
  congr 1; ext i u v; simp [mul_apply, Matrix.sum_apply, ← (B.equiv i).sum_comp, Fintype.sum_prod_type]

theorem ordBlocks_diagonal [DecidableEq α] [∀ i, DecidableEq (ι i)] [∀ i, DecidableEq (m i)] (d : ∀ i, m i → Cl) :
    (ordBlocks K R fun i => diagonal (d i)) = diagonal fun x => ordOp K R fun i => diagonal fun u => d i (A.equiv i (x, u)) := Matrix.ext fun x y => by
  obtain rfl | h := eq_or_ne x y
  · rw [diagonal_apply_eq]; exact congrArg (ordOp K R) (by ext; simp [diagonal_apply])
  · rw [diagonal_apply_ne _ h, ← ordOp_zero R]; exact congrArg (ordOp K R) (by ext; simp [h])

theorem ordBlocks_one [DecidableEq α] [∀ i, DecidableEq (ι i)] [∀ i, DecidableEq (m i)] :
    (ordBlocks K R fun i => (1 : Matrix (m i) (m i) Cl)) = diagonal fun _ => ordOp K R fun _ => 1 := ordBlocks_diagonal R fun _ _ => 1

theorem norm_ordBlocks_le {r : ℝ} (p : 0 ≤ r) (h : ∀ᶠ i in σ.𝒰, ∀ u v, ‖a i u v‖ ≤ r ^ σ.N i) (x y) : ‖ordBlocks K R a x y‖ ≤ r :=
  norm_ordOp_le R p (h.mono fun _ h _ _ => h ..)

@[simp] theorem blockMap_self (a : ∀ i, Matrix (ι i) (ι i) Cl) : blockMap K R a = ordMap K R a := Bop.toMap_unit _

theorem blockMap_congr (e : ∀ᶠ i in σ.𝒰, a i = b i) : blockMap K R a = blockMap K R b := congrArg Bop.toMap (ordBlocks_congr R e)

theorem blockMap_add (h : Ordinary a := by fun_prop) (k : Ordinary b := by fun_prop) :
    (blockMap K R fun i => a i + b i) = blockMap K R a + blockMap K R b := by rw [blockMap, ordBlocks_add R h k]; exact Bop.toMap_add ..

theorem blockMap_mul [∀ i, Fintype (ι i)] [∀ i, Fintype (n i)] {b : ∀ i, Matrix (n i) (l i) Cl} (h : Ordinary a := by fun_prop)
    (k : Ordinary b := by fun_prop) : (blockMap K R fun i => a i * b i) = (blockMap K R a).comp (blockMap K R b) := by
  rw [blockMap, ordBlocks_mul R h k]; exact Bop.toMap_mul ..

@[simp] theorem perm_blockMap (g) (a : ∀ i, Matrix (m i) (n i) Cl) : (perm g).onMap (blockMap K R a) = blockMap K (R.move g) a :=
  (Bop.perm_toMap ..).trans (congrArg _ (Matrix.ext fun _ _ => perm_ordOp ..))

theorem on_blockMap (a : ∀ i, Matrix (m i) (n i) Cl) : On R.sites (blockMap K R a).graph := by
  refine ⟨_, subset_rfl, R.sites.countable_toSet, fun g h => ?_⟩
  have : (perm g).onMap (blockMap K R a) = blockMap K R a := (Bop.perm_toMap ..).trans (congrArg _ (Matrix.ext fun _ _ => (on_ordOp ..).fixed h))
  conv_rhs => rw [← this]
  simp [-perm_blockMap]

theorem act_blockMap_le (h : ∀ᶠ i in σ.𝒰, ∀ u v, ‖a i u v‖ ≤ 1) : (blockMap K R a).act (ball 0) ≤ ball 0 :=
  Bop.act_toMap_le (norm_ordBlocks_le R (by simp) (by simpa using h))

theorem act_blockMap_smul {c : σ → Cl} {t : ℝ} (e : ‖scalarOp K c‖ = (ℓ : ℝ) ^ (-t)) (M) (k : OrdScalar c := by fun_prop)
    (h : Ordinary a := by fun_prop) : (blockMap K R fun i => c i • a i).act M = twist t ((blockMap K R a).act M) := by
  rw [← act_diag_scalarOp e, ← act_comp]; congr 1; ext x u
  have e (v) : ordBlocks K R (fun i => c i • a i) u v = scalarOp K c * ordBlocks K R a u v := ordOp_smul R k (h.submatrix ..)
  have : (fun _ => blockMap K R a x u) = ∑ w, (ordBlocks K R a u w).val fun _ => x w := by ext; simp [blockMap, Bop.toMap_apply]
  rw [blockMap, Bop.toMap_apply]; simp [e, this, Reduction.ValuationRanks.Valuations.diag]

end SteinbergRankThree
