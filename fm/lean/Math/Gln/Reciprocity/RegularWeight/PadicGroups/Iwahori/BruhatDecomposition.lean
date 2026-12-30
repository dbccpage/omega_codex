import Mathlib
import Gln.Reciprocity.RegularWeight.Families.Classicality.Lemmas
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.TriangularModMaximalIdeal
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Gln.Reciprocity.RegularWeight.Families.Classicality.StrictMapsAndIsogenies
section

open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.UniformizerMultiples
section
variable {K : Type} [Field K] (O : ValuationSubring K) (ϖ : Kˣ)

def MemUniformizerIdeal (x : K) : Prop := x * ((ϖ⁻¹ : Kˣ) : K) ∈ O

variable {O ϖ}
theorem memUniformizerIdeal_zero : MemUniformizerIdeal O ϖ 0 := by unfold MemUniformizerIdeal; rw [zero_mul]; exact O.zero_mem
theorem memUniformizerIdeal_add {x y : K} (hx : MemUniformizerIdeal O ϖ x) (hy : MemUniformizerIdeal O ϖ y) : MemUniformizerIdeal O ϖ (x + y) := by
  unfold MemUniformizerIdeal at *; rw [add_mul]; exact add_mem hx hy
theorem memUniformizerIdeal_neg {x : K} (hx : MemUniformizerIdeal O ϖ x) : MemUniformizerIdeal O ϖ (-x) := by
  unfold MemUniformizerIdeal at *; rw [neg_mul]; exact neg_mem hx
theorem memUniformizerIdeal_sub {x y : K} (hx : MemUniformizerIdeal O ϖ x) (hy : MemUniformizerIdeal O ϖ y) : MemUniformizerIdeal O ϖ (x - y) := by
  rw [sub_eq_add_neg]; exact memUniformizerIdeal_add hx (memUniformizerIdeal_neg hy)
theorem memUniformizerIdeal_mul_left {a x : K} (ha : a ∈ O) (hx : MemUniformizerIdeal O ϖ x) : MemUniformizerIdeal O ϖ (a * x) := by
  unfold MemUniformizerIdeal at *; rw [mul_assoc]; exact mul_mem ha hx
theorem memUniformizerIdeal_mul_right {a x : K} (hx : MemUniformizerIdeal O ϖ x) (ha : a ∈ O) : MemUniformizerIdeal O ϖ (x * a) := by
  rw [mul_comm]; exact memUniformizerIdeal_mul_left ha hx
theorem memUniformizerIdeal_sum {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, MemUniformizerIdeal O ϖ (f i)) : MemUniformizerIdeal O ϖ (∑ i ∈ s, f i) := by
  unfold MemUniformizerIdeal at *; rw [Finset.sum_mul]; exact sum_mem h
theorem mem_of_memUniformizerIdeal (hϖ : (ϖ : K) ∈ O) {x : K} (hx : MemUniformizerIdeal O ϖ x) : x ∈ O := by
  have : x = x * ((ϖ⁻¹ : Kˣ) : K) * ϖ := by rw [mul_assoc, Units.inv_mul, mul_one]
  rw [this]; exact mul_mem hx hϖ

theorem of_nonunit (hϖ : (ϖ : K) ∈ O)
    (hf : ∀ x : Kˣ, ∃ (k : ℤ) (u : Kˣ), u.val ∈ O ∧ (u⁻¹).val ∈ O ∧ x = ϖ ^ k * u)
    {x : K} (hx : x ∈ O) (hu : x = 0 ∨ x⁻¹ ∉ O) : MemUniformizerIdeal O ϖ x := by
  rcases eq_or_ne x 0 with rfl | h0
  · exact memUniformizerIdeal_zero
  have hu' : x⁻¹ ∉ O := hu.resolve_left h0
  obtain ⟨k, u, hu1, hu2, e⟩ := hf (Units.mk0 x h0)
  have hx' : x = ((ϖ ^ k * u : Kˣ) : K) := by rw [← e]; rfl
  rcases le_or_gt k 0 with hk | hk
  · exfalso; apply hu'
    obtain ⟨n, hn⟩ : ∃ n : ℕ, -k = n := ⟨(-k).toNat, by omega⟩
    have : x⁻¹ = ((ϖ ^ (-k) * u⁻¹ : Kˣ) : K) := by
      rw [hx', ← Units.val_inv_eq_inv_val, mul_inv, zpow_neg]
    rw [this, Units.val_mul, hn, zpow_natCast, Units.val_pow_eq_pow_val]
    exact mul_mem (pow_mem hϖ _) hu2
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, k - 1 = n := ⟨(k - 1).toNat, by omega⟩
    have : x * ((ϖ⁻¹ : Kˣ) : K) = ((ϖ ^ (k - 1) * u : Kˣ) : K) := by
      rw [hx', ← Units.val_mul, zpow_sub_one, mul_right_comm]
    unfold MemUniformizerIdeal; rw [this, Units.val_mul, hn, zpow_natCast, Units.val_pow_eq_pow_val]
    exact mul_mem (pow_mem hϖ _) hu1

theorem scale {ι : Type} [Fintype ι] (w : ι → K) (hw : w ≠ 0) :
    ∃ l : K, l ≠ 0 ∧ (∀ i, l * w i ∈ O) ∧ ∃ i, l * w i = 1 := by
  obtain ⟨i1, hi1⟩ := Function.ne_iff.1 hw
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (w i)) ⟨i1, Finset.mem_univ _⟩
  have hne : w i0 ≠ 0 := by
    intro h; apply hi1
    have := hi0 i1 (Finset.mem_univ _)
    rw [h, map_zero] at this
    exact (map_eq_zero _).1 (le_antisymm this zero_le)
  refine ⟨(w i0)⁻¹, inv_ne_zero hne, fun i => ?_, i0, inv_mul_cancel₀ hne⟩
  rw [← O.valuation_le_one_iff, map_mul, map_inv₀]
  have h0 : O.valuation (w i0) ≠ 0 := (map_ne_zero _).2 hne
  exact inv_mul_le_one_of_le₀ (hi0 i (Finset.mem_univ _)) zero_le
end
end PhiModuleTheory.UniformizerMultiples
end
end
section

open scoped Classical
open PhiModuleTheory.UniformizerMultiples

set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.EchelonVectors
section
variable {K : Type} [Field K] (O : ValuationSubring K) (ϖ : Kˣ)

def IsEchelonFamily {n : ℕ} (W : Submodule K (Fin n → K)) (J : Finset (Fin n)) (b : Fin n → Fin n → K) : Prop :=
  ∀ j ∈ J, b j ∈ W ∧ (∀ j' ∈ J, b j j' = if j' = j then 1 else 0) ∧ (∀ c, b j c ∈ O) ∧ (∀ c, c < j → MemUniformizerIdeal O ϖ (b j c))

variable {O ϖ}
theorem exists_echelon_family (hϖ : (ϖ : K) ∈ O)
    (hf : ∀ x : Kˣ, ∃ (k : ℤ) (u : Kˣ), u.val ∈ O ∧ (u⁻¹).val ∈ O ∧ x = ϖ ^ k * u) {n : ℕ} (r : ℕ) :
    ∀ W : Submodule K (Fin n → K), r ≤ Module.finrank K W → ∃ J : Finset (Fin n), J.card = r ∧ ∃ b, IsEchelonFamily O ϖ W J b := by
  induction r with
  | zero => intro W _; exact ⟨∅, rfl, fun _ _ => 0, fun j hj => absurd hj (Finset.notMem_empty _)⟩
  | succ r ih =>
    intro W hW
    have hne : ∃ w ∈ W, w ≠ 0 := by
      by_contra h; push Not at h
      have : W = ⊥ := (Submodule.eq_bot_iff W).2 h
      rw [this, finrank_bot] at hW; omega
    obtain ⟨w, hwW, hw0⟩ := hne
    obtain ⟨l, -, hl, i, hi⟩ := scale (O := O) w hw0
    let S : Finset (Fin n) := Finset.univ.filter fun c => ∃ x ∈ W, (∀ i, x i ∈ O) ∧ x c = 1
    have hS : S.Nonempty := ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, l • w, W.smul_mem l hwW, hl, hi⟩⟩
    obtain ⟨x, hxW, hxO, hx1⟩ := (Finset.mem_filter.1 (S.min'_mem hS)).2
    set c0 := S.min' hS with hc0
    have hxD : ∀ c, c < c0 → MemUniformizerIdeal O ϖ (x c) := by
      intro c hc
      refine of_nonunit hϖ hf (hxO c) ?_
      by_contra h; push Not at h
      have : c ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, (x c)⁻¹ • x, W.smul_mem _ hxW,
        fun i => mul_mem h.2 (hxO i), by simp [inv_mul_cancel₀ h.1]⟩
      exact absurd (S.min'_le c this) (not_le.2 hc)
    have hx0 : x ≠ 0 := fun h => by simp [h] at hx1
    let W' : Submodule K (Fin n → K) := W ⊓ LinearMap.ker (LinearMap.proj c0)
    have hW'0 : ∀ y ∈ W', y c0 = 0 := fun y hy => by simpa using (Submodule.mem_inf.1 hy).2
    have hW'W : ∀ y ∈ W', y ∈ W := fun y hy => (Submodule.mem_inf.1 hy).1
    have hW' : r ≤ Module.finrank K W' := by
      have hle : W ≤ W' ⊔ K ∙ x := by
        intro y hy
        refine Submodule.mem_sup.2 ⟨y - y c0 • x, Submodule.mem_inf.2 ⟨W.sub_mem hy (W.smul_mem _ hxW), by simp [hx1]⟩,
          y c0 • x, Submodule.mem_span_singleton.2 ⟨_, rfl⟩, by abel⟩
      have h1 := Submodule.finrank_mono hle
      have h2 := Submodule.finrank_add_le_finrank_add_finrank W' (K ∙ x)
      have h3 := finrank_span_singleton (K := K) hx0
      omega
    obtain ⟨J', hJ', b', hb'⟩ := ih W' hW'
    have hc0J : c0 ∉ J' := fun h => by
      have e1 := (hb' c0 h).2.1 c0 h
      rw [hW'0 _ (hb' c0 h).1, if_pos rfl] at e1; exact zero_ne_one e1
    refine ⟨insert c0 J', by rw [Finset.card_insert_of_notMem hc0J, hJ'],
      fun j => if j = c0 then x - ∑ j' ∈ J', x j' • b' j' else b' j, ?_⟩
    intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · dsimp only; rw [if_pos rfl]
      refine ⟨W.sub_mem hxW (W.sum_mem fun j' hj' => W.smul_mem _ (hW'W _ (hb' j' hj').1)), ?_, ?_, ?_⟩
      · intro j'' hj''
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rcases Finset.mem_insert.1 hj'' with rfl | hj''
        · rw [hx1, Finset.sum_eq_zero fun j' hj' => by rw [hW'0 _ (hb' j' hj').1, mul_zero], if_pos rfl, sub_zero]
        · rw [Finset.sum_eq_single_of_mem j'' hj'' fun j' hj' hne => by
            rw [(hb' j' hj').2.1 j'' hj'', if_neg (Ne.symm hne), mul_zero], (hb' j'' hj'').2.1 j'' hj'', if_pos rfl,
            mul_one, sub_self]
          split_ifs with h
          · exact absurd (h ▸ hj'') hc0J
          · rfl
      · intro c
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact sub_mem (hxO c) (sum_mem fun j' hj' => mul_mem (hxO j') ((hb' j' hj').2.2.1 c))
      · intro c hc
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine memUniformizerIdeal_sub (hxD c hc) (memUniformizerIdeal_sum _ _ fun j' hj' => ?_)
        rcases lt_or_gt_of_ne (fun h : j' = c0 => hc0J (h ▸ hj')) with h | h
        · exact memUniformizerIdeal_mul_right (hxD j' h) ((hb' j' hj').2.2.1 c)
        · exact memUniformizerIdeal_mul_left (hxO j') ((hb' j' hj').2.2.2 c (lt_trans hc h))
    · have hjc : j ≠ c0 := fun h => hc0J (h ▸ hj)
      simp only [if_neg hjc]
      refine ⟨hW'W _ (hb' j hj).1, ?_, (hb' j hj).2.2.1, (hb' j hj).2.2.2⟩
      intro j'' hj''
      rcases Finset.mem_insert.1 hj'' with rfl | hj''
      · rw [hW'0 _ (hb' j hj).1, if_neg (Ne.symm hjc)]
      · exact (hb' j hj).2.1 j'' hj''
end
end PhiModuleTheory.EchelonVectors
end
end
section

open scoped Classical
open Classicality Classicality.BruhatCellStatements PhiModuleTheory.UniformizerMultiples PhiModuleTheory.EchelonVectors

set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.LocalIwahoriBruhat
section
variable {K : Type} [Field K] (O : ValuationSubring K) (ϖ : Kˣ) {m : ℕ}

def IsIwahoriAtPlace {n : ℕ} (h : GL (Fin n) K) : Prop :=
  ∀ i j, h.val i j ∈ O ∧ (h⁻¹).val i j ∈ O ∧ (j < i → MemUniformizerIdeal O ϖ (h.val i j))
def IsBlockUpperTriangularGL (m : ℕ) (z : GL (Fin (2 * m)) K) : Prop := ∀ i j, z.val (posB m true i) (posB m false j) = 0

theorem posB_inj (b : Bool) : Function.Injective (posB m b) := by
  intro i j h; unfold posB at h; split_ifs at h <;> simp [Fin.ext_iff] at h <;> exact Fin.ext h
theorem posB_ne (i j : Fin m) : posB m true i ≠ posB m false j := by
  intro h; have := congrArg Fin.val h; simp [posB] at this; omega

variable {O ϖ}
theorem permMatrix_mul_apply₂ {n : ℕ} (τ : Fin n ≃ Fin n) (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    ((pm τ : GL (Fin n) K).val * M) i j = M (τ.symm i) j := by
  show ((τ.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) K) * M) i j = _
  rw [PEquiv.toMatrix_toPEquiv_mul]; rfl

theorem perm_mem (I : Sub m) (a : Fin (2 * m)) : perm m I a ∈ I.1 ↔ (a : ℕ) < m := by
  unfold perm
  rcases h : finSumFinEquiv.symm (Fin.cast (two_mul m) a) with i | i
  · have ha : (a : ℕ) = i := by
      have := congrArg Fin.val ((Equiv.symm_apply_eq _).1 h); simpa using this
    simp [Equiv.trans_apply, h, ha]
  · have ha : (a : ℕ) = i + m := by
      have := congrArg Fin.val ((Equiv.symm_apply_eq _).1 h); simpa using this
    simp [Equiv.trans_apply, h, ha]
    exact Finset.mem_compl.1 (Finset.orderEmbOfFin_mem _ _ _)

theorem exists_parabolic_iwahori_bruhat_decomposition (hϖ : (ϖ : K) ∈ O)
    (hf : ∀ x : Kˣ, ∃ (k : ℤ) (u : Kˣ), u.val ∈ O ∧ (u⁻¹).val ∈ O ∧ x = ϖ ^ k * u) (g : GL (Fin (2 * m)) K) :
    ∃ I : Sub m, ∃ z h : GL (Fin (2 * m)) K, IsBlockUpperTriangularGL m z ∧ IsIwahoriAtPlace O ϖ h ∧ g = z⁻¹ * pm (perm m I).symm * h := by
  let W := Submodule.span K (Set.range fun i : Fin m => g.val (posB m true i))
  have hli : LinearIndependent K (fun i : Fin m => g.val (posB m true i)) :=
    ((Matrix.linearIndependent_rows_iff_isUnit).2 g.isUnit).comp _ (posB_inj true)
  have hW : m ≤ Module.finrank K W := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  obtain ⟨J, hJ, b, hb⟩ := exists_echelon_family hϖ hf m W hW
  have hJc : Jᶜ.card = m := by rw [Finset.card_compl, hJ, Fintype.card_fin]; omega
  let I : Sub m := ⟨Jᶜ, hJc⟩
  let E : Matrix (Fin (2 * m)) (Fin (2 * m)) K := fun j c => if j ∈ J ∧ c ∉ J then b j c else 0
  have hEE : E * E = 0 := by
    ext j c; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ => ?_
    simp only [E]; split_ifs with h1 h2 <;> simp_all
  let h : GL (Fin (2 * m)) K := ⟨1 + E, 1 - E,
    by calc (1 + E) * (1 - E) = 1 - E * E := by noncomm_ring
      _ = 1 := by rw [hEE, sub_zero],
    by calc (1 - E) * (1 + E) = 1 - E * E := by noncomm_ring
      _ = 1 := by rw [hEE, sub_zero]⟩
  have hEO : ∀ i j, E i j ∈ O := fun i j => by
    simp only [E]; split_ifs with h1
    · exact (hb i h1.1).2.2.1 j
    · exact O.zero_mem
  refine ⟨I, pm (perm m I).symm * h * g⁻¹, h, ?_, ?_, by group⟩
  · intro i j
    rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc, permMatrix_mul_apply₂, Equiv.symm_symm]
    set s := perm m I (posB m true i) with hs0
    have hs : s ∈ J := by
      have := (perm_mem I (posB m true i)).not.2 (by simp [posB])
      simpa [I] using this
    have hbrow : ∀ k, h.val s k = b s k := fun k => by
      show (1 + E) s k = b s k
      rw [Matrix.add_apply, Matrix.one_apply]
      by_cases hk : k ∈ J
      · simp only [E, hk, not_true_eq_false, and_false, if_false, add_zero]
        rw [(hb s hs).2.1 k hk]; simp [eq_comm]
      · simp only [E, hk, hs, not_false_eq_true, and_self, if_true]
        rw [if_neg (fun e : s = k => hk (e ▸ hs)), zero_add]
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hb s hs).1
    have hrow : ∀ k, h.val s k = ∑ t, a t * g.val (posB m true t) k := fun k => by
      rw [hbrow k, ← ha]; simp [Finset.sum_apply]
    rw [Matrix.mul_apply]; simp_rw [hrow, Finset.sum_mul]; rw [Finset.sum_comm]
    have e1 : ∀ t, ∑ k, a t * g.val (posB m true t) k * (g⁻¹).val k (posB m false j) =
        a t * (g.val * (g⁻¹).val) (posB m true t) (posB m false j) := fun t => by
      rw [Matrix.mul_apply, Finset.mul_sum]; simp [mul_assoc]
    simp_rw [e1]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    exact Finset.sum_eq_zero fun t _ => by rw [Matrix.one_apply_ne (posB_ne t j), mul_zero]
  · intro i j
    refine ⟨?_, ?_, fun hij => ?_⟩
    · show (1 + E) i j ∈ O
      rw [Matrix.add_apply]; exact add_mem (by rw [Matrix.one_apply]; split_ifs; exacts [O.one_mem, O.zero_mem]) (hEO i j)
    · show (1 - E) i j ∈ O
      rw [Matrix.sub_apply]; exact sub_mem (by rw [Matrix.one_apply]; split_ifs; exacts [O.one_mem, O.zero_mem]) (hEO i j)
    · show MemUniformizerIdeal O ϖ ((1 + E) i j)
      rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hij), zero_add]
      simp only [E]; split_ifs with h1
      · exact (hb i h1.1).2.2.2 j hij
      · exact memUniformizerIdeal_zero
end
end PhiModuleTheory.LocalIwahoriBruhat
end
end
section

open scoped Classical
open Classicality Classicality.BruhatCellStatements PhiModuleTheory.UniformizerMultiples PhiModuleTheory.LocalIwahoriBruhat

set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.BlockTriangularClosure
section
variable {K : Type} [Field K] {O : ValuationSubring K} {ϖ : Kˣ} {m : ℕ}

theorem posB_surj (a : Fin (2 * m)) : ∃ b i, a = posB m b i := by
  by_cases h : (a : ℕ) < m
  · exact ⟨false, ⟨a, h⟩, by ext; simp [posB]⟩
  · exact ⟨true, ⟨a - m, by omega⟩, by ext; simp [posB]; omega⟩

theorem sum_split (f : Fin (2 * m) → K) : ∑ s, f s = ∑ i, f (posB m false i) + ∑ i, f (posB m true i) := by
  have hinj : Function.Injective (fun x : Bool × Fin m => posB m x.1 x.2) := by
    rintro ⟨b, i⟩ ⟨b', i'⟩ h
    simp only at h
    cases b <;> cases b'
    · rw [posB_inj false h]
    · exact absurd h.symm (posB_ne _ _)
    · exact absurd h (posB_ne _ _)
    · rw [posB_inj true h]
  have hbij := (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp [Fintype.card_prod]⟩
  rw [← Fintype.sum_bijective _ hbij (fun x => f (posB m x.1 x.2)) f (fun _ => rfl), Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm]

theorem isBlockUpperTriangularGL_one : IsBlockUpperTriangularGL m (1 : GL (Fin (2 * m)) K) := fun i j => by
  rw [Units.val_one, Matrix.one_apply_ne (posB_ne i j)]

theorem isBlockUpperTriangularGL_mul {x y : GL (Fin (2 * m)) K} (hx : IsBlockUpperTriangularGL m x) (hy : IsBlockUpperTriangularGL m y) : IsBlockUpperTriangularGL m (x * y) := fun i j => by
  rw [Units.val_mul, Matrix.mul_apply, sum_split]
  rw [Finset.sum_eq_zero fun k _ => by rw [hx i k, zero_mul], Finset.sum_eq_zero fun k _ => by rw [hy k j, mul_zero],
    add_zero]

theorem isBlockUpperTriangularGL_inv {z : GL (Fin (2 * m)) K} (hz : IsBlockUpperTriangularGL m z) : IsBlockUpperTriangularGL m z⁻¹ := by
  let D : Matrix (Fin m) (Fin m) K := fun i j => z.val (posB m true i) (posB m true j)
  have hli : LinearIndependent K (fun i : Fin m => z.val (posB m true i)) :=
    ((Matrix.linearIndependent_rows_iff_isUnit).2 z.isUnit).comp _ (posB_inj true)
  have key : ∀ u : Fin m → K, Matrix.vecMul u D = 0 → u = 0 := by
    intro u hu
    have h0 : ∑ i, u i • z.val (posB m true i) = 0 := by
      funext c
      obtain ⟨b, j, rfl⟩ := posB_surj c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      cases b
      · exact Finset.sum_eq_zero fun i _ => by rw [hz i j, mul_zero]
      · exact congrFun hu j
    funext i; exact Fintype.linearIndependent_iff.1 hli u h0 i
  have hD : IsUnit D := Matrix.vecMul_injective_iff_isUnit.1 fun u u' e => by
    have := key (u - u') (by rw [Matrix.sub_vecMul, show Matrix.vecMul u D = Matrix.vecMul u' D from e, sub_self])
    exact sub_eq_zero.1 this
  intro i j
  have hc : D.mulVec (fun i => (z⁻¹).val (posB m true i) (posB m false j)) = D.mulVec 0 := by
    funext r
    have e1 : (z.val * (z⁻¹).val) (posB m true r) (posB m false j) = 0 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_ne (posB_ne r j)]
    rw [Matrix.mul_apply, sum_split,
      Finset.sum_eq_zero fun k _ => by rw [hz r k, zero_mul], zero_add] at e1
    rw [Matrix.mulVec_zero, Pi.zero_apply, ← e1]; rfl
  exact congrFun (Matrix.mulVec_injective_iff_isUnit.2 hD hc) i
end
end PhiModuleTheory.BlockTriangularClosure
end
end
section

open scoped Classical
open Classicality Classicality.BruhatCellStatements PhiModuleTheory.UniformizerMultiples PhiModuleTheory.LocalIwahoriBruhat PhiModuleTheory.BlockTriangularClosure

set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.LocalCellDisjointness
section
variable {K : Type} [Field K] {O : ValuationSubring K} {ϖ : Kˣ} {m : ℕ}

theorem isBlockUpperTriangularGL_apply_eq_zero {y : GL (Fin (2 * m)) K} (hy : IsBlockUpperTriangularGL m y) {r c : Fin (2 * m)} (hr : m ≤ (r : ℕ)) (hc : (c : ℕ) < m) :
    y.val r c = 0 := by
  obtain ⟨b, i, rfl⟩ := posB_surj r
  obtain ⟨b', j, rfl⟩ := posB_surj c
  have hi := i.2
  have hj := j.2
  cases b
  · exfalso; have : ((posB m false i : Fin (2 * m)) : ℕ) = i := by simp [posB]
    omega
  · cases b'
    · exact hy i j
    · exfalso; have : ((posB m true j : Fin (2 * m)) : ℕ) = m + j := by simp [posB]
      omega

theorem isIwahoriAtPlace_diag_ne_zero (hϖ : (ϖ : K) ∈ O) (hϖ' : ((ϖ⁻¹ : Kˣ) : K) ∉ O) {n : ℕ} {h : GL (Fin n) K} (hh : IsIwahoriAtPlace O ϖ h)
    (a : Fin n) : h.val a a ≠ 0 := by
  intro h0
  let N : Matrix (Fin n) (Fin n) O := fun i j => ⟨h.val i j, (hh i j).1⟩
  let N' : Matrix (Fin n) (Fin n) O := fun i j => ⟨(h⁻¹).val i j, (hh i j).2.1⟩
  have eN : ((N.det : O) : K) = h.val.det := by
    rw [show ((N.det : O) : K) = O.toSubring.subtype N.det from rfl, RingHom.map_det]; rfl
  have eN' : ((N'.det : O) : K) = (h⁻¹).val.det := by
    rw [show ((N'.det : O) : K) = O.toSubring.subtype N'.det from rfl, RingHom.map_det]; rfl
  let π0 : O := ⟨ϖ, hϖ⟩
  let q := Ideal.Quotient.mk (Ideal.span {π0})
  have hmem : ∀ x : O, MemUniformizerIdeal O ϖ x → q x = 0 := fun x hx =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton'.2 ⟨⟨_, hx⟩, Subtype.ext (by
      show (x : K) * _ * _ = _; rw [mul_assoc, Units.inv_mul, mul_one])⟩)
  have hq : q N.det = 0 := by
    rw [RingHom.map_det, Matrix.det_of_isUpperTriangular]
    · refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
      show q (N a a) = 0
      have : N a a = 0 := Subtype.ext h0
      rw [this, map_zero]
    · intro i j hij
      show q (N i j) = 0
      exact hmem (N i j) ((hh i j).2.2 hij)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hq)
  have hdet : h.val.det * (h⁻¹).val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  apply hϖ'
  have e1 : (c : K) * (N'.det : K) * ϖ = 1 := by
    calc (c : K) * (N'.det : K) * ϖ = ((c * π0 : O) : K) * N'.det := by
          rw [Subring.coe_mul]; simp only [π0]; ring
      _ = 1 := by rw [hc, eN, eN', hdet]
  have e2 : ((ϖ⁻¹ : Kˣ) : K) = c * N'.det := by
    rw [Units.val_inv_eq_inv_val]; exact (eq_inv_of_mul_eq_one_left e1).symm
  rw [e2]; exact mul_mem c.2 (N'.det).2

theorem iwahori_bruhat_cell_index_unique (hϖ : (ϖ : K) ∈ O) (hϖ' : ((ϖ⁻¹ : Kˣ) : K) ∉ O) (I I' : Sub m) {y h : GL (Fin (2 * m)) K}
    (hy : IsBlockUpperTriangularGL m y) (hh : IsIwahoriAtPlace O ϖ h) (e : y * pm (perm m I).symm = pm (perm m I').symm * h) : I = I' := by
  have eh : h = (pm (perm m I').symm)⁻¹ * (y * pm (perm m I).symm) := eq_inv_mul_of_mul_eq e.symm
  have hval : ∀ a b, h.val a b = y.val ((perm m I').symm a) ((perm m I).symm b) := by
    intro a b; rw [eh, Units.val_mul, Units.val_mul]
    show ((((perm m I').symm.toPEquiv.toMatrix : Matrix (Fin (2 * m)) (Fin (2 * m)) K) *
      (y.val * ((perm m I).symm.symm.toPEquiv.toMatrix : Matrix (Fin (2 * m)) (Fin (2 * m)) K))) :
        Matrix (Fin (2 * m)) (Fin (2 * m)) K) a b = _
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]; rfl
  have hsub : I.1 ⊆ I'.1 := by
    intro a ha
    by_contra ha'
    apply isIwahoriAtPlace_diag_ne_zero hϖ hϖ' hh a
    rw [hval]
    apply isBlockUpperTriangularGL_apply_eq_zero hy
    · have := (perm_mem I' ((perm m I').symm a)).not
      rw [Equiv.apply_symm_apply] at this; exact not_lt.1 (this.1 ha')
    · have := perm_mem I ((perm m I).symm a)
      rw [Equiv.apply_symm_apply] at this; exact this.1 ha
  exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [I.2, I'.2]))
end
end PhiModuleTheory.LocalCellDisjointness
end
end
section

open scoped Classical
open Classicality Classicality.BruhatCellStatements PhiModuleTheory.LocalIwahoriBruhat PhiModuleTheory.BlockTriangularClosure PhiModuleTheory.LocalCellDisjointness

set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.SiegelParabolicBlockVanishing
section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
  (m : ℕ)

theorem isBlockUpperTriangularGL_of_mem_parabolic {y : L.G (2 * m)} (hy : y ∈ L.Par m) : ∀ v, IsBlockUpperTriangularGL m (y v) := by
  induction hy using Subgroup.closure_induction with
  | mem x hx => exact fun v => hx v
  | one => exact fun v => isBlockUpperTriangularGL_one
  | mul x y _ _ hx hy => exact fun v => isBlockUpperTriangularGL_mul (hx v) (hy v)
  | inv x _ hx => exact fun v => isBlockUpperTriangularGL_inv (hx v)
end
end PhiModuleTheory.SiegelParabolicBlockVanishing

namespace Classicality
open PhiModuleTheory.SiegelParabolicBlockVanishing

theorem bruhatCellCover_holds : T.BruhatCellCover := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hok m hm g
  choose I z h hz hh e using fun v => exists_parabolic_iwahori_bruhat_decomposition (O := L.Ov v) (ϖ := L.ϖ v) (L.mem v).1 (L.fac v) (g v)
  refine ⟨I, (fun v => z v)⁻¹, inv_mem (Subgroup.subset_closure fun v => hz v), fun v => h v,
    Subgroup.subset_closure fun v => hh v, ?_⟩
  funext v; exact e v

theorem bruhatCellsDisjoint_holds (hIw : T.LocalIwahoriFactorisation) : T.BruhatCellsDisjoint := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hok m hm g c c' ⟨x, hx, k, hk, e⟩ ⟨x', hx', k', hk', e'⟩
  have hiw : ∀ y ∈ L.SemilocalIwahoriSubgroup (2 * m), ∀ v, IsIwahoriAtPlace (L.Ov v) (L.ϖ v) (y v) := fun y hy v i j =>
    ((hIw p O E ϖ L hok (2 * m)).1 y).1 hy v i j
  have h2 : x * wm L m c * k = x' * wm L m c' * k' := e.symm.trans e'
  have E0 : x'⁻¹ * x * wm L m c = wm L m c' * (k' * k⁻¹) := by
    rw [show x'⁻¹ * x * wm L m c = x'⁻¹ * (x * wm L m c * k) * k⁻¹ by group, h2]; group
  funext v
  have E1 := congrFun E0 v
  simp only [Pi.mul_apply] at E1
  exact iwahori_bruhat_cell_index_unique (L.mem v).1 (L.mem v).2 (c v) (c' v) (isBlockUpperTriangularGL_of_mem_parabolic L m (mul_mem (inv_mem hx') hx) v)
    (hiw _ (mul_mem hk' (inv_mem hk)) v) E1
end Classicality
end
end
section

open scoped Classical Matrix
set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.WeylConjugateParabolic
open Classicality Classicality.BruhatCellStatements

theorem card_compl_sub (m : ℕ) (I : Sub m) : (I.1ᶜ).card = m := by
  rw [Finset.card_compl, I.2, Fintype.card_fin]; omega

def posC (m : ℕ) (I : Sub m) : Fin m ↪o Fin (2 * m) := (I.1ᶜ).orderEmbOfFin (card_compl_sub m I)
def posR (m : ℕ) (I : Sub m) : Fin m ↪o Fin (2 * m) := I.1.orderEmbOfFin I.2

theorem perm_hi (m : ℕ) (I : Sub m) (i : Fin m) : perm m I ⟨m + i, by omega⟩ = posC m I i := by
  simp only [perm, Equiv.trans_apply]
  have h1 : (finCongr (two_mul m)) ⟨m + i, by omega⟩ = Fin.natAdd m i := rfl
  rw [h1, finSumFinEquiv_symm_apply_natAdd]
  simp [posC]

theorem perm_lo (m : ℕ) (I : Sub m) (i : Fin m) : perm m I ⟨i, by omega⟩ = posR m I i := by
  simp only [perm, Equiv.trans_apply]
  have h1 : (finCongr (two_mul m)) ⟨i, by omega⟩ = Fin.castAdd m i := rfl
  rw [h1, finSumFinEquiv_symm_apply_castAdd]
  simp [posR]

theorem complementPosition_not_mem (m : ℕ) (I : Sub m) (i : Fin m) : posC m I i ∉ I.1 := by
  exact Finset.mem_compl.1 (Finset.orderEmbOfFin_mem (I.1ᶜ) (card_compl_sub m I) i)

theorem posR_mem (m : ℕ) (I : Sub m) (i : Fin m) : posR m I i ∈ I.1 := Finset.orderEmbOfFin_mem _ _ i

theorem exists_complementPosition_eq (m : ℕ) (I : Sub m) (a : Fin (2 * m)) (ha : a ∉ I.1) : ∃ i, posC m I i = a := by
  have h : a ∈ Set.range (posC m I) := by
    unfold posC; rw [Finset.range_orderEmbOfFin]; simpa using ha
  exact h

theorem perm_mem (m : ℕ) (I : Sub m) (r : Fin (2 * m)) : perm m I r ∈ I.1 ↔ (r : ℕ) < m := by
  rcases lt_or_ge (r : ℕ) m with h | h
  · have e : r = ⟨((⟨r, h⟩ : Fin m) : ℕ), by omega⟩ := rfl
    rw [e, perm_lo]; exact ⟨fun _ => h, fun _ => posR_mem m I _⟩
  · have e : r = ⟨m + ((⟨r - m, by omega⟩ : Fin m) : ℕ), by omega⟩ := Fin.ext (by simp; omega)
    rw [e, perm_hi]; exact ⟨fun h' => absurd h' (complementPosition_not_mem m I _), fun h' => by simp at h'⟩

section pmat
variable {K : Type} [Field K] {n : ℕ} (τ : Fin n ≃ Fin n) (A : Matrix (Fin n) (Fin n) K)

theorem permMatrix_mul_row (r j : Fin n) : ((pm τ : GL (Fin n) K).val * A) r j = A (τ.symm r) j := by
  simp [pm, PEquiv.toMatrix_mul_apply]

theorem mul_permMatrix_inv_apply (i s : Fin n) : (A * ((pm τ)⁻¹ : GL (Fin n) K).val) i s = A i (τ.symm s) := by
  simp [pm, PEquiv.mul_toMatrix_apply, ← Equiv.toPEquiv_symm]

theorem pm_inv_mul_apply (r j : Fin n) : (((pm τ)⁻¹ : GL (Fin n) K).val * A) r j = A (τ r) j := by
  simp [pm, PEquiv.toMatrix_mul_apply]

theorem mul_permMatrix_apply₃ (i s : Fin n) : (A * (pm τ : GL (Fin n) K).val) i s = A i (τ s) := by
  simp [pm, PEquiv.mul_toMatrix_apply, ← Equiv.toPEquiv_symm]
end pmat

section grp
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E) (m : ℕ)

def blockUpperTriangularSubgroup : Subgroup (L.G (2 * m)) where
  carrier := {g | ∀ v (r s : Fin (2 * m)), m ≤ (r : ℕ) → (s : ℕ) < m → (g v).val r s = 0}
  mul_mem' := by
    intro a b ha hb v r s hr hs
    show ((a v) * (b v)).val r s = 0
    rw [Units.val_mul, Matrix.mul_apply]
    apply Finset.sum_eq_zero; intro t _
    rcases lt_or_ge (t : ℕ) m with ht | ht
    · rw [ha v r t hr ht, zero_mul]
    · rw [hb v t s ht hs, mul_zero]
  one_mem' := by
    intro v r s hr hs
    show ((1 : GL (Fin (2 * m)) (L.K v))).val r s = 0
    rw [Units.val_one, Matrix.one_apply_ne]; intro h; subst h; omega
  inv_mem' := by
    intro a ha v r s hr hs
    have hb : (a v).val.BlockTriangular (fun i : Fin (2 * m) => decide (m ≤ (i : ℕ))) := by
      intro i j hij
      rcases Nat.lt_or_ge (i : ℕ) m with h1 | h1 <;> rcases Nat.lt_or_ge (j : ℕ) m with h2 | h2
      · simp [Nat.not_le.mpr h1, Nat.not_le.mpr h2] at hij
      · simp [Nat.not_le.mpr h1, h2] at hij; exact absurd hij (by decide)
      · exact ha v i j h1 h2
      · simp [h1, h2] at hij
    letI := (a v).invertible
    have := Matrix.blockTriangular_inv_of_blockTriangular hb
    show ((a v)⁻¹).val r s = 0
    rw [Matrix.coe_units_inv]
    apply this; simp [hr, Nat.not_le.mpr hs]

theorem par_blk {x : L.G (2 * m)} (hx : x ∈ L.Par m) :
    ∀ v (r s : Fin (2 * m)), m ≤ (r : ℕ) → (s : ℕ) < m → (x v).val r s = 0 :=
  (Subgroup.closure_le (blockUpperTriangularSubgroup L m)).2 (by
    intro g hg v r s hr hs
    have := hg v ⟨r - m, by omega⟩ ⟨s, hs⟩
    have e1 : posB m true ⟨r - m, by omega⟩ = r := Fin.ext (by simp [posB]; omega)
    have e2 : posB m false ⟨s, hs⟩ = s := Fin.ext (by simp [posB])
    rwa [e1, e2] at this) hx

theorem mem_par (g : L.G (2 * m)) (h : ∀ v (r s : Fin (2 * m)), m ≤ (r : ℕ) → (s : ℕ) < m → (g v).val r s = 0) :
    g ∈ L.Par m :=
  Subgroup.subset_closure (fun v i j => h v _ _ (by simp [posB]) (by simp [posB]))

variable {L m}
theorem wm_mul_apply (c : Cx L m) (g : L.G (2 * m)) (v : L.V) (r j : Fin (2 * m)) :
    ((wm L m c * g) v).val r j = (g v).val (perm m (c v) r) j := by
  show ((wm L m c v) * g v).val r j = _
  rw [Units.val_mul]; unfold wm; rw [permMatrix_mul_row, Equiv.symm_symm]

theorem mul_weylElement_inv_apply (c : Cx L m) (g : L.G (2 * m)) (v : L.V) (i s : Fin (2 * m)) :
    ((g * (wm L m c)⁻¹) v).val i s = (g v).val i (perm m (c v) s) := by
  show ((g v) * (wm L m c v)⁻¹).val i s = _
  rw [Units.val_mul]; unfold wm; rw [mul_permMatrix_inv_apply, Equiv.symm_symm]

theorem wm_inv_mul_apply (c : Cx L m) (g : L.G (2 * m)) (v : L.V) (r j : Fin (2 * m)) :
    (((wm L m c)⁻¹ * g) v).val r j = (g v).val ((perm m (c v)).symm r) j := by
  show ((wm L m c v)⁻¹ * g v).val r j = _
  rw [Units.val_mul]; unfold wm; rw [pm_inv_mul_apply]

theorem mul_weylElement_apply (c : Cx L m) (g : L.G (2 * m)) (v : L.V) (i s : Fin (2 * m)) :
    ((g * wm L m c) v).val i s = (g v).val i ((perm m (c v)).symm s) := by
  show ((g v) * (wm L m c v)).val i s = _
  rw [Units.val_mul]; unfold wm; rw [mul_permMatrix_apply₃]

theorem weylElement_conj_apply (c : Cx L m) (g : L.G (2 * m)) (v : L.V) (r s : Fin (2 * m)) :
    ((wm L m c * g * (wm L m c)⁻¹) v).val r s = (g v).val (perm m (c v) r) (perm m (c v) s) := by
  rw [mul_weylElement_inv_apply, wm_mul_apply]

theorem weylElement_conj_mem_parabolic (c : Cx L m) (g : L.G (2 * m))
    (h : ∀ v (a b : Fin (2 * m)), a ∉ (c v).1 → b ∈ (c v).1 → (g v).val a b = 0) :
    wm L m c * g * (wm L m c)⁻¹ ∈ L.Par m := by
  apply mem_par; intro v r s hr hs
  rw [weylElement_conj_apply]; apply h v
  · rw [perm_mem]; omega
  · rw [perm_mem]; exact hs
end grp

end PhiModuleTheory.WeylConjugateParabolic
end
end
section

open scoped Classical Matrix
set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.CellClosureRowRank
open Classicality Classicality.BruhatCellStatements PhiModuleTheory.WeylConjugateParabolic PhiModuleTheory.ValuationTriangularUnits PhiModuleTheory.TailCardinalitySplitting

theorem sum_split {M : Type} [AddCommMonoid M] (m : ℕ) (f : Fin (2 * m) → M) :
    ∑ s, f s = ∑ i : Fin m, f ⟨i, by omega⟩ + ∑ i : Fin m, f ⟨m + i, by omega⟩ := by
  rw [← (finCongr (two_mul m)).symm.sum_comp, Fin.sum_univ_add]; rfl

theorem card_filter_le_complementPosition (m : ℕ) (I : Sub m) (x : ℕ) :
    (Finset.univ.filter (fun i : Fin m => x ≤ (posC m I i : ℕ))).card = tailCard I.1ᶜ x := by
  unfold tailCard
  have e : I.1ᶜ = Finset.univ.image (posC m I) := (Finset.image_orderEmbOfFin_univ _ _).symm
  rw [e, Finset.filter_image, Finset.card_image_of_injective _ (posC m I).injective]

theorem rank_step {K : Type} [Field K] (O : ValuationSubring K) (ϖ : Kˣ) (hϖ : (ϖ : K) ∈ O)
    (hϖ' : ((ϖ⁻¹ : Kˣ) : K) ∉ O) (m : ℕ) (I I' : Sub m) (z k : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (X Y : Matrix (Fin m) (Fin m) K) (hXY : X * Y = 1) (hz : ∀ a b, b < a → z a b = 0)
    (hk1 : ∀ a b, k a b ∈ O) (hk2 : ∀ a b, b < a → k a b * ((ϖ⁻¹ : Kˣ) : K) ∈ O)
    (hku : ∀ a, IsUnit (⟨k a a, hk1 a a⟩ : O))
    (hrel : ∀ i j, z (posC m I i) j = ∑ i', X i i' * k (posC m I' i') j) (x : ℕ) : tailCard I.1ᶜ x ≤ tailCard I'.1ᶜ x := by
  set Km : Matrix (Fin m) (Fin m) K := Matrix.of fun i i' => k (posC m I' i) (posC m I' i') with hKm
  obtain ⟨D, -, hKD, -⟩ := inv_int O ϖ hϖ hϖ' Km (fun i j => hk1 _ _)
    (fun i j hij => hk2 _ _ ((posC m I').strictMono hij)) (fun i => hku _)
  set A : Matrix (Fin m) (Fin m) K := Matrix.of fun i i' => z (posC m I i) (posC m I' i') with hAd
  have hA : A = X * Km := by ext i i'; simp [A, Km, Matrix.mul_apply, hrel]
  have hAB : A * (D * Y) = 1 := by
    rw [hA, Matrix.mul_assoc, ← Matrix.mul_assoc Km, hKD, Matrix.one_mul, hXY]
  rw [← card_filter_le_complementPosition, ← card_filter_le_complementPosition]
  apply card_le_of_mul _ _ A (D * Y)
  intro r hr r' hr'
  have h1 := congrFun (congrFun hAB r) r'
  rw [Matrix.mul_apply, Matrix.one_apply] at h1
  refine Eq.trans ?_ (h1.trans (by by_cases h : r = r' <;> simp [h]))
  apply Finset.sum_subset (Finset.subset_univ _)
  intro s _ hs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hr hs
  rw [show A r s = 0 from hz _ _ (by rw [Fin.lt_def]; omega), zero_mul]

section rows
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E} {m : ℕ}

theorem exists_lowerRows_eq_of_mem_cell {G : L.G (2 * m)} {c : Cx L m} (h : InC L m G c) (v : L.V) :
    ∃ k ∈ L.SemilocalIwahoriSubgroup (2 * m), ∃ X Y : Matrix (Fin m) (Fin m) (L.K v), X * Y = 1 ∧
      ∀ (i : Fin m) (j : Fin (2 * m)), (G v).val ⟨m + i, by omega⟩ j = ∑ i', X i i' * (k v).val (posC m (c v) i') j := by
  obtain ⟨x, hx, k, hk, rfl⟩ := h
  refine ⟨k, hk, Matrix.of fun i i' => (x v).val ⟨m + i, by omega⟩ ⟨m + i', by omega⟩,
    Matrix.of fun i i' => ((x v)⁻¹).val ⟨m + i, by omega⟩ ⟨m + i', by omega⟩, ?_, ?_⟩
  · ext i i'
    have h1 := congrArg (fun g : GL (Fin (2 * m)) (L.K v) => g.val (⟨m + i, by omega⟩ : Fin (2 * m)) ⟨m + i', by omega⟩)
      (mul_inv_cancel (x v))
    simp only [Units.val_mul, Units.val_one, Matrix.mul_apply] at h1
    rw [sum_split, Finset.sum_eq_zero (fun s _ => by rw [par_blk L m hx v _ _ (by simp) (by simp), zero_mul]),
      zero_add] at h1
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [h1, Matrix.one_apply, Matrix.one_apply]
    simp [Fin.ext_iff]
  · intro i j
    simp only [Matrix.of_apply]
    rw [mul_assoc]
    show ((x v) * (wm L m c * k) v).val _ j = _
    rw [Units.val_mul, Matrix.mul_apply, sum_split,
      Finset.sum_eq_zero (fun s _ => by rw [par_blk L m hx v _ _ (by simp) (by simp), zero_mul]), zero_add]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [wm_mul_apply, perm_hi]
end rows

end PhiModuleTheory.CellClosureRowRank
end
end
section

open scoped Classical Matrix
set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.IwahoriMembershipCriterion
open Classicality Classicality.BruhatCellStatements PhiModuleTheory.WeylConjugateParabolic PhiModuleTheory.ValuationTriangularUnits PhiModuleTheory.TailCardinalitySplitting PhiModuleTheory.CellClosureRowRank

section iw
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E} {N : ℕ}

def IwahoriCriterion (L : LocalDataAtPrime p O E) (N : ℕ) : Prop := ∀ g, g ∈ L.SemilocalIwahoriSubgroup N ↔ ∀ v i j, (g v).val i j ∈ L.Ov v ∧ (g v)⁻¹.val i j ∈ L.Ov v ∧
    (j < i → (g v).val i j * ((L.ϖ v)⁻¹ : (L.K v)ˣ) ∈ L.Ov v)

theorem iwahori_entries_at_place (hIw : IwahoriCriterion L N) {k : L.G N} (hk : k ∈ L.SemilocalIwahoriSubgroup N) (v : L.V) :
    (∀ a b, (k v).val a b ∈ L.Ov v) ∧ (∀ a b, b < a → (k v).val a b * ((L.ϖ v)⁻¹ : (L.K v)ˣ) ∈ L.Ov v) ∧
      (∀ a b, ((k v)⁻¹).val a b ∈ L.Ov v) ∧ ∀ a (h : (k v).val a a ∈ L.Ov v), IsUnit (⟨_, h⟩ : L.Ov v) := by
  have h1 := (hIw k).1 hk v
  have h2 := (hIw k⁻¹).1 (inv_mem hk) v
  refine ⟨fun a b => (h1 a b).1, fun a b hab => (h1 a b).2.2 hab, fun a b => (h1 a b).2.1, fun a h => ?_⟩
  exact diag_unit (L.Ov v) (L.ϖ v) (L.mem v).1 (L.mem v).2 (k v).val ((k v)⁻¹).val (Units.mul_inv _)
    (fun a b => (h1 a b).1) (fun a b => (h2 a b).1) (fun a b hab => (h1 a b).2.2 hab) (fun a b hab => (h2 a b).2.2 hab) a

theorem tor_val (a : L.V → Fin N → ℤ) (v : L.V) :
    ((L.tor a) v).val = Matrix.diagonal fun i => ((L.ϖ v ^ a v i : (L.K v)ˣ) : L.K v) := rfl

theorem tor_inv_val (a : L.V → Fin N → ℤ) (v : L.V) :
    (((L.tor a)⁻¹) v).val = Matrix.diagonal fun i => ((L.ϖ v ^ (-a v i) : (L.K v)ˣ) : L.K v) := rfl

theorem conj_tor (a : L.V → Fin N → ℤ) (g : L.G N) (v : L.V) (i j : Fin N) :
    (((L.tor a)⁻¹ * g * L.tor a) v).val i j =
      ((L.ϖ v ^ (-a v i) : (L.K v)ˣ) : L.K v) * (g v).val i j * ((L.ϖ v ^ a v j : (L.K v)ˣ) : L.K v) := by
  show ((((L.tor a)⁻¹) v) * g v * (L.tor a) v).val i j = _
  rw [Units.val_mul, Units.val_mul, tor_val, tor_inv_val, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem conj_tor' (a : L.V → Fin N → ℤ) (g : L.G N) (v : L.V) (i j : Fin N) :
    ((L.tor a * g * (L.tor a)⁻¹) v).val i j =
      ((L.ϖ v ^ a v i : (L.K v)ˣ) : L.K v) * (g v).val i j * ((L.ϖ v ^ (-a v j) : (L.K v)ˣ) : L.K v) := by
  show (((L.tor a) v) * g v * ((L.tor a)⁻¹) v).val i j = _
  rw [Units.val_mul, Units.val_mul, tor_val, tor_inv_val, Matrix.mul_diagonal, Matrix.diagonal_mul]
end iw

section dg
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E} {m : ℕ}

theorem wm_conj_tor_mem_Par (c : Cx L m) (a : L.V → Fin (2 * m) → ℤ) : wm L m c * L.tor a * (wm L m c)⁻¹ ∈ L.Par m := by
  apply weylElement_conj_mem_parabolic; intro v x y hx hy
  have hxy : x ≠ y := fun e => hx (e ▸ hy)
  rw [tor_val, Matrix.diagonal_apply_ne _ hxy]
end dg

end PhiModuleTheory.IwahoriMembershipCriterion
end
end
section

open scoped Classical Matrix
set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.CellDownwardStability
open Classicality Classicality.BruhatCellStatements PhiModuleTheory.WeylConjugateParabolic PhiModuleTheory.ValuationTriangularUnits PhiModuleTheory.TailCardinalitySplitting PhiModuleTheory.CellClosureRowRank PhiModuleTheory.IwahoriMembershipCriterion

theorem cellPositionSumDecreases_of_localIwahori (hLI : T.LocalIwahoriFactorisation) : T.CellPositionSumDecreasesOrStays := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO m hm g c c' t ht hg hgt
  obtain ⟨hIw, hTp, hDl, ⟨Kp, Km, hF, hKp⟩, -⟩ := hLI p O E ϖ L hO (2 * m)
  obtain ⟨k1, hk1, t0, ht0, k2, hk2, rfl⟩ := (hDl t).1 ht
  obtain ⟨a, ha, rfl⟩ := (hTp t0).1 ht0
  obtain ⟨x, hx, k, hk, rfl⟩ := hg
  obtain ⟨u, hu, y, hy, hky⟩ := hF.fac (k * k1) (mul_mem hk hk1)
  have hy' : (L.tor a)⁻¹ * y * L.tor a ∈ L.SemilocalIwahoriSubgroup (2 * m) := hF.lm (hF.cm _ ht0 y hy)
  have hW : InC L m (wm L m c * ((L.tor a)⁻¹ * u * L.tor a)) c' := by
    obtain ⟨x', hx', k', hk', he⟩ := hgt
    refine ⟨(wm L m c * L.tor a * (wm L m c)⁻¹)⁻¹ * x⁻¹ * x',
      mul_mem (mul_mem (inv_mem (wm_conj_tor_mem_Par c a)) (inv_mem hx)) hx',
      k' * k2⁻¹ * ((L.tor a)⁻¹ * y * L.tor a)⁻¹, mul_mem (mul_mem hk' (inv_mem hk2)) (inv_mem hy'), ?_⟩
    have hx'e : x' = x * wm L m c * (k * k1) * L.tor a * k2 * k'⁻¹ * (wm L m c')⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq, ← he]; group
    rw [hky] at hx'e; subst hx'e; group
  have hU : ∀ v (i j : Fin (2 * m)), j < i → (((L.tor a)⁻¹ * u * L.tor a) v).val i j = 0 := by
    intro v i j hij; rw [conj_tor, (((hKp u).1 hu).2 v i j).1 hij, mul_zero, zero_mul]
  have hv : ∀ v, c' v = c v ∨ ∑ i ∈ (c' v).1, (i : ℕ) < ∑ i ∈ (c v).1, (i : ℕ) := by
    intro v
    obtain ⟨k'', hk'', X, Y, hXY, hrel⟩ := exists_lowerRows_eq_of_mem_cell hW v
    obtain ⟨h1, h2, -, h4⟩ := iwahori_entries_at_place hIw hk'' v
    have hcmp := rank_step (L.Ov v) (L.ϖ v) (L.mem v).1 (L.mem v).2 m (c v) (c' v) _ (k'' v).val X Y hXY (hU v)
      h1 h2 (fun a => h4 a _) (by intro i j; rw [← hrel i j, wm_mul_apply, perm_hi])
    have hc2 : ∀ x0, tailCard (c' v).1 x0 ≤ tailCard (c v).1 x0 := by
      intro x0; have e1 := tailCard_compl_add (c v).1 x0; have e2 := tailCard_compl_add (c' v).1 x0; have := hcmp x0; omega
    rcases eq_or_sum_lt_of_tailCard_le (c v).1 (c' v).1 ((c v).2.trans (c' v).2.symm) hc2 with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr h
  by_cases hall : ∀ v, c' v = c v
  · exact Or.inl (funext hall)
  · right; push Not at hall; obtain ⟨v0, hv0⟩ := hall
    unfold key
    refine Finset.sum_lt_sum (fun v _ => ?_) ⟨v0, Finset.mem_univ _, (hv v0).resolve_left hv0⟩
    rcases hv v with h | h
    · rw [h]
    · exact h.le

end PhiModuleTheory.CellDownwardStability
end
end
section

open scoped Classical Matrix
set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.CorrectionMatrix
open Classicality Classicality.BruhatCellStatements PhiModuleTheory.WeylConjugateParabolic PhiModuleTheory.ValuationTriangularUnits

theorem exists_correction_matrix {K : Type} [Field K] (O : ValuationSubring K) (ϖ : Kˣ) (hϖ : (ϖ : K) ∈ O)
    (hϖ' : ((ϖ⁻¹ : Kˣ) : K) ∉ O) (m : ℕ) (I : Sub m) (z k : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (X : Matrix (Fin m) (Fin m) K) (hz : ∀ a b, b < a → z a b = 0) (hz1 : ∀ a, z a a = 1)
    (hk1 : ∀ a b, k a b ∈ O) (hk2 : ∀ a b, b < a → k a b * ((ϖ⁻¹ : Kˣ) : K) ∈ O)
    (hku : ∀ a, IsUnit (⟨k a a, hk1 a a⟩ : O))
    (hrel : ∀ i j, z (posC m I i) j = ∑ i', X i i' * k (posC m I i') j) :
    ∃ N : Matrix (Fin (2 * m)) (Fin (2 * m)) K, (∀ a b, N a b ∈ O) ∧ (∀ a b, b < a → N a b = 0) ∧
      (∀ a b, a ∈ I.1 → N a b = 0) ∧ (∀ a b, b ∉ I.1 → N a b = 0) ∧
      ∀ a b, a ∉ I.1 → b ∈ I.1 → ∑ c, z a c * N c b = z a b := by
  set Zm : Matrix (Fin m) (Fin m) K := Matrix.of fun i i' => z (posC m I i) (posC m I i') with hZm
  have hZt : Zm.BlockTriangular id := fun i i' h => hz _ _ ((posC m I).strictMono h)
  have hZu : IsUnit Zm.det := by
    rw [Matrix.det_of_upperTriangular hZt]; simp [Zm, hz1]
  set Zi := Zm⁻¹ with hZi
  have hZZi : Zm * Zi = 1 := Matrix.mul_nonsing_inv _ hZu
  have hZiZ : Zi * Zm = 1 := Matrix.nonsing_inv_mul _ hZu
  have hZit : Zi.BlockTriangular id := by
    letI := Matrix.invertibleOfIsUnitDet Zm hZu
    exact Matrix.blockTriangular_inv_of_blockTriangular hZt
  set W : Matrix (Fin m) (Fin (2 * m)) K := Matrix.of fun i b => z (posC m I i) b with hW
  set Nt := Zi * W with hNt
  set Km : Matrix (Fin m) (Fin m) K := Matrix.of fun i i' => k (posC m I i) (posC m I i') with hKm
  obtain ⟨D, hD, hKD, hDK⟩ := inv_int O ϖ hϖ hϖ' Km (fun i j => hk1 _ _)
    (fun i j hij => hk2 _ _ ((posC m I).strictMono hij)) (fun i => hku _)
  set Kr : Matrix (Fin m) (Fin (2 * m)) K := Matrix.of fun i b => k (posC m I i) b with hKr
  have hWX : W = X * Kr := by ext i b; simp [W, Kr, Matrix.mul_apply, hrel]
  have hZX : Zm = X * Km := by ext i i'; simp [Zm, Km, Matrix.mul_apply, hrel]
  have hZiX : Zi * X = D := by
    calc Zi * X = Zi * X * (Km * D) := by rw [hKD, Matrix.mul_one]
      _ = (Zi * (X * Km)) * D := by simp only [Matrix.mul_assoc]
      _ = D := by rw [← hZX, hZiZ, Matrix.one_mul]
  have hNtD : Nt = D * Kr := by rw [hNt, hWX, ← Matrix.mul_assoc, hZiX]
  have hNtO : ∀ i b, Nt i b ∈ O := by
    intro i b; rw [hNtD, Matrix.mul_apply]
    exact O.toSubring.sum_mem fun i' _ => O.toSubring.mul_mem (hD _ _) (hk1 _ _)
  have hNtU : ∀ i b, b < posC m I i → Nt i b = 0 := by
    intro i b hb
    rw [hNt, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun i' _ => ?_
    rcases lt_or_ge i' i with h | h
    · rw [hZit h, zero_mul]
    · have : z (posC m I i') b = 0 := hz _ _ (lt_of_lt_of_le hb ((posC m I).monotone h))
      simp [W, this]
  set NN : Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
    fun a b => ∑ i, if posC m I i = a ∧ b ∈ I.1 then Nt i b else 0 with hNN
  have hNe : ∀ i b, NN (posC m I i) b = if b ∈ I.1 then Nt i b else 0 := by
    intro i b
    show (∑ i'', if posC m I i'' = posC m I i ∧ b ∈ I.1 then Nt i'' b else 0) = _
    rw [Finset.sum_eq_single i]
    · simp
    · intro i'' _ h; rw [if_neg]; exact fun h' => h ((posC m I).injective h'.1)
    · simp
  have hN0 : ∀ a b, a ∈ I.1 → NN a b = 0 := fun a b ha =>
    Finset.sum_eq_zero fun i _ => if_neg (fun h : posC m I i = a ∧ b ∈ I.1 => complementPosition_not_mem m I i (by rw [h.1]; exact ha))
  refine ⟨NN, ?_, ?_, hN0, ?_, ?_⟩
  · intro a b
    by_cases ha : a ∈ I.1
    · rw [hN0 a b ha]; exact O.zero_mem
    · obtain ⟨i, rfl⟩ := exists_complementPosition_eq m I a ha
      rw [hNe]; split_ifs
      · exact hNtO i b
      · exact O.zero_mem
  · intro a b hba
    by_cases ha : a ∈ I.1
    · exact hN0 a b ha
    · obtain ⟨i, rfl⟩ := exists_complementPosition_eq m I a ha
      rw [hNe]; split_ifs
      · exact hNtU i b hba
      · rfl
  · intro a b hb
    exact Finset.sum_eq_zero fun i _ => if_neg (fun h : posC m I i = a ∧ b ∈ I.1 => hb h.2)
  · intro a b ha hb
    obtain ⟨i, rfl⟩ := exists_complementPosition_eq m I a ha
    have h1 : ∀ c, NN c b = ∑ i', if posC m I i' = c then Nt i' b else 0 :=
      fun c => Finset.sum_congr rfl fun i' _ => by simp [hb]
    simp_rw [h1, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have h2 := congrFun (congrFun (show Zm * Nt = W by rw [hNt, ← Matrix.mul_assoc, hZZi, Matrix.one_mul]) i) b
    rw [Matrix.mul_apply] at h2
    simpa [Zm, W] using h2

end PhiModuleTheory.CorrectionMatrix
end
end
section

open scoped Classical Matrix
set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.TorusConjugateIwahori
open Classicality Classicality.BruhatCellStatements PhiModuleTheory.WeylConjugateParabolic PhiModuleTheory.IwahoriMembershipCriterion

section tc
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E} {N : ℕ}

theorem power_mem_aux (v : L.V) (n : ℤ) (hn : 0 ≤ n) : ((L.ϖ v ^ n : (L.K v)ˣ) : L.K v) ∈ L.Ov v := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  rw [zpow_natCast, Units.val_pow_eq_pow_val]
  exact pow_mem (L.mem v).1 k

theorem tconj_int (a : L.V → Fin N → ℤ) (ha : ∀ v, Antitone (a v)) (v : L.V) (i j : Fin N) (hij : i ≤ j)
    (x : L.K v) (hx : x ∈ L.Ov v) :
    ((L.ϖ v ^ a v i : (L.K v)ˣ) : L.K v) * x * ((L.ϖ v ^ (-a v j) : (L.K v)ˣ) : L.K v) ∈ L.Ov v := by
  have e : ((L.ϖ v ^ a v i : (L.K v)ˣ) : L.K v) * x * ((L.ϖ v ^ (-a v j) : (L.K v)ˣ) : L.K v) =
      x * ((L.ϖ v ^ (a v i - a v j) : (L.K v)ˣ) : L.K v) := by
    rw [sub_eq_add_neg, zpow_add, Units.val_mul]; ring
  rw [e]; exact mul_mem hx (power_mem_aux v _ (by have := ha v hij; omega))

theorem tor_conj_mem_iwahori (hIw : IwahoriCriterion L N) (a : L.V → Fin N → ℤ) (ha : ∀ v, Antitone (a v)) (g : L.G N)
    (hg1 : ∀ v i j, (g v).val i j ∈ L.Ov v) (hg2 : ∀ v i j, ((g v)⁻¹).val i j ∈ L.Ov v)
    (hg3 : ∀ v i j, j < i → (g v).val i j = 0) (hg4 : ∀ v i j, j < i → ((g v)⁻¹).val i j = 0) :
    L.tor a * g * (L.tor a)⁻¹ ∈ L.SemilocalIwahoriSubgroup N := by
  have e : (L.tor a * g * (L.tor a)⁻¹)⁻¹ = L.tor a * g⁻¹ * (L.tor a)⁻¹ := by group
  refine (hIw _).2 fun v i j => ⟨?_, ?_, ?_⟩
  · rw [conj_tor']
    rcases le_or_gt i j with h | h
    · exact tconj_int a ha v i j h _ (hg1 v i j)
    · rw [hg3 v i j h, mul_zero, zero_mul]; exact (L.Ov v).zero_mem
  · show (((L.tor a * g * (L.tor a)⁻¹)⁻¹) v).val i j ∈ _
    rw [e, conj_tor']
    rcases le_or_gt i j with h | h
    · exact tconj_int a ha v i j h _ (hg2 v i j)
    · show _ * (((g v)⁻¹).val i j) * _ ∈ _
      rw [hg4 v i j h, mul_zero, zero_mul]; exact (L.Ov v).zero_mem
  · intro h
    rw [conj_tor', hg3 v i j h, mul_zero, zero_mul, zero_mul]; exact (L.Ov v).zero_mem
end tc

end PhiModuleTheory.TorusConjugateIwahori
end
end
section

open scoped Classical Matrix
set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.CellStability
open Classicality Classicality.BruhatCellStatements PhiModuleTheory.WeylConjugateParabolic PhiModuleTheory.CellClosureRowRank PhiModuleTheory.IwahoriMembershipCriterion PhiModuleTheory.CorrectionMatrix PhiModuleTheory.TorusConjugateIwahori

theorem cell_stable_of_localIwahori (hLI : T.LocalIwahoriFactorisation) : T.CellStabilityCriterion := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO m hm c a ha k hk hc
  obtain ⟨hIw, hTp, hDl, ⟨Kp, Km, hF, hKp⟩, -⟩ := hLI p O E ϖ L hO (2 * m)
  have ht0 : L.tor a ∈ L.Tp (2 * m) := (hTp _).2 ⟨a, ha, rfl⟩
  obtain ⟨u, hu, y, hy, rfl⟩ := hF.fac k hk
  have huI : u ∈ L.SemilocalIwahoriSubgroup (2 * m) := hF.lp hu
  have hy' : (L.tor a)⁻¹ * y * L.tor a ∈ L.SemilocalIwahoriSubgroup (2 * m) := hF.lm (hF.cm _ ht0 y hy)
  have hW : InC L m (wm L m c * ((L.tor a)⁻¹ * u * L.tor a)) c := by
    obtain ⟨x', hx', k', hk', he⟩ := hc
    refine ⟨(wm L m c * L.tor a * (wm L m c)⁻¹)⁻¹ * x', mul_mem (inv_mem (wm_conj_tor_mem_Par c a)) hx',
      k' * ((L.tor a)⁻¹ * y * L.tor a)⁻¹, mul_mem hk' (inv_mem hy'), ?_⟩
    have hx'e : x' = wm L m c * (u * y * L.tor a) * k'⁻¹ * (wm L m c)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq, ← he]
    subst hx'e; group
  have hZu : ∀ v (i j : Fin (2 * m)), j < i → (((L.tor a)⁻¹ * u * L.tor a) v).val i j = 0 := by
    intro v i j hij; rw [conj_tor, (((hKp u).1 hu).2 v i j).1 hij, mul_zero, zero_mul]
  have hZ1 : ∀ v (i : Fin (2 * m)), (((L.tor a)⁻¹ * u * L.tor a) v).val i i = 1 := by
    intro v i
    rw [conj_tor, (((hKp u).1 hu).2 v i i).2, mul_one, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
      Units.val_one]
  set Z := (L.tor a)⁻¹ * u * L.tor a with hZ
  have hN : ∀ v, ∃ N : Matrix (Fin (2 * m)) (Fin (2 * m)) (L.K v), (∀ r s, N r s ∈ L.Ov v) ∧
      (∀ r s, s < r → N r s = 0) ∧ (∀ r s, r ∈ (c v).1 → N r s = 0) ∧ (∀ r s, s ∉ (c v).1 → N r s = 0) ∧
      ∀ r s, r ∉ (c v).1 → s ∈ (c v).1 → ∑ x, (Z v).val r x * N x s = (Z v).val r s := by
    intro v
    obtain ⟨k'', hk'', X, Y, hXY, hrel⟩ := exists_lowerRows_eq_of_mem_cell hW v
    obtain ⟨h1, h2, -, h4⟩ := iwahori_entries_at_place hIw hk'' v
    exact exists_correction_matrix (L.Ov v) (L.ϖ v) (L.mem v).1 (L.mem v).2 m (c v) (Z v).val (k'' v).val X (hZu v) (hZ1 v) h1 h2
      (fun r => h4 r _) (by intro i j; rw [← hrel i j, wm_mul_apply, perm_hi])
  choose N hNO hNU hNl hNr hNk using hN
  have hNN : ∀ v, N v * N v = 0 := by
    intro v; ext i j; rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x ∈ (c v).1
    · rw [hNl v x j hx, mul_zero]
    · rw [hNr v i x hx, zero_mul]
  let n' : L.G (2 * m) := fun v => ⟨1 + N v, 1 - N v,
    by rw [add_mul, one_mul, mul_sub, mul_one, hNN v, sub_zero, sub_add_cancel],
    by rw [sub_mul, one_mul, mul_add, mul_one, hNN v, add_zero, add_sub_cancel_right]⟩
  have hn1 : ∀ v, (n' v).val = 1 + N v := fun v => rfl
  have hn2 : ∀ v, ((n' v)⁻¹).val = 1 - N v := fun v => rfl
  have hNd : ∀ v (i : Fin (2 * m)), N v i i = 0 := by
    intro v i; by_cases hi : i ∈ (c v).1
    · exact hNl v i i hi
    · exact hNr v i i hi
  have hn'I : n' ∈ L.SemilocalIwahoriSubgroup (2 * m) := by
    refine (hIw _).2 fun v i j => ⟨?_, ?_, ?_⟩
    · rw [hn1, Matrix.add_apply]; exact add_mem (by rw [Matrix.one_apply]; split_ifs <;> simp) (hNO v i j)
    · rw [hn2, Matrix.sub_apply]; exact sub_mem (by rw [Matrix.one_apply]; split_ifs <;> simp) (hNO v i j)
    · intro h; rw [hn1, Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt h), hNU v i j h, add_zero, zero_mul]
      exact (L.Ov v).zero_mem
  have hnn : L.tor a * n' * (L.tor a)⁻¹ ∈ L.SemilocalIwahoriSubgroup (2 * m) := by
    refine tor_conj_mem_iwahori hIw a ha n' (fun v i j => ?_) (fun v i j => ?_) (fun v i j h => ?_) (fun v i j h => ?_)
    · rw [hn1, Matrix.add_apply]; exact add_mem (by rw [Matrix.one_apply]; split_ifs <;> simp) (hNO v i j)
    · rw [hn2, Matrix.sub_apply]; exact sub_mem (by rw [Matrix.one_apply]; split_ifs <;> simp) (hNO v i j)
    · rw [hn1, Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt h), hNU v i j h, add_zero]
    · rw [hn2, Matrix.sub_apply, Matrix.one_apply_ne (ne_of_gt h), hNU v i j h, sub_zero]
  set κ := u * (L.tor a * n' * (L.tor a)⁻¹)⁻¹ with hκ
  have hκI : κ ∈ L.SemilocalIwahoriSubgroup (2 * m) := mul_mem huI (inv_mem hnn)
  have hκe : κ = L.tor a * (Z * n'⁻¹) * (L.tor a)⁻¹ := by rw [hκ, hZ]; group
  have hpar : wm L m c * κ * (wm L m c)⁻¹ ∈ L.Par m := by
    apply weylElement_conj_mem_parabolic; intro v r s hr hs
    rw [hκe, conj_tor']
    have e : ((Z * n'⁻¹) v).val = (Z v).val * (1 - N v) := rfl
    rw [e, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply, hNk v r s hr hs, sub_self,
      mul_zero, zero_mul]
  refine ⟨⟨_, hpar⟩, ?_, ?_⟩
  · show cj L m c ⟨_, hpar⟩ ∈ L.SemilocalIwahoriSubgroup (2 * m)
    have e : cj L m c ⟨_, hpar⟩ = κ := by
      simp only [cj, MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply]
      group
    rw [e]; exact hκI
  · have e : cj L m c ⟨_, hpar⟩ = κ := by
      simp only [cj, MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply]
      group
    rw [e]
    have e2 : (κ * L.tor a)⁻¹ * (u * y * L.tor a) = n' * ((L.tor a)⁻¹ * y * L.tor a) := by rw [hκ]; group
    rw [e2]; exact mul_mem hn'I hy'

end PhiModuleTheory.CellStability
end
end
section

namespace Classicality

theorem cellPositionSumDecreasesOrStays_holds (hLI : T.LocalIwahoriFactorisation) : T.CellPositionSumDecreasesOrStays := PhiModuleTheory.CellDownwardStability.cellPositionSumDecreases_of_localIwahori hLI

theorem cellStabilityCriterion_holds (hLI : T.LocalIwahoriFactorisation) : T.CellStabilityCriterion := PhiModuleTheory.CellStability.cell_stable_of_localIwahori hLI

end Classicality
end
section

open ChangeOfWeight Classicality Classicality.BruhatCellStatements
open scoped Classical Matrix

noncomputable section
namespace PhiModuleTheory
namespace ParabolicBlockPattern
section val
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)

theorem zpow_mem (v : L.V) (n : ℤ) (hn : 0 ≤ n) : ((L.ϖ v ^ n : (L.K v)ˣ) : L.K v) ∈ L.Ov v := by
  lift n to ℕ using hn
  rw [zpow_natCast, Units.val_pow_eq_pow_val]; exact pow_mem (L.mem v).1 n

theorem mem_mono (v : L.V) (x : L.K v) (e e' : ℤ) (he : e ≤ e') (h : x * ((L.ϖ v ^ e : (L.K v)ˣ) : L.K v) ∈ L.Ov v) :
    x * ((L.ϖ v ^ e' : (L.K v)ˣ) : L.K v) ∈ L.Ov v := by
  have := mul_mem h (zpow_mem L v (e' - e) (by omega))
  rwa [mul_assoc, ← Units.val_mul, ← zpow_add, add_sub_cancel] at this

theorem zero_of_div (v : L.V) (x : L.K v) (h : ∀ N : ℕ, x * ((L.ϖ v ^ (-(N : ℤ)) : (L.K v)ˣ) : L.K v) ∈ L.Ov v) : x = 0 := by
  by_contra hx
  obtain ⟨k, u, hu, hu', he⟩ := L.fac v (Units.mk0 x hx)
  have hx' : x = ((L.ϖ v ^ k * u : (L.K v)ˣ) : L.K v) := by rw [← he]; rfl
  have h1 := mem_mono L v x _ (-1 - k) (by omega) (h (k.toNat + 1))
  rw [hx', ← Units.val_mul] at h1
  apply (L.mem v).2
  have h2 := mul_mem h1 hu'
  rw [← Units.val_mul] at h2
  have e : L.ϖ v ^ k * u * L.ϖ v ^ (-1 - k) * u⁻¹ = (L.ϖ v)⁻¹ := by
    rw [mul_assoc (L.ϖ v ^ k * u), mul_mul_mul_comm, mul_inv_cancel, mul_one, ← zpow_add,
      show k + (-1 - k) = -1 by ring, zpow_neg_one]
  rwa [e] at h2
end val

section perm
theorem permMatrix_inv_conj_apply {K : Type} [Field K] {n : ℕ} (τ : Fin n ≃ Fin n) (g : GL (Fin n) K) (a b : Fin n) :
    ((pm τ)⁻¹ * g * pm τ).val a b = g.val (τ a) (τ b) := by
  simp only [Units.val_mul]
  have h1 : ((pm τ)⁻¹ : GL (Fin n) K).val = τ.toPEquiv.toMatrix := rfl
  have h2 : ((pm τ) : GL (Fin n) K).val = τ.symm.toPEquiv.toMatrix := rfl
  rw [h1, h2]
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  simp

theorem permMatrix_conj_apply₂ {K : Type} [Field K] {n : ℕ} (τ : Fin n ≃ Fin n) (g : GL (Fin n) K) (a b : Fin n) :
    (pm τ * g * (pm τ)⁻¹).val a b = g.val (τ.symm a) (τ.symm b) := by
  simp only [Units.val_mul]
  have h1 : ((pm τ)⁻¹ : GL (Fin n) K).val = τ.toPEquiv.toMatrix := rfl
  have h2 : ((pm τ) : GL (Fin n) K).val = τ.symm.toPEquiv.toMatrix := rfl
  rw [h1, h2]
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  simp
end perm

section pat
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)

def blockTriangularSubgroup (N : ℕ) (β : L.V → Fin N → Bool) : Subgroup (L.G N) where
  carrier := {g | ∀ v, (g v).val.BlockTriangular (β v)}
  mul_mem' := fun {a b} ha hb v => by
    show ((a v) * (b v)).val.BlockTriangular _
    rw [Units.val_mul]; exact (ha v).mul (hb v)
  one_mem' := fun v => by
    show ((1 : GL (Fin N) (L.K v))).val.BlockTriangular _
    rw [Units.val_one]; exact Matrix.blockTriangular_one
  inv_mem' := fun {g} hg v => by
    show ((g v)⁻¹).val.BlockTriangular _
    let _ : Invertible (g v).val := Units.invertible _
    rw [Matrix.coe_units_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular (hg v)

theorem mem_blockTriangularSubgroup {N : ℕ} (β : L.V → Fin N → Bool) (g : L.G N) :
    g ∈ blockTriangularSubgroup L N β ↔ ∀ v i j, β v i = true → β v j = false → (g v).val i j = 0 := by
  constructor
  · intro h v i j hi hj; exact h v (by rw [hi, hj]; decide)
  · intro h v i j hij
    have : β v j = false ∧ β v i = true := by
      revert hij; cases β v j <;> cases β v i <;> decide
    exact h v i j this.2 this.1

def isSecondBlock₂ (m : ℕ) (i : Fin (2 * m)) : Bool := decide (m ≤ (i : ℕ))

theorem par_iff (m : ℕ) (x : L.G (2 * m)) : x ∈ L.Par m ↔ x ∈ blockTriangularSubgroup L (2 * m) (fun _ => isSecondBlock₂ m) := by
  constructor
  · intro hx
    refine (Subgroup.closure_le _).2 ?_ hx
    intro g hg
    rw [SetLike.mem_coe, mem_blockTriangularSubgroup]
    intro v i j hi hj
    simp only [isSecondBlock₂, decide_eq_true_eq, decide_eq_false_iff_not, not_le] at hi hj
    have := hg v ⟨i - m, by omega⟩ ⟨j, hj⟩
    simp only [posB, if_true, Bool.false_eq_true, if_false] at this
    convert this using 2 <;> ext <;> simp <;> omega
  · intro hx
    apply Subgroup.subset_closure
    intro v i j
    rw [mem_blockTriangularSubgroup] at hx
    exact hx v _ _ (by simp [isSecondBlock₂, posB]) (by simp [isSecondBlock₂, posB])
end pat
end ParabolicBlockPattern
end PhiModuleTheory
end
end
section

open ChangeOfWeight Classicality Classicality.BruhatCellStatements PhiModuleTheory.ParabolicBlockPattern
open scoped Classical Matrix

noncomputable section
namespace PhiModuleTheory
namespace TriangularPatternInduction

theorem upper_mul_eq_one_of_eq_lower_mul {n : ℕ} {K : Type} [Field K] (A B C D : Matrix (Fin n) (Fin n) K)
    (hA : A.BlockTriangular id) (hB : B.BlockTriangular id) (hA1 : ∀ i, A i i = 1) (hB1 : ∀ i, B i i = 1)
    (hC : C.BlockTriangular OrderDual.toDual) (hD : D.BlockTriangular OrderDual.toDual) (h : A * B = C * D) :
    A * B = 1 := by
  have hU := hA.mul hB
  have hL := hC.mul hD
  rw [← h] at hL
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [hL (OrderDual.toDual_lt_toDual.2 hij), Matrix.one_apply_ne hij.ne]
  · rw [Matrix.one_apply_eq, Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hA1, hB1, mul_one]
    · intro c _ hc
      rcases lt_or_gt_of_ne hc with h' | h'
      · rw [hA h', zero_mul]
      · rw [hB h', mul_zero]
    · simp
  · rw [hU hij, Matrix.one_apply_ne hij.ne']

section core
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E) {N : ℕ}

def lowTr (g : L.G N) : Prop := ∀ v, (g v).val.BlockTriangular OrderDual.toDual

theorem tor_mem (a : L.V → Fin N → ℤ) (ha : ∀ v, Antitone (a v)) : L.tor a ∈ L.Tp N :=
  Submonoid.subset_closure ⟨a, ha, rfl⟩

theorem conj_tor (a : L.V → Fin N → ℤ) (g : L.G N) (v : L.V) (i j : Fin N) :
    ((L.tor a * g * (L.tor a)⁻¹) v).val i j = (g v).val i j * ((L.ϖ v ^ (a v i - a v j) : (L.K v)ˣ) : L.K v) := by
  have h1 : ((L.tor a v)⁻¹ : GL (Fin N) (L.K v)).val = Matrix.diagonal fun i => ((L.ϖ v ^ (-a v i) : (L.K v)ˣ) : L.K v) := rfl
  have h2 : (L.tor a v).val = Matrix.diagonal fun i => ((L.ϖ v ^ a v i : (L.K v)ˣ) : L.K v) := rfl
  simp only [Pi.mul_apply, Pi.inv_apply, Units.val_mul, h1, h2, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [mul_comm ((L.ϖ v ^ a v i : (L.K v)ˣ) : L.K v), mul_assoc, ← Units.val_mul, ← zpow_add, ← sub_eq_add_neg]

theorem conj_tor_inv (a : L.V → Fin N → ℤ) (g : L.G N) (v : L.V) (i j : Fin N) :
    (((L.tor a)⁻¹ * g * L.tor a) v).val i j = (g v).val i j * ((L.ϖ v ^ (a v j - a v i) : (L.K v)ˣ) : L.K v) := by
  have h1 : ((L.tor a v)⁻¹ : GL (Fin N) (L.K v)).val = Matrix.diagonal fun i => ((L.ϖ v ^ (-a v i) : (L.K v)ˣ) : L.K v) := rfl
  have h2 : (L.tor a v).val = Matrix.diagonal fun i => ((L.ϖ v ^ a v i : (L.K v)ˣ) : L.K v) := rfl
  simp only [Pi.mul_apply, Pi.inv_apply, Units.val_mul, h1, h2, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [mul_comm ((L.ϖ v ^ (-a v i) : (L.K v)ˣ) : L.K v), mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_eq_sub]

variable (hIw : ∀ g, g ∈ L.SemilocalIwahoriSubgroup N ↔ ∀ v i j, (g v).val i j ∈ L.Ov v ∧ (g v)⁻¹.val i j ∈ L.Ov v ∧
    (j < i → (g v).val i j * ((L.ϖ v)⁻¹ : (L.K v)ˣ) ∈ L.Ov v))
include hIw

theorem lowerTriangular_of_iwahoriFactorization {Kp Km : Subgroup (L.G N)} (hF : IwahoriFactorization (L.SemilocalIwahoriSubgroup N) Kp Km (L.Tp N)) (y : L.G N) (hy : y ∈ Km) :
    lowTr L y := by
  intro v i j hij
  have hij' : i < j := OrderDual.toDual_lt_toDual.1 hij
  apply zero_of_div L v
  intro n
  have ha : ∀ v, Antitone ((fun (_ : L.V) (i : Fin N) => -((n : ℤ) * ((i : ℕ) : ℤ))) v) := fun _ a b h => by
    have : ((a : ℕ) : ℤ) ≤ (b : ℕ) := by exact_mod_cast h
    simp only [neg_le_neg_iff]; exact mul_le_mul_of_nonneg_left this (by positivity)
  have h1 := ((hIw _).1 (hF.lm (hF.cm _ (tor_mem L _ ha) y hy)) v i j).1
  rw [conj_tor_inv] at h1
  refine mem_mono L v _ _ _ ?_ h1
  have : ((i : ℕ) : ℤ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij'
  have hn : (0 : ℤ) ≤ n := by positivity
  nlinarith
theorem conj_mem {β : L.V → Fin N → Bool} (e : L.V → Fin N → ℤ)
    (he : ∀ v a b, ¬ (β v a = true ∧ β v b = false) → 0 ≤ e v a - e v b)
    (g : L.G N) (hg : g ∈ L.SemilocalIwahoriSubgroup N) (hgβ : g ∈ blockTriangularSubgroup L N β) : L.tor e * g * (L.tor e)⁻¹ ∈ L.SemilocalIwahoriSubgroup N := by
  have hg' := (hIw g).1 hg
  have hgi := (hIw g⁻¹).1 (inv_mem hg)
  have hgβ' := (mem_blockTriangularSubgroup L β g).1 hgβ
  have hgiβ := (mem_blockTriangularSubgroup L β _).1 (inv_mem hgβ)
  rw [hIw]
  intro v a b
  have ei : ((L.tor e * g * (L.tor e)⁻¹) v)⁻¹ = (L.tor e * g⁻¹ * (L.tor e)⁻¹) v := by
    rw [← Pi.inv_apply]; congr 1; group
  rw [ei, conj_tor, conj_tor]
  by_cases hab : β v a = true ∧ β v b = false
  · rw [hgβ' v a b hab.1 hab.2, hgiβ v a b hab.1 hab.2]; simp [zero_mem]
  · have h0 := zpow_mem L v _ (he v a b hab)
    refine ⟨mul_mem (hg' v a b).1 h0, mul_mem (hgi v a b).1 h0, fun hba => ?_⟩
    rw [mul_right_comm]; exact mul_mem ((hg' v a b).2.2 hba) h0

theorem up_step {Kp Km : Subgroup (L.G N)} (hF : IwahoriFactorization (L.SemilocalIwahoriSubgroup N) Kp Km (L.Tp N))
    (hKp : ∀ g, g ∈ Kp ↔ g ∈ L.SemilocalIwahoriSubgroup N ∧ ∀ v i j, (j < i → (g v).val i j = 0) ∧ (g v).val i i = 1)
    {β : L.V → Fin N → Bool} (e : L.V → Fin N → ℤ) (he : ∀ v a b, ¬ (β v a = true ∧ β v b = false) → 0 ≤ e v a - e v b)
    (k x y : L.G N) (hk : k ∈ L.SemilocalIwahoriSubgroup N) (hkβ : k ∈ blockTriangularSubgroup L N β) (hx : x ∈ Kp) (hy : y ∈ Km)
    (hxy : k = x * y) : L.tor e * x * (L.tor e)⁻¹ ∈ L.SemilocalIwahoriSubgroup N := by
  obtain ⟨x', hx', y', hy', hsk⟩ := hF.fac _ (conj_mem L hIw e he k hk hkβ)
  have hxK := ((hKp x).1 hx).2
  have hx'K := ((hKp x'⁻¹).1 (inv_mem hx')).2
  have hyL := lowerTriangular_of_iwahoriFactorization L hIw hF _ (inv_mem hy)
  have hy'L := lowerTriangular_of_iwahoriFactorization L hIw hF _ hy'
  have key : x'⁻¹ * (L.tor e * x * (L.tor e)⁻¹) = y' * (L.tor e * y⁻¹ * (L.tor e)⁻¹) := by
    rw [hxy] at hsk
    calc x'⁻¹ * (L.tor e * x * (L.tor e)⁻¹)
        = x'⁻¹ * (L.tor e * (x * y) * (L.tor e)⁻¹) * (L.tor e * y⁻¹ * (L.tor e)⁻¹) := by group
      _ = y' * (L.tor e * y⁻¹ * (L.tor e)⁻¹) := by rw [hsk]; group
  have h1 : x'⁻¹ * (L.tor e * x * (L.tor e)⁻¹) = 1 := by
    funext v
    apply Units.ext
    exact upper_mul_eq_one_of_eq_lower_mul ((x'⁻¹) v).val ((L.tor e * x * (L.tor e)⁻¹) v).val (y' v).val ((L.tor e * y⁻¹ * (L.tor e)⁻¹) v).val
      (fun i j h => (hx'K v i j).1 h)
      (fun i j h => by rw [conj_tor, (hxK v i j).1 h, zero_mul])
      (fun i => (hx'K v i i).2)
      (fun i => by rw [conj_tor, (hxK v i i).2, sub_self, zpow_zero, Units.val_one, one_mul])
      (hy'L v)
      (fun i j h => by rw [conj_tor, hyL v h, zero_mul])
      (congrArg (fun g : L.G N => (g v).val) key)
  rw [← inv_mul_eq_one.1 h1]
  exact hF.lp hx'

theorem left_factor_mem_blockTriangularSubgroup {Kp Km : Subgroup (L.G N)} (hF : IwahoriFactorization (L.SemilocalIwahoriSubgroup N) Kp Km (L.Tp N))
    (hKp : ∀ g, g ∈ Kp ↔ g ∈ L.SemilocalIwahoriSubgroup N ∧ ∀ v i j, (j < i → (g v).val i j = 0) ∧ (g v).val i i = 1)
    (β : L.V → Fin N → Bool) (k x y : L.G N) (hk : k ∈ L.SemilocalIwahoriSubgroup N) (hkβ : k ∈ blockTriangularSubgroup L N β) (hx : x ∈ Kp) (hy : y ∈ Km)
    (hxy : k = x * y) : x ∈ blockTriangularSubgroup L N β := by
  rw [mem_blockTriangularSubgroup]
  intro v i j hi hj
  apply zero_of_div L v
  intro n
  have he : ∀ v a b, ¬ (β v a = true ∧ β v b = false) →
      0 ≤ (fun v a => if β v a then (0 : ℤ) else n) v a - (fun v a => if β v a then (0 : ℤ) else n) v b := by
    intro v a b h; dsimp only; split_ifs <;> simp_all
  have := ((hIw _).1 (up_step L hIw hF hKp _ he k x y hk hkβ hx hy hxy) v i j).1
  rw [conj_tor] at this
  simp only [hi, hj, if_true, Bool.false_eq_true, if_false, zero_sub] at this
  exact this
end core
end TriangularPatternInduction
end PhiModuleTheory
end
end
section

open ChangeOfWeight Classicality Classicality.BruhatCellStatements PhiModuleTheory.ParabolicBlockPattern PhiModuleTheory.TriangularPatternInduction
open scoped Classical Matrix

noncomputable section
namespace PhiModuleTheory
namespace TwistedWeylPermutation
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E) (m : ℕ)

def twPerm (c : Cx L m) (v : L.V) : Fin (2 * m) ≃ Fin (2 * m) := (perm m (c v)).symm

theorem weylElement_eq_permMatrix (c : Cx L m) (v : L.V) : wm L m c v = pm (twPerm L m c v) := rfl

def conjParabolicPattern (c : Cx L m) (v : L.V) (a : Fin (2 * m)) : Bool := isSecondBlock₂ m (twPerm L m c v a)

theorem cellConj_apply₂ (c : Cx L m) (x : L.Par m) (v : L.V) (a b : Fin (2 * m)) :
    ((cj L m c x) v).val a b = ((x : L.G (2 * m)) v).val (twPerm L m c v a) (twPerm L m c v b) := by
  have : cj L m c x = (wm L m c)⁻¹ * (x : L.G (2 * m)) * wm L m c := by
    simp [cj]
  rw [this]
  exact permMatrix_inv_conj_apply _ _ a b

theorem cellConj_injective (c : Cx L m) : Function.Injective (cj L m c) := by
  intro x y h
  apply Subtype.ext
  have := congrArg (fun g => wm L m c * g * (wm L m c)⁻¹) h
  simpa [cj, MulAut.conj_apply, mul_assoc] using this

theorem cj_mem_blockTriangularSubgroup (c : Cx L m) (x : L.Par m) : cj L m c x ∈ blockTriangularSubgroup L (2 * m) (conjParabolicPattern L m c) := by
  have hx := (mem_blockTriangularSubgroup L _ _).1 ((par_iff L m _).1 x.2)
  rw [mem_blockTriangularSubgroup]
  intro v a b ha hb
  rw [cellConj_apply₂]
  exact hx v _ _ ha hb

theorem exists_cellConj_eq_of_blockTriangular (c : Cx L m) (y : L.G (2 * m)) (hy : y ∈ blockTriangularSubgroup L (2 * m) (conjParabolicPattern L m c)) :
    ∃ x : L.Par m, cj L m c x = y := by
  have hy' := (mem_blockTriangularSubgroup L _ _).1 hy
  have hx : wm L m c * y * (wm L m c)⁻¹ ∈ L.Par m := by
    rw [par_iff, mem_blockTriangularSubgroup]
    intro v i j hi hj
    show (pm (twPerm L m c v) * y v * (pm (twPerm L m c v))⁻¹).val i j = 0
    rw [permMatrix_conj_apply₂]
    exact hy' v _ _ (by simpa [conjParabolicPattern] using hi) (by simpa [conjParabolicPattern] using hj)
  refine ⟨⟨_, hx⟩, ?_⟩
  simp [cj, mul_assoc]

theorem tor_mem_blockTriangularSubgroup (c : Cx L m) (a : L.V → Fin (2 * m) → ℤ) : L.tor a ∈ blockTriangularSubgroup L (2 * m) (conjParabolicPattern L m c) := by
  rw [mem_blockTriangularSubgroup]
  intro v i j hi hj
  have hij : i ≠ j := by rintro rfl; rw [hi] at hj; exact Bool.noConfusion hj
  exact Matrix.diagonal_apply_ne _ hij

variable {m}
theorem exists_iwahoriFactorization_dominant_torus (hIw : ∀ g, g ∈ L.SemilocalIwahoriSubgroup (2 * m) ↔ ∀ v i j, (g v).val i j ∈ L.Ov v ∧ (g v)⁻¹.val i j ∈ L.Ov v ∧
    (j < i → (g v).val i j * ((L.ϖ v)⁻¹ : (L.K v)ˣ) ∈ L.Ov v))
    (Kp Km : Subgroup (L.G (2 * m))) (hF : IwahoriFactorization (L.SemilocalIwahoriSubgroup (2 * m)) Kp Km (L.Tp (2 * m)))
    (hKp : ∀ g, g ∈ Kp ↔ g ∈ L.SemilocalIwahoriSubgroup (2 * m) ∧ ∀ v i j, (j < i → (g v).val i j = 0) ∧ (g v).val i i = 1) (c : Cx L m) :
    ∃ (Kp Km : Subgroup (L.Par m)) (Tp : Submonoid (L.Par m)), IwahoriFactorization (CellIwahoriSubgroup L m c) Kp Km Tp ∧ Tp ≤ CellDominantMonoid L m c ∧
      ∀ a : L.V → Fin (2 * m) → ℤ, (∀ v, Antitone (a v)) → ∃ t ∈ Tp, cj L m c t = L.tor a := by
  refine ⟨Kp.comap (cj L m c), Km.comap (cj L m c), (L.Tp (2 * m)).comap (cj L m c), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx; exact hF.lp hx
  · intro x hx; exact hF.lm hx
  · intro k hk
    obtain ⟨x, hx, y, hy, hxy⟩ := hF.fac _ hk
    have hxβ := left_factor_mem_blockTriangularSubgroup L hIw hF hKp _ _ x y hk (cj_mem_blockTriangularSubgroup L m c k) hx hy hxy
    obtain ⟨x₀, hx₀⟩ := exists_cellConj_eq_of_blockTriangular L m c x hxβ
    refine ⟨x₀, by simpa [Subgroup.mem_comap, hx₀] using hx, x₀⁻¹ * k, ?_, by group⟩
    rw [Subgroup.mem_comap, map_mul, map_inv, hx₀, hxy, inv_mul_cancel_left]; exact hy
  · intro t ht t' ht'
    apply cellConj_injective L m c
    rw [map_mul, map_mul]; exact hF.com _ ht _ ht'
  · intro t ht x hx
    rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]; exact hF.cp _ ht _ hx
  · intro t ht y hy
    rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]; exact hF.cm _ ht _ hy
  · intro t ht x hx h
    have h' : cj L m c (t⁻¹ * x * t) ∈ L.SemilocalIwahoriSubgroup (2 * m) := h
    rw [map_mul, map_mul, map_inv] at h'
    rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]; exact hF.cap _ ht _ hx h'
  · intro t ht
    have e : (Kp.comap (cj L m c)).map (MulAut.conj t).toMonoidHom =
        (Kp.map (MulAut.conj (cj L m c t)).toMonoidHom).comap (cj L m c) := by
      ext y
      rw [Subgroup.mem_map_equiv, Subgroup.mem_comap, Subgroup.mem_comap, Subgroup.mem_map_equiv,
        MulAut.conj_symm_apply, MulAut.conj_symm_apply, map_mul, map_mul, map_inv]
    rw [e, Subgroup.relIndex_comap, Subgroup.map_comap_eq]
    exact mt (Subgroup.relIndex_eq_zero_of_le_right inf_le_right) (hF.fin _ ht)
  · intro t ht; exact le_sup_right (a := (L.SemilocalIwahoriSubgroup (2 * m)).toSubmonoid) ht
  · intro a ha
    obtain ⟨x, hx⟩ := exists_cellConj_eq_of_blockTriangular L m c _ (tor_mem_blockTriangularSubgroup L m c a)
    exact ⟨x, by rw [Submonoid.mem_comap, hx]; exact tor_mem L a ha, hx⟩
end TwistedWeylPermutation
end PhiModuleTheory
end
end
section

open ChangeOfWeight Classicality Classicality.BruhatCellStatements PhiModuleTheory.ParabolicBlockPattern PhiModuleTheory.TriangularPatternInduction PhiModuleTheory.TwistedWeylPermutation
open scoped Classical Matrix

noncomputable section
namespace PhiModuleTheory
namespace BlockPatternLeviProjection
section comb
variable (m : ℕ)

theorem posB_mono (b : Bool) : StrictMono (posB m b) := by
  intro i j h
  have h' : (i : ℕ) < j := h
  cases b
  · show (⟨i, _⟩ : Fin (2 * m)) < ⟨j, _⟩; exact Fin.mk_lt_mk.2 h'
  · show (⟨m + i, _⟩ : Fin (2 * m)) < ⟨m + j, _⟩; exact Fin.mk_lt_mk.2 (by omega)

theorem isSecondBlock_blockPosition (b : Bool) (i : Fin m) : isSecondBlock₂ m (posB m b i) = b := by cases b <;> simp [isSecondBlock₂, posB]

theorem eq_posB (a : Fin (2 * m)) : ∃ i, a = posB m (isSecondBlock₂ m a) i := by
  by_cases h : m ≤ (a : ℕ)
  · refine ⟨⟨a - m, by omega⟩, ?_⟩
    have hb : isSecondBlock₂ m a = true := by simp [isSecondBlock₂, h]
    rw [hb]; ext; simp [posB]; omega
  · refine ⟨⟨a, by omega⟩, ?_⟩
    have hb : isSecondBlock₂ m a = false := by simp [isSecondBlock₂, h]
    rw [hb]; rfl

theorem perm_false (I : Sub m) (i : Fin m) : perm m I (posB m false i) = I.1.orderEmbOfFin I.2 i := by
  have h : finCongr (two_mul m) (posB m false i) = Fin.castAdd m i := by ext; simp [posB]
  simp [perm, h]

theorem perm_true (I : Sub m) (i : Fin m) : perm m I (posB m true i) =
    (I.1ᶜ).orderEmbOfFin (by rw [Finset.card_compl, I.2, Fintype.card_fin]; omega) i := by
  have h : finCongr (two_mul m) (posB m true i) = Fin.natAdd m i := by ext; simp [posB]; omega
  simp only [perm, Equiv.trans_apply]
  rw [h, finSumFinEquiv_symm_apply_natAdd]
  simp
end comb
section cell
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E) {m : ℕ}

theorem orientedPosition_strictMono (o b : Bool) : StrictMono (cellBlockPosition m o b) := posB_mono m _

theorem cellPerm_orientedCell_blockPosition (o : L.V → Bool) (v : L.V) (b : Bool) (i : Fin m) :
    perm m (cO L m o v) (posB m b i) = cellBlockPosition m (o v) b i := by
  cases b
  · rw [perm_false]
    exact (congrFun (Finset.orderEmbOfFin_unique (cO L m o v).2 (f := cellBlockPosition m (o v) false)
      (fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)) (orientedPosition_strictMono _ _)) i).symm
  · rw [perm_true]
    refine (congrFun (Finset.orderEmbOfFin_unique _ (f := cellBlockPosition m (o v) true) (fun x => ?_) (orientedPosition_strictMono _ _)) i).symm
    rw [Finset.mem_compl]
    intro hx
    change cellBlockPosition m (o v) true x ∈ Finset.univ.image (cellBlockPosition m (o v) false) at hx
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hx
    have := congrArg (isSecondBlock₂ m) hj
    simp only [cellBlockPosition, isSecondBlock_blockPosition] at this
    cases o v <;> simp at this

theorem twistPerm_orientedCell_orientedPosition (o : L.V → Bool) (v : L.V) (b : Bool) (i : Fin m) :
    twPerm L m (cO L m o) v (cellBlockPosition m (o v) b i) = posB m b i := by
  rw [twPerm, Equiv.symm_apply_eq, cellPerm_orientedCell_blockPosition]

theorem conjParabolicPattern_cO_posB (o : L.V → Bool) (v : L.V) (b : Bool) (i : Fin m) :
    conjParabolicPattern L m (cO L m o) v (posB m b i) = if o v then b else !b := by
  cases h : o v
  · have : posB m b i = cellBlockPosition m (o v) (!b) i := by simp [cellBlockPosition, h]
    rw [conjParabolicPattern, this, twistPerm_orientedCell_orientedPosition, isSecondBlock_blockPosition]; rfl
  · have : posB m b i = cellBlockPosition m (o v) b i := by simp [cellBlockPosition, h]
    rw [conjParabolicPattern, this, twistPerm_orientedCell_orientedPosition, isSecondBlock_blockPosition]; rfl

theorem conjParabolicPattern_cO_eq_blkP (o : L.V → Bool) (v : L.V) (a : Fin (2 * m)) :
    conjParabolicPattern L m (cO L m o) v a = if o v then isSecondBlock₂ m a else !isSecondBlock₂ m a := by
  obtain ⟨i, hi⟩ := eq_posB m a
  rw [hi, conjParabolicPattern_cO_posB, isSecondBlock_blockPosition]

theorem blockTriangular_conjParabolicPattern_of_upper (o : L.V → Bool) (v : L.V) (h : o v = true) (M : Matrix (Fin (2 * m)) (Fin (2 * m)) (L.K v))
    (hM : ∀ i j, j < i → M i j = 0) : M.BlockTriangular (conjParabolicPattern L m (cO L m o) v) := by
  intro i j hij
  rw [conjParabolicPattern_cO_eq_blkP, conjParabolicPattern_cO_eq_blkP, h] at hij
  simp only [if_true] at hij
  have : isSecondBlock₂ m j = false ∧ isSecondBlock₂ m i = true := by revert hij; cases isSecondBlock₂ m j <;> cases isSecondBlock₂ m i <;> decide
  simp only [isSecondBlock₂, decide_eq_false_iff_not, decide_eq_true_eq, not_le] at this
  exact hM i j (Fin.lt_def.2 (by omega))

theorem blockTriangular_conjParabolicPattern_of_lower (o : L.V → Bool) (v : L.V) (h : o v = false) (M : Matrix (Fin (2 * m)) (Fin (2 * m)) (L.K v))
    (hM : ∀ i j, i < j → M i j = 0) : M.BlockTriangular (conjParabolicPattern L m (cO L m o) v) := by
  intro i j hij
  rw [conjParabolicPattern_cO_eq_blkP, conjParabolicPattern_cO_eq_blkP, h] at hij
  simp only [Bool.false_eq_true, if_false] at hij
  have : isSecondBlock₂ m j = true ∧ isSecondBlock₂ m i = false := by revert hij; cases isSecondBlock₂ m j <;> cases isSecondBlock₂ m i <;> decide
  simp only [isSecondBlock₂, decide_eq_false_iff_not, decide_eq_true_eq, not_le] at this
  exact hM i j (Fin.lt_def.2 (by omega))

theorem pr_eq_tor_of_cj_eq_tor (o : L.V → Bool) (pr : L.Par m →* L.dbl.G m) (hpr : IsPr pr) (x : L.Par m) (a : L.V → Fin (2 * m) → ℤ)
    (hx : cj L m (cO L m o) x = L.tor a) : pr x = L.dbl.tor (fun v i => a v.1 (cellBlockPosition m (o v.1) v.2 i)) := by
  funext vb
  obtain ⟨v, b⟩ := vb
  apply Units.ext
  ext i j
  rw [hpr]
  have h1 := cellConj_apply₂ L m (cO L m o) x v (cellBlockPosition m (o v) b i) (cellBlockPosition m (o v) b j)
  rw [twistPerm_orientedCell_orientedPosition, twistPerm_orientedCell_orientedPosition, hx] at h1
  change ((x : L.G (2 * m)) v).val (posB m b i) (posB m b j) = _
  rw [← h1]
  have e1 : (L.tor a v).val = Matrix.diagonal fun i => ((L.ϖ v ^ a v i : (L.K v)ˣ) : L.K v) := rfl
  have e2 : (L.dbl.tor (fun v i => a v.1 (cellBlockPosition m (o v.1) v.2 i)) (v, b)).val =
      Matrix.diagonal fun i => ((L.ϖ v ^ a v (cellBlockPosition m (o v) b i) : (L.K v)ˣ) : L.K v) := rfl
  rw [e1, e2]
  by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ ((orientedPosition_strictMono (o v) b).injective.ne hij)]
end cell
end BlockPatternLeviProjection
end PhiModuleTheory
end
end
section

open ChangeOfWeight Classicality Classicality.BruhatCellStatements PhiModuleTheory.ParabolicBlockPattern PhiModuleTheory.TriangularPatternInduction PhiModuleTheory.TwistedWeylPermutation PhiModuleTheory.BlockPatternLeviProjection
open scoped Classical Matrix

noncomputable section
namespace PhiModuleTheory
namespace PatternIwahoriProjection
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E) {m : ℕ}

theorem blockTriangular_of_mem_blockTriangularSubgroup {N : ℕ} {β : L.V → Fin N → Bool} {g : L.G N} (h : g ∈ blockTriangularSubgroup L N β) (v : L.V) :
    (g v).val.BlockTriangular (β v) := h v

theorem mem_blockTriangularSubgroup_of_forall {N : ℕ} {β : L.V → Fin N → Bool} {g : L.G N} (h : ∀ v, (g v).val.BlockTriangular (β v)) :
    g ∈ blockTriangularSubgroup L N β := h

def mixAt {N : ℕ} (o : L.V → Bool) (g h : L.G N) : L.G N := fun v => if o v then g v else h v

theorem mix_t {N : ℕ} (o : L.V → Bool) (g h : L.G N) (v : L.V) (hv : o v = true) : mixAt L o g h v = g v := by
  simp [mixAt, hv]

theorem mix_f {N : ℕ} (o : L.V → Bool) (g h : L.G N) (v : L.V) (hv : o v = false) : mixAt L o g h v = h v := by
  simp [mixAt, hv]

theorem placewiseMix_mem_iwahori {N : ℕ} (hIw : ∀ g, g ∈ L.SemilocalIwahoriSubgroup N ↔ ∀ v i j, (g v).val i j ∈ L.Ov v ∧ (g v)⁻¹.val i j ∈ L.Ov v ∧
    (j < i → (g v).val i j * ((L.ϖ v)⁻¹ : (L.K v)ˣ) ∈ L.Ov v)) (o : L.V → Bool) (g h : L.G N)
    (hg : g ∈ L.SemilocalIwahoriSubgroup N) (hh : h ∈ L.SemilocalIwahoriSubgroup N) : mixAt L o g h ∈ L.SemilocalIwahoriSubgroup N := by
  rw [hIw]
  intro v i j
  cases hv : o v
  · rw [mix_f L o g h v hv]; exact (hIw h).1 hh v i j
  · rw [mix_t L o g h v hv]; exact (hIw g).1 hg v i j

theorem leviProjection_mem_iwahori (hIw : ∀ g, g ∈ L.SemilocalIwahoriSubgroup (2 * m) ↔ ∀ v i j, (g v).val i j ∈ L.Ov v ∧ (g v)⁻¹.val i j ∈ L.Ov v ∧
    (j < i → (g v).val i j * ((L.ϖ v)⁻¹ : (L.K v)ˣ) ∈ L.Ov v))
    (hIwD : ∀ g, g ∈ L.dbl.SemilocalIwahoriSubgroup m ↔ ∀ v i j, (g v).val i j ∈ L.dbl.Ov v ∧ (g v)⁻¹.val i j ∈ L.dbl.Ov v ∧
    (j < i → (g v).val i j * ((L.dbl.ϖ v)⁻¹ : (L.dbl.K v)ˣ) ∈ L.dbl.Ov v))
    (o : L.V → Bool) (pr : L.Par m →* L.dbl.G m) (hpr : IsPr pr) (X : L.Par m)
    (hX : cj L m (cO L m o) X ∈ L.SemilocalIwahoriSubgroup (2 * m)) : pr X ∈ L.dbl.SemilocalIwahoriSubgroup m := by
  have hXi : cj L m (cO L m o) X⁻¹ ∈ L.SemilocalIwahoriSubgroup (2 * m) := by rw [map_inv]; exact inv_mem hX
  have ent : ∀ (Y : L.Par m) (v : L.V) (b : Bool) (i j : Fin m), ((pr Y) (v, b)).val i j =
      ((cj L m (cO L m o) Y) v).val (cellBlockPosition m (o v) b i) (cellBlockPosition m (o v) b j) := by
    intro Y v b i j; rw [hpr, cellConj_apply₂, twistPerm_orientedCell_orientedPosition, twistPerm_orientedCell_orientedPosition]
  rw [hIwD]
  rintro ⟨v, b⟩ i j
  have h1 := (hIw _).1 hX v (cellBlockPosition m (o v) b i) (cellBlockPosition m (o v) b j)
  have h2 := (hIw _).1 hXi v (cellBlockPosition m (o v) b i) (cellBlockPosition m (o v) b j)
  refine ⟨?_, ?_, fun hji => ?_⟩
  · rw [ent]; exact h1.1
  · have : ((pr X) (v, b))⁻¹ = (pr X⁻¹) (v, b) := by rw [map_inv]; rfl
    rw [this, ent]; exact h2.1
  · rw [ent]; exact h1.2.2 ((orientedPosition_strictMono (o v) b) hji)
theorem leviProjection_mem_iwahoriMonoid (hIw : ∀ g, g ∈ L.SemilocalIwahoriSubgroup (2 * m) ↔ ∀ v i j, (g v).val i j ∈ L.Ov v ∧ (g v)⁻¹.val i j ∈ L.Ov v ∧
    (j < i → (g v).val i j * ((L.ϖ v)⁻¹ : (L.K v)ˣ) ∈ L.Ov v))
    (hIwD : ∀ g, g ∈ L.dbl.SemilocalIwahoriSubgroup m ↔ ∀ v i j, (g v).val i j ∈ L.dbl.Ov v ∧ (g v)⁻¹.val i j ∈ L.dbl.Ov v ∧
    (j < i → (g v).val i j * ((L.dbl.ϖ v)⁻¹ : (L.dbl.K v)ˣ) ∈ L.dbl.Ov v))
    (hDl : ∀ g, g ∈ L.IwahoriDominantMonoid (2 * m) ↔ ∃ k ∈ L.SemilocalIwahoriSubgroup (2 * m), ∃ t ∈ L.Tp (2 * m), ∃ k' ∈ L.SemilocalIwahoriSubgroup (2 * m), g = k * t * k')
    (hTp : ∀ t, t ∈ L.Tp (2 * m) ↔ ∃ a, (∀ v, Antitone (a v)) ∧ t = L.tor a)
    (Kp Km : Subgroup (L.G (2 * m))) (hF : IwahoriFactorization (L.SemilocalIwahoriSubgroup (2 * m)) Kp Km (L.Tp (2 * m)))
    (hKp : ∀ g, g ∈ Kp ↔ g ∈ L.SemilocalIwahoriSubgroup (2 * m) ∧ ∀ v i j, (j < i → (g v).val i j = 0) ∧ (g v).val i i = 1)
    (o : L.V → Bool) (pr : L.Par m →* L.dbl.G m) (hpr : IsPr pr) (x : L.Par m) (hx : x ∈ CellDominantMonoid L m (cO L m o)) :
    pr x ∈ L.dbl.IwahoriDominantMonoid m := by
  have hx' : cj L m (cO L m o) x ∈ L.IwahoriDominantMonoid (2 * m) := hx
  obtain ⟨k, hk, t, ht, k', hk', he⟩ := (hDl _).1 hx'
  obtain ⟨a, ha, rfl⟩ := (hTp t).1 ht
  obtain ⟨n₁, hn₁, y₁, hy₁, rfl⟩ := hF.fac k hk
  obtain ⟨n₂, hn₂, y₂, hy₂, rfl⟩ := hF.fac k' hk'
  have ec : cj L m (cO L m o) x = n₁ * L.tor a * ((L.tor a)⁻¹ * y₁ * L.tor a * (n₂ * y₂)) := by rw [he]; group
  have eo : cj L m (cO L m o) x = n₁ * y₁ * (L.tor a * n₂ * (L.tor a)⁻¹) * L.tor a * y₂ := by rw [he]; group
  have iBc : (L.tor a)⁻¹ * y₁ * L.tor a * (n₂ * y₂) ∈ L.SemilocalIwahoriSubgroup (2 * m) := mul_mem (hF.lm (hF.cm _ ht _ hy₁)) hk'
  have iAo : n₁ * y₁ * (L.tor a * n₂ * (L.tor a)⁻¹) ∈ L.SemilocalIwahoriSubgroup (2 * m) := mul_mem hk (hF.lp (hF.cp _ ht _ hn₂))
  have up₁ := ((hKp _).1 hn₁).2
  have up₁' := ((hKp _).1 (inv_mem hn₁)).2
  have lo₂ := lowerTriangular_of_iwahoriFactorization L hIw hF _ hy₂
  have lo₂' := lowerTriangular_of_iwahoriFactorization L hIw hF _ (inv_mem hy₂)
  have pc := cj_mem_blockTriangularSubgroup L m (cO L m o) x
  have pt := inv_mem (tor_mem_blockTriangularSubgroup L m (cO L m o) a)
  set A := mixAt L o n₁ (n₁ * y₁ * (L.tor a * n₂ * (L.tor a)⁻¹)) with hA
  set B := mixAt L o ((L.tor a)⁻¹ * y₁ * L.tor a * (n₂ * y₂)) y₂ with hB
  have eAB : cj L m (cO L m o) x = A * L.tor a * B := by
    funext v
    show _ = A v * L.tor a v * B v
    cases hv : o v
    · rw [hA, hB, mix_f L o _ _ v hv, mix_f L o _ _ v hv]; exact congrFun eo v
    · rw [hA, hB, mix_t L o _ _ v hv, mix_t L o _ _ v hv]; exact congrFun ec v
  have pA : A ∈ blockTriangularSubgroup L (2 * m) (conjParabolicPattern L m (cO L m o)) := by
    apply mem_blockTriangularSubgroup_of_forall
    intro v
    cases hv : o v
    · rw [hA, mix_f L o _ _ v hv, show n₁ * y₁ * (L.tor a * n₂ * (L.tor a)⁻¹) =
        cj L m (cO L m o) x * y₂⁻¹ * (L.tor a)⁻¹ by rw [eo]; group]
      exact ((blockTriangular_of_mem_blockTriangularSubgroup L pc v).mul (blockTriangular_conjParabolicPattern_of_lower L o v hv _ fun i j h => lo₂' v (OrderDual.toDual_lt_toDual.2 h))).mul (blockTriangular_of_mem_blockTriangularSubgroup L pt v)
    · rw [hA, mix_t L o _ _ v hv]
      exact blockTriangular_conjParabolicPattern_of_upper L o v hv _ fun i j h => (up₁ v i j).1 h
  have pB : B ∈ blockTriangularSubgroup L (2 * m) (conjParabolicPattern L m (cO L m o)) := by
    apply mem_blockTriangularSubgroup_of_forall
    intro v
    cases hv : o v
    · rw [hB, mix_f L o _ _ v hv]
      exact blockTriangular_conjParabolicPattern_of_lower L o v hv _ fun i j h => lo₂ v (OrderDual.toDual_lt_toDual.2 h)
    · rw [hB, mix_t L o _ _ v hv, show (L.tor a)⁻¹ * y₁ * L.tor a * (n₂ * y₂) =
        (L.tor a)⁻¹ * n₁⁻¹ * cj L m (cO L m o) x by rw [ec]; group]
      exact ((blockTriangular_of_mem_blockTriangularSubgroup L pt v).mul (blockTriangular_conjParabolicPattern_of_upper L o v hv _ fun i j h => (up₁' v i j).1 h)).mul (blockTriangular_of_mem_blockTriangularSubgroup L pc v)
  obtain ⟨X₁, hX₁⟩ := exists_cellConj_eq_of_blockTriangular L m _ A pA
  obtain ⟨T, hT⟩ := exists_cellConj_eq_of_blockTriangular L m _ _ (tor_mem_blockTriangularSubgroup L m (cO L m o) a)
  obtain ⟨X₂, hX₂⟩ := exists_cellConj_eq_of_blockTriangular L m _ B pB
  have exx : x = X₁ * T * X₂ := cellConj_injective L m _ (by rw [map_mul, map_mul, hX₁, hT, hX₂]; exact eAB)
  have i₁ : pr X₁ ∈ L.dbl.SemilocalIwahoriSubgroup m := leviProjection_mem_iwahori L hIw hIwD o pr hpr X₁ (by rw [hX₁]; exact placewiseMix_mem_iwahori L hIw o _ _ (hF.lp hn₁) iAo)
  have i₂ : pr X₂ ∈ L.dbl.SemilocalIwahoriSubgroup m := leviProjection_mem_iwahori L hIw hIwD o pr hpr X₂ (by rw [hX₂]; exact placewiseMix_mem_iwahori L hIw o _ _ iBc (hF.lm hy₂))
  have tT : pr T ∈ L.dbl.Tp m := by
    rw [pr_eq_tor_of_cj_eq_tor L o pr hpr T a hT]
    exact tor_mem L.dbl _ fun vb i j h => ha vb.1 ((orientedPosition_strictMono _ _).monotone h)
  rw [exx, map_mul, map_mul]
  show pr X₁ * pr T * pr X₂ ∈ (L.dbl.SemilocalIwahoriSubgroup m).toSubmonoid ⊔ L.dbl.Tp m
  exact mul_mem (mul_mem (le_sup_left (a := (L.dbl.SemilocalIwahoriSubgroup m).toSubmonoid) i₁) (le_sup_right (b := L.dbl.Tp m) tT))
    (le_sup_left (a := (L.dbl.SemilocalIwahoriSubgroup m).toSubmonoid) i₂)
end PatternIwahoriProjection
end PhiModuleTheory
end
end
section

open ChangeOfWeight Classicality Classicality.BruhatCellStatements PhiModuleTheory.TwistedWeylPermutation PhiModuleTheory.BlockPatternLeviProjection PhiModuleTheory.PatternIwahoriProjection

noncomputable section
namespace Classicality

theorem cellIwahoriFactorisation_holds (hI : T.LocalIwahoriFactorisation) : T.CellIwahoriFactorisation := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO m hm c
  obtain ⟨hIw, -, -, ⟨Kp, Km, hF, hKp⟩, -⟩ := hI p O E ϖ L hO (2 * m)
  exact exists_iwahoriFactorization_dominant_torus L hIw Kp Km hF hKp c

theorem blockProjectionMainCell_holds (hI : T.LocalIwahoriFactorisation) : T.BlockProjectionMainCell := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO m hm o pr hpr
  obtain ⟨hIw, hTp, hDl, ⟨Kp, Km, hF, hKp⟩, -⟩ := hI p O E ϖ L hO (2 * m)
  obtain ⟨hIwD, -⟩ := hI p O E ϖ L.dbl hO m
  exact ⟨fun x hx => leviProjection_mem_iwahoriMonoid L hIw hIwD hDl hTp Kp Km hF hKp o pr hpr x hx, fun x a hx => pr_eq_tor_of_cj_eq_tor L o pr hpr x a hx⟩

end Classicality
end
end
section

open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.LeviMonomialWeight
open Classicality Classicality.BruhatCellStatements

theorem posB_val (m : ℕ) (b : Bool) (i : Fin m) : ((posB m b i : Fin (2 * m)) : ℕ) = (if b then m else 0) + i := by
  unfold posB; cases b <;> simp

theorem orientedPosition_val (m : ℕ) (o b : Bool) (i : Fin m) :
    ((cellBlockPosition m o b i : Fin (2 * m)) : ℕ) = (if (if o then b else !b) then m else 0) + i := posB_val m _ i

theorem posB_lt_m (m : ℕ) (b : Bool) (i : Fin m) : ((posB m b i : Fin (2 * m)) : ℕ) < m ↔ b = false := by
  rw [posB_val]; cases b <;> simp

theorem blockPosition_eq_imp_and (m : ℕ) {b b' : Bool} {i j : Fin m} (h : posB m b i = posB m b' j) : b = b' ∧ i = j := by
  have h1 := congrArg (fun x : Fin (2 * m) => (x : ℕ)) h
  simp only [posB_val] at h1
  cases b <;> cases b' <;> simp at h1 <;> first | omega | exact ⟨rfl, Fin.ext h1⟩

theorem posB_surj (m : ℕ) (a : Fin (2 * m)) : ∃ b i, posB m b i = a := by
  by_cases h : (a : ℕ) < m
  · exact ⟨false, ⟨a, h⟩, Fin.ext (by simp [posB_val])⟩
  · exact ⟨true, ⟨a - m, by omega⟩, Fin.ext (by simp [posB_val]; omega)⟩

theorem orientedPosition_bijective (m : ℕ) (o : Bool) : Function.Bijective (fun x : Bool × Fin m => cellBlockPosition m o x.1 x.2) := by
  constructor
  · rintro ⟨b, i⟩ ⟨b', j⟩ h
    obtain ⟨h1, h2⟩ := blockPosition_eq_imp_and m h
    cases o <;> cases b <;> cases b' <;> simp_all
  · intro a
    obtain ⟨b, i, h⟩ := posB_surj m a
    refine ⟨((if o then b else !b), i), ?_⟩
    cases o <;> cases b <;> simpa [cellBlockPosition] using h

theorem sum_eq_sum_orientedPosition {M : Type} [AddCommMonoid M] (m : ℕ) (o : Bool) (f : Fin (2 * m) → M) :
    ∑ a, f a = ∑ b : Bool, ∑ i : Fin m, f (cellBlockPosition m o b i) := by
  rw [← Fintype.sum_prod_type']
  exact (Function.Bijective.sum_comp (orientedPosition_bijective m o) f).symm

theorem prod_eq_prod_orientedPosition {M : Type} [CommMonoid M] (m : ℕ) (o : Bool) (f : Fin (2 * m) → M) :
    ∏ a, f a = ∏ b : Bool, ∏ i : Fin m, f (cellBlockPosition m o b i) := by
  rw [← Fintype.prod_prod_type']
  exact (Function.Bijective.prod_comp (orientedPosition_bijective m o) f).symm

theorem orientedPosition_lt_of_lt (m : ℕ) (o b : Bool) {i j : Fin m} (h : i < j) : cellBlockPosition m o b i < cellBlockPosition m o b j := by
  rw [Fin.lt_def, orientedPosition_val, orientedPosition_val]; exact Nat.add_lt_add_left h _

theorem orientedPosition_sub (m : ℕ) (o b : Bool) (i j : Fin m) :
    ((cellBlockPosition m o b j : Fin (2 * m)) : ℕ) - (cellBlockPosition m o b i : ℕ) = (j : ℕ) - i := by
  rw [orientedPosition_val, orientedPosition_val]; omega


section lev
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
  (m : ℕ) (o : L.V → Bool)

def leviVariable (x : L.dbl.Var m) : L.Var (2 * m) :=
  (x.1.1, ⟨(cellBlockPosition m (o (L.pl x.1.1)) x.1.2 x.2.1.1, cellBlockPosition m (o (L.pl x.1.1)) x.1.2 x.2.1.2), orientedPosition_lt_of_lt m _ _ x.2.2⟩)

theorem leviVariable_injective : Function.Injective (leviVariable L m o) := by
  rintro ⟨⟨e, b⟩, ⟨⟨i, j⟩, hij⟩⟩ ⟨⟨e', b'⟩, ⟨⟨i', j'⟩, hij'⟩⟩ h
  simp only [leviVariable, Prod.mk.injEq, Subtype.mk.injEq] at h
  obtain ⟨rfl, h1, h2⟩ := h
  have k1 := (orientedPosition_bijective m (o (L.pl e))).1 (a₁ := (b, i)) (a₂ := (b', i')) h1
  have k2 := (orientedPosition_bijective m (o (L.pl e))).1 (a₁ := (b, j)) (a₂ := (b', j')) h2
  simp only [Prod.mk.injEq] at k1 k2
  obtain ⟨rfl, rfl⟩ := k1; obtain ⟨-, rfl⟩ := k2; rfl

def leviMonomial (l : L.dbl.MonomialExponent m) : L.MonomialExponent (2 * m) := Finsupp.mapDomain (leviVariable L m o) l

theorem leviMonomial_injective : Function.Injective (leviMonomial L m o) := Finsupp.mapDomain_injective (leviVariable_injective L m o)

theorem deg_leviMonomial (l : L.dbl.MonomialExponent m) : LocalDataAtPrime.deg (leviMonomial L m o l) = LocalDataAtPrime.deg l := by
  unfold LocalDataAtPrime.deg leviMonomial
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  refine Finsupp.sum_congr fun x _ => ?_
  simp only [leviVariable]; rw [orientedPosition_sub]

theorem mem_orientedCell_iff (v : L.V) (a : Fin (2 * m)) : a ∈ (cO L m o v).1 ↔ ((a : ℕ) < m ↔ o v = true) := by
  simp only [cO, Finset.mem_image, Finset.mem_univ, true_and]
  obtain ⟨b, i, rfl⟩ := posB_surj m a
  rw [posB_lt_m]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨h1, -⟩ := blockPosition_eq_imp_and m hj
    cases h : o v <;> simp_all
  · intro h
    refine ⟨i, ?_⟩
    cases h' : o v <;> cases b <;> simp_all [cellBlockPosition]

theorem mem_range_leviVariable_iff (x : L.Var (2 * m)) : x ∈ Set.range (leviVariable L m o) ↔ (((x.2.1.1 : Fin (2 * m)) : ℕ) < m ↔ ((x.2.1.2 : Fin (2 * m)) : ℕ) < m) := by
  constructor
  · rintro ⟨⟨⟨e, b⟩, ⟨⟨i, j⟩, hij⟩⟩, rfl⟩
    simp only [leviVariable, cellBlockPosition, posB_lt_m]
  · obtain ⟨e, ⟨⟨a, a'⟩, haa⟩⟩ := x
    obtain ⟨b, i, rfl⟩ := posB_surj m a
    obtain ⟨b', j, rfl⟩ := posB_surj m a'
    simp only [posB_lt_m]
    intro h
    have hb : b = b' := by cases b <;> cases b' <;> simp_all
    subst hb
    have hij : i < j := by
      have := haa; rw [Fin.lt_def, posB_val, posB_val] at this; exact Fin.lt_def.2 (by omega)
    refine ⟨⟨(e, if o (L.pl e) then b else !b), ⟨(i, j), hij⟩⟩, ?_⟩
    have hb : (if o (L.pl e) = true then if o (L.pl e) = true then b else !b else !if o (L.pl e) = true then b else !b) = b := by
      cases o (L.pl e) <;> simp
    refine Prod.ext rfl (Subtype.ext ?_)
    simp only [leviVariable, cellBlockPosition, hb]
end lev

section wt
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
  (m : ℕ) (o : L.V → Bool)

theorem sign_orientedCell_eq_zero_iff (v : L.V) (a b : Fin (2 * m)) :
    sgn m (cO L m o v).1 a b = 0 ↔ (((a : ℕ) < m) ↔ ((b : ℕ) < m)) := by
  simp only [sgn, mem_orientedCell_iff]
  cases o v <;> by_cases ha : (a : ℕ) < m <;> by_cases hb : (b : ℕ) < m <;> simp [ha, hb]

theorem sign_orientedCell_of_lt (v : L.V) (a b : Fin (2 * m)) (hab : a < b) :
    (o v = true → sgn m (cO L m o v).1 a b ≤ 0) ∧ (o v = false → 0 ≤ sgn m (cO L m o v).1 a b) := by
  have hab' : (a : ℕ) < b := hab
  simp only [sgn, mem_orientedCell_iff]
  cases o v <;> by_cases ha : (a : ℕ) < m <;> by_cases hb : (b : ℕ) < m <;> simp [ha, hb] <;> omega

theorem cellWeight_leviMonomial (l : L.dbl.MonomialExponent m) : weightAux L m (cO L m o) (leviMonomial L m o l) = 0 := by
  funext e
  unfold weightAux leviMonomial
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by split_ifs <;> push_cast <;> ring)]
  refine Finset.sum_eq_zero fun x _ => ?_
  dsimp only
  split_ifs with h
  · have : sgn m (cO L m o (L.pl e)).1 (leviVariable L m o x).2.1.1 (leviVariable L m o x).2.1.2 = 0 :=
      (sign_orientedCell_eq_zero_iff L m o _ _ _).2 ((mem_range_leviVariable_iff L m o _).1 ⟨x, rfl⟩)
    rw [this, mul_zero]
  · rfl

theorem range_leviMonomial : Set.range (leviMonomial L m o) = {l | weightAux L m (cO L m o) l = 0} := by
  ext l
  constructor
  · rintro ⟨l, rfl⟩; exact cellWeight_leviMonomial L m o l
  · intro hl
    have hs : (l.support : Set (L.Var (2 * m))) ⊆ Set.range (leviVariable L m o) := by
      intro x hx
      have hx' : l x ≠ 0 := Finsupp.mem_support_iff.1 hx
      rw [mem_range_leviVariable_iff, ← sign_orientedCell_eq_zero_iff L m o (L.pl x.1)]
      have h0 := congrFun (show weightAux L m (cO L m o) l = 0 from hl) x.1
      unfold weightAux Finsupp.sum at h0
      have hsg := sign_orientedCell_of_lt L m o (L.pl x.1)
      have key : ∀ y ∈ l.support, (if y.1 = x.1 then ((l y : ℕ) : ℤ) * sgn m (cO L m o (L.pl x.1)).1 y.2.1.1 y.2.1.2 else 0) = 0 := by
        cases hov : o (L.pl x.1)
        · refine (Finset.sum_eq_zero_iff_of_nonneg fun y _ => ?_).1 h0
          split_ifs
          · exact mul_nonneg (by positivity) ((hsg _ _ y.2.2).2 hov)
          · exact le_rfl
        · refine (Finset.sum_eq_zero_iff_of_nonpos fun y _ => ?_).1 h0
          split_ifs
          · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) ((hsg _ _ y.2.2).1 hov)
          · exact le_rfl
      have := key x hx
      rw [if_pos rfl] at this
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (by exact_mod_cast h) hx'
      · exact h
    exact ⟨_, Finsupp.mapDomain_comapDomain (leviVariable L m o) (leviVariable_injective L m o) l hs⟩
end wt

end PhiModuleTheory.LeviMonomialWeight
end
end
section

set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.BlockLUDecomposition
open Classicality Classicality.BruhatCellStatements PhiModuleTheory.LeviMonomialWeight Matrix

variable {K : Type} [Field K]

def UpUni {n : ℕ} (N : Matrix (Fin n) (Fin n) K) : Prop := (∀ i j, j < i → N i j = 0) ∧ ∀ i, N i i = 1
def LoTri {n : ℕ} (B : Matrix (Fin n) (Fin n) K) : Prop := (∀ i j, i < j → B i j = 0) ∧ ∀ i, B i i ≠ 0

theorem blockTriangular_of_upperUnitriangular {n : ℕ} {N : Matrix (Fin n) (Fin n) K} (h : UpUni N) : N.BlockTriangular id := fun i j hij => h.1 i j hij
theorem blockTriangular_of_lowerTriangular {n : ℕ} {B : Matrix (Fin n) (Fin n) K} (h : LoTri B) : B.BlockTriangular OrderDual.toDual :=
  fun i j hij => h.1 i j (OrderDual.toDual_lt_toDual.1 hij)

theorem det_upperUnitriangular_eq_one {n : ℕ} {N : Matrix (Fin n) (Fin n) K} (h : UpUni N) : N.det = 1 := by
  rw [det_of_isUpperTriangular (blockTriangular_of_upperUnitriangular h)]; simp [h.2]

theorem det_lowerTriangular_ne_zero {n : ℕ} {B : Matrix (Fin n) (Fin n) K} (h : LoTri B) : B.det ≠ 0 := by
  rw [det_of_isLowerTriangular B (blockTriangular_of_lowerTriangular h)]; exact Finset.prod_ne_zero_iff.2 fun i _ => h.2 i

theorem upper_mul_lower_unique {n : ℕ} {N N' B B' : Matrix (Fin n) (Fin n) K} (hN : UpUni N) (hN' : UpUni N') (hB : LoTri B) (hB' : LoTri B')
    (h : N * B = N' * B') : N = N' ∧ B = B' := by
  have uN' : IsUnit N'.det := by rw [det_upperUnitriangular_eq_one hN']; exact isUnit_one
  have uB : IsUnit B.det := (det_lowerTriangular_ne_zero hB).isUnit
  set X := N'⁻¹ * N with hXd
  have hX1 : N' * X = N := by rw [hXd, ← mul_assoc, mul_nonsing_inv _ uN', one_mul]
  have hX2 : X * B = B' := by rw [hXd, mul_assoc, h, ← mul_assoc, nonsing_inv_mul _ uN', one_mul]
  have hX3 : X = B' * B⁻¹ := by rw [← hX2, mul_assoc, mul_nonsing_inv _ uB, mul_one]
  have up : X.BlockTriangular id := by
    let _ := invertibleOfIsUnitDet N' uN'
    exact (blockTriangular_inv_of_blockTriangular (blockTriangular_of_upperUnitriangular hN')).mul (blockTriangular_of_upperUnitriangular hN)
  have lo : X.BlockTriangular OrderDual.toDual := by
    let _ := invertibleOfIsUnitDet B uB
    rw [hX3]; exact (blockTriangular_of_lowerTriangular hB').mul (blockTriangular_inv_of_blockTriangular (blockTriangular_of_lowerTriangular hB))
  have off : ∀ i j, i ≠ j → X i j = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact lo (OrderDual.toDual_lt_toDual.2 h1)
    · exact up h1
  have dg : ∀ i, X i i = 1 := by
    intro i
    have := congrFun (congrFun hX1 i) i
    rw [mul_apply, Finset.sum_eq_single i (fun k _ hk => by rw [off k i hk, mul_zero]) (by simp), hN'.2, one_mul, hN.2] at this
    exact this
  have hX : X = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; rw [dg, one_apply_eq]
    · rw [off i j hij, one_apply_ne hij]
  refine ⟨?_, ?_⟩
  · rw [← hX1, hX, mul_one]
  · rw [← hX2, hX, one_mul]

section blk
variable {m : ℕ}

theorem posB_lt_posB (b : Bool) (i j : Fin m) : posB m b i < posB m b j ↔ i < j := by
  rw [Fin.lt_def, Fin.lt_def, posB_val, posB_val]; omega

theorem blockPosition_false_lt_true (i j : Fin m) : posB m false i < posB m true j := by
  rw [Fin.lt_def, posB_val, posB_val]; simp; omega

theorem blk_mul (A B : Matrix (Fin (2 * m)) (Fin (2 * m)) K) (b b' : Bool) :
    (A * B).submatrix (posB m b) (posB m b') = A.submatrix (posB m b) (posB m false) * B.submatrix (posB m false) (posB m b') +
      A.submatrix (posB m b) (posB m true) * B.submatrix (posB m true) (posB m b') := by
  ext i j
  simp only [submatrix_apply, mul_apply, Matrix.add_apply]
  rw [sum_eq_sum_orientedPosition m true]; simp [cellBlockPosition, add_comm]

theorem upperUnitriangular_diagBlock {N : Matrix (Fin (2 * m)) (Fin (2 * m)) K} (h : UpUni N) (b : Bool) : UpUni (N.submatrix (posB m b) (posB m b)) :=
  ⟨fun i j hij => h.1 _ _ ((posB_lt_posB b j i).2 hij), fun i => h.2 _⟩

theorem lowerTriangular_diagBlock {B : Matrix (Fin (2 * m)) (Fin (2 * m)) K} (h : LoTri B) (b : Bool) : LoTri (B.submatrix (posB m b) (posB m b)) :=
  ⟨fun i j hij => h.1 _ _ ((posB_lt_posB b i j).2 hij), fun i => h.2 _⟩

theorem upperUnitriangular_lowerLeftBlock_eq_zero {N : Matrix (Fin (2 * m)) (Fin (2 * m)) K} (h : UpUni N) : N.submatrix (posB m true) (posB m false) = 0 := by
  ext i j; exact h.1 _ _ (blockPosition_false_lt_true j i)

theorem lowerTriangular_upperRightBlock_eq_zero {B : Matrix (Fin (2 * m)) (Fin (2 * m)) K} (h : LoTri B) : B.submatrix (posB m false) (posB m true) = 0 := by
  ext i j; exact h.1 _ _ (blockPosition_false_lt_true i j)

theorem diagBlock_upper_mul_lower {N B : Matrix (Fin (2 * m)) (Fin (2 * m)) K} (hN : UpUni N) (hB : LoTri B) (b₀ : Bool)
    (hM : (N * B).submatrix (posB m b₀) (posB m (!b₀)) = 0) (b : Bool) :
    (N * B).submatrix (posB m b) (posB m b) = N.submatrix (posB m b) (posB m b) * B.submatrix (posB m b) (posB m b) := by
  rw [blk_mul]
  cases b
  · have key : N.submatrix (posB m false) (posB m true) * B.submatrix (posB m true) (posB m false) = 0 := by
      cases b₀
      · rw [blk_mul, Bool.not_false, lowerTriangular_upperRightBlock_eq_zero hB, mul_zero, zero_add] at hM
        have u : IsUnit (B.submatrix (posB m true) (posB m true)).det := (det_lowerTriangular_ne_zero (lowerTriangular_diagBlock hB true)).isUnit
        have : N.submatrix (posB m false) (posB m true) = 0 := by
          have := congrArg (· * (B.submatrix (posB m true) (posB m true))⁻¹) hM
          simpa [mul_assoc, mul_nonsing_inv _ u] using this
        rw [this, zero_mul]
      · rw [blk_mul, Bool.not_true, upperUnitriangular_lowerLeftBlock_eq_zero hN, zero_mul, zero_add] at hM
        have u : IsUnit (N.submatrix (posB m true) (posB m true)).det := by rw [det_upperUnitriangular_eq_one (upperUnitriangular_diagBlock hN true)]; exact isUnit_one
        have : B.submatrix (posB m true) (posB m false) = 0 := by
          have := congrArg ((N.submatrix (posB m true) (posB m true))⁻¹ * ·) hM
          simpa [← mul_assoc, nonsing_inv_mul _ u] using this
        rw [this, mul_zero]
    rw [key, add_zero]
  · rw [upperUnitriangular_lowerLeftBlock_eq_zero hN, zero_mul, zero_add]
end blk

end PhiModuleTheory.BlockLUDecomposition
end
end
section

open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.LowerLeftBlockVanishing
open Classicality Classicality.BruhatCellStatements PhiModuleTheory.LeviMonomialWeight PhiModuleTheory.BlockLUDecomposition Matrix

section perm
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
  (m : ℕ) (o : L.V → Bool)

theorem strictMono_orientedPosition (ob b : Bool) : StrictMono (cellBlockPosition m ob b) := fun _ _ h => orientedPosition_lt_of_lt m ob b h

theorem orientedPosition_false_mem_orientedCell (v : L.V) (i : Fin m) : cellBlockPosition m (o v) false i ∈ (cO L m o v).1 := by
  simp [cO]

theorem posW_true_mem_compl_cO (v : L.V) (i : Fin m) : cellBlockPosition m (o v) true i ∈ (cO L m o v).1ᶜ := by
  simp only [cO, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  intro j h
  have := (orientedPosition_bijective m (o v)).1 (a₁ := (false, j)) (a₂ := (true, i)) h
  simp at this

theorem cellPerm_orientedCell_false (v : L.V) (i : Fin m) : perm m (cO L m o v) (posB m false i) = cellBlockPosition m (o v) false i := by
  have h1 : finCongr (two_mul m) (posB m false i) = Fin.castAdd m i := Fin.ext (by simp [posB_val])
  simp only [perm, Equiv.trans_apply, h1, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.sumCompl_apply_inl, RelIso.coe_fn_toEquiv, Finset.coe_orderIsoOfFin_apply]
  exact (congrFun (Finset.orderEmbOfFin_unique (cO L m o v).2 (orientedPosition_false_mem_orientedCell L m o v) (strictMono_orientedPosition m _ false)) i).symm

theorem cellPerm_orientedCell_true (v : L.V) (i : Fin m) : perm m (cO L m o v) (posB m true i) = cellBlockPosition m (o v) true i := by
  have h1 : finCongr (two_mul m) (posB m true i) = Fin.natAdd m i := Fin.ext (by simp [posB_val]; omega)
  simp only [perm, Equiv.trans_apply, h1, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.sumCompl_apply_inr, RelIso.coe_fn_toEquiv, Equiv.subtypeEquivRight_apply_coe, Finset.coe_orderIsoOfFin_apply]
  have hc : ((cO L m o v).1ᶜ).card = m := by rw [Finset.card_compl, (cO L m o v).2, Fintype.card_fin]; omega
  exact (congrFun (Finset.orderEmbOfFin_unique hc (posW_true_mem_compl_cO L m o v) (strictMono_orientedPosition m _ true)) i).symm

theorem cellPerm_orientedCell_orientedPosition (v : L.V) (b : Bool) (i : Fin m) : perm m (cO L m o v) (cellBlockPosition m (o v) b i) = posB m b i := by
  cases b <;> cases h : o v <;> simp only [cellBlockPosition] <;> simp [cellPerm_orientedCell_false, cellPerm_orientedCell_true, cellBlockPosition, h]

theorem cellPerm_orientedCell_involutive (v : L.V) (a : Fin (2 * m)) : perm m (cO L m o v) (perm m (cO L m o v) a) = a := by
  obtain ⟨b, i, rfl⟩ := posB_surj m a
  cases b
  · rw [cellPerm_orientedCell_false, cellPerm_orientedCell_orientedPosition]
  · rw [cellPerm_orientedCell_true, cellPerm_orientedCell_orientedPosition]

theorem cellPerm_orientedCell_symm (v : L.V) : (perm m (cO L m o v)).symm = perm m (cO L m o v) := by
  exact Equiv.ext fun a => by rw [Equiv.symm_apply_eq, cellPerm_orientedCell_involutive]

theorem cellConj_val_eq_submatrix (c : Cx L m) (δ : L.Par m) (v : L.V) :
    ((cj L m c δ) v).val = (((δ : L.G (2 * m)) v).val).submatrix (perm m (c v)).symm (perm m (c v)).symm := by
  simp only [cj, wm, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, Pi.mul_apply,
    Pi.inv_apply, Units.val_mul, pm, Units.inv_mk, Subgroup.coe_subtype]
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext a b; simp

theorem cj_cO_apply_posW (δ : L.Par m) (v : L.V) (b b' : Bool) (i j : Fin m) :
    ((cj L m (cO L m o) δ) v).val (cellBlockPosition m (o v) b i) (cellBlockPosition m (o v) b' j) = ((δ : L.G (2 * m)) v).val (posB m b i) (posB m b' j) := by
  rw [cellConj_val_eq_submatrix, cellPerm_orientedCell_symm]; simp [cellPerm_orientedCell_orientedPosition]

end perm
section par
variable {K : Type} [Field K] {m : ℕ}

def LowerLeftBlockZero (A : Matrix (Fin (2 * m)) (Fin (2 * m)) K) : Prop := A.submatrix (posB m true) (posB m false) = 0

theorem blockPosition_injective (b : Bool) : Function.Injective (posB m b) := fun i j h => (blockPosition_eq_imp_and m h).2

theorem one_lowerLeftBlock_eq_zero : (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) K).submatrix (posB m true) (posB m false) = 0 := by
  ext i j; simp only [submatrix_apply, Matrix.zero_apply]
  exact one_apply_ne fun h => by simpa using (blockPosition_eq_imp_and m h).1

theorem lowerLeftBlockZero_one : LowerLeftBlockZero (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) K) := one_lowerLeftBlock_eq_zero

theorem lowerLeftBlockZero_mul {A B : Matrix (Fin (2 * m)) (Fin (2 * m)) K} (hA : LowerLeftBlockZero A) (hB : LowerLeftBlockZero B) : LowerLeftBlockZero (A * B) := by
  unfold LowerLeftBlockZero at *; rw [blk_mul, hA, hB]; simp

theorem lowerLeftBlockZero_of_mul_eq_one {A H : Matrix (Fin (2 * m)) (Fin (2 * m)) K} (h : A * H = 1) (hA : LowerLeftBlockZero A) : LowerLeftBlockZero H := by
  have htt := congrArg (fun X => X.submatrix (posB m true) (posB m true)) h
  have htf := congrArg (fun X => X.submatrix (posB m true) (posB m false)) h
  simp only [blk_mul] at htt htf
  unfold LowerLeftBlockZero at hA
  rw [hA, zero_mul, zero_add, submatrix_one _ (blockPosition_injective true)] at htt
  rw [hA, zero_mul, zero_add, one_lowerLeftBlock_eq_zero] at htf
  have h2 := mul_eq_one_comm.1 htt
  unfold LowerLeftBlockZero
  calc H.submatrix (posB m true) (posB m false)
      = (H.submatrix (posB m true) (posB m true) * A.submatrix (posB m true) (posB m true)) * H.submatrix (posB m true) (posB m false) := by rw [h2, one_mul]
    _ = 0 := by rw [mul_assoc, htf, mul_zero]
end par

section par2
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E) (m : ℕ)

theorem lowerLeftBlockZero_of_mem_parabolic {g : L.G (2 * m)} (hg : g ∈ L.Par m) (v : L.V) : LowerLeftBlockZero (g v).val := by
  induction hg using Subgroup.closure_induction with
  | mem x hx => ext i j; exact hx v i j
  | one => exact lowerLeftBlockZero_one
  | mul x y _ _ hx hy => exact lowerLeftBlockZero_mul hx hy
  | inv x _ hx => exact lowerLeftBlockZero_of_mul_eq_one (Units.mul_inv (x v)) hx
end par2

end PhiModuleTheory.LowerLeftBlockVanishing
end
end
section

open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.UniformizerExponentUniqueness
open Classicality

section val
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)

theorem zpow_mem_nonneg (v : L.V) (k : ℤ) (h : ((L.ϖ v ^ k : (L.K v)ˣ) : L.K v) ∈ L.Ov v) : 0 ≤ k := by
  by_contra hk
  push Not at hk
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ -k - 1 by omega)
  have e1 : ((L.ϖ v)⁻¹ : (L.K v)ˣ) = L.ϖ v ^ k * L.ϖ v ^ (n : ℤ) := by
    rw [← zpow_add, ← hn, show k + (-k - 1) = -1 by ring, zpow_neg_one]
  apply (L.mem v).2
  rw [e1, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val]
  exact mul_mem h (pow_mem (L.mem v).1 n)

theorem val_uniq (v : L.V) {k k' : ℤ} {u u' : (L.K v)ˣ} (hu : (u : L.K v) ∈ L.Ov v) (hu' : ((u⁻¹ : (L.K v)ˣ) : L.K v) ∈ L.Ov v)
    (hv : (u' : L.K v) ∈ L.Ov v) (hv' : ((u'⁻¹ : (L.K v)ˣ) : L.K v) ∈ L.Ov v) (h : L.ϖ v ^ k * u = L.ϖ v ^ k' * u') : k = k' := by
  have e1 : u' = (L.ϖ v ^ k')⁻¹ * (L.ϖ v ^ k * u) := by rw [h]; group
  have e2 : u = (L.ϖ v ^ k)⁻¹ * (L.ϖ v ^ k' * u') := by rw [← h]; group
  have h1 : L.ϖ v ^ (k - k') = u' * u⁻¹ := by rw [e1, zpow_sub]; group
  have h2 : L.ϖ v ^ (k' - k) = u * u'⁻¹ := by rw [e2, zpow_sub]; group
  have a1 := zpow_mem_nonneg L v _ (by rw [h1, Units.val_mul]; exact mul_mem hv hu')
  have a2 := zpow_mem_nonneg L v _ (by rw [h2, Units.val_mul]; exact mul_mem hu hv')
  omega

def uniformizerValuation (v : L.V) (x : (L.K v)ˣ) : ℤ := Classical.choose (L.fac v x)
def localUnitPart (v : L.V) (x : (L.K v)ˣ) : (L.K v)ˣ := L.ϖ v ^ (-uniformizerValuation L v x) * x

theorem localUnitPart_mem_and_inv_mem (v : L.V) (x : (L.K v)ˣ) : ((localUnitPart L v x : (L.K v)ˣ) : L.K v) ∈ L.Ov v ∧ (((localUnitPart L v x)⁻¹ : (L.K v)ˣ) : L.K v) ∈ L.Ov v := by
  obtain ⟨u, h1, h2, h3⟩ := Classical.choose_spec (L.fac v x)
  have : localUnitPart L v x = u := by
    show L.ϖ v ^ (-Classical.choose (L.fac v x)) * x = u
    calc _ = L.ϖ v ^ (-Classical.choose (L.fac v x)) * (L.ϖ v ^ Classical.choose (L.fac v x) * u) := by rw [← h3]
      _ = u := by rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
  rw [this]; exact ⟨h1, h2⟩

theorem eq_zpow_mul_localUnitPart (v : L.V) (x : (L.K v)ˣ) : x = L.ϖ v ^ uniformizerValuation L v x * localUnitPart L v x := by
  rw [localUnitPart, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]

theorem uniformizerValuation_eq_of_eq_zpow_mul (v : L.V) (x : (L.K v)ˣ) (k : ℤ) (u : (L.K v)ˣ) (hu : (u : L.K v) ∈ L.Ov v) (hu' : ((u⁻¹ : (L.K v)ˣ) : L.K v) ∈ L.Ov v)
    (h : x = L.ϖ v ^ k * u) : uniformizerValuation L v x = k := by
  refine val_uniq L v (localUnitPart_mem_and_inv_mem L v x).1 (localUnitPart_mem_and_inv_mem L v x).2 hu hu' ?_
  rw [← h]; exact (eq_zpow_mul_localUnitPart L v x).symm

theorem uniformizerValuation_mul (v : L.V) (x y : (L.K v)ˣ) : uniformizerValuation L v (x * y) = uniformizerValuation L v x + uniformizerValuation L v y := by
  refine uniformizerValuation_eq_of_eq_zpow_mul L v _ _ (localUnitPart L v x * localUnitPart L v y) (by rw [Units.val_mul]; exact mul_mem (localUnitPart_mem_and_inv_mem L v x).1 (localUnitPart_mem_and_inv_mem L v y).1)
    (by rw [mul_inv, Units.val_mul]; exact mul_mem (localUnitPart_mem_and_inv_mem L v x).2 (localUnitPart_mem_and_inv_mem L v y).2) ?_
  rw [zpow_add]; conv_lhs => rw [eq_zpow_mul_localUnitPart L v x, eq_zpow_mul_localUnitPart L v y]
  exact mul_mul_mul_comm _ _ _ _

theorem localUnitPart_mul (v : L.V) (x y : (L.K v)ˣ) : localUnitPart L v (x * y) = localUnitPart L v x * localUnitPart L v y := by
  simp only [localUnitPart, uniformizerValuation_mul, neg_add, zpow_add]
  exact mul_mul_mul_comm _ _ _ _

theorem uniformizerValuation_of_unit (v : L.V) (x : (L.K v)ˣ) (hu : (x : L.K v) ∈ L.Ov v) (hu' : ((x⁻¹ : (L.K v)ˣ) : L.K v) ∈ L.Ov v) :
    uniformizerValuation L v x = 0 := uniformizerValuation_eq_of_eq_zpow_mul L v x 0 x hu hu' (by simp)

theorem localUnitPart_of_unit (v : L.V) (x : (L.K v)ˣ) (hu : (x : L.K v) ∈ L.Ov v) (hu' : ((x⁻¹ : (L.K v)ˣ) : L.K v) ∈ L.Ov v) :
    localUnitPart L v x = x := by rw [localUnitPart, uniformizerValuation_of_unit L v x hu hu']; simp

theorem localUnitPart_uniformizer_zpow (v : L.V) (k : ℤ) : localUnitPart L v (L.ϖ v ^ k) = 1 := by
  rw [localUnitPart, uniformizerValuation_eq_of_eq_zpow_mul L v _ k 1 (by simp) (by simp) (by simp)]; simp

theorem localUnitPart_one (v : L.V) : localUnitPart L v 1 = 1 := by simpa using localUnitPart_uniformizer_zpow L v 0
end val

section uo
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
  (hinj : Function.Injective (algebraMap O E))

theorem exists_algebraMap_eq_localUnitPart (e : L.Emb) (x : (L.K (L.pl e))ˣ) : ∃ y : O, algebraMap O E y = L.τ e (localUnitPart L (L.pl e) x : L.K (L.pl e)) :=
  RingHom.mem_range.1 (L.τint e _ (localUnitPart_mem_and_inv_mem L _ x).1)

def integralUnitPart (e : L.Emb) (x : (L.K (L.pl e))ˣ) : O := Classical.choose (exists_algebraMap_eq_localUnitPart L e x)

theorem uOv_spec (e : L.Emb) (x : (L.K (L.pl e))ˣ) : algebraMap O E (integralUnitPart L e x) = L.τ e (localUnitPart L (L.pl e) x : L.K (L.pl e)) :=
  Classical.choose_spec (exists_algebraMap_eq_localUnitPart L e x)

include hinj in
theorem uOv_mul (e : L.Emb) (x y : (L.K (L.pl e))ˣ) : integralUnitPart L e (x * y) = integralUnitPart L e x * integralUnitPart L e y :=
  hinj (by rw [map_mul, uOv_spec, uOv_spec, uOv_spec, localUnitPart_mul, Units.val_mul, map_mul])

include hinj in
theorem uOv_one (e : L.Emb) : integralUnitPart L e 1 = 1 :=
  hinj (by rw [uOv_spec, localUnitPart_one, Units.val_one, map_one, map_one])

def integralUnitPartHom (e : L.Emb) : (L.K (L.pl e))ˣ →* Oˣ where
  toFun x := ⟨integralUnitPart L e x, integralUnitPart L e x⁻¹, by rw [← uOv_mul L hinj, mul_inv_cancel, uOv_one L hinj],
    by rw [← uOv_mul L hinj, inv_mul_cancel, uOv_one L hinj]⟩
  map_one' := Units.ext (uOv_one L hinj e)
  map_mul' x y := Units.ext (uOv_mul L hinj e x y)

theorem algebraMap_integralUnitPartHom (e : L.Emb) (x : (L.K (L.pl e))ˣ) :
    algebraMap O E (integralUnitPartHom L hinj e x : O) = L.τ e (localUnitPart L (L.pl e) x : L.K (L.pl e)) := uOv_spec L e x

theorem tau_dec (e : L.Emb) (x : (L.K (L.pl e))ˣ) :
    L.τ e (x : L.K (L.pl e)) = L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) ^ uniformizerValuation L (L.pl e) x * algebraMap O E (integralUnitPartHom L hinj e x : O) := by
  conv_lhs => rw [eq_zpow_mul_localUnitPart L _ x]
  rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, algebraMap_integralUnitPartHom]

theorem tau_ne (e : L.Emb) : L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) ≠ 0 :=
  (map_ne_zero (L.τ e)).2 (L.ϖ (L.pl e)).ne_zero

include hinj in
theorem eq_zero_of_uniformizer_zpow_eq_unit (e : L.Emb) {d : ℤ} {w : Oˣ} (h : L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) ^ d = algebraMap O E (w : O)) : d = 0 := by
  obtain ⟨π, hπ⟩ := RingHom.mem_range.1 (L.τint e _ (L.mem (L.pl e)).1)
  have hnu := L.τϖ e π hπ
  have key : ∀ (n : ℕ) (w : Oˣ), L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) ^ n = algebraMap O E (w : O) → n = 0 := by
    intro n w hw
    rw [← hπ, ← map_pow] at hw
    have hu : IsUnit (π ^ n) := by rw [hinj hw]; exact w.isUnit
    by_contra hn
    exact hnu ((isUnit_pow_iff hn).1 hu)
  rcases Int.eq_nat_or_neg d with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast] at h; simp [key n w h]
  · rw [zpow_neg, zpow_natCast, inv_eq_iff_eq_inv, ← map_units_inv] at h
    simp [key n w⁻¹ h]

include hinj in
theorem tw_uniq (e : L.Emb) {k k' : ℤ} {a a' : Oˣ}
    (h : L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) ^ k * algebraMap O E (a : O) = L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) ^ k' * algebraMap O E (a' : O)) :
    k = k' ∧ a = a' := by
  have ht := tau_ne L e
  have ha : algebraMap O E (a : O) ≠ 0 := (a.isUnit.map (algebraMap O E)).ne_zero
  have hd : L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) ^ (k - k') = algebraMap O E ((a' * a⁻¹ : Oˣ) : O) := by
    rw [zpow_sub₀ ht, Units.val_mul, map_mul, map_units_inv]
    field_simp
    linear_combination h
  have hk : k = k' := by have := eq_zero_of_uniformizer_zpow_eq_unit L hinj e hd; omega
  subst hk
  refine ⟨rfl, Units.ext (hinj ?_)⟩
  exact mul_left_cancel₀ (zpow_ne_zero _ ht) h
end uo

end PhiModuleTheory.UniformizerExponentUniqueness
end
end
section

open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.BlockUnipotentDecomposition
open Classicality Classicality.BruhatCellStatements PhiModuleTheory.LeviMonomialWeight PhiModuleTheory.BlockLUDecomposition PhiModuleTheory.LowerLeftBlockVanishing PhiModuleTheory.UniformizerExponentUniqueness Matrix

section gen
theorem unitriangularMatrix_map {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) {n : ℕ} (y : {x : Fin n × Fin n // x.1 < x.2} → S) :
    (upperUnipotentMatrix y).map f = upperUnipotentMatrix (fun x => f (y x)) := by
  ext i j; simp only [upperUnipotentMatrix, map_apply, of_apply]; split_ifs <;> simp

theorem unitriangularMatrix_apply_of_lt {S : Type} [CommRing S] {n : ℕ} (y : {x : Fin n × Fin n // x.1 < x.2} → S) {i j : Fin n} (h : i < j) :
    upperUnipotentMatrix y i j = y ⟨(i, j), h⟩ := by simp [upperUnipotentMatrix, h]

theorem upperUnitriangular_unitriangularMatrix {T : Type} [Field T] {n : ℕ} (y : {x : Fin n × Fin n // x.1 < x.2} → T) : UpUni (upperUnipotentMatrix y) :=
  ⟨fun i j hji => by simp [upperUnipotentMatrix, not_lt_of_gt hji, ne_of_gt hji], fun i => by simp [upperUnipotentMatrix]⟩

theorem orientedBlock_mul {K : Type} [Field K] {m : ℕ} (ov : Bool) (A B : Matrix (Fin (2 * m)) (Fin (2 * m)) K) (b b' : Bool) :
    (A * B).submatrix (cellBlockPosition m ov b) (cellBlockPosition m ov b') = A.submatrix (cellBlockPosition m ov b) (cellBlockPosition m ov false) * B.submatrix (cellBlockPosition m ov false) (cellBlockPosition m ov b') +
      A.submatrix (cellBlockPosition m ov b) (cellBlockPosition m ov true) * B.submatrix (cellBlockPosition m ov true) (cellBlockPosition m ov b') := by
  ext i j
  simp only [submatrix_apply, mul_apply, Matrix.add_apply]
  rw [sum_eq_sum_orientedPosition m ov]; simp [add_comm]
end gen

section ext
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
  (m : ℕ) (o : L.V → Bool)

def extendByZeroFromLevi (y₀ : L.dbl.Var m → O) : L.Var (2 * m) → O := Function.extend (leviVariable L m o) y₀ 0

theorem extendByZeroFromLevi_leviVariable (y₀ : L.dbl.Var m → O) (x : L.dbl.Var m) : extendByZeroFromLevi L m o y₀ (leviVariable L m o x) = y₀ x :=
  (leviVariable_injective L m o).extend_apply _ _ _

theorem orientedPosition_lt_iff (ov b : Bool) (i : Fin m) : ((cellBlockPosition m ov b i : Fin (2 * m)) : ℕ) < m ↔ (if ov then b else !b) = false :=
  posB_lt_m m _ i

theorem unitriangular_extendByZeroFromLevi_offDiagBlock (y₀ : L.dbl.Var m → O) (e : L.Emb) (b b' : Bool) (hb : b ≠ b') :
    (upperUnipotentMatrix fun x => extendByZeroFromLevi L m o y₀ (e, x)).submatrix (cellBlockPosition m (o (L.pl e)) b) (cellBlockPosition m (o (L.pl e)) b') = 0 := by
  ext i j
  simp only [submatrix_apply, upperUnipotentMatrix, of_apply, Matrix.zero_apply]
  split_ifs with h1 h2
  · refine Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => ?_
    have := (mem_range_leviVariable_iff L m o _).1 ⟨x, hx⟩
    simp only [orientedPosition_lt_iff] at this
    cases o (L.pl e) <;> cases b <;> cases b' <;> simp_all
  · have := (orientedPosition_bijective m (o (L.pl e))).1 (a₁ := (b, i)) (a₂ := (b', j)) h2
    simp_all
  · rfl

theorem unitriangular_extendByZeroFromLevi_diagBlock (y₀ : L.dbl.Var m → O) (e : L.Emb) (b : Bool) :
    (upperUnipotentMatrix fun x => extendByZeroFromLevi L m o y₀ (e, x)).submatrix (cellBlockPosition m (o (L.pl e)) b) (cellBlockPosition m (o (L.pl e)) b) =
      upperUnipotentMatrix fun x => y₀ ((e, b), x) := by
  ext i j
  simp only [submatrix_apply, upperUnipotentMatrix, of_apply]
  by_cases hij : i < j
  · rw [dif_pos (orientedPosition_lt_of_lt m _ b hij), dif_pos hij]
    exact extendByZeroFromLevi_leviVariable L m o y₀ ((e, b), ⟨(i, j), hij⟩)
  · rw [dif_neg (fun h => hij ((StrictMono.lt_iff_lt (fun _ _ h => orientedPosition_lt_of_lt m (o (L.pl e)) b h)).1 h)), dif_neg hij]
    simp only [(strictMono_orientedPosition m (o (L.pl e)) b).injective.eq_iff]
end ext
section cmp
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
  (m : ℕ) (o : L.V → Bool) (hinj : Function.Injective (algebraMap O E))

theorem lowerTriangular_of_diag_eq_zpow_mul_unit (e : L.Emb) {n : ℕ} (b : Matrix (Fin n) (Fin n) E) (k : Fin n → ℤ) (u : Fin n → Oˣ) (h1 : ∀ i j, i < j → b i j = 0)
    (h2 : ∀ i, b i i = L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) ^ k i * algebraMap O E (u i : O)) : LoTri b :=
  ⟨h1, fun i => by rw [h2]; exact mul_ne_zero (zpow_ne_zero _ (tau_ne L e)) ((u i).isUnit.map (algebraMap O E)).ne_zero⟩

include hinj in
theorem dec_blk (g G2 : L.G (2 * m)) (G1 : L.dbl.G m) (hg : ∀ v, LowerLeftBlockZero (g v).val)
    (hG2 : ∀ v b b' i j, (G2 v).val (cellBlockPosition m (o v) b i) (cellBlockPosition m (o v) b' j) = (g v).val (posB m b i) (posB m b' j))
    (hG1 : ∀ v b i j, (G1 (v, b)).val i j = (g v).val (posB m b i) (posB m b j))
    (y₀ y₀' : L.dbl.Var m → O) (y' : L.Var (2 * m) → O) (u : L.Emb → Fin (2 * m) → Oˣ) (u₀ : L.dbl.Emb → Fin m → Oˣ)
    (hD : LocalDataAtPrime.Dec G2 (extendByZeroFromLevi L m o y₀) y' u) (hD₀ : LocalDataAtPrime.Dec G1 y₀ y₀' u₀) (e : L.Emb) (β : Bool) :
    (∀ x, y' (leviVariable L m o ((e, β), x)) = y₀' ((e, β), x)) ∧ ∀ i, u e (cellBlockPosition m (o (L.pl e)) β i) = u₀ (e, β) i := by
  obtain ⟨b, k, hb1, hb2, hb3⟩ := hD e
  obtain ⟨b₀, k₀, hc1, hc2, hc3⟩ := hD₀ (e, β)
  set A := (G2 (L.pl e)).val.map (L.τ e) with hA
  set nY := (upperUnipotentMatrix fun x => extendByZeroFromLevi L m o y₀ (e, x)).map (algebraMap O E) with hnY
  set N := (upperUnipotentMatrix fun x => y' (e, x)).map (algebraMap O E) with hN
  have hoff : ∀ γ γ', γ ≠ γ' → nY.submatrix (cellBlockPosition m (o (L.pl e)) γ) (cellBlockPosition m (o (L.pl e)) γ') = 0 := by
    intro γ γ' h
    rw [hnY, submatrix_map, unitriangular_extendByZeroFromLevi_offDiagBlock L m o y₀ e γ γ' h]; simp
  have hdg : ∀ γ, nY.submatrix (cellBlockPosition m (o (L.pl e)) γ) (cellBlockPosition m (o (L.pl e)) γ) = (upperUnipotentMatrix fun x => y₀ ((e, γ), x)).map (algebraMap O E) := by
    intro γ; rw [hnY, submatrix_map, unitriangular_extendByZeroFromLevi_diagBlock L m o y₀ e γ]
  have hAd : ∀ γ, A.submatrix (cellBlockPosition m (o (L.pl e)) γ) (cellBlockPosition m (o (L.pl e)) γ) = (G1 (L.pl e, γ)).val.map (L.τ e) := by
    intro γ; ext i j; simp only [hA, submatrix_apply, map_apply, hG2, hG1]
  have hAtf : A.submatrix (cellBlockPosition m (o (L.pl e)) true) (cellBlockPosition m (o (L.pl e)) false) = 0 := by
    ext i j
    have := congrFun (congrFun (hg (L.pl e)) i) j
    simp only [submatrix_apply, Matrix.zero_apply] at this
    simp only [hA, submatrix_apply, map_apply, hG2, this, map_zero, Matrix.zero_apply]
  have c1 : (A * nY).submatrix (cellBlockPosition m (o (L.pl e)) β) (cellBlockPosition m (o (L.pl e)) β) =
      (G1 (L.pl e, β)).val.map (L.τ e) * (upperUnipotentMatrix fun x => y₀ ((e, β), x)).map (algebraMap O E) := by
    rw [orientedBlock_mul]
    cases β
    · rw [hoff true false (by decide), mul_zero, add_zero, hdg, hAd]
    · rw [hoff false true (by decide), mul_zero, zero_add, hdg, hAd]
  have c2 : (A * nY).submatrix (cellBlockPosition m (o (L.pl e)) true) (cellBlockPosition m (o (L.pl e)) false) = 0 := by
    rw [orientedBlock_mul, hAtf, zero_mul, zero_add, hoff true false (by decide), mul_zero]
  have uN : UpUni N := by rw [hN, unitriangularMatrix_map]; exact upperUnitriangular_unitriangularMatrix _
  have lB : LoTri b := lowerTriangular_of_diag_eq_zpow_mul_unit L e b k (u e) hb1 hb2
  have lB₀ : LoTri b₀ := lowerTriangular_of_diag_eq_zpow_mul_unit L e b₀ k₀ (u₀ (e, β)) hc1 hc2
  have hM : ∃ b₁, (N * b).submatrix (posB m b₁) (posB m (!b₁)) = 0 := by
    rw [← hb3]
    revert c2
    cases o (L.pl e)
    · exact fun c2 => ⟨false, c2⟩
    · exact fun c2 => ⟨true, c2⟩
  obtain ⟨b₁, hb₁⟩ := hM
  have hNB : (N * b).submatrix (cellBlockPosition m (o (L.pl e)) β) (cellBlockPosition m (o (L.pl e)) β) = N.submatrix (cellBlockPosition m (o (L.pl e)) β) (cellBlockPosition m (o (L.pl e)) β) * b.submatrix (cellBlockPosition m (o (L.pl e)) β) (cellBlockPosition m (o (L.pl e)) β) :=
    diagBlock_upper_mul_lower uN lB b₁ hb₁ _
  rw [← hb3, c1, hc3] at hNB
  obtain ⟨e1, e2⟩ := upper_mul_lower_unique (upperUnitriangular_diagBlock uN _) (by rw [unitriangularMatrix_map]; exact upperUnitriangular_unitriangularMatrix _) (lowerTriangular_diagBlock lB _) lB₀ hNB.symm
  refine ⟨fun x => hinj ?_, fun i => ?_⟩
  · have h' : N (cellBlockPosition m (o (L.pl e)) β x.1.1) (cellBlockPosition m (o (L.pl e)) β x.1.2) = algebraMap O E (y₀' ((e, β), x)) := by
      have := congrFun (congrFun e1 x.1.1) x.1.2
      simp only [submatrix_apply, map_apply] at this
      rw [unitriangularMatrix_apply_of_lt _ x.2] at this
      exact this
    rw [hN, map_apply, unitriangularMatrix_apply_of_lt _ (orientedPosition_lt_of_lt m _ β x.2)] at h'
    exact h'
  · have := congrFun (congrFun e2 i) i
    simp only [submatrix_apply] at this
    rw [hb2, hc2] at this
    exact (tw_uniq L hinj e this).2
end cmp

end PhiModuleTheory.BlockUnipotentDecomposition
end
end
section

open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.UnitPartProductIdentity
open Classicality Classicality.BruhatCellStatements PhiModuleTheory.LeviMonomialWeight PhiModuleTheory.BlockLUDecomposition PhiModuleTheory.LowerLeftBlockVanishing PhiModuleTheory.UniformizerExponentUniqueness PhiModuleTheory.BlockUnipotentDecomposition Matrix

theorem prod_zpow_eq_zpow_sum_of_ne_zero {E ι : Type} [Field E] {t : E} (ht : t ≠ 0) (s : Finset ι) (k : ι → ℤ) :
    ∏ i ∈ s, t ^ k i = t ^ (∑ i ∈ s, k i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ ht]

section chi
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
  (m : ℕ) (o : L.V → Bool) (hinj : Function.Injective (algebraMap O E))

def shiftB (ov β : Bool) : ℤ := if ov then (if β then (m : ℤ) else -(m : ℤ)) else 0

def detUnitPartCharacter (δ : L.dbl.G m) : Oˣ :=
  ∏ e : L.Emb, ∏ β : Bool, integralUnitPartHom L hinj e (GeneralLinearGroup.det (δ (L.pl e, β))) ^ (-shiftB m (o (L.pl e)) β)

def unitCharacterHom : L.dbl.G m →* Oˣ where
  toFun := detUnitPartCharacter L m o hinj
  map_one' := by simp [detUnitPartCharacter]
  map_mul' x y := by simp only [detUnitPartCharacter, Pi.mul_apply, map_mul, mul_zpow, Finset.prod_mul_distrib]

theorem prod_u₀ (G1 : L.dbl.G m) (y₀ y₀' : L.dbl.Var m → O) (u₀ : L.dbl.Emb → Fin m → Oˣ) (hD₀ : LocalDataAtPrime.Dec G1 y₀ y₀' u₀)
    (e : L.Emb) (β : Bool) : ∏ i, u₀ (e, β) i = integralUnitPartHom L hinj e (GeneralLinearGroup.det (G1 (L.pl e, β))) := by
  obtain ⟨b₀, k₀, hc1, hc2, hc3⟩ := hD₀ (e, β)
  have hd := congrArg Matrix.det hc3
  rw [det_mul, det_mul, unitriangularMatrix_map, unitriangularMatrix_map, det_upperUnitriangular_eq_one (upperUnitriangular_unitriangularMatrix _), det_upperUnitriangular_eq_one (upperUnitriangular_unitriangularMatrix _), mul_one, one_mul,
    det_of_isLowerTriangular b₀ (blockTriangular_of_lowerTriangular (lowerTriangular_of_diag_eq_zpow_mul_unit L e b₀ k₀ _ hc1 hc2))] at hd
  have h1 : ((G1 (L.pl e, β)).val.map (L.τ e)).det = L.τ e ((GeneralLinearGroup.det (G1 (L.pl e, β)) : (L.K (L.pl e))ˣ) : L.K (L.pl e)) := by
    rw [GeneralLinearGroup.val_det_apply, AlgHom.map_det]; rfl
  have h2 : ∏ i, b₀ i i = L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) ^ (∑ i, k₀ i) * algebraMap O E ((∏ i, u₀ (e, β) i : Oˣ) : O) := by
    simp only [hc2]
    rw [Finset.prod_mul_distrib, prod_zpow_eq_zpow_sum_of_ne_zero (tau_ne L e), Units.coe_prod, map_prod]
  have := hd.symm.trans h1
  rw [h2, tau_dec L hinj e (GeneralLinearGroup.det (G1 (L.pl e, β)))] at this
  exact (tw_uniq L hinj e this).2
end chi
section uid
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
  (m : ℕ) (o : L.V → Bool) (hinj : Function.Injective (algebraMap O E))

theorem unit_id (u : L.Emb → Fin (2 * m) → Oˣ) (u₀ : L.dbl.Emb → Fin m → Oˣ) (δ' : L.dbl.G m) (β η : L.Emb → Fin (2 * m) → ℤ) (r : ℕ)
    (hu : ∀ e b i, u e (cellBlockPosition m (o (L.pl e)) b i) = u₀ (e, b) i)
    (hp : ∀ e b, ∏ i, u₀ (e, b) i = integralUnitPartHom L hinj e (GeneralLinearGroup.det (δ' (L.pl e, b)))) :
    (∏ e, ∏ i, u e i ^ (β e i + p * r * η e i) : Oˣ) =
      detUnitPartCharacter L m o hinj δ' * ∏ e, ∏ i, u₀ e i ^ (wtG o β m e i + p * r * wtG o η 0 e i) := by
  have key : ∀ e b, ∏ i, u₀ (e, b) i ^ (wtG o β m (e, b) i + p * r * wtG o η 0 (e, b) i) =
      (∏ i, u e (cellBlockPosition m (o (L.pl e)) b i) ^ (β e (cellBlockPosition m (o (L.pl e)) b i) + p * r * η e (cellBlockPosition m (o (L.pl e)) b i))) *
        integralUnitPartHom L hinj e (GeneralLinearGroup.det (δ' (L.pl e, b))) ^ (shiftB m (o (L.pl e)) b) := by
    intro e b
    rw [← hp, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hu, ← _root_.zpow_add]
    congr 1
    simp only [wtG, shiftB]
    split_ifs <;> ring
  rw [detUnitPartCharacter, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [prod_eq_prod_orientedPosition m (o (L.pl e)), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [key, _root_.zpow_neg]
  exact (inv_mul_eq_iff_eq_mul.2 (mul_comm _ _)).symm
end uid

end PhiModuleTheory.UnitPartProductIdentity
end
end
section

open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.UnitCharacterOnIwahori
open Classicality Classicality.BruhatCellStatements PhiModuleTheory.LeviMonomialWeight PhiModuleTheory.BlockLUDecomposition PhiModuleTheory.LowerLeftBlockVanishing PhiModuleTheory.UniformizerExponentUniqueness PhiModuleTheory.BlockUnipotentDecomposition PhiModuleTheory.UnitPartProductIdentity Matrix

theorem det_mem {K : Type} [Field K] (S : ValuationSubring K) {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (h : ∀ i j, M i j ∈ S) :
    M.det ∈ S := by
  rw [det_apply]
  refine sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (prod_mem fun i _ => h _ _) _

section tor
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
  (m : ℕ) (o : L.V → Bool) (hinj : Function.Injective (algebraMap O E))

theorem det_tor (a : L.V → Fin m → ℤ) (v : L.V) : GeneralLinearGroup.det (L.tor a v) = L.ϖ v ^ (∑ i, a v i) := by
  refine Units.ext ?_
  rw [GeneralLinearGroup.val_det_apply, Units.val_zpow_eq_zpow_val, ← prod_zpow_eq_zpow_sum_of_ne_zero (L.ϖ v).ne_zero]
  simp [LocalDataAtPrime.tor, det_diagonal, Units.val_zpow_eq_zpow_val]

theorem integralUnitPartHom_uniformizer_zpow (e : L.Emb) (k : ℤ) : integralUnitPartHom L hinj e (L.ϖ (L.pl e) ^ k) = 1 :=
  Units.ext (hinj (by rw [algebraMap_integralUnitPartHom, localUnitPart_uniformizer_zpow]; simp))

theorem detUnitPartCharacter_torus (a : L.dbl.V → Fin m → ℤ) : detUnitPartCharacter L m o hinj (L.dbl.tor a) = 1 := by
  refine Finset.prod_eq_one fun e _ => Finset.prod_eq_one fun β _ => ?_
  rw [det_tor L.dbl m a (L.pl e, β)]
  exact (congrArg (· ^ _) (integralUnitPartHom_uniformizer_zpow L hinj e _)).trans (one_zpow _)
end tor

section iw
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
  (m : ℕ) (o : L.V → Bool) (hinj : Function.Injective (algebraMap O E))

theorem det_mem_and_inv_mem_of_mem_iwahori {N : ℕ} {g : L.G N} (hg : g ∈ L.SemilocalIwahoriSubgroup N) (v : L.V) :
    ((GeneralLinearGroup.det (g v) : (L.K v)ˣ) : L.K v) ∈ L.Ov v ∧
      (((GeneralLinearGroup.det (g v))⁻¹ : (L.K v)ˣ) : L.K v) ∈ L.Ov v := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    refine ⟨?_, ?_⟩
    · rw [GeneralLinearGroup.val_det_apply]; exact det_mem _ _ fun i j => (hx v i j).1
    · rw [← map_inv, GeneralLinearGroup.val_det_apply]; exact det_mem _ _ fun i j => (hx v i j).2.1
  | one => simp
  | mul x y _ _ hx hy =>
    simp only [Pi.mul_apply, map_mul, mul_inv, Units.val_mul]
    exact ⟨mul_mem hx.1 hy.1, mul_mem hx.2 hy.2⟩
  | inv x _ hx =>
    simp only [Pi.inv_apply, map_inv, inv_inv]
    exact ⟨hx.2, hx.1⟩
end iw
section chi
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] [Algebra ℤ_[p] O]
  (L : LocalDataAtPrime p O E) (m : ℕ) (o : L.V → Bool) (hinj : Function.Injective (algebraMap O E))

omit [Algebra ℤ_[p] O] in
theorem alg_zpow (u : Oˣ) (n : ℤ) : algebraMap O E ((u ^ n : Oˣ) : O) = (algebraMap O E (u : O)) ^ n := by
  show ((algebraMap O E : O →* E) ((u ^ n : Oˣ) : O)) = ((algebraMap O E : O →* E) (u : O)) ^ n
  rw [← Units.coe_map, ← Units.coe_map, map_zpow, Units.val_zpow_eq_zpow_val]

omit [Algebra ℤ_[p] O] in
theorem algebraMap_detUnitPartCharacter_of_mem_iwahori (δ : L.dbl.G m) (hδ : δ ∈ L.dbl.SemilocalIwahoriSubgroup m) :
    algebraMap O E (detUnitPartCharacter L m o hinj δ : O) =
      ∏ e, ∏ β : Bool, (L.τ e ((δ (L.pl e, β)).val.det)) ^ (-shiftB m (o (L.pl e)) β) := by
  simp only [detUnitPartCharacter, Units.coe_prod, map_prod, alg_zpow, algebraMap_integralUnitPartHom]
  refine Finset.prod_congr rfl fun e _ => Finset.prod_congr rfl fun β _ => ?_
  have h := det_mem_and_inv_mem_of_mem_iwahori L.dbl hδ (L.pl e, β)
  rw [localUnitPart_of_unit L (L.pl e) _ h.1 h.2, GeneralLinearGroup.val_det_apply]

theorem algebraMap_mul_detUnitPartCharacter_eq_one (hcmp : ∀ x : ℤ_[p], algebraMap O E (algebraMap ℤ_[p] O x) = algebraMap ℚ_[p] E x) (c : ℤ_[p])
    (δ : L.dbl.G m) (hδ : δ ∈ L.dbl.SemilocalIwahoriSubgroup m)
    (h : (c : ℚ_[p]) * ∏ v ∈ Finset.univ.filter (fun v => o v),
      (Algebra.norm ℚ_[p] (δ (v, false)).val.det ^ m * (Algebra.norm ℚ_[p] (δ (v, true)).val.det)⁻¹ ^ m) = 1) :
    algebraMap ℤ_[p] O c * (detUnitPartCharacter L m o hinj δ : O) = 1 := by
  apply hinj
  rw [map_mul, map_one, hcmp, algebraMap_detUnitPartCharacter_of_mem_iwahori L m o hinj δ hδ]
  have nf : ∀ v b, algebraMap ℚ_[p] E (Algebra.norm ℚ_[p] (δ (v, b)).val.det) =
      ∏ e ∈ Finset.univ.filter (L.pl · = v), L.τ e (δ (L.pl e, b)).val.det := fun v b => L.nrm v (fun w => (δ (w, b)).val.det)
  have hN := congrArg (algebraMap ℚ_[p] E) h
  rw [map_mul, map_one, map_prod] at hN
  simp only [map_mul, map_pow, map_inv₀, nf] at hN
  have key : ∏ e, ∏ β : Bool, (L.τ e ((δ (L.pl e, β)).val.det)) ^ (-shiftB m (o (L.pl e)) β) =
      ∏ v ∈ Finset.univ.filter (fun v => o v), ((∏ e ∈ Finset.univ.filter (L.pl · = v), L.τ e (δ (L.pl e, false)).val.det) ^ m *
        (∏ e ∈ Finset.univ.filter (L.pl · = v), L.τ e (δ (L.pl e, true)).val.det)⁻¹ ^ m) := by
    rw [← Finset.prod_fiberwise Finset.univ L.pl, Finset.prod_filter]
    refine Finset.prod_congr rfl fun v _ => ?_
    split_ifs with hv
    · rw [← Finset.prod_pow, ← Finset.prod_inv_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e he => ?_
      have hov : o (L.pl e) = true := by rw [(Finset.mem_filter.1 he).2]; exact hv
      simp only [shiftB, hov, Fintype.prod_bool, if_true, Bool.false_eq_true, if_false, _root_.zpow_neg, zpow_natCast, inv_pow, inv_inv]
      ring
    · refine Finset.prod_eq_one fun e he => ?_
      have hov : o (L.pl e) = false := by rw [(Finset.mem_filter.1 he).2]; simpa using hv
      simp [shiftB, hov]
  rw [key]; exact hN
end chi

end PhiModuleTheory.UnitCharacterOnIwahori
end
end
section

open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.LeviMonomialRestriction
open Classicality Classicality.BruhatCellStatements PhiModuleTheory.LeviMonomialWeight PhiModuleTheory.BlockLUDecomposition PhiModuleTheory.LowerLeftBlockVanishing PhiModuleTheory.UniformizerExponentUniqueness PhiModuleTheory.BlockUnipotentDecomposition PhiModuleTheory.UnitPartProductIdentity PhiModuleTheory.UnitCharacterOnIwahori

section mono
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
  (m : ℕ) (o : L.V → Bool)

theorem mono_lev (y : L.Var (2 * m) → O) (l : L.dbl.MonomialExponent m) :
    (leviMonomial L m o l).prod (fun x k => y x ^ k) = l.prod (fun x k => y (leviVariable L m o x) ^ k) :=
  Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem mono_out (y₀ : L.dbl.Var m → O) (l : L.MonomialExponent (2 * m)) (hl : l ∉ Set.range (leviMonomial L m o)) :
    l.prod (fun x k => extendByZeroFromLevi L m o y₀ x ^ k) = 0 := by
  have : ¬ (l.support : Set (L.Var (2 * m))) ⊆ Set.range (leviVariable L m o) := fun hs =>
    hl ⟨_, Finsupp.mapDomain_comapDomain (leviVariable L m o) (leviVariable_injective L m o) l hs⟩
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.1 this
  refine Finset.prod_eq_zero hx ?_
  have h0 : extendByZeroFromLevi L m o y₀ x = 0 := Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hx' ⟨a, ha⟩
  show extendByZeroFromLevi L m o y₀ x ^ l x = 0
  rw [h0, zero_pow (Finsupp.mem_support_iff.1 hx)]

theorem mono_ext (y₀ : L.dbl.Var m → O) (l : L.dbl.MonomialExponent m) :
    (leviMonomial L m o l).prod (fun x k => extendByZeroFromLevi L m o y₀ x ^ k) = l.prod (fun x k => y₀ x ^ k) := by
  rw [mono_lev]; simp only [extendByZeroFromLevi_leviVariable]

theorem ev_C (ev : PowerSeries O →ₐ[O] O) (x : O) : ev (PowerSeries.C x) = x := by
  have : PowerSeries.C x = algebraMap O (PowerSeries O) x := by rw [PowerSeries.algebraMap_apply]; rfl
  rw [this, AlgHom.commutes]; rfl
end mono
section res
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
  (m : ℕ) (o : L.V → Bool) (hinj : Function.Injective (algebraMap O E))

theorem sum_lev (y₀ : L.dbl.Var m → O) (f : L.MonomialExponent (2 * m) → O) (S : Finset (L.dbl.MonomialExponent m)) (S' : Finset (L.MonomialExponent (2 * m)))
    (h1 : ∀ l ∈ S, leviMonomial L m o l ∈ S') (h2 : ∀ l, leviMonomial L m o l ∈ S' → l ∈ S) :
    ∑ l ∈ S', f l * l.prod (fun x k => extendByZeroFromLevi L m o y₀ x ^ k) = ∑ l ∈ S, f (leviMonomial L m o l) * l.prod (fun x k => y₀ x ^ k) := by
  have e1 : ∑ l ∈ S, f (leviMonomial L m o l) * l.prod (fun x k => y₀ x ^ k) =
      ∑ l ∈ S.image (leviMonomial L m o), f l * l.prod (fun x k => extendByZeroFromLevi L m o y₀ x ^ k) := by
    rw [Finset.sum_image (fun a _ b _ h => leviMonomial_injective L m o h)]
    simp only [mono_ext]
  rw [e1]
  symm
  refine Finset.sum_subset (fun l hl => ?_) (fun l hl hn => ?_)
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hl; exact h1 a ha
  · by_cases hr : l ∈ Set.range (leviMonomial L m o)
    · obtain ⟨a, rfl⟩ := hr; exact absurd (Finset.mem_image_of_mem _ (h2 a hl)) hn
    · rw [mono_out L m o y₀ l hr, mul_zero]

theorem res_id {ϖ : O} {C : ℕ} (hPI : ∀ (J : Type) [Fintype J] (c : (J →₀ ℕ) → PowerSeries O),
      (∀ R : ℕ, {l | ¬ PowerSeries.C ϖ ^ R ∣ c l}.Finite) →
      (∀ (y : J → O) (ev : PowerSeries O →ₐ[O] O) (r : ℕ), ev PowerSeries.X = p * r → ∀ R : ℕ, ∃ S₀ : Finset (J →₀ ℕ), ∀ S ⊇ S₀,
        ϖ ^ R ∣ ∑ l ∈ S, ev (c l) * l.prod fun x k => y x ^ k) → ∀ l, c l = 0)
    {Δ : Submonoid (L.G (2 * m))} {Δ' : Submonoid (L.dbl.G m)} (β η : L.Emb → Fin (2 * m) → ℤ)
    (𝔞 : MonoidActionMatrices (PowerSeries O) Δ (L.MonomialExponent (2 * m)) (PowerSeries.C ϖ) LocalDataAtPrime.deg C)
    (𝔟 : MonoidActionMatrices (PowerSeries O) Δ' (L.dbl.MonomialExponent m) (PowerSeries.C ϖ) LocalDataAtPrime.deg C)
    (h𝔞 : LocalDataAtPrime.Pts β η 𝔞) (h𝔟 : LocalDataAtPrime.Pts (wtG o β m) (wtG o η 0) 𝔟) (δ : Δ) (δ' : Δ') (g : L.G (2 * m)) (hg : ∀ v, LowerLeftBlockZero (g v).val)
    (hG2 : ∀ v b b' i j, ((δ : L.G (2 * m)) v).val (cellBlockPosition m (o v) b i) (cellBlockPosition m (o v) b' j) = (g v).val (posB m b i) (posB m b' j))
    (hG1 : ∀ v b i j, ((δ' : L.dbl.G m) (v, b)).val i j = (g v).val (posB m b i) (posB m b j)) (j l : L.dbl.MonomialExponent m) :
    𝔞.a δ (leviMonomial L m o j) (leviMonomial L m o l) = PowerSeries.C (detUnitPartCharacter L m o hinj δ' : O) * 𝔟.a δ' j l := by
  revert l
  have key := hPI (L.dbl.Var m) (fun l => 𝔞.a δ (leviMonomial L m o j) (leviMonomial L m o l) - PowerSeries.C (detUnitPartCharacter L m o hinj δ' : O) * 𝔟.a δ' j l)
    ?_ ?_
  · exact fun l => sub_eq_zero.1 (key l)
  · intro R
    refine (𝔟.fin (LocalDataAtPrime.deg j + C * R)).subset fun l hl => ?_
    simp only [Set.mem_ofPred_eq] at hl ⊢
    by_contra hd
    apply hl
    exact dvd_sub (𝔞.bnd δ _ _ R (by rw [deg_leviMonomial, deg_leviMonomial]; omega)) (dvd_mul_of_dvd_right (𝔟.bnd δ' j l R (by omega)) _)
  · intro y₀ ev r hev R
    refine ⟨(𝔟.fin (LocalDataAtPrime.deg j + C * R)).toFinset, fun S hS => ?_⟩
    obtain ⟨y', u, hD, hP⟩ := h𝔞 δ (extendByZeroFromLevi L m o y₀)
    obtain ⟨y₀', u₀, hD₀, hP₀⟩ := h𝔟 δ' y₀
    have hb := dec_blk L m o hinj g δ δ' hg hG2 hG1 y₀ y₀' y' u u₀ hD hD₀
    have hy : ∀ x, y' (leviVariable L m o x) = y₀' x := fun x => (hb x.1.1 x.1.2).1 x.2
    have hU := unit_id L m o hinj u u₀ δ' β η r (fun e b => (hb e b).2) (fun e b => prod_u₀ L m hinj δ' y₀ y₀' u₀ hD₀ e b)
    have hA := hP ev r hev (leviMonomial L m o j) R (S.image (leviMonomial L m o) ∪ (𝔞.fin (LocalDataAtPrime.deg (leviMonomial L m o j) + C * R)).toFinset)
      (fun l hl => Finset.mem_union_right _ (by simpa using hl))
    have hB := hP₀ ev r hev j R S (fun l hl => hS (by simpa using hl))
    rw [sum_lev L m o y₀ (fun l => ev (𝔞.a δ (leviMonomial L m o j) l)) S _ (fun l hl => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hl))
      (fun l hl => ?_), mono_lev] at hA
    · simp only [hy, hU, Units.val_mul] at hA
      simp only [map_sub, map_mul, ev_C, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      have := dvd_sub hA (dvd_mul_of_dvd_right hB (detUnitPartCharacter L m o hinj δ' : O))
      convert this using 1
      ring
    · rcases Finset.mem_union.1 hl with h | h
      · obtain ⟨a, ha, hal⟩ := Finset.mem_image.1 h
        rw [← leviMonomial_injective L m o hal]; exact ha
      · apply hS
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, deg_leviMonomial] at h ⊢
        exact h
end res

end PhiModuleTheory.LeviMonomialRestriction
end
end
section

open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace Classicality
open BruhatCellStatements PhiModuleTheory.LeviMonomialWeight PhiModuleTheory.BlockLUDecomposition PhiModuleTheory.LowerLeftBlockVanishing PhiModuleTheory.UniformizerExponentUniqueness PhiModuleTheory.BlockUnipotentDecomposition PhiModuleTheory.UnitPartProductIdentity PhiModuleTheory.UnitCharacterOnIwahori PhiModuleTheory.LeviMonomialRestriction

theorem mainCellWeightZeroRestriction_holds : T.MainCellWeightZeroRestriction := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hOk m ρ Γ Γ' σt σ _ _ π s ιP Pt PG ex a₀ o mm hS c₀ hc₀ C β η 𝔞 h𝔞 hPI hLI 𝔟 h𝔟 pr hpr
    Q hQι hQK hQΔ hQt φ hφ Pw hPwι hPwK hPwΔ hPwt φ₀ hφ₀ χ hχ ψ hψ
  subst hc₀
  have hinj : Function.Injective (algebraMap O E) := by
    have := hOk.frac; exact IsFractionRing.injective O E
  refine ⟨leviMonomial L m o, (PowerSeries.C : O →+* PowerSeries O).toMonoidHom.comp
    ((Units.coeHom O).comp ((unitCharacterHom L m o hinj).comp Pw.Δ.subtype)), range_leviMonomial L m o, ?_, ?_, ?_⟩
  · intro δ hδ
    have e1 : characterToAlgebra (PowerSeries O) χ δ = PowerSeries.C (algebraMap ℤ_[p] O (χ δ : ℤ_[p])) := by
      simp [characterToAlgebra, PowerSeries.algebraMap_apply]
    have hK : (δ : L.dbl.G m) ∈ L.dbl.SemilocalIwahoriSubgroup m := hS.kg.1 ▸ hδ
    rw [e1]
    show PowerSeries.C _ * PowerSeries.C (detUnitPartCharacter L m o hinj (δ : L.dbl.G m) : O) = 1
    rw [← map_mul, algebraMap_mul_detUnitPartCharacter_eq_one L m o hinj hOk.cmp _ _ hK (hχ δ hδ), map_one]
  · intro a
    show PowerSeries.C (detUnitPartCharacter L m o hinj (Pw.t a : L.dbl.G m) : O) = 1
    rw [hPwt a, detUnitPartCharacter_torus]; simp
  · refine ⟨leviMonomial_injective L m o, deg_leviMonomial L m o, fun δ j l => ?_⟩
    rw [res_id L m o hinj (hPI p O E ϖ L hOk) β η 𝔞 𝔟 h𝔞 h𝔟 (φ δ) (ψ (φ₀ δ)) (((δ : L.Par m) : L.G (2 * m)))
      (fun v => lowerLeftBlockZero_of_mem_parabolic L m (δ : L.Par m).2 v)
      (fun v b b' i j => by rw [hφ δ]; exact cj_cO_apply_posW L m o (δ : L.Par m) v b b' i j)
      (fun v b i j => by rw [hψ, hφ₀]; exact hpr (δ : L.Par m) (v, b) i j) j l, hψ]
    rfl
end Classicality
end
end
section

open scoped Classical

noncomputable section
namespace PhiModuleTheory.CosetRepresentativeSystem
variable {Γ 𝒢 σ : Type} [Group Γ] [Group 𝒢] (P : Classicality.HeckeMonoidDatum Γ 𝒢 σ)

def IsHeckeCosetRepresentativeSystem (a : σ) (S : Finset P.Δ) : Prop :=
  (∀ x ∈ S, ∃ k ∈ P.K, ∃ k' ∈ P.K, (x : 𝒢) = k * P.t a * k') ∧
    ∀ k ∈ P.K, ∃! x, x ∈ S ∧ (x : 𝒢)⁻¹ * (k * P.t a) ∈ P.K

theorem sys_rep (a : σ) : IsHeckeCosetRepresentativeSystem P a (P.rep a) := ⟨P.dc a, P.uniq a⟩

theorem sys_uniq {a : σ} {S : Finset P.Δ} (hS : IsHeckeCosetRepresentativeSystem P a S) (g : P.Δ)
    (hg : ∃ k ∈ P.K, ∃ k' ∈ P.K, (g : 𝒢) = k * P.t a * k') : ∃! x, x ∈ S ∧ (x : 𝒢)⁻¹ * g ∈ P.K := by
  obtain ⟨k, hk, k', hk', e⟩ := hg
  refine (existsUnique_congr fun y => and_congr_right fun _ => ?_).1 (hS.2 k hk)
  rw [e, show (y : 𝒢)⁻¹ * (k * P.t a * k') = (y : 𝒢)⁻¹ * (k * P.t a) * k' by group]
  exact (Subgroup.mul_mem_cancel_right _ hk').symm

def cosetRepresentativeIn₂ (S : Finset P.Δ) (g : P.Δ) : P.Δ :=
  if h : ∃ x, x ∈ S ∧ (x : 𝒢)⁻¹ * g ∈ P.K then h.choose else g

theorem cosetRepresentativeIn_spec₂ {a : σ} {S : Finset P.Δ} (hS : IsHeckeCosetRepresentativeSystem P a S) (g : P.Δ)
    (hg : ∃ k ∈ P.K, ∃ k' ∈ P.K, (g : 𝒢) = k * P.t a * k') : cosetRepresentativeIn₂ P S g ∈ S ∧ ((cosetRepresentativeIn₂ P S g : P.Δ) : 𝒢)⁻¹ * g ∈ P.K := by
  have h := (sys_uniq P hS g hg).exists
  rw [cosetRepresentativeIn₂, dif_pos h]
  exact h.choose_spec

theorem cosetRepresentativeIn_cosetRepresentativeIn {a : σ} {S S' : Finset P.Δ} (hS : IsHeckeCosetRepresentativeSystem P a S) (hS' : IsHeckeCosetRepresentativeSystem P a S') (x : P.Δ) (hx : x ∈ S) :
    cosetRepresentativeIn₂ P S (cosetRepresentativeIn₂ P S' x) = x := by
  have h1 := cosetRepresentativeIn_spec₂ P hS' x (hS.1 x hx)
  have h2 := cosetRepresentativeIn_spec₂ P hS _ (hS'.1 _ h1.1)
  refine (sys_uniq P hS x (hS.1 x hx)).unique ⟨h2.1, ?_⟩ ⟨hx, ?_⟩
  · have := mul_mem h2.2 h1.2
    rwa [show ((cosetRepresentativeIn₂ P S (cosetRepresentativeIn₂ P S' x) : P.Δ) : 𝒢)⁻¹ * ((cosetRepresentativeIn₂ P S' x : P.Δ) : 𝒢) * (((cosetRepresentativeIn₂ P S' x : P.Δ) : 𝒢)⁻¹ * x) =
      ((cosetRepresentativeIn₂ P S (cosetRepresentativeIn₂ P S' x) : P.Δ) : 𝒢)⁻¹ * x by group] at this
  · rw [inv_mul_cancel]; exact P.K.one_mem

theorem sum_sys {X : Type} [AddCommMonoid X] {a : σ} {S S' : Finset P.Δ} (hS : IsHeckeCosetRepresentativeSystem P a S) (hS' : IsHeckeCosetRepresentativeSystem P a S')
    (T : P.Δ → X) (hT : ∀ x y : P.Δ, (x : 𝒢)⁻¹ * y ∈ P.K → T y = T x) : ∑ x ∈ S, T x = ∑ x ∈ S', T x := by
  refine Finset.sum_nbij' (cosetRepresentativeIn₂ P S') (cosetRepresentativeIn₂ P S) (fun x hx => (cosetRepresentativeIn_spec₂ P hS' x (hS.1 x hx)).1)
    (fun x hx => (cosetRepresentativeIn_spec₂ P hS x (hS'.1 x hx)).1) (fun x hx => cosetRepresentativeIn_cosetRepresentativeIn P hS hS' x hx)
    (fun x hx => cosetRepresentativeIn_cosetRepresentativeIn P hS' hS x hx) fun x hx => ?_
  exact hT _ _ (cosetRepresentativeIn_spec₂ P hS' x (hS.1 x hx)).2
end PhiModuleTheory.CosetRepresentativeSystem
end
end
section

open ChangeOfWeight Classicality CategoryTheory
open scoped Classical

noncomputable section
namespace PhiModuleTheory.PairDatumComparison
open PhiModuleTheory.CosetRepresentativeSystem
variable {A R Γ 𝒢 𝒢' σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [Group 𝒢']
  (P : HeckeMonoidDatum Γ 𝒢 σ) (P' : HeckeMonoidDatum Γ 𝒢' σ) (α : 𝒢' ≃* 𝒢) (φ : P'.Δ →* P.Δ)

structure DatumTransportCompatible : Prop where
  inclusion_compat : ∀ γ, α (P'.ι γ) = P.ι γ
  levK : ∀ g, α g ∈ P.K ↔ g ∈ P'.K
  coe_phi : ∀ δ, (φ δ : 𝒢) = α δ
  tEq : ∀ a, φ (P'.t a) = P.t a

def finiteModuleRestrict (M : FiniteCoefficientModule A P.Δ) : FiniteCoefficientModule A P'.Δ where
  X := M.X
  fin := M.fin
  act := M.act.comp φ

variable {P P' α φ}

theorem phi_inj (h : DatumTransportCompatible P P' α φ) : Function.Injective φ := fun x y e => Subtype.ext (α.injective (by
  rw [← h.coe_phi, ← h.coe_phi, e]))

theorem phi_symm (h : DatumTransportCompatible P P' α φ) (k : 𝒢) (hk : k ∈ P.K) (hk' : α.symm k ∈ P'.K) :
    φ ⟨α.symm k, P'.le _ hk'⟩ = ⟨k, P.le k hk⟩ := Subtype.ext (by rw [h.coe_phi]; simp)

theorem phi_k (h : DatumTransportCompatible P P' α φ) (k : 𝒢') (hk : k ∈ P'.K) :
    φ ⟨k, P'.le _ hk⟩ = ⟨α k, P.le _ ((h.levK k).2 hk)⟩ := Subtype.ext (by rw [h.coe_phi])

theorem keyEq (h : DatumTransportCompatible P P' α φ) (a : σ) (x : P'.Δ) (k : 𝒢) :
    ((φ x : P.Δ) : 𝒢)⁻¹ * (k * P.t a) = α ((x : 𝒢')⁻¹ * (α.symm k * P'.t a)) := by
  rw [← h.tEq a, h.coe_phi, h.coe_phi]; simp [map_mul, map_inv]

theorem sys_img (h : DatumTransportCompatible P P' α φ) (a : σ) : IsHeckeCosetRepresentativeSystem P a ((P'.rep a).image φ) := by
  refine ⟨fun y hy => ?_, fun k hk => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨k₁, h₁, k₂, h₂, e⟩ := P'.dc a x hx
    refine ⟨α k₁, (h.levK _).2 h₁, α k₂, (h.levK _).2 h₂, ?_⟩
    rw [h.coe_phi, e, map_mul, map_mul, ← h.coe_phi, h.tEq]
  · have hk' : α.symm k ∈ P'.K := (h.levK _).1 (by simpa using hk)
    obtain ⟨x, ⟨hx, hxk⟩, hu⟩ := P'.uniq a _ hk'
    refine ⟨φ x, ⟨Finset.mem_image_of_mem _ hx, by rw [keyEq h]; exact (h.levK _).2 hxk⟩, ?_⟩
    rintro y ⟨hy, hyk⟩
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hy
    rw [keyEq h] at hyk
    rw [hu x' ⟨hx', (h.levK _).1 hyk⟩]
end PhiModuleTheory.PairDatumComparison
end
end
section

open ChangeOfWeight Classicality CategoryTheory
open scoped Classical

noncomputable section
namespace PhiModuleTheory.InducedFunctionTransport
open PhiModuleTheory.CosetRepresentativeSystem PhiModuleTheory.PairDatumComparison
variable {A R Γ 𝒢 𝒢' σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [Group 𝒢']
  {P : HeckeMonoidDatum Γ 𝒢 σ} {P' : HeckeMonoidDatum Γ 𝒢' σ} {α : 𝒢' ≃* 𝒢} {φ : P'.Δ →* P.Δ}
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (M : FiniteCoefficientModule A P.Δ)

def trSq (h : DatumTransportCompatible P P' α φ) : IndS P' F (finiteModuleRestrict P P' φ M) ≃ₗ[R] IndS P F M where
  toFun f := ⟨fun g => f.1 (α.symm g), fun k hk g => by
    have hk' : α.symm k ∈ P'.K := (h.levK _).1 (by simpa using hk)
    have e := f.2 (α.symm k) hk' (α.symm g)
    rw [← map_mul] at e
    refine Eq.trans ?_ e
    show fm F (M.act ⟨k, P.le k hk⟩) _ = fm F (M.act (φ ⟨α.symm k, P'.le _ hk'⟩)) _
    rw [phi_symm h k hk hk']⟩
  invFun f := ⟨fun g => f.1 (α g), fun k hk g => by
    have e := f.2 (α k) ((h.levK k).2 hk) (α g)
    rw [← map_mul] at e
    refine Eq.trans ?_ e
    show fm F (M.act (φ ⟨k, P'.le k hk⟩)) _ = _
    rw [phi_k h k hk]⟩
  map_add' f f' := rfl
  map_smul' c f := rfl
  left_inv f := Subtype.ext (funext fun g => by
    show f.1 (α.symm (α g)) = f.1 g
    rw [α.symm_apply_apply])
  right_inv f := Subtype.ext (funext fun g => by
    show f.1 (α (α.symm g)) = f.1 g
    rw [α.apply_symm_apply])

theorem inducedTransport_heckeOperator (h : DatumTransportCompatible P P' α φ) (a : σ) (f : IndS P' F (finiteModuleRestrict P P' φ M)) :
    trSq F M h (indU P' F (finiteModuleRestrict P P' φ M) a f) = indU P F M a (trSq F M h f) := by
  refine Subtype.ext (funext fun g => ?_)
  show ∑ x ∈ P'.rep a, fm F (M.act (φ x)) (f.1 (α.symm g * x)) =
    ∑ y ∈ P.rep a, fm F (M.act y) (f.1 (α.symm (g * y)))
  rw [← sum_sys P (sys_img h a) (sys_rep P a) (fun y => fm F (M.act y) (f.1 (α.symm (g * y))))
    (fun x y hxy => induced_act_eq_of_coset P F M (trSq F M h f) g x y hxy), Finset.sum_image (fun x _ y _ e => phi_inj h e)]
  refine Finset.sum_congr rfl fun x _ => ?_
  show _ = fm F (M.act (φ x)) (f.1 (α.symm (g * ((φ x : P.Δ) : 𝒢))))
  rw [h.coe_phi, map_mul, α.symm_apply_apply]

theorem inducedTransport_groupAction (h : DatumTransportCompatible P P' α φ) (γ : Γ) (f : IndS P' F (finiteModuleRestrict P P' φ M)) :
    trSq F M h (inducedLeftTranslation P' F (finiteModuleRestrict P P' φ M) γ f) = inducedLeftTranslation P F M γ (trSq F M h f) := by
  refine Subtype.ext (funext fun g => ?_)
  show (F.obj (ModuleCat.of A M.X)).ρ γ (f.1 (P'.ι γ⁻¹ * α.symm g)) =
    (F.obj (ModuleCat.of A M.X)).ρ γ (f.1 (α.symm (P.ι γ⁻¹ * g)))
  rw [map_mul, ← h.inclusion_compat, α.symm_apply_apply]

theorem inducedTransport_symm_heckeOperator (h : DatumTransportCompatible P P' α φ) (a : σ) (f : IndS P F M) :
    (trSq F M h).symm (indU P F M a f) = indU P' F (finiteModuleRestrict P P' φ M) a ((trSq F M h).symm f) := by
  apply (trSq F M h).injective
  rw [LinearEquiv.apply_symm_apply, inducedTransport_heckeOperator, LinearEquiv.apply_symm_apply]

theorem inducedTransport_symm_groupAction (h : DatumTransportCompatible P P' α φ) (γ : Γ) (f : IndS P F M) :
    (trSq F M h).symm (inducedLeftTranslation P F M γ f) = inducedLeftTranslation P' F (finiteModuleRestrict P P' φ M) γ ((trSq F M h).symm f) := by
  apply (trSq F M h).injective
  rw [LinearEquiv.apply_symm_apply, inducedTransport_groupAction, LinearEquiv.apply_symm_apply]
end PhiModuleTheory.InducedFunctionTransport
end
end
section

open ChangeOfWeight Classicality CategoryTheory Filter
open scoped Classical

noncomputable section
namespace PhiModuleTheory.InducedRepresentationTransport
open PhiModuleTheory.CosetRepresentativeSystem PhiModuleTheory.PairDatumComparison PhiModuleTheory.InducedFunctionTransport
section
variable {A R Γ 𝒢 𝒢' σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [Group 𝒢']
  {P : HeckeMonoidDatum Γ 𝒢 σ} {P' : HeckeMonoidDatum Γ 𝒢' σ} {α : 𝒢' ≃* 𝒢} {φ : P'.Δ →* P.Δ}
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ)

def heckeLinearMapOfCommute {M : FiniteCoefficientModule A P.Δ} {M' : FiniteCoefficientModule A P'.Δ} (u : IndS P' F M' →ₗ[R] IndS P F M)
    (hu : ∀ a f, u (indU P' F M' a f) = indU P F M a (u f)) : Ind P' F M' →ₗ[MvPolynomial σ R] Ind P F M where
  toFun := u
  map_add' := u.map_add
  map_smul' c f := by
    suffices H : ∀ f : IndS P' F M', u (indA P' F M' c f) = indA P F M c (u f) from H f
    intro f
    induction c using MvPolynomial.induction_on generalizing f with
    | C r => simp [← MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp [hp, hq]
    | mul_X p a hp => simp [indA_X, hp, hu]

variable (M : FiniteCoefficientModule A P.Δ)
def inducedTransportHom (h : DatumTransportCompatible P P' α φ) : indRep P' F (finiteModuleRestrict P P' φ M) ⟶ indRep P F M :=
  Rep.ofHom ⟨heckeLinearMapOfCommute F (trSq F M h).toLinearMap (inducedTransport_heckeOperator F M h), fun γ => LinearMap.ext fun f => inducedTransport_groupAction F M h γ f⟩
def inducedTransportInv (h : DatumTransportCompatible P P' α φ) : indRep P F M ⟶ indRep P' F (finiteModuleRestrict P P' φ M) :=
  Rep.ofHom ⟨heckeLinearMapOfCommute F (trSq F M h).symm.toLinearMap (inducedTransport_symm_heckeOperator F M h), fun γ => LinearMap.ext fun f => inducedTransport_symm_groupAction F M h γ f⟩
theorem inducedTransportInv_inducedTransportHom (h : DatumTransportCompatible P P' α φ) (v) : (inducedTransportInv F M h).hom ((inducedTransportHom F M h).hom v) = v :=
  (trSq F M h).symm_apply_apply v
theorem inducedTransportHom'_trR (h : DatumTransportCompatible P P' α φ) (v) : (inducedTransportHom F M h).hom ((inducedTransportInv F M h).hom v) = v :=
  (trSq F M h).apply_symm_apply v
end

theorem coefficientChangeMap_inv {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) {N N' : Rep.{0} T Γ}
    (u : N ⟶ N') (u' : N' ⟶ N) (hu : ∀ v, u'.hom (u.hom v) = v) (j : ℕ) (v) :
    (coefficientChangeMap 𝒜 ℬ u').f j ((coefficientChangeMap 𝒜 ℬ u).f j v) = v := Subtype.ext (funext fun y => by
  show (if 𝒜.fr.mem (Set.range y) then u'.hom (if 𝒜.fr.mem (Set.range y) then u.hom (v.1 y) else 0) else 0) = v.1 y
  split_ifs with hh
  · exact hu _
  · exact (v.2.2 y (Or.inl hh)).symm)

theorem cohomologyMap_bijective_of_inverse {S : Type} [CommRing S] {X X' : NonnegCochainComplex S} (f : NonnegCochainMap X X') (g : NonnegCochainMap X' X)
    (h1 : ∀ j v, g.f j (f.f j v) = v) (h2 : ∀ j v, f.f j (g.f j v) = v) (j : ℕ) : Function.Bijective (hm f j) := by
  refine Function.bijective_iff_has_inverse.2 ⟨hm g j, fun x => ?_, fun x => ?_⟩
  · rw [cohomologyMap_comp₅]
    induction x using Submodule.Quotient.induction_on with
    | H v => exact congrArg Submodule.Quotient.mk (Subtype.ext (h1 j v.1))
  · rw [cohomologyMap_comp₅]
    induction x using Submodule.Quotient.induction_on with
    | H v => exact congrArg Submodule.Quotient.mk (Subtype.ext (h2 j v.1))

theorem bdd_top {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ} {T T' : ComplexTower₂ R} (f : T.Hom T') (hf : f.IsEventualQuasiIso U) :
    (T.Bdd U ↔ T'.Bdd U) ∧ ∀ D, (T.Top U D ↔ T'.Top U D) := by
  obtain ⟨σ, mono, ff, comm⟩ := f
  obtain ⟨rfl, hb⟩ := hf
  refine ⟨⟨fun H i j => ?_, fun H i j => ?_⟩, fun D => ⟨fun H i j hj => ?_, fun H i j hj => ?_⟩⟩
  · obtain ⟨c, hc⟩ := H i j
    refine ⟨c, (hc.and (hb i)).mono fun n hn => ?_⟩
    let e := Equiv.ofBijective _ (hn.2 j)
    exact ⟨@Finite.of_equiv _ _ hn.1.1 e, (Nat.card_congr e).symm.trans_le hn.1.2⟩
  · obtain ⟨c, hc⟩ := H i j
    refine ⟨c, (hc.and (hb i)).mono fun n hn => ?_⟩
    let e := Equiv.ofBijective _ (hn.2 j)
    exact ⟨@Finite.of_equiv _ _ hn.1.1 e.symm, (Nat.card_congr e).trans_le hn.1.2⟩
  · refine ((H i j hj).and (hb i)).mono fun n hn => ?_
    exact @Equiv.subsingleton _ _ (Equiv.ofBijective _ (hn.2 j)).symm hn.1
  · refine ((H i j hj).and (hb i)).mono fun n hn => ?_
    exact @Equiv.subsingleton _ _ (Equiv.ofBijective _ (hn.2 j)) hn.1
end PhiModuleTheory.InducedRepresentationTransport
end
end
section

open ChangeOfWeight Classicality CategoryTheory Filter
open scoped Classical

noncomputable section
namespace PhiModuleTheory.TowerComparisonMap
open PhiModuleTheory.CosetRepresentativeSystem PhiModuleTheory.PairDatumComparison PhiModuleTheory.InducedFunctionTransport PhiModuleTheory.InducedRepresentationTransport
variable {A Γ 𝒢 𝒢' σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [Group 𝒢'] [MulAction Γ Y] {U : Ultrafilter ℕ}
  {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R)
  {P : HeckeMonoidDatum Γ 𝒢 σ} {P' : HeckeMonoidDatum Γ 𝒢' σ} {α : 𝒢' ≃* 𝒢} {φ : P'.Δ →* P.Δ}

theorem coefficientChangeMap_sq {T Y' : Type} [CommRing T] [MulAction Γ Y'] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y') {N₁ N₂ N₃ N₄ : Rep.{0} T Γ}
    (a : N₁ ⟶ N₂) (b : N₂ ⟶ N₄) (c : N₁ ⟶ N₃) (d : N₃ ⟶ N₄) (hs : ∀ v, b.hom (a.hom v) = d.hom (c.hom v)) (j : ℕ) (v) :
    (coefficientChangeMap 𝒜 ℬ b).f j ((coefficientChangeMap 𝒜 ℬ a).f j v) = (coefficientChangeMap 𝒜 ℬ d).f j ((coefficientChangeMap 𝒜 ℬ c).f j v) := Subtype.ext (funext fun y => by
  show (if 𝒜.fr.mem (Set.range y) then b.hom (if 𝒜.fr.mem (Set.range y) then a.hom (v.1 y) else 0) else 0) =
    (if 𝒜.fr.mem (Set.range y) then d.hom (if 𝒜.fr.mem (Set.range y) then c.hom (v.1 y) else 0) else 0)
  split_ifs
  · exact hs _
  · rfl)

def towerTransportHom (h : DatumTransportCompatible P P' α φ) (M : ProfiniteCoefficientModule A P.Δ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) :
    StrictTowerHom ((𝒳.tw P' (resP φ M)).cy 𝒜 ℬ) ((𝒳.tw P M).cy 𝒜 ℬ) where
  f n i := coefficientChangeMap 𝒜 ℬ (inducedTransportHom (𝒳.F n) (M.q i) h)
  comm _ _ _ _ j v := coefficientChangeMap_sq 𝒜 ℬ _ _ _ _ (fun _ => Subtype.ext (funext fun _ => rfl)) j v

theorem towerTransportHom_qis (h : DatumTransportCompatible P P' α φ) (M : ProfiniteCoefficientModule A P.Δ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) : (towerTransportHom 𝒳 h M 𝒜 ℬ).hom.IsEventualQuasiIso U :=
  ⟨rfl, fun i => Eventually.of_forall fun n j => cohomologyMap_bijective_of_inverse _ (coefficientChangeMap 𝒜 ℬ (inducedTransportInv (𝒳.F n) (M.q i) h))
    (fun j v => coefficientChangeMap_inv 𝒜 ℬ _ _ (inducedTransportInv_inducedTransportHom _ _ h) j v) (fun j v => coefficientChangeMap_inv 𝒜 ℬ _ _ (inducedTransportHom'_trR _ _ h) j v) j⟩

def levelRestrictHom {Q : HeckeMonoidDatum Γ 𝒢 σ} {Q' : HeckeMonoidDatum Γ 𝒢' σ} (β : 𝒢' ≃* 𝒢) (hK : ∀ g, β g ∈ Q.K ↔ g ∈ Q'.K) :
    Q'.bare.Δ →* Q.bare.Δ where
  toFun x := ⟨β (x : 𝒢'), (hK (x : 𝒢')).2 x.2⟩
  map_one' := Subtype.ext (map_one β)
  map_mul' x y := Subtype.ext (map_mul β (x : 𝒢') y)

theorem datumTransportCompatible_levelRestrictHom {Q : HeckeMonoidDatum Γ 𝒢 σ} {Q' : HeckeMonoidDatum Γ 𝒢' σ} (β : 𝒢' ≃* 𝒢) (hι : ∀ γ, β (Q'.ι γ) = Q.ι γ)
    (hK : ∀ g, β g ∈ Q.K ↔ g ∈ Q'.K) : DatumTransportCompatible Q.bare Q'.bare β (levelRestrictHom β hK) :=
  ⟨hι, hK, fun _ => rfl, fun a => a.elim⟩
end PhiModuleTheory.TowerComparisonMap

end
end
section

open ChangeOfWeight
open scoped Classical

noncomputable section
namespace PhiModuleTheory.LocalGroupIsomorphism
open Classicality

def glEq {K K' : Type} [Field K] [Field K'] (f : K ≃+* K') (N : ℕ) : GL (Fin N) K ≃* GL (Fin N) K' :=
  Units.mapEquiv (f.mapMatrix (m := Fin N)).toMulEquiv

theorem generalLinearEquiv_apply {K K' : Type} [Field K] [Field K'] (f : K ≃+* K') (N : ℕ) (g : GL (Fin N) K) (i j : Fin N) :
    (glEq f N g).val i j = f (g.val i j) := rfl

theorem generalLinearEquiv_inv_apply {K K' : Type} [Field K] [Field K'] (f : K ≃+* K') (N : ℕ) (g : GL (Fin N) K) (i j : Fin N) :
    (glEq f N g)⁻¹.val i j = f (g⁻¹.val i j) := by rw [← map_inv]; rfl

variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L L' : LocalDataAtPrime p O E}
  (I : LocalDataIso L L') (N : ℕ)

def reindexPlacesEquiv : L.G N ≃* ∀ v, GL (Fin N) (L.K (I.pv v)) :=
  { (Equiv.piCongrLeft (fun v => GL (Fin N) (L.K v)) I.pv).symm with map_mul' := fun _ _ => rfl }
def localGroupEquiv : L.G N ≃* L'.G N := (reindexPlacesEquiv I N).trans (MulEquiv.piCongrRight fun v => glEq (I.fk v) N)

theorem localGroupEquiv_apply (g : L.G N) (v : L'.V) : localGroupEquiv I N g v = glEq (I.fk v) N (g (I.pv v)) := rfl

theorem fk_uniformizer_inv (v : L'.V) : I.fk v (((L.ϖ (I.pv v))⁻¹ : (L.K _)ˣ) : L.K _) = (((L'.ϖ v)⁻¹ : (L'.K v)ˣ) : L'.K v) := by
  rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, map_inv₀, I.un]

theorem localGroupEquiv_iwahori_condition_iff (g : L.G N) : (∀ v i j, ((localGroupEquiv I N g) v).val i j ∈ L'.Ov v ∧ ((localGroupEquiv I N g) v)⁻¹.val i j ∈ L'.Ov v ∧
      (j < i → ((localGroupEquiv I N g) v).val i j * ((L'.ϖ v)⁻¹ : (L'.K v)ˣ) ∈ L'.Ov v)) ↔
    ∀ v i j, (g v).val i j ∈ L.Ov v ∧ (g v)⁻¹.val i j ∈ L.Ov v ∧ (j < i → (g v).val i j * ((L.ϖ v)⁻¹ : (L.K v)ˣ) ∈ L.Ov v) := by
  refine Iff.trans ?_ I.pv.surjective.forall.symm
  refine forall_congr' fun v => forall_congr' fun i => forall_congr' fun j => ?_
  rw [localGroupEquiv_apply, generalLinearEquiv_apply, generalLinearEquiv_inv_apply, I.ov, I.ov, ← fk_uniformizer_inv, ← map_mul, I.ov]

theorem map_iwahori_localGroupEquiv : (L.SemilocalIwahoriSubgroup N).map (localGroupEquiv I N).toMonoidHom = L'.SemilocalIwahoriSubgroup N := by
  rw [LocalDataAtPrime.SemilocalIwahoriSubgroup, MonoidHom.map_closure]
  congr 1
  ext g'
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact (localGroupEquiv_iwahori_condition_iff I N g).2 hg
  · intro h
    refine ⟨(localGroupEquiv I N).symm g', (localGroupEquiv_iwahori_condition_iff I N _).1 ?_, by simp⟩
    simpa using h

theorem localGroupEquiv_mem_iwahori_iff (g : L.G N) : localGroupEquiv I N g ∈ L'.SemilocalIwahoriSubgroup N ↔ g ∈ L.SemilocalIwahoriSubgroup N := by
  rw [← map_iwahori_localGroupEquiv I N]
  exact ⟨fun ⟨x, hx, e⟩ => (localGroupEquiv I N).injective e ▸ hx, fun h => ⟨g, h, rfl⟩⟩

theorem localGroupEquiv_torus (a : L.V → Fin N → ℤ) : localGroupEquiv I N (L.tor a) = L'.tor fun v i => a (I.pv v) i := by
  funext v
  ext i j
  rw [localGroupEquiv_apply, generalLinearEquiv_apply]
  simp only [LocalDataAtPrime.tor, Matrix.diagonal_apply]
  split_ifs <;> simp [map_zpow₀, I.un]

theorem map_dominantTorus_localGroupEquiv : (L.Tp N).map (localGroupEquiv I N).toMonoidHom = L'.Tp N := by
  rw [LocalDataAtPrime.Tp, LocalDataAtPrime.Tp, MonoidHom.map_mclosure]
  congr 1
  ext t'
  constructor
  · rintro ⟨t, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨_, fun v => ha (I.pv v), localGroupEquiv_torus I N a⟩
  · rintro ⟨a', ha', rfl⟩
    refine ⟨L.tor fun v i => a' (I.pv.symm v) i, ⟨_, fun v => ha' _, rfl⟩, ?_⟩
    show localGroupEquiv I N _ = _
    rw [localGroupEquiv_torus]
    simp

theorem map_iwahoriMonoid_localGroupEquiv : (L.IwahoriDominantMonoid N).map (localGroupEquiv I N).toMonoidHom = L'.IwahoriDominantMonoid N := by
  rw [LocalDataAtPrime.IwahoriDominantMonoid, LocalDataAtPrime.IwahoriDominantMonoid, Submonoid.map_sup, map_dominantTorus_localGroupEquiv, ← map_iwahori_localGroupEquiv I N]
  rfl

theorem localGroupEquiv_mem_Dl_iff (g : L.G N) : localGroupEquiv I N g ∈ L'.IwahoriDominantMonoid N ↔ g ∈ L.IwahoriDominantMonoid N := by
  rw [← map_iwahoriMonoid_localGroupEquiv I N]
  exact ⟨fun ⟨x, hx, e⟩ => (localGroupEquiv I N).injective e ▸ hx, fun h => ⟨g, h, rfl⟩⟩

def monoidTransportHom : L.IwahoriDominantMonoid N →* L'.IwahoriDominantMonoid N where
  toFun δ := ⟨localGroupEquiv I N δ, (localGroupEquiv_mem_Dl_iff I N _).2 δ.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul (localGroupEquiv I N) (x : L.G N) y)

def monoidTransportInv : L'.IwahoriDominantMonoid N →* L.IwahoriDominantMonoid N where
  toFun δ := ⟨(localGroupEquiv I N).symm δ, (localGroupEquiv_mem_Dl_iff I N _).1 (by rw [MulEquiv.apply_symm_apply]; exact δ.2)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul (localGroupEquiv I N).symm (x : L'.G N) y)

theorem monoidTransportInv_monoidTransportHom (δ : L.IwahoriDominantMonoid N) : monoidTransportInv I N (monoidTransportHom I N δ) = δ := Subtype.ext ((localGroupEquiv I N).symm_apply_apply _)
theorem monoidTransportHom_monoidTransportInv (δ : L'.IwahoriDominantMonoid N) : monoidTransportHom I N (monoidTransportInv I N δ) = δ := Subtype.ext ((localGroupEquiv I N).apply_symm_apply _)
end PhiModuleTheory.LocalGroupIsomorphism

end
end
section

open ChangeOfWeight
open scoped Classical

noncomputable section
namespace PhiModuleTheory.MonomialMatrixTransport
open Classicality PhiModuleTheory.LocalGroupIsomorphism
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L L' : LocalDataAtPrime p O E}
  (I : LocalDataIso L L') (N : ℕ)

def variableEquiv : L'.Var N ≃ L.Var N := I.em.prodCongr (Equiv.refl _)
def monomialTransportEquiv : L'.MonomialExponent N ≃ L.MonomialExponent N := Finsupp.equivCongrLeft (variableEquiv I N)

theorem monomialTransportEquiv_apply (l : L'.MonomialExponent N) : monomialTransportEquiv I N l = Finsupp.equivMapDomain (variableEquiv I N) l := rfl

theorem deg_monomialTransportEquiv (l : L'.MonomialExponent N) : LocalDataAtPrime.deg (monomialTransportEquiv I N l) = LocalDataAtPrime.deg l := by
  rw [monomialTransportEquiv_apply, LocalDataAtPrime.deg, Finsupp.sum_equivMapDomain]
  rfl

theorem prod_monomialTransportEquiv {S : Type} [CommMonoid S] (l : L'.MonomialExponent N) (z : L.Var N → S) :
    (monomialTransportEquiv I N l).prod (fun x k => z x ^ k) = l.prod fun x k => z (variableEquiv I N x) ^ k := by
  rw [monomialTransportEquiv_apply, Finsupp.prod_equivMapDomain]

theorem mem_map_mo (S : Finset (L'.MonomialExponent N)) (l : L.MonomialExponent N) : l ∈ S.map (monomialTransportEquiv I N).toEmbedding ↔ (monomialTransportEquiv I N).symm l ∈ S :=
  Finset.mem_map_equiv

variable {B₀ : Type} [CommRing B₀] {ϖ : B₀} {C : ℕ}
def transportedMonomialMatrix (𝔞 : MonoidActionMatrices B₀ (L.IwahoriDominantMonoid N) (L.MonomialExponent N) ϖ LocalDataAtPrime.deg C) : MonoidActionMatrices B₀ (L'.IwahoriDominantMonoid N) (L'.MonomialExponent N) ϖ LocalDataAtPrime.deg C where
  a δ j l := 𝔞.a (monoidTransportInv I N δ) (monomialTransportEquiv I N j) (monomialTransportEquiv I N l)
  pos := 𝔞.pos
  fin d := by
    have := (𝔞.fin d).preimage (f := monomialTransportEquiv I N) (monomialTransportEquiv I N).injective.injOn
    simpa [Set.preimage, deg_monomialTransportEquiv] using this
  bnd δ j l r h := 𝔞.bnd _ _ _ r (by rwa [deg_monomialTransportEquiv, deg_monomialTransportEquiv])
  one j l := by
    rw [map_one, 𝔞.one]
    simp [(monomialTransportEquiv I N).injective.eq_iff]
  mul δ δ' j l' r S hS := by
    rw [map_mul]
    have := 𝔞.mul (monoidTransportInv I N δ) (monoidTransportInv I N δ') (monomialTransportEquiv I N j) (monomialTransportEquiv I N l') r (S.map (monomialTransportEquiv I N).toEmbedding) fun l hl => by
      rw [mem_map_mo]
      exact hS _ (by rwa [deg_monomialTransportEquiv, ← Equiv.apply_symm_apply (monomialTransportEquiv I N) l, deg_monomialTransportEquiv] at hl)
    rwa [Finset.sum_map] at this
end PhiModuleTheory.MonomialMatrixTransport
end
end
section

open ChangeOfWeight
open scoped Classical

noncomputable section
namespace PhiModuleTheory.PointTransport
open Classicality PhiModuleTheory.LocalGroupIsomorphism PhiModuleTheory.MonomialMatrixTransport
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L L' : LocalDataAtPrime p O E}
  (I : LocalDataIso L L') (N : ℕ)

theorem tau_pi (e : L'.Emb) : L'.τ e (L'.ϖ (L'.pl e) : L'.K (L'.pl e)) = L.τ (I.em e) (L.ϖ (L.pl (I.em e))) := by
  rw [← I.un]
  exact I.ta e fun v => (L.ϖ v : L.K v)

theorem map_embedding_monoidTransportInv (δ' : L'.IwahoriDominantMonoid N) (e : L'.Emb) :
    ((δ' : L'.G N) (L'.pl e)).val.map (L'.τ e) = ((monoidTransportInv I N δ' : L.G N) (L.pl (I.em e))).val.map (L.τ (I.em e)) := by
  have hδ : (δ' : L'.G N) = localGroupEquiv I N (monoidTransportInv I N δ') := ((localGroupEquiv I N).apply_symm_apply _).symm
  ext i j
  simp only [Matrix.map_apply]
  rw [hδ, localGroupEquiv_apply, generalLinearEquiv_apply]
  exact I.ta e fun v => ((monoidTransportInv I N δ' : L.G N) v).val i j

theorem pts_tr {C : ℕ} {ϖ : O} {β η : L.Emb → Fin N → ℤ}
    {𝔞 : MonoidActionMatrices (PowerSeries O) (L.IwahoriDominantMonoid N) (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C} (h : LocalDataAtPrime.Pts β η 𝔞) :
    LocalDataAtPrime.Pts (fun e => β (I.em e)) (fun e => η (I.em e)) (transportedMonomialMatrix I N 𝔞) := by
  intro δ' y
  obtain ⟨y₀, u₀, hD, hP⟩ := h (monoidTransportInv I N δ') fun x => y ((variableEquiv I N).symm x)
  refine ⟨fun x => y₀ (variableEquiv I N x), fun e i => u₀ (I.em e) i, fun e => ?_, fun ev r hr j R S hS => ?_⟩
  · obtain ⟨b, k, hb, hd, he⟩ := hD (I.em e)
    refine ⟨b, k, hb, fun i => by rw [hd, tau_pi I], ?_⟩
    have e2 : (upperUnipotentMatrix fun x => y (e, x)) = upperUnipotentMatrix fun x => y ((variableEquiv I N).symm (I.em e, x)) := by
      congr 1
      funext x
      simp [variableEquiv]
    rw [map_embedding_monoidTransportInv I N, e2]
    exact he
  · beta_reduce
    have hS' : ∀ l, LocalDataAtPrime.deg l ≤ LocalDataAtPrime.deg (monomialTransportEquiv I N j) + C * R → l ∈ S.map (monomialTransportEquiv I N).toEmbedding := fun l hl =>
      (mem_map_mo I N S l).2 (hS _ (by rwa [deg_monomialTransportEquiv, ← Equiv.apply_symm_apply (monomialTransportEquiv I N) l, deg_monomialTransportEquiv] at hl))
    have := hP ev r hr (monomialTransportEquiv I N j) R _ hS'
    rw [Finset.sum_map] at this
    have e3 : ∑ l ∈ S, ev ((transportedMonomialMatrix I N 𝔞).a δ' j l) * l.prod (fun x k => y x ^ k) =
        ∑ l ∈ S, ev (𝔞.a (monoidTransportInv I N δ') (monomialTransportEquiv I N j) (monomialTransportEquiv I N l)) * (monomialTransportEquiv I N l).prod (fun x k => y ((variableEquiv I N).symm x) ^ k) :=
      Finset.sum_congr rfl fun l _ => by
        rw [prod_monomialTransportEquiv]
        simp only [Equiv.symm_apply_apply]
        rfl
    have e4 : (∏ e, ∏ i, u₀ (I.em e) i ^ (β (I.em e) i + p * r * η (I.em e) i) : Oˣ) =
        ∏ e, ∏ i, u₀ e i ^ (β e i + p * r * η e i) := Fintype.prod_equiv I.em _ _ fun e => rfl
    have e5 : j.prod (fun x k => y₀ (variableEquiv I N x) ^ k) = (monomialTransportEquiv I N j).prod (fun x k => y₀ x ^ k) := (prod_monomialTransportEquiv I N j y₀).symm
    rw [e3, e4, e5]
    exact this
end PhiModuleTheory.PointTransport
end
end
section

open ChangeOfWeight IsLocalRing
open scoped Classical

noncomputable section
namespace PhiModuleTheory.MonomialModuleTransport
open Classicality PhiModuleTheory.LocalGroupIsomorphism PhiModuleTheory.MonomialMatrixTransport

section
variable {A Δ Δ' : Type} [CommRing A] [Monoid Δ] [Monoid Δ']

theorem pIso_symm {M M' : ProfiniteCoefficientModule A Δ} (h : FilteredModuleIsomorphic M M') : FilteredModuleIsomorphic M' M := by
  obtain ⟨e, he, hF⟩ := h
  refine ⟨e.symm, fun δ v => e.injective ?_, fun i => ?_⟩
  · rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply]
  · rw [← hF i]
    ext v
    simp [Submodule.mem_map_equiv]

theorem pIso_trans {M M' M'' : ProfiniteCoefficientModule A Δ} (h : FilteredModuleIsomorphic M M') (h' : FilteredModuleIsomorphic M' M'') : FilteredModuleIsomorphic M M'' := by
  obtain ⟨e, he, hF⟩ := h
  obtain ⟨e', he', hF'⟩ := h'
  refine ⟨e.trans e', fun δ v => ?_, fun i => ?_⟩
  · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, he, he']
  · rw [LinearEquiv.coe_trans, Submodule.map_comp, hF, hF']

theorem pIso_resP (φ : Δ' →* Δ) {M M' : ProfiniteCoefficientModule A Δ} (h : FilteredModuleIsomorphic M M') : FilteredModuleIsomorphic (resP φ M) (resP φ M') := by
  obtain ⟨e, he, hF⟩ := h
  exact ⟨e, fun δ v => he (φ δ) v, hF⟩

theorem pIso_resP_resP (M : ProfiniteCoefficientModule A Δ) (φ : Δ' →* Δ) (ψ : Δ →* Δ') (h : ∀ δ, φ (ψ δ) = δ) : FilteredModuleIsomorphic (resP ψ (resP φ M)) M :=
  ⟨LinearEquiv.refl _ _, fun δ v => by
    show M.act (φ (ψ δ)) v = M.act δ v
    rw [h], fun i => Submodule.map_id _⟩
end

variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L L' : LocalDataAtPrime p O E}
  (I : LocalDataIso L L') (N : ℕ)

def univMonomialEquiv : (Set.univ : Set (L'.MonomialExponent N)) ≃ (Set.univ : Set (L.MonomialExponent N)) :=
  (Equiv.Set.univ _).trans ((monomialTransportEquiv I N).trans (Equiv.Set.univ _).symm)

theorem nu_val (j : (Set.univ : Set (L'.MonomialExponent N))) : ((univMonomialEquiv I N j : Set.univ) : L.MonomialExponent N) = monomialTransportEquiv I N j := rfl

theorem mono_tr {B₀ B : Type} [CommRing B₀] [CommRing B] [IsLocalRing B] {ϖ : B₀} {C : ℕ} {f : B₀ →+* B}
    {𝔞 : MonoidActionMatrices B₀ (L.IwahoriDominantMonoid N) (L.MonomialExponent N) ϖ LocalDataAtPrime.deg C} {M : ProfiniteCoefficientModule B (L.IwahoriDominantMonoid N)} (h : IsMono 𝔞 f Set.univ M) :
    IsMono (transportedMonomialMatrix I N 𝔞) f Set.univ (resP (monoidTransportInv I N) M) := by
  obtain ⟨e, hF, hA⟩ := h
  refine ⟨e.trans (LinearEquiv.funCongrLeft B B (univMonomialEquiv I N)), fun i μ => ?_, fun δ μ j r T hT => ?_⟩
  · refine (hF i μ).trans ((univMonomialEquiv I N).surjective.forall.trans (forall_congr' fun j => ?_))
    rw [nu_val, deg_monomialTransportEquiv]
    rfl
  · have hT' : ∀ l : (Set.univ : Set (L.MonomialExponent N)), LocalDataAtPrime.deg (l : L.MonomialExponent N) ≤ LocalDataAtPrime.deg ((univMonomialEquiv I N j : Set.univ) : L.MonomialExponent N) + C * r →
        l ∈ T.map (univMonomialEquiv I N).toEmbedding := fun l hl => by
      rw [Finset.mem_map_equiv]
      refine hT _ ?_
      rwa [nu_val, deg_monomialTransportEquiv, ← Equiv.apply_symm_apply (univMonomialEquiv I N) l, nu_val, deg_monomialTransportEquiv] at hl
    have := hA (monoidTransportInv I N δ) μ (univMonomialEquiv I N j) r _ hT'
    rw [Finset.sum_map] at this
    exact this
end PhiModuleTheory.MonomialModuleTransport
end
end
section

open ChangeOfWeight
open scoped Classical

noncomputable section

namespace Classicality
open PhiModuleTheory.PairDatumComparison PhiModuleTheory.InducedRepresentationTransport PhiModuleTheory.TowerComparisonMap in
theorem towerTransportAlongIso_holds : T.TowerTransportAlongIso := by
  intro A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ 𝒢' _ P' α φ M hι hK hφ ht
  have h : DatumTransportCompatible P P' α φ := ⟨hι, hK, hφ, ht⟩
  have hι' : ∀ γ, α.symm (P.ι γ) = P'.ι γ := fun γ => by rw [← hι, α.symm_apply_apply]
  have hK' : ∀ g, α.symm g ∈ P'.K ↔ g ∈ P.K := fun g => by rw [← hK, α.apply_symm_apply]
  refine ⟨⟨towerTransportHom 𝒳 h M 𝒜 ℬ, towerTransportHom_qis 𝒳 h M 𝒜 ℬ⟩, fun D => ⟨fun H M' hM => ?_, fun H M' hM => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := H (resP (levelRestrictHom α.symm hK') M') hM
    have q := bdd_top _ (towerTransportHom_qis 𝒳 (datumTransportCompatible_levelRestrictHom α.symm hι' hK') M' 𝒜 ℬ)
    exact ⟨q.1.1 h1, (q.2 D).1 h2⟩
  · obtain ⟨h1, h2⟩ := H (resP (levelRestrictHom α hK) M') hM
    have q := bdd_top _ (towerTransportHom_qis 𝒳 (datumTransportCompatible_levelRestrictHom α hι hK) M' 𝒜 ℬ)
    exact ⟨q.1.1 h1, (q.2 D).1 h2⟩

open PhiModuleTheory.LocalGroupIsomorphism PhiModuleTheory.MonomialMatrixTransport PhiModuleTheory.PointTransport PhiModuleTheory.MonomialModuleTransport in
theorem outAOf_holds : T.OutAOf := by
  intro hD _ _ _ p _ O E _ _ _ _ _ _ _ ϖ L hO L' I N T
  obtain ⟨θ, hθ, hθθ, hθI, hθt, φθ, hφθ, hmod⟩ := hD p O E ϖ L' hO N T
  have hinv : ∀ δ, φθ (φθ δ) = δ := fun δ => Subtype.ext (by rw [hφθ, hφθ, hθθ])
  refine ⟨(localGroupEquiv I N).trans θ, fun g v i j => ?_, fun g => ?_, fun a => ?_, φθ.comp (monoidTransportHom I N), fun δ => ?_, ?_, ?_⟩
  · rw [MulEquiv.trans_apply, hθ, localGroupEquiv_apply, generalLinearEquiv_inv_apply, generalLinearEquiv_apply]
  · rw [MulEquiv.trans_apply, hθI, localGroupEquiv_mem_iwahori_iff]
  · rw [MulEquiv.trans_apply, localGroupEquiv_torus, hθt]
  · rw [MonoidHom.comp_apply, hφθ]
    rfl
  · exact (Function.Involutive.bijective hinv).comp
      (Function.bijective_iff_has_inverse.2 ⟨monoidTransportInv I N, monoidTransportInv_monoidTransportHom I N, monoidTransportHom_monoidTransportInv I N⟩)
  · intro C β η 𝔞 𝔟 B _ _ f M M' hG hPa hPb hMa hMb
    have keyEq := hmod C (fun e => β (I.em e)) (fun e => η (I.em e)) (transportedMonomialMatrix I N 𝔞) 𝔟 B f (resP (monoidTransportInv I N) M) M' hG
      (pts_tr I N hPa) hPb (mono_tr I N hMa) hMb
    have k3 := pIso_trans (pIso_resP φθ keyEq) (pIso_resP_resP _ φθ φθ hinv)
    exact pIso_symm (pIso_trans (pIso_resP (monoidTransportHom I N) k3) (pIso_resP_resP M (monoidTransportInv I N) (monoidTransportHom I N) (monoidTransportInv_monoidTransportHom I N)))
end Classicality
end
end
