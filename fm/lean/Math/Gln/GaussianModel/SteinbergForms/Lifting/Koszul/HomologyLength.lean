import Gln.GaussianModel.SteinbergForms.Lifting.Basic.AbelianCategory
import Gln.GaussianModel.SteinbergForms.Lifting.Koszul.ComplexTerms
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Fin

noncomputable section

namespace SteinbergForms.Lifting
open CategoryTheory Limits RamanujanBound Preadditive Koszul
open Finset hiding sum_comp

variable {C D : Type*} [Category* C] [Abelian C] [SemiLength C] [Category* D] [Abelian D] [SemiLength D]

section
variable {X Y Z X' Y' Z' : C} {u : X ⟶ Y} {v : Y ⟶ Z}

def shortError (u : X ⟶ Y) (v : Y ⟶ Z) : ℝ := len X + len Y + len Z - 2 * rank u - 2 * rank v

theorem shortError_spec (z : u ≫ v = 0) : rank u ≤ len X ∧ rank v ≤ len Z ∧ rank u + rank v ≤ len Y ∧
    shortError u v = len X + len Y + len Z - 2 * rank u - 2 * rank v := ⟨rank_le_src u, rank_le_tgt v, rank_add_rank_le z, rfl⟩

theorem shortError_nonneg (z : u ≫ v = 0) : 0 ≤ shortError u v := by linarith [shortError_spec z]

theorem rank_cross {f : X' ⟶ Y} {g : Y ⟶ Z'} (z : u ≫ v = 0) (w : f ≫ g = 0) : rank g + rank u + rank (f ≫ v) ≤ len Y + rank (u ≫ g) := by
  have a := rank_frobenius biprod.inl (biprod.desc u f) v
  have b := rank_sylvester (biprod.desc u f) g
  rw [show biprod.desc u f ≫ g = biprod.fst ≫ u ≫ g by ext <;> simp [w], rank_epi_comp] at b
  rw [show biprod.desc u f ≫ v = biprod.snd ≫ f ≫ v by ext <;> simp [z]] at a
  simp at a; linarith

theorem rank_ladder {u' : X' ⟶ Y'} {v' : Y' ⟶ Z'} {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'} (z : u ≫ v = 0) (p : f ≫ u' = u ≫ g) (q : g ≫ v' = v ≫ h) :
    rank (u ≫ g) + rank (g ≫ v') ≤ rank g ∧ rank (u ≫ g) ≤ rank f ∧ rank f + rank u' ≤ len X' + rank (u ≫ g) ∧
      rank (g ≫ v') ≤ rank h ∧ rank v + rank h ≤ len Z + rank (g ≫ v') :=
  ⟨by simpa [q, reassoc_of% z] using rank_frobenius u g v', p ▸ rank_comp_le_left .., p ▸ rank_sylvester .., q ▸ rank_comp_le_right .., q ▸ rank_sylvester ..⟩

def prev {C : Type*} [Category* C] [Preadditive C] {X : ℕ → C} (d : ∀ j, X j ⟶ X (j + 1)) : ∀ j, X j.pred ⟶ X j
  | 0 => 0
  | j + 1 => d j

def gap {X : ℕ → C} (d : ∀ j, X j ⟶ X (j + 1)) : ℕ → ℝ
  | 0 => len (X 0) - rank (d 0)
  | j + 1 => len (X (j + 1)) - rank (d (j + 1)) - rank (d j)

variable {X : ℕ → C} (d : ∀ j, X j ⟶ X (j + 1))

variable {d} in
theorem gap_nonneg (z : ∀ j, d j ≫ d (j + 1) = 0) : ∀ j, 0 ≤ gap d j
  | 0 => sub_nonneg.2 (rank_le_src _)
  | j + 1 => by rw [gap]; linarith [rank_add_rank_le (z j)]

theorem sum_gap (n) : ∑ j ∈ range (n + 1), gap d j = ∑ j ∈ range (n + 1), len (X j) - 2 * ∑ j ∈ range (n + 1), rank (d j) + rank (d n) := by
  induction n with
  | zero => simp [gap]; ring
  | succ n h => simp only [sum_range_succ _ (n + 1), h]; rw [gap]; ring

theorem alt_gap (n) : ∑ j ∈ range (n + 1), (-1) ^ j * gap d j = ∑ j ∈ range (n + 1), (-1) ^ j * len (X j) - (-1) ^ n * rank (d n) := by
  induction n with
  | zero => simp [gap]
  | succ n h => simp only [sum_range_succ _ (n + 1), h]; rw [gap]; ring

end

instance {α : Type} [Fintype α] : Scales (copies C α) (Fintype.card α) := ⟨by simp⟩

instance {α : Type} [Fintype α] : (copies C α).PreservesMonomorphisms := ⟨fun f _ => biproduct.map_mono fun _ : α => f⟩

instance {α : Type} [Fintype α] : (copies C α).PreservesEpimorphisms := ⟨fun f _ => biproduct.map_epi fun _ : α => f⟩

omit [SemiLength C] in
theorem Koszul.isZero_face {n j} (h : n < j) (X : C) : IsZero (⨁ fun _ : Face n j => X) :=
  (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun I => (h.not_ge (I.2 ▸ card_finset_fin_le _)).elim)

omit [SemiLength C] in
theorem Koszul.up_eq {n} {X Y : C} (x : Fin n → (X ⟶ Y)) (j) : up x j = biproduct.matrix fun I K => ∑ i, wedge i j I K • x i := by
  ext; simp [up, kron, sum_comp, comp_sum]

theorem Koszul.rank_top {n} {X Y Z : C} (x : Fin (n + 1) → (X ⟶ Y)) (f : Y ⟶ Z) : rank (up x n) + rank f ≤ len Y + ∑ i, rank (x i ≫ f) := by
  have p := rank_sylvester (up x n) (biproduct.map fun _ => f)
  have r : rank (up x n ≫ biproduct.map fun _ => f) ≤ ∑ i, rank (x i ≫ f) := by
    simp only [up, sum_comp, kron_copies]
    refine (rank_sum_le ..).trans (sum_le_sum fun i _ => ?_)
    simpa [kron_copies] using rank_comp_le_right (kron (wedge i n) (𝟙 _)) (biproduct.map fun _ => x i ≫ f)
  simp at p; linarith

namespace Degrees
variable {B J : Type} [Ring B] [Algebra ℚ B] {A : Degrees B J} {n : ℕ} {a : ℕ → J} {x : Fin n → B}

structure IsChain (A : Degrees B J) (a : ℕ → J) (x : Fin n → B) : Prop where
  mem {j} (i) : j < n → x i ∈ A.hom (a j) (a (j + 1))
  comm (i k) : Commute (x i) (x k)

theorem IsChain.erase (h : A.IsChain a x) {i} {K : Finset (Fin n)} (m : i ∈ K) : x i ∈ A.hom (a #(K.erase i)) (a #K) :=
  card_erase_add_one m ▸ h.mem i ((card_erase_lt_of_mem m).trans_le (card_finset_fin_le _))

namespace Mod
variable {M P : A.Mod C} (N : A.Mod C)

abbrev diff (a : ℕ → J) (x : Fin n → B) (j : ℕ) : (⨁ fun _ : Face n j => N.obj (a j)) ⟶ ⨁ fun _ : Face n (j + 1) => N.obj (a (j + 1)) :=
  up (fun i => N.act _ _ (x i)) j

omit [SemiLength C] in
theorem diff_diff (h : A.IsChain a x) (j) : N.diff a x j ≫ N.diff a x (j + 1) = 0 := by
  obtain l | l := le_or_gt n (j + 1); · exact (isZero_face (by omega) _).eq_of_tgt ..
  exact up_up (fun i k => N.act_comm (h.comm ..) (h.mem _ (by omega)) (h.mem _ l) (h.mem _ (by omega)) (h.mem _ l)) j

theorem rank_koszul (a) (x : Fin n → B) : rank (N.koszul a x) = ∑ j ∈ range (n + 1), rank (N.diff a x j) := by
  rw [koszul, rank_blocks _ (fun (j : Fin (n + 1)) I => #I = j) (fun j K => #K = j + 1), sum_range]
  · refine sum_congr rfl fun j _ => ?_
    have (f : Face n j → ℕ) (g : Face n (j + 1) → ℕ) (p : f = fun _ => j.1) (q : g = fun _ => j.1 + 1) : rank (biproduct.matrix fun (I : Face n j) (K : Face n (j + 1)) =>
        ∑ i ∈ K.1, if K.1.erase i = I.1 then sign i K • N.act (a (f I)) (a (g K)) (x i) else 0) = rank (N.diff a x j) := by
      subst p q
      congr 1; ext K I
      simp only [up, kron, sum_comp, comp_sum, biproduct.matrix_π, biproduct.ι_desc, wedge, Matrix.of_apply, Face.eq_insert]
      rw [← Fintype.sum_ite_mem]
      refine sum_congr rfl fun i _ => ?_
      by_cases m : i ∈ K.1 <;> by_cases e : I.1 = K.1.erase i <;> simp [m, e, eq_comm, sign, filter_erase]
    exact this _ _ (funext (·.2)) (funext (·.2))
  · intro I K
    by_cases e : #K = #I + 1
    · exact .inr ⟨⟨#I, Nat.lt_succ_of_le (card_finset_fin_le _)⟩, by simp [e, Fin.ext_iff, eq_comm]⟩
    · exact .inl (sum_eq_zero fun i m => ite_eq_right_iff.2 fun k => (e (k ▸ (card_erase_add_one m).symm)).elim)

theorem rank_diff_top (a) (x : Fin n → B) : rank (N.diff a x n) = 0 := by rw [(isZero_face n.lt_succ_self _).eq_zero_of_tgt (N.diff a x n), rank_zero]

theorem homology_eq (a) (x : Fin n → B) : N.homology a x = ∑ j ∈ range (n + 1), gap (N.diff a x) j := by
  rw [sum_gap, rank_diff_top, homology, rank_koszul, ← powerset_univ, sum_powerset_apply_card fun j => len (N.obj (a j))]
  simp

theorem homology_nonneg (h : A.IsChain a x) : 0 ≤ N.homology a x := N.homology_eq a x ▸ sum_nonneg fun j _ => gap_nonneg (N.diff_diff h) j

theorem gap_le (h : A.IsChain a x) {j} (l : j ≤ n) : gap (N.diff a x) j ≤ N.homology a x :=
  N.homology_eq a x ▸ single_le_sum (fun j _ => gap_nonneg (N.diff_diff h) j) (mem_range_succ_iff.2 l)

theorem gap_le' (h : A.IsChain a x) (j) : gap (N.diff a x) j ≤ N.homology a x := by
  obtain l | l := le_or_gt j n; · exact N.gap_le h l
  refine .trans ?_ ((len_of_isZero (isZero_face l (N.obj (a j)))).le.trans (N.homology_nonneg h))
  cases j <;> simp only [gap, sub_sub] <;> exact sub_le_self _ (by simp [add_nonneg])

theorem homology_le_sum (a) (x : Fin n → B) : N.homology a x ≤ ∑ I : Finset (Fin n), len (N.obj (a #I)) := by simp [homology]

theorem abs_alt_le (h : A.IsChain a x) : |∑ j ∈ range (n + 1), (-1) ^ j * (n.choose j * len (N.obj (a j)))| ≤ N.homology a x := by
  have := abs_sum_le_sum_abs (fun j => (-1) ^ j * gap (N.diff a x) j) (range (n + 1))
  rw [alt_gap, rank_diff_top] at this
  simpa [homology_eq, abs_of_nonneg (gap_nonneg (N.diff_diff h) _)] using this

theorem rank_le_sum (h : A.IsChain a x) {X} (f : X ⟶ N.obj (a 0)) : rank f ≤ ∑ i, rank (f ≫ N.act (a 0) (a 1) (x i)) + N.homology a x := by
  have p := rank_sylvester (biproduct.map fun _ => f) (N.diff a x 0)
  have q := N.gap_le h n.zero_le
  have r : rank ((biproduct.map fun _ => f) ≫ N.diff a x 0) ≤ ∑ i, rank (f ≫ N.act (a 0) (a 1) (x i)) := by
    simp only [up, comp_sum, copies_kron]
    refine (rank_sum_le ..).trans (sum_le_sum fun i _ => ?_)
    simpa [copies_kron] using rank_comp_le_left (biproduct.map fun _ => f ≫ N.act (a 0) (a 1) (x i)) (kron (wedge i 0) (𝟙 _))
  rw [show rank (biproduct.map fun _ : Face n 0 => f) = rank f by simp] at p
  rw [gap] at q; linarith

theorem rank_le_sum' (h : A.IsChain a x) {X} (f : N.obj (a n) ⟶ X) : rank f ≤ ∑ i, rank (N.act (a (n - 1)) (a n) (x i) ≫ f) + N.homology a x := by
  have q := N.gap_le h le_rfl
  obtain _ | n := n
  · rw [gap, rank_diff_top] at q; simpa using (rank_le_src f).trans (by simpa using q)
  have p := rank_top (fun i => N.act (a n) (a (n + 1)) (x i)) f
  rw [gap, rank_diff_top] at q
  rw [Nat.add_sub_cancel]; simp at q; linarith

theorem len_le_rank (h : A.IsChain a x) : len (N.obj (a n)) ≤ rank (biproduct.desc fun i => N.act (a (n - 1)) (a n) (x i)) + N.homology a x := by
  have z (i) := biproduct.ι _ i ≫= cokernel.condition (biproduct.desc fun i => N.act (a (n - 1)) (a n) (x i))
  have := N.rank_le_sum' h (cokernel.π (biproduct.desc fun i => N.act (a (n - 1)) (a n) (x i)))
  simp only [biproduct.ι_desc_assoc, comp_zero] at z
  simp only [z, rank_zero, sum_const_zero, rank_of_epi (cokernel.π _), RamanujanBound.len_cokernel] at this
  linarith

theorem rank_koszul_map {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C] (N : A.Mod C) (F : C ⥤ D) [F.Additive] (a) (x : Fin n → B) :
    rank ((N.map F).koszul a x) = rank (F.map (N.koszul a x)) := by
  rw [koszul, koszul, ← rank_matrix_map]; simp [apply_ite F.map]

theorem homology_map (F : C ⥤ D) [F.Additive] [F.PreservesMonomorphisms] [F.PreservesEpimorphisms] {c} [Scales F c] (a) (x : Fin n → B) :
    (N.map F).homology a x = c * N.homology a x := by
  rw [homology, rank_koszul_map, rank_map F, homology]; simp only [len_obj F, ← mul_sum]; ring

omit [SemiLength C] in
theorem koszul_koszul (h : A.IsChain a x) : N.koszul a x ≫ N.koszul a x = 0 := by
  have e (K) : N.koszul a x ≫ biproduct.π _ K = ∑ i ∈ K, sign i K • biproduct.π (fun I => N.obj (a #I)) (K.erase i) ≫ N.act _ _ (x i) := by
    ext I; simp only [koszul, biproduct.matrix_π, biproduct.ι_desc, comp_sum]
    exact sum_congr rfl fun i _ => by obtain rfl | e := eq_or_ne (K.erase i) I; exacts [by simp [sign], by simp [e, e.symm]]
  refine biproduct.hom_ext _ _ fun K => ?_
  simp only [Category.assoc, e, comp_sum, comp_zsmul, reassoc_of% e, sum_comp, zsmul_comp, smul_sum, sum_sigma', zero_comp]
  refine sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ (by simp +contextual [Sigma.ext_iff]) (by simp +contextual [eq_comm]) fun _ _ => rfl
  simp only [Sigma.forall, mem_sigma]
  rintro i k ⟨p, q⟩
  obtain ⟨c, p'⟩ := mem_erase.1 q
  have s (i) {k} (m : k ∈ K) : sign i (K.erase k) = if k < i then -sign i K else sign i K := by
    conv_rhs => rw [← insert_erase m, sign_insert i (notMem_erase k K)]
    split_ifs <;> simp
  rw [← N.act_mul (h.erase p) (h.erase q), ← N.act_mul (h.erase p') (h.erase (mem_erase.2 ⟨c.symm, p⟩)), s _ p, s _ p', erase_right_comm, h.comm i k]
  obtain l | l := c.lt_or_gt <;> simp [l, l.not_gt, smul_comm (sign i K)]

variable {N} {u : M ⟶ N} {v : N ⟶ P}

omit [SemiLength C] in
theorem koszul_comm (h : A.IsChain a x) (u : M ⟶ N) :
    M.koszul a x ≫ biproduct.map (fun _ => u.app _) = biproduct.map (fun _ => u.app _) ≫ N.koszul a x := by
  ext K I
  simp only [koszul, Category.assoc, biproduct.map_π, biproduct.matrix_π_assoc, biproduct.matrix_π, biproduct.ι_desc_assoc, biproduct.ι_map_assoc,
    biproduct.ι_desc, sum_comp, comp_sum]
  exact sum_congr rfl fun i m => by split_ifs with e; exacts [by subst e; simp [u.comm (h.erase m)], by simp]

theorem homology_short (h : A.IsChain a x) (z : u ≫ v = 0) : letI e := ∑ I : Finset (Fin n), shortError (u.app (a #I)) (v.app _)
    M.homology a x ≤ N.homology a x + P.homology a x + e ∧ N.homology a x ≤ M.homology a x + P.homology a x + e ∧
      P.homology a x ≤ M.homology a x + N.homology a x + e := by
  have z : biproduct.map (fun I : Finset (Fin n) => u.app (a #I)) ≫ biproduct.map (fun _ => v.app _) = 0 :=
    biproduct.hom_ext _ _ fun _ => by simp [show ∀ a, u.app a ≫ v.app a = 0 from fun a => congr(($z).app a)]
  have p := rank_ladder z (koszul_comm h u) (koszul_comm h v)
  have q := And.intro (rank_cross z (N.koszul_koszul h)) (rank_cross (N.koszul_koszul h) z)
  have r := shortError_spec z
  simp only [rank_biproduct_map, len_biproduct] at p q r
  simp only [homology, shortError, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem IsShort.shortError (h : IsShort u v) (a) : shortError (u.app a) (v.app a) = 0 := by
  have := h.mono; have := h.epi
  rw [Lifting.shortError, rank_of_mono, rank_of_epi, h.len_eq]; ring

theorem IsShort.homology (s : IsShort u v) (h : A.IsChain a x) : M.homology a x ≤ N.homology a x + P.homology a x ∧
    N.homology a x ≤ M.homology a x + P.homology a x ∧ P.homology a x ≤ M.homology a x + N.homology a x := by
  simpa [s.shortError] using homology_short h s.zero

theorem abs_homology_sub_le (h : A.IsChain a x) (u : M ⟶ N) : |M.homology a x - N.homology a x| ≤ ∑ I : Finset (Fin n), isoError (u.app (a #I)) := by
  set f := biproduct.map fun I : Finset (Fin n) => u.app (a #I) with e
  have p := And.intro (rank_sylvester (M.koszul a x) f) (rank_comp_le_left (M.koszul a x) f)
  have q := And.intro (rank_sylvester f (N.koszul a x)) (rank_comp_le_right f (N.koszul a x))
  simp only [e, koszul_comm h u, rank_biproduct_map, len_biproduct] at p q
  simp only [homology, isoError_eq, sum_add_distrib, sum_sub_distrib, ← mul_sum, abs_le]
  constructor <;> linarith

end SteinbergForms.Lifting.Degrees.Mod
