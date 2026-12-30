import Gln.GaussianModel.Varieties.Rounding.Defs

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Round
open CategoryTheory Limits RamanujanBound Finset
variable {P Q C D : Type*} [Category P] [Category Q] [Category C] [Abelian C] [SemiLength C] [Category D] [Abelian D] [SemiLength D]

section
variable {X Y Z U V : C} {f : X ⟶ Y} {g : Y ⟶ Z}

def gap (f : X ⟶ Y) (g : Y ⟶ Z) : ℝ := len X + len Y + len Z - 2 * (rank f + rank g)

theorem gap_nonneg (z : f ≫ g = 0) : 0 ≤ gap f g := by
  unfold gap; linarith [rank_add_rank_le z, rank_le_src f, rank_le_tgt g]

theorem rank_three (z : f ≫ g = 0) {u : U ⟶ Y} {v : Y ⟶ V} (z' : u ≫ v = 0) : rank u + rank (f ≫ v) + rank g ≤ len Y + rank (u ≫ g) := by
  have a := rank_frobenius (kernel.lift g (kernel.ι (u ≫ g) ≫ u) (by simp)) (kernel.ι g) v
  have b := rank_comp_le_right (kernel.lift g f z) (kernel.ι g ≫ v)
  simp only [kernel.lift_ι, kernel.lift_ι_assoc, Category.assoc, z', comp_zero, rank_zero, rank_of_mono (kernel.ι g), len_kernel] at a b
  linarith [rank_comp_eq u g]

theorem homology_three (z : f ≫ g = 0) {a : X ⟶ X} {b : Y ⟶ Y} {c : Z ⟶ Z} (bb : b ≫ b = 0) (l : a ≫ f = f ≫ b) (r : b ≫ g = g ≫ c) :
    |len X - 2 * rank a - (len Z - 2 * rank c)| ≤ len Y - 2 * rank b + 3 * gap f g ∧
      len Y - 2 * rank b ≤ len X - 2 * rank a + (len Z - 2 * rank c) + 3 * gap f g := by
  have h₁ := rank_frobenius f b g
  rw [show f ≫ b ≫ g = 0 by rw [r, reassoc_of% z, zero_comp], rank_zero] at h₁
  have h₂ := l ▸ rank_sylvester a f; have h₃ := l ▸ rank_comp_le_left a f
  have h₄ := r ▸ rank_sylvester g c; have h₅ := r ▸ rank_comp_le_right g c
  have := rank_three z bb; have := rank_three bb z; have := rank_add_rank_le z; have := rank_le_src f; have := rank_le_tgt g
  unfold gap; refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_⟩ <;> linarith

end

section
variable {M N K : P ⥤ C}

theorem Mat.comm [Preadditive Q] [HasFiniteBiproducts Q] {M N : P ⥤ Q} (m : Mat P) (f : M ⟶ N) :
    (m.map M).hom ≫ biproduct.map (fun j => f.app (m.tgt j)) = biproduct.map (fun i => f.app (m.src i)) ≫ (m.map N).hom := by
  ext; simp

@[reassoc] theorem Mat.map_hom [Preadditive P] [HasFiniteBiproducts P] [Preadditive Q] [HasFiniteBiproducts Q] (m : Mat P) (F : P ⥤ Q) [F.Additive] :
    (F.mapBiproduct _).inv ≫ F.map m.hom = (m.map F).hom ≫ (F.mapBiproduct _).inv := biproduct.hom_ext' _ _ fun i => by
  simp only [Functor.mapBiproduct_inv]
  erw [biproduct.ι_desc_assoc, biproduct.ι_matrix_assoc, biproduct.lift_desc]
  rw [← F.map_comp, biproduct.ι_matrix, biproduct.lift_eq]; simp

theorem Mat.rank_map [Preadditive Q] [HasFiniteBiproducts Q] (m : Mat Q) (F : Q ⥤ C) [F.Additive] : rank (F.map m.hom) = ranks F m :=
  (rank_congr (F.mapBiproduct _).symm (F.mapBiproduct _).symm (m.map_hom F)).symm

@[simp] theorem ranks_nonneg (M : P ⥤ C) (m) : 0 ≤ ranks M m := rank_nonneg _

@[simp] theorem ranks_of (M : P ⥤ C) {X Y} (f : X ⟶ Y) : ranks M (.of f) = rank (M.map f) :=
  rank_congr (biproductUniqueIso _) (biproductUniqueIso _) (by ext; simp [biproduct.lift_desc])

theorem ranks_le (M : P ⥤ C) (m) : ranks M m ≤ ∑ i, len (M.obj (m.src i)) := (rank_le_src _).trans (by simp)

theorem ranks_le_of_mono (f : M ⟶ N) [∀ X, Mono (f.app X)] (m) : ranks M m ≤ ranks N m :=
  (rank_comp_mono ..).ge.trans ((congrArg rank (m.comm f)).trans_le (rank_comp_le_right ..))

theorem ranks_le_of_epi (f : M ⟶ N) [∀ X, Epi (f.app X)] (m) : ranks N m ≤ ranks M m :=
  (rank_epi_comp ..).ge.trans ((congrArg rank (m.comm f)).ge.trans (rank_comp_le_left ..))

theorem ranks_congr (e : M ≅ N) : ranks M = ranks N := funext fun m => (ranks_le_of_mono e.hom m).antisymm (ranks_le_of_mono e.inv m)

theorem ranks_scale (M : P ⥤ C) (F : C ⥤ D) [F.Additive] {c : ℝ} (h : ∀ {X Y} (f : X ⟶ Y), rank (F.map f) = c * rank f) : ranks (M ⋙ F) = c • ranks M :=
  funext fun m => ((m.map M).rank_map F).symm.trans (h _)

@[simp] theorem ranks_lenFunctor [Linear ℚ C] [Linear ℚ D] (M : P ⥤ C) (F : LenFunctor ℚ C D 1) : ranks (M ⋙ F.toFunctor) = ranks M :=
  (ranks_scale M _ (rank_map F.toFunctor)).trans (one_smul ..)

theorem coranks_eq [Preadditive Q] {F G : P ⥤ Q} (u : F ⟶ G) (M : Q ⥤ C) [M.Additive] (p : G ⋙ M ⟶ N) [∀ X, Epi (p.app X)]
    (z : ∀ X, M.map (u.app X) ≫ p.app X = 0) (e : ∀ X, rank (M.map (u.app X)) + len (N.obj X) = len (M.obj (G.obj X))) :
    coranks u (ranks M) = ranks N := funext fun m => by
  classical
  let q := biproduct.map fun j => p.app (m.tgt j)
  let v := biproduct.map fun j => M.map (u.app (m.tgt j))
  let ι := biproduct.ι fun i => M.obj (Sum.elim (fun j => F.obj (m.tgt j)) (m.map G).src i)
  have key {A} (b : A ⟶ _) (s : _ ⟶ A) (t : _ ⟶ A) (t' : A ⟶ _) (hs : s ≫ b = v) (ht : t ≫ b = (m.map (G ⋙ M)).hom)
      (ht' : b ≫ q = t' ≫ (m.map (G ⋙ M)).hom ≫ q) : rank b - rank v = ranks N m := by
    have h₁ : rank ((m.map (G ⋙ M)).hom ≫ q) = ranks N m := by rw [m.comm p, rank_epi_comp]; rfl
    have h₂ := rank_comp_le_right t (b ≫ q); have h₃ := rank_comp_le_right t' ((m.map (G ⋙ M)).hom ≫ q)
    have h₄ := rank_frobenius s b q; have h₅ := rank_sylvester b q
    rw [reassoc_of% ht] at h₂; rw [← ht'] at h₃; rw [reassoc_of% hs, hs, show v ≫ q = 0 by ext; simp [v, q, z], rank_zero] at h₄
    have h₆ : rank v + rank q = len (⨁ fun j => M.obj (G.obj (m.tgt j))) := by simp [v, q, ← e, sum_add_distrib, rank_of_epi (p.app _)]
    linarith
  simp only [coranks, ContinuousLinearMap.pi_apply, sub_apply, _root_.sum_apply, ContinuousLinearMap.proj_apply, ranks_of, ← rank_biproduct_map]
  refine key _ (biproduct.desc fun j => ι (.inl j)) (biproduct.desc fun j => ι (.inr j))
    (biproduct.desc (Sum.rec (fun _ => 0) fun i => biproduct.ι (fun i => M.obj (G.obj (m.src i))) i)) ?_ (by ext; simp [ι]) ?_
  · ext i j; obtain rfl | n := eq_or_ne i j
    · simp [ι, v]
    · simp [ι, v, n, n.symm]
  · refine biproduct.hom_ext _ _ fun j => biproduct.hom_ext' _ _ ?_
    rintro (i | i)
    · obtain rfl | n := eq_or_ne j i
      · simp [q, z]
      · simp [q, n]
    · simp [q]

@[simp] theorem Mat.homology_ranks (m : Mat P) (M : P ⥤ C) : m.homology (ranks M) = len (⨁ (m.map M).src) - 2 * rank (m.map M).hom := by
  simp [Mat.homology]; rfl

omit [SemiLength C] in
theorem additive_of_mono [Preadditive P] (f : M ⟶ N) [∀ X, Mono (f.app X)] [N.Additive] : M.Additive := ⟨(cancel_mono (f.app _)).1 (by simp)⟩
omit [SemiLength C] in
theorem additive_of_epi [Preadditive P] (f : M ⟶ N) [∀ X, Epi (f.app X)] [M.Additive] : N.Additive :=
  ⟨(cancel_epi (f.app _)).1 (by simp only [Preadditive.comp_add, ← f.naturality, M.map_add, Preadditive.add_comp])⟩

end

namespace Graded
variable {r w : ℕ} {B : Graded r} {σ : Type} {tw : σ → ℚ}

@[ext] theorem hom_ext {P Q : B.Free tw} {f g : P ⟶ Q} (h : f.1 = g.1) : f = g := Subtype.ext h

abbrev forget : B.Free tw ⥤ B.Space := { obj P := P.V, map f := f.1 }
instance : (forget : B.Free tw ⥤ _).Additive where

theorem axis_comm (V : B.Space) (i j) {a b b' c : σ} (e : tw b = tw b') :
    axis (tw := tw) V i a b ≫ axis V j b c = axis V j a b' ≫ axis V i b' c := by
  simp only [axis, e]; split_ifs <;> first | exact hom_ext (B.central ..) | simp

theorem koszul_sq [Preadditive P] {ι : Type} [Fintype ι] [LinearOrder ι] {X : Finset ι → P} (x : ι → ∀ T U, X T ⟶ X U)
    (comm : ∀ i j T U U' W, #U = #U' → x i T U ≫ x j U W = x j T U' ≫ x i U' W) (T W) :
    ∑ U, (∑ j ∈ U, if U.erase j = T then Koszul.sign j U • x j T U else 0) ≫ (∑ j ∈ W, if W.erase j = U then Koszul.sign j W • x j U W else 0) = 0 := by
  simp only [Preadditive.comp_sum]
  rw [sum_comm]
  simp only [comp_ite, comp_zero, sum_ite_eq, mem_univ, ite_true]
  simp only [Preadditive.sum_comp]
  rw [sum_sigma']
  refine sum_involution (fun p _ => ⟨p.2, p.1⟩) (fun ⟨i, j⟩ m => ?_) (by grind) (by grind) (by simp)
  obtain ⟨mi, n, mj⟩ : i ∈ W ∧ j ≠ i ∧ j ∈ W := by simpa using m
  dsimp only; rw [erase_right_comm]
  split_ifs
  · simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, comm j i T (W.erase i) (W.erase j) W (by simp [mi, mj]), ← add_smul,
      Koszul.sign_erase _ mi, Koszul.sign_erase _ mj]
    obtain l | l := n.lt_or_gt <;> simp [l, l.not_gt, mul_comm]
  · simp

variable {M N K : B.Window w ⥤ C} {f : M ⟶ N} {g : N ⟶ K} {π : CatCenter B.Space}

theorem koszul_hom_sq [Preadditive Q] [HasFiniteBiproducts Q] (M : B.Free tw ⥤ Q) [M.Additive] (V) {a : Finset (Fin (r + 1)) → σ} (h : ∀ T U, #T = #U → a T = a U) :
    ((koszul tw V a).map M).hom ≫ ((koszul tw V a).map M).hom = 0 := by
  ext W T
  simp only [Category.assoc, biproduct.matrix_π, biproduct.ι_matrix_assoc, biproduct.lift_desc, ← M.map_comp, ← M.map_sum, zero_comp, comp_zero]
  rw [koszul_sq (X := fun T => (⟨V, a T⟩ : B.Free tw)) (fun j T U => axis V j _ _) fun i j _ _ _ _ e => axis_comm V i j (congrArg tw (h _ _ e)), M.map_zero]

instance : SemiLength (B.Window w ⥤ C) where
  len M := ∑ a, len (M.obj ⟨B.unit, a⟩)
  len_nonneg _ := sum_nonneg (by simp)
  len_add S h := (sum_congr rfl fun a _ => len_add _ (h.map_of_exact ((evaluation (B.Window w) C).obj ⟨B.unit, a⟩))).trans sum_add_distrib

theorem len_def (M : B.Window w ⥤ C) : len M = ∑ a, len (M.obj ⟨B.unit, a⟩) := rfl

theorem rank_def (f : M ⟶ N) : rank f = ∑ a, rank (f.app ⟨B.unit, a⟩) :=
  (len_def _).trans <| sum_congr rfl fun a _ => by exact (rank_map_eq_len ((evaluation (B.Window w) C).obj ⟨B.unit, a⟩) f).symm

theorem gap_def (f : M ⟶ N) (g : N ⟶ K) : gap f g = ∑ a, gap (f.app ⟨B.unit, a⟩) (g.app _) := by
  simp only [gap, len_def, rank_def, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]

@[simp] theorem size_ranks (M : B.Window w ⥤ C) : B.size w (ranks M) = len M := by simp [size, len_def]

theorem len_unit_le (M : B.Window w ⥤ C) (a) : len (M.obj ⟨B.unit, a⟩) ≤ len M :=
  single_le_sum (f := fun a => len (M.obj ⟨B.unit, a⟩)) (by simp) (mem_univ a)

theorem defect_ranks (M : B.Window w ⥤ C) : B.defect w (ranks M) =
    ∑ a, (len (⨁ ((koszul _ B.unit (term a)).map M).src) - 2 * rank ((koszul _ B.unit (term a)).map M).hom) := by
  simp only [defect, _root_.sum_apply, Mat.homology_ranks]

theorem defect_nonneg (M : B.Window w ⥤ C) [M.Additive] : 0 ≤ B.defect w (ranks M) :=
  defect_ranks M ▸ sum_nonneg fun a _ => by linarith [rank_add_rank_le (koszul_hom_sq M B.unit (a := term a) (by simp))]

variable (r w) in
def terms : ℝ := (w + 1) * (3 * 2 ^ (r + 1))

theorem terms_pos : 0 < terms r w := by unfold terms; positivity

theorem defect_three [N.Additive] (z : f ≫ g = 0) : |B.defect w (ranks M) - B.defect w (ranks K)| ≤ B.defect w (ranks N) + terms r w * gap f g ∧
    B.defect w (ranks N) ≤ B.defect w (ranks M) + B.defect w (ranks K) + terms r w * gap f g := by
  have z' (P) : f.app P ≫ g.app P = 0 := NatTrans.congr_app z P
  have h (a : Fin (w + 1)) := homology_three (by ext; simp [z']) (koszul_hom_sq N B.unit (a := term a) (by simp))
    ((koszul _ B.unit (term a)).comm f) ((koszul _ B.unit (term a)).comm g)
  have l (a : Fin (w + 1)) : gap (biproduct.map fun T => f.app ⟨B.unit, term a T⟩) (biproduct.map fun T => g.app ⟨B.unit, term a T⟩) ≤ 2 ^ (r + 1) * gap f g := by
    refine le_trans (b := ∑ T, gap (f.app ⟨B.unit, term a T⟩) (g.app _)) (by simp [gap, sum_add_distrib, ← mul_sum]) ((sum_le_card_nsmul _ _ (gap f g) fun T _ => ?_).trans (by simp))
    rw [gap_def f]; exact single_le_sum (f := fun a => gap (f.app ⟨B.unit, a⟩) (g.app _)) (fun _ _ => gap_nonneg (z' _)) (mem_univ _)
  rw [show terms r w * gap f g = ∑ _ : Fin (w + 1), 3 * (2 ^ (r + 1) * gap f g) by simp [terms]; ring]
  simp only [defect_ranks]
  rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  exact ⟨(abs_sum_le_sum_abs ..).trans (sum_le_sum fun a _ => by grw [← l a]; exact (h a).1), sum_le_sum fun a _ => by grw [← l a]; exact (h a).2⟩

theorem defect_le (M : B.Window w ⥤ C) : B.defect w (ranks M) ≤ terms r w * len M := by
  rw [defect_ranks]
  refine (sum_le_card_nsmul _ _ (3 * (2 ^ (r + 1) * len M)) fun a _ => ?_).trans (by simp [terms, mul_assoc])
  have := sum_le_card_nsmul univ _ _ fun T _ => len_unit_le M (term a T)
  simp only [card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  rw [len_biproduct]
  linarith [rank_nonneg ((koszul _ B.unit (term a)).map M).hom, mul_nonneg (pow_nonneg zero_le_two (r + 1)) (len_nonneg M)]

theorem Kills.of_le {N : B.Window w ⥤ D} (h : Kills π (ranks N)) (l : ∀ m, ranks M m ≤ ranks N m) : Kills π (ranks M) :=
  fun P f e => ((l _).trans (h P f e).le).antisymm (ranks_nonneg ..)

theorem kills_zero (M : B.Window w ⥤ C) [M.Additive] : Kills 0 (ranks M) := fun P f e => by simp [show f = 0 from hom_ext e]

end Graded
end GaussianVarieties.Round
