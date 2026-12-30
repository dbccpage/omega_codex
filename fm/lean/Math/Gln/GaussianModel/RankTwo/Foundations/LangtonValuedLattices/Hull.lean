import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.MeanLength

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P Q ι κ : Type} [Finite ι] [Finite κ] {M J X Y Z : K.Mod ι} {B C : P → K.Mod ι} {Λ Λ' c t ε : ℝ}

namespace Weight

variable (w : Weight P)

theorem lenHull_le (Λ : ℝ) (B : P → K.Mod ι) (i : J ≤ M) (v : M ≲ J := by within) (u : M ≲ᵤ B := by within_all) (l : 0 ≤ Λ := by positivity) :
    w.lenHull Λ M B ≤ len M J + Λ * w.lenShare B J :=
  ciInf_le (f := fun J : {J // J ≤ M ∧ M ≲ J} => len M J.1 + Λ * w.lenShare B J.1)
    ⟨0, Set.forall_mem_range.2 fun J => add_nonneg (len_nonneg ..) (mul_nonneg l (w.lenShare_nonneg _ _ (u.of_within J.2.1.within)))⟩ ⟨J, i, v⟩

theorem lenHull_le_inf (Λ : ℝ) (M : K.Mod ι) (B : P → K.Mod ι) (J) (v : M ≲ J := by within) (u : M ≲ᵤ B := by within_all)
    (l : 0 ≤ Λ := by positivity) : w.lenHull Λ M B ≤ len M J + Λ * w.lenShare B (M ⊓ J) := by
  simpa only [len_inf] using w.lenHull_le Λ B (inf_le_left (a := M) (b := J))

theorem le_lenHull (h : ∀ J ≤ M, M ≲ J → c ≤ len M J + Λ * w.lenShare B J) : c ≤ w.lenHull Λ M B :=
  have : Nonempty {J // J ≤ M ∧ M ≲ J} := ⟨⟨M, le_rfl, .rfl⟩⟩
  le_ciInf fun J => h J.1 J.2.1 J.2.2

theorem le_lenHull_of_le (z : ∀ z, Z ≤ B z) (i : Z ≤ M) (h : ∀ J ≤ M, Z ≤ J → M ≲ J → c ≤ len M J + Λ * w.lenShare B J) : c ≤ w.lenHull Λ M B :=
  w.le_lenHull fun J j v => by grw [h (J ⊔ Z) (sup_le j i) le_sup_right (by within), w.lenShare_sup_of_le z, len_mono_right M le_sup_left v]

theorem lenHull_nonneg (M : K.Mod ι) (B : P → K.Mod ι) (u : M ≲ᵤ B := by within_all) (l : 0 ≤ Λ := by positivity) : 0 ≤ w.lenHull Λ M B :=
  w.le_lenHull fun J _ _ => add_nonneg (len_nonneg ..) (mul_nonneg l (w.lenShare_nonneg B J))

theorem lenHull_le_len (Λ : ℝ) (M : K.Mod ι) (z : ∀ z, Z ≤ B z) (v : M ≲ Z := by within) (l : 0 ≤ Λ := by positivity) : w.lenHull Λ M B ≤ len M Z := by
  simpa [w.lenShare_eq_zero fun x => inf_le_right.trans (z x)] using w.lenHull_le_inf Λ M B Z v ((WithinAll.const v).mono z)

theorem lenHull_le_mul (Λ : ℝ) (M : K.Mod ι) (B : P → K.Mod ι) (u : M ≲ᵤ B := by within_all) (l : 0 ≤ Λ := by positivity) :
    w.lenHull Λ M B ≤ Λ * w.lenShare B M := by simpa using w.lenHull_le Λ B (le_refl M)

theorem lenHull_le_lenHull_add {w' : Weight Q} {C : Q → K.Mod ι} (h : ∀ J ≤ M, M ≲ J → Λ * w.lenShare B J ≤ Λ' * w'.lenShare C J + ε)
    (u : M ≲ᵤ B := by within_all) (l : 0 ≤ Λ := by positivity) : w.lenHull Λ M B ≤ w'.lenHull Λ' M C + ε :=
  sub_le_iff_le_add.1 <| w'.le_lenHull fun J j v => by linarith [w.lenHull_le Λ B j, h J j v]

theorem lenHull_le_add_len (Λ : ℝ) (M X : K.Mod ι) (B : P → K.Mod ι) (v : M ≲ X := by within) (u : X ≲ᵤ B := by within_all)
    (l : 0 ≤ Λ := by positivity) : w.lenHull Λ M B ≤ w.lenHull Λ X B + len M X :=
  sub_le_iff_le_add.1 <| w.le_lenHull fun J j v' => by
    grw [w.lenHull_le_inf Λ M B J, w.lenShare_le_lenShare B (inf_le_right (a := M) (b := J)), len_triangle M X J]; linarith

@[gcongr] theorem lenHull_mono (p : Λ ≤ Λ') (i : X ≤ M) (b : ∀ z, C z ≤ B z) (u : M ≲ᵤ C := by within_all) (l : 0 ≤ Λ := by positivity) :
    w.lenHull Λ X B ≤ w.lenHull Λ' M C := by
  have := u.mono b
  grw [w.lenHull_le_add_len Λ X M B, len_of_le i, add_zero, ← add_zero (w.lenHull Λ' M C)]
  refine w.lenHull_le_lenHull_add fun J j _ => ?_
  grw [w.lenShare_mono b (le_refl J) (u.of_within j.within), add_zero]
  exact mul_le_mul_of_nonneg_right p (w.lenShare_nonneg _ _ (u.of_within j.within))

theorem lenHull_congr (h : ∀ z, M ⊓ B z = M ⊓ C z) : w.lenHull Λ M B = w.lenHull Λ M C :=
  iInf_congr fun J => by rw [← w.lenShare_inf_kernel J.2.1 B, ← w.lenShare_inf_kernel J.2.1 C]; simp only [h]

@[simp] theorem lenHull_map (e : P → Q) (Λ : ℝ) (M) (B : Q → K.Mod ι) : (w.map e).lenHull Λ M B = w.lenHull Λ M fun z => B (e z) := rfl

@[simp] theorem lenHull_move (g) (Λ : ℝ) (M : K.Mod ι) (B : P → K.Mod ι) : w.lenHull Λ (move g M) (fun z => move g (B z)) = w.lenHull Λ M B :=
  (Equiv.iInf_congr (.subtypeEquiv ⟨fun J => move g J, fun J => move g⁻¹ J, move_inv_move g, move_move_inv g⟩ (by simp))
    fun J => by simp [len_move]).symm

theorem lenHull_twist (t Λ : ℝ) (M : K.Mod ι) (B : P → K.Mod ι) (u : M ≲ᵤ B := by within_all) :
    w.lenHull Λ (twist t M) (fun z => twist t (B z)) = w.lenHull Λ M B :=
  (Equiv.iInf_congr (.subtypeEquiv ⟨fun J => twist t J, fun J => twist (-t) J, fun _ => by simp, fun _ => by simp⟩ (by simp))
    fun J => by simp [len_twist _ _ _ J.2.2, w.lenShare_twist _ _ _ (u.of_within J.2.1.within)]).symm

theorem lenHull_le_add_kernel (Λ : ℝ) (M : K.Mod ι) (B C : P → K.Mod ι) (u : M ≲ᵤ B := by within_all) (v : M ≲ᵤ C := by within_all)
    (l : 0 ≤ Λ := by positivity) : w.lenHull Λ M B ≤ w.lenHull Λ M C + Λ * w fun z => len (M ⊓ C z) (B z) :=
  w.lenHull_le_lenHull_add fun J j _ => by
    grw [w.lenShare_le_add_kernel B C J (u.of_within j.within) (v.of_within j.within), ← mul_add,
      w.mono (fun z => len_mono_left (inf_le_inf_right (C z) j) (B z) (inf_le_left.trans_within (u.within z)))
        (bdd_len_of_le (fun _ => inf_le_left.trans j) B) (bdd_len_of_le (fun _ => inf_le_left) B)]

theorem lenHull_le_quot_add (Λ : ℝ) (M X : K.Mod ι) (B : P → K.Mod ι) (u : M ⊔ X ≲ᵤ B := by within_all) (l : 0 ≤ Λ := by positivity) :
    w.lenHull Λ M B ≤ w.lenHull Λ M (fun z => B z ⊔ X) + Λ * w.lenShare B X :=
  w.lenHull_le_lenHull_add fun J j _ => by grw [w.lenShare_le_lenShare B (le_sup_left (a := J) (b := X)), w.lenShare_sup B J X]; linarith

theorem lenHull_add_quot (Λ : ℝ) (i : X ≤ M) (B : P → K.Mod ι) (u : M ≲ᵤ B := by within_all) (l : 0 ≤ Λ := by positivity) :
    w.lenHull Λ X B + w.lenHull Λ M (fun z => B z ⊔ X) ≤ w.lenHull Λ M B := w.le_lenHull fun J j v => by
  grw [w.lenHull_le_inf Λ X B J, w.lenHull_le Λ (fun z => B z ⊔ X) (sup_le i j), w.lenShare_quot le_sup_left B, len_eq_of_le_left i J]
  linarith [mul_le_mul_of_nonneg_left (w.lenShare_submodular B X J) l]

theorem len_le_lenShare (Λ : ℝ) (i : Y ≤ M) (z : ∀ z, Z ≤ B z) (v : M ≲ Z := by within) (l : 0 ≤ Λ := by positivity) :
    len Y Z ≤ len M Z - w.lenHull Λ M B + Λ * w.lenShare B Y := by
  have u := (WithinAll.const v).mono z
  have := w.lenHull_le_inf Λ M B (Y ⊔ Z)
  rw [inf_comm, sup_inf_assoc_of_le _ i, w.lenShare_sup_of_le fun x => inf_le_left.trans (z x)] at this
  linarith [len_eq_of_le_left i Z]

theorem concaveOn_lenHull (M : K.Mod ι) (B : P → K.Mod ι) (u : M ≲ᵤ B := by within_all) : ConcaveOn ℝ (Set.Ici 0) (w.lenHull · M B) :=
  ⟨convex_Ici 0, fun x (p : 0 ≤ x) y (q : 0 ≤ y) a b _ _ e => w.le_lenHull fun J j v => by
    simp only [smul_eq_mul]; grw [w.lenHull_le x B j, w.lenHull_le y B j]; linear_combination len M J * e⟩

theorem mul_lenHull_le (Λ : ℝ) (M : K.Mod ι) (B : P → K.Mod ι) (t1 : t ≤ 1) (t0 : 0 ≤ t := by positivity) (u : M ≲ᵤ B := by within_all)
    (l : 0 ≤ Λ := by positivity) : t * w.lenHull Λ M B ≤ w.lenHull (t * Λ) M B :=
  w.le_lenHull fun J j v => by grw [w.lenHull_le Λ B j]; linarith [mul_le_of_le_one_left (len_nonneg M J) t1]

theorem price_lenHull_le_add_of_le (M : K.Mod ι) (B : P → K.Mod ι) (p : Λ ≤ Λ') (u : M ≲ᵤ B := by within_all) (l : 0 ≤ Λ := by positivity) :
    w.lenHull Λ' M B ≤ w.lenHull Λ M B + (Λ' - Λ) * w.lenShare B M :=
  w.lenHull_le_lenHull_add (fun J j _ => by linarith [mul_le_mul_of_nonneg_left (w.lenShare_le_lenShare B j) (sub_nonneg.2 p)]) u (l.trans p)

theorem lenHull_of_le_one (M : K.Mod ι) (B : P → K.Mod ι) (o : Λ * w.mass ≤ 1) (u : M ≲ᵤ B := by within_all) (l : 0 ≤ Λ := by positivity) :
    w.lenHull Λ M B = Λ * w.lenShare B M := (w.lenHull_le_mul Λ M B).antisymm <| w.le_lenHull fun J j v => by
  grw [w.lenShare_le_add_len B M J]; linarith [mul_le_of_le_one_left (len_nonneg M J) o]

theorem lengthDeficit_nonneg (Λ : ℝ) (M : K.Mod ι) (B : P → K.Mod ι) (u : M ≲ᵤ B := by within_all) (l : 0 ≤ Λ := by positivity) :
    0 ≤ w.lengthDeficit Λ M B := sub_nonneg.2 (w.lenHull_le_mul Λ M B)

theorem mul_lenShare_quot_le (Λ : ℝ) (M X : K.Mod ι) (B : P → K.Mod ι) (v : M ≲ X := by within) (u : M ≲ᵤ B := by within_all)
    (l : 0 ≤ Λ := by positivity) : Λ * w.lenShare (fun z => B z ⊔ X) M ≤ len M X + w.lengthDeficit Λ M B := by
  grw [w.lenShare_mono (fun z => sup_le_sup_left (inf_le_right (a := M) (b := X)) (B z)) (le_refl M), w.lenShare_quot inf_le_left B, lengthDeficit]
  linarith [w.lenHull_le_inf Λ M B X]

theorem lengthDeficit_le (h : ∀ J ≤ M, M ≲ J → Λ * w.lenShare (fun z => B z ⊔ J) M ≤ len M J + c) (u : M ≲ᵤ B := by within_all) :
    w.lengthDeficit Λ M B ≤ c := sub_le_comm.1 <| w.le_lenHull fun J j v => by have := h J j v; rw [w.lenShare_quot j B] at this; linarith

@[gcongr] theorem lengthDeficit_mono (p : Λ' ≤ Λ) (b : ∀ z, B z ≤ C z) (u : M ≲ᵤ B := by within_all) (l : 0 ≤ Λ := by positivity) :
    w.lengthDeficit Λ' M C ≤ w.lengthDeficit Λ M B := w.lengthDeficit_le (u := u.mono b) fun J _ v =>
  (mul_le_mul p (w.lenShare_mono (fun z => sup_le_sup_right (b z) J) le_rfl) (w.lenShare_nonneg _ _) l).trans (w.mul_lenShare_quot_le Λ M J B)

theorem lengthDeficit_le_of_le {w' : Weight P} (h : ∀ f, Bdd f → (∀ z, 0 ≤ f z) → Λ' * w' f ≤ Λ * w f) (u : M ≲ᵤ B := by within_all)
    (l : 0 ≤ Λ := by positivity) : w'.lengthDeficit Λ' M B ≤ w.lengthDeficit Λ M B :=
  w'.lengthDeficit_le fun J _ v => (h _ (bdd_len M fun z => B z ⊔ J) fun _ => len_nonneg ..).trans (w.mul_lenShare_quot_le Λ M J B)

theorem lengthDeficit_restrict_le (s : Set P) (Λ : ℝ) (M : K.Mod ι) (B : P → K.Mod ι) (u : M ≲ᵤ B := by within_all) (l : 0 ≤ Λ := by positivity) :
    (w.restrict s).lengthDeficit Λ M B ≤ w.lengthDeficit Λ M B :=
  lengthDeficit_le _ fun J _ v => by grw [w.lenShare_restrict_le s (fun z => B z ⊔ J) M, w.mul_lenShare_quot_le Λ M J B]

end Weight
end RankTwoForms
