import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.TensorProduct

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {β : Type*} {S : Set Site} {F : Finset β}
  {I I' J J' : K.Mod Unit} {Y Y' : K.Mod ι} {Z : K.Mod κ} {X : K.Sub ι} {Q Q' : K.Sub Unit} {s t : ℝ}

@[irreducible] def times (I : K.Mod Unit) (Y : K.Mod ι) : K.Mod ι := (I ⊡ Y).reindex (.punitProd ι)

instance : SMul (K.Mod Unit) (K.Mod ι) := ⟨times⟩
instance : Mul (K.Mod Unit) := ⟨times⟩
instance : One (K.Mod Unit) := ⟨ball 0⟩

theorem smul_eq_product (I : K.Mod Unit) (Y : K.Mod ι) : I • Y = (I ⊡ Y).reindex (.punitProd ι) := by show times I Y = _; rw [times]
theorem mul_eq_smul (I J : K.Mod Unit) : I * J = I • J := rfl
@[simp] theorem one_eq_ball : (1 : K.Mod Unit) = ball 0 := rfl

theorem smul_eq_product' (I : K.Mod Unit) (Y : K.Mod ι) : I • Y = (Y ⊡ I).reindex (.prodPUnit ι) := by
  rw [smul_eq_product, product_comm, reindex_reindex]; rfl

instance : CommMagma (K.Mod Unit) := ⟨fun I J => (smul_eq_product I J).trans (smul_eq_product' J I).symm⟩

@[simp] theorem apart_reindex (e : ι ≃ α) : Apart (Y.reindex e) Z ↔ Apart Y Z :=
  ⟨fun h => by simpa using show Apart ((Y.reindex e).reindex e.symm) Z by sites, by sites⟩

theorem Lies.smul (h : Lies S I) (h' : Lies S Y) : Lies S (I • Y) := smul_eq_product I Y ▸ (Lies S).reindex (Lies.product h h')
theorem Lies.mul (h : Lies S I) (h' : Lies S J) : Lies S (I * J) := Lies.smul h h'

theorem Lies.misses_smul {u} (h : Misses u I) (h' : Misses u Y) : Misses u (I • Y) := smul_eq_product I Y ▸ misses_reindex _ (misses_product h h')
grind_pattern Lies.misses_smul => Lies.Misses u (I • Y)
theorem Lies.misses_mul {u} (h : Misses u I) (h' : Misses u J) : Misses u (I * J) := misses_smul h h'
grind_pattern Lies.misses_mul => Lies.Misses u (I * J)
theorem Lies.misses_one {u} : Misses u (1 : K.Mod Unit) := misses_ball
grind_pattern Lies.misses_one => Lies.Misses u (1 : K.Mod Unit)
theorem Lies.misses_summands {u} (h : Misses u (Y.prod Z)) : Misses u Y ∧ Misses u Z := by simpa using And.intro (misses_map .fst h) (misses_map .snd h)
grind_pattern Lies.misses_summands => Lies.Misses u (Y.prod Z)
theorem Lies.summands (h : Lies S (Y.prod Z)) : Lies S Y ∧ Lies S Z := by simpa using And.intro ((Lies S).map (f := .fst) h) ((Lies S).map (f := .snd) h)
grind_pattern Lies.summands => (Lies S).Mem (Y.prod Z)

macro_rules | `(tactic| sites) => `(tactic| sites using [usr Lies.misses_product, usr Lies.misses_smul, usr Lies.misses_mul, usr Lies.misses_one,
  usr Lies.misses_summands, usr Lies.summands])

theorem reindex_unit_tens {L : Lin} (Q : L.Sub Unit) (X : L.Sub ι) : (Q.tens X).reindex (.punitProd ι) = X ⊓ Q.pow ι := by ext; simp [and_comm]

theorem smul_of_not_apart (h : ¬Apart I Y) : I • Y = sub (span Y ⊓ (span I).pow ι) := by
  rw [smul_eq_product, product_of_not_apart h, ← Lax.map_reindex, reindex_unit_tens]

@[simp] theorem span_smul (I : K.Mod Unit) (Y : K.Mod ι) : span (I • Y) = span Y ⊓ (span I).pow ι := by simp [smul_eq_product, reindex_unit_tens]
@[simp] theorem move_smul (g) (I : K.Mod Unit) (Y : K.Mod ι) : move g (I • Y) = move g I • move g Y := by simp [smul_eq_product]
@[simp] theorem twist_smul (t) (I : K.Mod Unit) (Y : K.Mod ι) : twist t I • Y = twist t (I • Y) := by simp [smul_eq_product]
@[simp] theorem smul_twist (t) (I : K.Mod Unit) (Y : K.Mod ι) : I • twist t Y = twist t (I • Y) := by simp [smul_eq_product]
@[simp] theorem ball_smul (t) (Y : K.Mod ι) : (ball t : K.Mod Unit) • Y = twist t Y := by ext; simp [smul_eq_product]
@[simp] theorem smul_ball_eq (t) (I : K.Mod Unit) : I • (ball t : K.Mod ι) = (twist t I).pow ι := by ext; simp [smul_eq_product]
@[simp] theorem bot_smul_eq (Y : K.Mod ι) : (⊥ : K.Mod Unit) • Y = ⊥ := by simp [smul_eq_product]
@[simp] theorem smul_bot_eq (I : K.Mod Unit) : I • (⊥ : K.Mod ι) = ⊥ := by simp [smul_eq_product]

@[simp] theorem sub_smul_eq (Q : K.Sub Unit) (Y : K.Mod ι) : sub Q • Y = sub (span Y ⊓ Q.pow ι) := by
  rw [smul_eq_product, sub_product, ← Lax.map_reindex, reindex_unit_tens]
@[simp] theorem smul_sub_eq (I : K.Mod Unit) (X : K.Sub ι) : I • sub X = sub (X ⊓ (span I).pow ι) := by
  rw [smul_eq_product, product_sub, ← Lax.map_reindex, reindex_unit_tens]
@[simp] theorem top_smul_eq (Y : K.Mod ι) : (⊤ : K.Mod Unit) • Y = sub (span Y) := by simpa using sub_smul_eq ⊤ Y
@[simp] theorem smul_top_eq (I : K.Mod Unit) : I • (⊤ : K.Mod ι) = (sub (span I)).pow ι := by simpa using smul_sub_eq (ι := ι) I ⊤

theorem smul_reindex (I : K.Mod Unit) (Y : K.Mod ι) (e : ι ≃ κ) : I • Y.reindex e = (I • Y).reindex e := by
  simp only [smul_eq_product, product_reindex, reindex_reindex]; rfl

theorem smul_le_span_pow (I : K.Mod Unit) (Y : K.Mod ι) : I • Y ≤ (sub (span I)).pow ι := by rw [← Lax.map_pow, ← span_le_iff]; simp
theorem smul_le_span (I : K.Mod Unit) (Y : K.Mod ι) : I • Y ≤ sub (span Y) := by rw [← span_le_iff]; simp

theorem smul_inf_eq (h : Apart I Y := by sites) (h' : Apart I Y' := by sites) : I • (Y ⊓ Y') = I • Y ⊓ I • Y' := by
  simp only [smul_eq_product, product_inf h h', reindex_inf]
theorem smul_sup_eq (h : Apart I Y := by sites) (h' : Apart I Y' := by sites) : I • (Y ⊔ Y') = I • Y ⊔ I • Y' := by
  simp only [smul_eq_product, product_sup h h', reindex_sup]
theorem inf_smul_eq (h : Apart I Y := by sites) (h' : Apart I' Y := by sites) : (I ⊓ I') • Y = I • Y ⊓ I' • Y := by
  simp only [smul_eq_product, inf_product h h', reindex_inf]
theorem sup_smul_eq (h : Apart I Y := by sites) (h' : Apart I' Y := by sites) : (I ⊔ I') • Y = I • Y ⊔ I' • Y := by
  simp only [smul_eq_product, sup_product h h', reindex_sup]

theorem smul_finsetSup {Y : β → K.Mod ι} (h : ∀ a ∈ F, Apart I (Y a) := by sites) : I • F.sup Y = F.sup fun a => I • Y a := by
  induction F using Finset.cons_induction with
  | empty => simp
  | cons a F _ ih =>
    obtain ⟨h, h'⟩ := (Finset.forall_mem_cons ..).1 h
    rw [Finset.sup_cons, Finset.sup_cons, smul_sup_eq, ih h']

theorem finsetSup_smul {I : β → K.Mod Unit} (h : ∀ a ∈ F, Apart (I a) Y := by sites) : F.sup I • Y = F.sup fun a => I a • Y := by
  induction F using Finset.cons_induction with
  | empty => simp
  | cons a F _ ih =>
    obtain ⟨h, h'⟩ := (Finset.forall_mem_cons ..).1 h
    rw [Finset.sup_cons, Finset.sup_cons, sup_smul_eq, ih h']

theorem smul_map (f : Mat ι κ) (h : Apart I Y := by sites) : I • Y.map f = (I • Y).map f := by
  simp only [smul_eq_product, product_map f h, reindex_eq_map, Lin.Sub.map_map]; ext; simp

theorem smul_comap (f : Mat κ ι) (h : Apart I Y := by sites) : I • Y.comap f = (I • Y).comap f ⊓ (sub (span I)).pow κ := by
  ext; simp [smul_eq_product, product_comap f h, and_comm]

theorem smul_prod_eq (h : Apart I Y := by sites) (h' : Apart I Z := by sites) : I • Y.prod Z = (I • Y).prod (I • Z) := by
  ext; simp [smul_eq_product, product_prod h h']

theorem smul_inf_sub (h : Apart I Y := by sites) (h' : Apart I (sub X) := by sites) : I • (Y ⊓ sub X) = I • Y ⊓ sub X := by
  have := smul_le_span_pow I Y
  rw [smul_inf_eq]; simp; order

theorem inf_sub_smul (h : Apart I Y := by sites) (h' : Apart (sub Q) Y := by sites) : (I ⊓ sub Q) • Y = I • Y ⊓ (sub Q).pow ι := by
  have := smul_le_span I Y
  rw [inf_smul_eq]; simp; order

theorem smul_inf_ker (f : Mat ι κ) (h : Apart I Y := by sites) : I • (Y ⊓ Lin.Sub.ker f) = I • Y ⊓ Lin.Sub.ker f := by
  simpa using smul_inf_sub (X := Lin.Sub.ker f) h

theorem smul_relImage {R : K.Sub (ι ⊕ κ)} (h : Apart I Y := by sites) (r : Apart I (sub R) := by sites) :
    I • (sub R).relImage Y = (sub R).relImage (I • Y) ⊓ (sub (span I)).pow κ := by
  ext w
  simp only [smul_eq_product, mem_reindex, mem_product_relImage h r, mem_inf, mem_relImage, mem_left, mem_pow]
  exact ⟨fun ⟨a, u, m, b⟩ => ⟨⟨_, m, b ()⟩, a⟩, fun ⟨⟨u, m, b⟩, a⟩ => ⟨a, _, m, fun _ => b⟩⟩

theorem smul_finsetInf {Y : β → K.Mod ι} (h : ∀ a ∈ F, Apart I (Y a) := by sites) : I • F.inf Y = (F.inf fun a => I • Y a) ⊓ (sub (span I)).pow ι := by
  induction F using Finset.cons_induction with
  | empty => simp
  | cons a F _ ih =>
    obtain ⟨h, h'⟩ := (Finset.forall_mem_cons ..).1 h
    rw [Finset.inf_cons, Finset.inf_cons, smul_inf_eq, ih h', inf_assoc]

theorem smul_pi_eq {Y : α → K.Mod ι} (h : ∀ a, Apart I (Y a) := by sites) : I • Lin.Sub.pi Y = .pi fun a => I • Y a := by
  rw [Lin.Sub.pi, inter, smul_finsetInf]
  ext x; simp only [smul_comap _ (h _), mem_inf, mem_finsetInf, Finset.mem_univ, true_implies, mem_comap, Mat.pull_app, mem_pow, mem_pi]
  exact ⟨fun m a => (m.1 a).1, fun m => have k (p : α × ι) := mem_pow.1 (smul_le_span_pow _ _ (m p.1)) p.2; ⟨fun a => ⟨m a, k⟩, k⟩⟩

theorem smul_right_eq (h : Apart I Y := by sites) : I • Y.right κ = (I • Y).right κ := smul_pi_eq
theorem smul_left_eq (h : Apart I Y := by sites) : I • Y.left κ = (I • Y).left κ := by rw [left_eq_right, smul_reindex, smul_right_eq, ← left_eq_right]
theorem smul_pow_eq (h : Apart I J := by sites) : I • J.pow ι = (I * J).pow ι := by rw [pow_eq_right, smul_reindex, smul_right_eq, ← pow_eq_right]; rfl

@[gcongr high] theorem smul_le_smul_of_apart (l : I ≤ I') (l' : Y ≤ Y') (h : Apart I Y := by sites) (h' : Apart I Y' := by sites)
    (h'' : Apart I' Y' := by sites) : I • Y ≤ I' • Y' := by simpa [smul_eq_product] using product_mono l l'

theorem smul_le_left (l : I ≤ I') (h : Apart I Y := by sites) (h' : Apart I' Y := by sites) : I • Y ≤ I' • Y := smul_le_smul_of_apart l le_rfl
theorem smul_le_right (l : Y ≤ Y') (h : Apart I Y := by sites) (h' : Apart I Y' := by sites) : I • Y ≤ I • Y' := smul_le_smul_of_apart le_rfl l

@[gcongr] protected theorem Within.smul (w : I ≲ I') (w' : Y ≲ Y') (h : Apart I Y := by sites) (h' : Apart I Y' := by sites)
    (h'' : Apart I' Y' := by sites) : I • Y ≲ I' • Y' := by simpa only [smul_eq_product] using (w.product w').reindex _

theorem smul_le_twist (l : I ≤ ball t) (h : Apart I Y := by sites) : I • Y ≤ twist t Y := by simpa using smul_le_left (Y := Y) l
theorem smul_le_self (l : I ≤ ball 0) (h : Apart I Y := by sites) : I • Y ≤ Y := by simpa using smul_le_twist l h
theorem smul_le_pow (l : Y ≤ ball 0) (h : Apart I Y := by sites) : I • Y ≤ I.pow ι := by simpa using smul_le_right (I := I) l
theorem smul_le_ball (l : I ≤ ball s) (l' : Y ≤ ball t) (h : Apart I Y := by sites) : I • Y ≤ ball (s + t) := by
  grw [smul_le_twist l h, l', twist_ball]
theorem ball_le_smul (l : ball s ≤ I) (l' : ball t ≤ Y) (h : Apart I Y := by sites) : ball (s + t) ≤ I • Y := by
  grw [← smul_le_left l, ball_smul, ← l', twist_ball]
theorem smul_within (w : I ≲ ball 0 := by within) (h : Apart I Y := by sites) : I • Y ≲ Y := by simpa using w.smul (.refl Y)
theorem within_smul (w : ball 0 ≲ I := by within) (h : Apart I Y := by sites) : Y ≲ I • Y := by simpa using w.smul (.refl Y)

theorem lat_smul (h : Apart (sub Q) Y := by sites) : lat Q • Y = Y ⊓ (sub Q).pow ι := by rw [smul_eq_product, lat_product, reindex_unit_tens]
theorem smul_lat (h : Apart I (sub X) := by sites) : I • lat X = sub X ⊓ I.pow ι := by rw [smul_eq_product, product_lat, reindex_unit_tens]
theorem lat_smul_lat (h : Indep Q X := by sites) : lat Q • lat X = lat (X ⊓ Q.pow ι) := by
  rw [smul_eq_product, lat_product_lat, ← lat_reindex, reindex_unit_tens]

theorem mul_smul_of_apart (h : Apart I J := by sites) (i : Apart I Y := by sites) (j : Apart J Y := by sites) : (I * J) • Y = I • J • Y := by
  obtain ⟨R, r, rfl⟩ := (apart_prod_right.2 ⟨i.symm, j.symm⟩).exists_image
  obtain ⟨r, r'⟩ := apart_prod_right.1 r
  rw [smul_relImage, smul_relImage, ← Lax.map_pow _ (span J), smul_inf_sub, smul_relImage]
  simp only [smul_ball_eq, twist_zero, smul_pow_eq h, mul_eq_smul, span_smul]
  simp [pow_inf]; ac_rfl

@[simp] theorem span_mul (I J : K.Mod Unit) : span (I * J) = span I ⊓ span J := by rw [mul_eq_smul, span_smul, pow_unit, inf_comm]
@[simp] theorem move_mul_eq (g) (I J : K.Mod Unit) : move g (I * J) = move g I * move g J := move_smul ..
@[simp] theorem twist_mul (t) (I J : K.Mod Unit) : twist t I * J = twist t (I * J) := twist_smul ..
@[simp] theorem mul_twist (t) (I J : K.Mod Unit) : I * twist t J = twist t (I * J) := smul_twist ..
@[simp] theorem ball_mul_eq (t) (I : K.Mod Unit) : ball t * I = twist t I := ball_smul ..
@[simp] theorem mul_ball_eq (t) (I : K.Mod Unit) : I * ball t = twist t I := by rw [mul_comm, ball_mul_eq]
@[simp] theorem bot_mul_eq (I : K.Mod Unit) : ⊥ * I = ⊥ := bot_smul_eq I
@[simp] theorem mul_bot_eq (I : K.Mod Unit) : I * ⊥ = ⊥ := smul_bot_eq I
@[simp] theorem sub_mul_eq (Q : K.Sub Unit) (I : K.Mod Unit) : sub Q * I = sub (Q ⊓ span I) := by rw [mul_eq_smul, sub_smul_eq, pow_unit, inf_comm]
@[simp] theorem mul_sub_eq (Q : K.Sub Unit) (I : K.Mod Unit) : I * sub Q = sub (span I ⊓ Q) := by rw [mul_comm, sub_mul_eq, inf_comm]

theorem mul_inf_eq (h : Apart I J := by sites) (h' : Apart I J' := by sites) : I * (J ⊓ J') = I * J ⊓ I * J' := smul_inf_eq
theorem mul_sup_eq (h : Apart I J := by sites) (h' : Apart I J' := by sites) : I * (J ⊔ J') = I * J ⊔ I * J' := smul_sup_eq
theorem inf_mul_eq (h : Apart I J := by sites) (h' : Apart I' J := by sites) : (I ⊓ I') * J = I * J ⊓ I' * J := inf_smul_eq
theorem sup_mul_eq (h : Apart I J := by sites) (h' : Apart I' J := by sites) : (I ⊔ I') * J = I * J ⊔ I' * J := sup_smul_eq
theorem mul_finsetSup {J : β → K.Mod Unit} (h : ∀ a ∈ F, Apart I (J a) := by sites) : I * F.sup J = F.sup fun a => I * J a := smul_finsetSup h
theorem finsetSup_mul {I : β → K.Mod Unit} (h : ∀ a ∈ F, Apart (I a) J := by sites) : F.sup I * J = F.sup fun a => I a * J := finsetSup_smul h
theorem mul_inf_sub (h : Apart I J := by sites) (h' : Apart I (sub Q) := by sites) : I * (J ⊓ sub Q) = I * J ⊓ sub Q := smul_inf_sub
theorem inf_sub_mul (h : Apart I J := by sites) (h' : Apart (sub Q) J := by sites) : (I ⊓ sub Q) * J = I * J ⊓ sub Q := by
  rw [mul_comm, mul_inf_sub, mul_comm]

@[gcongr high] theorem mul_le_mul_of_apart (l : I ≤ I') (l' : J ≤ J') (h : Apart I J := by sites) (h' : Apart I J' := by sites)
    (h'' : Apart I' J' := by sites) : I * J ≤ I' * J' := smul_le_smul_of_apart l l'
@[gcongr] protected theorem Within.mul (w : I ≲ I') (w' : J ≲ J') (h : Apart I J := by sites) (h' : Apart I J' := by sites)
    (h'' : Apart I' J' := by sites) : I * J ≲ I' * J' := w.smul w'

theorem mul_le_ball (l : I ≤ ball s) (l' : J ≤ ball t) (h : Apart I J := by sites) : I * J ≤ ball (s + t) := smul_le_ball l l'
theorem ball_le_mul (l : ball s ≤ I) (l' : ball t ≤ J) (h : Apart I J := by sites) : ball (s + t) ≤ I * J := ball_le_smul l l'
theorem mul_le_inf (l : I ≤ ball 0) (l' : J ≤ ball 0) (h : Apart I J := by sites) : I * J ≤ I ⊓ J :=
  le_inf ((smul_le_pow l' h).trans_eq (pow_unit I)) (smul_le_self l)

theorem mul_lat (h : Apart I (sub Q) := by sites) : I * lat Q = I ⊓ sub Q := by rw [mul_eq_smul, smul_lat, pow_unit, inf_comm]
theorem lat_mul (h : Apart (sub Q) I := by sites) : lat Q * I = sub Q ⊓ I := by rw [mul_comm, mul_lat, inf_comm]
theorem lat_mul_lat (h : Indep Q Q' := by sites) : lat Q * lat Q' = lat (Q ⊓ Q') := by rw [mul_lat, lat_inf_sub]

example (l : I ≤ I') (_ : Lies S I) (_ : Lies S I') (_ : Lies Sᶜ J) : twist t (I * J) ≤ twist t (I' * J) := by gcongr
example (l : Y ≤ Y') (_ : Apart I Y) (_ : Apart I Y') (_ : Apart J Y) (_ : Apart J Y') : (I * J) • Y ≤ (I * J) • Y' := by gcongr

end RankTwoForms.ValuedField
