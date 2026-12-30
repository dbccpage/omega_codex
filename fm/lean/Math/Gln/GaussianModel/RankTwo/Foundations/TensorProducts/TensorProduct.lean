import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.CommutingRelations
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Support
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Commensurability

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ μ α β : Type} [Finite ι] [Finite κ] [Finite μ] [Finite α] [Finite β] {S : Set Site}
  {Y Y' : K.Mod ι} {Z Z' : K.Mod κ} {V : K.Mod μ} {s t : ℝ}

macro_rules | `(tactic| gcongr_discharger) => `(tactic| ((with_reducible apply Apart.symm); sites))

theorem apart_comm : Apart Y Z ↔ Apart Z Y := ⟨.symm, .symm⟩

theorem Apart.exists_move (h : Apart Y Z) (V : K.Mod μ) : ∃ g, move g Y = Y ∧ Apart (move g V) Z := by
  obtain ⟨S, y, z⟩ := h
  obtain ⟨A, l, a, y⟩ := Lies.exists_countable y
  obtain ⟨B, l', b, z⟩ := Lies.exists_countable z
  obtain ⟨T, t, d, v⟩ := exists_lies_union A V
  obtain ⟨g, f, d⟩ := exists_copy a t b d
  exact ⟨g, Lies.fixed y f, by sites [Lies.copy v f]⟩

theorem Apart.exists_image (h : Apart Y Z) : ∃ R : K.Sub (ι ⊕ ι), Apart (sub R) Z ∧ (sub R).relImage (ball 0) = Y := by
  obtain ⟨R, e⟩ := ValuedField.exists_image Y
  obtain ⟨g, f, a⟩ := h.exists_move (sub R)
  exact ⟨perm g R, by simpa using a, by rw [← f, ← e]; simp⟩

theorem Apart.exists_lat_le (h : Apart Y Z) : ∃ X, Apart (lat X) Z ∧ lat X ≤ Y ∧ red X = fib Y := by
  obtain ⟨X, l, e⟩ := ValuedField.exists_lat_le Y
  obtain ⟨g, f, a⟩ := h.exists_move (lat X)
  exact ⟨perm g X, by simpa using a, by simpa [f] using (move g).mono l, by rw [← f, fib_move, ← e, red.map_perm]⟩

theorem apart_prod_right : Apart Y (Z.prod V) ↔ Apart Y Z ∧ Apart Y V := by
  refine ⟨fun h => ?_, fun ⟨_, _⟩ => by sites⟩
  have : Apart Y ((Z.prod V).map .fst) ∧ Apart Y ((Z.prod V).map .snd) := ⟨by sites, by sites⟩
  simpa using this

open Classical in
@[irreducible] def product (Y : K.Mod ι) (Z : K.Mod κ) : K.Mod (ι × κ) :=
  if h : Apart Y Z then spread Y h.symm.exists_image.choose else sub ((span Y).tens (span Z))

scoped infixl:70 " ⊡ " => product

theorem product_of_not_apart (h : ¬Apart Y Z) : Y ⊡ Z = sub ((span Y).tens (span Z)) := by simp [product, h]

theorem product_eq_spread {R : K.Sub (β ⊕ κ)} (r : Apart (sub R) Y) : Y ⊡ (sub R).relImage (ball 0) = spread Y R := by
  have h : Apart Y ((sub R).relImage (ball 0)) := by sites
  obtain ⟨r', e⟩ := h.symm.exists_image.choose_spec
  rw [product, dite_eq_left h]
  generalize h.symm.exists_image.choose = R' at *
  obtain ⟨P, p, rfl⟩ := (apart_prod_right.2 ⟨r.symm, r'.symm⟩).exists_image
  simp only [apart_prod_right, apart_sub] at p
  rw [spread_comm p.1, spread_comm p.2, e]

theorem product_comm (Y : K.Mod ι) (Z : K.Mod κ) : Y ⊡ Z = (Z ⊡ Y).reindex (.prodComm κ ι) := by
  by_cases h : Apart Y Z
  · obtain ⟨R, r, rfl⟩ := h.symm.exists_image
    obtain ⟨P, p, rfl⟩ := r.symm.exists_image
    rw [product_eq_spread r, product_eq_spread (by sites), spread_comm (apart_sub.1 p)]
  · rw [product_of_not_apart h, product_of_not_apart (mt .symm h), ← Lax.map_reindex, tens_comm]

theorem mem_product_comm {x} : x ∈ Y ⊡ Z ↔ (fun p => x (p.2, p.1)) ∈ Z ⊡ Y := by rw [product_comm, mem_reindex]; rfl

@[simp] theorem move_product (g) (Y : K.Mod ι) (Z : K.Mod κ) : move g (Y ⊡ Z) = move g Y ⊡ move g Z := by
  by_cases h : Apart Y Z
  · obtain ⟨R, r, rfl⟩ := h.symm.exists_image
    rw [product_eq_spread r, move_spread, ← product_eq_spread (by sites)]; simp
  · have k (a : Apart (move g Y) (move g Z)) : Apart (move g⁻¹ (move g Y)) (move g⁻¹ (move g Z)) := by sites
    rw [product_of_not_apart h, product_of_not_apart (by simpa [h] using k)]; simp

@[simp] theorem twist_product (t) (Y : K.Mod ι) (Z : K.Mod κ) : twist t Y ⊡ Z = twist t (Y ⊡ Z) := by
  by_cases h : Apart Y Z
  · obtain ⟨R, r, rfl⟩ := h.symm.exists_image
    rw [product_eq_spread r, twist_spread, product_eq_spread (by sites)]
  · rw [product_of_not_apart h, product_of_not_apart (by simpa [Apart] using h)]; simp

@[simp] theorem product_twist (t) (Y : K.Mod ι) (Z : K.Mod κ) : Y ⊡ twist t Z = twist t (Y ⊡ Z) := by simp [product_comm Y]

theorem Lies.product (y : Lies S Y) (z : Lies S Z) : Lies S (Y ⊡ Z) := by
  obtain ⟨A, l, a, y⟩ := y
  obtain ⟨B, l', b, z⟩ := z
  exact ⟨A ∪ B, Set.union_subset l l', a.union b, fun g f => by rw [move_product, y g fun s m => f s (.inl m), z g fun s m => f s (.inr m)]⟩

theorem Lies.misses_product {u} : Misses u Y → Misses u Z → Misses u (Y ⊡ Z) := fun ⟨S, s, y⟩ ⟨T, t, z⟩ =>
  ⟨S ∪ T, by simp [s, t], Lies.product (inl y) (inr z)⟩
grind_pattern Lies.misses_product => Lies.Misses u (Y ⊡ Z)

@[simp] theorem product_ball (Y : K.Mod ι) (t) : Y ⊡ (ball t : K.Mod κ) = (twist t Y).left κ := by
  have : Y ⊡ (ball 0 : K.Mod κ) = Y.left κ := by
    have := product_eq_spread (Y := Y) (R := relOfMat (1 : Mat κ κ)) ⟨∅, by simp⟩
    simp only [Hom.map_relOfMat, relImage_relOfMat, Lin.Sub.map_one] at this
    ext x
    simpa [this, mem_spread, ← funext_iff] using fun h k => le_sub_span Y (h k)
  rw [← Lax.map_left, ← this, ← product_twist]; simp

theorem mem_product_relImage {R : K.Sub (κ ⊕ μ)} {w} (h : Apart Y Z := by sites) (r : Apart Y (sub R) := by sites) : w ∈ Y ⊡ (sub R).relImage Z ↔
    w ∈ (sub (span Y)).left μ ∧ ∃ u ∈ Y ⊡ Z, ∀ i, (sub R).Rel (fun k => u (i, k)) fun m => w (i, m) := by
  obtain ⟨P, p, rfl⟩ := h.symm.exists_image
  rw [← relImage_relComp, ← Hom.map_relComp, product_eq_spread p, product_eq_spread (by unfold relComp relSymm; sites),
    mem_spread_relComp (by sites) (by sites), mem_left]

theorem product_le_left_span (Y : K.Mod ι) (Z : K.Mod κ) : Y ⊡ Z ≤ (sub (span Y)).left κ := by
  unfold product; split
  · exact inf_le_left
  · simp [tens]

theorem product_map (f : Mat κ μ) (h : Apart Y Z := by sites) : Y ⊡ Z.map f = (Y ⊡ Z).map (f.right ι) := by
  ext w
  have := mem_product_relImage (R := relOfMat f) (w := w) h ⟨.univ, by simp⟩
  simp only [Hom.map_relOfMat, relImage_relOfMat] at this
  rw [this, ← inf_of_le_right (map_le_iff.2 ((product_le_left_span Y Z).trans (left_le_comap _ f))), mem_inf]
  simp [funext_iff]

theorem product_comap (f : Mat μ κ) (h : Apart Y Z := by sites) : Y ⊡ Z.comap f = (sub (span Y)).left μ ⊓ (Y ⊡ Z).comap (f.right ι) := by
  ext w
  have := mem_product_relImage (R := (relOfMat f).relSymm) (w := w) h ⟨.univ, by simp [Class.relSymm]⟩
  simp only [Hom.map_relSymm, Hom.map_relOfMat, relImage_relSymm, relPreimage_relOfMat] at this
  have e (u : ι × κ → _) : (∀ i, (relOfMat f : K.Mod _).relSymm.Rel (fun k => u (i, k)) fun m => w (i, m)) ↔ (f.right ι).app w = u := by
    simp [funext_iff]
  simp only [this, e, exists_eq_right', mem_inf, mem_comap]

theorem product_prod (h : Apart Y Z := by sites) (h' : Apart Y V := by sites) :
    Y ⊡ Z.prod V = (Y ⊡ Z).comap (Mat.fst.right ι) ⊓ (Y ⊡ V).comap (Mat.snd.right ι) := by
  obtain ⟨R, r, rfl⟩ := h.symm.exists_image
  obtain ⟨P, p, rfl⟩ := h'.symm.exists_image
  rw [← relImage_relProd, ball_prod, ← Hom.map_relProd, product_eq_spread r, product_eq_spread p, product_eq_spread (by unfold relProd; sites)]
  ext w
  simp only [mem_spread, mem_inf, mem_comap, Mat.right_app, Mat.pull_app, Hom.map_relProd, rel_relProd, Sum.forall, forall_and]
  exact ⟨fun ⟨a, _, b, c⟩ => ⟨⟨a.1, _, b.1, c.1⟩, a.2, _, b.2, c.2⟩,
    fun ⟨⟨a, y, b, c⟩, a', y', b', c'⟩ => ⟨⟨a, a'⟩, fun i => Sum.elim (y i) (y' i), ⟨b, b'⟩, c, c'⟩⟩

theorem product_inf (h : Apart Y Z := by sites) (h' : Apart Y Z' := by sites) : Y ⊡ (Z ⊓ Z') = Y ⊡ Z ⊓ Y ⊡ Z' := by
  rw [show Z ⊓ Z' = (Z.prod Z').comap (.pair 1 1) by ext; simp, product_comap _, product_prod,
    ← inf_of_le_right ((inf_le_left (b := Y ⊡ Z')).trans (product_le_left_span Y Z))]
  ext; simp

theorem product_sup (h : Apart Y Z := by sites) (h' : Apart Y Z' := by sites) : Y ⊡ (Z ⊔ Z') = Y ⊡ Z ⊔ Y ⊡ Z' := by
  rw [Lin.Sub.sup_eq_map, product_map _, product_prod]
  ext w; rw [mem_sup]
  exact ⟨fun ⟨x, m, e⟩ => ⟨_, m.1, _, m.2, by simp [← e, funext_iff]⟩,
    fun ⟨a, m, b, n, e⟩ => mem_map.2 ⟨fun p => Sum.elim (fun k => a (p.1, k)) (fun k => b (p.1, k)) p.2, by simp [m, n, ← e, funext_iff]⟩⟩

@[simp] theorem product_bot (Y : K.Mod ι) : Y ⊡ (⊥ : K.Mod κ) = ⊥ := by
  rw [← Lin.Sub.map_bot (0 : Mat κ κ), product_map _, ← le_bot_iff, map_le_iff]; intro x _; simp [funext_iff]

@[simp] theorem product_top (Y : K.Mod ι) : Y ⊡ (⊤ : K.Mod κ) = (sub (span Y)).left κ := by
  rw [← comap_top (0 : Mat κ κ), product_comap _]; ext; simp

@[simp] theorem product_sub (Y : K.Mod ι) (X : K.Sub κ) : Y ⊡ sub X = sub ((span Y).tens X) := by
  by_cases h : Apart Y (sub X)
  · have e : sub X = (sub (X.comap (.snd : Mat (κ ⊕ κ) κ))).relImage (ball 0) := by ext; simpa using fun _ => ⟨0, zero_mem _⟩
    rw [e, product_eq_spread (by sites)]
    ext; simpa [mem_spread, tens] using fun _ _ => ⟨0, by simp⟩
  · simp [product_of_not_apart h]

theorem product_reindex (Y : K.Mod ι) (Z : K.Mod κ) (e : κ ≃ μ) : Y ⊡ Z.reindex e = (Y ⊡ Z).reindex (.prodCongr (.refl ι) e) := by
  by_cases h : Apart Y Z
  · rw [reindex_eq_map, product_map _, reindex_eq_map]; ext; simp; rfl
  · have k (a : Apart Y (Z.reindex e)) : Apart Y ((Z.reindex e).reindex e.symm) := by sites
    rw [product_of_not_apart h, product_of_not_apart (by simpa [h] using k)]
    ext; simp [tens, ← e.forall_congr_right]

@[simp] theorem ball_product (t) (Z : K.Mod κ) : (ball t : K.Mod ι) ⊡ Z = (twist t Z).right ι := by rw [product_comm]; ext; simp
@[simp] theorem bot_product (Z : K.Mod κ) : (⊥ : K.Mod ι) ⊡ Z = ⊥ := by rw [product_comm]; simp
@[simp] theorem top_product (Z : K.Mod κ) : (⊤ : K.Mod ι) ⊡ Z = (sub (span Z)).right ι := by rw [product_comm]; ext; simp
@[simp] theorem sub_product (X : K.Sub ι) (Z : K.Mod κ) : sub X ⊡ Z = sub (X.tens (span Z)) := by
  rw [product_comm, product_sub, ← Lax.map_reindex, tens_comm]

theorem inf_product (h : Apart Y Z := by sites) (h' : Apart Y' Z := by sites) : (Y ⊓ Y') ⊡ Z = Y ⊡ Z ⊓ Y' ⊡ Z := by
  simp only [product_comm _ Z, product_inf h.symm h'.symm, reindex_inf]
theorem sup_product (h : Apart Y Z := by sites) (h' : Apart Y' Z := by sites) : (Y ⊔ Y') ⊡ Z = Y ⊡ Z ⊔ Y' ⊡ Z := by
  simp only [product_comm _ Z, product_sup h.symm h'.symm, reindex_sup]

theorem map_product (f : Mat ι μ) (h : Apart Y Z := by sites) : Y.map f ⊡ Z = (Y ⊡ Z).map (f.left κ) := by
  simp only [product_comm _ Z, product_map f h.symm, reindex_eq_map, Lin.Sub.map_map]; ext; simp

theorem comap_product (f : Mat μ ι) (h : Apart Y Z := by sites) : Y.comap f ⊡ Z = (sub (span Z)).right μ ⊓ (Y ⊡ Z).comap (f.left κ) := by
  simp only [product_comm _ Z, product_comap f h.symm]; ext; simp

theorem reindex_product (Y : K.Mod ι) (Z : K.Mod κ) (e : ι ≃ μ) : Y.reindex e ⊡ Z = (Y ⊡ Z).reindex (.prodCongr e (.refl κ)) := by
  simp only [product_comm _ Z, product_reindex, reindex_reindex]; rfl

@[simp] theorem span_product (Y : K.Mod ι) (Z : K.Mod κ) : span (Y ⊡ Z) = (span Y).tens (span Z) := by
  by_cases h : Apart Y Z
  · obtain ⟨R, r, rfl⟩ := h.symm.exists_image
    rw [product_eq_spread r, span_spread, ← product_eq_spread (by sites), sub_product, span_sub]
  · simp [product_of_not_apart h]

theorem product_mono_right (l : Z ≤ Z') (h : Apart Y Z := by sites) (h' : Apart Y Z' := by sites) : Y ⊡ Z ≤ Y ⊡ Z' := by
  rw [← inf_eq_left, ← product_inf, inf_of_le_left l]
theorem product_mono_left (l : Y ≤ Y') (h : Apart Y Z := by sites) (h' : Apart Y' Z := by sites) : Y ⊡ Z ≤ Y' ⊡ Z := by
  rw [← inf_eq_left, ← inf_product, inf_of_le_left l]
@[gcongr] theorem product_mono (l : Y ≤ Y') (l' : Z ≤ Z') (h : Apart Y Z := by sites) (h' : Apart Y Z' := by sites) (h'' : Apart Y' Z' := by sites) :
    Y ⊡ Z ≤ Y' ⊡ Z' := (product_mono_right l').trans (product_mono_left l)

protected theorem Within.product (w : Y ≲ Y') (w' : Z ≲ Z') (h : Apart Y Z := by sites) (h' : Apart Y Z' := by sites) (h'' : Apart Y' Z' := by sites) :
    Y ⊡ Z ≲ Y' ⊡ Z' := let ⟨s, l⟩ := w; let ⟨t, l'⟩ := w'; ⟨t + s, by simpa using product_mono l l'⟩

theorem product_inf_ker (f : Mat κ μ) (h : Apart Y Z := by sites) : Y ⊡ (Z ⊓ Lin.Sub.ker f) = Y ⊡ Z ⊓ Lin.Sub.ker (f.right ι) := by
  rw [product_inf, product_comap f, product_bot, ← inf_assoc, inf_of_le_left (product_le_left_span Y Z)]
theorem inf_ker_product (f : Mat ι μ) (h : Apart Y Z := by sites) : (Y ⊓ Lin.Sub.ker f) ⊡ Z = Y ⊡ Z ⊓ Lin.Sub.ker (f.left κ) := by
  simp only [product_comm _ Z, product_inf_ker f h.symm]; ext; simp [funext_iff, forall_comm (α := κ)]

theorem product_lat {X : K.Sub κ} (h : Apart Y (sub X) := by sites) : Y ⊡ lat X = Y.tens (sub X) := by
  have := left_mono (κ := κ) (le_sub_span Y)
  rw [lat, product_inf]; simp [tens]; order
theorem lat_product {X : K.Sub ι} (h : Apart (sub X) Z := by sites) : lat X ⊡ Z = (sub X).tens Z := by rw [product_comm, product_lat, tens_comm]
theorem lat_product_lat {X : K.Sub ι} {X' : K.Sub κ} (h : Indep X X' := by sites) : lat X ⊡ lat X' = lat (X.tens X') := by
  rw [product_lat]; simp [tens, lat, left_inf]; order

end RankTwoForms.ValuedField
