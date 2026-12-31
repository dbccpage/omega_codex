import Gln.GaussianModel.RankTwo.MainComponent.Grid.ExplicitRing
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset
open GaussianFoundations.Laurent (Op)
open Module (End)

variable {K : Lin} [Tensor K] [ValuedField K] {S : Set Site} {D I I' U Y Z : K.Mod Unit} {J : K.Sub Unit} {f : Op K}

def app : Op K →+* End ℤ (Unit → (Data.lin K).M) where
  toFun f := (AddMonoidHom.compLeft (Op.mapHom sub f) Unit).toIntLinearMap
  map_one' := by rw [_root_.map_one]; rfl
  map_mul' _ _ := by rw [map_mul]; rfl
  map_zero' := by rw [map_zero]; rfl
  map_add' _ _ := by rw [map_add]; rfl

theorem rel_sub_graph {x y} : (sub f.graph).Rel x y ↔ app f x = y := by rw [← Op.graph_map, Op.rel_graph, Laurent.unit_fun_eq]; rfl

theorem mem_opImage {y} : y ∈ opImage f Y ↔ ∃ x ∈ Y, app f x = y := by simp [opImage, rel_sub_graph]

theorem opImage_le_iff : opImage f Y ≤ D ↔ ∀ x ∈ Y, app f x ∈ D :=
  ⟨fun h x m => h (mem_opImage.2 ⟨x, m, rfl⟩), fun h _ m => let ⟨x, m, e⟩ := mem_opImage.1 m; e ▸ h x m⟩

@[gcongr] theorem opImage_mono (h : Y ≤ D) : opImage f Y ≤ opImage f D := relImage_mono le_rfl h

theorem opImage_eq_mul (h : Apart Y (sub f.graph)) : opImage f Y = opImage f (ball 0) * Y := by
  have : f.graph.relImage (span Y) ≤ span Y := fun y m => by
    obtain ⟨x, m, e⟩ := mem_relImage.1 m
    convert Op.apply_mem (x := f) (by sites) m; exact (Op.rel_graph.1 e).symm
  rw [mul_comm, mul_eq_smul, opImage, opImage, smul_relImage]
  simpa using! (opImage_mono (le_sub_span Y)).trans (by simpa [opImage] using sub_le_sub_iff_le.2 this : opImage f _ ≤ sub (span Y))

theorem len_opImage (w : opImage f Y ≲ D) : len (opImage f Y) D = len Y ((sub f.graph).relPreimage D) := by
  let G := Y.comap .fst ⊓ sub f.graph
  have a : G.map .snd = opImage f Y := by rfl
  have b : G.map .fst = Y := by ext x; rw [mem_map_fst]; have := @rel_sub_graph _ _ _ f; simp_all [G, Lin.Sub.Rel]
  have c : G ⊓ D.comap .snd = G ⊓ ((sub f.graph).relPreimage D).comap .fst := by
    ext x; obtain ⟨x, y, rfl⟩ : ∃ a b, x = Sum.elim a b := ⟨_, _, (Sum.elim_comp_inl_inr x).symm⟩
    have := @rel_sub_graph _ _ _ f; simp_all [G, Lin.Sub.Rel]
  have v : G ≲ ((sub f.graph).relPreimage D).comap .fst := by
    have : G ≲ G ⊓ D.comap .snd := by have := map_within_iff.1 (a ▸ w); within
    rw [c] at this; within
  rw [← a, len_map _ _ _ (a ▸ w), len_congr_right c, ← len_map _ _ _ (map_within_iff.2 v), b]

theorem mul_le_sup (h : I ≤ I' ⊔ sub J) (y : Lies Sᶜ Y) (i : Lies S I := by sites) (i' : Lies S I' := by sites) (j : On S J := by sites) :
    I * Y ≤ I' * Y ⊔ sub J := by
  refine (mul_le_mul_of_apart h le_rfl).trans ?_
  rw [sup_mul_eq, sub_mul_eq]; gcongr; exact inf_le_left

theorem lies_opImage (o : On S f.graph) : Lies S (opImage f (ball 0)) := by unfold opImage; sites

theorem len_sup_jets (j : On S J) (y : Lies Sᶜ Y) (z : Lies Sᶜ Z) (v : Y ≲ Z) : len Y (Z ⊔ sub J) = exc ⊤ J * len Y Z := by
  have h := len_mul_right (lat ⊤ ⊔ sub J) Y Z
  rw [lat_sup_sub, lat_top, sup_mul_eq, sup_mul_eq] at h
  simp only [ball_mul_eq, twist_zero, sub_mul_eq] at h
  rw [← h, len_sup_of_le (le_sup_of_le_right (sub_le_sub_iff_le.2 (inf_le_inf_left _ v.span_le))), Hom.map_inf, ← sup_inf_assoc_of_le _ (le_sub_span Z),
    len_inf_of_le (span_le_iff.1 v.span_le)]

theorem sum_le_len {α : Type*} (s : Finset α) {T E : α → K.Mod Unit} (v : ∀ a, U ≲ T a)
    (h : ∀ a ∈ s, ∃ X ≤ U, E a ≤ X ⊔ T a ∧ ∀ b ∈ s, b ≠ a → X ≤ T b) : ∑ a ∈ s, len (E a) (T a) ≤ len U (s.inf T) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s n ih =>
    obtain ⟨X, l, e, z⟩ := h a (mem_cons_self ..)
    have := v a
    have : U ≲ s.inf T := by simp [v]
    rw [sum_cons, inf_cons, inf_comm, len_inf_eq U (s.inf T) (T a), add_comm]
    refine add_le_add (ih fun b m => (h b (mem_cons_of_mem m)).imp fun X h => ⟨h.1, h.2.1, fun c m => h.2.2 c (mem_cons_of_mem m)⟩) ?_
    refine (len_mono_left e _).trans ?_
    rw [len_sup]; exact len_mono_left (le_inf l (Finset.le_inf fun b m => z b (mem_cons_of_mem m) (by rintro rfl; exact n m))) _

end RankTwoForms.Component
