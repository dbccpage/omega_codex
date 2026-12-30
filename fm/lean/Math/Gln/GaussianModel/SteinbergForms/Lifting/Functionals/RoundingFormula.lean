import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.NearlyAdditiveFunctions
import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.RoundingHypotheses
import Gln.GaussianModel.SteinbergForms.Lifting.Koszul.LinearResolution

noncomputable section

namespace SteinbergForms.Lifting
open CategoryTheory Limits RamanujanBound Finset Degrees Koszul poly

variable {r w : ℕ} {K : ℝ} {c : ℕ → ℝ}

section
variable {C D : Type*} [Category* C] [Abelian C] [SemiLength C] [Category* D] [Abelian D] [SemiLength D]

@[reducible] def poly.move (f : ℕ → ℕ) (h : ∀ a d, f (a + d) = f a + d) : (poly r).Mod C ⥤ (poly r).Mod C where
  obj P := P.comap _ (.id _) f fun m => by obtain rfl | ⟨_, rfl, k⟩ := Forms.hom_cases m; exacts [zero_mem _, Forms.mem_hom k (h _ _).symm]
  map u := ⟨fun _ => u.app _, fun m => u.comm <| by obtain rfl | ⟨_, rfl, k⟩ := Forms.hom_cases m; exacts [zero_mem _, Forms.mem_hom k (h _ _).symm]⟩

instance {f h} : (move f h : (poly r).Mod C ⥤ _).Additive where

theorem poly.defect_move (f h w) (P : (poly r).Mod C) : defect w ((move f h).obj P) ≤ defect (f 0 + w) P := by
  obtain ⟨k, rfl⟩ : ∃ k, f = (k + ·) := ⟨f 0, funext fun a => by rw [← h, zero_add]⟩
  exact (le_add_of_nonneg_left (defect_nonneg ..)).trans (defect_add k w P).ge

namespace IsRoundingFunctor
variable {T : (poly r).Mod C ⥤ D} (h : IsRoundingFunctor w K c T)
include h

theorem near (f m P) : |len (T.obj ((move f m).obj P)) - ∑ j ∈ range w, c j * len (P.obj (f j))| ≤ |K| * defect (f 0 + w) P :=
  (h.len_near _).trans (mul_le_mul (le_abs_self K) (defect_move ..) (defect_nonneg ..) (abs_nonneg K))

theorem cokernel (f m) {P Q : (poly r).Mod C} (u : P ⟶ Q) :
    rank (T.map ((move f m).map (cokernel.π u))) = len (T.obj ((move f m).obj (cokernel u))) ∧
      rank (T.map ((move f m).map u)) + len (T.obj ((move f m).obj (cokernel u))) = len (T.obj ((move f m).obj Q)) :=
  h.exact _ _ fun a => ⟨(Mod.eval _ C (f a)).map_epi (cokernel.π u), _, (ShortComplex.exact_cokernel u).map (Mod.eval _ C (f a))⟩

theorem rank_free [Linear ℚ C] [NeZero r] (f m) {X Y : C} (g : X ⟶ Y) :
    rank ((free r ⋙ move f m ⋙ T).map g) = (∑ j ∈ range w, c j * #(monomials r (f j))) * rank g := by
  have l (X : C) : len (T.obj ((move f m).obj ((free r).obj X))) = (∑ j ∈ range w, c j * #(monomials r (f j))) * len X := by
    have := h.near f m ((free r).obj X)
    rw [defect_free, mul_zero] at this
    exact (eq_of_abs_sub_nonpos this).trans (by simp [sum_mul, mul_assoc])
  have := (h.exact ((move f m).map ((free r).map g)) ((move f m).map ((free r).map (cokernel.π g))) fun a =>
    ⟨(copies C (monomials r (f a))).map_epi (cokernel.π g), _, (ShortComplex.exact_cokernel g).map (copies C (monomials r (f a)))⟩).2
  rw [l, l, len_cokernel] at this
  exact (eq_sub_of_add_eq this).trans (by ring)

end IsRoundingFunctor
end

variable {C D : ℕ → Type} [∀ i, SmallCategory (C i)] [∀ i, Abelian (C i)] [∀ i, SemiLength (C i)] [∀ i, SmallCategory (D i)] [∀ i, Abelian (D i)]
  [∀ i, SemiLength (D i)] {e : ℕ → ℝ} {T : ∀ i, (poly r).Mod (C i) ⥤ D i}

theorem IsRoundingFunctor.short (h : ∀ i, IsRoundingFunctor w K c (T i)) [∀ i, (T i).Additive] (f m) {P Q : ∀ i, (poly r).Mod (C i)} (v : ∀ i, P i ⟶ Q i)
    (p : ∀ w, Tiny e fun i => defect w (P i)) (q : ∀ w, Tiny e fun i => defect w (Q i)) (z : ∀ a, Tiny e fun i => len ((Q i).obj a) - rank ((v i).app a)) :
    Tiny e fun i => shortError ((move f m ⋙ T i).map (kernel.ι (v i))) ((move f m ⋙ T i).map (v i)) := by
  have k (w) : Tiny e fun i => defect w (kernel (v i)) := by
    refine (((p w).add (q w)).add (.sum (S := range w) fun a _ => .sum (S := univ) fun (I : Finset (Fin r)) _ => z (a + #I))).of_le
      (fun _ => defect_nonneg ..) fun i => ?_
    simp only [defect, ← sum_add_distrib]
    exact sum_le_sum fun a _ => (Mod.homology_short (isChain r a) (kernel.condition (v i))).1.trans_eq
      (congrArg _ (sum_congr rfl fun _ _ => by rw [shortError, rank_of_mono, Mod.len_kernel]; ring))
  have l {P : ∀ i, (poly r).Mod (C i)} (p : ∀ w, Tiny e fun i => defect w (P i)) := ((p _).mul _).of_abs_le fun i => (h i).near f m (P i)
  have o : Tiny e fun i => len ((T i).obj ((move f m).obj (Limits.cokernel (v i)))) :=
    .of_le (.mul (.sum fun a _ => (z (f a)).congr fun i => Mod.len_cokernel (v i) (f a)) K) (by simp) fun i => (h i).len_le _
  have s := l (P := fun i => Abelian.coimage (v i)) fun w => ((k w).add (p w)).of_le (fun _ => defect_nonneg ..)
    fun i => (defect_short (Mod.isShort_cokernel (kernel.ι (v i))) w).2.2
  refine (((((l k).sub (l p)).sub (l q)).add ((s.add o).mul 2)).sub (.sum (S := range w) fun j _ => (z (f j)).mul (c j))).congr fun i => ?_
  have y (a) : len ((Abelian.coimage (v i)).obj a) = rank ((v i).app a) := by rw [Mod.len_cokernel, rank_of_mono, Mod.len_kernel]; ring
  simp only [shortError, y, Mod.len_kernel, mul_sub, sum_sub_distrib, Functor.comp_obj, Functor.comp_map]
  linarith [(h i).cokernel f m (v i), (h i).cokernel f m (kernel.ι (v i))]

namespace Nets
variable {ι κ : Type} [Fintype κ] [DecidableEq κ] {n W : ℕ} {A : ℕ → Nets κ n} {S : ∀ i, ι → (A i).Parts} {ν : ℕ → Sides ι κ}
  (F : ∀ i, Functional (S i) (ν i) W) {X : ∀ i, (A i).Mod ((poly r).Mod (C i))}

abbrev layer {A : Nets κ n} {C : Type*} [Category* C] [Abelian C] (X : A.Mod ((poly r).Mod C)) (l : ℕ) : A.Mod C := X.map (Mod.eval _ C l)

theorem tiny_alt (t : ∀ i, Tors (S i) (X i)) (p : ∀ a w, Tiny e fun i => poly.defect w ((X i).obj a)) (q : ∀ l, Regular e fun i => layer (X i) l) (l) :
    Tiny e fun i => ∑ j ∈ range (r + 1), (-1) ^ j * (r.choose j * F i (layer (X i) (l + j)).ranks) := by
  let d (i j) : (layer (X i) (l + j)).map (copies _ (Face r j)) ⟶ (layer (X i) (l + (j + 1))).map (copies _ (Face r (j + 1))) :=
    ⟨fun a => diff ((X i).obj a) (l + j) j, fun {a b s} _ => (up_comm (fun k => ((X i).act a b s).comm (mem_X (l + j) k)) j).symm⟩
  refine (Regular.euler (fun i => (F i).valid.1) (P := fun i j => (layer (X i) (l + j)).map (copies _ (Face r j))) (d := d) (k := r + 1)
    (fun i j => Mod.hom_ext fun a => diff_diff ((X i).obj a) (l + j) j) (fun j => (q _).map (fun i => copies (C i) (Face r j)) (Fintype.card (Face r j)))
    (fun j a => ?_) (fun i j => ((t i).map _).map _) fun a => Tiny.zero.congr fun i => len_of_isZero (isZero_face r.lt_succ_self _)).congr
    fun i => sum_congr rfl fun j _ => by rw [(layer (X i) (l + j)).ranks_map (copies _ (Face r j)), (F i).smul]; simp
  refine (p a (l + 1)).of_le (fun i => gap_nonneg (((X i).obj a).diff_diff (poly.isChain r l)) j) fun i => .trans ?_
    (single_le_sum (fun k _ => ((X i).obj a).homology_nonneg (poly.isChain r k)) (self_mem_range_succ l))
  exact ((X i).obj a).gap_le' (poly.isChain r l) j

variable [∀ i, Linear ℚ (C i)] [NeZero r] [∀ i, (T i).Additive]

theorem tiny_round (h : ∀ i, IsRoundingFunctor w K c (T i)) (j) {m} (o : r ≤ m + j) (f k) (b : j ≤ f 0) (t : ∀ i, Tors (S i) (X i))
    (p : ∀ a, IsLinear e m fun i => (X i).obj a) (q : ∀ l, Regular e fun i => layer (X i) l) : (Regular e fun i => (X i).map (move f k ⋙ T i)) ∧
      Tiny e fun i => F i ((X i).map (move f k ⋙ T i)).ranks - ∑ l ∈ range w, c l * F i (layer (X i) (f l)).ranks := by
  induction j generalizing m f X with
  | zero =>
    have z : Null e fun i => (X i).map (move f k ⋙ T i) := fun a => .of_le (.mul (.sum fun l _ => (p a).null o (f l)) K) (by simp) fun i => (h i).len_le _
    exact ⟨z.regular, (z.adds (fun i => (F i).valid.1) fun i => (t i).map _).sub (.sum fun l _ =>
      .mul (Null.adds (N := fun i => layer (X i) (f l)) (fun i => (F i).valid.1) (fun a => (p a).null o (f l)) fun i => (t i).map _) _)⟩
  | succ j ih =>
    obtain ⟨g, rfl⟩ : ∃ g : ℕ → ℕ, f = (1 + g ·) := ⟨(f · - 1), funext fun a => by have := k 0 a; rw [zero_add] at this; dsimp only; omega⟩
    have k' (a d) : g (a + d) = g a + d := by have := k a d; dsimp only at this; omega
    let u (i) : (X i).map relations ⟶ (layer (X i) 0).map (free r) := ⟨fun _ => kernel.ι _, fun _ => kernel.lift_ι ..⟩
    let v (i) : (layer (X i) 0).map (free r) ⟶ X i := ⟨fun _ => counit _, fun _ => (counit_comm _).symm⟩
    have z (i) {E : Type} [SmallCategory E] [Abelian E] (G : _ ⥤ E) [G.Additive] : (Mod.mapFunctor _ G).map (u i) ≫ (Mod.mapFunctor _ G).map (v i) = 0 := by
      rw [← Functor.map_comp, show u i ≫ v i = 0 from Mod.hom_ext fun _ => kernel.condition _, Functor.map_zero]
    have s (l) : NearShort e _ _ := ⟨fun i => z i (Mod.eval _ _ l), fun a => ((p a).miss l).congr fun i => by
      change shortError ((kernel.ι (counit ((X i).obj a))).app l) ((counit _).app l) = _
      rw [shortError, rank_of_mono, Mod.len_kernel, miss]; ring⟩
    have s' : NearShort e _ _ := ⟨fun i => z i (move _ k ⋙ T i), fun a =>
      IsRoundingFunctor.short h (1 + g ·) k (fun i => counit ((X i).obj a)) (fun _ => Tiny.zero.congr fun _ => defect_free ..) (p a).defect (p a).miss⟩
    have y (l) := (s l).left ((q 0).map (fun i => copies (C i) (monomials r l)) (Fintype.card (monomials r l))) (q l)
    obtain ⟨x, d⟩ := ih (X := fun i => (X i).map syzygy) (m := m + 1) (by omega) g k' (by dsimp only at b; omega) (fun i => (t i).map _)
      (fun a => (p a).syzygy) fun l => y (1 + l)
    have ρ (i) := (layer (X i) 0).ranks_of_rank (free r ⋙ move (1 + g ·) k ⋙ T i) ((h i).rank_free (1 + g ·) k)
    have x' := s'.right x (regular_iff.2 fun V => (((q 0).defect V).mul _).congr fun i => defect_of_ranks (ρ i) V)
    have a₁ := s'.adds (fun i => (F i).valid.1) x x' (fun i => ((t i).map _).map _) (fun i => (((t i).map _).map _).map _) fun i => (t i).map _
    have a₂ (l) := (s l).adds (fun i => (F i).valid.1) (y l) (q l) (fun i => ((t i).map _).map _) (fun i => (((t i).map _).map _).map _) fun i => (t i).map _
    refine ⟨x', (((Tiny.sum (S := range w) fun l _ => (a₂ (1 + g l)).mul (c l)).sub a₁).sub d).congr fun i => ?_⟩
    have (x y z t : ℝ) (n x' y' z' : ℕ → ℝ) (p : y = (∑ l ∈ range w, c l * n l) * t) (q : ∀ l, y' l = n l * t) : z - ∑ l ∈ range w, c l * z' l =
        ∑ l ∈ range w, c l * (y' l - x' l - z' l) - (y - x - z) - (x - ∑ l ∈ range w, c l * x' l) := by
      simp only [p, q, mul_sub, sum_sub_distrib, sum_mul, mul_assoc]; ring
    exact this _ _ _ _ _ _ _ _ ((congrArg (F i) (ρ i)).trans ((F i).smul ..)) fun l =>
      (congrArg (F i) ((layer (X i) 0).ranks_map (copies _ (monomials r (1 + g l))))).trans (by rw [(F i).smul, Fintype.card_coe])

end SteinbergForms.Lifting.Nets
