import Gln.GaussianModel.RankTwo.Planes.Shadows.Defs
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Basic
import Gln.GaussianModel.Foundations.Classes.Extension

noncomputable section
namespace RankTwoForms.Planes.Shadow
open GaussianFoundations Lin.Sub Reduction Finset
variable {L K : Lin} [World L] [Ranked K] {ι κ B : Type} [Finite ι] [Finite κ] {S : Set Site} {X Y : L.Sub ι}

def IsLiouvilleReduction (φ : Spec L K) : Prop := ∃ Δ > 0, Liouville {()} (fun _ => Δ) fun _ => φ

theorem rk_map_spec_le (φ : Spec L K) (f : Mat ι κ) (X : L.Sub ι) : rk ((φ X).map f) ≤ rk (X.map f) :=
  (rk_mono (φ.map_le X f)).trans_eq (φ.rk_eq _)

theorem rk_inf_le_spec (φ : Spec L K) (X Y : L.Sub ι) : rk (X ⊓ Y) ≤ rk (φ X ⊓ φ Y) := (φ.rk_eq _).ge.trans (rk_mono (φ.inf_le X Y))

theorem liouville_red {F : Finset B} {V : B → L.Div} (p : ∀ j ∈ F, PosDiv (V j)) (d : (F : Set B).Pairwise fun j k => V j ⊓ V k = 0) :
    Liouville F (fun j => ddeg (V j)) fun j => red (V j) where
  nonneg j m := (p j m).pos.le
  rk_perm j m _ _ _ _ g f X := by simp [rk_map_red (p j m)]
  sum_le f X b := by
    refine le_of_eq_of_le ?_ (lenAt_liouville f (∑ j ∈ F, V j) b)
    rw [lenAt_sum f X (fun j m => (p j m).nonneg) d, map_sum, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun j m => by rw [mul_sub, mul_rk_map_red (p j m).nonneg]

theorem obeysLiouville_red {V : L.Div} (p : PosDiv V) : IsLiouvilleReduction (red V) := ⟨_, p.pos, liouville_red (V := fun _ => V) (fun _ _ => p) (by simp)⟩

section
variable {Λ : B → Lin} [∀ j, Ranked (Λ j)] {F : Finset B} {Δ : B → ℝ} {φ : ∀ j, Spec L (Λ j)} (h : Liouville F Δ φ)
include h

theorem obeysLiouville_of_ne_zero {j} (m : j ∈ F) (n : Δ j ≠ 0) : IsLiouvilleReduction (φ j) :=
  ⟨Δ j, (h.nonneg j m).lt_of_ne' n, fun _ _ => h.nonneg j m, fun _ _ => h.rk_perm j m, fun f X b => by
    rw [sum_singleton]
    exact (single_le_sum (fun k m => mul_nonneg (h.nonneg k m) (sub_nonneg.2 (rk_map_spec_le (φ k) f X))) m).trans (h.sum_le f b)⟩

theorem sum_le_of_obeysLiouville {a b : B → ℝ} (l : ∀ j ∈ F, IsLiouvilleReduction (φ j) → a j ≤ b j) : ∑ j ∈ F, Δ j * a j ≤ ∑ j ∈ F, Δ j * b j :=
  sum_le_sum fun j m => by
    by_cases n : Δ j = 0
    · simp [n]
    · exact mul_le_mul_of_nonneg_left (l j m (obeysLiouville_of_ne_zero h m n)) (h.nonneg j m)

theorem sum_inf_le (x : Bdl X) (y : Bdl Y) :
    ∑ j ∈ F, Δ j * (rk (φ j X ⊓ φ j Y) - rk (X ⊓ Y)) ≤ ht X + ht Y - ht (X ⊓ Y) - ht (X ⊔ Y) := by
  have a := h.sum_le ((1 : Mat ι ι).comp .fst + .snd) (Bdl.prod x y)
  have b := ht_map_le .fst (X := X.prod Y ⊓ ker ((1 : Mat ι ι).comp .fst + .snd)) (by in_class)
  simp only [Lax.map_prod, Lin.Sub.map_fibre (1 : Mat ι ι), map_fst_fibre, Lin.Sub.map_one, comap_one, ht_prod x y] at a b
  refine ((sum_le_of_obeysLiouville h fun j _ _ => ?_).trans a).trans (by linarith)
  rw [show ((φ j X).prod (φ j Y)).map ((1 : Mat ι ι).comp .fst + .snd) = φ j X ⊔ φ j Y by rw [Lin.Sub.sup_eq_map]; ext; simp]
  linarith [rk_sup_add_inf X Y, rk_sup_add_inf (φ j X) (φ j Y), (φ j).rk_eq X, (φ j).rk_eq Y]

end

abbrev Span (φ : Spec L K) (S : Set Site) : Class K := spanned φ.toLax (On S)

variable {φ : Spec L K}

theorem span_of_on (h : On S X) : Span φ S (φ X) := fun _ m => m.2 h

theorem closed_span : (Span φ S).Closed := by rw [Span, spanned, sInf_eq_iInf']; exact Class.closed_iInf fun Q => Q.2.1

theorem span_mono {R} {Z : K.Sub ι} (h : Span φ S Z) (l : S ⊆ R) : Span φ R Z := h _ ⟨closed_span, fun _ _ _ o => span_of_on (On.mono o l)⟩

namespace IsLiouvilleReduction
variable (h : IsLiouvilleReduction φ)
include h

theorem map_eq (f : Mat ι κ) (n : Neutral X) : φ (X.map f) = (φ X).map f := by
  obtain ⟨Δ, p, l⟩ := h
  have := l.sum_le f n.1
  rw [sum_singleton, n.2, (Neutral.map n).2, Neutral.ht_eq (X := X ⊓ ker f) (by in_class)] at this
  exact Keeps.map_eq (by unfold Keeps; nlinarith)

theorem sup_eq (x : Neutral X) (y : Neutral Y) : φ (X ⊔ Y) = φ X ⊔ φ Y := by simp [Lin.Sub.sup_eq_map, h.map_eq _ (Neutral.prod x y)]

theorem inf_comap (f : Mat ι κ) {Y} (x : Neutral X) (y : Neutral Y) : φ (X ⊓ Y.comap f) = φ X ⊓ (φ Y).comap f := by
  refine eq_of_le_of_rk_le (inf_comap_le _) ?_
  rw [Spec.rk_eq, Reduction.rk_inf_comap, Reduction.rk_inf_comap, ← h.map_eq f x, exc, exc, ← h.sup_eq (Neutral.map x) y]; simp

theorem inf_eq (x : Neutral X) (y : Neutral Y) : φ (X ⊓ Y) = φ X ⊓ φ Y := by simpa using h.inf_comap 1 x y

theorem comap_eq (f : Mat κ ι) (x : Neutral X) : φ (X.comap f) = (φ X).comap f := by simpa using h.inf_comap f Neutral.top x

theorem rk_perm_inf (g) (X Y : L.Sub ι) : rk (φ (perm g X) ⊓ φ (perm g Y)) = rk (φ X ⊓ φ Y) := by
  obtain ⟨Δ, -, l⟩ := h
  have := l.rk_perm () (by simp) g (.fst + .snd) (X.prod Y)
  simp only [Lax.map_prod, ← Lin.Sub.sup_eq_map] at this
  have a := rk_sup_add_inf (φ X) (φ Y)
  have b := rk_sup_add_inf (φ (perm g X)) (φ (perm g Y))
  simp only [Spec.rk_eq, Emb.rk_eq] at a b; linarith

theorem rk_copy_inf {g : Equiv.Perm Site} (e : ∀ s ∈ S, g s = s) {Z : K.Sub ι} (z : Span φ S Z) (X : L.Sub ι) :
    rk (φ (perm g X) ⊓ Z) = rk (φ X ⊓ Z) := by
  let C : Class K := ⟨fun Z => ∃ N, Neutral N ∧ perm g N = N ∧ φ N = Z, ⟨⊤, by simp⟩,
    fun ⟨_, n, e, a⟩ ⟨_, n', e', a'⟩ => ⟨_, Neutral.inf n n', by simp [e, e'], by rw [h.inf_eq n n', a, a']⟩,
    fun {_ _ _ _ f _} ⟨_, n, e, a⟩ => ⟨_, Neutral.map (f := f) n, by simp [e], by rw [h.map_eq f n, a]⟩,
    fun {_ _ _ _ f _} ⟨_, n, e, a⟩ => ⟨_, Neutral.comap (f := f) n, by simp [e], by rw [h.comap_eq f n, a]⟩⟩
  let G := Σ ι : {ι : Type // Finite ι}, L.Sub ι
  have (a : G) : Finite a.1.1 := a.1.2
  let A (a : G) := φ a.2
  have s : SameRanks (.id C) A fun a => φ (perm g a.2) := by
    rintro α _ a _ ⟨N, -, e, rfl⟩
    simpa [e] using h.rk_perm_inf g (.sigma fun i => (a i).2) N
  have l : C.adjoin (fun a : {a : G // On S a.2} => A a) ≤ C.adjoin A := Class.adjoin_le.2 ⟨C.le_adjoin A, fun a => C.adjoin_self A a⟩
  have m : C.span (fun a : {a : G // On S a.2} => A a) Z :=
    z _ ⟨Class.closed_span _ _, fun ι i X o => Class.span_self C (fun a : {a : G // On S a.2} => A a) ⟨⟨⟨ι, i⟩, X⟩, o⟩⟩
  obtain ⟨ψ, c, k⟩ := s.exists_adjoin
  refine Class.closure_induction (p := fun Z => rk (φ (perm g X) ⊓ Z) = rk (φ X ⊓ Z)) m (isClosed_eq (by fun_prop) (by fun_prop)) fun Z m => ?_
  have f : ψ Z = Z := Class.adjoin_induction (p := fun Z => ψ Z = Z) m (fun _ h => c h) (fun a => (k a.1).trans (by rw [On.fixed a.2 e]))
    (fun _ _ x y e e' => by rw [ψ.map_inf (l x) (l y), e, e']) (fun _ _ x e => by simp [l x, e]) fun _ _ x e => by simp [l x, e]
  have x : C.adjoin A (φ X) := C.adjoin_self A ⟨⟨ι, ‹_›⟩, X⟩
  have y : ψ (φ X) = φ (perm g X) := k ⟨⟨ι, ‹_›⟩, X⟩
  rw [← ψ.rk_eq (Class.inf _ x (l m)), ψ.map_inf x (l m), f, y]

end IsLiouvilleReduction
end RankTwoForms.Planes.Shadow
