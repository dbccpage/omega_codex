import Gln.GaussianModel.RankTwo.Planes.BoundedLines.ReductionFamily
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Main
import Gln.GaussianModel.Foundations.Sheaves.MonoidAction
import Gln.GaussianModel.Foundations.Sheaves.Main

noncomputable section
namespace RankTwoForms.Planes.Bounded
open GaussianFoundations Lin.Sub Sheaf Reduction
variable {L K : Lin} [World L] [Ranked K] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {X : L.Sub ι} {Y : L.Sub κ} {T : Set Site}
  {I I' : L.Sheaf Unit}

structure Scalar (I : L.Sheaf Unit) : Prop where
  lies : Lies ∅ I
  sat : sat I = ⊤

namespace Scalar
variable (h : Scalar I)
include h

theorem apart (F : L.Sheaf ι) : Sheaf.Apart I F := ⟨∅, h.lies, by simp⟩

theorem len_sheaf (b : Bdl X) : len (sheaf X) (I.pow ι) = height I * rk X := by
  rw [len_eq, ← smul_sheaf (h.apart _), height_smul (h.apart _)]; simp [h.sat, b, mul_comm]

theorem le_of_coprime (h' : Scalar I') (c : I ⊔ I' = ⊤) (G : L.Sheaf ι) : G ≤ G ⊓ I.pow ι ⊔ I'.pow ι :=
  calc G = I • G ⊔ I' • G := by rw [← (h.apart G).sup_smul (h'.apart G), c, top_smul]
    _ ≤ _ := sup_le_sup (le_inf (smul_le_self ..) (smul_le_pow ..)) (smul_le_pow ..)

end Scalar

theorem sum_len_le {J : Type} {I : J → L.Sheaf Unit} (h : ∀ j, Scalar (I j)) (c : Pairwise fun j k => I j ⊔ I k = ⊤) (S : Finset J)
    {F G : L.Sheaf ι} (s : sat G ≤ sat F) : ∑ j ∈ S, len G (F ⊔ (I j).pow ι) ≤ len G F := by
  induction S using Finset.cons_induction generalizing G with
  | empty => exact len_nonneg s
  | cons k S n ih =>
    have e := len_inf_eq G (F ⊔ (I k).pow ι) F
    rw [inf_eq_right.2 le_sup_left] at e
    rw [e, Finset.sum_cons, add_le_add_iff_left]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun j m => ?_) (ih ((sat.mono inf_le_left).trans s))
    unfold len; congr 2
    refine le_antisymm (sup_le (((h k).le_of_coprime (h j) (c (by rintro rfl; exact n m)) G).trans ?_) le_sup_right) (by gcongr; exact inf_le_left)
    exact sup_le_sup (inf_le_inf_left _ le_sup_right) le_sup_right

structure Images (I : L.Sheaf Unit) (K : Lin) [Ranked K] where
  scalar : Scalar I
  pos : 0 < height I
  im : Lax (Core.lin L) K
  im_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (F : L.Sheaf ι) : im (F.map f) = (im F).map f
  rk_im {ι : Type} [Finite ι] (F : L.Sheaf ι) : rk (im F) = len F (I.pow ι) / height I

theorem exists_images (s : Scalar I) (p : 0 < height I) : ∃ (K : Lin) (_ : Ranked K), Complete K ∧ Nonempty (Images I K) := by
  let Q : Subquot (Core.lin L) Unit := ⟨I, ⊤, lt_top_iff_ne_top.2 fun e => p.ne' (by rw [e, height_top])⟩
  obtain ⟨r, hr⟩ : ∃ _ : Ranked Q.lin, ∀ {ι : Type} [Finite ι] (Y : Q.lin.Sub ι), rk Y = len (Q.raise Y) (Q.bot.pow ι) / height I := by
    refine ⟨.of (fun {ι} _ Y => len (Q.raise Y) (Q.bot.pow ι) / height I) ?_ ?_ ?_, fun Y => Ranked.rk_of ..⟩
    · simp [Q, p.ne']
    · intro ι κ _ _ f Y
      rw [Q.raise_inf, Q.raise_comap, Q.raise_bot, Q.raise_map, len_sup_self, show Q.top = ⊤ from rfl, pow_top, inf_top_eq,
        len_inf_comap f _ le_rfl]; ring
    · intro ι _ Y Z h
      simp only [div_lt_div_iff_of_pos_right p, len_of_ge (Q.le_raise _), sub_lt_sub_iff_left]
      exact height_lt (by simpa only [lt_iff_le_not_ge, Q.raise_le_iff] using h) (le_trans (by simp [Q, s.sat]) (sat.mono (Q.le_raise Y)))
  have e {ι} [Finite ι] (F : L.Sheaf ι) : Q.raise (Q.lax F) = F ⊔ Q.bot.pow ι := by rw [Q.raise_lax]; simp [Q]
  let d := Ultra.diag (ultra (Filter.hyperfilter ℕ) fun _ => Q.lin)
  refine ⟨_, _, ?_, ⟨s, p, d.toLax.comp Q.lax, fun f F => ?_, fun F => ?_⟩⟩
  · infer_instance
  · rw [Lax.comp_apply, Lax.comp_apply, ← d.map_map, d.eq_iff, ← Q.raise_inj, Q.raise_map, e, e, Lin.Sub.map_sup, sup_assoc,
      sup_eq_right.2 (map_le_iff.2 (pow_le_comap _ f))]
  · rw [Lax.comp_apply, d.rk_eq, hr, e, len_sup_self]

namespace Images
variable (ψ : Images I K) (f : Mat ι κ) (F F' : L.Sheaf ι) {G : L.Sheaf κ}

theorem im_sup : ψ.im (F ⊔ F') = ψ.im F ⊔ ψ.im F' := by simp [Lin.Sub.sup_eq_map, ψ.im_map]

theorem im_sup_ideal : ψ.im (F ⊔ I.pow ι) = ψ.im F := by
  rw [im_sup, rk_eq_zero.1 (show rk (ψ.im (I.pow ι)) = 0 by rw [ψ.rk_im]; simp), sup_bot_eq]

theorem im_inf_comap (l : I.pow κ ≤ G) : ψ.im (F ⊓ G.comap f) = ψ.im F ⊓ (ψ.im G).comap f := by
  refine eq_of_le_of_rk_le (le_inf (ψ.im.mono inf_le_left) (ψ.im.le_comap inf_le_right)) (le_of_eq ?_)
  rw [rk_inf_comap, exc, ← ψ.im_map, ← im_sup]
  simp only [ψ.rk_im, len_inf_comap f F l, len_sup_eq, sup_eq_left.2 l]; ring

theorem im_inf {F'} (l : I.pow ι ≤ F') : ψ.im (F ⊓ F') = ψ.im F ⊓ ψ.im F' := by simpa using ψ.im_inf_comap 1 F l

theorem rk_sheaf (h : Bdl X) : rk (ψ.im (sheaf X)) = rk X := by
  rw [ψ.rk_im, ψ.scalar.len_sheaf h, mul_div_cancel_left₀ _ ψ.pos.ne']

theorem exists_spec [Complete K] : ∃ φ : Spec L K, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Bdl X → φ X = ψ.im (sheaf X) := by
  have H (ι : Type) [Finite ι] : ∃ g : L.Sub ι → K.Sub ι, Continuous g ∧ ∀ X, Bdl X → g X = ψ.im (sheaf X) := by
    have e {X Y : L.Sub ι} (h : Bdl X) (h' : Bdl Y) : exc (ψ.im (sheaf X)) (ψ.im (sheaf Y)) ≤ exc X Y := by
      have b := Bdl.sup h h'
      rw [exc, exc, ψ.rk_sheaf h', ← ψ.rk_sheaf b, ← im_sup]
      gcongr; exact sup_le (sheaf_mono b le_sup_left) (sheaf_mono b le_sup_right)
    have u := (LipschitzWith.mk_one (f := fun X : {X : L.Sub ι | Bdl X} => ψ.im (sheaf X.1))
      fun X Y => add_le_add (e X.2 Y.2) (e Y.2 X.2)).uniformContinuous
    exact ⟨_, (Degrees.dense.uniformContinuous_extend u).continuous, fun X h => Degrees.dense.extend_of_ind u ⟨X, h⟩⟩
  choose g c e using H
  refine ⟨⟨⟨g _, by simp [e], by simp [e], @fun ι κ _ _ f X Y l => ?_⟩, @fun ι _ => ?_⟩, e _ _⟩
  · suffices ∀ X Y, (g ι X).map f ≤ g κ (X.map f ⊔ Y) from map_le_iff.1 (by simpa only [sup_eq_right.2 (map_le_iff.2 l)] using this X Y)
    have := c ι; have := c κ
    refine fun X => isBundle_induction (isClosed_le (by fun_prop) (by fun_prop)) fun Y hY => ?_
    revert X
    refine isBundle_induction (isClosed_le (by fun_prop) (by fun_prop)) fun X hX => ?_
    rw [e _ _ hX, e _ _ (by in_class), ← ψ.im_map]
    exact ψ.im.mono (le_sheaf (by in_class) (by simp [hX]))
  · exact eq_of_eq_on_bundle₂ (fun X h => by simp only [e _ _ h, ψ.rk_sheaf h]) (continuous_rk.comp (c ι))

theorem rk_tens_sheaf {F : L.Sheaf ι} (h : Lies Tᶜ F) (l : I.pow ι ≤ F) (b : Bdl Y) (o : On T Y) :
    rk ((ψ.im F).tens (ψ.im (sheaf Y))) = rk (ψ.im F) * rk Y := by
  have i : Lies Tᶜ I := Lies.mono ψ.scalar.lies (by simp)
  have o : Lies T (sheaf Y) := lies_sheaf o
  have H {F : L.Sheaf ι} (h : Lies Tᶜ F) (l : I.pow ι ≤ F) : height ((sheaf Y).tens F) = Nat.card ι * ht Y + rk Y * height F := by
    rw [← sheaf_product ⟨T, o, h⟩, height_product ⟨T, o, h⟩, show sat F = ⊤ by simpa [ψ.scalar.sat] using sat.mono l]; simp [b]
  have l' := pow_right (ι := κ) (κ := ι) I ▸ right_mono (κ := κ) l
  rw [← tens_comm, rk_reindex, tens, ← Lax.map_left, ← Lax.map_right, ← ψ.im_inf _ l', ψ.rk_im, ψ.rk_im, len_of_ge l, len_eq, inf_assoc,
    inf_eq_right.2 l', ← pow_right, ← tens, ← tens, H h l, H (by in_class) le_rfl]; ring

end Images

def Multiplies (φ : Spec L K) : Prop := ∀ {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] (f : Mat ι μ) {T} {X : L.Sub ι} {Y : L.Sub κ},
  Bdl X → Bdl Y → On Tᶜ X → On T Y → rk (((φ X).map f).tens (φ Y)) = rk ((φ X).map f) * rk Y

structure IsMod (I : L.Sheaf Unit) (φ : Spec L K) : Prop where
  rk_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub ι} : Bdl X → height I * rk ((φ X).map f) = len ((sheaf X).map f) (I.pow κ)
  multiplies : Multiplies φ

theorem exists_mod (s : Scalar I) : ∃ (K : Lin) (_ : Ranked K) (φ : Spec L K), IsMod I φ := by
  obtain e | p := (height_nonneg I).eq_or_lt
  · obtain rfl : I = ⊤ := eq_of_le le_top (by simp [s.sat]) (by simp [← e])
    exact ⟨L, inferInstance, (Emb.id L).toSpec, by simp, fun f _ _ _ _ _ o o' => Tensor.rk_tens (Class.map _ o) (by simpa)⟩
  obtain ⟨K, _, c, ⟨ψ⟩⟩ := exists_images s p
  obtain ⟨φ, e⟩ := ψ.exists_spec
  refine ⟨K, _, φ, fun f X b => by rw [e b, ← ψ.im_map, ψ.rk_im, mul_div_cancel₀ _ p.ne'], fun f T X Y b b' o o' => ?_⟩
  have i : Lies Tᶜ I := Lies.mono s.lies (by simp)
  have o := lies_sheaf o
  rw [e b, e b', ← ψ.im_map, ← ψ.im_sup_ideal]
  exact ψ.rk_tens_sheaf (by in_class) le_sup_right b' o'

theorem liouville_of_coprime {J : Type} {I : J → L.Sheaf Unit} (h : ∀ j, Scalar (I j)) (c : Pairwise fun j k => I j ⊔ I k = ⊤) (S : Finset J)
    {Λ : J → Lin} [∀ j, Ranked (Λ j)] {φ : ∀ j, Spec L (Λ j)} (m : ∀ j, IsMod (I j) (φ j)) (p : ∀ j ∈ S, 0 < height (I j)) :
    Liouville S (fun j => height (I j)) φ where
  nonneg _ _ := height_nonneg _
  rk_perm j n _ _ _ _ g f := eq_of_eq_on_bundle₂ fun X b => mul_left_cancel₀ (p j n).ne' <| by
    rw [(m j).rk_map f b, (m j).rk_map f ((subbundle_perm_iff g).2 b), ← len_move g ((sheaf X).map f)]
    simp [Lies.fixed (h j).lies]
  sum_le f X b := by
    have := sum_len_le h c S (F := (sheaf X).map f) (G := sheaf (X.map f)) (by simp [b, Bdl.map b])
    have l : (sheaf X).map f ≤ sheaf (X.map f) := le_sheaf (Bdl.map b) (by simp [b])
    rw [len_of_ge l, height_map_sheaf f b, height_sheaf (Bdl.map b)] at this
    refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) this
    have := len_sup_eq (sheaf (X.map f)) ((sheaf X).map f) ((I j).pow _)
    rw [sup_eq_left.2 l, (h j).len_sheaf (Bdl.map b)] at this
    rw [mul_sub, (m j).rk_map f b]; linarith

end RankTwoForms.Planes.Bounded
