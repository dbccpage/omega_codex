import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Ultrapower
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.GreatestSubspace

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K K' : Lin} [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K'] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {s c : ℝ}

namespace IsScalingEmbedding

theorem lat_map_snd (R : K.Sub (κ ⊕ ι)) : (lat R).map .snd = (sub R).relImage (ball 0) ⊓ ball 0 := by
  ext; rw [mem_map_snd, lat, ← ball_prod]; simp only [rel_inf, rel_prod, mem_inf, mem_relImage]; tauto

theorem relImage_ball_le_iff (R : K.Sub (κ ⊕ ι)) (S : K.Sub (μ ⊕ ι)) : (sub R).relImage (ball 0) ≤ (sub S).relImage (ball 0) ↔
    R.relImage ⊥ ≤ S.relImage ⊥ ∧ red (R.map .fst) ≤ (red (S.relSymm.relComp R)).map .fst := by
  have d (x) : x ∈ lat (R.map .fst) ↔ (∃ y, (sub R).Rel x y) ∧ x ∈ (ball 0 : K.Mod κ) := by rw [lat, mem_inf, Hom.map_map, mem_map_fst]
  have e (x) : x ∈ (lat (S.relSymm.relComp R)).map .fst ↔ x ∈ (ball 0 : K.Mod κ) ∧ ∃ y ∈ (sub S).relImage (ball 0), (sub R).Rel x y := by
    rw [mem_map_fst, lat, ← ball_prod]; simp [-ball_prod]; tauto
  rw [← fib_lat_map]
  refine ⟨fun l => ⟨(sub_le_relImage_ball S).1 (((sub_le_relImage_ball R).2 le_rfl).trans l), red_le_fib fun x m => ?_⟩, fun ⟨a, b⟩ y m => ?_⟩
  · obtain ⟨⟨y, r⟩, m⟩ := (d x).1 m
    exact (e x).2 ⟨m, y, l (mem_relImage.2 ⟨x, m, r⟩), r⟩
  obtain ⟨x, m, r⟩ := mem_relImage.1 m
  have l := lat_le_of_fib (fun x m => let ⟨m, y, _, r⟩ := (e x).1 m; lat_le_sub _ ((d x).2 ⟨⟨y, r⟩, m⟩)) b
  obtain ⟨-, z, n, q⟩ := (e x).1 (l ((d x).2 ⟨⟨y, r⟩, m⟩))
  have : y - z ∈ (sub S).relImage (ball 0) := (sub_le_relImage_ball S).2 a (by simpa using r.sub q)
  simpa only [sub_add_cancel] using add_mem this n

variable {σ : SitedFieldEmbedding K K'} (h : IsScalingEmbedding σ c) (X : K.Sub ι) (Y Z : K.Mod ι)
include h

theorem relImage_le_iff (R : K.Sub (κ ⊕ ι)) (S : K.Sub (μ ⊕ ι)) :
    (sub (σ R)).relImage (ball 0) ≤ (sub (σ S)).relImage (ball 0) ↔ (sub R).relImage (ball 0) ≤ (sub S).relImage (ball 0) := by
  rw [relImage_ball_le_iff, relImage_ball_le_iff, ← σ.le_iff, ← h.res.le_iff]; simp only [Hom.map_map, h.res_red]; simp

theorem exists_mod : ∃ φ : Hom (Data.lin K) (Data.lin K'), ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (R : K.Sub (κ ⊕ ι)),
    φ ((sub R).relImage (ball 0)) = (sub (σ R)).relImage (ball 0) := by
  choose r e using @exists_image K _ _
  let φ {ι : Type} [Finite ι] (Y : K.Mod ι) : K'.Mod ι := (sub (σ (r Y))).relImage (ball 0)
  have k {ι κ : Type} [Finite ι] [Finite κ] (R : K.Sub (κ ⊕ ι)) {Y} (q : (sub R).relImage (ball 0) = Y) : φ Y = (sub (σ R)).relImage (ball 0) := by
    rw [le_antisymm_iff, h.relImage_le_iff, h.relImage_le_iff, e, q]; simp
  refine ⟨.mk' φ (fun {ι} _ Y Z => ?_) (fun f Y => (k ((relOfMat f).relComp (r Y)) (by simp [e])).trans (by simp [φ]))
    fun f Y => (k ((relOfMat f).relSymm.relComp (r Y)) (by simp [e])).trans (by simp [φ]), fun _ _ _ _ R => k R rfl⟩
  have i (K : Lin) [Tensor K] [ValuedField K] (R S : K.Mod (ι ⊕ ι)) :
      (R.comap (Mat.fst.prod 1) ⊓ S.comap (Mat.snd.prod 1)).relImage (ball 0) = R.relImage (ball 0) ⊓ S.relImage (ball 0) := by
    ext; rw [← ball_prod]; simp [-ball_prod, (Equiv.sumArrowEquivProdArrow ι ι _).symm.surjective.exists]
    exact ⟨fun ⟨a, b, m, r⟩ => ⟨⟨a, m.1, r.1⟩, b, m.2, r.2⟩, fun ⟨⟨a, m, r⟩, b, n, q⟩ => ⟨a, b, ⟨m, n⟩, r, q⟩⟩
  exact (k ((r Y).comap (Mat.fst.prod 1) ⊓ (r Z).comap (Mat.snd.prod 1)) (by simp [i, e])).trans (by simp [φ, i])

def mod : Hom (Data.lin K) (Data.lin K') := h.exists_mod.choose

theorem mod_relImage (R : K.Sub (κ ⊕ ι)) : h.mod ((sub R).relImage (ball 0)) = (sub (σ R)).relImage (ball 0) := h.exists_mod.choose_spec R

@[simp] theorem mod_sub : h.mod (sub X) = sub (σ X) := by
  have e (L : Lin) (X Y : L.Sub ι) : (X.comap .snd).relImage Y = X := by ext; simpa using fun _ => ⟨0, zero_mem Y⟩
  simpa only [Hom.map_comap, e] using h.mod_relImage (κ := ι) (X.comap .snd)

theorem mod_ball_zero : h.mod (ball 0 : K.Mod ι) = ball 0 := by simpa using h.mod_relImage (relOfMat (1 : Mat ι ι))

@[simp] theorem mod_lat : h.mod (lat X) = lat (σ X) := by simp [lat, mod_ball_zero]

variable {Y Z} in
@[simp] theorem mod_le_iff : h.mod Y ≤ h.mod Z ↔ Y ≤ Z := by
  obtain ⟨R, rfl⟩ := exists_image Y; obtain ⟨S, rfl⟩ := exists_image Z
  rw [mod_relImage, mod_relImage, h.relImage_le_iff]

variable {Y Z} in
@[simp] theorem mod_inj : h.mod Y = h.mod Z ↔ Y = Z := by simp [le_antisymm_iff]

@[simp] theorem span_mod : span (h.mod Y) = σ (span Y) := by obtain ⟨R, rfl⟩ := exists_image Y; rw [mod_relImage]; simp
@[simp] theorem core_mod : core (h.mod Y) = σ (core Y) := by obtain ⟨R, rfl⟩ := exists_image Y; rw [mod_relImage]; simp
@[simp] theorem mod_move (g) : h.mod (move g Y) = move g (h.mod Y) := by obtain ⟨R, rfl⟩ := exists_image Y; simp [mod_ball_zero]

variable {Y} in
@[simp] theorem lies_mod {S} : Lies S (h.mod Y) ↔ Lies S Y := by simp only [Lies, ← mod_move, mod_inj]

@[simp] theorem fib_mod : fib (h.mod Y) = h.res (fib Y) := by
  obtain ⟨R, rfl⟩ := exists_image Y
  rw [mod_relImage, ← fib_inf_ball, ← fib_inf_ball (K := K), ← lat_map_snd, ← lat_map_snd]; simp [res_red]

theorem len_mod_ball (l : Y ≤ ball 0) (p : 0 < s) : len (h.mod Y) (ball s) = len Y (ball (s * c)) / c := by
  obtain ⟨R, rfl⟩ := exists_image Y
  have := h.pos
  rw [← inf_eq_left.2 l, ← lat_map_snd, Hom.map_map, mod_lat, ← mul_test .., ← mul_test .., h.test_eq _ _ p]; field_simp

theorem mod_ball_of_pos (p : 0 < s) : h.mod (ball (s * c) : K.Mod ι) = ball s := by
  have q := h.pos
  have b : (ball (s * c) : K.Mod ι) ≤ ball 0 := ball_le_ball (by positivity)
  have n := (h.mod.mono b).trans h.mod_ball_zero.le
  have l : h.mod (ball (s * c) : K.Mod ι) ≤ ball s := le_of_len (by within) (by simp [h.len_mod_ball _ b p])
  have e := len_eq_of_le_left l (ball (s + s))
  rw [h.len_mod_ball _ b (by positivity), len_ball_ball (by linarith), len_ball_ball (by nlinarith), ← sub_mul, mul_right_comm,
    mul_div_cancel_right₀ _ q.ne'] at e
  exact l.antisymm (nakayama (le_of_len (by within) (by rw [twist_ball]; linarith)) p)

@[simp] theorem mod_twist (t : ℝ) : h.mod (twist t Y) = twist (t / c) (h.mod Y) := by
  have k {t} (p : 0 < t) (Y : K.Mod ι) : h.mod (twist t Y) = twist (t / c) (h.mod Y) := by
    obtain ⟨R, rfl⟩ := exists_image Y
    have := h.mod_ball_of_pos (ι := ι) (div_pos p h.pos)
    rw [div_mul_cancel₀ _ h.pos.ne'] at this
    simp [mod_ball_zero, this]
  rw [← twist_inj (t := (|t| + 1) / c), ← k (by positivity), twist_twist, twist_twist, k (by linarith [neg_abs_le t]), add_div]

@[simp] theorem mod_ball (t : ℝ) : h.mod (ball t : K.Mod ι) = ball (t / c) := by simpa [mod_ball_zero] using h.mod_twist (ball 0 : K.Mod ι) t

@[simp] theorem lead_mod (t : ℝ) : lead t (h.mod Y) = h.res (lead (t * c) Y) := by
  rw [lead, lead, ← fib_mod, mod_twist, neg_div, mul_div_cancel_right₀ _ h.pos.ne']

variable {Y Z} in
@[simp] theorem mod_within_iff : h.mod Y ≲ h.mod Z ↔ Y ≲ Z :=
  ⟨fun ⟨t, l⟩ => ⟨t * c, by rwa [← h.mod_le_iff, mod_twist, mul_div_cancel_right₀ _ h.pos.ne']⟩, fun ⟨t, l⟩ => ⟨_, h.mod_twist Y t ▸ h.mod.mono l⟩⟩

theorem len_mod (w : Y ≲ Z := by within) : len (h.mod Y) (h.mod Z) = len Y Z / c := by
  let G {ι : Type} [Finite ι] (Y Z : K.Mod ι) := Y ≲ Z → len (h.mod Y) (h.mod Z) = len Y Z / c
  have inf {ι : Type} [Finite ι] (Y Z : K.Mod ι) : G Y (Y ⊓ Z) ↔ G Y Z := by simp [G, len_inf]
  have map {κ : Type} [Finite κ] (f : Mat κ ι) (Y Z) : G (Lin.Sub.map f Y) Z ↔ G Y (Z.comap f) := by
    refine imp_congr_ctx map_within_iff fun w => ?_
    have w := map_within_iff.2 w
    rw [len_map f Y Z w, Hom.map_map, len_map _ _ _ (by rwa [← Hom.map_map, mod_within_iff]), Hom.map_comap]
  have low (Y Z : K.Mod ι) (y : Y ≤ ball 0) (l : Z ≤ Y) {s} (p : 0 < s) : G Y (Z ⊔ ball (s * c)) := fun _ => by
    have a := len_eq_of_le_left (h.mod.mono l) (ball s) (within_ball ((h.mod.mono y).trans h.mod_ball_zero.le) s)
    rw [h.len_mod_ball _ y p, h.len_mod_ball _ (l.trans y) p, len_eq_of_le_left l _, add_div] at a
    simpa [h.pos.ne'] using a.symm
  have plain (X : K.Sub ι) (Z) : G (lat X) Z := fun w => by
    obtain ⟨t, p, l⟩ := w.exists_pos
    have := low (lat X) (lat X ⊓ Z) (by simp) inf_le_left (div_pos p h.pos)
    rw [← inf, div_mul_cancel₀ _ h.pos.ne', sup_comm, ← inf_sup_assoc_of_le _ inf_le_left,
      sup_eq_right.2 (le_inf inf_le_left (lat_inf_ball X p.le ▸ l)), inf] at this
    exact this w
  obtain ⟨R, rfl⟩ := exists_image Y
  have e : ((ball 0).comap .fst ⊓ sub R).map .fst = lat (R.map .fst) := by
    ext; rw [lat, mem_inf, Hom.map_map, mem_map_fst, mem_map_fst]; simp [and_comm]
  have z := sub_within_iff.1 (((sub_le_relImage_ball R).2 le_rfl).trans_within w)
  have g := plain (R.map .fst) ((sub R).relPreimage Z)
  rw [← e, map, ← inf] at g
  refine (map ..).2 ((inf ..).1 ?_) w
  convert g using 1
  refine rel_ext fun x y => ?_
  simp only [rel_inf, rel_comap_fst, rel_comap_snd, mem_relPreimage]
  exact and_congr_right fun r => ⟨fun m => ⟨y, m, r.2⟩, fun ⟨u, m, q⟩ => by
    simpa using add_mem (show y - u ∈ Z from z (by simpa using r.2.sub q)) m⟩

end IsScalingEmbedding
end RankTwoForms
