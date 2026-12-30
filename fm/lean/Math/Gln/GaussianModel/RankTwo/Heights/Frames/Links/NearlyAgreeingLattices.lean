import Gln.GaussianModel.RankTwo.Heights.Frames.Space
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Product

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Set

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {N N' M : Space K P} {v : Weight P} {A : P → K.Sub Unit} {m : P → ℝ}
  {X X' L : K.Mod Unit} {R : K.Sub Unit} {H η η' ε c c' Λ : ℝ}

theorem len_target_le_of_le {Y : K.Mod Unit} {A B : K.Sub Unit} {t} (i : X ≤ Y) (l : Y ≤ L) (k : B ≤ A) (b : Y ≲ ball 0) (o : t ∈ Icc 0 H) :
    len X (twist t Y ⊔ sub B) + len Y (twist H L ⊔ sub A) ≤ len X (twist t L ⊔ sub A) + H * exc (span Y) B := by
  have le : twist t Y ⊔ sub B ≤ twist t L ⊔ sub A := by gcongr
  have h₁ := len_eq_of_le_right X le
  have h₂ := len_eq_of_le_right Y le
  have h₃ : len (X ⊓ (twist t L ⊔ sub A)) (twist t Y ⊔ sub B) ≤ len (Y ⊓ (twist t L ⊔ sub A)) (twist t Y ⊔ sub B) := by gcongr
  have h₄ := len_target_le_add Y L A t H
  have h₅ : (H - t) * exc (span Y) A ≤ (H - t) * exc (span Y) B := by gcongr; linarith [o.2]
  rw [max_eq_left (sub_nonneg.2 o.2)] at h₄
  linarith [len_target Y B o.1]

namespace Space

def null (N N' : Space K P) (R : K.Sub Unit) (H : ℝ) : K.Mod Unit := twist H (N.lat ⊔ N'.lat) ⊔ sub R

def carry (N N' : Space K P) (R : K.Sub Unit) (H : ℝ) (X : K.Mod Unit) : K.Mod Unit := N'.lat ⊓ (X ⊔ N.null N' R H)

theorem null_comm (N N' : Space K P) : N.null N' = N'.null N := by unfold null; rw [sup_comm N.lat]

theorem within_null (h : X ≤ N.lat) : X ≲ N.null N' R H := by unfold null; within

theorem within_null' (h : X ≤ N'.lat) : X ≲ N.null N' R H := by unfold null; within

@[simp] theorem carry_le : N.carry N' R H X ≤ N'.lat := inf_le_left

@[gcongr] theorem carry_mono (h : X ≤ X') : N.carry N' R H X ≤ N.carry N' R H X' := by unfold carry; gcongr

theorem twist_le_carry (p : 0 ≤ H) : twist H N'.lat ≤ N.carry N' R H X :=
  le_inf (twist_le _ p) (le_sup_of_le_right (le_sup_of_le_left (by simp)))

theorem len_carry (h : X' ≤ N'.lat) : len X' (N.carry N' R H X) = len X' (X ⊔ N.null N' R H) := by
  rw [carry, inf_comm, len_inf_of_le h]

theorem len_carry_carry (w : X ≲ L) : len (N.carry N' R H X) (N.carry N' R H L) ≤ len X L := by
  rw [len_carry carry_le]
  exact (len_mono_left inf_le_right _).trans (len_sup_right ..)

theorem sup_null (p : 0 ≤ H) : N.lat ⊔ N.null N' R H = N.lat ⊔ sub R ⊔ twist H N'.lat := by
  rw [null, Hom.map_sup, ← sup_assoc, ← sup_assoc, sup_of_le_left (twist_le N.lat p), sup_right_comm]

theorem Fills.len_le (h : N'.Fills N R H c) (p : 0 ≤ H) (i : X ≤ N.lat) : len X (N.carry N' R H X ⊔ N.null N' R H) ≤ c * N.rank := by
  have w : N.lat ≲ N.null N' R H := within_null le_rfl
  rw [Fills, ← sup_null p, null_comm] at h
  rw [carry, inf_comm, inf_sup_assoc_of_le _ le_sup_right, inf_comm, len_inf_of_le le_sup_left]
  exact (len_mono_left i _).trans h

theorem Fills.len_carry_le (h : N.Fills N' R H c) (p : 0 ≤ H) (w : N.lat ≲ X) :
    len N'.lat (N.carry N' R H X) ≤ len N.lat X + c * N'.rank := by
  have w' : N'.lat ≲ N.null N' R H := within_null' le_rfl
  rw [Fills, ← sup_null p] at h
  rw [len_carry le_rfl]
  linarith [len_triangle N'.lat (N.lat ⊔ N.null N' R H) (X ⊔ N.null N' R H), len_sup_right N.lat X (N.null N' R H)]

variable [v.IsMean]

theorem carries_iff (n : N'.Valid) (k : ∀ z, N'.kernel z ≤ A z) (p : 0 ≤ H) :
    N.Carries N' v A H η ↔ (1 - η) * H * N'.rank ≤ v.lenShare (ValuedField.vanish (N.lat ⊔ N'.lat) A fun _ => H) N'.lat := by
  have e z : len (N'.lat ⊓ (twist H N.lat ⊔ sub (A z))) (N'.vanish (fun _ => H) z) =
      H * N'.rank - len N'.lat (ValuedField.vanish (N.lat ⊔ N'.lat) A (fun _ => H) z) := by
    have t := twist_le N'.lat p
    have h := len_split (twist H N.lat ⊔ sub (A z)) (inf_le_right : (twist H N'.lat ⊔ sub (N'.kernel z)) ⊓ N'.lat ≤ _)
    have q : (twist H N'.lat ⊔ sub (N'.kernel z)) ⊓ N'.lat ⊔ (twist H N.lat ⊔ sub (A z)) = twist H (N.lat ⊔ N'.lat) ⊔ sub (A z) := by
      have : sub (N'.kernel z) ≤ sub (A z) := by simpa using k z
      rw [sup_inf_assoc_of_le _ t, Hom.map_sup]; order
    rw [len_inf_of_le inf_le_left, len_inf', len_target _ _ p, span_lat, n.rank_eq, q] at h
    simp only [vanish, vanish_apply]; linarith
  simp only [Carries, e, Weight.map_sub, Weight.lenShare, Weight.const, Weight.IsMean.mass_eq]
  constructor <;> intro <;> linarith

theorem Valid.lenShare_le (n : N.Valid) (k : ∀ z, N.kernel z ≤ A z) (l : N.lat ≤ L) (i : X ≤ N.lat) (o : ∀ z, m z ∈ Icc 0 H) :
    v.lenShare (N.vanish m) X + v.lenShare (ValuedField.vanish L A fun _ => H) N.lat ≤ v.lenShare (ValuedField.vanish L A m) X + H * N.rank := by
  have b := Bdd.of_mem o
  have := v.mono (fun z => len_target_le_of_le i l (k z) (by simp) (o z)) ((bdd_len X (N.vanish m)).add (bdd_len N.lat (ValuedField.vanish L A fun _ => H)))
    ((bdd_len X (ValuedField.vanish L A m)).add (by fun_prop))
  simpa [n.rank_eq, Weight.lenShare, vanish_apply] using this

theorem lenShare_null_le (A : P → K.Sub Unit) (b : L ≲ ball 0) (i : X ≤ L) (i' : X' ≤ L) (l : X' ≤ X ⊔ (twist H L ⊔ sub R)) (p : 0 ≤ H) (o : ∀ z, m z ∈ Icc 0 H) :
    v.lenShare (ValuedField.vanish L A m) X' ≤ v.lenShare (ValuedField.vanish L A m) X + H * v.share A R := by
  have d := Bdd.of_mem o
  have t := twist_le L p
  have le : X' ≤ X ⊔ sub R ⊓ L ⊔ twist H L := by
    rw [sup_right_comm, ← sup_inf_assoc_of_le _ (sup_le i t), sup_assoc]; exact le_inf l i'
  have h₁ := v.lenShare_le_lenShare (ValuedField.vanish L A m) le
  rw [v.lenShare_sup_of_le fun z => twist_le_vanish (o z).2] at h₁
  have h₂ := v.lenShare_vanish_le (inf_le_right : sub R ⊓ L ≤ L) A fun z => (o z).2
  have h₃ : H * v.share A (span (sub R ⊓ L)) ≤ H * v.share A R := by gcongr; exact span_le_iff.2 inf_le_left
  linarith [v.lenShare_sup_le (ValuedField.vanish L A m) X (sub R ⊓ L)]

theorem Carries.lenShare_le (h : N.Carries N' v A H η) (n : N'.Valid) (k : ∀ z, N.kernel z ⊔ N'.kernel z ≤ A z) (i : X ≤ N.lat) (i' : X' ≤ N'.lat)
    (l : X' ≤ X ⊔ N.null N' R H) (p : 0 ≤ H) (o : ∀ z, m z ∈ Icc 0 H) :
    v.lenShare (N'.vanish m) X' ≤ v.lenShare (N.vanish m) X + H * (η * N'.rank + v.share A R) := by
  have d := Bdd.of_mem o
  have k' z := le_sup_right.trans (k z)
  have h₁ := (carries_iff n k' p).1 h
  have h₂ := n.lenShare_le (v := v) k' (le_sup_right : _ ≤ N.lat ⊔ _) i' o
  have h₃ := lenShare_null_le (v := v) A (by simp) (le_sup_of_le_left i) (le_sup_of_le_right i') l p o
  have h₄ : v.lenShare (ValuedField.vanish (N.lat ⊔ N'.lat) A m) X ≤ v.lenShare (N.vanish m) X :=
    v.lenShare_mono (fun z => vanish_mono le_sup_left (fun z => le_sup_left.trans (k z)) fun _ => le_rfl) le_rfl
  linarith

theorem Valid.len_lat_mul (h : M.Valid) (z) {A : K.Sub Unit} (w : X ≲ L) (x : Lies M.sitesᶜ X) (l : Lies M.sitesᶜ L) (a : On M.sitesᶜ A) :
    len (M.lat * X) (M.lat * L ⊔ sub (M.kernel z ⊔ A)) = M.rank * len X (L ⊔ sub A) := by
  have s := h.source_on
  have := len_smul_target_right a (by simpa using h.kernel_on z : On M.sitesᶜᶜ (M.kernel z)) M.lat X L (by simp) (by within) x l (by unfold lat; sites)
  rwa [span_lat, h.rank_eq, show (M.kernel z).pow Unit = M.kernel z by simp, sup_comm A] at this

theorem Valid.lat_mul_lat (h : M.Valid) (n : On M.sitesᶜ N.source) : (M * N).lat = M.lat * N.lat :=
  have := h.source_on
  (ValuedField.lat_mul_lat (by sites)).symm

omit [v.IsMean] in
theorem Valid.lenShare_mul_eq_rank_mul_lenShare_sup (h : M.Valid) (n : On M.sitesᶜ N.source) (n' : On M.sitesᶜ N'.source) (a : ∀ z, On M.sitesᶜ (A z)) :
    v.lenShare (ValuedField.vanish ((M * N).lat ⊔ (M * N').lat) (fun z => M.kernel z ⊔ A z) fun _ => H) (M * N').lat =
      M.rank * v.lenShare (ValuedField.vanish (N.lat ⊔ N'.lat) A fun _ => H) N'.lat := by
  have s := h.source_on
  rw [Weight.lenShare, Weight.lenShare, h.lat_mul_lat n, h.lat_mul_lat n', ← Weight.const_mul]
  congr! 2 with z
  rw [vanish_apply, vanish_apply, ← mul_sup_eq (by unfold lat; sites) (by unfold lat; sites), ← mul_twist, h.len_lat_mul z (by within) (by unfold lat; sites) (by unfold lat; sites) (a z)]

theorem Valid.mul_null (h : M.Valid) (n : On M.sitesᶜ N.source) (n' : On M.sitesᶜ N'.source) (r : On M.sitesᶜ R) :
    M.lat * N.null N' R H = (M * N).null (M * N') (M.source ⊓ R) H := by
  have s := h.source_on
  simp only [null, h.lat_mul_lat n, h.lat_mul_lat n']
  rw [mul_sup_eq (by unfold lat; sites) (by unfold lat; sites), mul_twist, mul_sup_eq (by unfold lat; sites) (by unfold lat; sites)]
  simp

end Space
end RankTwoForms.Heights
