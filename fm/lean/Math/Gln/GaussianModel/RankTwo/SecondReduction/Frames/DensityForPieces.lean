import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.PointExponent
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.MeanLength
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import Gln.GaussianModel.RankTwo.Foundations.Weights.Constructions
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Generators

noncomputable section
namespace RankTwoForms.Integers.Frames
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P P' ι κ : Type} [Finite ι] [Finite κ] {c d k s θ ε : ℝ}

section
variable {M Y Z Z' : K.Mod ι} {C C' J : K.Sub ι}

theorem len_le_add_loss (p : 0 ≤ θ) (q : 0 < k) (t : twist θ M ≤ Z) (l : Z ≤ Z') (j : sub J ≤ Z) (c : twist (s - k) (lat C) ≤ Z)
    (h : M ⊓ Z' ≤ twist s (lat (C ⊔ J)) ⊔ Z) : len M Z ≤ len M Z' + θ * (exc C J - excMod k C J) := by
  have v : M ≲ Z := ⟨_, t⟩
  rw [len_eq_of_le_right M l]
  grw [len_le_mul_gens p (((twist θ).mono (inf_le_left (b := Z'))).trans t)]
  gcongr
  have a := gens_mono h (le_refl Z)
  have b := gens_anti (twist s (lat (C ⊔ J))) (show twist s (twist (-k) (lat C ⊔ sub J)) ≤ Z by simpa [twist_twist, ← sub_eq_add_neg, j] using c)
  have e := rkMod_le_rk_lead (θ := k) (lat C ⊔ sub J)
  rw [gens_sup] at a
  rw [gens_twist, gens_lat, inf_of_le_left (span_le_iff.1 (by simp)), ← lead] at b
  have f : k * rkMod k (lat C ⊔ sub J) = k * (excMod k C J + rk J) := by
    rw [mul_add, mul_excMod, ← len_lat_ball J q.le, rkMod, mul_div_cancel₀ _ q.ne', sup_inf_assoc_of_le _ (lat_le_ball C), ← lat, len_sup_eq (lat C) (lat J) (ball k),
      ← len_inf_of_le (Z := sub J ⊔ ball k) (lat_le_ball C), sup_comm (sub J), sup_inf_assoc_of_le _ (ball_le_ball q.le), sup_comm, lat, lat]
  have f := mul_left_cancel₀ q.ne' f
  rw [exc]; linarith

def filler (C' : K.Sub ι) (k d : ℝ) : K.Mod ι := twist (-k) (lat C') ⊔ ball (k + d)

theorem len_filler (v : M ≲ Y) : len (twist k (M ⊔ filler C' k d)) (twist k (Y ⊔ filler C' k d) ⊔ sub J) = len M (Y ⊔ filler C' k d ⊔ sub J) := by
  rw [← twist_sub k J, ← Hom.map_sup, len_twist _ _ _ (by within), twist_sub, len_sup_of_le (by order)]

theorem abs_len_piece (J : K.Sub ι) (p : 0 ≤ θ) (q : 0 < k) (c : C' ≤ C) (a : twist d (lat C) ≤ Y) (i : Y ≤ M) (b : M ≤ lat C) (t : twist θ M ≤ Y) :
    |len M (Y ⊔ sub (J ⊔ C')) - len M (Y ⊔ filler C' k d ⊔ sub J)| ≤ θ * (exc C J - excMod k C J + (exc C' J - excMod k C' J)) := by
  have v : M ≲ Y := ⟨_, t⟩
  have m := b.trans (lat_le_ball _)
  have l : Y ⊔ twist (-k) (lat C') ⊔ sub J ≤ Y ⊔ sub (J ⊔ C') := by rw [sup_assoc, Hom.map_sup sub, sup_comm (sub J)]; gcongr _ ⊔ (?_ ⊔ _); simp
  have l' : Y ⊔ twist (-k) (lat C') ⊔ sub J ≤ Y ⊔ filler C' k d ⊔ sub J := by gcongr; exact le_sup_left
  have h := len_le_add_loss (s := 0) (C := C') p q (le_sup_of_le_left (le_sup_of_le_left t)) l le_sup_right (le_sup_of_le_left (by simp)) <| by
    grw [m, inf_comm, sup_inf_assoc_of_le _ (i.trans m), twist_zero, lat, sup_comm J]; order
  have h' := len_le_add_loss (s := k + d) (C := C) p q (le_sup_of_le_left (le_sup_of_le_left t)) l' le_sup_right
      (le_sup_of_le_left (le_sup_of_le_left (by simpa using a))) <| by
    have s := (le_lat_iff.1 b).1
    have : Y ⊔ twist (-k) (lat C') ⊔ sub J ≤ sub (C ⊔ J) := span_le_iff.1 (by have := span.mono i; simp only [Hom.map_sup, span_twist, span_lat, span_sub]; order)
    rw [twist_lat, sup_comm (sub (C ⊔ J) ⊓ _), inf_comm (sub (C ⊔ J)), ← sup_inf_assoc_of_le _ this, inf_comm]
    exact inf_le_inf (by rw [filler]; order) (span_le_iff.1 (le_sup_of_le_left s))
  have := len_mono_right M l
  have := len_mono_right M l'
  rw [abs_le]; constructor <;> linarith

end

def reading (v : Weight P') (J : P' → K.Sub κ) (M Y : K.Mod Unit) : ℝ := v fun z => len (M.pow κ) (Y.pow κ ⊔ sub (J z))

def Reads (S : Set Site) (c d ε : ℝ) (N : K.Sub Unit) (v : Weight P') (J : P' → K.Sub κ) (w : Weight P) (A : P → K.Sub Unit) : Prop :=
  ∀ θ > c, ∀ M Y, Lies S M → Lies S Y → twist d (lat N) ≤ Y → Y ≤ M → M ≤ lat N → twist θ M ≤ Y →
    |reading v J M Y - w fun z => len M (Y ⊔ sub (A z))| ≤ ε * θ

variable {S : Set Site} {v : Weight P'} {J : P' → K.Sub κ} {w : Weight P} {A : P → K.Sub Unit} {C C' : K.Sub Unit} {M Y : K.Mod Unit}

def loss (w : Weight P) (A : P → K.Sub ι) (C : K.Sub ι) (k : ℝ) : ℝ := w fun z => exc C (A z) - excMod k C (A z)

theorem abs_mean_piece {M Y : K.Mod ι} {C C' : K.Sub ι} (w : Weight P) (A : P → K.Sub ι) (p : 0 ≤ θ) (q : 0 < k) (c : C' ≤ C) (a : twist d (lat C) ≤ Y)
    (i : Y ≤ M) (b : M ≤ lat C) (t : twist θ M ≤ Y) : |(w fun z => len M (Y ⊔ sub (A z ⊔ C'))) -
      w fun z => len (twist k (M ⊔ filler C' k d)) (twist k (Y ⊔ filler C' k d) ⊔ sub (A z))| ≤ θ * (loss w A C k + loss w A C' k) := by
  have v : M ≲ Y := ⟨_, t⟩
  have f (C) : Bdd fun z => excMod k C (A z) := .of_mem fun z => ⟨excMod_nonneg C _, excMod_le_rk C _⟩
  have g := (bdd_len M fun z => Y ⊔ sub (A z ⊔ C')).sub (bdd_len M fun z => Y ⊔ filler C' k d ⊔ sub (A z))
  simp only [len_filler v, loss]
  rw [← w.map_sub, ← w.map_add, ← w.const_mul]
  exact (w.abs_le g).trans (w.mono (fun z => abs_len_piece (A z) p q c a i b t) g.abs)

theorem Reads.loss_le (h : Reads S c d ε ⊤ v J w A) (o : On S C) (q : 0 < k) (a : c < k) (l : k ≤ d) (u : v.share J (C.pow κ) ≤ w.share A C + ε) :
    loss v J (C.pow κ) k ≤ loss w A C k + 2 * ε := by
  have h := h k a (lat C ⊔ ball k) (ball k) (by sites) (by simp) (by simpa using ball_le_ball l) le_sup_right (by simpa using ball_le_ball q.le)
    (by simpa [twist_lat] using ball_le_ball (by linarith))
  have e {ι : Type} [Finite ι] (C J : K.Sub ι) : len (lat C ⊔ ball k) (ball k ⊔ sub J) = k * excMod k C J := by rw [mul_excMod, len_sup_of_le le_sup_left, sup_comm]
  simp only [reading, pow_sup, ball_pow, ← lat_pow, e, Weight.const_mul] at h
  simp only [loss, Weight.map_sub, Weight.share] at u ⊢
  nlinarith [neg_le_of_abs_le h]

theorem loss_nonneg (w : Weight P) (A : P → K.Sub ι) (C) (q : 0 < k) : 0 ≤ loss w A C k :=
  w.nonneg (fun _ => sub_nonneg.2 (reducedExcess_le_excess ..)) ((Bdd.exc ..).sub (.of_mem fun _ => ⟨excMod_nonneg C _, excMod_le_rk C _⟩))

theorem pow_filler (M : K.Mod Unit) : (twist k (M ⊔ filler C' k d)).pow κ = twist k (M.pow κ ⊔ filler (C'.pow κ) k d) := by simp [filler, pow_sup]

theorem forall_filler {Φ : K.Mod Unit → K.Mod Unit → Prop} (p : 0 ≤ θ) (q : 0 < k) (hd : 0 ≤ d) (o : On S C')
    (h : ∀ M Y, Lies S M → Lies S Y → twist (k + (k + d)) (lat ⊤) ≤ Y → Y ≤ M → M ≤ lat ⊤ → twist θ M ≤ Y → Φ M Y) (m : Lies S M) (y : Lies S Y) (i : Y ≤ M)
    (b : M ≤ lat C) (s : twist θ M ≤ Y) : Φ (twist k (M ⊔ filler C' k d)) (twist k (Y ⊔ filler C' k d)) :=
  h _ _ (by unfold filler; sites) (by unfold filler; sites) (by simp [filler, le_sup_of_le_right]) (by gcongr)
    (by simpa [filler, twist_twist, twist_zero] using ⟨(twist_le M q.le).trans (b.trans (lat_le_ball _)), ball_le_ball (by positivity)⟩)
    (by rw [twist_comm, twist_le_twist_iff, Hom.map_sup]; exact sup_le_sup s (twist_le _ p))

theorem Reads.piece {η} (h : Reads S c (k + (k + d)) ε ⊤ v J w A) (z : 0 ≤ c) (q : 0 < k) (hd : 0 ≤ d) (l : C' ≤ C) (o : On S C')
    (e : ε + loss w A C k + loss w A C' k + loss v J (C.pow κ) k + loss v J (C'.pow κ) k ≤ η) :
    Reads S c d η C v (fun z => J z ⊔ C'.pow κ) w fun z => A z ⊔ C' := fun θ p M Y m y a i b s => by
  have p0 := (z.trans_lt p).le
  have f := abs_mean_piece w A p0 q l a i b s
  have g := abs_mean_piece (M := M.pow κ) (Y := Y.pow κ) (C := C.pow κ) (C' := C'.pow κ) (d := d) v J p0 q (by gcongr)
    (by rw [lat_pow, Lax.map_pow]; gcongr) (by gcongr) (by rw [lat_pow]; gcongr) (by rw [Lax.map_pow]; gcongr)
  have h := forall_filler p0 q hd o (h θ p) m y i b s
  simp only [reading, pow_filler] at h ⊢
  rw [abs_le] at f g h ⊢
  constructor <;> nlinarith [f.1, f.2, g.1, g.2, h.1, h.2]

def Mirrors (S : Set Site) (n d ε : ℝ) (N : K.Sub Unit) (v : Weight P') (J : P' → K.Sub κ) (w : Weight P) (A : P → K.Sub Unit) : Prop :=
  ∀ θ > 0, ∀ M Y, Lies S M → Lies S Y → twist d (lat N) ≤ Y → Y ≤ M → M ≤ lat N → twist θ M ≤ Y →
    (v fun z => |len (M.pow κ) (Y.pow κ ⊔ sub (J z)) / n - w fun z => len M (Y ⊔ sub (A z))|) ≤ ε * θ

theorem bdd_len_pow (v : M ≲ Y) (J : P' → K.Sub κ) : Bdd fun z => len (M.pow κ) (Y.pow κ ⊔ sub (J z)) := bdd_len _ _ (WithinAll.const v.pow).sup_left

variable [v.IsMean] {n : ℝ}

theorem Mirrors.reads (h : Mirrors S n d ε C v J w A) (q : 0 ≤ n) : Reads S 0 d ε C (v.scale n⁻¹) J w A := fun θ p M Y m y a i b s => by
  simpa [reading, inv_mul_eq_div, Weight.IsMean.mass_eq] using (v.abs_le (((bdd_len_pow ⟨_, s⟩ J).div_const n).sub (.const _))).trans (h θ p M Y m y a i b s)

theorem Mirrors.piece {η} (h : Mirrors S n (k + (k + d)) ε ⊤ v J w A) (z : 0 < n) (q : 0 < k) (hd : 0 ≤ d) (l : C' ≤ C) (o : On S C')
    (e : ε + loss w A C k + loss w A C' k + loss (v.scale n⁻¹) J (C.pow κ) k + loss (v.scale n⁻¹) J (C'.pow κ) k ≤ η) :
    Mirrors S n d η C v (fun z => J z ⊔ C'.pow κ) w fun z => A z ⊔ C' := fun θ p M Y m y a i b s => by
  have f := abs_mean_piece w A p.le q l a i b s
  have g (z) := abs_len_piece (M := M.pow κ) (Y := Y.pow κ) (C := C.pow κ) (C' := C'.pow κ) (d := d) (J z) p.le q (by gcongr)
    (by rw [lat_pow, Lax.map_pow]; gcongr) (by gcongr) (by rw [lat_pow]; gcongr) (by rw [Lax.map_pow]; gcongr)
  have h := forall_filler p.le q hd o (h θ p) m y i b s
  have u : M ≲ Y := ⟨_, s⟩
  dsimp only
  have b₁ := bdd_len_pow u fun z => J z ⊔ C'.pow κ
  have b₂ := bdd_len_pow (M := twist k (M ⊔ filler C' k d)) (Y := twist k (Y ⊔ filler C' k d)) (by within) J
  have b₃ (C) : Bdd fun z => excMod k C (J z) := .of_mem fun z => ⟨excMod_nonneg C _, excMod_le_rk C _⟩
  simp only [← len_filler (u.pow (κ := κ)), ← pow_filler] at g
  generalize (w fun z => len M (Y ⊔ sub (A z ⊔ C'))) = x, (w fun z => len (twist k (M ⊔ filler C' k d)) (twist k (Y ⊔ filler C' k d) ⊔ sub (A z))) = x' at f h ⊢
  refine (v.mono (g := fun z => θ * (exc (C.pow κ) (J z) - excMod k (C.pow κ) (J z) + (exc (C'.pow κ) (J z) - excMod k (C'.pow κ) (J z))) / n +
    |len ((twist k (M ⊔ filler C' k d)).pow κ) ((twist k (Y ⊔ filler C' k d)).pow κ ⊔ sub (J z)) / n - x'| + |x - x'|) fun y => ?_).trans ?_
  · grw [← g y, ← abs_of_pos z, ← abs_div, abs_of_pos z, sub_div]; grind
  simp only [loss, Weight.scale_apply, inv_mul_eq_div] at e f
  rw [v.map_add, v.map_add, v.div_const, v.const_mul, v.map_add, v.const, Weight.IsMean.mass_eq, mul_div_assoc, add_div]
  nlinarith

end RankTwoForms.Integers.Frames
