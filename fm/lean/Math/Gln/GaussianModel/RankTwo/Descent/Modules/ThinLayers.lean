import Gln.GaussianModel.RankTwo.Descent.Modules.LatticeReduction
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.CommutationWithReduction

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField
variable {K : Lin} [Tensor K] [ValuedField K] {θ s t t' : ℝ} {S : Set Site} {ι κ : Type} [Finite ι] [Finite κ] (Y Z : (K.Red θ).Sub ι)

def layerAt (s t : ℝ) : (K.Red s).Sub ι := fibMod s (twist (-t) (raiseMod Y))

theorem layerAt_mono {Y Z : (K.Red θ).Sub ι} (h : Y ≤ Z) (l : t ≤ t') : layerAt Y s t ≤ layerAt Z s t' := by unfold layerAt; gcongr

theorem on_layerAt {Y : (K.Red θ).Sub Unit} (h : On S Y) : On S (layerAt Y s t) := Lies.fibMod (Lies.twist ((lies_raiseMod Y).2 h) _)

theorem raiseMod_ball (p : 0 < θ) (t0 : 0 ≤ t) (l : t ≤ θ) : raiseMod (fibMod θ (ball t : K.Mod ι)) = ball t := by
  rw [raiseMod_fibMod _ p, inf_of_le_left (ball_le_ball t0), sup_of_le_left (ball_le_ball l)]

section
variable (s0 : 0 < s) (t0 : 0 ≤ t) (l : t + s ≤ θ)
include s0 t0 l

theorem layerAt_redMod (X : K.Sub ι) : layerAt (redMod θ X) s t = redMod s X := by
  have b : (ball (-t + θ) : K.Mod ι) ≤ ball s := ball_le_ball (by linarith)
  rw [layerAt, raiseMod_redMod _ (by linarith), Hom.map_sup, twist_ball, ← fibMod_sup_ball _ s0, sup_assoc, sup_of_le_right b, fibMod_sup_ball _ s0, twist_lat,
    ← fibMod_inf_ball, inf_assoc, inf_of_le_right (ball_le_ball (K := K) (ι := ι) (neg_nonpos.2 t0) :), fibMod_inf_ball, fibMod_sub]

theorem excess_layerAt : s * exc (layerAt Z s t) (layerAt Y s t) = θ * exc (Z ⊓ fibMod θ (ball t)) (Y ⊔ fibMod θ (ball (t + s))) := by
  have p : 0 < θ := by linarith
  rw [layerAt, layerAt, excess_fibMod _ _ s0, excess_eq_len _ _ p, raiseMod_inf, raiseMod_sup, raiseMod_ball p t0 (by linarith), raiseMod_ball p (by linarith) l,
    mul_div_cancel₀ _ s0.ne', mul_div_cancel₀ _ p.ne', ← len_twist t (_ ⊓ ball 0) (_ ⊔ ball s)]
  simp [twist_twist, twist_zero]

theorem layerAt_sup (Y : (K.Red θ).Sub Unit) {X : K.Sub Unit} (x : On S X) (y : On Sᶜ Y) : layerAt (redMod θ X ⊔ Y) s t ≤ redMod s X ⊔ layerAt Y s t := by
  have b : raiseMod (fibMod θ (ball t : K.Mod Unit)) = _ := raiseMod_ball (by linarith) t0 (by linarith)
  have e (Y : (K.Red θ).Sub Unit) : layerAt (Y ⊓ fibMod θ (ball t)) s t = layerAt Y s t := by simp [layerAt, b]
  have h := (flat_redMod θ X).sup_inf (Y := fibMod θ (ball t)) (On.indep_compl ((redMod θ).on x) y).symm
    (On.indep_compl ((redMod θ).on x) (Lies.fibMod (by sites))).symm
  rw [pow_unit] at h
  rw [← e, ← e Y, ← layerAt_redMod s0 t0 l X]
  refine (layerAt_mono ((inf_le_inf_left _ le_sup_right).trans h.ge) le_rfl).trans ?_
  rw [layerAt, raiseMod_sup, Hom.map_sup, sup_comm, fibMod_sup (by simp [b]), sup_comm]; rfl

end

theorem rankModulo_layerAt_le_div (s0 : 0 < s) (t0 : 0 ≤ t) (l : t' + s ≤ θ) {c : ℝ} (c0 : 0 < c) (p : 0 < θ) (gap : t + s + c * θ ≤ t') :
    exc (layerAt Z s t) (layerAt Y s t') ≤ exc Z Y / c := by
  have h (n : ℕ) (le : t + n * s ≤ t') : n * s * exc (layerAt Z s t) (layerAt Y s t') + θ * exc (Z ⊓ fibMod θ (ball (t + n * s))) Y ≤ θ * exc Z Y := by
    induction n with
    | zero => simpa [p] using excess_mono₃ inf_le_left le_rfl
    | succ n ih =>
      rw [Nat.cast_succ, add_one_mul, ← add_assoc] at *
      have a := excess_layerAt Y Z s0 (t := t + n * s) (by positivity) (by linarith)
      have b : exc (layerAt Z s t) (layerAt Y s t') ≤ exc (layerAt Z s (t + n * s)) (layerAt Y s (t + n * s)) :=
        excess_mono₃ (layerAt_mono le_rfl (by simp [s0])) (layerAt_mono le_rfl (by linarith))
      have m := (fibMod θ).mono (ball_le_ball (K := K) (ι := ι) (le_add_of_nonneg_right (a := t + n * s) s0.le))
      replace ih := ih (by linarith)
      generalize fibMod θ (ball (t + n * s) : K.Mod ι) = A, fibMod θ (ball (t + n * s + s) : K.Mod ι) = B at *
      have c : exc (Z ⊓ A) (Y ⊔ B) + exc (Z ⊓ B) Y ≤ exc (Z ⊓ A) Y := by
        grw [← show Z ⊓ B ⊔ Y ≤ Y ⊔ B by order, exc, ← sup_assoc, sup_of_le_left (inf_le_inf_left Z m)]; simp [exc]
      nlinarith
  have lt := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (a := c * θ / s) (by positivity)) s0
  rw [add_one_mul, div_mul_cancel₀ _ s0.ne'] at lt
  replace h := h ⌈c * θ / s⌉₊ (by linarith)
  have := exc_nonneg (layerAt Z s t) (layerAt Y s t')
  grw [← exc_nonneg (Z ⊓ _), ← Nat.le_ceil, div_mul_cancel₀ _ s0.ne'] at h
  rw [le_div_iff₀ c0]; nlinarith

theorem dist_map_ball (G : K.Sub (Unit ⊕ Unit)) (t0 : 0 < t) (l : t ≤ θ) :
    dist ((redMod θ G).map .snd) (fibMod θ (ball t)) = 2 * (t * test t .snd G / θ) + (1 - t / θ) - test θ .snd G := by
  have p := t0.trans_le l
  rw [dist_eq_two_mul_excess, ← test_eq_rk _ _ p, rk_eq_len _ p, raiseMod_ball p t0.le l, len_ball_ball l, mul_test _ _ t0, ← fibMod_lat, ← fibMod_map _ (lat_le_ball G),
    excess_fibMod _ _ p, inf_of_le_left (map_le_ball _ (lat_le_ball G)), sup_of_le_left (ball_le_ball l)]
  simp [sub_div, p.ne']

theorem test_scalar (t0 : 0 < t) (l : t ≤ θ) : test θ .snd (scalarRel t : K.Sub (Unit ⊕ Unit)) = 1 - t / θ := by
  have e : (lat (scalarRel t : K.Sub (Unit ⊕ Unit))).map .snd = ball t := by
    have b := twist_eq_relImage t (ball 0 : K.Mod Unit)
    rw [twist_ball, add_zero] at b
    ext y
    have : y ∈ (ball t : K.Mod Unit) → y ∈ (ball 0 : K.Mod Unit) := (ball_le_ball t0.le ·)
    rw [lat, show (ball 0 : K.Mod (Unit ⊕ Unit)) = .prod (ball 0) (ball 0) by ext; simp [ball, twist_zero, Unique.forall_iff]]
    simp only [b, mem_map_snd, rel_inf, rel_prod, mem_relImage] at this ⊢; grind
  rw [test, e, len_ball_ball l]; simp [sub_div, (t0.trans_le l).ne']

theorem exists_rank_eq_sub_tests (ι : Type) [Finite ι] : ∃ (m : Mat _ Unit) (n : Mat _ (ι ⊕ Unit)), ∀ {L : Lin} [Ranked L] (B : L.Sub ι) (R : L.Sub (ι ⊕ Unit)) (D : L.Sub Unit)
    (G H : L.Sub (Unit ⊕ Unit)), letI X := B.prod ((R.prod D).prod (G.prod H))
      rk (D ⊓ G.map .snd ⊔ (R.relImage B ⊔ H.map .snd)) = rk (X.map (m.pair n)) - rk (X.map n) := by
  refine ⟨.pull (.inr ∘ .inl ∘ .inr) + (.pull (.inr ∘ .inl ∘ .inl ∘ .inr) + .pull (.inr ∘ .inr ∘ .inr ∘ .inr)),
    .pair (.fst - .pull (.inr ∘ .inl ∘ .inl ∘ .inl)) (.pull (.inr ∘ .inl ∘ .inr) - .pull (.inr ∘ .inr ∘ .inl ∘ .inr)), fun B R D G H => ?_⟩
  rw [← rk_map_inf_ker]; congr 1; ext
  simp [Lin.Sub.mem_sup, Sum.exists_sum, Lin.Sub.Rel, ← Sum.elim_zero_zero, Sum.elim_eq_iff, sub_eq_zero]
  constructor
  · rintro ⟨a, ⟨d, x, g⟩, b, ⟨y, m, r⟩, c, ⟨z, h⟩, rfl⟩
    exact ⟨y, y, b, a, x, a, z, c, ⟨⟨m, ⟨r, d⟩, g, h⟩, rfl, rfl⟩, rfl⟩
  · rintro ⟨y, y', b, a, x, a', z, c, ⟨⟨m, ⟨r, d⟩, g, h⟩, e, e'⟩, rfl⟩
    obtain ⟨rfl, rfl⟩ : y = y' ∧ a = a' := ⟨e, e'⟩
    exact ⟨a, ⟨d, x, g⟩, b, ⟨y, m, r⟩, c, ⟨z, h⟩, rfl⟩

theorem Flat.inf_le_relImage {L : Lin} [Sited L] {A : L.Sub Unit} {R : L.Sub (Unit ⊕ Unit)} (q : Flat A) (i : Indep R A) : A ⊓ R.map .snd ≤ R.relImage A := by
  have e : (R ⊓ A.pow _).map .snd = R.map .snd ⊓ A.pow Unit := by
    refine eq_of_le_of_rk_le (map_le_iff.2 (inf_le_inf ((gc _).le_u_l R) (pow_le_comap A _))) ?_
    have := rk_exact .snd (R ⊓ A.pow _)
    rw [inf_right_comm, q i, q (by indep), ← rk_exact .snd R] at this
    rw [q (by indep)]; linarith
  rw [pow_unit, inf_comm _ A] at e
  exact e ▸ Lin.Sub.map_mono _ fun x m => Lin.Sub.mem_inf.2 ⟨by simpa using pow_le_comap A (.fst : Mat (Unit ⊕ Unit) _) m.2, m.1⟩

end RankTwoForms.Descent
