import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Hull
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HullAtDepth
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Product

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Finite ι] {S : Set Site} {N Z : K.Mod Unit} {M Y : K.Mod ι} {Λ θ y η : ℝ}

namespace ValuedField
variable {A : K.Sub ι} {A' : K.Sub Unit} (a : On S A) (a' : On Sᶜ A')
include a a'

theorem len_smul_targets (v : Z ≲ N ⊔ sub A' := by within) (w : Y ≲ M ⊔ sub A := by within) (y : Lies S Y := by sites) (m : Lies S M := by sites)
    (z : Lies Sᶜ Z := by sites) (n : Lies Sᶜ N := by sites) :
    len (Z • Y) (N • M ⊔ sub (A ⊔ A'.pow ι)) = len ((Z ⊔ sub A') • (Y ⊔ sub A)) ((N ⊔ sub A') • (M ⊔ sub A)) := by
  have s : (Z ⊔ sub A') • (Y ⊔ sub A) ≲ (N ⊔ sub A') • (M ⊔ sub A) := Within.smul (by within) (by within)
  rw [sup_sub_smul_sup_sub (I := N), len_inf_of_le (span_le_iff.1 (by simpa only [span_smul, Hom.map_sup, span_sub] using s.span_le))]
  refine len_congr_left ((sup_le_sup_right (smul_le_smul_of_apart le_sup_left le_sup_left) _).antisymm ?_)
  rw [sup_sub_smul_sup_sub]; order

theorem len_smul_target_right (N : K.Mod Unit) (Y M : K.Mod ι) (b : N ≲ ball 0 := by within) (w : Y ≲ M ⊔ sub A := by within) (y : Lies S Y := by sites)
    (m : Lies S M := by sites) (n : Lies Sᶜ N := by sites) : len (N • Y) (N • M ⊔ sub (A ⊔ A'.pow ι)) = exc (span N) A' * len Y (M ⊔ sub A) := by
  rw [len_smul_targets a a', len_smul_right .., fibreRank_sup_sub .., len_sup_of_le le_sup_right]

theorem len_smul_target_left (Z N : K.Mod Unit) (Y : K.Mod ι) (b : Y ≲ ball 0 := by within) (v : Z ≲ N ⊔ sub A' := by within) (y : Lies S Y := by sites)
    (z : Lies Sᶜ Z := by sites) (n : Lies Sᶜ N := by sites) : len (Z • Y) (N • Y ⊔ sub (A ⊔ A'.pow ι)) = len Z (N ⊔ sub A') * exc (span Y) A := by
  rw [len_smul_targets a a', len_smul_left .., fibreRank_sup_sub .., len_sup_of_le le_sup_right]

theorem len_smul_target_le (v : Z ≲ N) (w : Y ≲ M) (b : N ≲ ball 0 := by within) (b' : Y ≲ ball 0 := by within) (y : Lies S Y := by sites)
    (m : Lies S M := by sites) (z : Lies Sᶜ Z := by sites) (n : Lies Sᶜ N := by sites) :
    len (Z • Y) (N • M ⊔ sub (A ⊔ A'.pow ι)) ≤ len Z (N ⊔ sub A') * exc (span Y) A + exc (span N) A' * len Y (M ⊔ sub A) := by
  rw [← len_smul_target_left a a' .., ← len_smul_target_right a a' .., ← len_sup_of_le (Y := N • Y) le_sup_right]
  exact len_triangle _ _ _ ((v.smul .rfl).trans_le le_sup_left) ((Within.rfl.smul w).sup_sup .rfl)

theorem le_len_smul_targets (t : ℝ) (i : Y ≤ M) (N Z : K.Mod Unit) (b : Z ⊔ N ≲ ball 0 := by within) (b' : M ≲ ball 0 := by within) (y : Lies S Y := by sites)
    (m : Lies S M := by sites) (z : Lies Sᶜ Z := by sites) (n : Lies Sᶜ N := by sites) : exc (span N) A' * len Y (twist t M ⊔ sub A) ≤
      len (Z • Y) ((Z ⊔ N) • twist t M ⊔ sub (A ⊔ A'.pow ι)) + len N (Z ⊔ (twist t N ⊔ sub A')) * exc (span M) A := by
  have := len_nonneg Y (twist t M ⊔ sub A); have := len_nonneg N (Z ⊔ (twist t N ⊔ sub A'))
  have v : Z ⊔ N ≲ Z ⊔ twist t N := by within
  have w : (Z ⊔ twist t N) • Y ≲ (Z ⊔ N) • twist t M := Within.smul (by within) (by within)
  have l : twist t N • Y ≤ (Z ⊔ N) • twist t M := by simpa using smul_le_smul_of_apart (le_sup_right : N ≤ Z ⊔ N) i
  have h := len_triangle ((Z ⊔ N) • Y) _ _ ((v.smul .rfl).trans_le le_sup_left) (w.sup_sup (.refl (sub (A ⊔ A'.pow ι))))
  rw [len_smul_target_right a a' (Z ⊔ N) Y (twist t M), len_smul_target_left a a' (Z ⊔ N) (Z ⊔ twist t N) Y,
    len_sup_of_le (Y := (Z ⊔ twist t N) • Y) le_sup_right, sup_smul_eq (Y := Y), len_sup_of_le (Y := Z • Y) (le_sup_of_le_left l), sup_assoc Z,
    show len (Z ⊔ N) (Z ⊔ (twist t N ⊔ sub A')) = len N _ from sup_comm N Z ▸ len_sup_of_le le_sup_left] at h
  linear_combination h + len Y (twist t M ⊔ sub A) * excess_mono₃ (span.mono (le_sup_right : N ≤ Z ⊔ N)) (le_refl A') +
    len N (Z ⊔ (twist t N ⊔ sub A')) * excess_mono₃ (span.mono i) (le_refl A)

end ValuedField

variable {A : P → K.Sub ι} {A' : P → K.Sub Unit} {m s : P → ℝ}

theorem ValuedField.bdd_len_twist (N Z : K.Mod ι) (A : P → K.Sub ι) (m s : P → ℝ) (d : Bdd m := by fun_prop) :
    Bdd fun z => len (twist (s z) N) (Z ⊔ vanish N A (fun z => m z + s z) z) :=
  d.elim fun C h => .of_mem fun z => ⟨len_nonneg .., len_le_mul_card ((abs_nonneg _).trans (h z))
    (le_sup_of_le_right (twist_twist C (s z) N ▸ twist_le_vanish (by linarith [le_of_abs_le (h z)])))⟩

theorem ValuedField.Hall.exists_sites [h : HasLim A] (o : Lies S M) (y : Lies S Y) (a : ∀ z, On S (A z)) :
    ∃ T ⊆ S, T.Countable ∧ Lies T M ∧ Lies T Y ∧ ∀ z, On T (A z) := by
  obtain ⟨T, c, -, t⟩ := exists_common_sites ⊤ A
  obtain ⟨U, u, _⟩ := exists_lies M; obtain ⟨V, v, _⟩ := exists_lies Y
  exact ⟨S ∩ (T ∪ (U ∪ V)), Set.inter_subset_left, (c.union (u.union v)).mono Set.inter_subset_right, by sites, by sites, fun z => On.inter (a z) (On.inl (t z))⟩

namespace Weight
variable (w : Weight P)

private theorem mul_eq_zero {f : P → ℝ} (h : w f = 0) (p : ∀ z, 0 ≤ f z) (g : P → ℝ) (b : Bdd f) (b' : Bdd g) : (w fun z => f z * g z) ≤ 0 :=
  b'.elim fun C c => (w.mono fun z => mul_le_mul_of_nonneg_left (le_of_abs_le (c z)) (p z)).trans (by simp [h])

variable (a : ∀ z, On S (A z)) (a' : ∀ z, On Sᶜ (A' z))
include a a'

theorem lenShare_smul_vanish (N : K.Mod Unit) (M Y : K.Mod ι) (m : P → ℝ) (b : N ≲ ball 0 := by within) (v : Y ≲ M := by within) (o : Lies S M := by sites)
    (y : Lies S Y := by sites) (n : Lies Sᶜ N := by sites) :
    w.lenShare (vanish (N • M) (fun z => A z ⊔ (A' z).pow ι) m) (N • Y) = w fun z => exc (span N) (A' z) * len Y (vanish M A m z) :=
  w.congr fun z => by rw [vanish, ← ValuedField.smul_twist, len_smul_target_right (a z) (a' z) .., vanish]

theorem lenShare_smul_vanish_le (u : Z ≲ N) (v : Y ≲ M) (m s : P → ℝ) (b : N ≲ ball 0 := by within) (b' : Y ≲ ball 0 := by within) (o : Lies S M := by sites)
    (y : Lies S Y := by sites) (n : Lies Sᶜ N := by sites) (z : Lies Sᶜ Z := by sites) (d : Bdd m := by fun_prop) (d' : Bdd s := by fun_prop) :
    w.lenShare (vanish (N • M) (fun z => A z ⊔ (A' z).pow ι) fun z => m z + s z) (Z • Y) ≤
      (w fun z => len Z (vanish N A' s z) * exc (span Y) (A z)) + w fun z => len Y (vanish M A m z) * exc (span N) (A' z) := by
  have := bdd_len Z (vanish N A' s); have := bdd_len Y (vanish M A m)
  rw [← map_add]
  refine w.mono (fun z => ?_) (bdd_len _ _ (.vanish (d.add d') (u.smul v)))
  simpa only [vanish, ValuedField.smul_twist, ValuedField.twist_smul, twist_twist, span_twist, mul_comm] using
    len_smul_target_le (a z) (a' z) (u.trans (within_twist (s z) N)) (v.trans (within_twist (m z) M))

variable [HasLim A]

theorem smul_deep_le (i : Z ≤ w.deep N A' s) (M : K.Mod ι) (m : P → ℝ) (b : N ≲ ball 0 := by within) (b' : M ≲ ball 0 := by within) (o : Lies S M := by sites)
    (n : Lies Sᶜ N := by sites) (z : Lies Sᶜ Z := by sites) (d : Bdd m := by fun_prop) (d' : Bdd s := by fun_prop) :
    Z • w.deep M A m ≤ w.deep (N • M) (fun z => A z ⊔ (A' z).pow ι) fun z => m z + s z := by
  obtain ⟨i, e⟩ := w.le_deep_iff.1 i
  have y := w.lies_deep o a m; have j := w.deep_le M A m
  exact w.le_lenKer (smul_le_smul_of_apart i j) ((w.lenShare_smul_vanish_le a a' i.within j.within m s).trans
    (add_nonpos (w.mul_eq_zero e (fun _ => len_nonneg ..) _ (bdd_len ..) (.exc ..)) (w.mul_eq_zero (w.lenShare_lenKer ..) (fun _ => len_nonneg ..) _ (bdd_len ..) (.exc ..))))

theorem mul_lenHull_le_smul (y Λ : ℝ) (i : Y ≤ M) (u : Z ≲ N) (m s : P → ℝ) (b : N ≲ ball 0 := by within) (b' : M ≲ ball 0 := by within) (o : Lies S M := by sites)
    (o' : Lies S Y := by sites) (n : Lies Sᶜ N := by sites) (z : Lies Sᶜ Z := by sites) (d : Bdd m := by fun_prop) (d' : Bdd s := by fun_prop)
    (l : 0 ≤ Λ := by positivity) (p : 0 ≤ y := by positivity) : y * w.lenHull Λ Y (vanish M A m) ≤
      w.lenHull Λ (Z • Y) (vanish (N • M) (fun z => A z ⊔ (A' z).pow ι) fun z => m z + s z) + Λ * ((w fun z => (y - exc (span N) (A' z))⁺ * len Y (vanish M A m z)) +
        w fun z => len (twist (s z) N) (Z ⊔ vanish N A' (fun z => m z + s z) z) * exc (span M) (A z)) := by
  obtain ⟨T, t, c, _, _, _⟩ := Hall.exists_sites o o' a
  let C z := (Z ⊔ twist (s z) N) • twist (m z) M ⊔ sub (A z ⊔ (A' z).pow ι)
  have k z : vanish (N • M) (fun z => A z ⊔ (A' z).pow ι) (fun z => m z + s z) z ≤ C z :=
    sup_le_sup_right ((smul_le_left le_sup_right).trans' (by simp [twist_twist])) _
  have v : Z • Y ≲ᵤ C := (WithinAll.vanish (d.add d') (u.smul i.within)).mono k
  refine (w.mul_lenHull_le_of_lenShare (Z := Z) (C := C) (b := fun z => by unfold vanish; sites) c Λ (fun z => ?_) fun J j _ => ?_).trans
    (add_le_add_left (w.lenHull_mono le_rfl le_rfl k (.vanish (d.add d') (u.smul i.within))) _)
  · rw [vanish, smul_sup_eq]; exact sup_le_sup (smul_le_left le_sup_left) (by rw [smul_sub_eq]; exact sub.mono (inf_le_left.trans le_sup_left))
  have := bdd_len J (vanish M A m); have := bdd_len Y (vanish M A m); have := bdd_len_twist N Z A' m s
  have := bdd_len (Z • J) C (v.of_within (smul_le_right j).within)
  rw [lenShare, lenShare, ← const_mul, ← map_add, ← map_add]
  refine w.mono fun z => ?_
  have h := le_len_smul_targets (a z) (a' z) (m z) (j.trans i) (twist (s z) N) Z
  rw [span_twist, twist_twist] at h
  have := mul_le_mul (le_posPart (y - exc (span N) (A' z))) (len_mono_left j _ ((WithinAll.vanish (A := A) d i.within).within z)) (len_nonneg ..) (posPart_nonneg _)
  dsimp only [vanish, C] at this ⊢; linarith

theorem mul_len_deep_le (i : Y ≤ M) (j : Z ≤ N) (r : (w fun z => (y - exc (span N) (A' z))⁺) = 0)
    (e : (w fun z => len (twist (s z) N) (Z ⊔ vanish N A' (fun z => m z + s z) z)) = 0) (b : N ≲ ball 0 := by within) (b' : M ≲ ball 0 := by within)
    (o : Lies S M := by sites) (o' : Lies S Y := by sites) (n : Lies Sᶜ N := by sites) (z : Lies Sᶜ Z := by sites) (d : Bdd m := by fun_prop)
    (d' : Bdd s := by fun_prop) (p : 0 ≤ y := by positivity) :
    y * len Y (w.deep M A m) ≤ len (Z • Y) (w.deep (N • M) (fun z => A z ⊔ (A' z).pow ι) fun z => m z + s z) := by
  refine le_of_tendsto ((w.tendsto_lenHull i _).const_mul y) ((eventually_ge_atTop 0).mono fun Λ l => (w.mul_lenHull_le_smul a a' y Λ i j.within m s).trans ?_)
  exact add_le_of_le_of_nonpos (w.lenHull_le_len_lenKer Λ (smul_le_smul_of_apart j i) _) (mul_nonpos_of_nonneg_of_nonpos l (add_nonpos
    (w.mul_eq_zero r (fun _ => posPart_nonneg _) _ (by fun_prop) (bdd_len ..)) (w.mul_eq_zero e (fun _ => len_nonneg ..) _ (bdd_len_twist ..) (.exc ..))))

theorem mul_hullAt_le_of_le (y θ Λ : ℝ) (u : Z ≲ N) (M : K.Mod ι) (b : N ≲ ball 0 := by within) (b' : M ≲ ball 0 := by within) (o : Lies S M := by sites)
    (n : Lies Sᶜ N := by sites) (z : Lies Sᶜ Z := by sites) (t : 0 < θ := by positivity) (l : 0 ≤ Λ := by positivity) (p : 0 ≤ y := by positivity) :
    y * w.hullAt θ Λ M A ≤ w.lenHull Λ (Z • M) (vanish (N • M) (fun z => A z ⊔ (A' z).pow ι) fun _ => θ) / θ +
      Λ * w fun z => ((y - exc (span N) (A' z))⁺ + len N (Z ⊔ vanish N A' (fun _ => θ) z) / θ) * exc (span M) (A z) := by
  have := w.mul_lenHull_le_smul a a' y Λ (le_refl M) u (fun _ => θ) fun _ => 0
  simp only [add_zero, twist_zero, vanish_apply M, len_target M _ t.le b', mul_left_comm _ θ, const_mul] at this
  simp only [hullAt, add_mul, map_add, div_mul_eq_mul_div, div_const]
  grw [← mul_div_assoc, this]; apply le_of_eq; field_simp

theorem mul_hullAt_le_smul (y θ Λ : ℝ) (N : K.Mod Unit) (M : K.Mod ι) (b : N ≲ ball 0 := by within) (b' : M ≲ ball 0 := by within) (o : Lies S M := by sites)
    (n : Lies Sᶜ N := by sites) (t : 0 < θ := by positivity) (l : 0 ≤ Λ := by positivity) (p : 0 ≤ y := by positivity) :
    y * w.hullAt θ Λ M A ≤ w.hullAt θ Λ (N • M) (fun z => A z ⊔ (A' z).pow ι) + Λ * w fun z => (y - exc (span N) (A' z))⁺ * exc (span M) (A z) := by
  simpa only [len_of_le (le_sup_left (a := N)), zero_div, add_zero, hullAt] using w.mul_hullAt_le_of_le a a' y θ Λ (.refl N) M

omit [HasLim A] in
theorem share_span_smul (o : Lies S M) (n : Lies Sᶜ N) :
    w.share (fun z => A z ⊔ (A' z).pow ι) (span (N • M)) = w fun z => exc (span N) (A' z) * exc (span M) (A z) := by
  simp only [span_smul, w.share_inf_sup_pow (Lies.span o) a (Lies.span n) a', mul_comm]

theorem deficitAt_smul_le (y θ Λ : ℝ) (N : K.Mod Unit) (M : K.Mod ι) (b : N ≲ ball 0 := by within) (b' : M ≲ ball 0 := by within) (o : Lies S M := by sites)
    (n : Lies Sᶜ N := by sites) (t : 0 < θ := by positivity) (l : 0 ≤ Λ := by positivity) (p : 0 ≤ y := by positivity) :
    w.deficitAt θ Λ (N • M) (fun z => A z ⊔ (A' z).pow ι) ≤ y * w.deficitAt θ Λ M A + Λ * w fun z => (exc (span N) (A' z) - y)⁺ * exc (span M) (A z) := by
  have e (x : ℝ) : (x - y)⁺ = (y - x)⁺ + x - y := by rw [← neg_sub x, posPart_neg]; linarith [posPart_sub_negPart (x - y)]
  rw [w.deficitAt_eq _ _ _ _ t ((smul_within b).trans b'), w.deficitAt_eq .., w.share_span_smul a a' o n, share]
  simp only [e (exc _ _), sub_mul, add_mul, map_sub, map_add, const_mul]
  linarith [w.mul_hullAt_le_smul a a' y θ Λ N M]

variable {w} in
protected theorem Balanced.smul (h : w.Balanced θ η Λ M A) (r : (w fun z => |exc (span N) (A' z) - y|) = 0) (b : N ≲ ball 0 := by within) (b' : M ≲ ball 0 := by within)
    (o : Lies S M := by sites) (n : Lies Sᶜ N := by sites) (t : 0 < θ := by positivity) (l : 0 ≤ Λ := by positivity) (p : 0 ≤ y := by positivity) :
    w.Balanced θ η Λ (N • M) fun z => A z ⊔ (A' z).pow ι := by
  have k (f : P → ℝ) (d : Bdd f) (i : ∀ z, f z ≤ |exc (span N) (A' z) - y|) : (w fun z => f z * exc (span M) (A z)) ≤ 0 :=
    (w.mono fun z => mul_le_mul_of_nonneg_right (i z) (exc_nonneg ..)).trans (w.mul_eq_zero r (fun _ => abs_nonneg _) _ (by fun_prop) (.exc ..))
  have k₁ := k _ (by fun_prop) fun _ => le_abs_self _; have k₂ := k _ (by fun_prop) fun _ => neg_le_abs _
  simp only [neg_sub, sub_mul, map_sub, const_mul, sub_nonpos] at k₁ k₂
  unfold Balanced at *
  rw [w.share_span_smul a a' o n, k₁.antisymm k₂, ← share]
  linear_combination y * h + w.mul_hullAt_le_smul a a' y θ Λ N M + Λ * k (fun z => (y - exc (span N) (A' z))⁺) (by fun_prop) fun _ => sup_le (by grind) (abs_nonneg _)

omit a' in
theorem lenHull_smul_vanish (Λ : ℝ) (Z : K.Mod Unit) (Y M : K.Mod ι) (m : P → ℝ) (b : Z ≲ ball 0 := by within) (v : Y ≲ M := by within) (o : Lies S M := by sites)
    (y : Lies S Y := by sites) (z : Lies Sᶜ Z := by sites) (d : Bdd m := by fun_prop) (l : 0 ≤ Λ := by positivity) :
    w.lenHull Λ (Z • Y) (vanish (Z • M) A m) = rk (span Z) * w.lenHull Λ Y (vanish M A m) := by
  obtain ⟨T, t, c, o, _, a⟩ := Hall.exists_sites o y a
  rw [← w.lenHull_smul c Λ Z Y _ (b := fun z => Lies.vanish o (a z))]
  refine w.lenHull_congr fun z => ?_
  rw [← inf_vanish (N := (span Z).pow ι) (by simpa using smul_le_span_pow Z Y) (by simpa using smul_le_span_pow Z M), vanish, vanish, smul_sup_eq,
    smul_sub_eq, ValuedField.smul_twist, inf_comm (A z)]

omit a' in
theorem hullAt_smul (θ Λ : ℝ) (Z : K.Mod Unit) (M : K.Mod ι) (b : Z ≲ ball 0 := by within) (o : Lies S M := by sites) (z : Lies Sᶜ Z := by sites)
    (l : 0 ≤ Λ := by positivity) : w.hullAt θ Λ (Z • M) A = rk (span Z) * w.hullAt θ Λ M A := by
  rw [hullAt, w.lenHull_smul_vanish a Λ Z M M _, hullAt, mul_div_assoc]

end Weight
end RankTwoForms
