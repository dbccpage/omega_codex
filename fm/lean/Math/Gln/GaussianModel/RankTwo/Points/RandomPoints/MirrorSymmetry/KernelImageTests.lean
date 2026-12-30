import Gln.GaussianModel.RankTwo.Points.RandomPoints.MirrorSymmetry.ReducedTests
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length

noncomputable section
namespace RankTwoForms.Points.Mirror
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField

variable {K K' : Lin} [Tensor K] [Tensor K'] [ValuedField K] [ValuedField K'] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {s t θ ε u u' : ℝ}
  {X : K.Sub ι} {X' : K'.Sub ι} {Γ Z : K.Sub Unit}

theorem len_lat_comap (f : Mat ι κ) (X : K.Sub ι) (p : 0 < θ) : len (lat X) ((ball θ).comap f) = θ * test θ f X := by rw [mul_test f X, len_map f (lat X) (ball θ)]

theorem exists_fin (f : Mat ι κ) : ∃ (a : ℕ) (g : Mat ι (Fin a)), ∀ (K : Lin) [Tensor K] [ValuedField K] s, (ball s : K.Mod κ).comap f = (ball s).comap g := by
  obtain ⟨a, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  refine ⟨a, (Mat.pull e.symm).comp f, fun K _ _ s => ?_⟩
  ext x; simp only [Lin.Sub.mem_comap]; rw [mem_ball_iff, mem_ball_iff, e.forall_congr_left]; simp

theorem sameTests_of_forall_rat (p : 0 < u) (p' : 0 < u') (h : ∀ a (M : Mat ι (Fin a)) (q : ℚ), 0 < (q : ℝ) → test (u' * q) M X' = test (u * q) M X) :
    SameReducedTests (u' / u) X X' := by
  refine ⟨by positivity, fun M θ o => ?_⟩
  obtain ⟨a, N, e⟩ := exists_fin M
  have k (K : Lin) [Tensor K] [ValuedField K] (X : K.Sub ι) {θ} (o : 0 < θ) : test θ M X = test θ N X :=
    mul_left_cancel₀ o.ne' (by rw [← len_lat_comap _ _ o, e, len_lat_comap _ _ o])
  obtain ⟨q, -, l, t⟩ := Real.exists_seq_rat_strictAnti_tendsto (θ / u)
  rw [k K' X' (by positivity), k K X o]
  convert tendsto_nhds_unique (((continuousAt_test N X' (θ := u' * (θ / u))).tendsto.comp (t.const_mul u')).congr fun n => h a N (q n) ((div_pos o p).trans (l n)))
    ((continuousAt_test N X (θ := u * (θ / u))).tendsto.comp (t.const_mul u)) using 2 <;> field_simp

def lenPair (X : K.Sub ι) (f : Mat ι κ) (s : ℝ) (g : Mat ι μ) (t : ℝ) : ℝ := len (lat X) ((ball s).comap f ⊓ (ball t).comap g)

theorem comap_zero {L : Lin} (X : L.Sub κ) : X.comap (0 : Mat ι κ) = ⊤ := by ext; simp

theorem len_layer (M : K.Mod ι) {C : K.Mod ι} (l : ball θ ≤ C) (t) : len (twist (-t) M ⊓ ball 0) C = len M (ball t ⊓ twist t C) - len M (ball t) ∨ ¬M ≲ ball 0 := by
  refine or_not_of_imp fun w => ?_
  rw [len_inf_eq M (ball t) (twist t C), len_twist_right t (M ⊓ ball t) C]; simp

theorem tendsto_layer (M : K.Mod ι) (p : 0 < θ) : Tendsto (fun t => len (twist (-t) M ⊓ ball 0) (ball θ)) atTop (𝓝 (θ * rk (span M))) := by
  refine ((tendsto_of_tendsto_of_tendsto_of_le_of_le (f := fun t => rkMod θ (twist (-t) M)) (tendsto_lead_atTop M) tendsto_const_nhds
    (fun _ => rk_fib_le_rkMod _) fun t => by simpa using rkMod_le_rk_span (twist (-t) M) p).const_mul θ).congr fun t => mul_div_cancel₀ _ p.ne'

theorem len_sub_mem {A B C : K.Mod ι} (a : A ≤ B) (b : B ≤ ball 0) (c : ball θ ≤ C) : |len B C - len A C| ≤ len B (ball θ) - len A (ball θ) := by
  rw [len_eq_of_le_left a C, len_eq_of_le_left a (ball θ), add_sub_cancel_right, add_sub_cancel_right, abs_of_nonneg (len_nonneg ..)]; gcongr

theorem tendsto_image (X : K.Sub ι) (h : Mat ι κ) (f : Mat κ μ) (p : 0 < θ) :
    Tendsto (fun t => lenPair X h t (f.comp h) (t + θ) - lenPair X h t (0 : Mat ι μ) (t + θ)) atTop (𝓝 (θ * test θ f (X.map h))) := by
  refine tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg) (fun t => ?_)
    (sub_self (_ : ℝ) ▸ (tendsto_layer ((lat X).map h) p).const_sub (θ * rk (span ((lat X).map h))))
  have := len_sub_mem (A := twist (-t) ((lat X).map h) ⊓ ball 0) (B := lat (X.map h)) (inf_le_inf_right _ (twist_le_sub.2 ((lat_map_le ..).trans (lat_le_sub _))))
    (lat_le_ball _) (ball_le_comap f θ)
  rw [len_lat_comap _ _ p, (len_layer _ (ball_le_comap f θ) t).resolve_right (not_not.2 (by within)), len_lat_ball _ p.le, len_map h (lat X) (ball t), len_map h (lat X) (ball t ⊓ twist t ((ball θ).comap f))] at this
  simpa [dist_comm _ (θ * _), Real.dist_eq, lenPair, comap_zero, Lin.Sub.comap_comap, Lin.Sub.comap_inf, sub_sub_eq_add_sub] using this

theorem tendsto_kernel (X : K.Sub ι) (g : Mat ι κ) (f : Mat ι μ) (p : 0 < θ) :
    Tendsto (fun t => lenPair X f θ g (t + θ) - lenPair X (0 : Mat ι μ) θ g (t + θ)) atTop (𝓝 (θ * test θ f (X ⊓ ker g))) := by
  refine tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg) (fun t => ?_)
    (sub_self (_ : ℝ) ▸ (tendsto_layer ((lat X).map g) p).const_sub (θ * rk (span ((lat X).map g))))
  have := len_sub_mem (A := lat (X ⊓ ker g)) (B := lat X ⊓ (ball (t + θ)).comap g) (by rw [← lat_inf_ker]; exact inf_le_inf_left _ (Lin.Sub.comap_mono _ bot_le))
    (inf_le_left.trans (lat_le_ball _)) (ball_le_comap f θ)
  have a := len_inf_eq (lat X) (ball θ) ((ball (t + θ)).comap g)
  rw [lat_inf_ball _ p.le, len_twist_left θ (lat X) ((ball (t + θ)).comap g), len_lat_ball _ p.le, inf_comm, len_inf_eq (lat X) ((ball (t + θ)).comap g) (ball θ)] at a
  rw [len_lat_comap _ _ p, len_lat_ball _ p.le] at this
  rw [(len_layer _ le_rfl t).resolve_right (not_not.2 (by within)), twist_ball, ball_inf_ball, max_eq_right (by linarith), len_map g (lat X) (ball t), len_map g (lat X) (ball (t + θ)),
    lenPair, inf_comm, len_inf_eq (lat X) ((ball (t + θ)).comap g) ((ball θ).comap f)]
  simp [lenPair, comap_zero, Real.dist_eq] at a ⊢
  linear_combination this + a - θ * rk_exact g X

def SamePairs (u u' : ℝ) (X : K.Sub ι) (X' : K'.Sub ι) : Prop := ∀ ⦃κ μ : Type⦄ [Finite κ] [Finite μ] (f : Mat ι κ) (g : Mat ι μ) (q : ℚ) (t : ℝ),
  0 < (q : ℝ) → q ≤ t → lenPair X' f (u' * q) g (u' * t) / u' = lenPair X f (u * q) g (u * t) / u

theorem SamePairs.image (h : SamePairs u u' X X') (p : 0 < u) (p' : 0 < u') (g : Mat ι κ) : SameReducedTests (u' / u) (X.map g) (X'.map g) :=
  sameTests_of_forall_rat p p' fun a f q o => by
    have l {u : ℝ} (p : 0 < u) := tendsto_natCast_atTop_atTop.const_mul_atTop p
    have := tendsto_nhds_unique_of_eventuallyEq (((tendsto_image X' g f (mul_pos p' o)).comp (l p')).div_const u') (((tendsto_image X g f (mul_pos p o)).comp (l p)).div_const u) <|
      (eventually_gt_atTop 0).mono fun n k => by
        have (f : Mat ι (Fin a)) := h g f n (n + q) (by positivity) (by push_cast; linarith)
        simp_all only [Function.comp, sub_div, mul_add, Rat.cast_natCast]
    field_simp at this; simpa only [mul_comm] using this

theorem SamePairs.kernel (h : SamePairs u u' X X') (p : 0 < u) (p' : 0 < u') (g : Mat ι κ) : SameReducedTests (u' / u) (X ⊓ ker g) (X' ⊓ ker g) :=
  sameTests_of_forall_rat p p' fun a f q o => by
    have l {u : ℝ} (p : 0 < u) := tendsto_natCast_atTop_atTop.const_mul_atTop p
    have := tendsto_nhds_unique_of_eventuallyEq (((tendsto_kernel X' g f (mul_pos p' o)).comp (l p')).div_const u') (((tendsto_kernel X g f (mul_pos p o)).comp (l p)).div_const u) <|
      .of_forall fun n => by
        have (f : Mat ι (Fin a)) := h f g q (n + q) o (by simp)
        simp_all only [Function.comp, sub_div, mul_add]
    field_simp at this; simpa only [mul_comm] using this

theorem len_sup_lat {M B : K.Mod ι} (m : M ≤ ball 0) (b : B ≤ ball 0) (X) : len M (lat X ⊔ B) = len M (sub X ⊔ B) := by
  rw [← len_inf_of_le m (Z := sub X ⊔ B), lat, sup_comm, sup_comm _ B, sup_inf_assoc_of_le _ b]

theorem len_sup_pow {M B : K.Mod ι} {T} (w : M ≲ B) (m : Lies T M) (b : Lies T B) (z : On Tᶜ Z) : len M (sub (Z.pow ι) ⊔ B) = (1 - rk Z) * len M B := by
  have a := len_split ((sub Z).pow ι) (le_sup_right : B ≤ M ⊔ B)
  have c := len_smul_right (lat Z) (M ⊔ B) B
  rw [lat_smul (Q := Z) (Y := M ⊔ B), lat_smul (Q := Z) (Y := B), len_inf_of_le inf_le_right, fibreRank_lat] at c
  rw [c, len_sup, len_sup_of_le le_sup_left] at a
  rw [sup_comm, Lax.map_pow]; linarith

def IsScalar (s ε : ℝ) (Γ Z : K.Sub Unit) : Prop := ∀ θ > 0, |excMod θ Γ Z - (1 - rk Z) * max (1 - s / θ) 0| ≤ (1 - rk Z) * ε

theorem IsScalar.len_le (h : IsScalar s ε Γ Z) (p : 0 < s) (l : s ≤ t) :
    len (lat Γ ⊔ (lat Z ⊔ ball t)) (lat Z ⊔ ball s) + len (lat Z ⊔ ball s) (lat Γ ⊔ (lat Z ⊔ ball t)) ≤ 3 * t * ((1 - rk Z) * ε) := by
  have q := p.trans_le l
  have le : lat Z ⊔ ball t ≤ lat Z ⊔ ball s := by gcongr
  have e {θ} (p : 0 < θ) : len (lat Γ) (lat Z ⊔ ball θ) = θ * excMod θ Γ Z := by rw [len_sup_lat (lat_le_ball _) (ball_le_ball p.le), mul_excMod _ _ p]
  have a := len_sub_len_of_le (le_sup_right : _ ≤ lat Γ ⊔ (lat Z ⊔ ball t)) le
  have b : len (ball s) (sub Z ⊔ ball t) = (1 - rk Z) * (t - s) := by
    simpa [len_ball_ball l] using len_sup_pow (Z := Z) (T := ∅) (ball_within_ball (ι := Unit) s t) (by sites) (by sites) (by simp)
  rw [len_sup, e q, sup_comm _ (ball s), len_sup_of_le (le_sup_left : lat Z ≤ lat Z ⊔ ball t), len_sup_lat (ball_le_ball p.le) (ball_le_ball q.le), b, sup_comm (ball s)] at a
  rw [len_sup_of_le le, e p] at a ⊢
  have x := h s p; have y := (abs_le.1 (h t q)).1
  have n := (abs_nonneg _).trans x
  rw [max_eq_left (by rwa [sub_nonneg, div_le_one q])] at y
  simp [p.ne'] at x
  have d := mul_div_cancel₀ s q.ne'
  linear_combination -a + 2 * s * (abs_le.1 x).2 + t * y + 2 * mul_le_mul_of_nonneg_right l n + (1 - rk Z) * d

variable (κ μ) in
def scalarBlock {L : Lin} (Γ Z : L.Sub Unit) : L.Sub ((κ ⊕ μ) ⊕ κ ⊕ μ) := ((Γ.pow κ).prod ⊥).prod ((Z.pow κ).prod (Z.pow μ))

def scalarMat (f : Mat ι κ) : Mat (ι ⊕ κ ⊕ κ) κ := f.comp .fst + Mat.comp (.fst + .snd) .snd

theorem mul_test_scalarMat (f : Mat ι κ) (X) (A B : K.Sub κ) (p : 0 < t) :
    t * (test t (scalarMat f) (.prod X (A.prod B)) - test t (scalarMat 0) (X.prod (A.prod B))) = len ((lat X).map f) (lat A ⊔ (lat B ⊔ ball t)) := by
  have (f : Mat ι κ) (X : K.Mod ι) (A B : K.Mod κ) : (X.prod (A.prod B)).map (scalarMat f) = X.map f ⊔ (A ⊔ B) := by
    ext; simp [scalarMat, Lin.Sub.mem_sup]
    exact ⟨fun ⟨_, ⟨x, a, b⟩, e⟩ => ⟨_, x, _, a, _, b, e⟩, fun ⟨u, x, v, a, w, b, e⟩ => ⟨Sum.elim u (Sum.elim v w), ⟨x, a, b⟩, e⟩⟩
  rw [mul_sub, mul_test _ _ p, mul_test _ _ p, lat_prod, lat_prod, this, this, len_sup_eq ((lat X).map f) (lat A ⊔ lat B) (ball t),
    show (lat X).map (0 : Mat ι κ) = ⊥ from le_bot_iff.1 (Lin.Sub.map_le_iff.2 (by simp [comap_zero]))]
  simp [sup_assoc]

theorem IsScalar.lenPair (h : IsScalar s ε Γ Z) (p : 0 < s) (l : s ≤ t) {T} (x : On T X) (z : On Tᶜ Z) (f : Mat ι κ) (g : Mat ι μ) :
    |t * (test t (scalarMat (f.pair g)) (X.prod (scalarBlock κ μ Γ Z)) - test t (scalarMat 0) (X.prod (scalarBlock κ μ Γ Z))) - (1 - rk Z) * lenPair X f s g t| ≤
      Nat.card κ * (3 * t * ((1 - rk Z) * ε)) := by
  have q := p.trans_le l
  let N (I : K.Mod Unit) := (I.pow κ).prod ((lat Z ⊔ ball t).pow μ)
  have m := map_le_ball (f.pair g) (lat_le_ball X)
  have w {I} (i : ball t ≤ I) : (lat X).map (f.pair g) ≲ N I := (within_ball m t).trans_le (by rw [← ball_prod, ← ball_pow (ι := κ), ← ball_pow (ι := μ)]; unfold N; gcongr; simp)
  have tri {I J} (i : ball t ≤ I) (k : I ≲ J) : len ((lat X).map (f.pair g)) (N J) ≤ len ((lat X).map (f.pair g)) (N I) + Nat.card κ * len I J := by
    grw [len_triangle _ (N I) (N J) (w i) (k.pow.prod .rfl), len_prod _ _ _ _ k.pow .rfl, len_pow I J]; simp
  have a : len ((lat X).map (f.pair g)) (N (lat Z ⊔ ball s)) = (1 - rk Z) * Mirror.lenPair X f s g t := by
    have w : (lat X).map (f.pair g) ≲ (ball s).prod (ball t) := (within_ball m t).trans_le (by rw [← ball_prod]; gcongr)
    rw [show N _ = lat (Z.pow _) ⊔ (ball s).prod (ball t) by simp [N, Lin.Sub.pow_sum, ← Lin.Sub.prod_sup, Lin.Sub.pow_sup], len_sup_lat m (by rw [← ball_prod]; gcongr),
      len_sup_pow w (by sites) (by sites) z, len_map _ _ _ w]
    congr 2; ext; simp
  have b := tri (I := lat Z ⊔ ball s) (J := lat Γ ⊔ (lat Z ⊔ ball t)) (le_sup_of_le_right (ball_le_ball l)) (by within)
  have c := tri (J := lat Z ⊔ ball s) (I := lat Γ ⊔ (lat Z ⊔ ball t)) (le_sup_of_le_right le_sup_right) (by within)
  grw [scalarBlock, mul_test_scalarMat _ _ _ _ q, ← a, ← h.len_le p l]
  rw [show lat ((Γ.pow κ).prod ⊥) ⊔ (lat ((Z.pow κ).prod (Z.pow μ)) ⊔ ball t) = N (lat Γ ⊔ (lat Z ⊔ ball t)) by
    rw [← ball_prod]; simp only [N, lat_prod, ← Lin.Sub.prod_sup]; simp [Lin.Sub.pow_sup], abs_le]
  have n (I J : K.Mod Unit) := mul_nonneg (Nat.card κ).cast_nonneg (len_nonneg I J)
  constructor <;> linarith [n (lat Z ⊔ ball s) (lat Γ ⊔ (lat Z ⊔ ball t)), n (lat Γ ⊔ (lat Z ⊔ ball t)) (lat Z ⊔ ball s)]

theorem samePairs (p : 0 < u) (p' : 0 < u') {T} (x : On T X) (x' : On T X') (h : ∀ (q : ℚ) (n : ℕ), 0 < (q : ℝ) → ∃ Γ Z Γ' Z', On Tᶜ Z ∧ On Tᶜ Z' ∧ rk Z < 1 ∧ rk Z' = rk Z ∧
    IsScalar (u * q) (1 / (n + 1)) Γ Z ∧ IsScalar (u' * q) (1 / (n + 1)) Γ' Z' ∧
    ∀ a b, SameReducedTests (u' / u) (X.prod (scalarBlock (Fin a) (Fin b) Γ Z)) (X'.prod (scalarBlock (Fin a) (Fin b) Γ' Z'))) : SamePairs u u' X X' := by
  intro κ μ _ _ f₀ g₀ q t o l
  obtain ⟨⟨a, f, e⟩, b, g, e'⟩ := And.intro (exists_fin f₀) (exists_fin g₀)
  simp only [lenPair, e, e']
  refine dist_le_zero.1 (ge_of_tendsto' (mul_zero (6 * a * t) ▸ tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _) fun n => ?_)
  obtain ⟨Γ, Z, Γ', Z', z, z', r, e, s, s', h⟩ := h q n o
  have k := s.lenPair (t := u * t) (by positivity) (by gcongr) x z f g
  have k' := s'.lenPair (t := u' * t) (by positivity) (by gcongr) x' z' f g
  have same (M : Mat _ (Fin a ⊕ Fin b)) := (h a b).test_eq M (mul_pos p (o.trans_le l))
  rw [← mul_assoc, div_mul_cancel₀ _ p.ne'] at same
  rw [same, same, e] at k'
  have key {u d L ε} (p : 0 < u) (k : |u * t * d - (1 - rk Z) * L| ≤ Nat.card (Fin a) * (3 * (u * t) * ((1 - rk Z) * ε))) : dist (t * d / (1 - rk Z)) (L / u) ≤ 3 * a * t * ε := by
    have r := sub_pos.2 r
    rw [Real.dist_eq, div_sub_div _ _ r.ne' p.ne', abs_div, abs_of_pos (mul_pos r p), div_le_iff₀ (mul_pos r p)]
    rw [Nat.card_fin] at k; convert k using 1 <;> ring_nf
  exact (dist_triangle_left ..).trans ((add_le_add (key p' k') (key p k)).trans_eq (by ring))

end RankTwoForms.Points.Mirror
