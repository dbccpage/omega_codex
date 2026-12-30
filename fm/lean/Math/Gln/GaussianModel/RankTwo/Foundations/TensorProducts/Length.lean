import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Multiplication
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.SignedVolume

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {T : Set Site}
  {I I' J J' : K.Mod Unit} {M Y Z : K.Mod ι} {G H : K.Mod κ} {X B : K.Sub ι} {A A' : K.Sub Unit} {s t : ℝ}

theorem red_tens {X' : K.Sub κ} (h : Indep X X' := by sites) : red (X.tens X') = (red X).tens (red X') :=
  red.toSpec.eq_of_le ((red.inf_le _ _).trans (by simp [tens])) (by rw [rk_tens h, rk_tens (by sites), red.rk_eq, red.rk_eq])

theorem tens_le_lead_product (s t : ℝ) (h : Apart G Y := by sites) : (lead s G).tens (lead t Y) ≤ lead (s + t) (G ⊡ Y) := by
  obtain ⟨X, a, l, e⟩ := Apart.exists_lat_le (Y := twist (-s) G) (Z := Y) (by sites)
  obtain ⟨X', a', l', e'⟩ := Apart.exists_lat_le (Y := twist (-t) Y) (Z := lat X) (by sites)
  rw [lead, lead, ← e, ← e', ← red_tens]
  exact red_le_fib (by rw [← lat_product_lat]; simpa using product_mono l l')

theorem lead_product (l : G ≤ ball s) (l' : Y ≤ ball t) (h : Apart G Y := by sites) : lead (s + t) (G ⊡ Y) = (lead s G).tens (lead t Y) :=
  (le_inf (by grw [product_mono_right l']; simp) (by grw [product_mono_left l]; simp)).antisymm (tens_le_lead_product s t)

theorem fib_product (l : G ≤ ball 0) (l' : Y ≤ ball 0) (h : Apart G Y := by sites) : fib (G ⊡ Y) = (fib G).tens (fib Y) := by
  simpa using lead_product l l'

theorem lead_lat_product (t : ℝ) (h : Apart (sub X) G := by sites) : lead t (lat X ⊡ G) = (red X).tens (lead t G) :=
  le_antisymm (by rw [lat_product]; simpa [tens] using lead_inf_le t ((sub X).left κ) (G.right ι)) (by simpa using tens_le_lead_product (G := lat X) (Y := G) 0 t)

theorem inf_le_lead_smul (s t : ℝ) (h : Apart I Y := by sites) : lead t Y ⊓ (lead s I).pow ι ≤ lead (s + t) (I • Y) := by
  simpa only [smul_eq_product, lead_reindex, ← reindex_unit_tens, reindex_le_reindex] using tens_le_lead_product s t h
theorem lead_smul (l : I ≤ ball s) (l' : Y ≤ ball t) (h : Apart I Y := by sites) : lead (s + t) (I • Y) = lead t Y ⊓ (lead s I).pow ι := by
  rw [smul_eq_product, lead_reindex, lead_product l l', reindex_unit_tens]
theorem fib_smul (l : I ≤ ball 0) (l' : Y ≤ ball 0) (h : Apart I Y := by sites) : fib (I • Y) = fib Y ⊓ (fib I).pow ι := by simpa using lead_smul l l'
theorem lead_lat_smul (t : ℝ) (h : Apart (sub A) Y := by sites) : lead t (lat A • Y) = lead t Y ⊓ (red A).pow ι := by
  rw [smul_eq_product, lead_reindex, lead_lat_product t, reindex_unit_tens]
theorem lead_smul_lat (t : ℝ) (h : Apart I (sub X) := by sites) : lead t (I • lat X) = red X ⊓ (lead t I).pow ι := by
  rw [smul_eq_product', lead_reindex, lead_lat_product t, tens_unit]

theorem inf_le_lead_mul (s t : ℝ) (h : Apart I J := by sites) : lead s I ⊓ lead t J ≤ lead (s + t) (I * J) := by
  simpa [inf_comm] using inf_le_lead_smul s t h
theorem lead_mul (l : I ≤ ball s) (l' : J ≤ ball t) (h : Apart I J := by sites) : lead (s + t) (I * J) = lead s I ⊓ lead t J := by
  simpa [inf_comm] using lead_smul l l' h
theorem fib_mul (l : I ≤ ball 0) (l' : J ≤ ball 0) (h : Apart I J := by sites) : fib (I * J) = fib I ⊓ fib J := by simpa using lead_mul l l'

scoped macro:max "frk" : term => `(freeRk)

theorem eq_len (Y : K.Mod ι) : frk Y = len Y (twist 1 Y) := by rw [len_twist_eq_freeRk Y zero_le_one, one_mul]

alias fibreRank_nonneg := freeRk_nonneg
alias fibreRank_sub := freeRk_sub
alias fibreRank_twist := freeRk_twist
alias fibreRank_move := freeRk_move
alias fibreRank_eq₂ := freeRk_eq
alias fibreRank_lat := freeRk_lat
alias fibreRank_ball := freeRk_ball
alias fibreRank_le := freeRk_le
alias len_twist_eq_fibreRank := len_twist_eq_freeRk
alias fibreRank_sup_sub := freeRk_sup_sub

@[simp] theorem fibreRank_bot : frk (⊥ : K.Mod ι) = 0 := by simp [eq_len]
@[simp] theorem fibreRank_reindex (e : ι ≃ κ) (Y : K.Mod ι) : frk (Y.reindex e) = frk Y := by simp [freeRk]

theorem frk_eq_zero_iff : frk Y = 0 ↔ ∃ X, Y = sub X :=
  ⟨fun h => ⟨core Y, (sub_core_le Y).antisymm' (span_le_iff.1 (eq_of_le_of_rk_le (core_le_span Y) (sub_eq_zero.1 h).le).ge)⟩, by rintro ⟨X, rfl⟩; simp⟩

theorem fibreRank_sup_add_inf (Y : K.Mod ι) (X : K.Sub ι) : frk (Y ⊔ sub X) + frk (Y ⊓ sub X) = frk Y := by simp [freeRk_sup_add_inf]

@[simp] theorem lat_sup_sub (X B : K.Sub ι) : frk (lat X ⊔ sub B) = exc X B := by rw [fibreRank_sup_sub _ _, span_lat]

theorem len_map_of_ker_le (f : Mat ι μ) (k : sub (span M) ⊓ Lin.Sub.ker f ≤ M) (w : Y ≲ M := by within) : len (Y.map f) (M.map f) = len Y M := by
  rw [len_map_map f Y M, ← len_inf_of_le (span_le_iff.1 w.span_le), sup_inf_assoc_of_le _ (le_sub_span M), inf_comm, sup_of_le_left k]

structure PreservesProductLengths (T : Set Site) (R : K.Sub (ι ⊕ ι)) (M : K.Mod ι) : Prop where
  on : On Tᶜ R
  image : (sub R).relImage (ball 0) = M
  preimage : (sub R).relPreimage M = lat (R.map .fst)
  len_sup {κ : Type} [Finite κ] {G G' H : K.Mod κ} {Y Z : K.Mod ι} : G ≲ H → G' ≲ H → Y ≲ M → Z ≲ M → Lies T (H.prod (G.prod G')) → Lies Tᶜ (Y.prod Z) →
    len (G ⊡ Y ⊔ G' ⊡ Z) (H ⊡ M) = len (G ⊡ (sub R).relPreimage Y ⊔ G' ⊡ (sub R).relPreimage Z) (H ⊡ ball 0)

theorem exists_preservesProductLengths (M : K.Mod ι) (c : T.Countable) (m : Lies Tᶜ M := by sites) : ∃ R, PreservesProductLengths T R M := by
  obtain ⟨R, o, e, i⟩ : ∃ R : K.Sub (ι ⊕ ι), On Tᶜ R ∧ (sub R).relImage (ball 0) = M ∧ (sub R).relPreimage M ≤ ball 0 := by
    obtain ⟨R, e, i⟩ : ∃ R : K.Sub (ι ⊕ ι), (sub R).relImage (ball 0) = M ∧ (sub R).relPreimage M ≤ ball 0 := by
      obtain ⟨R, rfl⟩ := exists_image M
      obtain ⟨C, s, d⟩ := exists_integral_compl (le_top (a := R.comap .inl))
      have k {y} (h : y ∈ (sub R).relImage (ball 0)) : ∃ x ∈ lat C, (sub R).Rel x y := by
        obtain ⟨x, b, r⟩ := mem_relImage.1 h
        rw [← lat_top, ← s, lat_sup (red_sup_of_disjoint d)] at b
        obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.1 b
        exact ⟨v, hv, by simpa using r.sub (mem_comap_inl.1 ((Hom.map_comap ..).le hu.1))⟩
      refine ⟨R ⊓ C.comap .fst, le_antisymm (by gcongr; simp) fun y h => ?_, fun x h => ?_⟩
      · obtain ⟨x, b, r⟩ := k h
        exact mem_relImage.2 ⟨x, b.2, by simpa using ⟨r, b.1⟩⟩
      · simp only [mem_relPreimage, Hom.map_inf, Hom.map_comap, rel_inf, rel_comap_fst] at h
        obtain ⟨y, h, r, n⟩ := h
        obtain ⟨x', b, r'⟩ := k h
        have : x - x' ∈ sub (R.comap .inl ⊓ C) := by
          rw [Hom.map_inf, Hom.map_comap]; exact ⟨mem_comap_inl.2 (by simpa using r.sub r'), sub_mem (S := K.Mod ι) n b.1⟩
        obtain rfl : x = x' := by simpa [(disjoint_of_red d).eq_bot, sub_eq_zero] using this
        exact b.2
    obtain ⟨S, l, s, m⟩ := Lies.exists_countable m
    obtain ⟨U, u, d, o⟩ := exists_on_union S R
    obtain ⟨g, f, d⟩ := exists_copy s u c d
    have e' := Lies.fixed m f
    exact ⟨perm g R, by sites [On.copy o f], by simpa [e'] using congrArg (move g ·) e, by simpa [e'] using (move g).mono i⟩
  have p : (sub R).relPreimage M = lat (R.map .fst) := by
    refine le_antisymm (le_inf (by rw [Hom.map_map]; exact map_mono _ inf_le_right) i) fun x h => ?_
    obtain ⟨y, r⟩ := mem_map_fst.1 ((Hom.map_map ..).le h.1)
    exact mem_relPreimage.2 ⟨y, e.le (mem_relImage.2 ⟨x, h.2, r⟩), r⟩
  refine ⟨R, o, e, p, fun {κ} _ G G' H Y Z v v' w w' g y => ?_⟩
  have key (f : Mat (ι ⊕ ι) ι) (k : sub R ⊓ Lin.Sub.ker f ≤ M.comap .snd) :
      len (G ⊡ (Y.comap .snd ⊓ sub R).map f ⊔ G' ⊡ (Z.comap .snd ⊓ sub R).map f) (H ⊡ (M.comap .snd ⊓ sub R).map f) =
      len (G ⊡ (Y.comap .snd ⊓ sub R) ⊔ G' ⊡ (Z.comap .snd ⊓ sub R)) (H ⊡ (M.comap .snd ⊓ sub R)) := by
    rw [product_map f, product_map f, product_map f, ← Lin.Sub.map_sup]
    refine len_map_of_ker_le _ ?_ (.sup (v.product (by within)) (v'.product (by within)))
    grw [span_product, ← product_sub, ← product_inf_ker f]
    exact product_mono_right (by grw [inf_le_right (b := sub R), span_sub]; exact le_inf k inf_le_left)
  have u (Z) (w : Z ≲ M) : (Z.comap .snd ⊓ sub R).map .snd = Z := by
    rw [inf_comm, Lin.Sub.map_inf_comap, inf_eq_right, ← Hom.map_map, ← span_le_iff]; simpa [← e, relImage_top] using w.span_le
  have a := key .snd fun x h => by simp_all
  have b := key .fst fun x h => e.le (mem_relImage.2 ⟨Mat.fst.app x, (bot_le : ⊥ ≤ (ball 0 : K.Mod ι)) h.2, by simpa using mem_iff_rel.1 h.1⟩)
  have k {G Y} (v : G ≲ H) : G ⊡ (sub R).relPreimage Y ≤ H ⊡ sub (R.map .fst) := by
    rw [product_sub, ← span_le_iff, span_product]
    exact tens_mono v.span_le (by rw [span_le_iff, Hom.map_map]; exact map_mono _ inf_le_right)
  rw [u Y w, u Z w', u M .rfl] at a
  rw [a, ← b, ← relPreimage, ← relPreimage, ← relPreimage, p, lat, inf_comm, product_inf, len_inf_of_le (sup_le (k v) (k v'))]

protected theorem PreservesProductLengths.len {R} (r : PreservesProductLengths T R M) (v : G ≲ H) (w : Y ≲ M) (g : Lies T G) (h : Lies T H) (y : Lies Tᶜ Y) :
    len (G ⊡ Y) (H ⊡ M) = len (G ⊡ (sub R).relPreimage Y) (H ⊡ ball 0) := by simpa only [sup_idem] using r.len_sup v v w w (by sites) (by sites)

theorem len_product_comm (w : G ⊡ Y ≲ H ⊡ Z) : len (Y ⊡ G) (Z ⊡ H) = len (G ⊡ Y) (H ⊡ Z) := by
  rw [product_comm Y, product_comm Z, len_reindex _ _ _ w]

theorem PreservesProductLengths.len_twist {R} (r : PreservesProductLengths T R M) (t : ℝ) (w : Y ≲ M) (y : Lies Tᶜ Y := by sites) :
    len Y (twist t M) = len ((sub R).relPreimage Y) (ball t) := by
  have := r.len (ball_within_ball (ι := Unit) 0 t) w (by simp) (by simp) y
  simp only [ball_product, twist_zero] at this
  rw [len_right _ _, len_right _ _ (by within [r.preimage])] at this
  simpa using this

theorem len_product_right (G : K.Mod κ) (Y Z : K.Mod ι) (w : Y ≲ Z := by within) (h : Apart G Y := by sites) (h' : Apart G Z := by sites) :
    len (G ⊡ Y) (G ⊡ Z) = frk G * len Y Z := by
  obtain ⟨S, g, y⟩ := h
  obtain ⟨S', g', z⟩ := h'
  obtain ⟨T, l, c, g⟩ := Lies.exists_countable (Lies.inter g g')
  obtain ⟨R, r⟩ := exists_preservesProductLengths Z c
  have e := r.len_twist 0 w
  rw [twist_zero] at e
  rw [r.len .rfl w g g (by sites), e]
  have w : (sub R).relPreimage Y ≲ ball 0 := by within [r.preimage]
  obtain ⟨U, l', c', y⟩ := Lies.exists_countable (S := Tᶜ) (X := (sub R).relPreimage Y) (by sites [r.on])
  generalize (sub R).relPreimage Y = Y at w y
  obtain ⟨P, p⟩ := exists_preservesProductLengths G c'
  have := p.on
  rw [← len_product_comm (.product .rfl w), p.len w .rfl y (by simp) (by sites), eq_len, p.len_twist 1 .rfl, p.preimage, len_lat_ball _ zero_le_one,
    len_product_comm (.product (by within) w)]
  obtain ⟨s, b⟩ := within_ball_iff.1 w
  have b : Y ≤ ball (min s 0) := b.trans (by gcongr; simp)
  simp only [ball_product, twist_zero, ball_right]
  rw [len_ball_eq_integral b (by simp), len_ball_eq_integral (s := min s 0) (by simpa using product_mono (lat_le_ball (P.map .fst)) b) (by simp),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [lead_lat_product u, rk_tens (by sites), red.rk_eq, one_mul]

theorem len_product_left (G H : K.Mod κ) (Y : K.Mod ι) (w : G ≲ H := by within) (h : Apart G Y := by sites) (h' : Apart H Y := by sites) :
    len (G ⊡ Y) (H ⊡ Y) = len G H * frk Y := by rw [len_product_comm (.product .rfl w), len_product_right Y G H, mul_comm]

theorem fibreRank_product (G : K.Mod κ) (Y : K.Mod ι) (h : Apart G Y := by sites) : frk (G ⊡ Y) = frk G * frk Y := by
  rw [eq_len, ← product_twist, len_product_right _ _ _, eq_len Y]

theorem len_smul_right (I : K.Mod Unit) (Y Z : K.Mod ι) (w : Y ≲ Z := by within) (h : Apart I Y := by sites) (h' : Apart I Z := by sites) :
    len (I • Y) (I • Z) = frk I * len Y Z := by
  rw [smul_eq_product, smul_eq_product, len_reindex _ _ _ (.product .rfl w), len_product_right I Y Z]

theorem len_smul_left (I J : K.Mod Unit) (Y : K.Mod ι) (w : I ≲ J := by within) (h : Apart I Y := by sites) (h' : Apart J Y := by sites) :
    len (I • Y) (J • Y) = len I J * frk Y := by
  rw [smul_eq_product, smul_eq_product, len_reindex _ _ _ (.product w .rfl), len_product_left I J Y]

theorem fibreRank_smul (I : K.Mod Unit) (Y : K.Mod ι) (h : Apart I Y := by sites) : frk (I • Y) = frk I * frk Y := by
  rw [smul_eq_product, fibreRank_reindex, fibreRank_product I Y]

theorem len_smul_smul (l : J ≤ I) (l' : Z ≤ Y) (w : I ≲ J := by within) (w' : Y ≲ Z := by within) (h : Apart (I.prod J) (Y.prod Z) := by sites) :
    len (I • Y) (J • Z) = len I J * frk Y + frk J * len Y Z := by
  rw [← len_add (smul_le_right l') (smul_le_left l) (w.smul w'), len_smul_left I J Y, len_smul_right J Y Z]

theorem len_smul_smul_le (I J : K.Mod Unit) (Y Z : K.Mod ι) (w : I ≲ J := by within) (w' : Y ≲ Z := by within)
    (h : Apart (I.prod J) (Y.prod Z) := by sites) : len (I • Y) (J • Z) ≤ len I J * frk Y + frk J * len Y Z := by
  grw [len_triangle _ (J • Y) _ (w.smul .rfl) (.smul .rfl w'), len_smul_left I J Y, len_smul_right J Y Z]

theorem len_mul_right (I J J' : K.Mod Unit) (w : J ≲ J' := by within) (h : Apart I J := by sites) (h' : Apart I J' := by sites) :
    len (I * J) (I * J') = frk I * len J J' := len_smul_right I J J'
theorem len_mul_left (I I' J : K.Mod Unit) (w : I ≲ I' := by within) (h : Apart I J := by sites) (h' : Apart I' J := by sites) :
    len (I * J) (I' * J) = len I I' * frk J := len_smul_left I I' J
theorem fibreRank_mul (I J : K.Mod Unit) (h : Apart I J := by sites) : frk (I * J) = frk I * frk J := fibreRank_smul I J
theorem len_mul_mul (l : I' ≤ I) (l' : J' ≤ J) (w : I ≲ I' := by within) (w' : J ≲ J' := by within) (h : Apart (I.prod I') (J.prod J') := by sites) :
    len (I * J) (I' * J') = len I I' * frk J + frk I' * len J J' := len_smul_smul l l'
theorem len_mul_mul_le (I I' J J' : K.Mod Unit) (w : I ≲ I' := by within) (w' : J ≲ J' := by within) (h : Apart (I.prod I') (J.prod J') := by sites) :
    len (I * J) (I' * J') ≤ len I I' * frk J + frk I' * len J J' := len_smul_smul_le I I' J J'

theorem sup_sub_smul_sup_sub (h : Apart (I.prod (sub A)) (Y.prod (sub B)) := by sites) :
    (I ⊔ sub A) • (Y ⊔ sub B) = (I • Y ⊔ sub (B ⊔ A.pow ι)) ⊓ sub ((span Y ⊔ B) ⊓ (span I ⊔ A).pow ι) := by
  rw [sup_inf_assoc_of_le _ (by rw [← span_le_iff, span_smul]; gcongr <;> simp), ← Hom.map_inf, ← inf_assoc, sup_inf_assoc_of_le _ le_sup_right,
    sup_comm B, sup_inf_assoc_of_le _ (inf_le_of_left_le (pow_mono le_sup_right)), sup_smul_eq, smul_sup_eq, sub_smul_eq, smul_sub_eq, sup_assoc,
    ← Hom.map_sup, inf_pow_sup (by sites) (by sites), Hom.map_sup span, span_sub]
  congr 2
  have : B ⊓ A.pow ι ≤ A.pow ι ⊓ (span Y ⊔ B) := by order
  order

theorem sup_sub_mul_sup_sub (h : Apart (I.prod (sub A)) (J.prod (sub A')) := by sites) :
    (I ⊔ sub A) * (J ⊔ sub A') = (I * J ⊔ sub (A ⊔ A')) ⊓ sub ((span I ⊔ A) ⊓ (span J ⊔ A')) := by
  rw [mul_eq_smul, sup_sub_smul_sup_sub, pow_unit, pow_unit, sup_comm A', inf_comm (span J ⊔ _)]; rfl

theorem product_le_product_iff (n : frk G ≠ 0) (h : Apart G Y := by sites) (h' : Apart G Z := by sites) : G ⊡ Y ≤ G ⊡ Z ↔ Y ≤ Z := by
  refine ⟨fun l => ?_, fun l => product_mono_right l⟩
  have key (Y' Z') (y : Y' ≤ Y) (z : Z ≤ Z') (w : Y' ≲ Z') (_ : Apart G Y') (_ : Apart G Z') : Y' ≤ Z' := by
    have := len_product_right G Y' Z'
    rw [len_of_le ((product_mono_right y).trans (l.trans (product_mono_right z)))] at this
    exact (len_eq_zero w).1 (by simpa [n] using this)
  refine nakayama' (key _ _ le_rfl le_sup_left (by within) h (by sites)) one_pos fun C c => ?_
  have s : span Y ≤ span Z :=
    (tens_le_iff_right (X := span G) (by sites) (by sites) fun e => n (by simp [span_eq_bot.1 e])).1 (by simpa using span.mono l)
  wlog a : Apart (sub C) G generalizing C
  · obtain ⟨g, e, a⟩ := (apart_prod_right.2 ⟨h, h'⟩).symm.exists_move (sub C)
    have y : move g Y = Y := by simpa using congrArg (Lin.Sub.map .fst) e
    have z : move g Z = Z := by simpa using congrArg (Lin.Sub.map .snd) e
    rw [← move_le_move_iff (g := g), move_sub] at c ⊢
    exact (this _ (c.trans y.le) (move_sub g C ▸ a)).trans z.ge
  have := key (twist (-1) (sub C ⊓ Z)) Z (by simp [inf_le_of_left_le c]) le_rfl (by within) (by sites) h'
  obtain ⟨X, e⟩ := (frk_eq_zero_iff (Y := sub C ⊓ Z)).1 ((eq_len _).trans (len_of_le (le_twist_iff.2 (le_inf (by simp) this))))
  obtain rfl : C = X := by simpa [show C ≤ span Z from le_trans (by simpa using span.mono c) s] using congrArg (span ·) e
  exact inf_eq_left.1 e

theorem smul_le_smul_iff_of_fibreRank (n : frk I ≠ 0) (h : Apart I Y := by sites) (h' : Apart I Z := by sites) : I • Y ≤ I • Z ↔ Y ≤ Z := by
  rw [smul_eq_product, smul_eq_product, reindex_le_reindex, product_le_product_iff n]

theorem smul_le_smul_iff_of_fibreRank' (n : frk Y ≠ 0) (h : Apart I Y := by sites) (h' : Apart J Y := by sites) : I • Y ≤ J • Y ↔ I ≤ J := by
  rw [smul_eq_product', smul_eq_product', reindex_le_reindex, product_le_product_iff n]

end RankTwoForms.ValuedField
