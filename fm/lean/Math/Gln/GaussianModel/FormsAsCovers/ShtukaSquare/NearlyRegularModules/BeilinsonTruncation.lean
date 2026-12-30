import Gln.GaussianModel.Ramanujan.Descent.CutContinuity

noncomputable section
namespace FormsAsCovers.Blur.Letters
open CategoryTheory Limits Real Set MeasureTheory RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes RamanujanBound.Axes.Large RamanujanBound.Lines RamanujanBound.Descent ZeroObject
open scoped ENNReal

section
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] {A B C A' B' C' : D}

open Pretriangulated in
theorem isExt_biprod : IsExt A B C → IsExt A' B' C' → IsExt (A ⊞ A') (B ⊞ B') (C ⊞ C') := by
  rintro ⟨f, g, h, t⟩ ⟨f', g', h', t'⟩
  let T (j : Bool) : Triangle D := j.rec (.mk f g h) (.mk f' g' h')
  have e (X : Bool → D) : ∏ᶜ X ≅ X false ⊞ X true :=
    ⟨biprod.lift (Pi.π ..) (Pi.π ..), Pi.lift fun j => j.rec biprod.fst biprod.snd, by ext (_ | _) <;> simp, by apply biprod.hom_ext <;> simp⟩
  exact (isTri_of_mem (productTriangle_distinguished T fun j => j.rec t t')).isExt.of_iso (e _) (e _) (e _)

theorem nonempty_iso {P Q : D → Prop} (perp : ∀ {A V}, P A → Q V → Perp A V) (shift : ∀ {V}, Q V → Q (V⟦(-1 : ℤ)⟧)) (t : IsExt A B C)
    (t' : IsExt A' B C') (a : P A) (c : Q C) (a' : P A') (c' : Q C') : Nonempty (A ≅ A') := by
  obtain ⟨f, _, t⟩ := t
  obtain ⟨f', _, t'⟩ := t'
  obtain ⟨u, e⟩ := t'.lift f (perp a c' _)
  obtain ⟨v, e'⟩ := t.lift f' (perp a' c _)
  exact ⟨u, v, t.cancel_left (perp a (shift c)) (by simp [e, e']), t'.cancel_left (perp a' (shift c')) (by simp [e, e'])⟩

variable [IsTriangulated D] (σ : Stability D)

def high (E : D) : ℝ := ∫ θ in Ioi (π / 2 + 1 / 10), σ.rk θ E

theorem high_nonneg (A : D) : 0 ≤ high σ A := integral_nonneg fun _ => σ.rk_nonneg ..

theorem high_iso (e : A ≅ B) : high σ A = high σ B := by simp only [high, σ.rk_iso e]

theorem high_le_mass (A : D) : high σ A ≤ 2 * σ.mass A :=
  (setIntegral_le_integral (σ.integrable_rk A) (.of_forall fun _ => σ.rk_nonneg ..)).trans (σ.integral_rk A).le

theorem high_biprod (A B : D) : high σ (A ⊞ B) = high σ A + high σ B := by
  simp only [high, σ.rk_biprod]; exact integral_add (σ.integrable_rk A).integrableOn (σ.integrable_rk B).integrableOn

theorem high_le (t : IsExt A B C) : high σ B ≤ high σ A + high σ C := high_biprod σ A C ▸
  integral_mono (σ.integrable_rk _).integrableOn (σ.integrable_rk _).integrableOn fun θ => (σ.rk_le₂ t θ).trans (σ.rk_biprod ..).ge

theorem abs_high_sub_le (t : IsExt A B C) : |high σ A - high σ B| ≤ 2 * σ.mass C := abs_le.2
  ⟨by linarith [high_le σ t, high_le_mass σ C], by linarith [high_le σ t.inv, high_le_mass σ (C⟦(-1 : ℤ)⟧), σ.isNorm.shift C (-1)]⟩

theorem high_eq_zero (h : σ.below (1 / 10) A) : high σ A = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun _ l => σ.rk_of_below h (by linarith [mem_Ioi.1 l])

theorem mass_hi_le_high (A : D) : (1 - cos (1 / 10)) * σ.mass (σ.hi (1 / 5) A) ≤ high σ A := by
  have := two_le_pi
  refine le_trans (le_of_eq ?_) ((σ.le_setIntegral_rk (E := σ.hi (1 / 5) A) (a := -(π / 2)) (b := 1 / 10 - π / 2) le_rfl (by linarith) (by linarith)
    ((σ.ae_of_above (σ.above_hi ..)).mono fun t l θ m => mem_Ioi.2 (by linarith [m.1]))).trans
    (integral_mono (σ.integrable_rk _).integrableOn (σ.integrable_rk _).integrableOn fun θ => σ.rk_hi_le ..))
  rw [sin_sub_pi_div_two, sin_neg, sin_pi_div_two]; ring

def κ : ℝ := 1 + 2 / (1 - cos (1 / 10)) ^ 2

theorem one_le_κ : 1 ≤ κ := le_add_of_nonneg_right (by positivity)

theorem mass_le_high (t : IsExt A B C) (a : σ.below (31 / 10) A) (c : σ.above (3 / 10) C) : σ.mass C ≤ κ * high σ B := by
  have := pi_gt_three
  have p : 0 < 1 - cos (1 / 10) := sub_pos.2 ((cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by simp)).trans_eq cos_zero)
  have l := σ.mass_hi_ext t.rot (w := 1 / 10) (a := 1 / 5) (b := 3 / 10) ⟨by simp, by linarith⟩
  rw [σ.mass_iso c.hiIso, σ.mass_hi_eq_zero.2 (a.shift (θ := 1 / 5) 1)] at l
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (high_nonneg σ B))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [mass_hi_le_high σ B]

end

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {s : Scale r} {X Y Z : 𝔸.Large R} {L L' : (lines r).Mod R} {η : ℝ}

variable (s X) in
def IsTrunc (L : (lines r).Mod R) : Prop := ∃ V, IsExt L.obj ((𝔸.U R).obj X) V ∧ BoxCohomologyVanishesAbove s.far 0 L.obj ∧ BoxCohomologyVanishesBelow s.far 1 V

variable (s X) in
def trunc : (lines r).Mod R := @Classical.epsilon _ ⟨0⟩ (IsTrunc s X)

variable (s X) in
def irreg : ℝ := high (s.lines R) (trunc s X)

theorem isTrunc (t : Descent.Tame s X) : IsTrunc s X (trunc s X) :=
  have ⟨L, V, _, _, t, le, ge, _⟩ := exists_sections s t.neg t.fin
  Classical.epsilon_spec (p := IsTrunc s X) ⟨L, V, t.isExt, le, ge⟩

def IsTrunc.iso (h : IsTrunc s X L) : trunc s X ≅ L := ObjectProperty.isoMk _ <| Nonempty.some <| by
  obtain ⟨_, t, a, c⟩ := Classical.epsilon_spec (p := IsTrunc s X) ⟨L, h⟩
  obtain ⟨_, t', a', c'⟩ := h
  exact nonempty_iso (P := BoxCohomologyVanishesAbove s.far 0) (Q := BoxCohomologyVanishesBelow s.far 1) (fun a c => a.perp c one_pos)
    (fun c a m n l => (cohomologyLength_shift₂ ..).trans (c a m _ (by omega))) t t' a c a' c'

theorem trunc_biprod (x : Descent.Tame s X) (y : Descent.Tame s Y) (e : Z ≅ X ⊞ Y) : Nonempty (trunc s Z ≅ trunc s X ⊞ trunc s Y) := by
  obtain ⟨V, t, a, c⟩ := isTrunc x
  obtain ⟨V', t', a', c'⟩ := isTrunc y
  have := preservesBinaryBiproducts_of_preservesBiproducts (𝔸.U R)
  have := preservesBinaryBiproducts_of_preservesBiproducts (isFin ((lines r).Large R)).ι
  have i : (trunc s X ⊞ trunc s Y).obj ≅ (trunc s X).obj ⊞ (trunc s Y).obj := (isFin _).ι.mapBiprod _ _
  refine ⟨IsTrunc.iso ⟨V ⊞ V', (isExt_biprod t t').of_iso i.symm ((𝔸.U R).mapIso e ≪≫ (𝔸.U R).mapBiprod ..).symm (.refl _),
    fun b m n l => ?_, fun b m n l => ?_⟩⟩
  · rw [cohomologyLength_congr₂ i, cohomologyLength_biprod₂, a b m n l, a' b m n l, add_zero]
  · rw [cohomologyLength_biprod₂, c b m n l, c' b m n l, add_zero]

theorem irreg_biprod (x : Descent.Tame s X) (y : Descent.Tame s Y) (e : Z ≅ X ⊞ Y) : irreg s Z = irreg s X + irreg s Y :=
  (high_iso _ (trunc_biprod x y e).some).trans (high_biprod ..)

theorem irreg_eq_zero {E : 𝔸.Mod R} (h : E.obj.hsum s (Ioi 0) = 0) : irreg s E.obj = 0 :=
  (high_iso _ (IsTrunc.iso (L := (FinPart.map (𝔸.U R)).obj E) ⟨0, .id_zero _ (isZero_zero _), fun _ m _ => cohomologyLength_underlying_eq_zero s h (.inr rfl) m,
    fun _ _ _ _ => Large.isZero_iff.1 (isZero_zero _) ..⟩)).trans (high_eq_zero _ ((below_U s h).mono (by linarith [s.le])))

theorem isExt_trunc (x : Descent.Tame s X) (y : Descent.Tame s Y) (z : Descent.Tame s Z) {f : X ⟶ Y} {g : Y ⟶ Z} (t : IsTri f g)
    (onto : ∀ n ∈ Icc s.b₀ s.b₁, hrank g (n • 𝔸.h) 0 = Z.hl (n • 𝔸.h) 0) : IsExt (trunc s X) (trunc s Y) (trunc s Z) := by
  obtain ⟨V, ⟨i, _, ti⟩, le, ge⟩ := isTrunc x
  obtain ⟨V', ⟨i', q, ti'⟩, le', ge'⟩ := isTrunc y
  obtain ⟨u, e⟩ := exists_lift i ti' le ge' ((𝔸.U R).map f)
  obtain ⟨K, k, tk⟩ := IsTri.cone (ObjectProperty.homMk u : trunc s X ⟶ trunc s Y)
  have tu : IsTri u k.hom := FinPart.isTri_iff.1 tk
  obtain ⟨c, w, ext⟩ := nine tu (t.map (𝔸.U R)) e
  have low : BoxCohomologyVanishesAbove s.far 0 K.obj := fun a m n l => by simpa [le' a m n l, le a m (n + 1) (by omega)] using cohomologyLength_le_add tu.isExt.rot a n
  refine tk.isExt.iso₃ (IsTrunc.iso ⟨_, ext_cone c, low, fun a m n l => ?_⟩).symm
  obtain l | rfl : n < 0 ∨ n = 0 := by omega
  · simpa [ge' a m n (by omega), ge a m (n + 1) (by omega)] using cohomologyLength_le_add (ext.of_iso ti.coneIso ti'.coneIso (.refl _)).rot a n
  obtain ⟨δ, tδ⟩ := t.rot
  have zero : hrank ((𝔸.U R).map δ) a 0 = 0 := nonpos_iff_eq_zero.1 <| (hrank_U_le s δ (.inr rfl) m 0).trans <| by
    rw [Finset.sum_eq_zero fun n m => ?_, mul_zero]
    have fin := ENNReal.sum_ne_top.1 z.fin n m
    rw [tsum_singleton] at fin
    exact (ENNReal.add_right_inj fin).1 (by rw [add_zero]; nth_rw 1 [← onto n (Finset.mem_Icc.1 m)]; exact (cohomologyLength_eq_hrank_add tδ ..).symm)
  obtain ⟨d, td⟩ := (tri_cone c).rot
  refine nonpos_iff_eq_zero.1 ?_
  grw [cohomologyLength_eq_hrank_add td, hrank_le_tgt d, hrank_le_comp_add' (tδ.map (𝔸.U R)) (toCone c), hrank_le_comp_add' ti' (_ ≫ toCone c), hrank_le_tgt q]
  rw [← reassoc_of% w, (tri_cone c).zero]
  simp [zero, ge' a m 0 one_pos, low a m 1 one_pos]

theorem norm_cone_le (x : Descent.Tame s X) (y : Descent.Tame s Y) {f : X ⟶ Y} (pos : 0 ≤ η) (near : Descent.Near s f η) {V V'}
    {i : L.obj ⟶ (𝔸.U R).obj X} {q : _ ⟶ V} {i' : L'.obj ⟶ (𝔸.U R).obj Y} {q' : _ ⟶ V'} (t : IsTri i q) (t' : IsTri i' q') (le : BoxCohomologyVanishesAbove s.far 0 L.obj)
    (le' : BoxCohomologyVanishesAbove s.far 0 L'.obj) (ge : BoxCohomologyVanishesBelow s.far 1 V) (ge' : BoxCohomologyVanishesBelow s.far 1 V') {u : L ⟶ L'} (e : u.hom ≫ i' = i ≫ (𝔸.U R).map f) :
    ‖cone u‖ ≤ s.C * η := by
  obtain ⟨_, p, tp⟩ := IsTri.cocone f
  obtain ⟨_, g, tg⟩ := IsTri.cone f
  have small n (m : n ∈ Finset.Icc s.b₀ s.b₁) : hrank p (n • 𝔸.h) 0 + hrank g (n • 𝔸.h) 0 ≤ .ofReal η := by
    have l := near n (Finset.mem_Icc.1 m)
    have z := ENNReal.sum_ne_top.1 x.fin n m
    rw [tsum_singleton, cohomologyLength_eq_hrank_add tp, ENNReal.add_ne_top] at z
    rw [cohomologyLength_eq_hrank_add tp, cohomologyLength_eq_hrank_add tg] at l
    exact ENNReal.le_of_add_le_add_left (ENNReal.mul_ne_top (by simp) z.2) (le_of_eq_of_le (by ring) l)
  have small a (m : a ∈ box r s.far) := (add_le_add (hrank_U_le s p (.inr rfl) m 0) (hrank_U_le s g (.inr rfl) m 0)).trans <|
    (mul_add ..).ge.trans (mul_le_mul' le_rfl (Finset.sum_add_distrib.ge.trans (Finset.sum_le_card_nsmul _ _ _ small)))
  have l : (exists_esize_cone_le r s.far).choose * 2 ^ r * (exists_hrank_up_le r).choose * (Finset.Icc s.b₀ s.b₁).card ≤ s.K := by unfold Scale.K; omega
  grw [← s.K_le_C]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  grw [(exists_esize_cone_le r s.far).choose_spec R t t' le le' ge ge' (boxCohomologyVanishesBelow_underlying s x.neg) (boxCohomologyVanishesBelow_underlying s y.neg) e (FinPart.isTri_iff.1 (tri_cone u)) (tp.map _)
    (tg.map _), Finset.sum_le_card_nsmul _ _ _ small, ENNReal.ofReal_mul' pos, ENNReal.ofReal_natCast, ← l]
  simp [Lines.box, mul_assoc, -Int.card_Icc]

end FormsAsCovers.Blur.Letters
