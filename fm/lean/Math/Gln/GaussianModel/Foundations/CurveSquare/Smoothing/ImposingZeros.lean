import Gln.GaussianModel.Foundations.CurveSquare.Smoothing.Basic
import Gln.GaussianModel.Foundations.MovingDivisors.Defs
import Gln.GaussianModel.Foundations.Places.Length
import Gln.GaussianModel.Foundations.Sheaves.Slopes.Basic

noncomputable section
namespace GaussianFoundations.Rules
open Lin.Sub Sheaf Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {A X Y : L.Sub ι} {F G : L.Sheaf ι}
  {J : ℕ → L.Place → ℝ} {K : L.Place → ℝ} {b c ε : ℝ}

def lenOver (J : L.Place → ℝ) (F : L.Sheaf ι) (A : L.Sub ι) : ℝ := lenMod J (F ⊔ sheaf A) - lenMod J (sheaf A)

def Scattered (J : ℕ → L.Place → ℝ) : Prop := Pairwise fun i j => ∀ᵐ v, J i v = 0 ∨ J j v = 0

def HasManyDisjointDivisors (P : Class (Core.lin L)) : Prop :=
  ∀ c > 0, ∃ J, Scattered J ∧ ∀ i, ∫ v, J i v = c ∧ ∃ I, (∀ n, P (I n)) ∧ TendsTo I (J i)

theorem lenOver_nonneg (i : Integrable K) (F : L.Sheaf ι) (A) : 0 ≤ lenOver K F A := sub_nonneg.2 (lenMod_mono i le_sup_right)
theorem lenOver_mono (i : Integrable K) (l : F ≤ G) (A) : lenOver K F A ≤ lenOver K G A := sub_le_sub_right (lenMod_mono i (sup_le_sup_right l _)) _

theorem lenOver_sup_le (i : Integrable K) (F G : L.Sheaf ι) (A) : lenOver K (F ⊔ G) A ≤ lenOver K F A + lenMod K G := by
  rw [lenOver, lenOver, sup_right_comm]; linarith [lenMod_sup_le i (F ⊔ sheaf A) G]

theorem lenOver_triangle (i : Integrable K) (F : L.Sheaf ι) (X Y) : lenOver K F Y ≤ lenOver K F X + lenOver K (sheaf X) Y := by
  unfold lenOver
  linarith [lenMod_sup_sub_le i (le_sup_right : sheaf X ≤ F ⊔ _) (sheaf Y), lenMod_mono i (by order : F ⊔ sheaf Y ≤ F ⊔ sheaf X ⊔ sheaf Y)]

theorem lenMod_sum (d : Scattered J) (i : ∀ j, Integrable (J j)) (s : Finset ℕ) (F : L.Sheaf ι) :
    lenMod (∑ j ∈ s, J j) F = ∑ j ∈ s, lenMod (J j) F := by
  refine (integral_congr_ae ?_).trans (integral_finsetSum s fun j _ => integrable_lenTo F (i j))
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 (@d i j)] with v h
  rw [Finset.sum_apply]
  by_cases! z : ∀ j ∈ s, J j v = 0
  · simp +contextual [z]
  obtain ⟨j, m, n⟩ := z
  have z i (_ : i ∈ s) e := (h i j e).resolve_right n
  rw [s.sum_eq_single_of_mem j m z, s.sum_eq_single_of_mem j m fun i m e => by simp [z i m e]]

theorem sum_lenOver_le (d : Scattered J) (i : ∀ j, Integrable (J j)) (p : ∀ j, 0 ≤ᵐ[volume] J j) (s : Finset ℕ) (F : L.Sheaf ι) (A) :
    ∑ j ∈ s, (lenOver (J j) (sheaf (sat F)) A - lenOver (J j) F A) ≤ height F - ht (sat F) := by
  simp only [lenOver, Finset.sum_sub_distrib, ← lenMod_sum d i]
  have i := integrable_finsetSum' s fun j _ => i j
  have p : 0 ≤ᵐ[volume] ∑ j ∈ s, J j := (ae_all_iff.2 p).mono fun v h => by simpa using s.sum_nonneg fun j _ => h j
  linarith [lenMod_sup_sub_le i (le_sheaf_sat F) (sheaf A), lenMod_sheaf p (isBundle_sat F), ht_add_le_height i F]

theorem sum_integral_mul_excess_le_height (d : Scattered J) (i : ∀ j, Integrable (J j)) (p : ∀ j, 0 ≤ᵐ[volume] J j) (s : Finset ℕ) (F) (a : Bdl A) :
    ∑ j ∈ s, ((∫ v, J j v) * exc (sat F) A - lenOver (J j) F A) ≤ height F + ht A := by
  refine le_trans (le_of_eq (s.sum_congr rfl fun j _ => ?_)) ((sum_lenOver_le d i p s (F ⊔ sheaf A) ⊥).trans ?_)
  · simp [lenOver, lenMod_sheaf (p j), a, Bdl.sup (isBundle_sat F) a, exc]; ring
  · linarith [height_sup_le F (sheaf A), height_sheaf a, ht_nonneg (isBundle_sat (F ⊔ sheaf A))]

theorem lenOver_le_add (i : Integrable K) (p : 0 ≤ᵐ[volume] K) (x : Bdl X) (y : Bdl Y) (a : Bdl A) :
    lenOver K (sheaf X) A ≤ lenOver K (sheaf Y) A + (∫ v, K v) * exc X Y := by
  have := lenMod_map_sheaf_le i p (.fst + .snd) (Bdl.prod x a) (Bdl.prod y a)
  rw [sheaf_prod x a, sheaf_prod y a, ← Lin.Sub.sup_eq_map, ← Lin.Sub.sup_eq_map, excess_prod₂, excess_self₃] at this
  unfold lenOver; linarith

theorem HasManyDisjointDivisors.collect {P : Class (Core.lin L)} {A : L.Sub Unit} (h : HasManyDisjointDivisors P) (a : Bdl A) (b : ℝ) (hε : 0 < ε) :
    ∃ I : L.Sheaf Unit, P I ∧ 1 - ε ≤ rk (sat I) ∧ height I ≤ |b| + ε ∧ ∀ g w, H0 ⊥ (sheaf A ⊔ move g I) w ≤ hp b A w + ε := by
  obtain rfl | hb := eq_or_ne b 0
  · refine ⟨⊤, by simp, by simpa using hε.le, by simpa using hε.le, fun g w => H0_le bot_le fun G _ _ => ?_⟩
    have := le_hp (isBundle_sat G) 0 A w
    simp at this ⊢; linarith [ht_sat_le G]
  obtain ⟨n, hn, k⟩ := (inside ⊤).width_steps_sum_le A (abs_pos.2 hb) (half_pos hε)
  have hc : 0 < |b| / n := by positivity
  have nc : n * (|b| / n) = |b| := by field_simp
  generalize |b| / n = c at *
  obtain ⟨J, d, h⟩ := h c hc
  choose deg I m t using h
  have int j := (t j).integrable; have pos j := (t j).nonneg
  have lip j {X Y : L.Sub Unit} (x : Bdl X) (y : Bdl Y) := deg j ▸ lenOver_le_add (int j) (pos j) x y a
  obtain ⟨p, p0, plip, e⟩ : ∃ p : ℕ → L.Sub Unit → ℝ, (∀ j X, 0 ≤ p j X) ∧ (∀ j X Y, p j X ≤ p j Y + c * exc X Y) ∧
      ∀ X, Bdl X → ∀ j, p j X = lenOver (J j) (sheaf X) A := by
    have : Nonempty {Y : L.Sub Unit // Bdl Y} := ⟨⊥, by simp⟩
    let f j X (Y : {Y : L.Sub Unit // Bdl Y}) := lenOver (J j) (sheaf Y.1) A + c * exc X Y.1
    have f0 j X Y : 0 ≤ f j X Y := add_nonneg (lenOver_nonneg (int j) ..) (mul_nonneg hc.le (by simp))
    have le j X Y : iInf (f j X) ≤ f j X Y := ciInf_le ⟨0, Set.forall_mem_range.2 (f0 j X)⟩ Y
    exact ⟨fun j X => iInf (f j X), fun j X => le_ciInf (f0 j X), fun j X X' => sub_le_iff_le_add.1 (le_ciInf fun Y => by
      have := le j X Y; dsimp only [f] at this ⊢; nlinarith [excess_triangle₄ X X' Y.1]),
      fun X x j => le_antisymm (by simpa [f] using le j X ⟨X, x⟩) (le_ciInf fun Y => lip j x Y.2)⟩
  obtain ⟨s, rfl, main⟩ := k p p0 plip (fun X ⟨x, _⟩ => by
    have : Summable fun j => c * exc X A - lenOver (J j) (sheaf X) A := summable_of_sum_le (c := ht X + ht A)
      (fun j => by simpa [lenOver, add_comm] using lip j x a) fun s => by simpa [deg, x] using sum_integral_mul_excess_le_height d int pos s (sheaf X) a
    simpa [e X x] using this.tendsto_atTop_zero.const_sub (c * exc X A)) fun s X Y ⟨x, _⟩ ⟨y, _⟩ => by
    have := sum_lenOver_le d int pos s (sheaf X ⊔ sheaf Y) A
    rw [Hom.map_sup, sat_sheaf x, sat_sheaf y, height_sheaf_sup x y] at this
    refine le_trans (s.sum_le_sum fun j _ => ?_) (this.trans (by dsimp only [inside]; linarith))
    have := lenMod_sup_add_inf (int j) (sheaf X ⊔ sheaf A) (sheaf Y ⊔ sheaf A)
    rw [← sup_sup_distrib_right] at this
    simp only [e _ x, e _ y, e _ (Bdl.sup x y), e _ (Bdl.inf x y), sheaf_inf x y, lenOver]
    linarith [lenMod_mono (int j) (by order : sheaf X ⊓ sheaf Y ⊔ sheaf A ≤ (sheaf X ⊔ sheaf A) ⊓ (sheaf Y ⊔ sheaf A))]
  obtain ⟨n, h₁, h₂, h₃⟩ := (((tendsto_finsetSum s fun j _ => (t j).cork).eventually_le_const (u := ε) (by simpa)).and <|
    ((tendsto_finsetSum s fun j _ => (t j).height).eventually_le_const (u := |b| + ε) (by simpa [deg, nc])).and <|
    (tendsto_finsetSum s fun j _ => (t j).lenMod).eventually_le_const (u := ε / 2) (by simpa)).exists
  refine ⟨s.inf (I · n), P.finsetInf fun _ _ => m .., ?_, (height_finsetInf_le ..).trans h₂, fun g w => H0_le bot_le fun G _ l => ?_⟩
  · refine (sub_le_sub_left h₁ 1).trans ?_
    clear * -
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j s _ h =>
      rw [Finset.sum_cons, Finset.inf_cons, Hom.map_inf, sheafCorank, Nat.card_unique, Nat.cast_one]
      linarith [rk_sup_add_inf (sat (I j n)) (sat (s.inf (I · n))), rk_le_one (sat (I j n) ⊔ sat (s.inf (I · n)))]
  have h₄ : ∑ j ∈ s, lenOver (J j) G A ≤ ε / 2 := (s.sum_le_sum fun j m => ((lenOver_mono (int j) l A).trans (lenOver_sup_le (int j) ..)).trans
    (by rw [lenMod_move]; simpa [lenOver] using lenMod_mono (int j) (Finset.inf_le (f := (I · n)) m))).trans h₃
  have h₅ := sum_lenOver_le d int pos s G A
  have h₆ : -ht (sat G) - _ + _ ≤ _ := main w (sat G) ⟨isBundle_sat G, le_top⟩
  rw [show ((inside ⊤).price A |b|).H w = hp b A w by simp only [hp, Super.price, abs_abs]] at h₆
  simp only [e _ (isBundle_sat G), Finset.sum_sub_distrib, height_bot, Lax.map_bot, rk_bot] at h₅ h₆ ⊢; linarith

end GaussianFoundations.Rules
