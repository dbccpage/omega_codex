import Gln.GaussianModel.AllRanks.Variety.NarrowDenominators
import Gln.GaussianModel.AllRanks.Volume.Hull

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal
variable {K F : Type} [OpField K] [OpField F] [Consts K F] {A B C P : Set F} {X X' Y Y' Z : Submodule Kᵐᵒᵖ F} {c c' y w : F} {μ μ' k η ρ e : ℝ}

structure IsScalar (c : F) : Prop where
  isUnit : IsUnit c
  fixed (g : 𝔖) : g • c = c

namespace IsScalar
variable (h : IsScalar c)
include h
theorem commute (s : F) : Commute c s := (Apart.of_fixed h.fixed).commute
theorem move_eq (J) : move J c = c := let ⟨g, e⟩ := exists_move_eq J c; e.trans (h.fixed g)
theorem ev_eq : ev c = c := h.move_eq _
theorem odd_eq_self : od c = c := h.move_eq _
theorem mul (k : IsScalar c') : IsScalar (c * c') := ⟨h.1.mul k.1, fun g => by rw [smul_mul', h.2, k.2]⟩
theorem exists_inv : ∃ b, IsScalar b ∧ b * c = 1 := by
  obtain ⟨u, rfl⟩ := h.1
  refine ⟨u⁻¹.1, ⟨u⁻¹.isUnit, fun g => u.isUnit.mul_left_injective ?_⟩, u.inv_mul⟩
  have := smul_mul' g u⁻¹.1 u.1
  simpa only [h.2, smul_one, Units.inv_mul] using this.symm
theorem tens_left (A B : Set F) : tens ((c * ·) '' A) B = (c * ·) '' tens A B := by simp only [tens_eq, image_image2, image2_image_left, map_mul, h.ev_eq, mul_assoc]
theorem tens_right (A B : Set F) : tens A ((c * ·) '' B) = (c * ·) '' tens A B := by
  simp only [tens_eq, image_image2, image2_image_right, map_mul, h.odd_eq_self, (h.commute _).left_comm]
theorem odd_image_mul (A : Set F) : od '' ((c * ·) '' A) = (c * ·) '' (od '' A) := by simp only [image_image, map_mul, h.odd_eq_self]
theorem excess_eq (A B : Set F) : excess K μ ((c * ·) '' A) ((c * ·) '' B) = excess K μ A B := by
  obtain ⟨b, -, e⟩ := h.exists_inv
  refine (excess_lmul ..).antisymm (le_of_eq_of_le ?_ (excess_lmul b ..))
  simp only [image_image, ← mul_assoc, e, one_mul, image_id']
theorem comap_ideal (y : F) : (ideal K y).comap (lmul K c) = ideal K y := by ext z; simp [(h.commute z).eq, h.1.dvd_mul_right]
end IsScalar

def rk (X Y : Submodule Kᵐᵒᵖ F) : ℝ := (Rk X Y).toReal
theorem rk_nonneg (X Y : Submodule Kᵐᵒᵖ F) : 0 ≤ rk X Y := ENNReal.toReal_nonneg
theorem ne_top (f : A.Finite) (l : X ≤ span Kᵐᵒᵖ A) : Rk X Y ≠ ∞ := ne_top_of_le_ne_top (Rk_ne_top (Submodule.fg_span f) Y) (Rk.mono_left l)
theorem rk_mono (f : A.Finite) (l : X' ≤ span Kᵐᵒᵖ A) (a : X ≤ X') (b : Y' ≤ Y) : rk X Y ≤ rk X' Y' := ENNReal.toReal_mono (ne_top f l) (Rk.mono a b)
theorem rk_add (f : A.Finite) (l : X ≤ span Kᵐᵒᵖ A) (a : Z ≤ X) (Y) : rk X Y = rk Z Y + rk X (Z ⊔ Y) := by
  rw [rk, rk, rk, ← ENNReal.toReal_add (ne_top f (a.trans l)) (ne_top f l), ← Rk.sup_left, sup_eq_right.2 a]
theorem le_rk (f : A.Finite) (p : 0 < μ) (y : F) : μ * (excess K μ A ∅ - ‖y‖) ≤ rk (span Kᵐᵒᵖ A) (ideal K y) := by
  lift A to Finset F using f
  rw [← le_div_iff₀' p, sub_le_iff_le_add]; exact Volume.tail_le p A y

def times (B : Set F) (Z : Submodule Kᵐᵒᵖ F) : Submodule Kᵐᵒᵖ F := span Kᵐᵒᵖ (tens (Z : Set F) B)
theorem times_mono (l : X ≤ Y) : times B X ≤ times B Y := Submodule.span_mono (tens_mono l subset_rfl)
theorem times_span (A B : Set F) : times B (span Kᵐᵒᵖ A) = span Kᵐᵒᵖ (tens A B) :=
  (span_le.2 (tens_subset_span subset_rfl subset_span)).antisymm (Submodule.span_mono (tens_mono subset_span subset_rfl))
theorem times_le (l : X ≤ span Kᵐᵒᵖ A) : times B X ≤ span Kᵐᵒᵖ (tens A B) := (times_mono l).trans (times_span ..).le
theorem times_sup (X Y : Submodule Kᵐᵒᵖ F) : times B (X ⊔ Y) = times B X ⊔ times B Y := by
  conv_lhs => rw [← X.span_eq, ← Y.span_eq, ← Submodule.span_union, times_span]
  simp only [times, tens_eq, image2_union_left, Submodule.span_union]
theorem times_map (c : F) (X : Submodule Kᵐᵒᵖ F) : times B (X.map (lmul K c)) = (times B X).map (lmul K (ev c)) := by
  simp only [times, Submodule.map_span, tens_eq, Submodule.map_coe, image_image2, image2_image_left, lmul_apply, map_mul, mul_assoc]
theorem times_ideal (h : w ∣ ev y) : times B (ideal K y) ≤ ideal K w := span_le.2 (tens_subset.2 fun _ m _ _ => (h.trans (map_dvd ev m)).mul_right _)

theorem exists_best (a : A.Finite) (b : B.Finite) (l : Z ≤ span Kᵐᵒᵖ A) (Y W) (z : 0 ≤ k) (p : 0 < η) : ∃ X ≤ Z, X.FG ∧
    ∀ X' ≤ Z, k * rk X' Y - rk (times B X') W ≤ k * rk X Y - rk (times B X) W + η := by
  let f (X : Iic Z) := k * rk X.1 Y - rk (times B X.1) W
  have bdd : BddAbove (range f) := ⟨k * rk Z Y, forall_mem_range.2 fun X =>
    (sub_le_self _ (rk_nonneg ..)).trans (mul_le_mul_of_nonneg_left (rk_mono a l X.2 le_rfl) z)⟩
  obtain ⟨⟨V, v⟩, big⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ X, f X) (half_pos p))
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (half_pos p) k
  obtain ⟨X, x, g, near⟩ := Rk.exists_fg_near (ne_top (Y := Y) a (le_trans v l)) (ENNReal.ofReal_pos.2 d).ne'
  refine ⟨X, x.trans v, g, fun X' m => (le_ciSup bdd ⟨X', m⟩).trans ?_⟩
  have h : rk V (X ⊔ Y) ≤ δ := ENNReal.toReal_le_of_le_ofReal d.le near.le
  have := rk_mono (Y := W) (finite_tens a b) (times_le (le_trans v l)) (times_mono x) le_rfl
  change _ < k * rk V Y - rk (times B V) W at big
  rw [rk_add a (le_trans v l) x] at big
  nlinarith

theorem Rk_times_le (d : w ∣ ev y) (h : ∀ Z ≤ X, Rk (times B X) (times B Z ⊔ ideal K w) ≤ .ofReal k * Rk X Z + .ofReal η) (S : Finset F) (s : ∀ c ∈ S, IsScalar c) :
    Rk (times B (S.sup fun c => X.map (lmul K c))) (ideal K w) ≤ .ofReal k * Rk (S.sup fun c => X.map (lmul K c)) (ideal K y) + S.card * .ofReal η := by
  classical
  induction S using Finset.induction with
  | empty => exact (Rk.eq_zero ((times_mono (by simp)).trans (times_ideal d))).trans_le bot_le
  | insert c S n i =>
    rw [Finset.forall_mem_insert] at s
    rw [Finset.sup_insert, sup_comm, times_sup, Rk.sup_left, Rk.sup_left, Finset.card_insert_of_notMem n]
    specialize i s.2
    generalize (S.sup fun c => X.map (lmul K c)) = V at i
    have : Rk (times B (X.map (lmul K c))) (times B V ⊔ ideal K w) ≤ .ofReal k * Rk (X.map (lmul K c)) (V ⊔ ideal K y) + .ofReal η := by
      rw [times_map, Rk.map_left, Rk.map_left, ← Rk.self_inf X]
      refine (Rk.anti_right (sup_le ?_ ?_)).trans (h _ inf_le_left)
      · rw [← Submodule.map_le_iff_le_comap, ← times_map]
        exact (times_mono (Submodule.map_le_iff_le_comap.2 inf_le_right)).trans ((times_sup ..).trans_le (sup_le_sup_left (times_ideal d) _))
      · rw [s.1.ev_eq]; exact (s.1.comap_ideal w).ge.trans (Submodule.comap_mono le_sup_right)
    exact (add_le_add i this).trans_eq (by push_cast; ring)

variable [Serves K F]
theorem le_excess_single (f : A.Finite) (p : 0 < μ) (z : F) : ‖z‖ * excess K μ A ∅ ≤ excess K μ (tens {z} A) ∅ := by
  classical
  rw [← excess_image_oddEmbedding f finite_empty]
  lift A to Finset F using f
  have := Volume.le_tail_smul (K := K) (q := ev z) (S := A.image od) p (by simpa [Volume.Sep] using fun _ _ => evenEmbedding_apart_oddEmbedding ..)
  simpa [Volume.tail, tens_eq, ← image_smul, image_image] using this

theorem petridis (a : A.Finite) (b : B.Finite) (fin : C.Finite) (f : P.Finite) (scalar : ∀ c ∈ C, IsScalar c) (ne : C.Nonempty) (sub : C * A ⊆ P) (p : 0 < μ) (p' : 0 < μ')
    (r : ρ ∈ Ioo 0 1) (pos : 0 < e) (lo : 1 - e ≤ excess K μ (C * B) ∅) (lo' : 1 - e ≤ excess K μ' P ∅) (hi : rk (span Kᵐᵒᵖ P) (ideal K y) ≤ μ' * (1 + e))
    (ny : ‖y‖ ≤ e) (nw : ‖w‖ ≤ e) (d : w ∣ ev y) (l : Z ≤ span Kᵐᵒᵖ A) :
    ρ * μ / μ' * rk Z (ideal K y) ≤ rk (times B Z) (ideal K w) + μ * (10 * e / (1 - ρ)) := by
  lift C to Finset F using fin
  obtain ⟨r, r'⟩ := r
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt (mul_pos p pos) (C.card + 1)
  have k0 : 0 ≤ ρ * μ / μ' := by positivity
  have kμ : ρ * μ / μ' * μ' = ρ * μ := div_mul_cancel₀ _ p'.ne'
  generalize ρ * μ / μ' = k at k0 kμ
  obtain ⟨X, x, ⟨S, gen⟩, best⟩ := exists_best a b l (ideal K y) (ideal K w) k0 q
  have xa := x.trans l
  have ab := finite_tens a b
  have grow := Rk_times_le (B := B) (X := X) (k := k) (η := η) d (fun V v => by
    rw [← ENNReal.ofReal_toReal (ne_top a xa), ← ENNReal.ofReal_mul k0, ← ENNReal.ofReal_add (by positivity) q.le,
      ENNReal.le_ofReal_iff_toReal_le (ne_top ab (times_le xa)) (by positivity)]
    have := best V (v.trans x)
    rw [rk_add a xa v, rk_add ab (times_le xa) (times_mono v)] at this
    have m := mul_le_mul_of_nonneg_left (rk_mono a xa le_rfl (le_sup_left (a := V) (b := ideal K y))) k0
    change rk _ _ ≤ k * rk _ _ + η; linarith) C scalar
  obtain ⟨z, mem, dvd⟩ := exists_sample K S.finite_toSet
  replace dvd : X ≤ ideal K z := gen ▸ span_le.2 dvd
  rw [gen] at mem
  have part {c} (m : c ∈ C) : X.map (lmul K c) ≤ C.sup fun c => X.map (lmul K c) := Finset.le_sup (f := fun c => X.map (lmul K c)) m
  have vp : (C.sup fun c => X.map (lmul K c)) ≤ span Kᵐᵒᵖ P := Finset.sup_le fun c m => (Submodule.map_mono xa).trans <| by
    rw [Submodule.map_span]; exact Submodule.span_mono (image_subset_iff.2 fun s i => sub (mul_mem_mul m i))
  have vz : (C.sup fun c => X.map (lmul K c)) ≤ ideal K z := Finset.sup_le fun c m => Submodule.map_le_iff_le_comap.2 (dvd.trans ((scalar c m).comap_ideal z).ge)
  generalize (C.sup fun c => X.map (lmul K c)) = V at grow part vp vz
  have up : rk V (ideal K y) ≤ μ' * (‖z‖ + 3 * e) := by
    obtain ⟨u, i, j, n⟩ := exists_ideal_sup K z y
    have := (le_rk f p' u).trans (rk_mono f le_rfl le_rfl (sup_le (vz.trans i) j))
    rw [rk_add f le_rfl vp] at hi
    nlinarith
  replace up := mul_le_mul_of_nonneg_left up k0
  rw [← mul_assoc, kμ] at up
  have low : μ * (‖z‖ - 2 * e) ≤ rk (times B V) (ideal K w) := by
    have cb := C.finite_toSet.mul b
    refine le_trans (mul_le_mul_of_nonneg_left ?_ p.le) ((le_rk (finite_tens (finite_singleton z) cb) p w).trans
      (rk_mono (finite_tens f b) (times_le vp) (span_le.2 (tens_subset.2 ?_)) le_rfl))
    · nlinarith [le_excess_single (K := K) cb p z, norm_nonneg z, GaussianFoundations.Laurent.rank_le_one z]
    rintro z rfl _ ⟨c, m, s, i, rfl⟩
    exact subset_span (mem_tens.2 ⟨c * z, part m ⟨z, mem, rfl⟩, s, i, by simp only [map_mul, (scalar c m).ev_eq, (scalar c m).odd_eq_self, ← mul_assoc, ((scalar c m).commute (ev z)).eq]⟩)
  replace grow : rk (times B V) (ideal K w) ≤ k * rk V (ideal K y) + C.card * η := by
    have := rk_nonneg V (ideal K y)
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (grow.trans_eq ?_)
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul k0, rk, ENNReal.ofReal_toReal (ne_top f vp), ENNReal.ofReal_mul (by simp), ENNReal.ofReal_natCast]
  obtain ⟨c, m⟩ := ne
  have one : rk X (ideal K y) ≤ rk V (ideal K y) := le_of_eq_of_le (by rw [rk, rk, Rk.map_left, (scalar c m).comap_ideal]) (rk_mono f vp (part m) le_rfl)
  replace one := mul_le_mul_of_nonneg_left one k0
  have cη : 0 ≤ C.card * η := by positivity
  have share : ‖z‖ - 2 * e ≤ ρ * (‖z‖ + 3 * e) + e := le_of_mul_le_mul_left (by linarith) p
  have last : ρ * (‖z‖ + 3 * e) + e ≤ 10 * e / (1 - ρ) := le_trans (b := ‖z‖ + 4 * e) (by nlinarith [norm_nonneg z]) (by rw [le_div_iff₀ (by linarith)]; nlinarith)
  linarith [best Z le_rfl, rk_nonneg (times B X) (ideal K w), mul_le_mul_of_nonneg_left last p.le]

end FormsAsCovers.Blur.True
