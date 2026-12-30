import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.RelationPresentation
import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.GaussPointLattice
import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.StandardFrameTransport

noncomputable section
namespace RankTwoForms.Heights.Limit
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField
variable {K : Lin} [Tensor K] [ValuedField K] {P α : Type} {γ : Weight P} {Q T U : Set Site} {c e f x v θ : ℝ} {n : ℕ} {N : Space K P} {R : K.Sub Unit}
  {D D₀ G M S : K.Mod Unit}

variable (γ) in
structure Measures (Q : Set Site) (B : P → K.Mod Unit) (Λ θ e v : ℝ) (S : K.Mod Unit) (R : K.Sub Unit) (G : K.Mod Unit) : Prop where
  small : Nearly (θ * e) (v * e) (S ⊔ sub R) (twist θ G)
  hull ⦃V⦄ : Lies Qᶜ V → twist θ V ≤ S → |len V (twist θ G ⊔ (S ⊔ sub R)) - γ.lenHull Λ V B| ≤ v * θ * e * e

theorem Sees.measures {Λ} (h : Sees γ Q N Λ θ f G) (o : Lies Qᶜ S) (o' : On Qᶜ R) (b : S ≲ N.lat) (l : R ≤ N.source) (r : γ.share N.kernel R ≤ f * N.rank)
    (s : γ.lenShare (N.vanish fun _ => θ) S ≤ θ * f * (f * N.rank)) (p : 0 < θ) (fe : f ≤ e) (small : 26 * f * (Λ * N.rank) ≤ v * e * e) (ee : v * e * e ≤ v * e) :
    Measures γ Q (N.vanish fun _ => θ) Λ θ e v S R G := by
  obtain ⟨a, k⟩ := h.out (X := twist (-θ) S) (by simpa) (by within) (by rw [← γ.lenShare_twist (-θ) _ S] at s; simpa using s)
  have := a.nonneg
  replace a := (a.twist θ).sup ((h.relations o' l r).divisible θ)
  rw [twist_twist, add_neg_cancel, twist_zero] at a
  refine ⟨a.mono (by nlinarith), fun V o l => (k (twist_le_iff.1 l) o ?_ a.sup_self.mono).trans (by nlinarith)⟩
  rw [Hom.map_sup]; exact sup_le_sup_left (le_sup_of_le_left l) _

theorem Sharp.ready {B C Λ Λ' J} {H : α → Fin n → K.Mod Unit} {W : α → Fin n → Set Site} (h : Sharp γ B C Λ Λ' θ c (θ * e * e) (θ * x) v M D₀ S J)
    (g : Measures γ Q (B none) Λ θ e v S R G) (g' : ∀ i j, Measures γ (W i j) (B (some i)) (Λ' i) θ e v S R (H i j))
    (d : Nearly (θ * e) (v * e) D (D₀ ⊔ sub R)) (d' : Nearly (θ * e) (v * e) D₀ (D ⊔ sub R)) (sp : span D ≤ span G) (b : M ≲ ball 0)
    (cU : U.Countable) (oD : Lies (U \ T) D₀) (oS : Lies (U \ T) S) (oR : On (U \ T) R) (oC : ∀ i, On U (C i)) (oB : ∀ i z, Lies U (B i z)) (oJ : ∀ i, Lies U (J i))
    (dQ : Disjoint U Q) (dW : ∀ i j, Disjoint U (W i j)) (oH : ∀ i, Pairwise fun j k => Lies (W i j)ᶜ (H i k))
    (p : 0 < θ) (e0 : 0 < e) (e1 : e ≤ 1 / 3) (v0 : 0 < v) (x0 : 0 ≤ x) (c0 : 0 < c) (c1 : c ≤ 1) (Λ0 : ∀ i, 0 < Λ' i) (u : ℝ) :
    Ready T θ (6 * e) (x + (2 * n + 2 + 4 / c) * e + 2 / (1 + c) ^ n) v D G (S ⊔ sub R) H C (moduleOf θ D₀ S J u) := by
  obtain ⟨lS, lD, wS, wB, short, big, flat, tight⟩ := h
  set L := D₀ ⊓ twist (-θ) S with hL
  have kills : twist θ L ≤ S := twist_le_iff.2 inf_le_right
  have oL : Lies (U \ T) L := Class.inf _ oD (lies_twist.2 oS)
  have off {Y : K.Mod Unit} {W} (o : Lies (U \ T) Y) (d : Disjoint U W) : Lies Wᶜ Y := Lies.compl (Lies.mono o Set.sdiff_subset) d.symm
  have oS' := (Lies _).sup oS (lies_sub.2 oR)
  have te := mul_pos p e0
  have ve := mul_pos v0 e0
  have vte : 0 < v * θ * e := by positivity
  have ee : v * θ * e * e ≤ v * θ * e := mul_le_of_le_one_right vte.le (by linarith)
  have p₁ : 0 ≤ v * θ * x := by positivity
  have p₂ : 0 ≤ v * θ * e * n := by positivity
  have p₃ : 0 ≤ v * θ * e * (4 / c) := by positivity
  have p₄ : 0 ≤ v * θ * (2 / (1 + c) ^ n) := by positivity
  have inj : LenLe (2 * (v * θ * e * e)) (L ⊓ (twist θ G ⊔ (S ⊔ sub R))) S := ⟨by within, by
    linarith [len_eq_of_le_right L (show S ≤ twist θ G ⊔ (S ⊔ sub R) by order), (abs_le.1 (g.hull (off oL dQ) kills)).1, flat.len]⟩
  have socle : Nearly (θ * e) (2 * (v * e)) (D₀ ⊓ (twist θ G ⊔ (S ⊔ sub R))) S := .of_socle te <| ((inj.of_le_left <| by
    rw [inf_right_comm, hL]; gcongr; nlinarith).mono).le
  have co : Nearly 0 (v * e) (sub (core D)) (sub R) := (Nearly.nearly_zero_excess ..).mono le_rfl (by simpa [core_eq_bot (M := D₀)] using d.rankModulo_core_le_of_nearly)
  have rG : Nearly 0 (v * e) (sub R) G := by simpa [twist_twist, twist_zero] using (g.small.of_le_left le_sup_right).divisible (-θ)
  refine ⟨Lies.mono oL fun _ h => h.2, Lies.mono oS' fun _ h => h.2, le_sup_of_le_left kills, sp, ?_, (co.trans_le le_sup_right).mono, ?_,
    ((LenLe.mk (by within) short).trans_le le_sup_left).mono, g.small.mono, fun i j => (g' i j).small.mono, ?_, ?_⟩
  · have k := (((socle.twist (-θ)).inf_left D₀).sup_right (sub R)).trans_le (sup_le_sup_left (le_sup_right (a := S)) _)
    refine (((d.inf_right G).trans_le ?_).trans k).mono
    simp only [Hom.map_inf, Hom.map_sup, twist_twist, neg_add_cancel, twist_zero, twist_sub]
    rw [← inf_assoc, inf_of_le_left (le_twist D₀ (by linarith)), inf_comm D₀, inf_sup_assoc_of_le _ (by order)]; order
  · have k := ((d'.trans (((Nearly.of_gens D G).trans (co.sup_left G)).sup (.of_le le_sup_right))).trans rG.sup_self).twist θ
    replace k := (((Nearly.of_le (twist_le D₀ p.le)).inf (k.trans_le le_sup_left)).trans socle).mono (d' := θ) (by nlinarith) le_rfl
    replace k := k.twist_left.twist (-(2 * θ))
    rw [twist_twist, twist_twist, show -(2 * θ) + θ + θ = 0 by ring, twist_zero] at k
    have := (k.lenLe_inf (θ := θ) (Y := twist (-(3 * θ)) S) (by rw [twist_twist]; gcongr; linarith) le_rfl).le
    rw [inf_comm] at this
    exact le_of_mul_le_mul_left (by linarith) p
  · have k := inj.of_le_left (inf_le_inf_left L le_sup_right)
    rintro (_ | i)
    · exact k.mono
    have oV : Lies U (L ⊓ sub (C i)) := Class.inf _ (Lies.mono oL Set.sdiff_subset) (lies_sub.2 (oC i))
    have w := (wB (some i)).of_within (Y := L ⊓ sub (C i)) (inf_le_of_left_le (inf_le_of_left_le lD)).within
    have m := (γ.isLenMinimiser (Λ' i) _ _ w (Λ0 _).le).le
    have s := (tight i).sum_le w (Λ0 _) c0 c1 (e := v * θ * e) (G := fun j => twist θ (H i j) ⊔ (S ⊔ sub R)) (fun _ => Within.mono ⟨θ, kills⟩ inf_le_left (le_sup_of_le_right le_sup_left))
      (fun j => by linarith [(abs_le.1 ((g' i j).hull (Lies.compl oV (dW i j).symm) (((twist θ).mono inf_le_left).trans kills))).1])
      fun j => by linarith [(abs_le.1 ((g' i j).hull (Lies.compl (γ.lies_lenMinimiser _ cU oV (oB _) w (Λ0 i).le) (dW i j).symm) (((twist θ).mono (m.trans inf_le_left)).trans kills))).2]
    refine ((s.sup_sup k).of_le_left ?_).mono
    simp only [relOf, Option.elim, sumIn, pow_unit, inf_right_comm L _ (sub (C i)), moduleOf_lattice, ← hL]
    rw [inf_comm L (_ ⊔ _), sup_inf_assoc_of_le _ (Finset.sup_le fun _ _ => inf_le_of_left_le inf_le_left), inf_comm _ L]
  · rintro (_ | i)
    · exact (LenLe.of_le (inf_le_of_right_le le_sup_left)).mono
    have l := (tight i).le.trans inf_le_left
    have w : L ≲ S ⊔ sub R := ⟨θ, le_sup_of_le_left kills⟩
    have s := (tight i).le_sum ((wB _).of_within (inf_le_of_left_le (inf_le_of_left_le lD)).within) (Λ0 _) c0 c1 (e := v * θ * e) (G := fun j => twist θ (H i j) ⊔ (S ⊔ sub R)) (S := W i)
      (fun _ => w.mono inf_le_left le_sup_right) (w.mono inf_le_left le_rfl) vte.le (by positivity) (fun j => ⟨Lies.compl (oJ i) (dW i j).symm, off oS' (dW i j)⟩)
      (fun j k n => Class.sup _ (lies_twist.2 (oH i n)) (off oS' (dW i j))) fun j V l o => ((g' i j).hull o (((twist θ).mono (l.trans inf_le_left)).trans kills)).trans ee
    have k : len (J i) (S ⊔ sub R) ≤ v * θ * 2 := ((len_mono l le_sup_left ⟨θ, kills⟩).trans short).trans (by nlinarith [mul_pos v0 p])
    simp only [← inf_right_comm L _ (sub (C i))] at s
    simp only [relOf, Option.elim, sumIn, pow_unit]
    refine ((s.sup (.of_le (le_sup_of_le_right le_sup_left))).of_le_left inf_le_right).mono ?_
    grw [k]; simp only [div_eq_mul_inv] at p₃ ⊢; linarith

end RankTwoForms.Heights.Limit
