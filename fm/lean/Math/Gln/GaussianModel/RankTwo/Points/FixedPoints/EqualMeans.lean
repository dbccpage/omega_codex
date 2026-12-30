import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import Gln.GaussianModel.MaassForms.RichFields.Specialisation
import Gln.GaussianModel.RankTwo.Points.Rows.DiscModule

noncomputable section
namespace RankTwoForms.Points.Fixed
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset
variable {K : Lin} [Tensor K] [ValuedField K] {ι α β : Type} [Finite ι] [Fintype α] [Fintype β] {S T : Set Site} {θ : ℝ} {n : ℕ} {P : K.Sub Unit}
  {Y Z : K.Mod ι}

abbrev van (θ : ℝ) (B : β → K.Sub ι) : K.Mod ι := univ.inf fun a => ball θ ⊔ sub (B a)

def rankOn (θ : ℝ) (P : K.Sub Unit) (E A : β → K.Sub Unit) : ℝ := exc (redMod θ P) (univ.inf fun a => redMod θ (E a ⊔ A a))

theorem ball_le_van (B : β → K.Sub ι) : ball θ ≤ van θ B := Finset.le_inf fun _ _ => le_sup_left

theorem within_van (h : Y ≤ ball 0) (B : β → K.Sub ι) : Y ≲ van θ B := (within_ball h θ).trans_le (ball_le_van B)

theorem fibMod_van (p : 0 < θ) (B : β → K.Sub ι) : fibMod θ (van θ B) = univ.inf fun a => redMod θ (B a) := by
  rw [van]
  induction (univ : Finset β) using Finset.cons_induction with
  | empty => simp
  | cons a s _ h => rw [inf_cons, inf_cons, fibMod_inf le_sup_left, h, sup_comm, fibMod_sup_ball, fibMod_sub]

theorem rankOn_eq (p : 0 < θ) (E A : β → K.Sub Unit) : rankOn θ P E A = len (lat P) (van θ fun a => E a ⊔ A a) / θ := by
  rw [rankOn, ← fibMod_van p, ← fibMod_sub, excess_fibMod, sup_eq_left.2 (ball_le_van _), lat]

theorem rankOn_perm (g) (E A : β → K.Sub Unit) : rankOn θ (perm g P) (fun a => perm g (E a)) (fun a => perm g (A a)) = rankOn θ P E A := by
  rw [rankOn, rankOn, ← (perm g).excess_hom_eq (X := redMod θ P)]
  simp [← Galois.Point.map_perm, -Emb.excess_hom_eq]

theorem len_jets {E : K.Sub Unit} (p : On S P) (e : On S E) (o : 0 < θ) (l : exc (redMod θ P) (redMod θ E) = 1 - rk E) (y : Lies Sᶜ Y) (z : Lies Sᶜ Z)
    (i : Y ≤ ball 0) (w : ball θ ≤ Z) : len (lat P • Y) (Z ⊔ sub (E.pow ι)) = (1 - rk E) * len Y Z := by
  have s : span Z = ⊤ := top_unique (by grw [← w, span_ball])
  have top : fibMod θ ⊤ ≤ fibMod θ (lat P ⊔ sub E) := by
    have := Rows.excess_sup_eq₂ ⊤ (redMod θ P) (redMod θ E)
    rw [l, top_sup_eq, excess_of_ge₂ le_top] at this
    simpa [fibMod_sup] using this
  have onto : lat P ⊔ sub E = lat ⊤ ⊔ sub E := le_antisymm (by gcongr; simp) (by
    simpa [fib_eq_top] using fib_le_of_le_sup_ball ((fibMod_le_fibMod_iff o).1 top) o)
  have h := len_smul_right (lat P ⊔ sub E) Y Z
  nth_rw 2 3 [onto] at h
  rwa [sup_smul_eq, sup_smul_eq, sub_smul_eq, sub_smul_eq, s, top_inf_eq, len_sup_of_le (le_sup_of_le_right (sub_le_sub_iff_le.2 inf_le_right)),
    lat_sup_sub, lat_top, ball_smul, twist_zero, show exc ⊤ E = 1 - rk E by simp [excess_eq_rank_sub_rank_inf₂]] at h

theorem rankOn_le {E A B : β → K.Sub Unit} (e : ∀ a, On S (E a)) (x : ∀ a, On Sᶜ (A a)) (y : ∀ a, On Sᶜ (B a)) :
    rankOn θ P E B ≤ rankOn θ P E A + ∑ a, (1 - rk (E a)) * exc (A a) (B a) := by
  grw [rankOn, rankOn, excess_triangle₄ _ (univ.inf fun a => redMod θ (E a ⊔ A a)), Rows.exc_inf_le_sum₂ _ (univ.inf _)]
  gcongr with a m
  grw [inf_le m]
  exact ((redMod θ).excess_spec_le ..).trans_eq (by
    simpa [sup_comm, mul_comm] using GaussianFoundations.excess_sup_pow₂ (Indep.symm ⟨S, e a, x a⟩) (Indep.symm ⟨S, e a, y a⟩))

structure Nodes (S : Set Site) (θ : ℝ) (P : K.Sub Unit) (E : Bool × Fin n → K.Sub Unit) : Prop where
  on_P : On S P
  on_E (a) : On S (E a)
  rk_P : rk P = 1 / 2
  rk_E (a) : rk (E a) = 1 - 1 / (2 * n)
  excessInfEq (b) (s : Finset (Fin n)) : exc (redMod θ P) (s.inf fun a => redMod θ (E (b, a))) = #s / (2 * n)

namespace Nodes
variable {E : Bool × Fin n → K.Sub Unit} (h : Nodes S θ P E)
include h

protected theorem perm (g : Equiv.Perm Site) : Nodes (g '' S) θ (perm g P) fun a => perm g (E a) :=
  ⟨On.image h.on_P g, fun a => On.image (h.on_E a) g, by simp [h.rk_P], by simp [h.rk_E], fun b s => by
    rw [← h.excessInfEq b s, ← (perm g).excess_hom_eq (X := redMod θ P)]; simp [← Galois.Point.map_perm, -Emb.excess_hom_eq]⟩

variable (p : 0 < θ) (pos : 0 < n)
include p pos

theorem len_van (b) {B : Fin n → K.Sub ι} (o : ∀ a, On Sᶜ (B a)) (y : Lies Sᶜ Y) (i : Y ≤ ball 0) :
    len (lat P • Y) (van θ fun a => B a ⊔ (E (b, a)).pow ι) = (∑ a, len Y (ball θ ⊔ sub (B a))) / (2 * n) := by
  have := h.on_P
  have u : lat P • Y ≤ ball 0 := (smul_le_self (lat_le_ball P)).trans i
  have one (a) {Z} (z : Lies Sᶜ Z) (w : ball θ ≤ Z) : len (lat P • Y) (Z ⊔ sub ((E (b, a)).pow ι)) = len Y Z / (2 * n) := by
    rw [len_jets h.on_P (h.on_E _) p (by simpa [h.rk_E] using h.excessInfEq b {a}) y z i w, h.rk_E]; ring
  have two (a) : len (lat P • Y) (ball θ ⊔ sub (B a ⊔ (E (b, a)).pow ι)) = len Y (ball θ ⊔ sub (B a)) / (2 * n) := by
    rw [Hom.map_sup, ← sup_assoc, one a (by have := o a; sites) le_sup_left]
  rw [sum_div]
  refine le_antisymm ((len_finsetInf_le _ _ _).trans (by simp only [two, le_rfl])) ?_
  have bot : fibMod θ (van θ (fun a => E (b, a)) ⊓ sub P) = ⊥ := by
    rw [fibMod_inf (ball_le_van _), fibMod_van p, inf_comm]
    simpa [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, h.rk_P, show (n : ℝ) / (2 * n) = 2⁻¹ by field_simp] using h.excessInfEq b univ
  have none : len (lat P • Y) (van θ fun a => (E (b, a)).pow ι) = len (lat P • Y) (lat P • ball θ) := by
    refine len_congr_right (le_antisymm (le_inf inf_le_left fun x m => ?_) (inf_le_inf_left _ ((smul_le_self (lat_le_ball P)).trans (ball_le_van _))))
    have a (k) := mem_pow.1 (smul_le_pow (I := lat P) i (by sites) m.1) k
    rw [smul_ball_eq, twist_lat]
    refine mem_pow.2 fun k => ⟨(a k).1, (fibMod_eq_bot p).1 bot ⟨⟨mem_finsetInf.2 fun j o => ?_, (a k).1⟩, (a k).2⟩⟩
    exact mem_pow.1 (show x ∈ (ball θ ⊔ sub (E (b, j))).pow ι by rw [pow_sup]; simpa using mem_finsetInf.1 m.2 j o) k
  have le (a) : ball θ ⊔ sub ((E (b, a)).pow ι) ≤ ball θ ⊔ sub (B a ⊔ (E (b, a)).pow ι) := by gcongr; exact le_sup_right
  rw [len_eq_of_le_right _ (inf_mono_fun fun a _ => le a) (within_van u _), len_smul_right (lat P) Y (ball θ), fibreRank_lat, h.rk_P] at none
  have := (len_finsetInf_le univ (lat P • Y ⊓ van θ fun a => B a ⊔ (E (b, a)).pow ι) fun a => ball θ ⊔ sub ((E (b, a)).pow ι)).trans <| sum_le_sum fun a m =>
    (len_mono_left (inf_le_inf_left _ (inf_le m)) _).trans_eq (eq_sub_of_add_eq' (len_eq_of_le_right _ (le a)).symm)
  simp only [two, one _ (lies_ball _ θ) le_rfl, sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul] at this
  linarith [show n * (len Y (ball θ) / (2 * n)) = len Y (ball θ) / 2 by field_simp]

theorem sum_le {A : α → Bool × Fin n → K.Sub Unit} (o : ∀ j a, On Sᶜ (A j a)) (r : ∀ j a, rk (A j a) = 1 / 2) {X : (K.Red θ).Sub _} (x : On Sᶜ X) (b b') :
    (∑ a, exc X (redMod θ (.sigma (A · (b, a))))) / n - (∑ a, exc X (redMod θ (.sigma (A · (b', a))))) / n ≤ 2 * ∑ j, (rankOn θ P E (A j) - 1 / 4) := by
  have := h.on_P; have y := (lies_raiseMod X).2 x
  let B (a) : K.Sub _ := .sigma (A · a)
  let V (b) := van θ fun a => B (b, a) ⊔ (E (b, a)).pow _
  have v (b) : ball θ ≤ V b := ball_le_van _
  have l : lat P • raiseMod X ≤ lat P • ball 0 := smul_le_right (raiseMod_le_ball X)
  have u : lat P • (ball 0 : K.Mod (Σ _ : α, Unit)) ≤ ball 0 := smul_le_self (lat_le_ball P)
  have e (X : (K.Red θ).Sub _) (x : On Sᶜ X) (b) : len (lat P • raiseMod X) (V b) = θ / 2 * ((∑ a, exc X (redMod θ (B (b, a)))) / n) := by
    rw [h.len_van p pos b (fun _ => Class.sigma _ fun _ => o ..) ((lies_raiseMod X).2 x) (raiseMod_le_ball X)]
    conv_rhs => rw [← fibMod_raiseMod X]
    simp only [← fibMod_sub, excess_fibMod _ _ p, inf_eq_left.2 (raiseMod_le_ball X), sup_comm (ball θ), ← sum_div, B]; field_simp
  have top := e ⊤ (Class.top _) b'
  have rank (a) : exc ⊤ (redMod θ (B a)) = Fintype.card α / 2 := by simp [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, B, r]; ring
  simp only [raiseMod_top, rank, sum_const, card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ (show (n : ℝ) ≠ 0 by positivity)] at top
  have both : len (lat P • ball 0) (V b' ⊓ V b) ≤ θ * ∑ j, rankOn θ P E (A j) := by
    simp only [rankOn_eq p, ← sum_div, mul_div_cancel₀ _ p.ne']
    have s : (Lin.Sub.sigma fun j => van θ fun a => E a ⊔ A j a) = van θ fun a => B a ⊔ (E a).pow _ := by
      have this (a) : ball θ ⊔ sub (B a ⊔ (E a).pow _) = .sigma fun j => ball θ ⊔ sub (E a ⊔ A j a) := by
        rw [show (E a).pow (Σ _ : α, Unit) = .sigma fun _ => E a by ext; simp [Sigma.forall, Unique.forall_iff], sup_comm (B a)]
        simp [B, sigma_sup]
      simp only [van, this]; ext; simp only [Lin.Sub.mem_sigma, mem_finsetInf]; tauto
    rw [← len_sigma _ _ fun _ => within_van (lat_le_ball _) _, s, show Lin.Sub.sigma (fun _ : α => lat P) = lat P • ball 0 by ext; simp [Sigma.forall, Unique.forall_iff]]
    exact len_mono_right _ (le_inf (Finset.le_inf fun _ _ => inf_le (mem_univ _)) (Finset.le_inf fun _ _ => inf_le (mem_univ _))) (within_van u _)
  have := v b; have := v b'; have := l.trans u
  have key := len_mono_right (lat P • raiseMod X) (inf_le_right : V b' ⊓ V b ≤ _)
  rw [len_inf_eq .., e X x, e X x] at key
  rw [len_inf_eq .., top] at both
  have := len_mono_left (inf_le_inf_right (V b') l) (V b)
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  exact le_of_mul_le_mul_left (by linarith) p

theorem abs_le {A : α → Bool × Fin n → K.Sub Unit} (s : S.Countable) (t : T.Countable) (d : Disjoint S T) (o : ∀ j a, On T (A j a))
    (r : ∀ j a, rk (A j a) = 1 / 2) (c : α → Equiv.Perm Site) (X : (K.Red θ).Sub _) :
    |(∑ a, exc X (redMod θ (.sigma fun j => perm (c j) (A j (true, a))))) / n - (∑ a, exc X (redMod θ (.sigma fun j => perm (c j) (A j (false, a))))) / n| ≤
      2 * ∑ j, (rankOn θ P E (A j) - 1 / 4) := by
  obtain ⟨U, u, x⟩ := exists_on X
  obtain ⟨g, off⟩ := Site.exists_disjoint s (u.union (Set.countable_iUnion fun j => t.image (c j)))
  simp only [Set.disjoint_union_left, Set.disjoint_iUnion_left] at off
  have e (j) : rankOn θ (perm g P) (fun a => perm g (E a)) (fun a => perm (c j) (A j a)) = rankOn θ P E (A j) := by
    obtain ⟨k, a, b⟩ := Site.exists_glue₂ s t g (c j) d (off.2 j).symm
    simp only [← rankOn_perm k E, On.congr h.on_P a, On.congr (h.on_E _) a, On.congr (o ..) b]
  have := (h.perm g).sum_le p pos (A := fun j a => perm (c j) (A j a)) (fun j a => On.compl (On.image (o j a) _) (off.2 j).symm) (by simp [r])
    (On.compl x off.1.symm)
  simp only [e] at this
  exact abs_sub_le_iff.2 ⟨this .., this ..⟩

end Nodes
end RankTwoForms.Points.Fixed
