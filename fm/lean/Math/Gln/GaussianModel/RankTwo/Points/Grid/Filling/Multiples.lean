import Gln.GaussianModel.RankTwo.Points.Grid.LengthComparison
import Gln.GaussianModel.RankTwo.MainComponent.Grid.Defs
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Rank

noncomputable section
namespace RankTwoForms.Points.Grid
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset

variable {K : Lin} [Tensor K] [ValuedField K] {α : Type} {s : Finset α} {S : Set Site} {N : K.Sub Unit} {Y : K.Mod Unit} {A E : α → K.Sub Unit} {Θ x : ℝ}

theorem lenAt_perm [Countable α] (c : S.Countable) (e : ∀ k, On S (E k)) {g : Equiv.Perm Site} (n : On (Sᶜ ∩ g ⁻¹' Sᶜ) N) (a : ∀ k, On (Sᶜ ∩ g ⁻¹' Sᶜ) (A k)) :
    lenAt s Θ (lat (perm g N)) (fun k => E k ⊔ perm g (A k)) = lenAt s Θ (lat N) fun k => E k ⊔ A k := by
  obtain ⟨T, l, t, o⟩ := On.exists_countable_family (X := fun k : Option α => k.elim N A) (Option.rec n a)
  obtain ⟨f, x, y⟩ := Site.exists_glue₂ c t 1 g (Set.disjoint_right.2 fun _ m => (l m).1) (by simpa [Set.disjoint_right, -Set.mem_image_equiv] using fun _ m => (l m).2)
  have n : perm f N = perm g N := On.congr (o none) y
  have a (k) : perm f (A k) = perm g (A k) := On.congr (o (some k)) y
  rw [eq_comm, lenAt, ← len_move f]; simp [lenAt, On.fixed (e _) x, n, a]

theorem mul_lenAt_le (n : On S N) (a : ∀ k, On S (A k)) (y : Lies Sᶜ Y) (e : ∀ k, On Sᶜ (E k)) (le : ∀ k, A k ≤ N) (l : Y ≤ ball 0) (x : ℝ) :
    x * lenAt s 1 Y E ≤ lenAt s 1 (sub N ⊓ Y) (fun k => E k ⊔ A k) + ∑ k ∈ s, (x - exc N (A k))⁺ := by
  induction s using cons_induction with
  | empty => simp [lenAt]
  | cons k s _ ih =>
    have := ball_le_inf s 1 E; have := ball_le_inf s 1 fun k => E k ⊔ A k
    simp only [lenAt, inf_cons, inf_comm _ (s.inf _), sum_cons] at ih ⊢
    simp (disch := within) only [len_inf_eq]
    set I := Y ⊓ s.inf fun k => ball 1 ⊔ sub (E k)
    have i : Lies Sᶜ I := by unfold I; sites
    have b : I ≤ ball 0 := inf_le_of_left_le l
    have one : len I (ball 1 ⊔ sub (E k)) ≤ 1 := by simpa [lenAt] using lenAt_le (s := {k}) (E := E) b zero_le_one
    have step := len_mul_right (lat N ⊔ sub (A k)) I (ball 1 ⊔ sub (E k))
    rw [sup_mul_eq, sup_mul_eq, lat_mul, lat_mul, lat_sup_sub, sub_mul_eq, sub_mul_eq, Hom.map_sup, span_ball, top_sup_eq, inf_top_eq,
      len_sup_of_le (le_sup_of_le_right (sub.mono inf_le_left)), inf_sup_assoc_of_le _ (sub.mono (le k)), inf_comm _ (_ ⊔ _),
      len_inf_of_le inf_le_left, sup_assoc, ← Hom.map_sup] at step
    have mono := len_mono_left (X := sub N ⊓ I) (Y := sub N ⊓ Y ⊓ s.inf fun k => ball 1 ⊔ sub (E k ⊔ A k))
      (by rw [← inf_assoc]; exact inf_le_inf_left _ (inf_mono_fun fun _ _ => by gcongr; exact le_sup_left)) (ball 1 ⊔ sub (E k ⊔ A k))
    nlinarith [le_posPart (x - exc N (A k)), posPart_nonneg (x - exc N (A k)), len_nonneg I (ball 1 ⊔ sub (E k))]

end RankTwoForms.Points.Grid

namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Points.Grid

variable {K : Lin} [Tensor K] [ValuedField K] {P Ω : Type} {w : Weight P} {G : Grids K w} {X V : Samp K P} {a b a' b' η η' x : ℝ}

theorem Grid.len_van_eq_lenAt (C : Grid K P Ω) (Y A ω s t Θ) : ValuedField.len Y (C.van A ω s t Θ) =
    lenAt (s ×ˢ t) Θ Y fun k => (C.cone ω).ker k.1 k.2 ⊔ A (C.pt ω k.1 k.2) := by rw [Points.Grid.lenAt, inf_product_left]; rfl

@[fun_prop] theorem bdd_lenAt_lat {α : Type} (s : Finset α) (N : K.Sub Unit) (E : Ω → α → K.Sub Unit) : Bdd fun ω => lenAt s 1 (lat N) (E ω) :=
  .of_mem fun _ => ⟨lenAt_nonneg, lenAt_le (lat_le_ball N) zero_le_one⟩

namespace Grids

theorem fills_samp_iff {N : K.Sub Unit} {A : P → K.Sub Unit} [HasLim A] : G.Fills (sampledSystem₂ N A) a b η ↔ ∀ᶠ C in G.filter, ∀ s t,
    C.ρ.mass s ≤ a ∨ #s ≤ 1 → C.γ.mass t ≤ b ∨ #t ≤ 1 → (1 - η) * (#s * #t * C.μ * w (sampledSystem₂ N A).rank) ≤
      G.mean fun ω => lenAt (s ×ˢ t) 1 (lat N) fun k => (C.cone ω).ker k.1 k.2 ⊔ N ⊓ A (C.pt ω k.1 k.2) := by
  obtain ⟨g, e, k⟩ := Samp.exists_perm N A
  obtain ⟨S, c, n, o⟩ := exists_common_sites N A
  refine Filter.eventually_congr ?_
  filter_upwards [G.off c, G.off (c.image g)] with C d d'
  congr! 7 with s t _ _ ω
  have z := (C.cone ω).on_ker
  have i : S ⊆ C.sitesᶜ ∩ g ⁻¹' C.sitesᶜ := Set.subset_inter d.subset_compl_left (Set.image_subset_iff.1 d'.subset_compl_left)
  rw [C.len_van_eq_lenAt, e, k]; exact lenAt_perm C.countable (fun _ => z ..) (On.mono n i) fun _ => On.mono ((On S).inf n (o _)) i

theorem Fills.mono (h : G.Fills X a b η) (l : a' ≤ a) (l' : b' ≤ b) (e : η ≤ η') : G.Fills X a' b' η' := Filter.Eventually.mono h fun C h s t p q =>
  have := C.pos; have := w.nonneg (f := X.rank) (by simp)
  le_trans (by gcongr) (h s t (p.imp_left (·.trans l)) (q.imp_left (·.trans l')))

theorem Fills.mul [w.IsMean] (h : G.Fills V a b η) (r : X.HasRank w x) : G.Fills (X * V) a b η := by
  have m : w X.rank = x := by simp [r.mean_eq]
  have p : 0 ≤ x := m ▸ w.nonneg (by simp)
  have rank : w (X * V).rank = x * w V.rank := by
    rw [← sub_eq_zero, ← abs_nonpos_iff, ← w.const_mul, ← w.map_sub, ← Samp.hasRank_iff.1 r]
    refine w.abs_le.trans (w.mono fun z => ?_)
    grw [Samp.rank_mul, ← sub_mul, abs_mul, abs_of_nonneg (a := V.rank z) (by simp), Samp.rank_le_one (X := V), mul_one]
  obtain ⟨N, A, S, c, -, n, o, l, rfl⟩ := X.exists_off Set.countable_empty
  obtain ⟨M, B, T, c', d, n', o', l', rfl⟩ := V.exists_off c
  have := HasLim.of_on c o; have := HasLim.of_on c' o'
  rw [sampled_mul_of_disjoint d n o n' o'] at rank ⊢; rw [fills_samp_iff] at h ⊢
  filter_upwards [h, G.off c, G.law] with C h off law s t u v
  have z (ω) := (C.cone ω).on_ker
  have null (k : C.ρ × C.γ) : (G.mean fun ω => (x - exc N (A (C.pt ω k.1 k.2)))⁺) = 0 :=
    (law _ _ (fun z => (x - exc N (A z))⁺) (by fun_prop)).trans (by simpa [Samp.RankGE, Samp.shortfall] using r.ge)
  have main (ω) := mul_lenAt_le (s := s ×ˢ t) (Y := lat M) (E := fun k => (C.cone ω).ker k.1 k.2 ⊔ M ⊓ B (C.pt ω k.1 k.2)) n
    (fun k => o (C.pt ω k.1 k.2)) (by sites) (fun k => by have := z ω k.1 k.2; sites) (fun _ => l _) (lat_le_ball M) x
  rw [inf_comm (sub N), lat_inf_sub, inf_comm M N] at main; have main := G.mean.mono main
  simp only [Weight.const_mul, Weight.map_add, Weight.map_sum, null, sum_const_zero, add_zero] at main
  refine le_trans (by grw [← h s t u v, rank]; apply le_of_eq; ring) (main.trans ?_)
  refine G.mean.mono fun ω => len_mono_right _ (inf_mono_fun fun k _ => ?_) (within_inf (lat_le_ball _))
  dsimp only; rw [inf_of_le_right (l' _), sup_assoc, sup_comm (B _)]; gcongr; exact inf_le_right

end Grids
end RankTwoForms.Component
