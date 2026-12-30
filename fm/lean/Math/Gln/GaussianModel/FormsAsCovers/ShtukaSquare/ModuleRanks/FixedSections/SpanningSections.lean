import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.GeneratorTerms
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.SectionSequencesSample
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.ExteriorProduct
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Different.Towers

set_option maxHeartbeats 800000
noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True Steady
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span subset_span span_le)
open UltraPower (diag)
open scoped ENNReal

def Stencil.eqn {R R₂ : Type} [Sections R] [Ring R₂] {k} (P : Stencil R k) (y x : R → R₂) (r : Fin k) : R₂ := ∑ i, y (od (P.q r i)) * x (od (ev (P.c r i)))

namespace Fixed
variable {K F ι : Type} [OpField K] [OpField F] [Consts K F] [Fintype ι] {d : ℕ} {η : ℝ}

theorem terms_copy {σ : Type} [Fintype σ] {X : Tower K F late σ d} {a} {N : ℕ → Set F} (h : X.Terms late a N) (g : ℕ → 𝔖) : X.Terms late a fun n => (g n • ·) '' N n :=
  fun _ _ p q => by simpa only [excess_tens_copy] using h p q

theorem terms_move {σ : Type} [Fintype σ] {X : Tower K F late σ d} {a} {N : ℕ → Set F} (h : X.Terms late a N) (fin : ∀ n, (N n).Finite) (J) : X.Terms late a fun n => move J '' N n := by
  choose g e using fun n => exists_move_on J (fin n).countable
  simpa only [image_congr (e _)] using terms_copy h g

variable (X : Polarised K Unit d) (X₂ : Tower K F late (Fin 2) d) (y x : X.F →ₒ F)
local notation "𝐲" => UltraPower.map late y
local notation "𝐱" => UltraPower.map late x

structure IsProd : Prop where
  const (c : K) : x (emb K X.F c) = emb K F c
  pad (t i) : X₂.pad t i = tens (y '' X.tower.pad (fun _ => t 0) i) (x '' X.tower.pad (fun _ => t 1) i)
  mem {t : Fin 2 → ℚ} {s s' : X.Lim} : s ∈ sec X.Lim (t 0) → s' ∈ sec X.Lim (t 1) → 𝐲 s * 𝐱 s' ∈ X₂.𝒜 (real t)

namespace IsProd
variable {X X₂ y x} (h : IsProd X X₂ y x) {D : Fin 2 → ℚ} {w : ℚ}
include h

theorem sum_mem {q c : ι → X.Lim} (a : ∀ l, q l ∈ sec X.Lim (D 0)) (b : ∀ l, c l ∈ sec X.Lim (D 1)) : ∑ l, 𝐲 (od (q l)) * 𝐱 (od (ev (c l))) ∈ X₂.𝒜 (real D) :=
  AddSubgroup.sum_mem _ fun l _ => h.mem (Image.move_mem _ (a l)) (Image.move_mem _ (Image.move_mem _ (b l)))

theorem split {a : ι → X.F} {z : F} {σ σ' u : X.Lim} {q c : ι → X.Lim} (m : σ ∈ sec X.Lim w) (m' : σ' ∈ sec X.Lim w) (i : IsUnit σ) (i' : IsUnit σ') (small : ‖u‖ ≤ η / 2)
    (hq : ∀ l, u ∣ ev (diag late (ev (a l))) * od σ - q l) (hc : ‖ev (diag late z) * 𝐱 (od σ') - ∑ l, 𝐲 (ev (diag late (a l))) * 𝐱 (c l)‖ ≤ η / 2) :
    ∃ τ ∈ X₂.𝒜 (real fun _ => w), IsUnit τ ∧ ‖move ((even.trans even).trans odd) (diag late z) * τ - ∑ l, 𝐲 (od (q l)) * 𝐱 (od (ev (c l)))‖ ≤ η := by
  have comm (s) : Commute (𝐱 (od (ev s))) (𝐲 (od (od σ))) := by simpa only [map_oddEmbedding, map_ev] using (commute_evenEmbedding_oddEmbedding (𝐱 s) (𝐲 σ)).map od
  refine ⟨𝐲 (od (od σ)) * 𝐱 (od (ev (od σ'))), h.mem (Image.move_mem _ (Image.move_mem _ m)) (Image.move_mem _ (Image.move_mem _ (Image.move_mem _ m'))),
    (((i.map od).map od).map _).mul ((((i'.map od).map ev).map od).map _), ?_⟩
  obtain ⟨v, e⟩ := Finset.dvd_sum (s := .univ) fun l _ => (map_dvd 𝐲 (map_dvd od (hq l))).mul_right (𝐱 (od (ev (c l))))
  rw [← norm_hom ev, ← norm_hom od] at hc
  refine le_of_eq_of_le (congrArg _ ?_) ((norm_add_le_of_le ((rank_mul_le_left _ (𝐲 (od (od σ)))).trans hc) ((rank_mul_le_left (𝐲 (od u)) v).trans
    (((norm_hom (𝐲).toRingHom _).trans (norm_hom od u)).trans_le small))).trans_eq (add_halves η))
  rw [← e, ← move_move', ← move_move', ← (comm _).eq]
  simp only [map_sub, map_mul, map_sum, sub_mul, Finset.sum_mul, Finset.sum_sub_distrib, ← (comm _).right_comm]
  simp only [map_oddEmbedding, map_ev, sub_add_sub_cancel, mul_assoc]; rfl

theorem exists_sum {i} {z : F} {g : 𝔖} (m : z ∈ span Kᵐᵒᵖ ((g • ·) '' X₂.pad D i)) : ∃ (n : ℕ) (a b : Fin n → X.F) (c : Fin n → K),
    (∀ l, a l ∈ (g • ·) '' (ev '' X.tower.pad (fun _ => D 0) i) ∧ b l ∈ (g • ·) '' (od '' X.tower.pad (fun _ => D 1) i)) ∧ (∀ l l', b l ⫫ a l') ∧
      z = ∑ l, y (a l) * x (b l * emb K X.F (c l)) := by
  obtain ⟨n, c, f, rfl⟩ := Submodule.mem_span_set'.1 m
  have this (l) : ∃ a ∈ X.tower.pad (fun _ => D 0) i, ∃ b ∈ X.tower.pad (fun _ => D 1) i, (f l).1 = y (g • ev a) * x (g • od b) := by
    obtain ⟨_, m, e⟩ := (f l).2
    obtain ⟨_, ⟨_, ⟨a, i, rfl⟩, rfl⟩, _, ⟨_, ⟨b, j, rfl⟩, rfl⟩, rfl⟩ := h.pad .. ▸ m
    exact ⟨a, i, b, j, by simp only [← e, smul_mul', map_smul, map_ev, map_oddEmbedding]⟩
  choose a i b j e using this
  exact ⟨n, _, _, (c · |>.unop), fun l => ⟨⟨_, ⟨_, i l, rfl⟩, rfl⟩, _, ⟨_, j l, rfl⟩, rfl⟩, fun _ _ => ((lies_ev _).apart (lies_range_odd_oddEmbedding _) disjoint_halves).symm.smul g,
    Finset.sum_congr rfl fun l _ => by rw [smul_eq, e, map_mul, h.const, mul_assoc]⟩

variable [NeZero d] [Serves K F] {𝔞 : Set ((Fin 2 → ℚ) × UltraPower F late)} (tight : IsTight X₂ 𝔞) {𝓔 : Finset (Fin 2 → ℚ)} {r : ℝ≥0∞} {B : ℚ}
include tight

theorem exists_polynomials {f : ι → (Fin 2 → ℚ) × UltraPower F late} (mem : ∀ i, f i ∈ 𝔞) (pos : ∀ i, 0 ≤ (f i).1) (lt : ∀ E ∈ 𝓔, gap X₂ 𝔞 f E < r) :
    ∃ g : ι → (Fin 2 → ℚ) × UltraPower F late, (∀ E ∈ 𝓔, gap X₂ 𝔞 g E < r) ∧ ∀ i, (0 ≤ (g i).1 ∧ (g i).1 0 ≤ (f i).1 0 + 2) ∧ ∀ᶠ k in atTop, ∃ q c : Fin k → X.Lim,
      (∀ l, q l ∈ sec X.Lim ((g i).1 0)) ∧ (∀ l, c l ∈ sec X.Lim ((g i).1 1)) ∧ ∑ l, 𝐲 (od (q l)) * 𝐱 (od (ev (c l))) = (g i).2 := by
  obtain ⟨w, w0, narrow, w1⟩ := ((𝓔.eventually_all.2 fun E m => eventually_narrow ((tight.gap_move even).trans_lt (lt E m))).and (eventually_lt_nhds one_pos)).exists_gt
  have p (i) : Pos ((f i).1 + fun _ => w) := fun j => add_pos_of_nonneg_of_pos (pos i j) w0
  choose τ unit z idx g terms demand sample using fun i => exists_samples (X := X₂) (α := Fin 2 × {t : Unit → ℚ // Pos t} × ℕ)
    (fun a => X.tower.mul (a := fun _ => (f i).1 a.1 + w) (fun _ => p i _) a.2.1.2 (Nat.one_div_pos_of_nat (n := a.2.2))) (tight.mem (mem i)) (w := fun _ => w) fun _ => w0
  obtain ⟨v, v0, step, v1⟩ := ((tight.step ((even.trans even).trans odd) fun E m => narrow E m τ unit).and (eventually_lt_nhds one_pos)).exists_gt
  refine (step (fun i s => ∀ᶠ k in atTop, ∃ q c : Fin k → X.Lim, (∀ l, q l ∈ sec X.Lim ((f i).1 0 + w + v : ℚ)) ∧ (∀ l, c l ∈ sec X.Lim ((f i).1 1 + w + v : ℚ)) ∧
    ∑ l, 𝐲 (od (q l)) * 𝐱 (od (ev (c l))) = s) z terms fun i η η0 => ?_).elim fun s k =>
      ⟨_, k.2, fun i => ⟨⟨fun j => (add_pos (p i j) v0).le, show (f i).1 0 + w + v ≤ _ by linarith⟩, k.1 i⟩⟩
  have pads (j J) := terms_copy (terms_move (X := X.tower) (a := fun _ => (f i).1 j + w) (N := fun m => X.tower.pad (fun _ => (f i).1 j + w) (idx i m))
    (fun t ε pt q => let ⟨n, l⟩ := exists_nat_one_div_lt q; (demand i (j, ⟨t, pt⟩, n)).mono fun _ h => h.mono fun _ h => h.trans l.le) (fun _ => X.tower.finite ..) J) (g i)
  have fin (t J m) := ((X.tower.finite t (idx i m)).image (move J)).image (g i m • ·)
  filter_upwards [sample i, (terms_move (pads 0 even) (fin _ _) even).exact (w := fun _ => v) (fun _ => (fin ..).image _) (fun _ => v0) (fun _ => add_pos (p i 0) v0) (half_pos η0),
    (pads 1 odd).exact (w := fun _ => v) (fin _ _) (fun _ => v0) (fun _ => add_pos (p i 1) v0) (half_pos η0)] with m sample ⟨σ, mσ, iσ, u, nu, hq⟩ ⟨σ', mσ', iσ', u', nu', hc⟩
  obtain ⟨n, a, b, e, pad, apart, eq⟩ := h.exists_sum sample
  choose q mq hq using fun l => hq _ ⟨_, (pad l).1, rfl⟩
  choose c mc hc using fun l => hc _ (pad l).2
  obtain ⟨γ, fix, off⟩ := Apart.exists_copy (x := fun l => ev (diag late (b l)) * od σ') (z := fun l => ev (diag late (a l))) (pi_apart.2 fun l => Apart.symm <| pi_apart.2 fun l' => by
    obtain ⟨π, e⟩ := exists_move_on even (to_countable {diag late (b l), diag late (a l')})
    obtain ⟨S, o, o'⟩ := apart l l'
    exact (Apart.mul (congr($(e _ (.inl rfl)) ⫫ $(e _ (.inr rfl))).mpr (Apart.smul π ⟨S, (diag late).lies_iff.2 o, (diag late).lies_iff.2 o'⟩))
      ((lies_ev _).apart (lies_range_odd_oddEmbedding _) disjoint_halves).symm).symm) u'
  let c' l := γ • c l * ev (diag late (emb K X.F (e l)))
  have mc' (l) : c' l ∈ sec X.Lim ((f i).1 1 + w + v : ℚ) := by
    simpa only [add_zero] using! mul_mem_sec (Image.copy_mem (R := X.Lim) (a := ((f i).1 1 + w + v : ℚ)) γ (mc l))
      (Image.move_mem even (const_mem (R := X.Lim) (c := diag late (emb K X.F (e l))) ⟨diag late (e l), emb_mk _⟩))
  obtain ⟨τ, mτ, iτ, near⟩ := h.split (a := a) (z := z i m) (c := c') (w := v) mσ mσ' iσ iσ' nu hq (by
    have dvd (l) : 𝐱 (γ • u') ∣ 𝐲 (ev (diag late (a l))) * 𝐱 (ev (diag late (b l)) * od σ' - γ • c l) * 𝐱 (ev (diag late (emb K X.F (e l)))) := by
      obtain ⟨v, e⟩ := hc l
      obtain ⟨S, o, o'⟩ := off.symm.apply l
      rw [← show γ • (ev (diag late (b l)) * od σ') = _ from congrFun fix l, ← smul_sub, e, smul_mul', map_mul 𝐱,
        (Apart.commute ⟨S, (𝐲).lies_iff.2 o, (𝐱).lies_iff.2 o'⟩).left_comm]
      exact (dvd_mul_right ..).mul_right _
    obtain ⟨s, k⟩ := Finset.dvd_sum (s := .univ) fun l _ => dvd l
    refine le_of_eq_of_le (congrArg _ (.trans ?_ k)) ((rank_mul_le_left ..).trans (((norm_hom (𝐱).toRingHom _).trans (rank_smul ..)).trans_le nu'))
    rw [eq, map_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_assoc _ (𝐱 _), ← map_mul 𝐱, sub_mul, ← (commute_evenEmbedding_oddEmbedding ..).right_comm]
    simp only [c', map_mul, map_sub, map_ev, UltraPower.map_diag, mul_sub, mul_assoc])
  refine ⟨τ, mτ, iτ, _, h.sum_mem mq mc', (eventually_ge_atTop n).mono fun k le => ?_, near⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  exact ⟨Fin.append q 0, Fin.append c' 0, Fin.addCases (by simpa only [Fin.append_left] using! mq) (by simp), Fin.addCases (by simpa only [Fin.append_left] using mc') (by simp),
    by simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply, map_zero, mul_zero, Finset.sum_const_zero, add_zero]⟩

theorem exists_stencil (ne : 𝔞.Nonempty) (deg : ∀ p ∈ 𝔞, 0 ≤ p.1 ∧ p.1 0 ≤ B) (𝓔 : Finset (Fin 2 → ℚ)) (pos : 0 < r) : ∃ k, ∀ η > 0, ∃ P : Stencil X.Lim k,
    P.IsFixed (range (diag late)) η ∧ (∀ i, P.deg i ∈ Icc 0 (B + 3)) ∧ ∀ E ∈ 𝓔, gap X₂ 𝔞 (fun i => (![P.deg i, P.deg' i], P.eqn 𝐲 𝐱 i)) E < r := by
  obtain ⟨S, lt, mem⟩ := ((𝓔.eventually_all.2 fun E _ => tight.eventually_finset E pos).and (eventually_ge_atTop {⟨_, ne.some_mem⟩})).exists
  have : Nonempty S := ⟨_, Finset.singleton_subset_iff.1 mem⟩
  obtain ⟨g, lt, all⟩ := h.exists_polynomials tight (fun p : S => p.1.2) (fun p => (deg _ p.1.2).1) lt
  obtain ⟨k, poly, le⟩ := ((eventually_all.2 (all · |>.2)).and (eventually_ge_atTop (Fintype.card S))).exists
  obtain ⟨j⟩ := Embedding.nonempty_of_card_le (le.trans (Fintype.card_fin k).ge)
  obtain ⟨j, onto⟩ : ∃ j : Fin k → S, Surjective j := ⟨_, invFun_surjective j.injective⟩
  choose q c mq mc eq using fun i => poly (j i)
  choose a ea using fun i l => UltraPower.mk_surjective late (q i l)
  choose b eb using fun i l => UltraPower.mk_surjective late (c i l)
  refine ⟨k, fun ε ε0 => ?_⟩
  obtain ⟨v, v0, step, v1, vε⟩ := ((tight.step (f := (g <| j ·)) (r := r) ((even.trans even).trans odd) fun E m => by
    rw [gap, show multiples X₂ (g <| j ·) E = multiples X₂ g E from onto.iSup_comp fun i => X₂.im (g i).2 (real (E - (g i).1))]; exact lt E m).and <|
    (eventually_lt_nhds one_pos).and ((Rat.continuous_coe_real.tendsto 0).eventually_le_const (u := ε) (by simpa))).exists_gt
  obtain ⟨s, good, near⟩ := step (fun i s => ∃ q c : Fin k → X.Lim, (∀ l, q l ∈ sec X.Lim ((g (j i)).1 0 + v : ℚ)) ∧ (∀ l, c l ∈ sec X.Lim ((g (j i)).1 1 + v : ℚ)) ∧
      ∑ l, 𝐲 (od (q l)) * 𝐱 (od (ev (c l))) = s ∧ ∃ σ ∈ sec X.Lim v, IsUnit σ ∧ ∀ l, ∃ a ∈ range (diag late), ‖ev a * od σ - q l‖ ≤ ε)
    (fun i => ∑ l, (fun m => y (od (a i l m))) * fun m => x (od (ev (b i l m))))
    (fun i => by simp only [← eq, ← ea, ← eb, ev_mk, oddEmbedding_mk, UltraPower.map_mk, map_sum, map_mul]) fun i η η0 => by
      have p (l) : Pos ((fun _ : Unit => (g (j i)).1 l) + fun _ => v) := fun _ => add_pos_of_nonneg_of_pos ((all _).1.1 l) v0
      obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt (half_pos η0) k
      filter_upwards [(Tower.terms_range fun l => Tower.terms_of_mem (X := X.tower) (a := fun _ => (g (j i)).1 0) (z := fun m => ev (od (a i l m))) (by
          rw [← ev_mk, ← oddEmbedding_mk, ea]; exact Image.move_mem _ (Image.move_mem _ (mq i l)))).exact (fun _ => finite_range _) (fun _ => v0) (p 0) (lt_min (half_pos η0) ε0),
        (Tower.terms_range fun l => Tower.terms_of_mem (X := X.tower) (a := fun _ => (g (j i)).1 1) (z := fun m => od (ev (b i l m))) (by
          rw [← oddEmbedding_mk, ← ev_mk, eb]; exact Image.move_mem _ (Image.move_mem _ (mc i l)))).exact (fun _ => finite_range _) (fun _ => v0) (p 1) δ0]
        with m ⟨σ, mσ, iσ, u, nu, hq⟩ ⟨σ', mσ', iσ', u', nu', hc⟩
      choose q mq hq using fun l => hq _ ⟨l, rfl⟩
      choose c mc e hc using fun l => hc _ ⟨l, rfl⟩
      obtain ⟨τ, mτ, iτ, near⟩ := h.split (a := fun l => od (a i l m)) (z := ∑ l, y (od (a i l m)) * x (od (ev (b i l m)))) (c := c) (w := v) mσ mσ' iσ iσ'
        (nu.trans (min_le_left ..)) hq (by
          rw [map_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine (norm_sum_le_of_le _ (n := fun _ => δ) fun l _ => le_of_eq_of_le (congrArg _ ?_)
            ((rank_mul_le_mid (𝐲 (ev (diag late (od (a i l m))))) (𝐱 u') (𝐱 (e l))).trans ((norm_hom (𝐱).toRingHom _).trans_le nu'))).trans (by simpa using small.le)
          rw [mul_assoc _ (𝐱 u'), ← map_mul 𝐱, ← hc]
          simp only [map_mul, map_sub, map_ev 𝐱, map_ev 𝐲, UltraPower.map_diag, mul_sub, mul_assoc])
      exact ⟨τ, mτ, iτ, _, h.sum_mem mq mc, ⟨q, c, mq, mc, rfl, σ, mσ, iσ, fun l => ⟨_, ⟨_, rfl⟩, (hq l).elim fun _ e =>
        (congrArg _ e).trans_le ((rank_mul_le_left ..).trans (nu.trans (min_le_right ..)))⟩⟩, by rwa [Finset.sum_apply]⟩
  choose q c mq mc eq fixed using good
  refine ⟨⟨_, _, q, c, mq, mc⟩, fun i => ⟨v, v0.le, vε, fixed i⟩, fun i => ⟨add_nonneg ((all _).1.1 0) v0.le, by linarith [(all (j i)).1.2, (deg _ (j i).1.2).2]⟩, fun E m => ?_⟩
  convert near E m using 4 with i
  exacts [funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩), eq i]

end IsProd
end Fixed
end FormsAsCovers.Blur.ModuleRanks
