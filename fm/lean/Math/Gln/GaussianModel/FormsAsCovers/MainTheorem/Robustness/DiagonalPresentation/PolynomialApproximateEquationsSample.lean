import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.SquareEquations

noncomputable section
set_option maxHeartbeats 800000
namespace FormsAsCovers.Summit.Robustness.Slow
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety FormsAsCovers.Blur FormsAsCovers.Blur.True FormsAsCovers.Blur.ModuleRanks Fixed Steady
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span subset_span span_le)
open UltraPower (diag)
open scoped ENNReal

variable {K F ι α : Type} [OpField K] [OpField F] [Consts K F] [Fintype ι] {d : ℕ} {η δ : ℝ}

theorem common_samples {σ : Type} [Fintype σ] [NeZero d] [Serves K F] [Countable α] [Nonempty α] {X : Tower K F late σ d} {D w : σ → ℚ} {p : α → ℕ → Prop}
    (demand : ∀ a, ∀ᶠ i in late, p a i) {s : ι → UltraPower F late} (m : ∀ l, s l ∈ X.𝒜 (real D)) (pw : Pos w) {c} (mem : c ∈ X.scalars w) :
    ∃ τ : ℕ → F, (od (UltraPower.mk late τ) ∈ X.𝒜 (real w) ∧ IsUnit (od (UltraPower.mk late τ))) ∧ ∃ (z : ι → ℕ → F) (i : ℕ → ℕ) (g : ℕ → 𝔖),
      (∀ l, .mk late (z l) = ev (s l) * od (UltraPower.mk late τ)) ∧ (∀ a, ∀ᶠ m in late, p a (i m)) ∧
        ∀ᶠ m in late, τ m ∈ span Kᵐᵒᵖ (X.pad w (i m) ∪ {c}) ∧ ∀ l, z l m ∈ span Kᵐᵒᵖ ((g m • ·) '' X.pad (D + w) (i m)) := by
  obtain ⟨s, rfl⟩ := (UltraPower.mk_surjective late).comp_left s
  obtain ⟨x, h⟩ := exists_choices (α := α × (σ → ℚ)) (β := F × (ι → F) × ℕ × 𝔖) (P := fun η a m x =>
      (p a.1 x.2.2.1 ∧ IsUnit x.1 ∧ x.1 ∈ span Kᵐᵒᵖ (X.pad w x.2.2.1 ∪ {c}) ∧ ∀ l, x.2.1 l ∈ span Kᵐᵒᵖ ((x.2.2.2 • ·) '' X.pad (D + w) x.2.2.1)) ∧
      (∀ l, ‖ev (s l m) * od x.1 - x.2.1 l‖ ≤ η) ∧ (Pos a.2 → ∀ᶠ i in late, excess K (X.κ i) (tens {x.1} (X.pad a.2 i)) (od '' X.pad (w + a.2) i) ≤ η))
    (fun _ _ _ _ _ l h => ⟨h.1, (h.2.1 · |>.trans l), fun p => (h.2.2 p).mono fun _ h => h.trans l⟩) fun η η0 A fin => by
      obtain ⟨θ, θ0, k⟩ := Tower.exists_common mem pw η0
      refine (Tower.terms_range (Tower.terms_of_mem <| m ·) pw θ0).mono fun n h => ?_
      obtain ⟨i, k, h, y⟩ := (k.and <| h.and <| fin.eventually_all.2 fun a _ => (demand a.1).and (eventually_imp_distrib_left.2 fun z : Pos a.2 => eventually_sample mem pw z η0)).exists
      obtain ⟨τ, j, u, g, e, ne, k⟩ := k _ _ (finite_range _) (X.finite ..) h
      choose q mq v eq using fun l => k (s l n) ⟨l, rfl⟩
      exact ⟨(τ, q, i, g), fun a m => ⟨⟨(y a m).1, u, j, mq⟩, fun l => (congrArg norm (eq l)).trans_le ((rank_mul_le_left ..).trans ne), fun z => (y a m).2 z τ j⟩⟩
  obtain ⟨a⟩ := ‹Nonempty α›
  refine ⟨(x · |>.1), ⟨Tower.od_mem_graded_piece (X.mem_of_rat fun t z => X.mk_im_le fun η q => by simpa only [approx_add, approx_rat] using (h η q (a, t)).mono fun _ h => h.2.2 z),
    (Tower.isUnit_mk ((h 1 one_pos (a, 0)).mono fun _ h => h.1.2.1)).map od⟩, fun l m => (x m).2.1 l, (x · |>.2.2.1), (x · |>.2.2.2), fun l => ?_,
    fun a => (h 1 one_pos (a, 0)).mono fun _ h => h.1.1, (h 1 one_pos (a, 0)).mono fun _ h => h.1.2.2⟩
  dsimp only [comp_apply]; rw [eq_comm, ← sub_eq_zero, ev_mk, oddEmbedding_mk, ← map_mul, ← map_sub, ← norm_le_zero_iff]
  exact le_of_forall_gt_imp_ge_of_dense fun η q => le_of_tendsto (UltraPower.tendsto_rank late _) ((h η q (a, 0)).mono fun _ h => h.2.1 l)

variable (X : Polarised K Unit d) (X₂ : Tower K F late (Fin 2) d) (y x : X.F →ₒ F) (Near : ℝ → UltraPower F late → Prop)
local notation "𝐲" => UltraPower.map late y
local notation "𝐱" => UltraPower.map late x

structure IsNear : Prop extends IsProd X X₂ y x where
  late {δ δ' z} : Near δ (.mk late z) → δ < δ' → ∃ η > 0, ∀ᶠ m in late, ∀ J a b g, ‖move J (diag late (z m)) * (𝐲 a * 𝐱 b) - g‖ ≤ η → Near δ' g
  sample {w c} : c ∈ X₂.scalars w → ∀ {δ f} {τ : ℕ → F} {i : ℕ → ℕ}, Near δ f → (∀ᶠ m in Variety.late, τ m ∈ span Kᵐᵒᵖ (X₂.pad w (i m) ∪ {c})) →
    Near δ (ev f * od (UltraPower.mk Variety.late τ))
  factor {δ f} (a b) : Near δ f → Near δ (ev f * (𝐲 a * 𝐱 b))

variable {X X₂ y x Near} {w : ℚ}

theorem split (h : IsProd X X₂ y x) {a : ι → X.F} {z : F} {σ σ' u : X.Lim} {q c : ι → X.Lim} (m : σ ∈ sec X.Lim w) (m' : σ' ∈ sec X.Lim w) (i : IsUnit σ) (i' : IsUnit σ')
    (small : ‖u‖ ≤ η / 2)
    (hq : ∀ l, u ∣ ev (diag late (ev (a l))) * od σ - q l) (hc : ‖ev (diag late z) * 𝐱 (od σ') - ∑ l, 𝐲 (ev (diag late (a l))) * 𝐱 (c l)‖ ≤ η / 2) :
    ∃ τ ∈ X₂.𝒜 (real fun _ => w), IsUnit τ ∧ (∃ a b, 𝐲 a * 𝐱 b = τ) ∧
      ‖move ((even.trans even).trans odd) (diag late z) * τ - ∑ l, 𝐲 (od (q l)) * 𝐱 (od (ev (c l)))‖ ≤ η := by
  have comm (s) : Commute (𝐱 (od (ev s))) (𝐲 (od (od σ))) := by simpa only [map_oddEmbedding, map_ev] using (commute_evenEmbedding_oddEmbedding (𝐱 s) (𝐲 σ)).map od
  refine ⟨𝐲 (od (od σ)) * 𝐱 (od (ev (od σ'))), h.mem (Image.move_mem _ (Image.move_mem _ m)) (Image.move_mem _ (Image.move_mem _ (Image.move_mem _ m'))),
    (((i.map od).map od).map _).mul ((((i'.map od).map ev).map od).map _), ⟨_, _, rfl⟩, ?_⟩
  obtain ⟨v, e⟩ := Finset.dvd_sum (s := .univ) fun l _ => (map_dvd 𝐲 (map_dvd od (hq l))).mul_right (𝐱 (od (ev (c l))))
  rw [← norm_hom ev, ← norm_hom od] at hc
  refine le_of_eq_of_le (congrArg _ ?_) ((norm_add_le_of_le ((rank_mul_le_left _ (𝐲 (od (od σ)))).trans hc) ((rank_mul_le_left (𝐲 (od u)) v).trans
    (((norm_hom (𝐲).toRingHom _).trans (norm_hom od u)).trans_le small))).trans_eq (add_halves η))
  rw [← e, ← move_move', ← move_move', ← (comm _).eq]
  simp only [map_sub, map_mul, map_sum, sub_mul, Finset.sum_mul, Finset.sum_sub_distrib, ← (comm _).right_comm]
  simp only [map_oddEmbedding, map_ev, sub_add_sub_cancel, mul_assoc]; rfl

variable [NeZero d] [Serves K F] (rules : IsNear X X₂ y x Near) {𝔞 : Set ((Fin 2 → ℚ) × UltraPower F late)} (tight : IsTight X₂ 𝔞) {E : Fin 2 → ℚ} {r : ℝ≥0∞}
  {f : ι → (Fin 2 → ℚ) × UltraPower F late}
include rules tight

theorem step {δ'} (near : ∀ i, Near δ (f i).2) (l : δ < δ') (lt : gap X₂ 𝔞 f E < r) : ∀ᶠ w : ℚ in 𝓝 0, ∀ (P : ι → UltraPower F late → Prop) (z : ι → ℕ → F), (∀ i, .mk late (z i) = (f i).2) →
    (∀ i, ∀ η > 0, ∀ᶠ m in late, ∃ τ ∈ X₂.𝒜 (real fun _ => w), IsUnit τ ∧ (∃ a b, 𝐲 a * 𝐱 b = τ) ∧ ∃ g ∈ X₂.𝒜 (real ((f i).1 + fun _ => w)), P i g ∧
      ‖move ((even.trans even).trans odd) (diag late (z i m)) * τ - g‖ ≤ η) → ∃ g : ι → _, (∀ i, Near δ' (g i) ∧ P i (g i)) ∧ gap X₂ 𝔞 (fun i => ((f i).1 + fun _ => w, g i)) E < r := by
  refine (tight.step (f := f) (r := r) (𝓔 := {E}) ((even.trans even).trans odd) (by simpa)).mono fun w step P z e h => ?_
  refine (step (fun i g => Near δ' g ∧ P i g) z e fun i η p => ?_).imp fun _ h => ⟨h.1, h.2 _ (Finset.mem_singleton_self _)⟩
  obtain ⟨η', p', k⟩ := rules.late (e i ▸ near i) l
  filter_upwards [k, h i _ (lt_min p p')] with m k ⟨τ, mτ, u, ⟨a, b, e⟩, g, mg, good, near⟩
  exact ⟨τ, mτ, u, g, mg, ⟨k _ a b g (e ▸ near.trans (min_le_right ..)), good⟩, near.trans (min_le_left ..)⟩

theorem polynomials (mem : ∀ i, f i ∈ 𝔞) (pos : ∀ i, 0 ≤ (f i).1) (near : ∀ i, Near 0 (f i).2) (lt : gap X₂ 𝔞 f E < r) (pδ : 0 < δ) {e : ℚ} (pe : 0 < e) :
    ∃ w ∈ Icc 0 (e + e), ∃ g : ι → UltraPower F late, gap X₂ 𝔞 (fun i => ((f i).1 + fun _ => w, g i)) E < r ∧ ∀ i, Near δ (g i) ∧ ∀ᶠ k in atTop, ∃ q c : Fin k → X.Lim,
      (∀ l, q l ∈ sec X.Lim ((f i).1 0 + w : ℚ)) ∧ (∀ l, c l ∈ sec X.Lim ((f i).1 1 + w : ℚ)) ∧ ∑ l, 𝐲 (od (q l)) * 𝐱 (od (ev (c l))) = g i := by
  have h := rules.1
  obtain ⟨w, w0, narrow, w1⟩ := ((eventually_narrow ((tight.gap_move even).trans_lt lt)).and (eventually_lt_nhds pe)).exists_gt
  have p (i) : Pos ((f i).1 + fun _ => w) := fun j => add_pos_of_nonneg_of_pos (pos i j) w0
  obtain ⟨_, scalar⟩ := X₂.nonempty (a := fun _ => w) fun _ => w0
  choose τ unit z idx g terms demand sample using fun i => common_samples (X := X₂) (α := Fin 2 × (Unit → ℚ) × ℕ)
    (fun a => eventually_imp_distrib_left.2 fun z : Pos a.2.1 => X.tower.mul (a := fun _ => (f i).1 a.1 + w) (fun _ => p i _) z (Nat.one_div_pos_of_nat (n := a.2.2)))
    (fun _ : Unit => tight.mem (mem i)) (fun _ => w0) scalar
  obtain ⟨v, v0, step, v1⟩ := ((step rules tight (f := fun i => ((f i).1 + fun _ => w, ev (f i).2 * od (UltraPower.mk late (τ i))))
    (fun i => rules.sample scalar (near i) ((sample i).mono fun _ => And.left)) pδ (narrow _ unit)).and (eventually_lt_nhds pe)).exists_gt
  refine (step (fun i s => ∀ᶠ k in atTop, ∃ q c : Fin k → X.Lim, (∀ l, q l ∈ sec X.Lim ((f i).1 0 + w + v : ℚ)) ∧ (∀ l, c l ∈ sec X.Lim ((f i).1 1 + w + v : ℚ)) ∧
    ∑ l, 𝐲 (od (q l)) * 𝐱 (od (ev (c l))) = s) (z · ()) (terms · ()) fun i η η0 => ?_).elim fun s k =>
      ⟨w + v, ⟨by linarith, by linarith⟩, s, by simpa only [add_assoc] using! k.2, by simpa only [add_assoc] using k.1⟩
  have pads (j J) := terms_copy (terms_move (X := X.tower) (a := fun _ => (f i).1 j + w) (N := fun m => X.tower.pad (fun _ => (f i).1 j + w) (idx i m))
    (fun t ε pt q => let ⟨n, l⟩ := exists_nat_one_div_lt q; (demand i (j, t, n)).mono fun _ h => (h pt).mono fun _ h => h.trans l.le) (fun _ => X.tower.finite ..) J) (g i)
  have fin (t J m) := ((X.tower.finite t (idx i m)).image (move J)).image (g i m • ·)
  filter_upwards [(sample i).mono fun _ h => h.2 (), (terms_move (pads 0 even) (fin _ _) even).exact (w := fun _ => v) (fun _ => (fin ..).image _) (fun _ => v0) (fun _ => add_pos (p i 0) v0) (half_pos η0),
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
  obtain ⟨τ, mτ, iτ, prod, near⟩ := split h (a := a) (z := z i () m) (c := c') (w := v) mσ mσ' iσ iσ' nu hq (by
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
  refine ⟨τ, mτ, iτ, prod, _, h.sum_mem mq mc', (eventually_ge_atTop n).mono fun k le => ?_, near⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  exact ⟨Fin.append q 0, Fin.append c' 0, Fin.addCases (by simpa only [Fin.append_left] using! mq) (by simp), Fin.addCases (by simpa only [Fin.append_left] using mc') (by simp),
    by simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply, map_zero, mul_zero, Finset.sum_const_zero, add_zero]⟩

theorem resample {k : ℕ} {q c : ι → Fin k → X.Lim} (pos : ∀ i, 0 ≤ (f i).1) (mq : ∀ i l, q i l ∈ sec X.Lim ((f i).1 0)) (mc : ∀ i l, c i l ∈ sec X.Lim ((f i).1 1))
    (eq : ∀ i, ∑ l, 𝐲 (od (q i l)) * 𝐱 (od (ev (c i l))) = (f i).2) (near : ∀ i, Near δ (f i).2) {δ'} (l : δ < δ') (lt : gap X₂ 𝔞 f E < r) {e : ℚ} (pe : 0 < e)
    {P : ℚ → ℚ → (Fin k → X.Lim) → Prop} (exact : ∀ D > 0, ∀ w > 0, ∀ η > 0, ∀ᶠ i in late, ∀ (g : 𝔖) (z : Fin k → X.F), (∀ l, z l ∈ span Kᵐᵒᵖ ((g • ·) '' X.tower.pad (fun _ => D) i)) →
      ∃ σ ∈ sec X.Lim (w : ℚ), IsUnit σ ∧ ∃ u q, ‖u‖ ≤ η ∧ P D w q ∧ ∀ l, q l ∈ sec X.Lim (D + w : ℚ) ∧ u ∣ ev (diag late (ev (z l))) * od σ - q l) :
    ∃ w ∈ Ioc 0 e, ∃ v ∈ Ioc 0 e, ∃ q c : ι → Fin k → X.Lim, gap X₂ 𝔞 (fun i => ((f i).1 + (fun _ => w) + fun _ => v, ∑ l, 𝐲 (od (q i l)) * 𝐱 (od (ev (c i l))))) E < r ∧
      ∀ i, Near δ' (∑ l, 𝐲 (od (q i l)) * 𝐱 (od (ev (c i l)))) ∧ P ((f i).1 0 + w) v (q i) ∧ ∀ l, c i l ∈ sec X.Lim ((f i).1 1 + w + v : ℚ) := by
  have h := rules.1
  obtain ⟨w, w0, narrow, w1⟩ := ((eventually_narrow ((tight.gap_move even).trans_lt lt)).and (eventually_le_nhds pe)).exists_gt
  have p (i j) := add_pos_of_nonneg_of_pos (pos i j) w0
  obtain ⟨_, scalar⟩ := X.tower.nonempty (a := fun _ => w) fun _ => w0
  choose τ unit z idx g terms demand sample using fun i => common_samples (X := X.tower) (α := ℚ × ℕ) (D := fun _ => (f i).1 0) (s := fun l => od (q i l))
    (fun a => eventually_imp_distrib_left.2 fun z : 0 < a.1 => exact _ (p i 0) _ z _ (Nat.one_div_pos_of_nat (n := a.2))) (Image.move_mem odd <| mq i ·) (fun _ => w0) scalar
  choose b eb using fun i l => UltraPower.mk_surjective late (ev (od (ev (c i l))) * od (UltraPower.mk late (τ i)))
  obtain ⟨v, v0, step, v1⟩ := ((step rules tight (f := fun i => ((f i).1 + fun _ => w, ev (f i).2 * (𝐲 (od (UltraPower.mk late (τ i))) * 𝐱 (od (UltraPower.mk late (τ i))))))
    (fun i => rules.factor _ _ (near i)) l (narrow _ fun i => ⟨h.mem (unit i).1 (unit i).1, ((unit i).2.map _).mul ((unit i).2.map _)⟩)).and (eventually_le_nhds pe)).exists_gt
  obtain ⟨s, good, near⟩ := step (fun i s => ∃ q c : Fin k → X.Lim, ∑ l, 𝐲 (od (q l)) * 𝐱 (od (ev (c l))) = s ∧ P ((f i).1 0 + w) v q ∧ ∀ l, c l ∈ sec X.Lim ((f i).1 1 + w + v : ℚ))
    (fun i => ∑ l, (fun m => y (z i l m)) * fun m => x (b i l m))
    (fun i => by
      have key (a b t : UltraPower X.F late) : 𝐲 (ev a * od t) * 𝐱 (ev b * od t) = ev (𝐲 a * 𝐱 b) * (𝐲 (od t) * 𝐱 (od t)) := by
        simp only [map_mul, map_ev, map_oddEmbedding]; exact (commute_evenEmbedding_oddEmbedding ..).symm.mul_mul_mul_comm ..
      simp only [← eq, map_sum, Finset.sum_mul, ← key, ← terms, ← eb, UltraPower.map_mk, map_mul (UltraPower.mk late)]) fun i η η0 => by
      obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt (half_pos η0) k
      obtain ⟨N, fine⟩ := exists_nat_one_div_lt (half_pos η0)
      filter_upwards [demand i (v, N), sample i, (Tower.terms_range fun l => Tower.terms_of_mem (X := X.tower) (a := fun _ => (f i).1 1 + w) (z := b i l) (by
        rw [eb]; exact (sections X.Lim).mul_mem (Image.move_mem _ (Image.move_mem _ (Image.move_mem _ (mc i l)))) (unit i).1)).exact (w := fun _ => v) (fun _ => finite_range _)
          (fun _ => v0) (fun _ => add_pos (p i 1) v0) δ0] with m demand sample ⟨σ', mσ', iσ', u', nu', hc⟩
      obtain ⟨σ, mσ, iσ, u, q, nu, good, hq⟩ := demand v0 _ _ sample.2
      choose c mc e hc using fun l => hc _ ⟨l, rfl⟩
      obtain ⟨τ, mτ, iτ, prod, near⟩ := split h (a := (z i · m)) (z := ∑ l, y (z i l m) * x (b i l m)) (c := c) (w := v) mσ mσ' iσ iσ' (nu.trans fine.le) (hq · |>.2) (by
          rw [map_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine (norm_sum_le_of_le _ (n := fun _ => δ) fun l _ => le_of_eq_of_le (congrArg _ ?_)
            ((rank_mul_le_mid (𝐲 (ev (diag late (z i l m)))) (𝐱 u') (𝐱 (e l))).trans ((norm_hom (𝐱).toRingHom _).trans_le nu'))).trans (by simpa using small.le)
          rw [mul_assoc _ (𝐱 u'), ← map_mul 𝐱, ← hc]
          simp only [map_mul, map_sub, map_ev 𝐱, map_ev 𝐲, UltraPower.map_diag, mul_sub, mul_assoc])
      exact ⟨τ, mτ, iτ, prod, _, h.sum_mem (hq · |>.1) mc, ⟨q, c, rfl, good, mc⟩, by rwa [Finset.sum_apply]⟩
  choose close q c eq good using good
  exact ⟨w, ⟨w0, w1⟩, v, ⟨v0, v1⟩, q, c, by simpa only [eq] using near, fun i => ⟨eq i ▸ close i, good i⟩⟩

end FormsAsCovers.Summit.Robustness.Slow
