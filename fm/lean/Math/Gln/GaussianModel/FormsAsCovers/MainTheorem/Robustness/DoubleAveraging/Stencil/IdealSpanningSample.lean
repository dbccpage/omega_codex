import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.Stencil.LargeDegreePoints
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.Stencil.StencilRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.PolynomialApproximateEquationsSample

set_option maxHeartbeats 800000

namespace FormsAsCovers.Summit.Robustness.Second.Stencils

open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety FormsAsCovers.Blur FormsAsCovers.Blur.True FormsAsCovers.Blur.ModuleRanks Fixed Steady
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span)
open UltraPower (diag)
open scoped ENNReal

variable {K F : Type} [OpField K] [OpField F] [Consts K F] [Serves K F] {d : ℕ} [NeZero d] {X : Polarised K Unit d} {X₂ : Tower K F late (Fin 2) d} {y x : X.F →ₒ F}
  {𝔞 : Set ((Fin 2 → ℚ) × UltraPower F late)} {B : ℚ} {r : ℝ≥0∞}

local notation "𝐲" => UltraPower.map late y
local notation "𝐱" => UltraPower.map late x

variable (X) in
def HasNicePads : Prop := ∀ D > 0, ∀ᶠ i in late, ∀ g : 𝔖, ∀ z ∈ span Kᵐᵒᵖ ((g • ·) '' X.tower.pad (fun _ => D) i),
  IsNice D (ev (diag late (ev z)) : X.Lim) ∧ IsNice D (od (diag late z) : X.Lim)

def IsDeterminedUpToDegree (B D : ℚ) (ε : ℝ) (q : X.Lim) : Prop := q ∈ (sections X.Lim).sec D ∧ ∀ᶠ μ in roomy X, μ.ν ≤ 1 → ∀ t ≤ B, t ≤ μ.τ → Decided tripleEvenEmbedding (μ.π (t - D) t q) ε

theorem exact_samples {D w : ℚ} {η : ℝ} (pD : 0 < D) (pw : 0 < w) (pη : 0 < η) : ∀ᶠ i in late, ∀ g : 𝔖, ∃ σ ∈ sec X.Lim w, IsUnit σ ∧ ∃ u, ‖u‖ ≤ η ∧
    ∀ z ∈ span Kᵐᵒᵖ ((g • ·) '' X.tower.pad (fun _ => D) i), ∃ q ∈ sec X.Lim (D + w : ℚ), u ∣ ev (diag late (ev z)) * od σ - q := by
  filter_upwards [(X.tower.above_self.terms (a := fun _ => D) fun _ => pD).exact (w := fun _ => w) (X.tower.finite _) (fun _ => pw) (fun _ => add_pos pD pw) pη] with i ⟨σ, m, unit, u, small, h⟩ g
  refine ⟨σ, m, unit, moveHom (Layer.lift (g.toEmbedding.trans even)) u, (norm_hom ..).trans_le small, fun z k => ?_⟩
  induction k using Submodule.span_induction with
  | mem _ k =>
    obtain ⟨z, k, rfl⟩ := k
    obtain ⟨q, m, h⟩ := h z k
    refine ⟨_, Image.move_mem (R := X.Lim) (Layer.lift (g.toEmbedding.trans even)) m, (map_dvd _ h).trans (dvd_of_eq ?_)⟩
    rw [map_sub, map_mul, lift_ev, moveHom_lift_oddEmbedding, ← move_move, map_ev, map_smul, ← move_eq g.toEmbedding (g := g) (Nominal.lies (diag late z)) fun _ _ => rfl]; rfl
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨⟨q, m, a⟩, q', m', b⟩ := And.intro a b
    exact ⟨_, add_mem m m', by simpa only [map_add, add_mul, add_sub_add_comm] using a.add b⟩
  | smul c _ _ a =>
    obtain ⟨q, m, a⟩ := a
    refine ⟨q * diag late (emb K X.F (ev (ev c.unop))), mul_const_mem m ⟨diag late _, emb_mk _⟩, (a.mul_right (diag late (emb K X.F (ev (ev c.unop))))).trans (dvd_of_eq ?_)⟩
    simp only [Variety.smul_eq, map_mul, map_ev, sub_mul, mul_assoc, (commute_evenEmbedding_oddEmbedding _ σ).symm.eq]

theorem resample (h : IsProd X X₂ y x) (tight : IsTight X₂ 𝔞) (deg : ∀ p ∈ 𝔞, 0 ≤ p.1 ∧ p.1 0 ≤ B) (𝓔 : Finset (Fin 2 → ℚ)) (pos : 0 < r) :
    ∃ (ι : Type) (_ : Fintype ι) (k : ℕ), ∀ P : ℚ → X.Lim → Prop, ∀ θ > 0, (∀ D ∈ Ioc 0 (B + 3), ∀ η > 0, ∀ v ∈ Ioc 0 θ, ∀ᶠ i in late, ∀ g : 𝔖, ∃ σ ∈ sec X.Lim (v : ℚ), IsUnit σ ∧
      ∃ u, ‖u‖ ≤ η ∧ ∀ z ∈ span Kᵐᵒᵖ ((g • ·) '' X.tower.pad (fun _ => D) i), ∃ q ∈ sec X.Lim (D + v : ℚ), P (D + v) q ∧ u ∣ ev (diag late (ev z)) * od σ - q) →
      ∃ (D : ι → Fin 2 → ℚ) (q c : ι → Fin (k + 1) → X.Lim), (∀ i, 0 ≤ D i ∧ ∀ l, P (D i 0) (q i l) ∧ c i l ∈ sec X.Lim (D i 1)) ∧
        ∀ E ∈ 𝓔, gap X₂ 𝔞 (fun i => (D i, ∑ l, 𝐲 (od (q i l)) * 𝐱 (od (ev (c i l))))) E < r := by
  obtain ⟨S, lt⟩ := (𝓔.eventually_all.2 fun E _ => tight.eventually_finset E pos).exists
  obtain ⟨f, lt, all⟩ := h.exists_polynomials tight (fun p : S => p.1.2) (fun p => (deg _ p.1.2).1) lt
  obtain ⟨k, poly⟩ := ((tendsto_add_atTop_nat 1).eventually (eventually_all.2 (all · |>.2))).exists
  choose q c mq mc eq using poly
  refine ⟨S, inferInstance, k, fun P θ pθ exact => ?_⟩
  obtain ⟨w, w0, narrow, w1⟩ := ((𝓔.eventually_all.2 fun E m => eventually_narrow ((tight.gap_move even).trans_lt (lt E m))).and (eventually_le_nhds one_pos)).exists_gt
  have p (i j) : 0 < (f i).1 j + w := add_pos_of_nonneg_of_pos ((all i).1.1 j) w0
  obtain ⟨_, scalar⟩ := X.tower.nonempty (a := fun _ => w) fun _ => w0
  choose τ unit z idx g terms demand sample using fun i => Slow.common_samples (X := X.tower) (α := ℚ × ℕ) (D := fun _ => (f i).1 0) (s := fun l => od (q i l))
    (fun a => eventually_imp_distrib_left.2 (exact _ ⟨p i 0, by linarith only [(all i).1.2, (deg _ i.1.2).2, w1]⟩ _ (Nat.one_div_pos_of_nat (n := a.2)) a.1))
    (Image.move_mem odd <| mq i ·) (fun _ => w0) scalar
  choose b eb using fun i l => UltraPower.mk_surjective late (ev (od (ev (c i l))) * od (UltraPower.mk late (τ i)))
  obtain ⟨v, v0, step, v1⟩ := ((tight.step (f := fun i => ((f i).1 + fun _ => w, ev (f i).2 * (𝐲 (od (UltraPower.mk late (τ i))) * 𝐱 (od (UltraPower.mk late (τ i))))))
    ((even.trans even).trans odd) fun E m => narrow E m _ fun i => ⟨h.mem (unit i).1 (unit i).1, ((unit i).2.map _).mul ((unit i).2.map _)⟩).and (eventually_le_nhds pθ)).exists_gt
  obtain ⟨s, good, near⟩ := step (fun i s => ∃ q c : Fin (k + 1) → X.Lim, ∑ l, 𝐲 (od (q l)) * 𝐱 (od (ev (c l))) = s ∧
      ∀ l, P ((f i).1 0 + w + v) (q l) ∧ c l ∈ sec X.Lim ((f i).1 1 + w + v : ℚ))
    (fun i => ∑ l, (fun m => y (z i l m)) * fun m => x (b i l m))
    (fun i => by
      have key (a b t : UltraPower X.F late) : 𝐲 (ev a * od t) * 𝐱 (ev b * od t) = ev (𝐲 a * 𝐱 b) * (𝐲 (od t) * 𝐱 (od t)) := by
        simp only [map_mul, map_ev, map_oddEmbedding]; exact (commute_evenEmbedding_oddEmbedding ..).symm.mul_mul_mul_comm ..
      simp only [← eq, map_sum, Finset.sum_mul, ← key, ← terms, ← eb, UltraPower.map_mk, map_mul (UltraPower.mk late)]) fun i η η0 => by
      obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt (half_pos η0) (k + 1)
      obtain ⟨N, fine⟩ := exists_nat_one_div_lt (half_pos η0)
      filter_upwards [demand i (v, N), sample i, (Tower.terms_range fun l => Tower.terms_of_mem (X := X.tower) (a := fun _ => (f i).1 1 + w) (z := b i l) (by
        rw [eb]; exact (sections X.Lim).mul_mem (Image.move_mem _ (Image.move_mem _ (Image.move_mem _ (mc i l)))) (unit i).1)).exact (w := fun _ => v) (fun _ => finite_range _)
          (fun _ => v0) (fun _ => add_pos (p i 1) v0) δ0] with m demand sample ⟨σ', mσ', iσ', u', nu', hc⟩
      obtain ⟨σ, mσ, iσ, u, nu, hq⟩ := demand ⟨v0, v1⟩ (g i m)
      choose q mq good hq using fun l => hq _ (sample.2 l)
      choose c mc e hc using fun l => hc _ ⟨l, rfl⟩
      obtain ⟨τ, mτ, iτ, near⟩ := h.split (a := (z i · m)) (z := ∑ l, y (z i l m) * x (b i l m)) (c := c) (w := v) mσ mσ' iσ iσ' (nu.trans fine.le) hq (by
          rw [map_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine (norm_sum_le_of_le _ (n := fun _ => δ) fun l _ => le_of_eq_of_le (congrArg _ ?_)
            ((rank_mul_le_mid (𝐲 (ev (diag late (z i l m)))) (𝐱 u') (𝐱 (e l))).trans ((norm_hom (𝐱).toRingHom _).trans_le nu'))).trans (by simpa using small.le)
          rw [mul_assoc _ (𝐱 u'), ← map_mul 𝐱, ← hc]
          simp only [map_mul, map_sub, map_ev 𝐱, map_ev 𝐲, UltraPower.map_diag, mul_sub, mul_assoc])
      exact ⟨τ, mτ, iτ, _, h.sum_mem mq mc, ⟨q, c, rfl, fun l => ⟨good l, mc l⟩⟩, by rwa [Finset.sum_apply]⟩
  choose q c eq good using good
  exact ⟨fun i => (f i).1 + (fun _ => w) + fun _ => v, q, c, fun i => ⟨fun j => (add_pos (p i j) v0).le, good i⟩, by simpa only [eq] using near⟩

theorem move_eqn {R₂ κ : Type} [OpField R₂] [Fintype κ] (y x : X.Lim →ₒ R₂) (q c : κ → X.Lim) {J} (e : odd.trans J = (Layer.lift even).trans even) :
    moveHom J (∑ l, y (od (q l)) * x (od (ev (c l)))) = eqn y x (moveHom (Layer.lift even) <| q ·) c := by
  have key (φ : X.Lim →ₒ R₂) (s) : moveHom J (φ (od s)) = φ (ev (moveHom (Layer.lift even) s)) :=
    (map_move J φ (map_smul φ) _).symm.trans (congrArg φ ((move_move odd J s).trans (e ▸ (move_move ..).symm)))
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_mul, key, key, lift_ev, ← move_move, ← move_move, ev]

theorem exists_settled (h : IsProd X X₂ y x) (nice : HasNicePads X) (tight : IsTight X₂ 𝔞) (pB : 0 ≤ B) (deg : ∀ p ∈ 𝔞, 0 ≤ p.1 ∧ p.1 0 ≤ B) (𝓔 : Finset (Fin 2 → ℚ)) (pos : 0 < r) :
    ∃ (ι : Type) (_ : Fintype ι) (k : ℕ), ∀ ε > 0, ∃ (D : ι → Fin 2 → ℚ) (q c : ι → Fin (k + 1) → X.Lim),
      (∀ i, 0 ≤ D i ∧ ∀ l, IsDeterminedUpToDegree B (D i 0) ε (q i l) ∧ c i l ∈ (sections X.Lim).sec (D i 1)) ∧ ∀ E ∈ 𝓔, gap X₂ 𝔞 (fun i => (D i, eqn (X := X) 𝐲 𝐱 (q i) (c i))) E < r := by
  obtain ⟨ι, _, k, h⟩ := resample h tight deg 𝓔 pos
  refine ⟨ι, ‹_›, k, fun ε pε => ?_⟩
  obtain ⟨θ, pθ, decided⟩ := exists_decided (X := X) (B := B + 3) (fun D p => (nice D p).mono fun _ h z m => (h 1 z (Submodule.subset_span ⟨z, m, one_smul ..⟩)).2) (by positivity) pε
  obtain ⟨e, pe, lt⟩ := exists_rat_btwn pθ
  obtain ⟨D, q, c, good, near⟩ := h (fun D q => IsDeterminedUpToDegree B D ε (moveHom (Layer.lift even) q)) e (mod_cast pe) fun D mD η pη v mv => by
    filter_upwards [nice D mD.1, exact_samples (X := X) mD.1 mv.1 (lt_min pη pθ)] with i nice h g
    obtain ⟨σ, mσ, unit, u, small, h⟩ := h g
    refine ⟨σ, mσ, unit, u, small.trans inf_le_left, fun z m => ?_⟩
    obtain ⟨q, mq, r, e⟩ := h z m
    exact ⟨q, mq, ⟨Image.move_mem (R := X.Lim) _ mq, (decided (D := D) (e := v) (s := ev z) (q := q) (σ := σ) mq mσ unit (nice g z m).1 ⟨mD.1.le, mD.2⟩ mv.1.le
      ((Rat.cast_le.2 mv.2).trans lt.le) (e ▸ (rank_mul_le_left ..).trans (small.trans inf_le_right))).mono fun _ h a t l => h a t (by linarith only [l])⟩, r, e⟩
  obtain ⟨J, e⟩ := exists_patch odd ((Layer.lift even).trans even) odd (by simp)
  refine ⟨D, fun i l => moveHom (Layer.lift even) (q i l), c, good, fun E m => ?_⟩
  simp only [← move_eqn (X := X) 𝐲 𝐱 _ _ e]
  exact (tight.gap_move (f := fun i => (D i, ∑ l, 𝐲 (od (q i l)) * 𝐱 (od (ev (c i l))))) J).trans_lt (near E m)

end FormsAsCovers.Summit.Robustness.Second.Stencils
