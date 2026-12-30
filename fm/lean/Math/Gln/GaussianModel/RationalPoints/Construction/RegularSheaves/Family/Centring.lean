import Gln.GaussianModel.RationalPoints.Construction.Instability.BogomolovInequality
import Gln.GaussianModel.RationalPoints.Construction.Instability.Sublinearity

noncomputable section
namespace GaussianFoundations.Points.Construction.SlopeInstability
open Set Filter Topology
open GaussianFoundations.Flag hiding Chain
open scoped ENNReal
variable {α D E : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [AddCommGroup E] [Module ℝ E] {X : Directions D E}

theorem Bounded.of_tilt {C : α → Prop} {d : α → ℝ} {a : α} (h : Bounded C d a) (u : ℝ) : Bounded C (tilt d u) a := by
  obtain ⟨K, h⟩ := h
  refine ⟨K + |u|, fun x m => ?_⟩
  have := (neg_le_abs _).trans ((abs_mul u _).trans_le (mul_le_mul_of_nonneg_left (abs_rk_sub_le x a) (abs_nonneg u)))
  simp only [SlopeInstability.tilt]; linarith [h x m]

namespace DegreeData
variable (V : DegreeData α X) (γ : E) (p : Module.Dual ℝ E)

@[reducible, simps deg] def untwist : DegreeData α X where
  Fin := V.Fin
  deg a := V.deg a - rk a • γ
  isDegree x := by convert (V.isDegree x).tilt (X.ev x γ); simp [tilt, mul_comm]
  closed c := isClosed_iff_frequently.2 fun a h => by
    have key (ε) (p : 0 < ε) := (V.closed fun x => c x + rk a * X.ev x γ - ε * |X.ev x γ|).mem_of_frequently_of_tendsto (f := id)
      ((h.and_eventually (Metric.ball_mem_nhds a p)).mono fun b ⟨⟨f, l⟩, n⟩ => ⟨f, fun x => by
        have := (neg_le_abs _).trans ((abs_mul _ (X.ev x γ)).trans_le (mul_le_mul_of_nonneg_right ((abs_rk_sub_le b a).trans (le_of_lt n)) (abs_nonneg _)))
        have l := l x
        simp only [map_sub, map_smul, smul_eq_mul, id] at l ⊢; linarith⟩) tendsto_id
    refine ⟨(key 1 one_pos).1, fun x => le_of_forall_pos_le_add fun δ p => ?_⟩
    obtain ⟨ε, q, l⟩ := exists_pos_mul_lt p |X.ev x γ|
    simp only [map_sub, map_smul, smul_eq_mul]; linarith [(key ε q).2 x]

theorem untwist_fin {a} : (V.untwist γ).Fin a ↔ V.Fin a := .rfl

theorem untwist_along : (V.untwist γ).along p = tilt (V.along p) (p γ) := by ext; simp [along, tilt, mul_comm]

def untwistChi (χ : D → D → ℝ) (x v : D) : ℝ := χ x v + rk (⊤ : α) * X.ch x v γ -
  (X.ev x γ * X.ev v (V.deg ⊤) + X.ev v γ * X.ev x (V.deg ⊤) - X.mixed x v γ (V.deg ⊤) - X.mixed x v (V.deg ⊤) γ)

variable (c : Chain V.Fin)

theorem untwist_mean (f : E → ℝ) : (V.untwist γ).mean c f = V.mean c fun g => f (g - γ) := Finset.sum_congr rfl fun j _ => by
  change c.rank j * f ((c.rank j)⁻¹ • ((V.deg (c (j + 1)) - rk (c (j + 1)) • γ) - (V.deg (c j) - rk (c j) • γ))) = _
  by_cases z : c.rank j = 0
  · simp [z]
  · rw [sub_sub_sub_comm, ← sub_smul, smul_sub, ← Chain.rank, inv_smul_smul₀ z]; rfl

theorem untwist_disc (χ x v) : (V.untwist γ).disc c (V.untwistChi γ χ) x v = V.disc c χ x v := by
  let ℓ : Module.Dual ℝ E := X.ev x γ • X.ev v + X.ev v γ • X.ev x - X.mixed x v γ - (X.mixed x v).flip γ
  have e g : X.ch x v (g - γ) = X.ch x v g + X.ch x v γ - ℓ g := by simp [Directions.ch, ℓ]; ring
  unfold disc; rw [untwist_mean]
  simp only [e]; rw [mean_sub, mean_add, mean_const, mean_linear]
  simp [untwistChi, along, ℓ]

theorem untwist_centred (h : ℕ → E) : (V.untwist γ).centred c p h = V.centred c p (h · + γ) := by
  unfold centred; rw [untwist_along]; simp only [tilt_tilt, map_add]

variable {V c p}

theorem untwist_chainInstability (f : c.heat (V.along p) ≠ ∞) :
    Chain.heat (C := (V.untwist γ).Fin) c ((V.untwist γ).along p) = .ofReal (V.instability c p + V.mean c fun g => p (g - γ) ^ 2) := by
  rw [← centred_zero (V.untwist γ), untwist_centred, centred_eq _ f]; simp [meanFrom, mean]

theorem untwist_instability (f : c.heat (V.along p) ≠ ∞) : (V.untwist γ).instability c p = V.instability c p := by
  rw [instability, heat, untwist_chainInstability γ f, untwist_mean, ENNReal.toReal_ofReal (add_nonneg (instability_nonneg f) (V.mean_nonneg c fun _ => sq_nonneg _))]; ring

theorem FiniteMeanSquareSlope.untwist (f : V.FiniteMeanSquareSlope c) : (V.untwist γ).FiniteMeanSquareSlope c := fun x => by rw [untwist_chainInstability γ (f x)]; simp

theorem untwist_finiteHeat : (V.untwist γ).FiniteMeanSquareSlope c ↔ V.FiniteMeanSquareSlope c := ⟨fun f x => by
  have := f.untwist (-γ) x
  rwa [untwist_along, untwist_along, tilt_tilt, map_neg, neg_add_cancel, tilt_zero] at this, .untwist γ⟩

theorem Cools.untwist [CompleteSpace α] {χ} (h : V.Cools χ) : (V.untwist γ).Cools (V.untwistChi γ χ) where
  bounded x := by rw [untwist_along]; exact ⟨(h.bounded x).1.of_tilt _, (h.bounded x).2.of_tilt _⟩
  le {P} pos x {F G} finite mem cooling c steps := by
    have : Nonempty D := ⟨x⟩
    let F' := F.shift (-X.mix P γ)
    have k : IsMaximisingFlag V.Fin (V.along (X.mix P)) F' G := fun u => by
      convert cooling u using 4
      rw [untwist_along]; simp only [weighted, tilt, F', ← pair_ind, pair_shift_left, mean_ind]; ring
    have f : F'.IsFinite := finite.subset (by rintro _ ⟨u, rfl⟩; simp [F'])
    obtain ⟨l, m, L⟩ := exists_levels f
    have key := h.le pos x f (mem.shift _) k c steps
    have e {F : Flag α} (i : HasDeg (V.along (X.ev x)) F) :
        flagDeg ((V.untwist γ).along (X.ev x)) F = flagDeg (V.along (X.ev x)) F - X.ev x γ * F.mean :=
      ((i.integrates.sub (F.integrates_mean.mul (X.ev x γ))).congr (fun u => by rw [untwist_along]; simp only [tilt]; split_ifs <;> ring) rfl).2
    have i := hasDeg_of_finite finite (V.along_bot (X.ev x))
    have s : flagDeg (V.along (X.ev x)) F' = flagDeg (V.along (X.ev x)) F + -X.mix P γ * V.along (X.ev x) ⊤ :=
      ((Integrates.add ⟨i.comp_sub_right (-X.mix P γ), (MeasureTheory.integral_sub_right_eq_self
        (fun u => V.along (X.ev x) (F u) - if u ≤ 0 then V.along (X.ev x) ⊤ else 0) _).trans i.integrates.2⟩ (integrates_step _ _)).congr (fun u => by
        simp only [F', shift_apply, sub_nonpos]; ring) rfl).2
    have mean : G.mean = V.along (X.mix P) ⊤ + F'.mean := k.mean_eq (h.bounded.canCool pos) L
    have t v : V.untwistChi γ χ x v + (V.untwist γ).mean c (fun g => X.mixed x v g g) = χ x v + V.mean c (fun g => X.mixed x v g g) +
        X.ev v ((rk (⊤ : α) * X.ev x γ - X.ev x (V.deg ⊤)) • γ - X.ev x γ • V.deg ⊤) := by
      let ℓ : Module.Dual ℝ E := X.mixed x v γ + (X.mixed x v).flip γ
      have e g : X.mixed x v (g - γ) (g - γ) = X.mixed x v g g + X.mixed x v γ γ - ℓ g := by simp [ℓ]; ring
      rw [untwist_mean]; simp only [e]; rw [mean_sub, mean_add, mean_const, mean_linear]
      simp [untwistChi, along, ℓ, Directions.ch]; ring
    simp only [t]
    rw [Mixture.eval_fun_add, ← X.mix_apply, e i, e (h.bounded.hasDeg pos L k x), mean]
    simp only [s, along, F', mean_shift, map_sub, map_smul, smul_eq_mul] at key ⊢
    linarith

end DegreeData
end GaussianFoundations.Points.Construction.SlopeInstability
