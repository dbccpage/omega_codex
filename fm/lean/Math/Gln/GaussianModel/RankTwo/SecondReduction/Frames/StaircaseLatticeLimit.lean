import Gln.GaussianModel.RankTwo.SecondReduction.Frames.CompleteLatticeLimit
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.Torsion

noncomputable section
namespace RankTwoForms.Integers.Frames
open GaussianFoundations GaussianFoundations.Galois Maass Planes Orbits ValuedField Filter Topology
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {K : Lin} [Tensor K] [ValuedField K] {κ : Type} [Finite κ] {𝒜 : Ordinary Q R K} {a b δ : ℝ}

variable (𝒜 κ) in
def stair (δ : ℝ) : ℕ → K.Mod κ
  | 0 => ⊥
  | j + 1 => stair δ j ⊔ twist ((j + 1) * δ) (lat (𝒜.polys κ ((j + 1) * δ)))

variable [PolyClosed R] [Q.Linear]

theorem on_deep : On 𝒜.sites (𝒜.deep κ a) := (𝒜.on_oper (.jet .zero _)).preimage (Class.bot _)

theorem lies_stair (δ) : ∀ j, Lies 𝒜.sites (stair κ 𝒜 δ j)
  | 0 => Class.bot _
  | j + 1 => Class.sup _ (lies_stair δ j) (by simpa using 𝒜.on_polys)

theorem stair_le_polys (z : 0 ≤ δ) : ∀ j : ℕ, stair κ 𝒜 δ j ≤ sub (𝒜.polys κ (j * δ))
  | 0 => bot_le
  | j + 1 => sup_le ((stair_le_polys z j).trans (by gcongr; simp)) (by simp)

theorem le_stair (δ) : ∀ j : ℕ, twist (j * δ) (lat (𝒜.polys κ (j * δ))) ≤ stair κ 𝒜 δ j
  | 0 => by simp
  | j + 1 => by simp [stair]

theorem lat_polys_sup_deep (a) : lat (𝒜.polys κ a) ⊔ lat (𝒜.deep κ a) = ball 0 := by
  have h : (𝒜.cut κ a).act (ball 0) ≤ ball 0 := act_oper_le (.jet .zero _) le_rfl
  refine le_antisymm (by simp) (le_trans (by simp) ((act_add_le (𝒜.cut κ a) (1 - 𝒜.cut κ a) (ball 0)).trans (sup_le_sup ?_ ?_)))
  · exact le_lat_iff.2 ⟨by rw [span_act, span_ball, Acts.polys], h⟩
  · refine le_lat_iff.2 ⟨?_, (act_sub_le ..).trans (by simpa)⟩
    rw [span_act]; exact Lin.Map.image_le_iff.2 fun x _ => by simpa using 𝒜.sub_cut_mem a x

namespace Uniformiser
variable (t : Uniformiser 𝒜)

theorem stair_le (z : 0 ≤ δ) : ∀ j : ℕ, j * δ ≤ Nat.card κ → stair κ 𝒜 δ j ≤ t.lattice κ
  | 0, _ => bot_le
  | j + 1, l => sup_le (stair_le z j (le_trans (by gcongr; simp) l)) (t.twist_polys_le (by positivity) (by simpa using l))

theorem twist_le_stair (z : 0 ≤ δ) : ∀ j : ℕ, twist δ ((t.dilate κ).act (lat (𝒜.polys κ (j * δ)))) ≤ stair κ 𝒜 δ j
  | 0 => by simp
  | j + 1 => by
    have l : lat (𝒜.polys κ (j * δ)) ≤ lat (𝒜.polys κ ((j + 1) * δ)) := by gcongr; simp
    rw [Nat.cast_succ, ← inf_of_le_right (lat_le_ball (𝒜.polys κ _)), ← lat_polys_sup_deep (𝒜 := 𝒜) (j * δ), sup_inf_assoc_of_le _ l, act_sup, Hom.map_sup, stair, twist_lat]
    refine sup_le_sup (twist_le_stair z j) (le_inf (twist_le_sub.2 ?_) ?_)
    · grw [inf_le_right, lat_le_sub, act_sub]
      exact sub.mono (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2
        (𝒜.oper_mem_of_le t.isOper (fun i p => by simpa using Acts.degree_affine_le (t.val i) 0 p) (by positivity) m))
    · grw [inf_le_left, t.act_deep_le (by positivity), twist_ball]; exact ball_le_ball (by linarith)

theorem stair_mem_Icc {n : ℕ} (p : 0 < n) : stair κ 𝒜 (Nat.card κ / n) n ∈ Set.Icc (twist (Nat.card κ / n) (t.lattice κ)) (t.lattice κ) := by
  have e : n * (Nat.card κ / n : ℝ) = Nat.card κ := by field_simp
  exact ⟨by simpa [e, 𝒜.polys_eq_top, lattice] using t.twist_le_stair (κ := κ) (δ := Nat.card κ / n) (by positivity) n, t.stair_le (by positivity) n e.le⟩

theorem tendsto_smul_stair {Y : K.Mod Unit} (y : Lies 𝒜.sitesᶜ Y) : Tendsto (fun n : ℕ => Y • stair κ 𝒜 (Nat.card κ / n) n) atTop (𝓝 (Y • t.lattice κ)) :=
  tendsto_of_twist_le (tendsto_const_div_atTop_nhds_zero_nat (Nat.card κ : ℝ)) <| (eventually_gt_atTop 0).mono fun n p => by
    have ⟨a, b⟩ := t.stair_mem_Icc (κ := κ) p
    have := t.lies_lattice (κ := κ)
    have := lies_stair (κ := κ) (𝒜 := 𝒜) (Nat.card κ / n) n
    exact ⟨(twist_le _ (by positivity)).trans (smul_le_right b), (smul_twist ..).ge.trans (smul_le_right a)⟩

theorem stairs {𝓡 : LimitClosedClass K} (f : ∀ a, 𝓡.Mem (sub (𝒜.polys κ a))) (d : ∀ a, 𝓡.Mem (sub (𝒜.deep κ a))) : 𝓡.Stairs 𝒜.sites (t.lattice κ) where
  lies := t.lies_lattice
  le := t.lattice_le
  ge := ball_within t.ball_le_lattice 0
  mem {Y} y r := by
    suffices ∀ δ j, 𝓡.Mem (Y • stair κ 𝒜 δ j) from 𝓡.closed.mem_of_tendsto (t.tendsto_smul_stair y) (.of_forall fun _ => this ..)
    intro δ j
    induction j with
    | zero => simpa [stair] using 𝓡.bot
    | succ j ih =>
      have := lies_stair (κ := κ) (𝒜 := 𝒜) δ j
      have := 𝒜.on_polys (κ := κ) (v := (j + 1) * δ)
      rw [stair, smul_sup_eq, smul_twist, smul_lat]
      exact 𝓡.sup ih (𝓡.mem_twist _ (𝓡.inf (f _) (𝓡.pow r)))
  far {Λ c X} l x h := by
    suffices ∀ δ ≥ 0, ∀ j : ℕ, 𝓡.Far Λ (Nat.card κ * c) (X • (stair κ 𝒜 δ j ⊔ twist (j * δ) (lat (𝒜.deep κ (j * δ))))) from
      .of_tendsto (t.tendsto_smul_stair x) <| (eventually_gt_atTop 0).mono fun n p => by
        have e : n * (Nat.card κ / n : ℝ) = Nat.card κ := by field_simp
        simpa [e, 𝒜.deep_eq_bot] using this (Nat.card κ / n) (by positivity) n
    intro δ z j
    induction j with
    | zero => simpa [stair] using h.pow l κ
    | succ j ih =>
      have := lies_stair (κ := κ) (𝒜 := 𝒜) δ j
      have := on_deep (κ := κ) (𝒜 := 𝒜) (a := j * δ)
      have i := (twist_le_twist (by linarith : j * δ ≤ (j + 1) * δ) le_rfl).trans (le_stair (κ := κ) (𝒜 := 𝒜) δ j)
      rw [smul_sup_eq] at ih
      rw [Nat.cast_succ, stair, sup_assoc, ← Hom.map_sup, lat_polys_sup_deep, ← lat_polys_sup_deep (𝒜 := 𝒜) (j * δ), Hom.map_sup, ← sup_assoc, sup_of_le_left i, smul_sup_eq]
      convert ih.shift l (f (j * δ)) (d (j * δ)) (le_bot_iff.1 fun y m => (𝒜.mem_polys.1 m.1).symm.trans (𝒜.mem_deep.1 m.2) |> Lin.Sub.mem_bot.2)
        ((smul_le_span ..).trans (sub.mono (span_le_iff.2 (stair_le_polys z j)))) ((smul_le_span ..).trans (by simp)) δ using 2
      simp only [smul_twist, twist_twist, add_one_mul, add_comm δ]

end Uniformiser

end RankTwoForms.Integers.Frames
