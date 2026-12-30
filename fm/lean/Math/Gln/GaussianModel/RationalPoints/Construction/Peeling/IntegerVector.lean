import Gln.GaussianModel.RationalPoints.Construction.Peeling.EulerCharacteristic
import Gln.GaussianModel.RationalPoints.Construction.Family.Main

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Topology Lin.Sub Fam Peel
variable {k : Type} [Field k] [Ground k] [Uncountable k] [CharZero k] {ι J : Type} [Finite ι] [Finite J] {L : Lin} [Module k L.M] [Linear k L] [Ranked L] [Complete L]
  {τ : Type} [Fintype τ] {Y Y' : (Fam (J → M k) L).Sub ι} {B : FibreDeg k L} {T : Vectors J τ} {t v : J → ℤ} {n : ℤ}

theorem Peel.fin_smul (z : n ≠ 0) : Fam.Fin (n • v) Y ↔ Fam.Fin v Y :=
  ⟨fun h => fin_of_span (s := {n • v}) (h := fun _ e => by rwa [e]) (z := z) (m := Submodule.subset_span rfl),
    fun h => fin_of_span (s := {v}) (h := by simpa) (z := one_ne_zero) (m := Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))⟩

theorem Peel.deg_smul (z : n ≠ 0) : Fam.deg (n • v) Y = n ^ 2 * Fam.deg v Y := by
  by_cases h : Fam.Fin v Y
  swap; simp only [Fam.deg, not_not.1 h, not_not.1 ((fin_smul z).not.2 h)]; simp
  have f (n : ℤ) : height (n • v) Y ≠ ⊤ := by
    obtain rfl | z := eq_or_ne n 0; exacts [zero_smul ℤ v ▸ fin_zero, (fin_smul z).2 h]
  have m : (fun n : ℤ => Fam.deg (n • v) Y) ∈ intForms ℤ := fun a b => by
    have := congrArg ENNReal.toReal (height_parallelogram (t := a • v) Y (b • v))
    rw [← add_smul, ← sub_smul, ← mul_add, ENNReal.toReal_mul, ENNReal.toReal_add (f _) (f _), ENNReal.toReal_add (f _) (f _)] at this
    simp only [Fam.deg, ENNReal.toReal_ofNat] at this ⊢; linarith
  simpa using IntForm.zsmul m n 1

@[simps] def Vectors.scale (T : Vectors J τ) (z : n ≠ 0) : Vectors J τ := ⟨fun i => T.p i / n ^ 2, fun i => n • T.v i, fun i => div_pos (T.pos i) (by positivity)⟩

namespace FibreDeg

theorem mix_scale (z : n ≠ 0) : B.mix ι (T.scale z) = B.mix ι T := by
  simp only [mix, Deg.mk.injEq]; constructor <;> ext Y
  · exact ⟨fun h => ⟨h.1, h.2, fun i => (fin_smul z).1 (h.3 i)⟩, fun h => ⟨h.1, h.2, fun i => (fin_smul z).2 (h.3 i)⟩⟩
  · congr 2 with i; simp only [Vectors.scale, deg_smul z]; field

variable (B T t Y) in
def chi : ℝ := limUnder atTop fun a : ℕ => (B.mix _ T).d (sec t Y a) - a * (B.mix ι T).d Y

variable (B T t Y) in
structure Tame : Prop where
  top : (B.mix ι T).Bounded (B.top ι J)
  bounded : (B.mix ι T).Bounded Y
  fin : Fam.Fin t Y

namespace Tame
variable (h : B.Tame Y T t)
include h

theorem lower : ∃ C, ∀ a : ℕ, 1 < a → B.Mem T (sec t Y a) ∧ C ≤ (B.mix _ T).d (sec t Y a) - a * (B.mix ι T).d Y := by
  obtain ⟨K, p⟩ := h.bounded
  have x : (B.along ι t).C Y := ⟨h.fin, p.mem.le⟩
  have x' : (B.along ι t).C (B.top ι J) := ⟨Class.pow _ (fin_const _), le_rfl⟩
  obtain ⟨C, H⟩ := Grids.exists_lower p.moderate (.const (((B.along ι t).small x x' x.2).comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))) h.top x x' x.2
  exact ⟨-C, fun a l => (H (B.grids T t (isBasis_std (k := k) a) l) (B.mem_sec_top T t a)).imp_right fun _ => by linarith [B.mix_sec_top (ι := ι) T t l.pos]⟩

theorem mem {a : ℕ} (l : 1 < a) : B.Mem T (sec t Y a) := (h.lower.choose_spec a l).1

theorem tendsto_chi : Tendsto (fun a : ℕ => (B.mix _ T).d (sec t Y a) - a * (B.mix ι T).d Y) atTop (𝓝 (B.chi Y T t)) := by
  obtain ⟨K, p⟩ := h.bounded; obtain ⟨C, low⟩ := h.lower
  refine tendsto_nhds_limUnder <| ((Tail.const (K := K) (tendsto_sub_nhds_zero_iff.2 ((tendsto_count h.fin).comp (tendsto_add_atTop_nat 2)))).exists_tendsto
    summable_zero (fun a => ?_) (.of_forall fun a => (low (a + 2) (by omega)).2)).imp fun _ =>
      (tendsto_add_atTop_iff_nat (f := fun a : ℕ => (B.mix _ T).d (sec t Y a) - a * (B.mix ι T).d Y) 2).1
  have := (mix_sec_succ_le (a := a + 2) (by omega) p.mem (h.mem (by omega)) K).2.trans p.h0_bot_le
  dsimp only [Function.comp]; rw [show ((a + 1 + 2 : ℕ) : ℝ) = (a + 2 : ℕ) + 1 from Nat.cast_succ _]; linarith

theorem tendsto_increment (i) :
    Tendsto (fun a => Fam.deg (T.v i) (sec t Y (a + 1)) - Fam.deg (T.v i) (sec t Y a)) atTop (𝓝 (Fam.deg (T.v i) Y)) := by
  have step {f : ℕ → ℝ} {d χ} (t : Tendsto (fun a => f a - a * d) atTop (𝓝 χ)) : Tendsto (fun a => f (a + 1) - f a) atTop (𝓝 d) := by
    convert ((t.comp (tendsto_add_atTop_nat 1)).sub t).add_const d using 2 <;> simp; ring
  have up {τ : Type} [Fintype τ] (B' : FibreDeg k L) (T' : Vectors J τ) (l : ∀ {κ : Type} [Finite κ] {X : (Fam (J → M k) L).Sub κ}, B.Mem T X → B'.Mem T' X) {ε} :=
    Deg.eventually_le (D := B'.mix ι T') (μ := fun _ => 1) (B := 1) (ε := ε) (l h.bounded.mem) (by simp)
      (by simpa using (step (tendsto_count h.fin)).sub_const (rk Y))
      fun s => (eventually_gt_atTop 0).mono fun a z => (mix_sec_succ_le z (l h.bounded.mem) (l (h.mem (by omega))) s).2.trans_eq (one_mul _).symm
  let B₀ : FibreDeg k L := { B with
    C := ⊤, scalars := ⟨fun _ => trivial⟩, d := fun _ => 0, mem_ambient := trivial, d_bot := rfl, d_right := by simp, kfibre := by simp, nonpos := by simp
    closed := fun _ _ t => isClosed_const (p := True ∧ t ≤ 0), general := fun _ => ⟨0, by simp⟩ }
  refine tendsto_of_sum (σ := Option τ) (p := Option.elim' 1 T.p) (d := Option.elim' (B.deg Y) fun i => Fam.deg (T.v i) Y)
    (g := Option.elim' (fun a => B.deg (sec t Y (a + 1)) - B.deg (sec t Y a)) fun i a => Fam.deg (T.v i) (sec t Y (a + 1)) - Fam.deg (T.v i) (sec t Y a))
    (Option.rec one_pos T.pos) ?_ (Option.rec (fun _ z => ?_) fun i _ z => ?_) i
  · convert step h.tendsto_chi using 2 <;> simp [mul_sub]; ring
  · simpa using up (τ := Empty) B ⟨nofun, nofun, nofun⟩ (fun h => ⟨h.1, h.2, nofun⟩) z
  · simpa [fun {κ : Type} [Finite κ] (X : (Fam (J → M k) L).Sub κ) => deg_eq (B := B₀) (Y := X) (r := 0) (.of_forall fun _ => rfl)] using
      up (τ := Unit) B₀ ⟨1, fun _ => T.v i, by simp⟩ (fun h => ⟨.of_forall fun _ => trivial, h.2, fun _ => h.3 i⟩) z

end Tame

variable (B T t Y) in
def twisted (φ : τ → ℤ) (a : ℕ) : ℝ := (B.twist ι (stdBasis k (a + 1)) T φ).d (moving (stdBasis k (a + 1)) (sec t Y (a + 1)))

variable (T t Y) in
def _root_.GaussianFoundations.Points.Construction.Vectors.cost (φ : τ → ℝ) : ℝ :=
  ∑ i, T.p i * (φ i * (Fam.deg (t + T.v i) Y - Fam.deg t Y - Fam.deg (T.v i) Y) + φ i ^ 2 * rk Y)

theorem Tame.tendsto_twisted (h : B.Tame Y T t) (y : ∀ v, Fam.Fin v Y) (s : ∀ᶠ a in atTop, ∀ v, Fam.Fin v (sec t Y a)) (z : n ≠ 0) (φ : τ → ℤ) :
    Tendsto (fun a : ℕ => B.twisted Y (T.scale z) t φ a - a * (B.mix ι T).d Y) atTop (𝓝 (B.chi Y T t - T.cost Y t fun i => φ i / n)) := by
  have h' : B.Tame Y (T.scale z) t := ⟨(mix_scale (ι := ι) (B := B) (T := T) z).symm ▸ h.1, (mix_scale (ι := ι) (B := B) (T := T) z).symm ▸ h.2, h.3⟩
  convert (h.tendsto_chi.add (tendsto_finsetSum .univ fun i _ => (tendsto_gain y s (h'.tendsto_increment i) (φ i)).const_mul ((T.scale z).p i))).congr'
    ((eventually_gt_atTop 0).mono fun a p => ?_) using 2
  · rw [sub_eq_add_neg, Vectors.cost, ← Finset.sum_neg_distrib]; congr 2 with i
    have : Fam.deg (n • T.v i + t) Y - Fam.deg (n • T.v i) Y - Fam.deg t Y = n * (Fam.deg (T.v i + t) Y - Fam.deg (T.v i) Y - Fam.deg t Y) := by
      obtain ⟨b, e, -⟩ := IntForm.exists_bil (deg_mem_intForms y)
      have := e (n • T.v i) t
      rw [map_zsmul, AddMonoidHom.smul_apply, e, zsmul_eq_mul] at this; linarith
    simp only [Vectors.scale, add_comm t, this]; field
  · rw [twisted, (twist_d p (h'.mem (by omega)) φ).2, mix_scale]; ring

theorem _root_.GaussianFoundations.Points.Construction.Peel.exists_fraction {P : (τ → ℝ) → Prop} {φ} (h : ∀ᶠ ψ in 𝓝 φ, P ψ) : ∃ (n : ℤ) (ψ : τ → ℤ), n ≠ 0 ∧ P fun i => ψ i / n := by
  obtain ⟨ε, z, h⟩ := Metric.eventually_nhds_iff.1 h
  obtain ⟨n, l⟩ := exists_nat_one_div_lt z
  refine ⟨n + 1, fun i => ⌊φ i * (n + 1)⌋, by omega, h ((dist_pi_lt_iff z).2 fun i => lt_trans ?_ l)⟩
  have p := n.cast_add_one_pos (α := ℝ)
  rw [dist_comm, Real.dist_eq]; push_cast; rw [sub_div' p.ne', Int.self_sub_floor, abs_of_nonneg (by positivity)]; gcongr; exact Int.fract_lt_one _

theorem chi_le (h : B.Tame Y T t) (h' : B.Tame Y' T t) (le : Y ≤ Y') (y : ∀ v, Fam.Fin v Y) (y' : ∀ v, Fam.Fin v Y')
    (s : ∀ᶠ a in atTop, ∀ v, Fam.Fin v (sec t Y a)) (s' : ∀ᶠ a in atTop, ∀ v, Fam.Fin v (sec t Y' a)) {l : ℝ} (top : (B.mix ι T).h0 Y Y' (-l) ≤ 0)
    (mean : (B.mix ι T).d Y' - (B.mix ι T).d Y = l * (rk Y' - rk Y)) (φ : τ → ℝ) :
    B.chi Y' T t - B.chi Y T t ≤ l * (Fam.deg t Y' - Fam.deg t Y) + (T.cost Y' t φ - T.cost Y t φ) := by
  by_contra! bad
  obtain ⟨n, ψ, z, bad⟩ := exists_fraction ((Continuous.tendsto (f := fun φ => l * (Fam.deg t Y' - Fam.deg t Y) + (T.cost Y' t φ - T.cost Y t φ))
    (by unfold Vectors.cost; fun_prop) φ).eventually_lt_const bad)
  have := le_of_tendsto_of_tendsto ((h'.tendsto_twisted y' s' z ψ).sub (h.tendsto_twisted y s z ψ)) (((tendsto_count h'.fin).sub (tendsto_count h.fin)).const_mul l) <|
    (eventually_gt_atTop 1).mono fun a p => by
      have G := mix_scale (ι := ι) (B := B) (T := T) z ▸ B.grids_twist (T.scale z) t ψ (isBasis_std (k := k) (a + 1)) p
      have x : (B.along ι t).C Y := ⟨h.fin, h.bounded.mem.le⟩
      have x' : (B.along ι t).C Y' := ⟨h'.fin, h'.bounded.mem.le⟩
      have := ((G.blocks h.bounded.mem h'.bounded.mem x x' le fun _ => l).le (B := 0) monotone_const (Grids.small x x' le)
        (.of_forall fun _ => Finset.sum_nonpos fun _ _ => by simpa using top)
        (twist_d p.pos (show (B.mix _ (T.scale z)).C _ by rw [mix_scale]; exact h'.mem (by omega)) ψ).1 (G.mono x x' le) le_rfl).2
      rw [G.rk_eq x, G.rk_eq x', along_h0, along_h0, h0_bot p.pos, h0_bot p.pos] at this
      simp only [twisted]; linear_combination this - (a : ℝ) * mean
  linarith

end FibreDeg
end GaussianFoundations.Points.Construction
