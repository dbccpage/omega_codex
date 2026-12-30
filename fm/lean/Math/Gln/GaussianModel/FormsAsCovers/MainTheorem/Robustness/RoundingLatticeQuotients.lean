import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.NearlyRegularModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.IrregularityRank

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness
open CategoryTheory Limits QuaternionForms RamanujanBound RamanujanBound.Axes Filter Topology Finset Transport Ranks
open Language.Thick (coh)
open Transport.Frame (irreg irreg_nonneg)
open Gauged (gauge)
open scoped ENNReal
variable {ι : Type} {𝒰 : Ultrafilter ι} {r K N : ℕ} {m η θ : ℝ}

structure Ranks.Stage.Acts (l : Stage r) {V : Type} [AddCommGroup V] [Module l.c.R V] (φ : l.B →+* Module.End l.c.R V) : Prop where
  injective : ∀ s ∈ l.κ.U, Function.Injective (φ s)
  some : ∀ t ≥ (0 : ℝ), ∃ s ∈ l.κ.U, s ∈ l.𝒜 (t • l.h)
  unit : l.κ.unit = ∅

theorem Ranks.IsBare.gauge_le {l : Stage r} [Gauged l.c.R] {V : Type} [AddCommGroup V] [Module l.c.R V] {φ : l.B →+* Module.End l.c.R V} {A C : Robustness.Sub l.𝒜 φ} {𝔸 Q}
    (q : IsBare l 𝔸 K N (A.sp C) Q) (acts : l.Acts φ) (fin : A.IsFinite) (top : (Gauged.gauge (A.row (N • l.h)) ⊥).toReal ≤ m) (p : θ ∈ Set.Icc 0 1) :
    l.κ.gauge l.h θ Q ≤ 2 * N * m * θ := by
  let f (c) := (Gauged.gauge (A.row c) ⊥).toReal
  have le (c) : len ((A.sp C).obj c) ≤ f c := fin.len_sp_obj_eq_toReal.trans_le (ENNReal.toReal_mono (fin c) (Gauge.anti_right _ bot_le))
  have step {s a b} (u : s ∈ l.κ.U) (k : s ∈ l.𝒜 (b - a)) : len ((A.sp C).obj b) + f a ≤ rank ((A.sp C).act a b s) + f b := by
    have sub := Submodule.map_le_iff_le_comap.2 (A.stable k)
    have ne {X} (x : X ≤ A.row b) (Y) : Gauged.gauge X Y ≠ ∞ := ne_top_of_le_ne_top (fin b) (Gauge.mono _ x bot_le)
    have x := congrArg ENNReal.toReal (Gauged.gauge.add_of_le sub bot_le)
    have y := Gauged.gauge.map_eq (acts.injective s u) (A.row a) ⊥
    rw [Submodule.map_bot] at y
    rw [ENNReal.toReal_add (ne le_rfl _) (ne sub _), y] at x
    rw [fin.len_sp_obj_eq_toReal, fin.rank_act k]
    linarith [ENNReal.toReal_le_add (Gauged.gauge.triangle _ _ (C.row b)) (ne le_rfl _) (ne sub _)]
  have bound {t : ℝ} (z : t ≤ N) : f (t • l.h) ≤ m := by
    obtain ⟨s, u, k⟩ := acts.some _ (sub_nonneg.2 z)
    rw [sub_smul, Nat.cast_smul_eq_nsmul] at k
    linarith [step u k, rank_le_tgt ((A.sp C).act (t • l.h) (N • l.h) s)]
  have ray : ∀ n ∈ Icc 1 N, len ((A.sp C).obj (n • l.h)) ≤ m := fun n k => (le _).trans (Nat.cast_smul_eq_nsmul ℝ n l.h ▸ bound (mod_cast (mem_Icc.1 k).2))
  have m0 := ENNReal.toReal_nonneg.trans top
  have θ0 := p.1
  have : thin l.κ.U l.h (θ • l.h) Q ≤ N * (0 + θ * m) := thin_le_of (by positivity) fun s u k => q.loss_ray s (m - f ·) p.1 p.2 le_rfl
    (Dom.refl (l.A.nef.smul_mem p.1 l.ample.nef)) ray fun n j a => ⟨fun b => by
      have := bound (t := n + 2 + j * θ) (by linarith [show (n + 3 : ℝ) ≤ N from mod_cast a])
      rw [show (n + 2 + j * θ) • l.h = (n + 2) • l.h + j • θ • l.h by module] at this
      constructor <;> linarith [le ((n + 2) • l.h + j • θ • l.h)],
    fun _ => by linarith [step (a := (n + 2) • l.h + j • θ • l.h) (b := (n + 2) • l.h + j • θ • l.h + θ • l.h) u (by rwa [add_sub_cancel_left])]⟩
  unfold Kind.gauge; linarith [mul_le_mul_of_nonneg_left (q.size_ray ray) θ0]

variable {L : ι → Stage r} {M : ∀ i, (L i).Mod} {Q : ∀ i, (L i).Cx}

variable (𝒰 K η M Q) in
structure Ranks.IsNear : Prop where
  deep : IsDeep 𝒰 Q
  unit : ∀ᶠ i in 𝒰, (L i).κ.unit = ∅
  span : ∃ (T : ∀ i, (L i).Mod) (u : ∀ i, T i ⟶ M i) (v : ∀ i, T i ⟶ coh 0 (Q i)), ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 K,
    isoError ((u i).app (n • (L i).h)) ≤ η ∧ isoError ((v i).app (n • (L i).h)) ≤ η ∧ irreg (Q i) (n • (L i).h) ≤ η

theorem Ranks.IsNear.rank {t σ} (h : IsNear 𝒰 K η M Q) (pos : 0 < η) (e : Extends 𝒰 K t σ) : ∀ᶠ i in 𝒰, |σ M - t i (Q i)| ≤ (3 * K ^ 2 + 1) * η := by
  obtain ⟨T, u, v, near⟩ := h.span
  obtain ⟨m, b⟩ := (h.deep.isFit K).1
  have fit : IsFit 𝒰 K T ∧ IsFit 𝒰 K M := by
    constructor <;> exact ⟨m + 2 * η, ((b.and near).and h.unit).mono fun i ⟨⟨b, k⟩, z⟩ n l => ⟨by
      linarith [(b n l).1, k n l, abs_le.1 (abs_len_sub_le ((u i).app (n • (L i).h))), abs_le.1 (abs_len_sub_le ((v i).app (n • (L i).h)))], by simp [Kind.Inverts, z]⟩⟩
  have sum {f : ℕ → ℝ} (l : ∀ n ∈ Icc 1 K, f n ≤ η) : ∑ n ∈ Icc 1 K, f n ≤ K * η := (sum_le_card_nsmul _ _ _ l).trans (by simp)
  have one := e.near u fit.1 fit.2 (near.mono fun _ k => sum (k · · |>.1))
  have two := e.near v fit.1 ⟨m, b⟩ (near.mono fun _ k => sum (k · · |>.2.1))
  filter_upwards [near, e.rows h.deep pos] with i k l
  have := mul_le_mul_of_nonneg_left (sum (k · · |>.2.2)) K.cast_nonneg
  rw [abs_le] at *; constructor <;> linarith

theorem exists_near (r K : ℕ) [NeZero r] : ∀ᶠ N : ℕ in atTop, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {L : ι → Stage r} [∀ i, Gauged (L i).c.R] {V : ι → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module (L i).c.R (V i)] {φ : ∀ i, (L i).B →+* Module.End (L i).c.R (V i)} {A C : Subs φ} {η : ℝ},
    (∀ᶠ i in 𝒰, (L i).Acts (φ i) ∧ (A i).IsFinite ∧ (L i).κ.Small (L i).A ((N : ℝ)⁻¹ • (L i).h) ∧
      ∀ y ∈ (L i).κ.kill, ∀ D, (A i).row D ≤ ((C i).row (D + y.g)).comap (φ i y.x)) → gap 𝒰 (A.nth N) ⊥ ≠ ∞ →
    (∀ n ∈ Icc 1 (K + N), ∀ᶠ i in 𝒰, koszulHomologyLength₃ (L i).ample.axes (Subs.sp A C i) (n • (L i).h) ≤ η) → ∃ Q, IsNear 𝒰 K (N * η) (Subs.sp A C) Q :=
  (exists_bare r K).mono fun N round ι 𝒰 L _ V _ _ φ A C η good top flaws => by
  choose Q bare using fun i => round (L i) (L i).ample.axes rfl (Subs.sp A C i)
  choose T u v near using fun i => (bare i).near
  obtain ⟨m, b⟩ : ∃ m, ∀ᶠ i in 𝒰, (Gauged.gauge ((A i).row (N • (L i).h)) ⊥).toReal ≤ m :=
    ⟨_, ((ENNReal.tendsto_toReal top).comp (tendsto_gap ..)).eventually_le_const (lt_add_one _)⟩
  have lim := ((continuous_const_mul (2 * N * m)).tendsto' 0 0 (by simp)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have unit : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ∈ Set.Icc 0 1 := Icc_mem_nhdsGT one_pos
  refine ⟨Q, fun ε p => (unit.and (lim.eventually_le_const p)).mono fun θ k => (good.and b).mono fun i ⟨⟨acts, fin, small, kill⟩, b⟩ =>
    ⟨⟨squeeze_zero' (.of_forall fun _ => thin_nonneg ..) (unit.mono fun _ k => (le_add_of_nonneg_right (mul_nonneg k.1 (size_nonneg ..))).trans
      ((bare i).gauge_le acts fin b k)) lim, fun y k => (bare i).kill y (small.kill y k) fun n _ => RamanujanBound.rank_eq_zero_iff.1 ?_, by simp [acts.unit]⟩,
      ((bare i).gauge_le acts fin b k.1).trans k.2⟩, good.mono fun _ k => k.1.unit, T, u, v, ((eventually_all_finset _).2 flaws).mono fun i f n k => ?_⟩
  · rw [fin.rank_act (by simpa using y.mem), Gauge.eq_zero _ (Submodule.map_le_iff_le_comap.2 (kill y k _))]; rfl
  rw [mem_Icc] at k
  obtain ⟨_, l⟩ := near i (n • (L i).h) (nsmul_mem (L i).ample.nef n) (nef_sub (L i).ample.nef)
  replace l := l η fun j _ => ⟨f _ (mem_Icc.2 (by omega)), add_smul n j (L i).h ▸ f _ (mem_Icc.2 (by omega))⟩
  rw [isoError_of_isIso]
  refine ⟨?_, ?_, ?_⟩ <;> linarith [isoError_nonneg ((v i).app (n • (L i).h)), irreg_nonneg (Q i) (n • (L i).h)]

end FormsAsCovers.Summit.Robustness
