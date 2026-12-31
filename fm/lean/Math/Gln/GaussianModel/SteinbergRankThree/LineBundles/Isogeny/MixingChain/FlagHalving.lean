import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.SignActionFlags
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.OptimalSubsheaf
noncomputable section
namespace SteinbergRankThree.Isogeny.GaussianMixingBounds
open GaussianFoundations Flag Lin.Sub Sheaf Filter
open scoped UpperHalfPlane Topology
variable {K : Lin} [Ranked K] [Scalars K] [Complete K] {ν ι : Type} [Fintype ν] [Fintype ι] {τ : Bool → ℍ} {V : ι → Twist τ ν} {Z : Cls ν}
  {y z P Q : GaussianFoundations.Flag (Subsheaf K ν ι)} {U U' : Subsheaf K ν ι} {a b u : ℝ}

theorem halved (L : Lin) [Scalars L] : Halved L := fun {_ _ _ x} m => by
  simpa [← two_smul ℂ x] using SMulMemClass.smul_mem (2 : ℂ)⁻¹ m

theorem algebraic_signs (h : Algebraic V U) (S) : Algebraic V (U.map (signs S)) ∧ cls V (U.map (signs S)) = cls V U := by
  classical
  let A (_ : Point ν) : Matrix ι ι ℂ := fun k i => (if k = i then if k ∈ S then -1 else 1 else 0 : ℤ)
  have m : IsMap V V A := fun k i => ⟨differentiable_const _, fun f s x p y => by
    by_cases e : k = i
    · have a : (0 : Twist τ ν).M = 0 := rfl
      have b : (0 : Twist τ ν).c = 0 := rfl
      simp [A, e, Twist.deg, Twist.par, a, b, lineTwist, multiplier]
    · simp [A, e]⟩
  have e : Sheaf.image A U = U.map (signs S) := by
    ext w; rw [Sheaf.mem_image (A := A) _ fun _ _ => differentiable_const _, Lin.Sub.mem_map]
    refine exists_congr fun v => and_congr_right' (Eq.congr_left (funext fun k => ?_))
    change ∑ i, fnOp K ((if k = i then if k ∈ S then -1 else 1 else 0 : ℤ) : entire (Point ν)) (v i) = _
    rw [Fintype.sum_eq_single k fun i n => by simp [n.symm]]
    by_cases m : k ∈ S <;> simp [m]
  rw [← e]
  refine ⟨h.image m, h.cls_image m fun x v w e => funext fun k => ?_⟩
  have := congrFun e k
  by_cases m : k ∈ S <;> simpa [Matrix.mulVec, dotProduct, A, m] using this

variable (V Z) in
structure Cools (y P : GaussianFoundations.Flag (Subsheaf K ν ι)) : Prop where
  pos : Z.Pos
  flat : ∀ i, (V i).cls.deg Z = 0
  best (u : ℝ) : IsBest V ⊥ ⊤ (P u) Z fun S => y.meanOn S - u * rk S

omit [Complete K] in
theorem le_best {φ} (h : IsBest V ⊥ ⊤ U Z φ) (k : Algebraic V U') : (cls V U').deg Z + φ U' ≤ (cls V U).deg Z + φ U := h.le _ ⟨k, bot_le, le_top⟩

theorem deg_bot : (cls V (⊥ : Subsheaf K ν ι)).deg Z = 0 := by simp [Cls.deg]

theorem deg_top (h : ∀ i, (V i).cls.deg Z = 0) : (cls V (⊤ : Subsheaf K ν ι)).deg Z = 0 := by
  simp only [cls_top, Cls.deg, Finset.sum_apply, Finset.sum_mul, Matrix.trace_sum] at h ⊢; rw [Finset.sum_comm]; simp only [h, Finset.sum_const_zero]

theorem exists_cools (pos : Z.Pos) (flat : ∀ i, (V i).cls.deg Z = 0) (s : y.LawSupportedIn (.Icc 0 1)) :
    ∃ P, Cools V Z y P ∧ P.LawSupportedIn (.Icc 0 1) ∧ P.mean = y.mean := by
  have nn : Z.Nonneg := fun f => (pos f).posSemidef
  have mono {S T} (l : S ≤ T) : y.meanOn S ≤ y.meanOn T := by simpa using le_meanOn_sub l (le_top.trans (lawSupportedIn_Icc_iff.1 s).1.ge)
  have lip : LipschitzWith 1 y.meanOn := .of_le_add fun S T => by
    linarith [mono (inf_le_right : S ⊓ T ≤ T), meanOn_sub_le (inf_le_left : S ⊓ T ≤ S) s, excess_eq_rank_sub_rank_inf₂ S T, excess_le_dist₂ S T]
  have (u : ℝ) : ∃ U, IsBest V ⊥ ⊤ U Z fun S => y.meanOn S - u * rk S :=
    exists_isBest algebraic_bot bot_le pos (lip.sub ((lipschitzWith_smul u).comp lipschitz_rk)) fun S T => by
      linear_combination meanOn_super (le_refl y) S T + u * rk_sup_add_inf S T
  choose U h using this
  have neg (u) : (cls V (U u)).deg Z ≤ 0 := by simpa using (h u).mem.1.deg_le nn fun i => (flat i).le
  have anti : Antitone U := fun u v l => (h v).mono (h u) nn <| by
    linear_combination meanOn_super (le_refl y) (U v) (U u) + u * rk_sup_add_inf (U v) (U u) +
      mul_le_mul_of_nonneg_left (rk_mono (inf_le_left : U v ⊓ U u ≤ _)) (sub_nonneg.2 l)
  have top : U 0 = ⊤ := top_unique <| (h 0).largest _ ⟨algebraic_top, bot_le, le_rfl⟩ <| by linarith [deg_top (K := K) flat, neg 0, mono (le_top : U 0 ≤ ⊤)]
  have bot {u} (l : 1 < u) : U u = ⊥ := by
    have a := le_best (h u) algebraic_bot
    have b := meanOn_sub_le (bot_le : ⊥ ≤ U u) s
    simp only [deg_bot, meanOn_bot, rk_bot] at a b
    exact rk_eq_zero.1 (by nlinarith [neg u, rk_nonneg (U u)])
  have t := Tame.of_bounded anti top (bot one_lt_two)
  have e (u) : reg U t u = U u := by
    set R := reg U t u
    have k {ε} (p : 0 < ε) : R ∈ {S | Algebraic V S ∧ (cls V (U u)).deg Z + (y.meanOn (U u) - u * rk (U u)) - (y.meanOn R - u * rk R) - ε ≤ (cls V S).deg Z} := by
      have l := tendsto_reg t u
      have c : Continuous fun x : ℝ × Subsheaf K ν ι => x.1 * rk (U u) + y.meanOn x.2 - x.1 * rk x.2 := by fun_prop
      refine (isClosed_algebraic pos _).mem_of_tendsto l ?_
      filter_upwards [((c.tendsto _).comp ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk_nhds l)).eventually_lt_const
        (lt_add_of_pos_right _ p)] with v n
      exact ⟨(h v).mem.1, by dsimp at n; linarith [le_best (h v) (h u).mem.1]⟩
    exact le_antisymm ((h u).largest _ ⟨(k one_pos).1, bot_le, le_top⟩ (le_of_forall_pos_le_add fun _ p => by linarith [(k p).2])) (le_reg t u)
  refine ⟨reg U t, ⟨pos, flat, fun u => e u ▸ h u⟩, lawSupportedIn_Icc_iff.2 ⟨(e 0).trans top, fun u l => (e u).trans (bot l)⟩, ?_⟩
  rw [mean_of_slopes (M := fun u => (cls V (U u)).deg Z + (y.meanOn (U u) - u * rk (U u)))
    (fun u v => by rw [e]; linarith [le_best (h v) (h u).mem.1]) zero_le_two ((e 0).trans top) ((e 2).trans (bot one_lt_two))]
  rw [top, bot one_lt_two, deg_bot, deg_top flat]; simp

namespace Cools
variable (h : Cools V Z y P)
include h

omit [Complete K] in
theorem algebraic (u) : Algebraic V (P u) := (h.best u).mem.1

theorem mono (k : Cools V Z z Q) (l : y.shift (-a) ≤ z) (u) : P (u + a) ≤ Q u :=
  (h.best _).mono (k.best u) (fun f => (h.pos f).posSemidef) <| by
    have := meanOn_super l (P (u + a)) (Q u)
    simp only [meanOn_shift] at this; linear_combination this + u * rk_sup_add_inf (P (u + a)) (Q u)

theorem meanExcess_le_of_mean_eq (k : Cools V Z z Q) (s : y.LawSupportedIn (.Icc 0 1)) (t : z.LawSupportedIn (.Icc 0 1)) (e : Q.mean = z.mean) (p : 0 ≤ a) : lag a P Q ≤ lag a y z := by
  rw [lawSupportedIn_Icc_iff] at s t
  obtain ⟨R, r, -, m⟩ := exists_cools (y := y.shift (-a) ⊔ z) h.pos h.flat
    (lawSupportedIn_Icc_iff.2 ⟨by simp [t.1], fun u l => by simp [t.2 u l, s.2 (u + a) (by linarith)]⟩)
  rw [(integrates_meanExcess a y z).unique (integrates_rk_sub (y.shift (-a) ⊔ z) z) (by simp [exc]), ← m, ← e]
  exact (integrates_meanExcess ..).le (integrates_rk_sub R Q) fun u =>
    sub_le_sub_right (rk_mono (sup_le (h.mono r le_sup_left u) (by simpa using k.mono (a := 0) r (by simp) u))) _

theorem map_signs (S) : Cools V Z (y.map (signMap S)) (P.map (signMap S)) := by
  have e := isEmb_signMap (L := Fn K (Point ν)) S
  have k (u) {T} (t : Algebraic V T) : (cls V (signMap S T)).deg Z + ((y.map (signMap S)).meanOn (signMap S T) - u * rk (signMap S T)) =
      (cls V T).deg Z + (y.meanOn T - u * rk T) := by rw [e.meanOn, e.rk_eq, signMap_apply, (algebraic_signs t S).2]
  have onto {T : Subsheaf K ν ι} (t : Algebraic V T) : ∃ U, Algebraic V U ∧ signMap S U = T :=
    ⟨_, (algebraic_signs t S).1, by ext; simp [-Lin.Sub.mem_map, mem_map_signs]⟩
  refine ⟨h.pos, h.flat, fun u => ⟨⟨(algebraic_signs (h.algebraic u) S).1, bot_le, le_top⟩, ?_, ?_⟩⟩ <;> intro T m <;>
    obtain ⟨U, a, rfl⟩ := onto m.1 <;> rw [Flag.map_apply, k u a, k u (h.algebraic u)]
  exacts [le_best (h.best u) a, fun l => (signMap S).mono ((h.best u).largest _ ⟨a, bot_le, le_top⟩ l)]

theorem dist_le (e : P.mean = y.mean) {φ v} (i : Integrates φ v) (k : ∀ t, Algebraic V (y t) ∧ -φ t ≤ (cls V (y t)).deg Z) (p : 0 < a) :
    dist y P ≤ 2 * (v / a + a * Fintype.card ι) := by
  have nn : Z.Nonneg := fun f => (h.pos f).posSemidef
  rw [dist_eq_two_mul_meanExcess e.symm]; gcongr
  refine ((integrates_meanExcess ..).le ((i.mul a⁻¹).add (integrates_rk_sub (P.shift a) P)) fun t => ?_).trans_eq (by simp; ring)
  have l : exc (y t) (P (t - a)) ≤ a⁻¹ * φ t := by
    rw [le_inv_mul_iff₀ p, excess_eq_rank_sub_rank_inf₂]
    have b := h.algebraic (t - a)
    linear_combination le_best (h.best (t - a)) ((k t).1.sup b) + (k t).1.super b nn + ((k t).1.inf b).deg_le nn (fun i => (h.flat i).le) + (k t).2 +
      meanOn_super (le_refl y) (y t) (P (t - a)) + le_meanOn_sub (inf_le_left : y t ⊓ P (t - a) ≤ _) (le_refl (y t)) +
      (t - a) * rk_sup_add_inf (y t) (P (t - a))
  rw [add_zero, shift_apply]
  linarith [excess_triangle₄ (y t) (P (t - a)) (P t), excess_of_ge₂ (P.antitone (sub_le_self t p.le))]
