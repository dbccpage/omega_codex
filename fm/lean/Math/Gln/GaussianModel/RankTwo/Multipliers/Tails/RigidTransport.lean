import Gln.GaussianModel.RankTwo.Multipliers.Tails.Transport
import Gln.GaussianModel.RankTwo.TameSystems.Norm.Main

noncomputable section
namespace RankTwoForms.Tails
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Lin.Sub Filter Topology Real

theorem Pt.Gives.exists_shift {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {p : Pt k F} {J} {Q P Z G H : Sys Ω} {ε : ℝ} (gives : p.Gives J) (oQ : Q.Over k F)
    (oP : P.Over k F) (rigid : Rigid k p.sites p.part p.value p.mass (ε / 3) Z G H) (g : p.Gen (ε / 3) (Q * (Z * sys H.source ⊥))) (e0 : 0 ≤ ε) (oZ : Z.Over k F)
    (oH : H.Over k F) : ∃ x : Pt k F, x.Gives (fun X => J (Q * X) * P) ∧ x.mass = p.mass * Q.rank * P.rank ∧ (∀ X, p.Gen ε (Q * X) → X.Over k F → x.Gen ε X) ∧
      Rigid k x.sites x.part x.value x.mass ε Z G H := by
  obtain ⟨S, T, U, D, E, c, W, K, K', R, rig, rfl, rfl, rfl⟩ := rigid.exists_rig oZ oH
  have ⟨u, _, _, _, _, _, _, _, _, _, _⟩ := rig.sites
  obtain ⟨N, A, S₁, s₁, _, oN, oA, rfl⟩ := Q.exists_off (p.countable.union u)
  obtain ⟨M, B, S₂, s₂, _, oM, oB, rfl⟩ := P.exists_off ((p.countable.union u).union s₁)
  rw [sys_source_bot, ← mul_assoc] at g
  obtain ⟨q, gives, place, part, mass, value, gen⟩ := gives.exists_product oQ oP s₁ s₂ (by and_intros <;> sites)
  refine ⟨q, gives, by simpa using mass, gen, S, D, E, W, K, K', R, ⟨rfl, rfl, rfl⟩, ?_, ⟨rig.quot, rig.mem.2.2.2.2.2, rig.le⟩, ?_, ?_⟩
  all_goals simp only [place, part, mass, value, Sys.rank_sys, Sys.size_sys]
  · and_intros <;> sites
  · linarith [rig.span, mul_nonneg e0 (mul_nonneg (exc_nonneg D E) (rk_nonneg W))]
  · rw [inf_right_comm, sup_right_comm, Cut.excess_inf_sup_of_indep (by apart), inf_assoc]
    have := exc_nonneg M B
    linear_combination exc M B * rig.null_mul g (Sys.over_sys.1 oQ).1 (Sys.over_sys.1 oQ).2.1 (by sites) (by sites)

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {𝓕 : Varieties Ω (Fin 2)}

variable (𝓕) in
structure Points where
  pt (n : I) : Pt (𝓕.const n) (𝓕.field n)
  J (n : I) : Sys (Ω n) → Sys (Ω n)
  gives (n : I) : (pt n).Gives (J n)

namespace Points
variable (φ : Points 𝓕) (X Z G H : ∀ n, Sys (Ω n))

def jets (n : I) : Sys (Ω n) := φ.J n (X n)

structure Good : Prop where
  gen : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, (φ.pt n).Gen ε (X n)
  rational : 𝓕.Rational (φ.jets X)

protected def Rigid : Prop :=
  ∀ η > 0, ∀ᶠ n in 𝓕.𝒰, letI p := φ.pt n; Rigid (𝓕.const n) p.sites p.part p.value p.mass η (Z n) (G n) (H n)

variable {φ X Z G H} {Y P Q L T V : ∀ n, Sys (Ω n)} {j : I → ℕ} {u v τ ε : ℝ}

theorem Good.over (x : φ.Good X) : 𝓕.Over X := (x.gen 1 one_pos).mono fun _ h => h.over

theorem Good.tendsto_rank (x : φ.Good X) : Tendsto (fun n => (φ.jets X n).rank / ((φ.pt n).mass * (X n).rank)) 𝓕.𝒰 (𝓝 1) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => (x.gen ε e).mono fun n h => by
    obtain ⟨N, A, _, -, _, _, _, eq⟩ := (X n).exists_off (φ.pt n).countable
    rw [← eq] at h
    have pos := mul_pos (φ.pt n).mass_pos h.pos
    rw [jets, ← eq, φ.gives n h.source h.kernel (by sites) (by sites), Sys.rank_sys, Sys.rank_sys, Metric.mem_closedBall, Real.dist_eq, div_sub_one pos.ne', abs_div,
      abs_of_pos pos, div_le_iff₀ pos]
    exact h.share rfl (by sites) (by sites) (by sites) h.source le_rfl

theorem Good.incl (x : φ.Good X) (z : φ.Good (X * Y)) (y : 𝓕.Over Y) : 𝓕.Incl (φ.jets X) (φ.jets (X * Y)) := fun ε e => by
  filter_upwards [x.gen (ε / 4) (by positivity), z.gen (ε / 4) (by positivity), y, z.tendsto_rank.eventually_const_le one_half_lt_one] with n g g' o large
  have gives := φ.gives n
  simp only [jets, Pi.mul_apply] at g' large ⊢
  generalize φ.pt n = p, X n = X', Y n = Y' at *
  obtain ⟨S, N, A, -, rfl, -, s, _, _, _, -⟩ := p.exists_fresh g.over p.countable
  obtain ⟨_, M, B, a, rfl, b, -, _, _, _, _⟩ := p.exists_fresh o (p.countable.union s)
  have ⟨kM, fB, rM⟩ := Sys.over_sys.1 o
  have inj := g.inj g' kM fB b.toTriv le_rfl bot_le (p.sites ∪ S)
  rw [le_div_iff₀ (mul_pos p.mass_pos g'.over.pos), Sys.rank_mul, Sys.rank_sys, Sys.rank_sys] at large
  rw [Cut.sys_mul (by sites)] at g' large ⊢
  have le := p.value_le g.source g.kernel kM fB b.le
  refine ⟨a, p.part ⊓ N ⊓ a, p.value N A, _, _, b.mem, fun z => by simp [← b.rk, z] at rM, ?_, (gives g'.source g'.kernel (by sites) (by sites)).symm,
    by have := b.le; order, ?_, ?_⟩
  · rw [gives g.source g.kernel (by sites) (by sites), Cut.sys_mul (by apart), sup_bot_eq]
  · simp only [bot_inf_eq, sup_bot_eq] at inj
    rw [mul_comm, ← Cut.excess_inf_of_indep (by apart) (by apart), excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂ (_ ⊓ a)] at inj
    rw [dist_of_le (by order)]
    linear_combination inj + ε * large
  · have := g'.excess_le_of_constant_le g'.source (Class.inf _ g.source b.mem) le_rfl (inf_le_inf_left _ b.le)
    rw [Cut.excess_sup_of_le₄ (inf_le_inf_left N b.le), Cut.excess_inf_sup_of_indep (N := N) (by sites), Cut.excess_inf_sup_of_indep (N := N) (by sites), b.eq, b.rk] at this
    rw [sup_comm, inf_assoc]
    linear_combination this + ε * large

variable [∀ n, Complete (Ω n)]

theorem Good.tendsto_raw_skew (x : φ.Good X) (p : 𝓕.Over P) (i) (u0 : 0 ≤ u) (v0 : 0 ≤ v) :
    Tendsto (fun n => raw ((𝓕.term n).height i) (u * 𝓕.unit n) (v * 𝓕.unit n) (φ.J n (X n) * P n) / ((φ.pt n).mass * (X n).rank * (P n).rank) / 𝓕.unit n) 𝓕.𝒰
      (𝓝 (𝓕.skew (φ.jets X * P) i u v)) := by
  refine Tendsto.congr' ?_ (mul_one (𝓕.skew _ i u v) ▸ ((x.rational.over.mul p).tendsto_skew i u0 v0).mul x.tendsto_rank)
  filter_upwards [x.rational.over] with n o
  have := o.pos
  simp only [Norms.skew, raw, low, Pi.mul_apply, Sys.rank_mul, jets] at this ⊢
  field_simp

theorem transport {𝓛 : Submonoid (∀ n, Sys (Ω n))} (good : ∀ X ∈ 𝓛, φ.Good X) (rigid : φ.Rigid Z G H) (q : Q ∈ 𝓛) (l : L ∈ 𝓛) (t : T ∈ 𝓛) (z : Z ∈ 𝓛) (m : V ∈ 𝓛)
    (fill : (fun n => (V n).fill (𝓕.const n)) ∈ 𝓛) (w : (fun n => sys (H n).source ⊥) ∈ 𝓛) (g : 𝓕.Over G) (h : 𝓕.Rational H) (p : 𝓕.Rational P)
    (size : ∃ C : ℝ, ∀ᶠ n in 𝓕.𝒰, (H n).size ≤ C * (H n).rank) (rank : ∀ᶠ n in 𝓕.𝒰, (G n).rank ≤ (1 + ε) * (H n).rank) (time : 𝓕.Timed V j τ) (short : τ < 1 / 2)
    (exact : 𝓕.HasCut V j (exp (-τ)) L) (cut : 𝓕.HasCut V j (1 - ε) (T * G)) (e0 : 0 < ε) (e1 : 3 * ε ≤ 1) (i) (u0 : 0 ≤ u) :
    exp (-τ) * ((1 - 3 * ε) * 𝓕.upper (φ.jets (Q * L) * P) i u + 3 * ε * 𝓕.upper (φ.jets Q * P) i u - 𝓕.upper (φ.jets (Q * T) * (P * H)) i u) ≤
      𝓕.deg (φ.jets (Q * (T * L))) i - exp (-τ) * 𝓕.deg (φ.jets (Q * T)) i - (1 - exp (-τ)) * 𝓕.deg (φ.jets (Q * (T * V))) i := by
  obtain ⟨⟨C, size⟩, ⟨σ, Y, s, exact⟩, σ', Y', s', cut⟩ := And.intro size (And.intro exact cut)
  have ok {X} (x : X ∈ 𝓛) := good _ (𝓛.mul_mem q x)
  have main (v : ℝ) (uv : u ≤ v) : letI f (X P u) := 𝓕.skew (φ.jets X * P) i u v
      exp (-τ) * ((1 - 3 * ε) * (f (Q * L) P v - f (Q * L) P u) + 3 * ε * (f Q P v - f Q P u) + f (Q * T) (P * H) u) +
        (1 - exp (-τ)) * f (Q * (T * V)) (P * H) v ≤ f (Q * (T * L)) (P * H) v := by
    have v0 := u0.trans uv
    have lim {X} (x : φ.Good X) := (x.tendsto_raw_skew p.over i v0 v0).sub (x.tendsto_raw_skew p.over i u0 v0)
    have first := (((lim (ok l)).const_mul (1 - 3 * ε)).add ((lim (good _ q)).const_mul (3 * ε))).add ((ok t).tendsto_raw_skew (p.mul h).over i u0 v0)
    have second := (ok (𝓛.mul_mem t m)).tendsto_raw_skew (p.mul h).over i v0 v0
    have third := (ok (𝓛.mul_mem t l)).tendsto_raw_skew (p.mul h).over i v0 v0
    have limit {a b c : ℝ} (le : ∀ᶠ η : ℝ in 𝓝[>] 0, (exp (-τ) - η ^ 3 / 1000) * a + (1 - 4 * (η ^ 3 / 1000)) * (1 - exp (-τ)) * b - 22 * η * v * C ≤ c) :
        exp (-τ) * a + (1 - exp (-τ)) * b ≤ c :=
      le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) le
    have small : ∀ᶠ η : ℝ in 𝓝 0, (ε + η ^ 3 / 1000) * (1 + ε) + η ^ 3 / 1000 * C < 3 * ε :=
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by nlinarith)
    refine limit ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos, nhdsWithin_le_nhds small] with η ⟨η0, η1⟩ (small : _ < _)
    obtain ⟨d, deep⟩ := exists_nat_ge (64 / η ^ 3)
    have δ0 : 0 < η ^ 3 / 1000 := by positivity
    have δ1 : 1000 * (η ^ 3 / 1000) ≤ η ^ 3 := by linarith
    generalize η ^ 3 / 1000 = δ at *
    refine le_of_tendsto_of_tendsto ((((time.tendsto_pow.sub_const δ).mul first).add (((time.tendsto_pow.const_sub 1).const_mul _).mul second)).sub_const _) third ?_
    let X : Fin 9 → ∀ n, Sys (Ω n) := ![1, L, T, Z, T * Z, T * Z * fun n => sys (H n).source ⊥, L * T, V, fun n => (V n).fill (𝓕.const n)]
    have mem (c : Fin (d + 2) → Fin 9) : ∏ a, X (c a) ∈ 𝓛 := 𝓛.prod_mem fun a _ => by
      generalize c a = b; revert b; simp [X, Fin.forall_fin_succ, Submonoid.mul_mem, l, t, z, m, w, fill]
    filter_upwards [eventually_all.2 fun c => ((ok (mem c)).gen δ δ0).and (good _ (mem c)).over, (good _ q).over, p.over, g, h.over, size, rank,
      rigid (δ / 3) (by positivity), (ok (𝓛.mul_mem z w)).gen (δ / 3) (by positivity),
      time.thin.eventually_lt_const one_pos, time.time.eventually_le_const short, exact.cut δ δ0, cut.cut δ δ0, exact.over, cut.over, (good _ z).over,
      (time.tendsto_pow.sub_const δ).eventually_lt exact.share (by linarith), cut.share.eventually_const_le (u := 1 - ε - δ) (by linarith)]
      with n gen oQ oP oG oH size rank rigid gZ thin short cutL cutT oL oT oZ exact large
    obtain ⟨x, gives, mass, keeps, rigid⟩ := (φ.gives n).exists_shift oQ oP rigid gZ δ0.le oZ oH
    have := x.transport ((𝓕.term n).height i) (𝓕.term n).rich (mul_nonneg u0 (𝓕.unit_pos n).le) (mul_le_mul_of_nonneg_right uv (𝓕.unit_pos n).le) (θ := 1 - 3 * ε) gives
      ⟨by simp, fun W m => ?_⟩ η0 η1 δ0.le δ1 ((div_le_iff₀ (by positivity)).1 deep) rigid oG oH thin short cutL ((le_div_iff₀ oL.pos).1 exact.le) cutT ?_
      (by linarith) (by linarith)
    · have pos := 𝓕.unit_pos n
      grw [(div_le_iff₀ oH.pos).2 size] at this
      simp only [Pi.mul_apply, Sys.rank_mul, mass, mul_one, Sys.rank_one, mul_assoc (φ.J n _)] at this ⊢
      linear_combination this / 𝓕.unit n + 22 * η * v * C * mul_inv_cancel₀ pos.ne'
    · obtain ⟨c, rfl⟩ := Set.mem_pow.1 m
      have e (a) : ∃ b, X b n = c a := by simpa [X, Fin.exists_fin_succ, eq_comm (b := (c a).1), -Subtype.coe_prop] using (c a).2
      choose b e using e
      simpa only [List.prod_ofFn, Finset.prod_apply, e] using keeps _ (gen b).1 (gen b).2
    · rw [le_div_iff₀ oT.pos, Pi.mul_apply, Sys.rank_mul] at large
      have := (T n).rank_nonneg
      have := oH.pos
      linear_combination large + (T n).rank * ((ε + δ) * rank + δ * size + (H n).rank * small.le)
  have tail {X P} (x : φ.Good X) (p : 𝓕.Rational P) := (x.rational.mul p).tendsto_tilt_sub true i u0
  have deg {X} (x : X ∈ 𝓛) := (((ok x).rational.mul (p.mul h)).tendsto_deg i).comp tendsto_natCast_atTop_atTop
  have := le_of_tendsto_of_tendsto ((((((tail (ok l) p).const_mul (1 - 3 * ε)).add ((tail (good _ q) p).const_mul (3 * ε))).add
    (((ok t).rational.mul (p.mul h)).tendsto_sideTail true i u0)).const_mul (exp (-τ))).add ((deg (𝓛.mul_mem t m)).const_mul (1 - exp (-τ))))
    (deg (𝓛.mul_mem t l)) ((tendsto_natCast_atTop_atTop.eventually_ge_atTop u).mono fun v l => by
      simpa only [skew_eq_tilt, cond_true, Function.comp_apply] using main v l)
  have e (X) : 𝓕.sideTail true X i u = 𝓕.upper X i u := rfl
  have e' {X} (x : X ∈ 𝓛) := deg_mul (ok x).rational (p.mul h) i
  simp only [e, e' t, e' (𝓛.mul_mem t m), e' (𝓛.mul_mem t l)] at this
  linarith

end Points
end RankTwoForms.Tails
