import Gln.GaussianModel.RankTwo.Multipliers.Tails.RigidTransport

noncomputable section
namespace SteinbergRankThree.Descent.Tower.Tails
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Lin.Sub Filter Topology Real RankTwoForms RankTwoForms.Tails

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {𝓕 : Varieties Ω (Fin 2)}

def NearlyRigid (φ : Points 𝓕) (𝓛 : Submonoid (∀ n, Sys (Ω n))) (G H : ∀ n, Sys (Ω n)) : Prop :=
  ∀ η > 0, ∃ Z ∈ 𝓛, ∀ᶠ n in 𝓕.𝒰, letI p := φ.pt n; Rigid (𝓕.const n) p.sites p.part p.value p.mass η (Z n) (G n) (H n)

variable [∀ n, Complete (Ω n)] {φ : Points 𝓕} {G H P Q L T V : ∀ n, Sys (Ω n)} {j : I → ℕ} {u τ ε : ℝ}

theorem transport {𝓛 : Submonoid (∀ n, Sys (Ω n))} (good : ∀ X ∈ 𝓛, φ.Good X) (rigid : NearlyRigid φ 𝓛 G H) (q : Q ∈ 𝓛) (l : L ∈ 𝓛) (t : T ∈ 𝓛) (m : V ∈ 𝓛)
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
    obtain ⟨Z, z, rigid⟩ := rigid (δ / 3) (by positivity)
    refine le_of_tendsto_of_tendsto ((((time.tendsto_pow.sub_const δ).mul first).add (((time.tendsto_pow.const_sub 1).const_mul _).mul second)).sub_const _) third ?_
    let X : Fin 9 → ∀ n, Sys (Ω n) := ![1, L, T, Z, T * Z, T * Z * fun n => sys (H n).source ⊥, L * T, V, fun n => (V n).fill (𝓕.const n)]
    have mem (c : Fin (d + 2) → Fin 9) : ∏ a, X (c a) ∈ 𝓛 := 𝓛.prod_mem fun a _ => by
      generalize c a = b; revert b; simp [X, Fin.forall_fin_succ, Submonoid.mul_mem, l, t, z, m, w, fill]
    filter_upwards [eventually_all.2 fun c => ((ok (mem c)).gen δ δ0).and (good _ (mem c)).over, (good _ q).over, p.over, g, h.over, size, rank,
      rigid, (ok (𝓛.mul_mem z w)).gen (δ / 3) (by positivity),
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

end SteinbergRankThree.Descent.Tower.Tails
