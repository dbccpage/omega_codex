import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Rows.Moebius
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import Mathlib.Algebra.Ring.Divisibility.Lemmas

namespace RankTwoForms.Integers.Dense.Columns
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Points.Grid Filter ValuedField
open scoped Topology

theorem ker_jet_le {p : RayPrime} {c c' : LocalRingAtPrime p} {Q e m : ℕ} (h : ((p : ℕ) : LocalRingAtPrime p) ∣ c' - c) (l : m ≤ e) (l' : e ≤ Q) :
    (jet Q c e).ker ≤ (jet Q c' (e - m)).ker ⊔ (((p : ℕ) : LocalRingAtPrime p) ^ m • 1 : Module.End (LocalRingAtPrime p) (Fin Q → LocalRingAtPrime p)).range := fun f k => by
  let π := Ideal.Quotient.mkₐ (LocalRingAtPrime p) (.span {algebraMap (LocalRingAtPrime p) (Jet p c' (e - m)) (p : ℕ) ^ m})
  have z {x} : π x = 0 ↔ algebraMap (LocalRingAtPrime p) _ (p : ℕ) ^ m ∣ x := Ideal.Quotient.eq_zero_iff_dvd ..
  have n : (π (.var ..) - algebraMap _ _ c) ^ e = 0 := by
    rw [← π.commutes, ← map_sub, ← map_pow π, z, ← sub_add_sub_cancel _ (algebraMap _ _ c'), ← map_sub]
    exact (pow_dvd_pow_of_dvd (map_dvd _ h) m).trans (Commute.pow_dvd_add_pow_of_pow_eq_zero_left (by omega) (.all ..) Jet.var_pow)
  obtain ⟨x, a⟩ := z.1 (show π (jet Q c' _ f) = 0 by rw [map_evalAt, ← Jet.lift_var n, ← map_evalAt, LinearMap.mem_ker.1 k, map_zero])
  obtain ⟨g, rfl⟩ := jet_surjective (Q := Q) (by omega) x
  refine Submodule.mem_sup.2 ⟨_, ?_, _, ⟨g, rfl⟩, sub_add_cancel ..⟩
  rw [LinearMap.mem_ker, map_sub, a, LinearMap.smul_apply, map_smul, Algebra.smul_def, map_pow]; exact sub_self _

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} (Λ : Levels W) {M n : ℕ} {Θ : ℝ}

theorem redMod_zeros {c c' : Rows.Int F} (m : 0 < M) (o : 0 < n) (p : 0 < Θ) (h : ∀ᶠ i in F.𝒰, ((F.p i : ℕ) : LocalRingAtPrime (F.p i)) ∣ c' i - c i) :
    redMod Θ (zeros F Λ (high F M) c.val n) = redMod Θ (zeros F Λ (high F M) c'.val n) := by
  let a := Action.var F Λ (high F M) m (F.p ·) (fun _ => ⟨1, by simp⟩) fun _ => rfl
  let ψ : Rep F.K (base F) a.Block _ := (Action.model F Λ (high F M)).rep
  rw [← Action.zeros_model, ← Action.zeros_model]
  change redMod Θ (ψ.zeros (c ·.1) n) = redMod Θ (ψ.zeros (c' ·.1) n)
  have fst : Tendsto (fun j : (base F).J => j.1) (base F).𝒱 F.𝒰 := fun _ h =>
    Ultrafilter.mem_coe.2 (mem_of_superset h fun _ h => univ_mem' (f := (τ.𝒰 : Filter τ)) fun _ => h)
  have t : Tendsto (fun j => ((base F).nat Θ j / a.Q j : ℝ)) (base F).𝒱 (𝓝 0) := by
    refine ((((base F).ratio_nat p.le).div a.ratio (by positivity)).div_atTop (tendsto_natCast_atTop_atTop.comp (F.tendsto.comp fst))).congr' ?_
    filter_upwards [(base F).tendsto_N.eventually_gt_atTop 0] with j _
    have := a.level_pos j
    change _ / _ / (_ / _ / _) / (a.ℓ j : ℝ) = _; field_simp
  have le : ∀ᶠ j in (base F).𝒱, (base F).nat Θ j ≤ a.Q j / n :=
    (t.eventually_lt (a.tendsto_order n) (by positivity)).mono fun j h => le_of_not_ge fun l => h.not_ge (by gcongr)
  have rank := ψ.exc_top_space_eq (Z := fun j => (jet _ (c' j.1) (a.Q j / n - (base F).nat Θ j)).ker) (μ := (n : ℝ)⁻¹)
    (.of_forall fun j => ⟨_, jet_surjective ((Nat.sub_le ..).trans (Nat.div_le_self ..)), rfl⟩) <|
    (sub_zero (n : ℝ)⁻¹ ▸ (a.tendsto_order n).sub t).congr' (le.mono fun j l => by simp only [Jet.finrank_eq, Nat.cast_sub l, sub_div]; erw [Module.finrank_fin_fun])
  have r := a.exc_top_zeros ψ (n := n)
  simp only [exc, top_sup_eq] at r rank
  have e : ψ.zeros (c' ·.1) n = ψ.space fun j => (jet _ (c' j.1) (a.Q j / n - (base F).nat Θ j)).ker := by
    refine eq_of_le_of_rk_le (ψ.space_mono (.of_forall fun j f k => ?_)) (by linarith [r (c' ·.1)])
    rw [LinearMap.mem_ker, jet, ← Jet.lift_var (pow_eq_zero_of_le (Nat.sub_le ..) Jet.var_pow), ← map_evalAt, LinearMap.mem_ker.1 k, map_zero]
  refine eq_of_le_of_rk_le ((redMod_le_redMod_iff p).2 ?_) (by simp only [Spec.rk_eq]; linarith [r (c ·.1), r (c' ·.1)])
  have i (j : F.I × τ) : IsIdempotentElem (Action.remAt (a.Q j) _) := Action.remAt_idem ((Polynomial.monic_X_sub_C (c j.1)).pow (a.Q j / n))
  have l := ψ.mod_eq_lat (funext fun j => (i j).one_sub)
  simp only [← LinearMap.IsIdempotentElem.ker_eq_range_one_sub (i _), ← Action.ker_jet] at l
  refine l.ge.trans ((ψ.mod_mono (((fst.eventually h).and le).mono fun j h => ker_jet_le h.1 h.2 (Nat.div_le_self ..))).trans ?_)
  rw [ψ.mod_sup, e]
  exact sup_le_sup (le_sub_span _) (ψ.mod_scalar ((base F).ratio_nat p.le)).le

theorem dvd_sub {p : RayPrime} {x y : LocalRingAtPrime p} {r} : HasResidue p (LocalRingAtPrime.toQbar p x) r → HasResidue p (LocalRingAtPrime.toQbar p y) r → ((p : ℕ) : LocalRingAtPrime p) ∣ x - y := by
  rintro ⟨a, b, n, e, f⟩ ⟨c, d, n', e', f'⟩
  simp only [← LocalRingAtPrime.toQbar_algebraMap (p := p), ← map_mul, (Rows.toQbar_injective p).eq_iff] at e e'
  rw [← (LocalRingAtPrime.associated_gen p).dvd_iff_dvd_left, ← ((LocalRingAtPrime.isUnit_iff.2 n).mul (LocalRingAtPrime.isUnit_iff.2 n')).dvd_mul_right]
  refine ((pow_one _).symm.dvd.trans (LocalRingAtPrime.gen_pow_dvd ((pow_one p.asIdeal).ge ((p.mem_ideal (a := a * d - c * b)).2 ?_)))).trans (dvd_of_eq ?_) <;>
    simp only [map_sub, map_mul, ← e, ← e', ← f, ← f'] <;> ring

theorem redMod_slope {x y : Slope F} (m : 0 < M) (o : 0 < n) (p : 0 < Θ) (h : ∀ᶠ i in F.𝒰, x.res i = y.res i) :
    redMod Θ (zeros F Λ (high F M) (fun i => x.val i) n) = redMod Θ (zeros F Λ (high F M) (fun i => y.val i) n) := by
  rw [← zeros_num, ← zeros_num]
  refine redMod_zeros Λ m o p ?_
  filter_upwards [h, x.toQbar_num, y.toQbar_num, x.hasResidue, y.hasResidue] with i h a b c d using dvd_sub (b ▸ d) (a ▸ h ▸ c)

end RankTwoForms.Integers.Dense.Columns
