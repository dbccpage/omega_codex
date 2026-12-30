import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.ScalingLaws
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.FrobeniusTranslationDefs
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Frames
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Marks
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Shtuka.Laws
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Scaling Filter Topology Real TensorProduct GalRep

theorem exists_density (K : Level) {x : ℝ} (pos : 0 < ∑ q ∈ K.window x, log q / q) : ∃ w : Weight, w.d = K.density x := by
  classical
  have loc : AlgebraicPrime.LocConst (K.density x) := ⟨⊤, fun _ _ _ => rfl⟩
  have prime (q) (h : q ∈ K.window x) : q = 0 ∨ q.Prime := .inr (Finset.mem_filter.1 h).2.1
  refine ⟨⟨K.density x, fun v => by unfold Level.density; split_ifs <;> positivity, ⟨loc, K.window x, fun _ h => if_neg h⟩, ?_⟩, rfl⟩
  rw [loc.integral_eq_sum prime fun _ h => if_neg h, ← div_self pos.ne', Finset.sum_div]
  exact Finset.sum_congr rfl fun q h => by simp [Level.density, AlgebraicPrime.base_p (prime q h), h]

variable {I : Index} {R O M : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup M] [Module R M] {W : HeightedPlaceSystem}

section One
variable (M) (V : GalRep R O) (n : ℕ) {σ τ : GalQ}

theorem resRight_resRight (a b : O) (x : Res R (O ⊗[R] M) n) :
    Res.map n ((LinearMap.mulRight R b).rTensor M) (Res.map n ((LinearMap.mulRight R a).rTensor M) x) =
      Res.map n ((LinearMap.mulRight R (a * b)).rTensor M) x := by
  rw [Res.map_map, ← LinearMap.rTensor_comp, LinearMap.mulRight_mul]

open Classical in
def rmul (σ : GalQ) : Res R (O ⊗[R] M) n ≃+ Res R (O ⊗[R] M) n :=
  if h : σ ∈ V.G then
    { Res.map n ((LinearMap.mulRight R (V.ρ σ)).rTensor M) with
      invFun := Res.map n ((LinearMap.mulRight R (V.ρ σ⁻¹)).rTensor M)
      left_inv := fun x => (resRight_resRight M n _ _ x).trans (by simp [V.mul_inv h])
      right_inv := fun x => (resRight_resRight M n _ _ x).trans (by simp [V.inv_mul h]) }
  else .refl _

theorem rmul_apply (h : σ ∈ V.G) (x) : rmul M V n σ x = Res.map n ((LinearMap.mulRight R (V.ρ σ)).rTensor M) x := by
  unfold rmul; split_ifs; rfl

theorem rmul_symm_apply (h : σ ∈ V.G) (x) :
    (rmul M V n σ).symm x = Res.map n ((LinearMap.mulRight R (V.ρ σ⁻¹)).rTensor M) x := by
  unfold rmul; split_ifs; rfl

variable {M n}

open Classical in
def graphMarks₂ (A : Set GalQ) (c : ℝ) (y : W.Flag (Res R M n)) (σ : GalQ) : W.Flag (Res R (O ⊗[R] M) n) :=
  if σ ∈ A then ((c : ℝ) • mark W (V.ρ σ) y) else 0

variable {V} {A : Set GalQ} {m : ℕ}

theorem graphMarks₂_mul (st : V.Stable m A) (c : ℝ) (y : W.Flag (Res R M n)) (σ g : GalQ) (hg : g ∈ (V.level (n + m)).H) :
    graphMarks₂ V A c y (σ * g) = graphMarks₂ V A c y σ := by
  classical
  have k := V.ker_of_level hg
  have e := st.mul_mem_iff (g := σ) (V.ker_antitone (Nat.le_add_left m n) k)
  by_cases h : σ ∈ A
  · rw [graphMarks₂, graphMarks₂, if_pos h, if_pos (e.2 h), mark_eq_of_mk_eq ((Submodule.Quotient.eq _).2
      (V.mul_ker_sub (st.sub _ h) (V.ker_antitone (Nat.le_add_right n m) k)))]
  · rw [graphMarks₂, graphMarks₂, if_neg h, if_neg (mt e.1 h)]

theorem spread_eq_avg {w : Weight} {x s : ℝ} (e : w.d = (V.level m).density x) (hs : 0 < s)
    (pos : 0 < ∑ q ∈ Galois.window V.S x, log q / q) (y : W.Flag (Res R M n)) :
    V.spread W A x s y = W.avg w s fun v =>
      graphMarks₂ V A (Module.finrank R O * (∑ q ∈ Galois.window V.S x, log q / q) / ∫ u, V.raw A x u) y (v.frob * 1) := by
  classical
  have : 0 ≤ ∫ u, V.raw A x u := integral_nonneg (V.unnormalised_nonneg A x)
  refine congrArg (fun C => ((s⁻¹ : ℝ) • W.hn C)) (funext fun v => ?_)
  generalize ∫ u, V.raw A x u = a at *
  simp only [e, Level.density, level_window, graphMarks₂, raw, mul_one]
  by_cases h : v.p ∈ Galois.window V.S x
  · by_cases k : v.frob ∈ A
    · rw [if_pos ⟨h, k⟩, if_pos h, if_pos k, GaussianFoundations.Flag.smul_smul _ (by positivity) (by positivity), GaussianFoundations.Flag.smul_smul _ (by positivity) (by positivity)]
      congr 1
      field_simp
    · simp [k]
  · simp [h]

end One

variable [Module.Free R M] [Module.Finite R M] [HeightAverageLaws] [StateTheory] [Chebotarev]
  {V : I → GalRep R O} {tr : O →ₗ[R] R} {A : I → Set GalQ} {n : I → ℕ}

theorem same_graph (hV : Small V tr) (hA : Frames V A) {m : ℕ} (st : ∀ᶠ i in I.𝒰, (V i).Stable m (A i)) {a : ℝ} (ha : 0 < a)
    (eq : ∀ᶠ i in I.𝒰, haar.real (A i) = a) {x s : I → ℝ} (hx : Large x) (hs : ∀ᶠ i in I.𝒰, 0 < s i) (hn : I.Modulus n)
    {y z : ∀ i, W.Flag (Res R M (n i))} (hy : (W.generic I).State y)
    (close : ∀ ε > 0, ∀ᶠ i in I.𝒰, dist (y i) (z i) ≤ ε * √(I.U i)) {τ : I → GalQ} (hτ : ∀ᶠ i in I.𝒰, τ i ∈ (V i).G)
    (φ : W.Fibre I) :
    φ.Same (fun i => graph W ((V i).level (n i + m)) (graphMarks₂ (V i) (A i) (Module.finrank R O / a) (z i)) (x i) (s i) (τ i))
      fun i => W.move (rmul M (V i) (n i) (τ i)).toEquiv (spreadFlag W V (fun i => {g | g * τ i ∈ A i}) x s y i) := by
  classical
  have := hV.free; have := hV.finite; have := hV.nontrivial
  set c := (Module.finrank R O : ℝ) / a with hc
  have c0 : 0 < c := div_pos (Nat.cast_pos.2 hV.rank_pos) ha
  have tw := hx.tendsto_window hV.ramified
  have tr := (hA.mul_right hτ).tendsto_integral_raw hV hx (c := a) (eq.mono fun i e => by simpa [e] using haar_translate 1 (τ i) (A i))
  have lim := (tw.const_mul (Module.finrank R O : ℝ)).div tr (by positivity)
  rw [show (Module.finrank R O : ℝ) * (1 / 2) / (a / 2) = c by rw [hc]; field_simp] at lim
  obtain ⟨B, hB⟩ := hy.normed
  refine .of_dist fun ε hε => ?_
  have un : ∀ᶠ i in I.𝒰, ∀ g, g ∈ (V i).G → dist (W.move (rmul M (V i) (n i) (τ i)).toEquiv (mark W ((V i).ρ g) (y i)))
      (mark W ((V i).ρ (g * τ i)) (y i)) ≤ ε / 3 / c * √(I.U i) :=
    I.uniform_on fun g hg => dist_of_same (hy.move_mark hn (hg.mono fun i => (V i).isUnit)
      ((hg.and hτ).mono fun i h => (V i).isUnit (mul_mem h.1 h.2)) (fun i => rmul M (V i) (n i) (τ i)) <| by
        filter_upwards [hg, hτ] with i a b u
        rw [rmul_apply _ _ _ b, (V i).map_mul _ a _ b]
        exact DFunLike.congr_fun (rTensor_comp_markHom _ _ _) u) _ (by positivity)
  have small := ((lim.const_sub c).abs.mul_const B).eventually_le_const (u := ε / 3) (by simpa using hε)
  filter_upwards [un, small, hB, close (ε / 3 / c) (by positivity), st, hτ, hs, tw.eventually_const_lt one_half_pos,
    lim.eventually_const_lt c0] with i un small hB close st hτ hs pos c1
  obtain ⟨w, e⟩ := exists_density ((V i).level (n i + m)) (x := x i) (by simpa using pos)
  have st' : (V i).Stable m {g | g * τ i ∈ A i} := by simpa using st.translate (one_mem _) hτ
  simp only [Pi.div_apply] at small c1
  rw [graph_eq e, spreadFlag, spread_eq_avg e hs pos]
  generalize (Module.finrank R O : ℝ) * _ / _ = c' at small c1
  have mk := marks_frob e (graphMarks₂_mul st' c' (y i)) 1
  rw [← W.avg_move _ mk]
  refine W.dist_avg_le hs (marks_frob e (graphMarks₂_mul st _ _) _) (mk.comp _) fun v _ => ?_
  simp only [graphMarks₂, mul_one, Set.mem_ofPred_eq]
  split_ifs with h
  · have mem := st'.sub v.frob h
    replace un := un _ mem
    rw [← dist_mark ((V i).isUnit (mul_mem mem hτ))] at close
    rw [← size_mark ((V i).isUnit mem), ← W.size_move (rmul M (V i) (n i) (τ i)).toEquiv] at hB
    rw [W.move_dil]
    generalize W.move (rmul M (V i) (n i) (τ i)).toEquiv (mark W ((V i).ρ v.frob) (y i)) = u at un hB
    refine (dist_triangle _ ((c : ℝ) • u) _).trans ?_
    rw [dist_dil c0.le, dist_dil_self c0.le c1.le, dist_comm]
    have l := mul_le_mul_of_nonneg_left ((dist_triangle _ _ _).trans (add_le_add un close)) c0.le
    have : c * (ε / 3 / c * √(I.U i) + ε / 3 / c * √(I.U i)) = 2 * (ε / 3) * √(I.U i) := by field_simp; ring
    linarith [mul_le_mul_of_nonneg_left hB (abs_nonneg (c - c')), mul_le_mul_of_nonneg_right small (I.sqrt_pos i).le]
  · rw [W.move_zero, dist_self]; positivity

end Laws

open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped in
open AbelianMotives.Flags Filter GalRep Laws in
instance hasCross (W : HeightedPlaceSystem) [W.HasScaling] [HeightAverageLaws] [StateTheory] [Chebotarev] : HasCross W where
  cross {I R O M _ _ _ _ _ _ _ _ V tr A x s Δ n p j y} hV hA hx hs hn hy low hp mj hΔ := by
    classical
    have := hV.free; have := hV.finite; have := hV.nontrivial
    obtain ⟨m, st⟩ := hA.stable
    obtain ⟨a, ha, eq⟩ := hA.exists_haar hV
    obtain ⟨d, hd⟩ := hV.index_ker m
    obtain ⟨z, close, cap, ht⟩ := exists_capped hy.tame (low _ hx.hasSize)
    have one : ∀ᶠ i in I.𝒰, 1 ≤ (p i : ℝ) ^ j i := hp.prime.mono fun i h => one_le_pow₀ (Nat.one_le_cast.2 h.pos)
    have hx' := hx.toLarge.mul_left one
    have dens {x : I → ℝ} (hx : Large x) : ∀ᶠ i in I.𝒰, ∃ w : Weight, w.d = ((V i).level (n i + m)).density (x i) :=
      ((hx.tendsto_window hV.ramified).eventually_const_lt one_half_pos).mono fun i h => exists_density _ (by simpa using h)
    have c0 : 0 ≤ (Module.finrank R O : ℝ) / a := by positivity
    have law := graph_law (W := W) (K := fun i => (V i).level (n i + m)) (j := j) (Δ := Δ) (G := fun i => (V i).ker m)
      (C := fun i => graphMarks₂ (V i) (A i) (Module.finrank R O / a) (z i)) (hV.cost_poly_level_of_poly (hn.add (.const m)).poly)
      ((hp.prime.and hp.notMem).mono fun i => (V i).level_good.2) hp.moderate mj hx hs (dens hx.toLarge) (dens hx')
      (st.mono fun i st => graphMarks₂_mul st _ _) (Index.Poly.unit.pow 2) (fun i => one_le_pow₀ (I.one_le i))
      (by
        filter_upwards [st, I.eventually_ge (Module.finrank R O / a)] with i st le σ
        have U := I.U_pos i
        unfold graphMarks₂
        split_ifs with h
        · rw [← FiniteCoverTheory.Flags.InCap.clip_eq_self_of_mem_Icc (cap i), mark_clip_comm ((V i).isUnit (st.sub _ h))]
          exact FiniteCoverTheory.Flags.InCap.mono (FiniteCoverTheory.Flags.InCap.dil (clip_mem_Icc_const _ (by linarith)) c0) (by nlinarith) (by nlinarith)
        · have := (FiniteCoverTheory.Flags.InCap.dil (clip_mem_Icc_const (0 : W.Flag (Res R (TensorProduct R O M) (n i))) (le_refl 0)) (le_refl 0))
          rw [GaussianFoundations.Flag.zero_smul, mul_zero] at this
          exact FiniteCoverTheory.Flags.InCap.mono this (by nlinarith) (by nlinarith))
      (fun k => by
        filter_upwards [ht, hx.toLarge.poly (((Index.Poly.const (Module.finrank R O / a)).mul .unit).mul (Index.Poly.unit.pow k)),
          hx.toLarge.pos] with i ht le pos σ
        have U := I.U_pos i
        unfold graphMarks₂
        split_ifs
        · rw [W.height_dil]
          refine (mul_le_mul' le_rfl ((W.height_along _ _).trans ht)).trans ?_
          rw [← ENNReal.ofReal_mul c0]
          refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity)).2 ?_)
          have := hs i
          have : √(I.U i) ≤ I.U i := by nlinarith [I.sq_sqrt i, I.one_le_sqrt i]
          calc _ = s i / x i * (Module.finrank R O / a * √(I.U i) * I.U i ^ k) := by ring
            _ ≤ s i / x i * x i := by gcongr; exact le_trans (by gcongr) le
            _ = _ := by field_simp
        · simp [W.height_zero])
      hΔ (hd.mono fun i h => ⟨(V i).isOpen_ker m, h⟩)
    filter_upwards [law] with ω ⟨σ, hσ, e⟩ deg
    have hτ : ∀ᶠ i in I.𝒰, (W.frob (ω i) ^ j i)⁻¹ * σ i ∈ (V i).G :=
      (deg.and hσ).mono fun i h => mul_mem (inv_mem (pow_mem h.1 _)) h.2.1
    have hs' : ∀ᶠ i in I.𝒰, 0 < (p i : ℝ) ^ j i * s i := one.mono fun i h => mul_pos (by linarith) (hs i)
    have e₁ := same_graph hV hA st ha eq hx.toLarge (.of_forall hs) hn hy close (hσ.mono fun _ h => h.1) (W.fibre I ω Δ)
    have e₂ := same_graph hV hA st ha eq hx' hs' hn hy close hτ (W.fibre I ω Δ)
    replace e := ((e₁.symm.trans e).trans e₂).move fun i => (rmul M (V i) (n i) ((W.frob (ω i) ^ j i)⁻¹ * σ i)).toEquiv.symm
    simp only [System.move_symm_move] at e
    simp only [System.move_move] at e
    have um : UnitMarks R (fun i => (V i).weight (A i) (x i)) (fun i v => (V i).ρ v.frob) n := by
      have ne := hA.weight_ne_zero hV hx.toLarge
      refine ⟨?_, ?_⟩
      swap
      · filter_upwards [ne, st] with i ne st
        refine ⟨⟨(V i).ker (n i), (V i).isOpen_ker _⟩, fun g hg v hv => (Submodule.Quotient.eq _).2 ?_⟩
        have w := Galois.mem_window.1 ((ne v).1 hv).1
        exact (V i).frob_smul_sub w.1 w.2.1 hg (st.sub _ ((ne v).1 hv).2)
      · filter_upwards [ne, st] with i ne st v hv using (V i).isUnit (st.sub _ ((ne v).1 hv).2)
    have state : (W.generic I).State (spreadFlag W V A x s y) :=
      (um.state hy hn (.of_forall hs) (Nat.cast_pos.2 hV.rank_pos)).congr <| .of_eq <|
        (hA.weight_d hV hx.toLarge).mono fun i h => by simp only [avgMarks, Preworld.avg, h]; rfl
    refine ((((W.generic_finer (W.fibre I ω Δ)).state state).mor_move fun i =>
      (rmul M (V i) (n i) (σ i)).trans (rmul M (V i) (n i) ((W.frob (ω i) ^ j i)⁻¹ * σ i)).symm).congr (.refl _)
        ((Fibre.Same.of_eq ?_).trans (e.trans (.of_eq ?_)))).of_eq ?_
    · filter_upwards [st, hσ] with i st h
      simp only [spreadFlag, st.mul_mem_iff h]; rfl
    · filter_upwards [st, hσ] with i st h
      simp only [spreadFlag, ← mul_assoc, st.mul_mem_iff h]
    · filter_upwards [hσ, hτ, deg] with i h k deg
      refine AddMonoidHom.ext fun u => ?_
      change (rmul M (V i) (n i) _).symm (rmul M (V i) (n i) (σ i) u) = _
      rw [rmul_symm_apply _ _ _ k, rmul_apply _ _ _ h.1, resRight_resRight, ← (V i).map_mul _ h.1 _ (inv_mem k),
        ← (V i).map_pow deg]
      simp

end ShtukaTheory.Shtuka
