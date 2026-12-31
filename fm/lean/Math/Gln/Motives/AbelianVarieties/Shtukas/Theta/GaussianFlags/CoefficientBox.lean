import Gln.Motives.AbelianVarieties.Shtukas.Theta.GaussianFlags.Basic
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AlmostAll
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Theta.GaussianFlags
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology

variable {W : HeightedPlaceSystem} {I : Index} {V V' : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Finite (V i)]
  [∀ i, AddCommGroup (V' i)] [∀ i, Finite (V' i)] {y : ∀ i, W.Flag (V i)} {z : ∀ i, W.Flag (V' i)} {σ τ : ℝ}
  {D : ∀ i, AddSubgroup (V i)}

theorem gaussian_quot (p : 0 < σ) (h : I.HasSize (fun i => (D i).index) σ) : Gaussian (fun i => W.quot (D i)) σ := by
  have (i : I) : ∃ (ι : Type) (_ : Fintype ι) (q : ι → Setoid (V i)), IsChart q ∧ ∃ c, W.chart q c = W.quot (D i) := by
    obtain ⟨ι, f, q, c, -, k⟩ := W.exists_chart_quot (A := {D i}) (B := ∅) IsChain.singleton IsChain.empty
    exact ⟨ι, f, q, c, k _ (by simp)⟩
  choose ι f q hq c e using this
  refine ⟨fun _ => W.total_eq _, p, ?_, fun θ => ?_⟩
  · simp only [← e]
    refine I.tame_chart (S := fun _ => W.toSystem) (B := σ + 1) (.of_forall hq) ((h.tendsto.eventually_le_const (lt_add_one σ)).mono fun i k => ?_)
    rwa [e, System.size_quot_sq, ← div_le_iff₀ (I.U_pos i)]
  · have t {v : ℝ} (p : 0 < v) : tail 1 (θ / √v) = tail v θ := by
      rw [← tail_mul p, mul_one, div_mul_cancel₀ _ (Real.sqrt_pos.2 p).ne']
    rw [← t p]
    refine (((continuous_tail one_pos).tendsto _).comp (tendsto_const_nhds.div h.tendsto.sqrt (Real.sqrt_pos.2 p).ne')).congr' ?_
    filter_upwards [h.tendsto.eventually_const_lt p] with i k
    refine (t k).trans (Eq.trans ?_ (GaussianFoundations.Flag.law_Ici (W.quot (D i)) _))
    rw [← tail_mul (I.U_pos i), mul_div_cancel₀ _ (I.U_ne_zero i), ← e, W.displ_zero_chart (hq i), e, System.size_quot_sq, tail]

theorem bounded_pair {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, GaussianFoundations.RankLattice (L i)] [∀ i, CompleteSpace (L i)] (one : ∀ i, GaussianFoundations.rk (⊤ : L i) = 1) {y z : ∀ i, GaussianFoundations.Flag (L i)} (h : I.Tame y) (k : I.Tame z) :
    I.Bounded fun i => GaussianFoundations.Flag.pair (y i) (z i) / I.U i := by
  have s {y : ∀ i, GaussianFoundations.Flag (L i)} (h : I.Tame y) : ∃ B, ∀ᶠ i in I.𝒰, ‖y i‖ ≤ B * √(I.U i) := by
    obtain ⟨b, p, h⟩ := h 1 one_pos
    refine ⟨1 + 2 * b, h.mono fun i h => ?_⟩
    have n : 0 ≤ b * √(I.U i) := by positivity
    have c := Average.inCap_clip' (y i) p (I.U i)
    have o : (0 : GaussianFoundations.Flag (L i)) ∈ Set.Icc (GaussianFoundations.Flag.const (-(b * √(I.U i)))) (GaussianFoundations.Flag.const (b * √(I.U i))) :=
      InCap.mono (a := 0) (b := 0) ⟨by simp, by simp⟩ (by linarith) n
    have := Average.dist_le_of_shift (by linarith) (FiniteCoverTheory.Flags.InCap.le_shift c o) (FiniteCoverTheory.Flags.InCap.le_shift o c)
    rw [one, Real.sqrt_one] at this
    exact (norm_eq_dist _).trans_le <| (dist_triangle _ _ 0).trans ((add_le_add h this).trans_eq (by ring))
  obtain ⟨A, h⟩ := s h
  obtain ⟨B, k⟩ := s k
  refine ⟨A * B, ?_⟩
  filter_upwards [h, k] with i h k
  rw [abs_div, abs_of_pos (I.U_pos i), div_le_iff₀ (I.U_pos i)]
  exact (GaussianFoundations.Flag.abs_pair_le _ _).trans ((mul_le_mul h k (GaussianFoundations.Flag.norm_nonneg _) ((GaussianFoundations.Flag.norm_nonneg _).trans h)).trans_eq
    (by linear_combination A * B * I.sq_sqrt i))

theorem opp_of_box (b : (W.generic I).Box y D) (t : I.Tame fun i => W.quot (D i)) : Opp y fun i => W.quot (D i) := by
  have e {y z : ∀ i, W.Flag (V i)} (h : I.Tame y) (k : I.Tame z) :
      Tendsto (fun i => GaussianFoundations.Flag.pair (y i) (z i) / I.U i) I.𝒰 (𝓝 ((W.generic I).pairing y z)) := by
    have : (W.generic I).pairing y z = I.lim fun i => GaussianFoundations.Flag.pair (y i) (z i) / I.U i := by
      simp only [Fibre.pairing, generic_flag]
      exact Tendsto.limUnder_eq (f := 𝓝[>] (0 : ℝ)) tendsto_const_nhds
    exact this ▸ (bounded_pair (fun _ => W.total_eq _) h k).tendsto
  refine opp_iff.2 fun ε p => ?_
  filter_upwards [(((e b.tame b.tame).add ((e b.tame t).const_mul 2)).add (e t t)).eventually_le_const (b.opp.trans_lt p)] with i k
  rw [← div_le_iff₀ (I.U_pos i), size_sq_coneAdd]
  exact le_of_eq_of_le (by simp only [GaussianFoundations.Flag.pair_self]; ring) k

variable (W) in
def Anti (y : ∀ i, W.Flag (V i)) (σ : ℝ) : Prop :=
  I.Tame y ∧ ∃ D : ∀ i, AddSubgroup (V i), I.HasSize (fun i => (D i).index) σ ∧ Opp y fun i => W.quot (D i)

theorem Anti.law (h : Anti W y σ) (p : 0 < σ) : HasLaw W y σ :=
  let ⟨t, _, s, o⟩ := h; hasLaw_iff.2 ((gaussian_quot p s).of_opp t o)

theorem Anti.move (h : Anti W y σ) (e : ∀ i, V i ≃+ V' i) : Anti W (fun i => W.move (e i).toEquiv (y i)) σ := by
  obtain ⟨t, D, s, o⟩ := h
  refine ⟨t.move (S := fun _ => W.toSystem) _, fun i => (D i).map (e i).toAddMonoidHom,
    s.cast (fun i => by rw [AddSubgroup.index_map_of_bijective (e i).bijective]) rfl, fun ε p => (o ε p).mono fun i k => ?_⟩
  beta_reduce
  rwa [← System.move_quot, ← System.move_add₃, System.size_move]

theorem Anti.oplus (h : Anti W y σ) (k : Anti W z τ) : Anti W (fun i => W.oplus (y i) (z i)) (σ + τ) := by
  obtain ⟨t, D, s, o⟩ := h
  obtain ⟨t', D', s', o'⟩ := k
  refine ⟨t.oplus (S := fun _ => W.toSystem) t', fun i => (D i).prod (D' i), (s.mul s').cast (by simp) rfl, fun ε p => ?_⟩
  filter_upwards [o _ (half_pos p), o' _ (half_pos p)] with i a b
  rw [norm_eq_dist] at a b
  rw [← System.oplus_quot, W.oplus_add_oplus₃ (h := W.exact), FiniteCoverTheory.Flags.norm_eq_dist, ← W.zero_oplus_zero]
  exact (W.dist_oplus_le ..).trans ((add_le_add a b).trans_eq (by ring))

theorem Anti.powFin (h : Anti W y σ) (n : ℕ) : Anti W (fun i => powFin W.toSpaces (y i) n) (n * σ) := by
  induction n with
  | zero =>
    refine ⟨I.tame_zero, fun _ => ⊤, Index.HasSize.one.cast (by simp) (by simp), fun ε p => .of_forall fun i => ?_⟩
    simp only [Theta.powFin, System.quot_top, FiniteCoverTheory.Flags.coneAdd_zero₂, GaussianFoundations.Flag.norm_zero]
    positivity
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℝ) * σ = σ + n * σ by push_cast; ring]
    exact (h.oplus ih).move fun i => (Fin.consLinearEquiv ℤ fun _ : Fin (n + 1) => V i).toAddEquiv

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (Y : Coeff W I ℓ)

theorem opp_coeff : Opp Y.y Y.Λ := opp_of_box Y.box (gaussian_quot Y.var_pos Y.size).tame

theorem anti : Anti W Y.y Y.var := ⟨Y.box.tame, Y.D, Y.size, opp_coeff Y⟩

theorem σ_pos : 0 < Y.σ ι := mul_pos (by positivity) Y.var_pos

theorem law_betti (B : I → GL ι ℤ_[ℓ]) : HasLaw W (Y.plus fun i => bettiFlag W.toSpaces (B i) (Y.y i)) (Y.σ ι) := by
  refine Anti.law ?_ (σ_pos Y)
  rw [Coeff.σ, add_one_mul, add_comm]
  exact (anti Y).oplus ((((anti Y).powFin _).move fun i => AddEquiv.arrowCongr (Fintype.equivFin ι).symm (.refl (Y.V i))).move
    fun i => actEquiv _ (B i))

theorem law_bigΛ : HasLaw W (Y.bigΛ ι) (Y.σ ι) :=
  hasLaw_iff.2 <| gaussian_quot (σ_pos Y) <| (Y.size.mul (Y.size.pow (Fintype.card ι))).cast (by simp) (by rw [Coeff.σ]; ring)

theorem nearly_oppAt [HeightAverageLaws] {μ Δ H} (l : W.Load μ Δ H) (h : I.HasSize H 0) : ∀ᶠ ω in I.nearly μ, OppAt W ω Δ Y.y Y.Λ := by
  refine I.nearly_forall_gt (fun ε ε' ω _ le k => k.mono fun i k => k.trans (mul_le_mul_of_nonneg_right le (I.U_nonneg i))) fun ε p => ?_
  have e : 0 < ε / 3 := by positivity
  refine I.eventually_nearly.2 ⟨_, l.pair_at (z := Y.Λ) Y.box.tame (gaussian_quot Y.var_pos Y.size).tame
    (Y.low.mono h.pos (Index.HasSize.one.div₀ h).sizeLE).light (.of_neutral (.of_forall fun _ => W.height_quot _)) _ e, fun ω k => ?_⟩
  filter_upwards [k, opp_iff.1 (opp_coeff Y) _ e] with i a b
  rw [size_sq_coneAdd] at b
  linarith [not_lt.1 a]

theorem large {c : I → ℝ} (h : I.Negligible c) : ∀ᶠ i in I.𝒰, c i ≤ ℓ ^ Y.n i := by
  obtain ⟨r, k⟩ := Y.coords
  filter_upwards [Y.size.gt_of_sizeLE (Index.Negligible.pow h r) Y.var_pos] with i lt
  obtain ⟨e, -⟩ := k i
  have : (Y.D i).index ≤ (ℓ ^ Y.n i) ^ r :=
    (Nat.le_of_dvd Nat.card_pos (Y.D i).index_dvd_card).trans_eq ((Nat.card_congr e.toEquiv).trans (by simp))
  exact (lt_of_pow_lt_pow_left₀ r (by positivity) (((le_abs_self _).trans_lt lt).trans_le (mod_cast this))).le

theorem actEquiv_congr {i} {B B' : GL ι ℤ_[ℓ]} (h : padicMatrixToZModPow (Y.n i) B.val = padicMatrixToZModPow (Y.n i) B'.val) :
    actEquiv (Y.V i) B = actEquiv (Y.V i) B' := by
  obtain ⟨r, k⟩ := Y.coords
  obtain ⟨e, -⟩ := k i
  have z (x : Y.V i) : ((ℓ : ℤ_[ℓ]) ^ Y.n i) • x = 0 := by
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    exact e.injective (funext fun k => by rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self]; simp)
  refine AddEquiv.ext fun x => funext fun a => Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨c, hc⟩ : (ℓ : ℤ_[ℓ]) ^ Y.n i ∣ B.val a b - B'.val a b := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff]
    exact congrFun₂ h a b
  rw [← sub_eq_zero, ← sub_smul, hc, mul_smul, z]

end ShtukaTheory.Theta.GaussianFlags
