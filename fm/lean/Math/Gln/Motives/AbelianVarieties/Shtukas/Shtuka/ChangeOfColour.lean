import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.ScalingLaws
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.ChangeOfColourDefs
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Frames
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Marks
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Shtuka.Laws
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Scaling Filter Topology Real TensorProduct GalRep

variable {I : Index} {R O M : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup M] [Module R M] {W : HeightedPlaceSystem}

section One
variable (V : GalRep R O) (N : ℕ)

open Classical in
def pick (τ : GalQ ⧸ (V.ker N).normalCore) : GalQ := if τ.out ∈ V.G then τ.out else 1

def frobRep (v : AlgebraicPrime) : GalQ := if v.p.Prime ∧ v.p ∉ V.S then pick V N v.frob else 1

theorem frobRep_mem (v : AlgebraicPrime) : frobRep V N v ∈ V.G := by
  unfold frobRep pick; split_ifs <;> first | assumption | exact one_mem _

theorem sees_frobRep : (V.level N).Sees (frobRep V N) := by
  intro g hg v
  refine ite_congr rfl (fun h => ?_) fun _ => rfl
  have one {g} (hg : g ∈ (V.ker N).normalCore) : (g : GalQ ⧸ (V.ker N).normalCore) = 1 := (QuotientGroup.eq_one_iff g).2 hg
  refine ((V.unram_ker N).normalCore.frob_smul (f := fun τ : GalQ => pick V N τ) (fun τ k hk => ?_) h.1 h.2 g).trans ?_
  · simp only [QuotientGroup.mk_mul, one hk, mul_one]
  · simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, one hg, mul_one, one_mul, inv_one]

variable {V N} in
theorem mark_frobRep {n : ℕ} (le : n ≤ N) {v : AlgebraicPrime} (hp : v.p.Prime) (hS : v.p ∉ V.S) (mem : v.frob ∈ V.G)
    (y : W.Flag (Res R M n)) : mark W (V.ρ (frobRep V N v)) y = mark W (V.ρ v.frob) y := by
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul (V.ker N).normalCore v.frob
  have hk := V.ker_antitone le ((V.ker N).normalCore_le k.2)
  rw [frobRep, if_pos ⟨hp, hS⟩, pick, e, if_pos (mul_mem mem hk.1)]
  exact mark_eq_of_mk_eq ((Submodule.Quotient.eq _).2 (V.mul_ker_sub mem hk)) y

end One

theorem sum_log_window (S : Finset ℕ) {x : ℝ} (hx : 0 ≤ x) : ∑ q ∈ Galois.window S x, log q ≤ 2 * x * (2 * x) := by
  have sub : Galois.window S x ⊆ .Icc 1 ⌊2 * x⌋₊ := fun q h =>
    Finset.mem_Icc.2 ⟨(Galois.mem_window.1 h).1.pos, Nat.le_floor (window_bounds h).2.2⟩
  refine (Finset.sum_le_card_nsmul _ _ (2 * x) fun q h => (log_le_self q.cast_nonneg).trans (window_bounds h).2.2).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (Nat.floor_le (by positivity))) (by positivity)
  simpa using Finset.card_le_card sub

theorem standard_self {s : I → ℝ} (hs : ∀ i, 0 < s i) : I.HasSize (s / s) 0 :=
  Index.HasSize.one.congr (.of_forall fun i => (div_self (hs i).ne').symm)

variable [HeightAverageLaws] [StateTheory] [Chebotarev] [HasCore W] {V : I → GalRep R O} {tr : O →ₗ[R] R} {n p : I → ℕ}

theorem same_horizontal [Module.Free R M] [Module.Finite R M] (hV : Small V tr) {A : I → Set GalQ} (hA : Frames V A)
    {x s : I → ℝ} (hx : I.Admissible x) (hn : I.Modulus n) {N t : I → ℕ} (le : n ≤ N) {Y : I → W.Boxes R M} {σ : I → GalQ}
    (hs : ∀ i, 0 < s i) (hY : W.LowLattice Y s) (ht : t ≤ n) (hσ : ∀ᶠ i in I.𝒰, σ i ∈ (V i).G) :
    (W.generic I).Same (fun i => W.move (twist M (V i) (n i) (σ i)).toEquiv
        (horizontal W ((V i).weight (A i) (x i)) (hmarks W (V i) (frobRep (V i) (N i)) (Y i (n i) (t i))) (s i) (σ i)))
      fun i => Shtuka.tensor W V s Y i (n i) (t i) := by
  have := hV.free; have := hV.finite; have := hV.nontrivial
  obtain ⟨e, g, fr⟩ := (hA.translate (hσ.mono fun _ => inv_mem) hσ).exists_frame
  obtain ⟨m, st⟩ := hA.stable
  refine .trans (.of_dist fun ε hε => ?_)
    ((HasCore.core hV hs hY).spread e g x s (fr.mono fun _ h => h.1) hx (standard_self hs) n t hn ht)
  have r0 : (0 : ℝ) < Module.finrank R O := Nat.cast_pos.2 hV.rank_pos
  have un : ∀ᶠ i in I.𝒰, ∀ g, g ∈ (V i).G →
      dist (W.move (twist M (V i) (n i) (σ i)).toEquiv (mark W ((V i).ρ g) (Y i (n i) (t i))))
        (mark W ((V i).conj (σ i) ((V i).ρ g)) (Y i (n i) (t i))) ≤ ε / Module.finrank R O * √(I.U i) :=
    I.uniform_on fun g hg => dist_of_same ((hY.box n t hn ht).toState.move_mark hn (hg.mono fun i => (V i).isUnit)
      ((hg.and hσ).mono fun i h => (((V i).isUnit h.2).mul ((V i).isUnit h.1)).mul ((V i).isUnit (inv_mem h.2)))
      (fun i => twist M (V i) (n i) (σ i)) <| by
        filter_upwards [hσ] with i b u
        rw [twist_apply _ _ _ b]
        exact DFunLike.congr_fun (rTensor_comp_markHom _ _ _) u) _ (by positivity)
  filter_upwards [un, fr, st, hσ, hA.weight_d hV hx.toLarge, hA.weight_ne_zero hV hx.toLarge] with i un fr st hσ wd ne
  have loc := (locConst_of_sees (sees_frobRep (V i) (N i))).map
    fun g => ((Module.finrank R O : ℝ) • mark W ((V i).ρ g) (Y i (n i) (t i)))
  have facts (v : AlgebraicPrime) (hv : ((V i).weight (A i) (x i)).d ((σ i)⁻¹ • v) ≠ 0) :
      v.p.Prime ∧ v.p ∉ (V i).S ∧ ((σ i)⁻¹ • v).frob ∈ (V i).G ∧ v.frob ∈ (V i).G := by
    obtain ⟨a, b⟩ := (ne _).1 hv
    obtain ⟨hp, hS, -⟩ := Galois.mem_window.1 a
    exact ⟨hp, hS, st.sub _ b, ((V i).frob_smul_mem (v := v) hp hS (inv_mem hσ)).1 (st.sub _ b)⟩
  have eq : (V i).spread W (⋃ j, (V i).cls e (g i j)) (x i) (s i) (Y i (n i) (t i)) =
      W.avg (turn ((V i).weight (A i) (x i)) (σ i)) (s i) (hmarks W (V i) (frobRep (V i) (N i)) (Y i (n i) (t i))) := by
    rw [← fr.2, W.avg_congr (C' := fun v => ((Module.finrank R O : ℝ) • mark W ((V i).ρ v.frob) (Y i (n i) (t i))))
      fun v hv => by obtain ⟨a, b, -, c⟩ := facts v hv; rw [hmarks, mark_frobRep (le i) a b c]]
    have raw (v) := st.primeWeight_smul (x := x i) (σ i)⁻¹ v
    simp only [inv_inv] at raw
    simp only [GalRep.spread, Preworld.avg, turn, wd, ← raw, integral_smul_eq_self]
  rw [eq, horizontal_eq, ← W.avg_move _ (C := fun v => hmarks W (V i) (frobRep (V i) (N i)) (Y i (n i) (t i)) ((σ i)⁻¹ • v))
    (locConst_smul loc _).marks]
  refine W.dist_avg_le (hs i) ((locConst_smul loc _).marks.comp _) loc.marks fun v hv => ?_
  obtain ⟨a, b, c, d⟩ := facts v hv
  have := un _ c
  rw [← (V i).frob_smul (v := (σ i)⁻¹ • v) a b hσ c, smul_inv_smul] at this
  rw [hmarks, hmarks, W.move_dil, dist_dil r0.le, mark_frobRep (le i) a b d, mark_frobRep (v := (σ i)⁻¹ • v) (le i) a b c]
  exact (mul_le_mul_of_nonneg_left this r0.le).trans_eq (by field_simp)

theorem nonempty_horizon (hV : Small V tr) (hp : Good V p) (hn : I.Modulus n) : Nonempty (Horizon W V p n) := by
  classical
  have hA := hV.frames
  obtain ⟨m, st⟩ := hA.stable
  obtain ⟨x, hx, avoid⟩ : ∃ x, I.Admissible x ∧ ∀ i, p i ∉ Galois.window (V i).S (x i) := by
    refine ⟨fun i => (if p i ∈ Galois.window (V i).S (exp √(I.U i)) then 3 else 1) * exp √(I.U i),
      I.admissible_exp_sqrt.mul_left ((Index.SizeLE.const 3).of_le (.of_forall fun i => by split_ifs <;> norm_num))
        (.of_forall fun i => by split_ifs <;> norm_num), fun i => ?_⟩
    dsimp only
    split_ifs with h
    · exact fun k => by linarith [(window_bounds h).2.2, (window_bounds k).2.1, exp_pos √(I.U i)]
    · rwa [one_mul]
  obtain ⟨M₁, p₁, n₁, l₁⟩ := poly_log hp.moderate
  have x2 := hx.negligible.const_mul 2
  refine ⟨{
    K := fun i => (V i).level (n i + m)
    w := fun i => (V i).weight (V i).frame (x i)
    g := fun i => frobRep (V i) (n i + m)
    C := fun i => 2 + ((V i).level (n i + m)).cost + M₁ i + 2 * x i * (2 * x i)
    size := Index.Negligible.hasSize ((((Index.Poly.const 2).add (hV.cost_poly_level_of_poly (hn.add (.const m)).poly)).add p₁).negligible.add
      (Index.Negligible.mul x2 x2)) (.of_forall fun i => by linarith [(V i).cost_level_bound_nonneg (n i + m), n₁ i, mul_self_nonneg (2 * x i)])
    mem := fun i => frobRep_mem _ _
    sees := fun i => sees_frobRep _ _
    ker := fun i h hh => (V i).ker_antitone (Nat.le_add_right _ m) ((V i).ker_of_level hh)
    marks := ?_
    same := fun hs hY ht hσ => same_horizontal hV hA hx hn (N := fun i => n i + m) (fun i => Nat.le_add_right _ _) hs hY ht hσ }⟩
  filter_upwards [st, l₁, hp.prime, hp.notMem, hA.weight_d hV hx.toLarge, hA.weight_ne_zero hV hx.toLarge, hx.toLarge.pos]
    with i st l₁ prime notMem wd ne pos Ω D C' H le sees cap ht
  have := (V i).cost_level_bound_nonneg (n i + m)
  have := n₁ i
  have := mul_self_nonneg (2 * x i)
  exact ⟨by linarith, by linarith, (V i).level_good.2 ⟨prime, notMem⟩, by linarith,
    fun g hg v => by rw [wd, wd, st.raw_smul_of_mem_ker ((V i).ker_antitone (Nat.le_add_left m _) ((V i).ker_of_level hg))], sees,
    ⟨Galois.window (V i).S (x i), fun v h => by_contra fun k => h ((ne v).1 k).1,
      fun q h => (V i).level_good.2 ⟨(Galois.mem_window.1 h).1, (Galois.mem_window.1 h).2.1⟩, avoid i,
      by linarith [sum_log_window (V i).S pos.le]⟩, cap, ht⟩

end ShtukaTheory.Shtuka.Laws
