import Gln.Motives.AbelianVarieties.Shtukas.Theta.ProofSteps
import Gln.Motives.AbelianVarieties.Shtukas.Average.Defs
import Gln.Motives.AbelianVarieties.Shtukas.State.Basic
import Gln.Motives.AbelianVarieties.Shtukas.Chart.ReadingFlags
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Theta.Lattices
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology Fibre

variable {W : HeightedPlaceSystem} {I : Index}

def Fib (g : I → ℝ → ℝ) (Δ : I → ℝ) : Prop := ∀ ε > 0, ∀ᶠ c in 𝓝[>] 0, ∀ᶠ i in I.𝒰, g i (c * Δ i) ≤ ε

def VanishesAtDepth (g : I → ℝ → ℝ) (δ : I → ℝ) : Prop := ∀ ε > 0, ∀ᶠ i in I.𝒰, g i (δ i) ≤ ε

def Cont (g : I → ℝ → ℝ) : Prop := ∀ i, ∀ d ≤ 0, Tendsto (g i) (𝓝[>] 0) (𝓝 (g i d))

theorem Fib.transfer {g k : I → ℝ → ℝ} {Δ b : I → ℝ} (h : Fib g Δ) (cg : Cont g) (ck : Cont k)
    (hb : ∀ᶠ i in I.𝒰, 0 < b i ∧ Δ i ≤ b i)
    (imp : ∀ δ : I → ℝ, (∀ i, 0 < δ i) → (∀ᶠ i in I.𝒰, δ i ≤ b i) → VanishesAtDepth g δ → VanishesAtDepth k δ) : Fib k Δ := by
  intro ε₀ h₀
  by_contra no
  have : Nonempty {δ : ℝ // 0 < δ} := ⟨1, one_pos⟩
  obtain ⟨δ, hδ⟩ := Index.saturated_pos (I := I) (α := fun _ => {δ : ℝ // 0 < δ})
    (P := fun ε i δ => δ.1 ≤ b i ∧ g i δ < ε ∧ ε₀ < k i δ) (fun _ _ _ _ _ le p => ⟨p.1, p.2.1.trans_le le, p.2.2⟩) fun ε hε => by
      obtain ⟨c, n, a, c₀, c₁⟩ := ((not_eventually.1 no).and_eventually
        ((h (ε / 2) (half_pos hε)).and (Ioo_mem_nhdsGT one_pos))).exists
      refine Index.skolem (I := I) (P := fun i (δ : {δ : ℝ // 0 < δ}) => δ.1 ≤ b i ∧ g i δ < ε ∧ ε₀ < k i δ) ?_
      filter_upwards [Ultrafilter.eventually_not.2 n, a, hb] with i n a hb
      rcases le_or_gt (c * Δ i) 0 with le | lt
      · obtain ⟨δ, p, q, r⟩ := (((cg i _ le).eventually_lt_const (a.trans_lt (half_lt_self hε))).and
          (((ck i _ le).eventually_const_lt (not_le.1 n)).and (Ioo_mem_nhdsGT hb.1))).exists
        exact ⟨⟨δ, r.1⟩, r.2.le, p, q⟩
      · exact ⟨⟨_, lt⟩, by have := pos_of_mul_pos_right lt c₀.le; dsimp only; nlinarith [hb.2], by linarith, not_le.1 n⟩
  obtain ⟨i, p, q⟩ := ((imp (fun i => δ i) (fun i => (δ i).2) ((hδ 1 one_pos).mono fun _ p => p.1)
    (fun ε hε => (hδ ε hε).mono fun _ p => p.2.1.le) ε₀ h₀).and (hδ 1 one_pos)).exists
  exact q.2.2.not_ge p

variable {Ω : I → Type} (ω : I → W.Place) (y z : ∀ i, W.Flag (Ω i))

def sameErr (i : I) (δ : ℝ) : ℝ := dist ((W.red (ω i) δ).flag (y i)) ((W.red (ω i) δ).flag (z i)) / √(I.U i)

def oppErr (i : I) (δ : ℝ) : ℝ :=
  (‖y i‖ ^ 2 + 2 * GaussianFoundations.Flag.pair ((W.red (ω i) δ).flag (y i)) ((W.red (ω i) δ).flag (z i)) + ‖z i‖ ^ 2) / I.U i

variable {ω y z} {Δ : I → ℝ}

theorem at_sameErr : VanishesAtDepth (sameErr ω y z) Δ ↔ W.SameAt ω Δ y z := by
  simp only [VanishesAtDepth, sameErr, HeightedPlaceSystem.SameAt, div_le_iff₀ (I.sqrt_pos _)]

theorem fib_sameErr : Fib (sameErr ω y z) Δ ↔ (W.fibre I ω Δ).Same y z := by
  simp only [Fib, sameErr, div_le_iff₀ (I.sqrt_pos _)]; rfl

theorem at_oppErr : VanishesAtDepth (oppErr ω y z) Δ ↔ OppAt W ω Δ y z := by
  simp only [VanishesAtDepth, oppErr, OppAt, div_le_iff₀ (I.U_pos _)]

variable [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]

theorem fib_oppErr (hy : I.Normed y) (hz : I.Normed z) : Fib (oppErr ω y z) Δ ↔
    (W.fibre I ω Δ).pairing y y + 2 * (W.fibre I ω Δ).pairing y z + (W.fibre I ω Δ).pairing z z = 0 := by
  have self {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] (u : GaussianFoundations.Flag L) : GaussianFoundations.Flag.pair u u = ‖u‖ ^ 2 := GaussianFoundations.Flag.pair_self u
  have t : Tendsto (fun j : ℝ × I => oppErr ω y z j.2 (j.1 * Δ j.2)) ((𝓝[>] 0).curry I.𝒰) _ :=
    ((((W.fibre I ω Δ).tendsto_curry hy hy).add (((W.fibre I ω Δ).tendsto_curry hy hz).const_mul 2)).add
      ((W.fibre I ω Δ).tendsto_curry hz hz)).congr fun j => by
        simp only [self, System.Hom.size_flag, oppErr, add_div, mul_div_assoc]; rfl
  have nn (i δ) : 0 ≤ oppErr ω y z i δ := by
    refine div_nonneg ?_ (I.U_nonneg i)
    have := pow_le_pow_left₀ dist_nonneg (dist_triangle_right ((W.red (ω i) δ).flag (y i)) ((W.red (ω i) δ).flag (z i)) 0) 2
    simp only [FiniteCoverTheory.Flags.dist_origin] at this
    simp only [FiniteCoverTheory.Flags.pair_eq, System.Hom.size_flag] at *
    nlinarith [sq_nonneg (‖y i‖ - ‖z i‖)]
  have : ((𝓝[>] (0 : ℝ)).curry (I.𝒰 : Filter I)).NeBot := ⟨fun e => by
    obtain ⟨c, h⟩ := (eventually_curry_iff.1 (eventually_false_iff_eq_bot.2 e)).exists; exact h.exists.choose_spec⟩
  refine ⟨fun h => le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (ge_of_tendsto' t fun _ => nn ..), fun e ε hε => ?_⟩
  · rw [zero_add]; exact le_of_tendsto t (eventually_curry_iff.2 (h ε hε))
  · exact eventually_curry_iff.1 (t.eventually_le_const (e.trans_lt hε))

variable [HeightAverageLaws]

theorem cont_dist : Cont fun i δ => dist ((W.red (ω i) δ).flag (y i)) ((W.red (ω i) δ).flag (z i)) := by
  intro i d hd
  have e (y z : W.Flag (Ω i)) (s t) : GaussianFoundations.exc (((W.red (ω i) d).flag y) s) (((W.red (ω i) d).flag z) t) =
      GaussianFoundations.exc (((W.red (ω i) 0).flag y) s) (((W.red (ω i) 0).flag z) t) := by
    simp only [System.Hom.cut_flag, GaussianFoundations.excess_eq_rank_sub_rank_inf₂]
    exact congrArg₂ (· - ·) ((((W.red (ω i) d).grade _).scales.rk_eq _).trans (((W.red (ω i) 0).grade _).scales.rk_eq _).symm)
      (tendsto_nhds_unique (W.tendsto_meet (ω i) (y s) (z t) hd) (W.tendsto_meet (ω i) _ _ le_rfl))
  dsimp only
  rw [le_antisymm (State.dist_le_of_gap (fun _ _ => (e ..).le) fun _ _ => (e ..).le)
    (State.dist_le_of_gap (fun _ _ => (e (y i) (z i) ..).ge) fun _ _ => (e ..).ge)]
  exact W.tendsto_dist ..

theorem cont_sameErr : Cont (sameErr ω y z) := fun i d h => (cont_dist i d h).div_const _

theorem cont_oppErr : Cont (oppErr ω y z) := fun i d h => by
  unfold oppErr
  simp only [FiniteCoverTheory.Flags.pair_eq, System.Hom.size_flag]
  exact (((((((cont_dist i d h).pow 2).const_sub _).div_const _).const_mul _).const_add _).add_const _).div_const _

variable {V V' : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, AddCommGroup (V' i)]

theorem tame_quot [∀ i, Finite (V i)] (h : I.Sample V) (D : ∀ i, AddSubgroup (V i)) : I.Tame fun i => W.quot (D i) := by
  obtain ⟨a, -, k⟩ := h.exists_log_le
  choose ι _ q h _ m using fun i => W.exists_chart_quot (A := {D i}) (B := {D i})
    Set.subsingleton_singleton.isChain Set.subsingleton_singleton.isChain
  choose c e using fun i => m i (D i) (by simp)
  simp only [← e]
  refine Index.tame_chart (S := fun _ => W.toSystem) (B := a) (.of_forall h) (k.mono fun i k => le_trans ?_ k)
  rw [e, System.size_quot_sq]
  exact Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero (D i).index_ne_zero_of_finite))
    (Nat.cast_le.2 (Nat.le_of_dvd Nat.card_pos (D i).index_dvd_card))

variable {y : ∀ i, W.Flag (V i)} {z : ∀ i, W.Flag (V' i)} {D : ∀ i, AddSubgroup (V i)} {D' : ∀ i, AddSubgroup (V' i)}

theorem fib_of_box (h : (W.fibre I ω Δ).Box y D) : Fib (oppErr ω y fun i => W.quot (D i)) Δ :=
  have := h.finite
  (fib_oppErr h.normed (Index.Tame.normed (S := fun _ => W.toSystem) (tame_quot h.sample D))).2 h.opp

theorem box_of_fib [StateTheory] (h : (W.fibre I ω Δ).Box y D) (s : (W.fibre I ω Δ).State z)
    (k : Fib (oppErr ω (fun i => W.oplus (y i) (z i)) fun i => W.quot ((D i).prod (D' i))) Δ) : (W.fibre I ω Δ).Box z D' := by
  have := h.finite; have := s.finite
  have u := h.toState.oplus s
  have e := (fib_oppErr u.normed (Index.Tame.normed (S := fun _ => W.toSystem) (tame_quot u.sample _))).1 k
  have a := tame_quot (W := W) h.sample D; have b := tame_quot (W := W) s.sample D'
  have c : I.Centred fun i => W.quot (D i) := by simp [Index.Centred]
  simp only [← W.oplus_quot] at e
  rw [pairing_oplus h.tame h.tame s.tame s.tame h.mean h.mean, pairing_oplus h.tame a s.tame b h.mean c,
    pairing_oplus a a b b c c] at e
  have o := h.opp
  exact ⟨s, by dsimp only at *; linarith⟩

end ShtukaTheory.Theta.Lattices
