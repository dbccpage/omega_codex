import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.AmpleMinors
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.Readings

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small deep_zero_iff)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} [m.AtLeastTwo]
  {X : Region L} {c : Fin 2 → Rim} {w w' B : ℝ}
open ValuedField

theorem Geometry.exists_spikes (g : Geometry A c) {𝒴 : Fin 2 → Filter (Roots ℂ_[ℓ])} [∀ i, (𝒴 i).NeBot] (h : ∀ i x, ∀ᶠ y in 𝒴 i, ‖y - x‖₊ = (c i).size x)
    {good : Fin 2 → Set _} (k : ∀ i, good i ∈ 𝒴 i) (M) : ∃ s : SmallCircleFamily g, M ≤ s.M ∧ ∀ i j, s.centre i j ∈ good i := by
  classical
  let P i y := y ∈ good i ∧ ∀ x ∈ g.special, ‖y - x‖₊ = (c i).size x
  let R i (x : Roots ℂ_[ℓ]) j y := pw (c i).depth ≤ ‖x - y‖₊ ∧ pw (c j).depth ≤ ‖y - x‖₊
  have new (t : Finset _) (j) : ∃ y, P j y ∧ ∀ x ∈ t, ∀ i, P i x → R i x j y :=
    ((Eventually.and (k j) (g.special.eventually_all.2 fun x _ => h j x)).and (t.eventually_all.2 fun x _ => h j x)).exists.imp fun y => .imp_right fun e x m i p => by
      simp [R, nnnorm_swap x y, e x m, Rim.size, p.2 _ (g.mem j)]
  obtain ⟨y, a, b⟩ := exists_seq_of_forall_finset_exists (fun y : Fin 2 → _ => (∀ i, P i (y i)) ∧ R 0 (y 0) 1 (y 1)) (fun x y => ∀ i j, R i (x i) j (y j)) fun t h => by
    obtain ⟨u, pu, ru⟩ := new (t.biUnion (Finset.univ.image ·)) 0
    obtain ⟨v, pv, rv⟩ := new (insert u (t.biUnion (Finset.univ.image ·))) 1
    exact ⟨![u, v], ⟨Fin.forall_fin_two.2 ⟨pu, pv⟩, rv u (by simp) 0 pu⟩, fun x m i =>
      have k : x i ∈ t.biUnion (Finset.univ.image ·) := Finset.mem_biUnion.2 ⟨x, m, Finset.mem_image_of_mem _ (by simp)⟩
      Fin.forall_fin_two.2 ⟨ru _ k i ((h x m).1 i), rv _ (Finset.mem_insert_of_mem k) i ((h x m).1 i)⟩⟩
  refine ⟨⟨M + 1, M.succ_pos, fun i j => y j i, fun i j => ((a j).1 i).2, fun {i j i' j'} l => ?_⟩, M.le_succ, fun i j => ((a j).1 i).1⟩
  obtain o | rfl | o := lt_trichotomy j j'
  exacts [(l.not_ge (b _ _ o i i').1).elim, by fin_cases i <;> fin_cases i'; exacts [by simp, (l.not_ge (a j).2.1).elim, (l.not_ge (a j).2.2).elim, by simp],
    (l.not_ge (b _ _ o i' i).2).elim]

theorem Geometry.eventually_thick (g : Geometry A c) (w') : ∃ B, (∀ β : BaseWeightSlopes w', ‖g.heights β.lo β.hi‖ ≤ B) ∧ ∀ᶠ w in atTop, ∀ u, ‖u‖ ≤ B + 1 → ∀ q, g.mass u q < w := by
  obtain ⟨B, h⟩ := (isCompact_Icc (a := 0) (b := ((fun _ => w', fun _ => w') : (Fin 2 → ℝ) × (Fin 2 → ℝ)))).exists_bound_of_continuousOn
    (f := fun x => g.heights x.1 x.2) (continuous_pi fun ⟨i, p⟩ => by cases p <;> simp only [heights, cond, Matrix.mulVec, dotProduct] <;> fun_prop).continuousOn
  obtain ⟨C, k⟩ := (isCompact_closedBall 0 (B + 1)).exists_bound_of_continuousOn (f := g.mass)
    (continuous_pi fun ⟨i, p⟩ => by cases p <;> simp only [mass, hi, lo, cond, Matrix.mulVec, dotProduct] <;> fun_prop).continuousOn
  exact ⟨B, fun β => h (β.lo, β.hi) (by refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> intro i <;> dsimp <;> linarith [β.mem i]), (eventually_gt_atTop C).mono fun _ l u b q =>
    ((le_abs_self _).trans ((norm_le_pi_norm (g.mass u) q).trans (k u (by simpa)))).trans_lt l⟩

theorem Spiked.isSide [Fence W] {g : Geometry X.A c} {s : ℕ → SmallCircleFamily g} (P : Spiked X s w) (pos : 0 < w) (lt : w' < w) (low : ∀ β : BaseWeightSlopes w', ‖g.heights β.lo β.hi‖ ≤ B)
    (thick : ∀ u, ‖u‖ ≤ B + 1 → ∀ q, g.mass u q < w) {S : Set (Divisor (m + 1))} (h : ∀ D ∈ S, D ∈ poles W ∧ ∀ k, D.deg k < w) (i) :
    Stokes.Side X.ring (P.reading W w' pos).value S (P.unit * 4) (fun β : BaseWeightSlopes w' => β.lo i) (·.hi i) ((P.reading W w' pos).read i) := by
  classical
  let R (β : BaseWeightSlopes w') D := P.window (cutoff_mem W D) i (g.heights β.lo β.hi)
  have le (β D) : R β D ≤ ball 0 := P.window_le ..
  have deg {D} (m : D ∈ S) : ∀ k, (cutoff W D).deg k < w := (cutoff_eq (h D m).1).symm ▸ (h D m).2
  have up {D θ} (m : D ∈ S) (p : 0 ≤ θ) (t : Finset (BaseWeightSlopes w')) (γ : BaseWeightSlopes w') (k : ∀ β ∈ t, γ.lo i ≤ β.lo i ∧ β.hi i ≤ γ.hi i) :
      len (t.sup (R · D)) (ball θ) ≤ θ * (P.unit * (D.volume * (γ.hi i - γ.lo i + 2 * θ))) := by
    obtain rfl | p := p.eq_or_lt; · simp [len_of_le (Finset.sup_le fun β _ => le β D)]
    exact (P.len_window _ (deg m) pos t _ (fun β j => ⟨thick _ (by linarith [low β]), by simpa using k β j⟩) (γ.mem i).2.1.le p).trans (by rw [cutoff_eq (h D m).1])
  have rank {D} (m : D ∈ S) (β : BaseWeightSlopes w') : P.unit * (β.hi i - β.lo i) * D.volume ≤ rk (fib (R β D)) :=
    (P.le_rk_fib _ (deg m) β lt i).trans' (by rw [cutoff_eq (h D m).1])
  refine Side.of_bounds (A := X.ring) (v := P.value (P.full pos)) (R := R) P.unit_pos.le
    (P.keeps _ (fun _ => le_rfl) fun h e _ => Bop.deep_iff.1 (P.deep_values h fun _ i => (low_eq_zero i.2 e).ge)) (fun β D E a m => ?_) le up rank
    fun {_ α β} m e => mem_of_superset (Ioc_mem_nhdsGT one_pos) fun _ => P.fib_inf_le _ (deg m) pos thick (low α) (low β) (by simpa)
  simp only [R, window, act_twist]
  refine (twist _).mono (le_trans (le_of_eq ?_) (act_mono _ ((P.reading W w' pos).keeps β m)))
  rw [← ValuedField.act_mul, ← map_mul, π, ← P.commute_value, map_mul, ValuedField.act_mul]; rfl

variable (g : Geometry X.A c) (room : (X.sites \ L.sites).Infinite) {𝒴 : Fin 2 → ℕ → Filter (Roots ℂ_[ℓ])} [∀ i k, (𝒴 i k).NeBot]
  (generic : ∀ i k x, ∀ᶠ y in 𝒴 i k, ‖y - x‖₊ = (c i).size x)
include g room generic

theorem exists_spiked {good : Fin 2 → ℕ → Set _} (mem : ∀ i k, good i k ∈ 𝒴 i k) (M : ℕ → ℕ) (pos : 0 < w) : ∃ (s : ℕ → SmallCircleFamily g) (P : Spiked X s w),
    P.set ⊆ FineListLimitData.reach X g.margin ∧ ∀ i k,
    let discs := (s k).kind (i, false); discs ⊆ (s k).smallCircles ∧ M k ≤ discs.card ∧ ∀ c ∈ discs, c.centre ∈ good i k ∧ 2 * discs.card ≤ c.depth := by
  choose s big good using fun k => g.exists_spikes (𝒴 := (𝒴 · k)) (generic · k) (mem · k) (M k)
  obtain ⟨P, sub⟩ : ∃ P : Spiked X s w, _ := FineListLimitData.nonempty room (s · |>.apart) g.pos (fun k c i => ⟨(s k).holds c i, by
      obtain ⟨_, -, rfl⟩ := Finset.mem_map.1 i; exact set_anti _ g.pos.le ((s k).centre_mem ..)⟩)
    (fun k => Sum.rec (fun _ => pos) fun _ => div_pos pos (Nat.cast_pos.2 (s k).pos)) (v := (w * w) ^ m * (4 * w)) (by positivity) fun k => by
      have := (s k).pos; simp [SmallCircleFamily.smallCircles, Rim.volume]; field_simp
  refine ⟨s, P, sub, fun i k => ⟨Finset.forall_mem_map.2 fun _ _ => (s k).smallCircle_mem .., by simpa using big k, Finset.forall_mem_map.2 fun j _ => ⟨good k i j, ?_⟩⟩⟩
  have : 2 ≤ g.length := g.exists_length.choose_spec.1
  change _ ≤ (c i).depth + (g.length + (0 : ℕ)) * (s k).M
  rw [SmallCircleFamily.card_kind]; qify at this ⊢; nlinarith [(c i).pos, (s k).M.cast_nonneg (α := ℚ)]

variable {K' : Fin 2 → Lin} [∀ i, Tensor (K' i)] [∀ i, ValuedField (K' i)] {Y : ∀ i, Fibre (m + 1) (K' i)} {ρ : ∀ i, X.Restriction (Y i)} (alike : ∀ i, (ρ i).Alike (𝒴 i))
include alike

theorem exists_uniform : ∃ E, ∀ w > 0, ∀ s : Set (X.annulus ρ).Matrix, s.Finite → ∃ (R : AnnulusSectionReading (X.annulus ρ).toRing g.H w) (κ : ℝ), R.Uniform s κ 4 E := by
  classical
  choose E alike using fun i (n : ℕ) => alike i (1 / (n + 1)) (by positivity)
  choose! N small using fun ε (p : 0 < ε) => exists_nat_one_div_lt (K := ℝ) p
  refine ⟨fun ε => 4 * ‖(E · (N ε))‖ + 16, fun w' w0 r fin => ?_⟩
  have divs := fin.biUnion fun a _ => a.finite_divisors
  obtain ⟨W, _, pole⟩ : ∃ W : Walls m, Fence W ∧ ∀ D ∈ ⋃ a ∈ r, a.divisors, D ∈ poles W :=
    ⟨coords m ∪ divs.toFinset.biUnion (·.support.image fun l => (l.side, l.form)), ⟨by simp, Finset.forall_mem_union.2 ⟨Fence.norm_eq, fun l h => by
      obtain ⟨D, i, k⟩ := Finset.mem_biUnion.1 h
      obtain ⟨l, n, rfl⟩ := Finset.mem_image.1 k
      obtain ⟨a, -, ⟨j, rfl⟩ | ⟨j, rfl⟩⟩ := mem_iUnion₂.1 (divs.mem_toFinset.1 i)
      exacts [a.source_primitive j l n, a.target_primitive j l n]⟩⟩,
      fun D i l k => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨D, divs.mem_toFinset.2 i, Finset.mem_image_of_mem _ k⟩)⟩
  obtain ⟨B, low, thick⟩ := g.eventually_thick w'
  obtain ⟨w, thick, lt, deg⟩ := (thick.and ((eventually_gt_atTop w').and (divs.eventually_all.2 fun D _ => eventually_all.2 fun k => eventually_gt_atTop (D.deg k)))).exists
  have pos := w0.trans lt; have := fin.to_subtype
  let T := Fin 2 × ℕ × r × {t : ℚ × ℚ // 0 ≤ t.1 ∧ t.1 < t.2}
  choose good M mem alike using fun t : T => alike t.1 t.2.1 t.2.2.1.1.ample W w _ _ _ (half_pos (negPower_pos (c t.1).depth)) _ ⟨_, g.pos, FineListLimitData.inner_reach g.pos⟩
    (fun D h => have k := Ring.Matrix.mem_ample _ h; ⟨k.2, deg D (mem_biUnion t.2.2.1.2 k.1)⟩) (Rat.cast_nonneg.2 t.2.2.2.2.1) (Rat.cast_lt.2 t.2.2.2.2.2)
  obtain ⟨U, top⟩ : ∃ U : ℕ → Finset T, Tendsto U X.𝒦 atTop := ⟨_, atTop.exists_seq_tendsto.choose_spec.comp X.grows.out.choose_spec⟩
  obtain ⟨s, P, sub, discs⟩ := exists_spiked g room generic (good := fun i k => {y | ∀ t ∈ U k, t.1 = i → y ∈ good t k})
    (fun i k => (U k).eventually_all.2 fun t _ => eventually_imp_distrib_left.2 (· ▸ mem t k)) (fun k => (U k).sup (M · k)) pos
  have side := P.isSide pos lt low thick fun D h => ⟨pole D h, deg D h⟩
  refine ⟨P.reading W w' pos, _, P.unit_pos, ⟨by simp, fun _ => by simp only [Pi.zero_apply]; positivity⟩, side, fun a b c => P.cut_eq pos a b c, fun {β i t θ ε} z t0 θ0 ε0 a k => ?_⟩
  have mass := thick _ ((low β).trans (by simp))
  have eq {D} (h : D ∈ a.divisors) := cutoff_eq (pole D (mem_biUnion k h))
  replace deg {D} (h : D ∈ a.divisors) : ∀ k, (cutoff W D).deg k < w := (eq h).symm ▸ deg D (mem_biUnion k h)
  have κ0 := P.unit_pos; have x0 := z ▸ (β.mem i).2.1
  simp only [a.len_ample ((side i).keeps β) ((side i).bounded β) fun D h n => P.window_eq_bot _ (deg h) β lt mass i (by rwa [eq h]), (X.annulus ρ).len_ample a]
  refine (abs_len_sub_le ((side i).image_le_ball a.ample β).within ((X.annulus ρ).map_le a.ample i).within t0 θ0 κ0 x0 (Y i).unit_pos a.ample.size_nonneg ε0.le
    (norm_nonneg (E · (N ε))) (fun θ p => ?_) (fun θ p => (X.annulus ρ).len_le_size _ i p.le) fun u v p l big => ?_).trans (by grw [a.size_ample])
  · refine le_trans ?_ (a.ample.len_goal_le (M := (P.reading W w' pos).read i β) (N := ⊥) (θ := θ) (c := P.unit * θ * (β.hi i + 2 * θ)) (by positivity) ((side i).bounded β) fun D h => ?_)
    · rw [show a.ample.goal (⊥ : _ → (P.reading W w' pos).K.Mod Unit) = ⊥ from le_bot_iff.1 fun _ h => Lin.Sub.mem_bot.2 (funext fun j =>
        congrFun (Lin.Sub.mem_bot.1 (mem_directSum_mod.1 h j)) ()), bot_sup_eq]
      exact len_mono_left ((side i).image_le ..) _ (within_ball ((side i).goal_le ..) _)
    replace h := (a.mem_ample h).1
    have := P.len_window (cutoff_mem W D) (deg h) pos (p := i) {g.heights β.lo β.hi} id (by simp [mass]) (β.mem i).2.1.le p
    rw [Finset.sup_singleton] at this; rw [Pi.bot_apply, bot_sup_eq]; exact this.trans (by rw [eq h, z]; linarith)
  let τ : T := (i, N ε, ⟨a, k⟩, ⟨(u, v), p, l⟩)
  have := a.ample.size_nonneg
  refine (alike τ (s · |>.kind (i, false)) P sub (by simp) ((top.eventually_ge_atTop {τ}).mono fun n h => ?_) _ ⟨x0, (β.mem i).2.2.trans_lt lt⟩
    (big.trans' (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (norm_le_pi_norm (E · (N ε)) i)) (Rat.cast_nonneg.2 (p.trans l.le)))) ((P.reading W w' pos).read i β)
    (fun D h => by nth_rw 1 [← eq (a.mem_ample h).1]; exact P.isOver _ (deg (a.mem_ample h).1) β lt mass z) _ (P.value_incl (P.full pos))
    fun _ => P.lattice_values (P.full pos)).imp (·.trans (by grw [← small ε ε0]; rfl)) (·.trans (by grw [← small ε ε0]; rfl))
  replace h : τ ∈ U n := by simpa using h
  exact (discs i n).imp_right (.imp (Finset.le_sup (f := (M · n)) h).trans fun k c j => (k c j).imp_left (· τ h rfl))

theorem stokes : (X.annulus ρ).Stokes ∧ (X.annulus ρ).DeepStokes :=
  let ⟨_, h⟩ := exists_uniform g room generic alike
  ⟨stokes_of_readings _ g.inverse.1 g.inverse.2.1 g.inverse.2.2 fun w p s f => let ⟨R, κ, u⟩ := h w p s f; ⟨R, κ, u.good one_pos⟩,
    deepStokes_of_readings g.inverse.1 g.inverse.2.1 g.inverse.2.2 h⟩

end SteinbergForms.Filling.Stokes
