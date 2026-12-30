import Gln.GaussianModel.Varieties.Heart.Cut.ChangeOfModel

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Heart
open RamanujanBound GaussianCohomology Jets GaussianFoundations.Laurent Submodule Marked
open Fintype (card)
open scoped TensorProduct
variable {S : Blocks} {R α V W N : Type} [OpField R] [Algebra Qbar R] [Fintype α] [Fintype N] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {m l n : ℕ} {s : Scale S.width} {a : ℤ}

abbrev ThreeBundles.shiftedBundleTriple (P : ThreeBundles R m s l) (a : ℤ) : Probes R S.width := ⟨P.src.K.shift (a + P.c), P.tgt.K.shift (a + P.c), P.mid.K.shift (a + P.c)⟩

theorem excess_map_number (g : V →ₗ[R] W) (A B) : exc ((Submodule.map (number R V N).toLinearMap A).map (g.compLeft _)) (Submodule.map (number R W N).toLinearMap B) =
    exc (A.map (g.compLeft N)) B := by rw [← excess_map_of_injective₂ (f := (number R W N).toLinearMap) (number ..).injective, ← map_comp, ← map_comp]; rfl

theorem gain_le {N u v x y p q δ ε : ℝ} (pos : 0 < N) (h : |u - N * x| ≤ 2 * (N * δ)) (k : |v - N * y| ≤ 2 * (N * δ)) (l : 6 * δ ≤ ε) :
    2 * (x - p) - (y - q) ≤ (2 * u - v) / N - (2 * p - q) + ε := by
  linarith [(le_div_iff₀ pos (a := 2 * x - y - 6 * δ) (b := 2 * u - v)).2 (by linarith [abs_le.1 h, abs_le.1 k])]

variable (R S)

theorem eventually_improvable_bound : ∀ᶠ m : ℕ in .atTop, ∀ {s l} (P : ThreeBundles (S := S) R m s l) (a : ℤ), a = 2 * S.width + 7 → (∀ (n) [NeZero n], Nonempty (Setup (S.var Qbar) R n m s)) →
    ∀ C ≥ 20, (P.shiftedBundleTriple a).HasImprovableBound S l C := by
  filter_upwards [eventually_improves (S.var Qbar) R] with m h s l P a ha setup C big b t ε ε0
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt ε0 (6 * ((S.width + 2) * card (Finset (Fin (S.width + 1)))))
  have six : 6 * δ ≤ ε := le_trans (by gcongr; exact le_mul_of_one_le_right (by simp) (mod_cast Nat.mul_pos (by omega) Fintype.card_pos)) small.le
  obtain ⟨s', η, η0, h⟩ := h P a ha b t δ δ0
  refine ⟨s', η, η0, fun _ => ?_⟩
  filter_upwards [h, Filter.eventually_ne_atTop 0] with n h n0 z α _ W T few short uses _ sub
  have : NeZero n := ⟨n0⟩
  obtain ⟨A, f, M, L, k, j, σ, _, gain, src, tgt, regular, killed, loc, loc'⟩ := h (setup n).some (z.place n) α W T few short uses sub
  clear h
  have v0 := z.vol_nonneg (n := n); have := uses.finite.to_subtype
  have pos : (0 : ℝ) < card L.N := Nat.cast_pos.2 Fintype.card_pos
  have on (K : Bundle R _) (i) := K.on_shift (n := n) z (add_right_comm a P.c i)
  have on₀ (K : Bundle R _) := K.on_shift (n := n) z (add_zero (a + P.c))
  let U (K i) := (M.smooth σ W ((z.place n).kernel K) i).map (number R _ L.N).toLinearMap
  have le (K i) : U K i ≤ rows _ ((((z.place n).kernel K).marked (S.units n) ((i + P.c) • (polar _ n).deg)).sol W) := map_le_iff_le_comap.2 fun _ m _ t => m.1 _ t
  have deg {b : ℤ} {f} (h : f ∈ S.forms Qbar fun i => b * (S.units n i : ℕ)) : S.reduce f ∈ (S.var Qbar).deg (b • (polar (S.var Qbar) n).deg) := ⟨f, h, rfl⟩
  let B : (P.shiftedBundleTriple a).Part z n W := ⟨card L.N, Fintype.card_pos, U P.src.K a, U P.tgt.K a, (U P.mid.K <| a + ·), by rw [on₀]; exact le .., by rw [on₀]; exact le ..,
    fun _ => by rw [on]; exact le .., fun _ => (M.smooth_fg ..).map _,
    fun o h ⟨v, m, w⟩ => w ▸ ⟨_, add_assoc a _ _ ▸ M.smooth_right _ σ uses.finite o (deg h) (mem_map_of_mem m), rfl⟩,
    fun i => M.val ((z.place n).kernel P.mid.K).plain ((a + i) • (polar _ n).deg + 0 • (S.embedded Qbar).step),
    fun i => (M.val_le (g' := (a + i + P.c) • (polar _ n).deg) _ (by module)).trans (pi_mono fun _ _ => (congrArg Marked.top (on P.mid.K i)).ge),
    fun _ => M.val_fg, fun o h m => add_assoc a _ _ ▸ M.base_right _ o (deg h) (mem_map_of_mem m)⟩
  replace gain (i : ℕ) (h : i ≤ l) : exc (B.base i) (((P.shiftedBundleTriple a).mid.on z n i).val T) / 20 ≤ B.gain T + ε * z.vol n := by
    rw [Probes.Part.gain, on₀, on₀, on]
    rw [← rdim_map_number (M.smooth σ W ((z.place n).kernel P.src.K) a)] at src
    rw [← rdim_map_number (M.smooth σ W ((z.place n).kernel P.tgt.K) a)] at tgt
    exact (gain i h).trans (gain_le (δ := δ * z.vol n) pos src tgt (by grw [← six, mul_assoc]))
  have nonneg : 0 ≤ B.gain T + ε * z.vol n := have := Module.Finite.iff_fg.2 (B.base_fg (0 : ℕ)); (div_nonneg excess_nonneg₅ (by simp)).trans (gain 0 bot_le)
  have four : 4 * (card L.N * (δ * z.vol n)) ≤ card L.N * (ε * z.vol n) := by grw [← six]; linarith [show 0 ≤ card L.N * (δ * z.vol n) by positivity]
  refine ⟨B, fun i _ => ?_, nonneg, fun i _ => ?_, fun i h => by grw [big]; linarith [gain i h], fun u _ i h => (div_le_iff₀' pos).2 ?_,
    fun g h => (excess_map_number ..).trans_le ((loc g (by rwa [on₀, on₀] at h)).trans four), fun i g k h => (excess_map_number ..).trans_le ((loc' i k g (by rwa [on₀, on] at h)).trans four)⟩
  · refine (M.total_smooth (b := a) (a := i) ((z.place n).kernel P.mid.K) σ uses.finite fun x _ _ => (regular x (by omega) (by omega)).2).trans ?_
    change _ * (_ * (_ * (_ * z.vol n))) ≤ card L.N * _
    grw [← small.le]; exact le_of_eq (by ring)
  · exact M.total_base (b := a) (a := i) ((z.place n).kernel P.mid.K) fun x _ _ => (regular x (by omega) (by omega)).1
  have : FinDim R (M.smooth σ W ((z.place n).kernel P.mid.K) (a + i)) := finDim_inf
  exact (annihilated_number (X := S.var Qbar) u this).trans ((killed u i h).trans 
    (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) v0) (Nat.cast_nonneg _)) _) pos.le))

theorem eventually_regularises : ∀ᶠ m : ℕ in .atTop, ∀ {s l} (P : ThreeBundles (S := S) R m s l) (a : ℤ), a = 2 * S.width + 7 → (∀ (n) [NeZero n], Nonempty (Setup (S.var Qbar) R n m s)) →
    ∀ᶠ C in .atTop, (P.shiftedBundleTriple a).Regularises S l C := by
  filter_upwards [eventually_regular (S.var Qbar) R] with m h s l P a ha setup
  filter_upwards [Filter.eventually_ge_atTop ((S.width + 2) * card (Finset (Fin (S.width + 1))) * 2 : ℝ)] with C big b t ε ε0
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt ε0 ((S.width + 2) * card (Finset (Fin (S.width + 1))))
  obtain ⟨s', η, η0, h⟩ := h P a ha b t δ δ0
  refine ⟨s', η, η0, ?_⟩
  filter_upwards [h, Filter.eventually_ne_atTop 0] with n h n0 z U V g g' hU hV
  have : NeZero n := ⟨n0⟩
  have up {T} (h : Bounded (R := R) (α := Unit) T t b) : Bounded T t (b + 1) := ⟨h.1, h.2.1.step, h.2.2.step⟩
  rw [Bundle.on_shift _ z (add_zero (a + P.c)), Bundle.on_shift _ z (add_zero (a + P.c)),
    show (P.shiftedBundleTriple a).mid.on z n = _ from funext fun i => P.mid.K.on_shift (n := n) z (add_right_comm a P.c i)]
  intro loc i _ _
  have last {x y w v : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) (v0 : 0 ≤ v) : (S.width + 2) * (card (Finset (Fin (S.width + 1))) * (δ * v + 2 * (x + y + |w|))) ≤ ε * v + C * (x + y + |w|) := by
    grw [← small.le, ← big]; exact le_of_eq (by ring)
  replace h := h (setup n).some (z.place n) U V g g' (up hU) (up hV) loc
  refine (total_bound (b := a) (a := i) commute_axis (((z.place n).kernel P.mid.K).val_axis P.c U) (Kernel.val_axis _ P.c V) fun x _ _ => ?_).trans (last ?_ ?_ z.vol_nonneg)
  · obtain ⟨x, rfl⟩ := Int.le.dest (show a ≤ x by omega)
    exact h x (by omega)
  · exact excess_nonneg₅ (A := (P.tgt.marked (z.place n) (a + P.c)).val U)
  · exact excess_nonneg₅ (A := (P.src.marked (z.place n) (a + P.c)).val U ⊓ _)

variable {R S}

theorem defect_lineSol [NeZero n] (Z : Setup (S.var Qbar) R n m s) (W : Conds S.Spot R α) [Fintype W] (le : m ≤ a) :
    defect S n (fun a => ((S.lineSpace R (S.units n) fun i => a * S.units n i).reindex Blocks.Spot.mark).sol W) ⊥ a = (lineSol (S.var Qbar) n W).defect a := by
  have same (k : ℕ) : ((S.lineSpace R (S.units n) fun i => (a + k) * S.units n i).reindex Blocks.Spot.mark).sol W = (lineSol (S.var Qbar) n W).deg (a + k) := by
    exact Z.regularSaturatedFrom₂.lineSol_eq (by omega) _ rfl (fun _ _ => rfl) fun _ => rfl
  rw [defect_eq_total, defect, funext fun T : Finset _ => same T.card, Finset.sum_congr rfl fun T _ => by rw [same]]; rfl

theorem ThreeBundles.balances (P : ThreeBundles R m s l) (ha : a = 2 * S.width + 7) (setup : ∀ (n) [NeZero n], Nonempty (Setup (S.var Qbar) R n m s)) (far : 2 * m + S.width ≤ P.c) :
    ∃ N, ∀ᶠ C in .atTop, (P.shiftedBundleTriple a).Balances S l C (.Icc (P.c - m - S.width) N) := by
  obtain ⟨N, h⟩ := (P.eventually_balances (S.var Qbar) ha).exists
  use N
  filter_upwards [Filter.eventually_ge_atTop 20, Filter.eventually_ge_atTop (2 * N : ℝ), Filter.eventually_ge_atTop ((S.width + 2) * card (Finset (Fin (S.width + 1))) * 3 * N : ℝ)]
    with C c₁ c₂ c₃ t
  filter_upwards [Filter.eventually_ne_atTop 0] with n n0 z α _ T _
  have : NeZero n := ⟨n0⟩
  obtain ⟨Z⟩ := setup n
  rw [Bundle.on_shift _ z (add_zero (a + P.c)), Bundle.on_shift _ z (add_zero (a + P.c)),
    show (P.shiftedBundleTriple a).mid.on z n = _ from funext fun i => P.mid.K.on_shift (n := n) z (add_right_comm a P.c i)]
  refine (h Z (z.place n) T).imp id fun h W uses => ?_
  have := uses.finite.fintype
  have eq : defects n W (.Icc (P.c - m - S.width) N) = _ := Finset.sum_congr rfl fun p k => defect_lineSol Z W (by simp at k; omega)
  have pos (p) : 0 ≤ (lineSol (S.var Qbar) n W).defect p := have : FinDim R ((lineSol (S.var Qbar) n W).chains p) := finDim_pi _; excess_nonneg₅.trans_eq (defect_eq_excess _).symm
  have ε0 := (Finset.sum_nonneg fun p _ => pos p).trans_eq eq.symm
  obtain ⟨h₁, h₂, h₃⟩ := h W _ ε0 fun p k => (Finset.single_le_sum (fun p _ => pos p) (Finset.mem_Icc.2 k)).trans_eq eq.symm
  generalize defects n W _ = ε at ε0 h₁ h₂ h₃
  have first {x y w : ℝ} (p : 0 ≤ y) (h : x + y / 20 ≤ w + 2 * (N * (card z.μ * ε))) : x + C⁻¹ * y ≤ w + C * card z.μ * ε := by
    grw [inv_anti₀ (by simp) c₁, ← c₂]; linarith
  refine ⟨fun i k => first (excess_nonneg₅ (A := (P.mid.marked (z.place n) _).sol W)) (h₁ i k), h₂.trans (show N * (card z.μ * ε) ≤ _ by rw [mul_assoc]; gcongr; linarith [N.cast_nonneg (α := ℝ)]),
    fun i _ => (total_bound (B := ⊥) (b := a) (a := i) commute_axis (fun j i => ?_) (by simp) fun x _ _ => h₃ x (by omega) (by omega)).trans
      (show _ * (_ * (3 * (N * (card z.μ * ε)))) ≤ _ by grw [← c₃]; exact le_of_eq (by ring))⟩
  simpa only [val_whole] using ((z.place n).kernel P.mid.K).val_axis (n := n) P.c (whole uses.finite) j i

end GaussianVarieties.Heart
