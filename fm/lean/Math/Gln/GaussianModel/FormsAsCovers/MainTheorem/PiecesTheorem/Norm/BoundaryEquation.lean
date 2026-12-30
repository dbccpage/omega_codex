import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.Pencil
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Splitting.SubquotientRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.DeepSequences
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Bracket

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Generic
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Finset GenericFibreTheory.Rational Robustness.Ranks Far.Line Grand.GradedComplexes
open FormsAsCovers.Shear (tw sec)
open Language.Thick (coh)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r a b N K : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r}
  {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {A : Rich 𝔸} {κ : Kind 𝒜} {h : G} {C η : ℝ} {σ : Stability (𝔸.Mod R)} {X : 𝔸.Mod R} {M : GrMod 𝒜 (Spaces R)} {x : Axes.Form 𝒜}

theorem rank_le_error {U V W : Spaces R} (f : U ⟶ V) (g : V ⟶ W) : rank f ≤ rank (f ≫ g) + isoError g := by linarith only [rank_sylvester f g, isoError_eq g, rank_le_tgt g]

variable (r K C) in
noncomputable def koszulPassCostBound : ℝ := r + 3 + 2 * cost r K * C ^ 2

theorem one_le_passCost : 1 ≤ koszulPassCostBound r K C := by have := cost_twist_constant_pos r K; rw [koszulPassCostBound, ← sub_nonneg]; ring_nf; positivity

set_option maxHeartbeats 800000 in
theorem IsNear.rank_le {g s} (near : IsNear κ h K M X η) (w : IsWindow A h a b N C σ) (le : N < K) (nef : g ∈ A.nef) (small : (2⁻¹ : ℝ) • h - g ∈ A.nef)
    (dead : rank (M.act (a • h) (a • h + g) s) ≤ η) : rank ((coh 0 X).act (a • h) (a • h + g) s) ≤ koszulPassCostBound r K C * η := by
  obtain ⟨Z, u, v, roof⟩ := near.roof
  have one := w.one_le; have order := w.order; have η0 := (rank_nonneg _).trans dead; have nh := w.ample.nef; have := Real.pi_gt_three
  have am : IsAmple A (h - g) := Prime.Split.ample_of (w.ample.smul (inv_pos.2 two_pos)) (Prime.Split.nef_of small)
  have early : rank (((kernel.ι u ≫ v) ≫ cohMap (σ.hiπ (-(1 / 5)) X)).app (a • h + g)) ≤ (r + 1) * η := by
    grw [Prime.Split.coh_earlier (𝔹 := am.axes) fun k l => w.clean (σ.above_hi (-(1 / 5)) X).mono ?_, add_zero, IsAmple.axes_h, show a • h + g + (h - g) = (a + 1) • h by module, rank_le_src,
      ← (roof (a + 1) (mem_Icc.2 (by omega))).2.1, Prime.Split.error_eq, ← len_nonneg ((cokernel u).obj _), add_zero]
    rw [IsAmple.axes_h]
    obtain _ | k := k
    · exact Prime.Split.nef_of (add_mem (nef_sub nh (show a + 1 ≤ (r + 2) * b by nlinarith only [order.1, order.2.1, Nat.zero_le (r * b)])) am.nef)
    exact Prime.Split.nef_of (add_mem (nef_sub nh (show a + (k + 1) ≤ (r + 2) * b by nlinarith only [order.1, order.2.1, l])) (nsmul_mem nef k))
  have rest : isoError ((cohMap (σ.hiπ (-(1 / 5)) X)).app (a • h + g)) ≤ 2 * (cost r K * (C * (C * η))) := by
    have := cost_twist_constant_pos r K
    grw [isoError_le_row (σ.isTri ..).rot.choose_spec, Tests.Mods.row_shift, row_le nh (K := K) (.of_nef (add_mem (nsmul_mem nh a) nef)
      (Prime.Split.nef_of (add_mem (nef_sub nh (show a + 1 ≤ K by omega)) am.nef))), w.le_mass, w.lo_le fun n m => neg_le_irreg.trans (near.irreg n (Icc_subset_Icc_right le.le m))]
  rw [GrMod.comp_app] at early
  replace early := (rank_le_error ..).trans (add_le_add early rest)
  rw [koszulPassCostBound]
  have err := (roof a (mem_Icc.2 (by omega))).2.2
  generalize a • h + g = c at early dead; generalize a • h = o at err dead
  obtain ⟨t, e⟩ : ∃ t, t ≫ (kernel.ι u).app c = kernel.ι (Z.act o c s ≫ u.app c) ≫ Z.act o c s :=
    ⟨_, (KernelFork.IsLimit.lift' (isLimitOfHasKernelOfPreservesLimit (GrMod.eval 𝒜 _ c) u) _ ((Category.assoc ..).trans (kernel.condition _))).2⟩
  have p := (rank_comp_le_right t _).trans early; have q := (rank_comp_le_right (u.app o) _).trans dead
  rw [GrMod.comp_app, reassoc_of% e] at p; rw [← u.comm] at q
  linarith only [p, q, err, isoError_eq (v.app o), rank_le_src (v.app o), rank_sylvester (v.app o) ((coh 0 X).act o c s), congrArg rank (v.comm o c s),
    rank_sylvester (kernel.ι (Z.act o c s ≫ u.app c)) (Z.act o c s ≫ v.app c), rank_of_mono (kernel.ι (Z.act o c s ≫ u.app c)), len_kernel (Z.act o c s ≫ u.app c)]

set_option maxHeartbeats 800000 in
theorem IsNear.exists_isExt_mass_le (near : IsNear κ h K M X η) (w : IsWindow A h a b N C σ) (le : N < K) (narrow : σ.Between (-(1 / 5)) (1 / 5) X) (nef : x.g ∈ A.nef)
    (small : Dom A ((20 * C)⁻¹ • h) x.g) (dead : rank (M.act (a • h) (a • h + x.g) x.x) ≤ η) :
    ∃ E I, IsExt E X I ∧ Kills x (𝟙 E.obj) ∧ σ.below (1 / 5) E ∧ σ.above (-(7 / 4)) I ∧ σ.mass I ≤ 145 * (C * (koszulPassCostBound r K C * η)) := by
  have one := w.one_le; have order := w.order; have η0 := (rank_nonneg _).trans dead; have nh := w.ample.nef; have := Real.pi_gt_three
  have few := near.rank_le w le nef (small.of_le nh (y := 2⁻¹) (by gcongr; linarith only [one])).2 dead
  obtain ⟨e, k⟩ : ∃ e : coh 0 ((tw 𝔸 R x.g).obj X) ≅ (coh 0 X).twist x.g, ∀ a, (cohMap (sec x.cen x.g X)).app a ≫ e.hom.app a = (coh 0 X).act a (a + x.g) x.x :=
    let ⟨e, k⟩ := exists_rows_twist X.obj x.g 0
    ⟨GrMod.isoMk (fun a => ObjectProperty.isoMk _ ((GrMod.eval 𝒜 _ a).mapIso e)) fun _ _ _ => ObjectProperty.hom_ext _ (e.hom.comm ..),
      fun a => (k a).elim fun _ k => ObjectProperty.hom_ext _ (k.1 ▸ k.2 x.cen :)⟩
  rw [← k, rank_comp_mono] at few
  obtain ⟨T, spans⟩ := (w.isRow (nef_sub nh order.2.1)).exists_span w.complete narrow.mono (kernel.ι ((At 𝔸 R (a • h)).map (sec x.cen x.g X)))
  have turns : σ.Turns σ.toSlicing _ (1 / 20) := (w.turns (by positivity) small).mono (by field_simp; rfl)
  have zero := spans (turns.above narrow.1).mono (T.i ≫ sec x.cen x.g X) (by rw [Functor.map_comp, reassoc_of% T.fac, kernel.condition])
  refine ⟨_, _, T.tri.isExt, Tests.Mods.kills_sub T.tri T.below (turns.above T.above) congr($(zero).hom), T.below, T.above,
    w.quot_le T.tri T.below narrow.1.mono T.above (fun n m => (near.irreg n (Icc_subset_Icc_right le.le m)).trans (le_mul_of_one_le_left η0 one_le_passCost)) (le_trans ?_ few)⟩
  have := rank_sylvester (kernel.ι ((At 𝔸 R (a • h)).map (sec x.cen x.g X))) ((At 𝔸 R (a • h)).map T.q)
  rw [T.kill, rank_zero, rank_of_mono] at this
  change rank ((At 𝔸 R (a • h)).map T.q) ≤ rank ((At 𝔸 R (a • h)).map (sec x.cen x.g X))
  linarith only [this, len_kernel ((At 𝔸 R (a • h)).map (sec x.cen x.g X))]

end FormsAsCovers.Summit.Generic

namespace FormsAsCovers.Summit.Strong
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Filter Topology Set
open Transport hiding along
open Robustness.Hodge (Under HasDeepSizeBound thinOf)
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Tests.Space (polar)
open FormsAsCovers.Tests.Filtration (of_mem)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {R : Type} [Ring R] [BigLength R] {E F : (Y.all.axes H).Mod R}
  {b g h h' k : Deg H} {a c m r K : ℝ} {ω : ℝ → ℝ} {𝒯 : Deg H → Set (Test H)} {U : P → ℝ} {𝒟 : Set (P → ℝ)} {ε : ℝ}
open Robustness.Hodge (gaugeOf)

theorem HasNorm.uniform (norm : HasNorm X 𝒯 U 𝒟 b a) (nb : IsConvex b.1) (r0 : 0 < r) (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) (ε0 : 0 < ε) : ∀ᶠ N : ℝ in atTop,
    ∀ {Y : X.Over} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : (Y.all.axes H).Mod R} {h m}, IsConvex (h - r • (polar H + N • b)).1 → IsConvex (h.1 - U) → 0 ≤ m →
      (∀ θ ∈ Ioc 0 1, gaugeOf h θ E ≤ ω θ * m) → IsAnnihilatedByEquations 𝒟 E → ∀ τ ∈ 𝒯 h, |τ E.obj.chi| ≤ a * size h E + ε * m := by
  obtain ⟨D, D0, D1⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop (ω 1))).exists
  have := cost_twist_constant_pos d 1
  choose! t mem small using fun (η : ℝ) (p : 0 < η) =>
    (Eventually.and (Ioc_mem_nhdsGT one_half_pos) ((lim.const_mul (1 + cost d 1)).eventually_le_const (u := η * D) (by rw [mul_zero]; positivity))).exists
  obtain ⟨ζ, le⟩ := (norm r r0 (ω := (t · * r)) (fun η p => mul_pos (mem η p).1 r0) _ (div_pos ε0 D0)).exists
  filter_upwards [le, eventually_ge_atTop 0] with N le N0 Y R _ _ _ E h m rest has m0 deep on τ admits
  have o : Holds (X := X) h (polar H + N • b) r := ⟨r0, add_mem (by exact H.2) ((X.self.all.rich H).nef.smul_mem (x := b) N0 nb), rest⟩
  have thin {θ} (i : θ ∈ Ioc (0 : ℝ) 1) : thinOf h θ E ≤ _ := (le_add_of_nonneg_right (mul_nonneg i.1.le (size_nonneg ..))).trans (deep θ i)
  refine (le (m := D * m) o has ⟨thick_iff.2 ?_, ?_, fun η p _ θ i => ?_⟩ on τ admits).trans_eq (by field_simp)
  · exact squeeze_zero' (.of_forall fun _ => thin_nonneg ..) (Eventually.mono (Ioc_mem_nhdsGT one_pos) @thin) (by simpa using lim.mul_const m)
  · grw [← D1, ← deep 1 (by simp)]; exact le_add_of_nonneg_of_le (thin_nonneg ..) (one_mul _).ge
  grw [Robustness.Hodge.thin_le_thinOf (Y := Y) o.nef (o.dom (mem η p).1.le (.of_abs o.low ((abs_of_pos i.1).trans_le i.2))) (mem η p).2,
    thin ⟨(mem η p).1, by linarith only [(mem η p).2]⟩, ← mul_assoc, small η p, mul_assoc]

variable (Y H) in
abbrev thicks : Robustness.Ranks.Kind (Y.all.deg H) := ⟨injective Y H, ∅, ∅⟩

variable (X) in
set_option maxHeartbeats 1000000 in
theorem exists_rest [NeZero d] : ∃ C : ℝ, ∃ K > (0 : ℕ), ∀ {H : (convex P).Convex} {𝒯 U} {b z : Deg H} {a r ω ε}, HasNorm X 𝒯 U ∅ b a → HasNorm X 𝒯 0 {z.1} b 0 → 0 ≤ a → IsConvex b.1 →
    IsConvex z.1 → 0 ≤ z.1 → (0 : ℝ) < r → Tendsto ω (𝓝[>] 0) (𝓝 0) → 0 < ε → ∀ᶠ N : ℝ in atTop,
    ∀ {Y : X.Over} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : (Y.all.axes H).Mod R} {M h m η}, IsConvex (h - r • (polar H + N • b)).1 → IsConvex (h.1 - U) → IsConvex (h - K • z).1 →
      0 ≤ m → (∀ θ ∈ Ioc 0 1, gaugeOf h θ E ≤ ω θ * m) → Generic.IsNear (thicks Y H) h K M E η → rank (M.act ((d + 1) • h) ((d + 1) • h + z) (Y.all.of z 1)) ≤ η →
        ∀ τ ∈ 𝒯 h, |τ E.obj.chi| ≤ a * C * η + ε * m := by
  obtain ⟨β, L, C, one, win⟩ := Generic.exists_windows d d.lt_succ_self
  obtain ⟨K, lt, big⟩ := ((eventually_gt_atTop L).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (20 * C))).exists
  have := cost_twist_constant_pos d K; have K0 : 0 < K := by omega
  refine ⟨2 * C ^ 2 + C * (145 * (C * (Generic.koszulPassCostBound d K C * (1 + 4 * cost d K * C ^ 2)))), K, K0, fun {H 𝒯 U b z a r ω ε} norm zero a0 nb nz pos r0 lim ε0 => ?_⟩
  replace lim : Tendsto (fun θ => 4 * C * ((4 * C) ^ 2 * ω θ)) (𝓝[>] 0) (𝓝 0) := by simpa using (lim.const_mul ((4 * C) ^ 2)).const_mul (4 * C)
  filter_upwards [norm.uniform nb r0 lim (div_pos ε0 four_pos), zero.uniform nb r0 lim (div_pos ε0 four_pos), eventually_ge_atTop 0]
    with N norm zero N0 Y R _ _ _ E M h m η rest has small m0 deep near dead τ admits
  have am : IsAmple (Y.all.rich H) h := ⟨r, r0, Holds.round (X := X) ⟨r0, add_mem (by exact H.2) ((X.self.all.rich H).nef.smul_mem (x := b) N0 nb), rest⟩ N0 nb⟩
  obtain ⟨σ, w⟩ := win ⟨⟨Y.all.rich H, ⟨R⟩⟩, Frame.moves Y H, h, am, thicks Y H⟩
  obtain ⟨F, A, B, near, narrow, add, light, all⟩ := near.narrow w ⟨fun _ => False.elim, fun _ => False.elim⟩ lt.le
  obtain ⟨G, I, t, kills, lo, hi, mass⟩ := near.exists_isExt_mass_le (x := (Y.all.cox H).form z) w lt narrow nz
    (.of_le (x := (K : ℝ)⁻¹) am.nef (.of_nef nz (mem_of_eq_of_mem (show _ - z = _ by match_scalars <;> field_simp)
      ((Y.all.rich H).nef.smul_mem (x := h - K • z) (show 0 ≤ (K : ℝ)⁻¹ by positivity) small))) (by gcongr))
    (le_of_eq_of_le (congrArg (rank <| M.act _ _ ·) (ite_eq_left pos)) (dead.trans (le_mul_of_one_le_left ((rank_nonneg _).trans dead) (le_add_of_nonneg_right (by positivity)))))
  have two := w.under_cut (κ := thicks Y H) t lo.mono hi (all F (.head _)).2
  have bound {V : (Y.all.axes H).Mod R} (l : ∀ θ ∈ Icc 0 1, gaugeOf h θ V ≤ 4 * C * ((4 * C) ^ 2 * gaugeOf h θ E)) (θ) (i : θ ∈ Ioc 0 1) : gaugeOf h θ V ≤ 4 * C * ((4 * C) ^ 2 * ω θ) * m := by
    grw [l θ (Ioc_subset_Icc_self i), deep θ i]; linarith only
  have side (V) (l) := norm rest has m0 (bound (V := V) l) (by simp [IsAnnihilatedByEquations]) τ admits
  have ends {V} (i : V ∈ [F, A, B]) := side V fun θ m => ((all V i).2 θ m).trans (le_mul_of_one_le_left (mul_nonneg (sq_nonneg _) (Robustness.Ranks.Kind.gauge_nonneg m.1)) (by linarith only [one]))
  have sum : TriAdditive fun E : (Y.all.axes H).Mod R => τ E.obj.chi := fun _ _ _ e => (congrArg τ (funext fun a => chi_additive _ _ a e)).trans (map_add τ ..)
  grw [add (t := (τ ·.obj.chi)) fun _ _ _ e _ _ _ => sum e, show τ F.obj.chi = _ from sum t, abs_add_le, abs_add_le, abs_add_le, ends (.tail _ (.head _)), ends (.tail _ (.tail _ (.head _))),
    side I two.2, zero rest (by rw [sub_zero]; exact am.nef) m0 (bound two.1) (forall_eq.2 ⟨z, rfl, kills⟩) τ admits, w.le_mass I, mass]
  linarith only [mul_le_mul_of_nonneg_left light a0]

end FormsAsCovers.Summit.Strong
