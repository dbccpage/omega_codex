import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.BaseDivisorRoot
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.DivisorsOverInfinity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.BaseAtlas

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open Filter Topology Summit.Main RamanujanBound
open Grand.Limit (Divisors majorant)
open GaussianFoundations.Laurent (Op)
open Fibres (sharp polars)
open Yoneda (marked)

local notation "Cvx" => Grand.Limit.IsConvex

variable {G : Given} (C : Choices G)

theorem sharp_nonempty : (sharp C.pr).Nonempty := by
  by_contra! no
  obtain ⟨v, pos, lim⟩ := (C.T.isShtukas C.atlases.one).exists_volume C.hodge.Θ
  have : Graph.cl (fun p => (C.T.place p).1.chain.z) = 0 := Graph.Meets.cl_unit <| Set.mem_of_eq_of_mem (funext fun p => by
    have : ¬-(C.pr p).chain.anomaly 2 ≤ 0 := fun l => Set.eq_empty_iff_forall_notMem.1 no p ((congrArg (· / _) (max_eq_right l)).trans (zero_div _))
    exact (congrArg (· / _) (max_eq_left (not_le.1 this).le)).trans (div_eq_inv_mul ..))
      (Submodule.smul_mem _ (Real.log 2)⁻¹ (neg_mem (C.family.chains.unit (Grand.Chain.shrink 2 (Grand.Chain.origin _)))))
  exact pos.ne (tendsto_nhds_unique tendsto_const_nhds (lim.congr fun _ => by simp [Robustness.Polytopes.volOn, Robustness.Polytopes.point, this]))

set_option maxHeartbeats 1600000 in
theorem fading_top (i) : (sharp fun p => C.pr (C.place i p)).Nonempty ∧ Generic.HasNarrowDenominators C.top (C.fast ∘ C.place i) (sharp fun p => C.pr (C.place i p)) := by
  have up {P : Type} [Divisors P] {d} {X : Summit.Model P d} {z Ω} (k : Set.Nonempty Ω ∧ Generic.HasNarrowDenominators X z Ω) :
    (Prod.fst ⁻¹' Ω : Set (P × ℝ)).Nonempty ∧ Generic.HasNarrowDenominators X.line (z ∘ Prod.fst) (Prod.fst ⁻¹' Ω) := ⟨k.1.elim fun p m => ⟨(p, 0), m⟩, k.2.line k.1⟩
  obtain ⟨u, unit, eq, -⟩ := Summit.Near.Top.exists_legs C C.fast (by simp)
  have first := C.target.square.fading (X := C.square) (Ω := Twin.π i ⁻¹' sharp C.pr) (fun _ => rfl) (Summit.Near.isBig_majorant _) (Twin.unit unit i)
    fun p l => (Infinity.Pole.legs_det (C.pr (Twin.π i p))).1.symm.trans ((congrFun eq (Twin.π i p)).symm.trans (max_eq_right l))
  have last {P : Type} [Divisors P] {d} {X : Summit.Model P d} {z Ω} (k : Generic.HasNarrowDenominators X z Ω) : Generic.HasNarrowDenominators X.finalBaseChange.model z Ω := fun F div zero δ pos =>
    (k F div zero δ pos).imp fun _ e => e.pull (Model.Over.toModel X.finalBaseChange)
  have all := (up (up (up (up (up (up ⟨(sharp_nonempty C).elim fun p m => ⟨Twin.diag _ p, m⟩, first⟩)))))).imp_right last
  rw [← eq]; exact all

theorem seesOnly_top (i) (Y : C.top.Over) {H : (convex C.Top).Convex} {u : Deg H} (large : ∃ δ > (0 : ℝ), δ • majorant ≤ H.1) (cv : Cvx u.1) (le : C.fast ∘ C.place 0 ≤ u.1) :
    Generic.SeesOnly Y u (sharp fun p => C.pr (C.place i p)) := by
  obtain ⟨⟨δ, pos, large⟩, v, -, eq, same⟩ := And.intro large (Summit.Near.Top.exists_legs C C.fast (by simp))
  refine (fading_top C i).2.seesOnly Y pos large (le_trans (fun q => ?_) le) (fun q => (Grand.Chain.z_nonneg _).trans (le q)) cv
  match i with
  | 0 => rfl
  | 1 => rw [← eq]; exact (congrArg (max · 0) (congrFun same _)).ge

variable {C} in
theorem sinks_place {u} (k : Sinks C u) (i) : u ∘ C.place i = u ∘ C.place 0 := funext fun q => eq_of_forall_dist_le fun _ pos => by
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt pos (Graph.weak (C.place i q) + Graph.weak (C.place 0 q))
  obtain ⟨Δ, -, near⟩ := k.limit ε ε0
  have same : (C.T.ballBase C.target.square.full).val (C.place i q) = (C.T.ballBase C.target.square.full).val (C.place 0 q) := AddMonoidHom.ext fun ψ =>
    let ⟨φ, χ, e⟩ := C.T.exists_lowExp C.target.square.full ψ
    (e _).trans (.trans (congrArg₂ (fun (c : Grand.Chain _) y => c.val φ + Period.Over.extra y χ) (C.T.det_twin _ i 0) (C.T.extra_twin _ i 0)) (e _).symm)
  exact (dist_triangle_right ..).trans ((add_le_add (same ▸ near (C.place i q)) (near (C.place 0 q))).trans (by linarith only [small]))

theorem convex_half (j) (t : ℝ) : Cvx fun p => t * C.T.val p (C.target.square.full.hom.exp (C.holds.half j)) :=
  .of_unit (Submodule.smul_mem _ t ((C.T.counted.mem_units _).2 ⟨_, rfl⟩))

variable (G) in
set_option maxHeartbeats 1600000 in
theorem eventually_low : ∀ᶠ C : Choices G in choices G, Below C.total (C.fast + C.slow) (C.T.ballBase C.target.square.full).size := by
  suffices ∀ᶠ C : Choices G in choices G, Below C.total (fun p => ∑ j, max (C.T.val p (C.target.square.full.hom.exp (C.holds.half j))) 0) (C.T.ballBase C.target.square.full).size from
    this.mono fun C => .trans ⟨1, (Model.Effective.of_convex ((convex_half C 0 (-1)).add (convex_half C 1 (-1)))).mono fun p => by
      have x := mul_le_of_le_one_left (add_nonneg (C.pr p).det.z_nonneg (C.pr p).det.mirror.z_nonneg) (Real.log_two_lt_d9.le.trans (by norm_num))
      have y := congr($(Total.half_eq C.target.square.full 0 p) + $(Total.half_eq C.target.square.full 1 p))
      rw [one_smul, Pi.sub_apply, Fin.sum_univ_two]; dsimp [Choices.fast, Choices.slow] at x y ⊢; linarith only [x, y]⟩
  refine eventually_choices.2 fun X => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ _ => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ _ _ => ?_
  let B := X.T.ballBase X.target.square.full
  classical
  obtain ⟨A, mem⟩ := Eventually.exists (f := B.counted.aligned) (p := fun A => ∀ j, X.holds.half j ∈ (A.piece 0).V)
    ⟨fun _ => Finset.univ.image X.holds.half, .of_forall fun _ h j => h 0 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
  obtain ⟨r, eff⟩ := Yoneda.Sites.exists_effective (X := A.model) (Yoneda.isConvex_poles (marked (W := B.counted) X.holds) mem (v := 1) zero_le_one)
    (Yoneda.vol_poles (marked (W := B.counted) X.holds) mem (Yoneda.vol_box X.target.square.full)) Divisors.majorant_mem fun p => (Grand.Limit.majorant_pos p).le
  refine (B.eventually_hom A).mono fun _ ⟨f, _⟩ => .of_forall fun _ _ _ => ⟨r, ?_⟩
  refine (eff.pull f).mono (le_of_eq (.trans (congrArg B.pull (funext fun p => ?_)) (B.pull_eq fun p z => ?_)))
  · simp only [Pi.sub_apply, Pi.smul_apply, Yoneda.poles, Prod.fst_one, Prod.snd_one, one_mul, Fin.sum_univ_two]; rfl
  change r • ∑ j, max (B.val p _) 0 - B.size p = 0
  simp [B.val_zero z, z]

variable {C} in
set_option maxHeartbeats 1600000 in
theorem below_floor {A : C.base.counted.Atlas} {f : A.model.Lower C.top (C.base.pull · ∘ C.place 0)} {H 𝔽} [Summit.Closed.IsCover 𝔽] {B : Term.Footing C.toScene A 𝔽} {times} {Y : C.top.Over}
    {i home} {Φ : Term.Floor (Y := Y.flat) (i := i) H f home 𝔽} (flows : B.Flows times Φ) : Below C.top (Φ.baseComparison₃.deg 1) ((C.fast + C.slow) ∘ C.place 0) := by
  obtain ⟨ρ, pos, U, Λ, dom, E, line, rfl, -⟩ := flows
  change Below _ (C.base.pull (Yoneda.poles ((marked (W := C.base.counted) (C.holds.restrict B.le B.𝓣)).flow ρ) 1) ∘ C.place 0) _
  obtain ⟨r, large⟩ := (eventually_all.2 fun j => (tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos (Rat.cast_pos.2 (pos j)) (Real.log_pos one_lt_two))).eventually_ge_atTop 1).exists
  refine ⟨r, (Model.Effective.of_convex ((Summit.Near.Top.lifting C 0).hom.some.isPull.convex ((convex_half C 0 (r * ρ 0)).add (convex_half C 1 (r * ρ 1))))).mono fun q => ?_⟩
  have eq : C.base.pull (Yoneda.poles (marked (W := C.base.counted) (C.holds.restrict B.le B.𝓣)) (ρ 0, ρ 1)) (C.place 0 q) = _ := Total.pull_poles C.target.square.full (ρ 0, ρ 1) _
  rw [Term.poles_flow _ (pos · |>.le), Prod.fst_one, Prod.snd_one, one_mul, one_mul, ← Nat.cast_smul_eq_nsmul ℝ]
  simp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply, eq, Total.half_eq]
  have x := mul_le_mul_of_nonneg_right (large 0) (C.pr (C.place 0 q)).det.z_nonneg; have y := mul_le_mul_of_nonneg_right (large 1) (C.pr (C.place 0 q)).det.mirror.z_nonneg
  dsimp [Choices.fast, Choices.slow] at x y ⊢; linarith only [x, y]

variable {C} in
theorem IsMajor.le_of {m u} (k : IsMajor C m) (base : Summit.Exact.IsBase C.o (C.pr · |>.det) 0 u) : ∃ t, ∀ p, |u p| ≤ t * m p := by
  obtain ⟨⟨t, t0, gauge⟩, M, le⟩ := And.intro (k.moved 1) base.le
  exact ⟨M * t, fun p => by simpa [mul_assoc] using le p _ (mul_nonneg t0 (k.nonneg p)) fun f => by simpa using gauge f p⟩

end FormsAsCovers.Summit.Prime.Strong
