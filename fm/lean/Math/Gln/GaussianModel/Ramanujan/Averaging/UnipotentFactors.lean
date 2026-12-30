import Gln.GaussianModel.Ramanujan.Averaging.ClassOperations
import Gln.GaussianModel.Ramanujan.Lifting.FrobeniusRootWeight
import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.Defs

noncomputable section

namespace RamanujanBound.Average
open CategoryTheory Variety Filter Topology Lift Finsupp MeasureTheory

variable {k : Type} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p] {P : Variety k} [P.Projective] {Γ Ω : Type} [Group Γ] [MeasurableSpace Ω]
  [MulAction Γ Ω] {𝒞 : Colours Ω} [𝒞.Invariant Γ] {π : P.Covering Γ} {w w' : P.Mod → ℝ} {x z : P.Point} {V : P.Mod} {N : ℕ → P.Mod}

open Limits in
theorem rank_lift_le {C : Type*} [Category C] [Abelian C] [HasFiniteBiproducts C] [SemiLength C] {ι : Type} [Fintype ι] {A : C} {B : ι → C}
    (f : ∀ i, A ⟶ B i) : rank (biproduct.lift f) ≤ ∑ i, rank (f i) :=
  biproduct.lift_eq (g := f) ▸ (rank_sum_le ..).trans (Finset.sum_le_sum fun _ _ => rank_comp_le_left ..)

theorem isRoots_dual (F : P.Frames p π.I) : IsRoots p π.Z fun n => (F.dual n).G where
  finite n := (F.dual n).finite
  flat n x m := let ⟨i, z⟩ := (F.level n 0).covers x m
    FlatOn.of_retract (S := {x}) flatOn_of_flat (.pi fun α => (F.dual n).ev (i, α)) (Fintype.linearCombination _ fun α => (F.dual n).co (i, α))
      (fun _ e => e ▸ z) ((F.dual n).sum i) x rfl
  rank n x m := let ⟨i, z⟩ := (F.level n 0).covers x m; (((F.dual n).frame i).freeRank z).trans (by simp)

theorem tendsto_limit {K : Type} [Field K] {D : LenCat K} {E : P.Sheaf D} (c : E.Colouring π 𝒞) (F : P.Frames p π.I) (hx : x ∈ π.Z) (o : V.Over x) (A : 𝒞) :
    Tendsto (fun n => c.cls x (V.tensor (F.dual n).G) A / ((p : ℝ) ^ n) ^ P.dim) (hyperfilter ℕ) (𝓝 (F.limit c.cls x V A)) := by
  have := c.regular
  have := hp.out.pos
  have := Abelian.hasFiniteBiproducts (C := D)
  let W := Covering.onClosure hx o
  obtain ⟨r, S, -, good⟩ := exists_system_large (F.eventually_good E W) 0
  choose d hd using c.bounded W
  obtain ⟨b, hb⟩ := (Set.finite_range fun j : Fin r => d (0 + (j.1 + 1) • S.deg + F.a)).bddAbove
  refine tendsto_nhds_limUnder (((isCompact_closedBall (0 : ℝ) (2 ^ r * (Fintype.card F.ι * |b|) * 𝒞.mass A)).ultrafilter_le_nhds' ((hyperfilter ℕ).map _)
    (mem_map.2 (Eventually.of_forall fun n => ?_))).imp fun _ => And.right)
  have := (F.dual n).finite
  have le := c.abs_euler_le (V := (F.dual n).times W) A (a := 0) S (d := ((p : ℝ) ^ n) ^ P.dim * (Fintype.card F.ι * |b|)) (by positivity) fun j l =>
    ⟨good _ j.succ_ne_zero n, c.density_le_of_euler (good _ j.succ_ne_zero n) fun A => by
      rw [c.euler_of_good A (good _ j.succ_ne_zero n), (F.dual n).rank_colour]
      refine (rank_lift_le _).trans ((Finset.sum_le_card_nsmul _ _ (|b| * 𝒞.mass A) fun _ _ => (rank_comp_le_right ..).trans ((hd _ A).trans ?_)).trans_eq ?_)
      · exact mul_le_mul_of_nonneg_right ((hb ⟨⟨j, by simpa using l⟩, by rw [(F.zero n).1]⟩).trans (le_abs_self b)) (𝒞.mass_nonneg A)
      · simp; ring⟩
  rw [mem_closedBall_zero_iff, norm_div, div_le_iff₀ (norm_pos_iff.2 (by positivity)), c.cls_eq hx (over_tensor o _)]
  exact le.trans_eq (by simp; ring)

theorem exists_tends {K : Type} [Field K] {D : LenCat K} {E : P.Sheaf D} (c : E.Colouring π 𝒞) (F : P.Frames p π.I)
    (e : ∀ x ∈ π.Z, ∀ V : P.Mod, V.Over x → c.cls x V ⊤ = w V) : ∃ w', Tends p π.Z (fun n => (F.dual n).G) w w' :=
  have := (isRoots_dual F).finite
  ⟨fun V => limUnder (hyperfilter ℕ) fun n => (((p : ℝ) ^ n) ^ P.dim)⁻¹ * w (V.tensor (F.dual n).G), fun x m _ o =>
    tendsto_nhds_limUnder ⟨_, (tendsto_limit c F m o ⊤).congr fun _ => by rw [e x m _ (over_tensor o _), div_eq_inv_mul]⟩⟩

variable [π.Smooth] (hz : z ∈ π.Z)

section
variable {M : Type} [AddCommGroup M] [Module ℂ M] {ρ : Representation ℂ Γ M}

variable (π ρ w z) in
def dot : π.Test ρ →ₗ[ℂ] M := Test.lift fun x V m => linearCombination ℝ (ρ · m) (cross π w z x V)

include hz

theorem dot_symbol (h : IsWeight π.Z w) (hx : x ∈ π.Z) (o : V.Over x) (m : M) :
    dot π w z ρ (π.symbol ρ x V m) = linearCombination ℝ (ρ · m) (cross π w z x V) :=
  Test.lift_symbol' (fun _ => ⟨fun d _ n => by rw [h.cross_null hz d.1 n, map_zero], fun _ _ d o i e s => by rw [h.cross_exact hz d.1 o ⟨i, e, s⟩, map_add],
    fun d l o => by simp [← h.cross_spec hz d.1 o l, ← d.2 _ l]⟩) (fun _ _ _ _ => ⟨by simp [linearCombination_apply],
      fun c _ => by simp [linearCombination_apply, Finsupp.smul_sum, smul_comm c]⟩) hx o m

theorem dot_euler : dot π (·.euler 0) z ρ = π.against ρ z := Test.gen_ext fun x hx m => by
  let f := π.hom (P.cutMap z.ideal)
  have dom := Covering.mem_dom_spread (ρ := ρ) hx m
  have sub : f.pt ⁻¹' .Ici x ⊆ _ := fun y l => f.preimage_dom (Covering.isUpperSet_dom l dom)
  have add := (Covering.isAdditive_of _ ρ _).mono sub
  have generic : (P.cut z.ideal).generic ∈ (π.comap (P.cutMap z.ideal)).Z := f.mem_Z.2 (Covering.mem_Z_of_le hz (le_pt_cut _))
  refine (dot_symbol hz (isWeight_euler upper) hx x.over m).trans <| ((isWeight_euler upper).cross_eq hz hx x.over le_rfl _
    (add.map ((π.comap _).degreeOn ρ (P.cut z.ideal).generic)) fun u l W o => ?_).trans ?_
  · rw [Covering.of_eq_symbol (sub l) o, Covering.Compatible.degree_symbol (fun a b _ l m => by
      rw [← Module.End.mul_apply, ← map_mul, Covering.move_mul _ generic (generic_le a) l]) (sub l).1 o,
      ← (tight_cut P z.ideal W).same_push.euler 0, Int.cast_smul_eq_zsmul, map_mul]
    exact congrArg (fun y => _ • ρ (π.move y _) _) (pt_generic_cut z)
  · rw [Covering.gen_eq_of hx, Covering.against, LinearMap.comp_apply, f.pull_of (x.over.on_dom dom)]
    exact (map_altSum _ ((finOn_tor hx _ x.over).zero add)).symm

theorem remove_factor (h : IsWeight π.Z w) (r : IsRoots p π.Z N) (t : Tends p π.Z N w w') (ℓ : M →ₗ[ℂ] ℂ) {B : P.Params}
    (H : ∀ ζ, B.theta ζ = 0 → ℓ (dot π w' z ρ ζ) = 0) (ζ) (e : B.theta ζ = 0) : ℓ (dot π w z ρ ζ) = 0 := by
  have := r.finite
  have lim (ζ) : Tendsto (fun n => (((p : ℝ) ^ n) ^ P.dim)⁻¹ • ℓ (dot π w z ρ (Test.times (N n) ζ))) (hyperfilter ℕ) (𝓝 (ℓ (dot π w' z ρ ζ))) := by
    induction ζ using Test.symbol_induction with
    | zero => simp
    | add _ _ a b => simpa only [map_add, smul_add] using a.add b
    | symbol x hx V o m =>
      have h' := t.isWeight r upper h
      rw [dot_symbol hz h' hx o]
      refine (h'.tendsto_cross hz hx (fun n => h.tensor upper (r.flat n)) t o (ℓ.restrictScalars ℝ ∘ₗ linearCombination ℝ (ρ · m))).congr fun n => ?_
      rw [← Covering.of_spread hx o, Test.times_of .of_finite (r.flat n) (o.on_dom (Covering.mem_dom_spread hx m)),
        Covering.of_spread hx (over_tensor o _), dot_symbol hz h hx (over_tensor o _), h.cross_tensor hz hx o (r.flat n)]; rfl
  obtain ⟨j, m⟩ : ∃ j, ζ ∈ π.below ρ j := ⟨_, (Covering.below_eq_top P.dim.lt_add_one).ge trivial⟩
  induction j generalizing ζ with
  | zero => simp_all
  | succ j ih =>
    refine (tendsto_nhds_unique (tendsto_const_nhds.congr fun n => ?_) (lim ζ)).trans (H ζ e)
    have comm : Commute (Test.times (N n)) (B.theta : Module.End ℂ (π.Test ρ)) :=
      .list_prod_right _ _ (List.forall_mem_map.2 fun _ _ => LinearMap.ext (Test.times_chern .of_finite (r.flat n) _))
    have := ih _ (by rw [map_sub, ← Module.End.mul_apply, ← comm.eq]; simp [e]) (Test.times_sub_mem (r.flat n) (r.rank n) m)
    rw [map_sub, map_sub, sub_eq_zero] at this
    simp [this, hp.out.ne_zero]

end

omit hz

def indicators (A : ℕ → 𝒞) : 𝒞.seqs :=
  ⟨fun n => (A n : Set Ω).indicator fun _ => 1, fun _ => (Colours.IsStep.indicator ..).regulated, 1, fun _ _ => (norm_indicator_le_norm_self ..).trans norm_one.le⟩

theorem indicators_mul (A : ℕ → 𝒞) (f : 𝒞.seqs) (n) : (indicators A * f).1 n = (A n : Set Ω).indicator (f.1 n) :=
  funext fun ω => (Set.indicator_mul_left ..).symm.trans (by simp)

theorem integ_inf (A : ℕ → 𝒞) : Colours.IsBoundedChargeSeq (fun n B => 𝒞.mass (A n ⊓ B)) ∧
    ∀ f, Colours.integ (fun n B => 𝒞.mass (A n ⊓ B)) f = 𝒞.mean (𝒞.toCoeff (indicators A) * f) := by
  have h : Colours.IsBoundedChargeSeq fun n B => 𝒞.mass (A n ⊓ B) := ⟨fun _ _ _ d => by rw [inf_sup_left, 𝒞.mass_sup (d.mono inf_le_right inf_le_right)],
    _, fun _ _ => (abs_of_nonneg (𝒞.mass_nonneg _)).trans_le (𝒞.mass_mono le_top)⟩
  refine ⟨h, fun f => ?_⟩
  obtain ⟨f, s, rfl⟩ := Colours.exists_steps f
  have s' (n) : 𝒞.IsStep ((indicators A * f).1 n) := (Colours.IsStep.indicator (A n) 1).comp₂ (s n) (· * ·)
  rw [← map_mul, ← Colours.integ_mass]
  refine tendsto_nhds_unique ((h.tendsto f s).congr fun n => ?_) (Colours.isCharges_mass.tendsto _ s')
  rw [(s n).stepSum_eq, (s' n).stepSum_eq]
  refine finsum_congr fun c => mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun ne => congrArg _ (congrArg _ (Subtype.ext (Set.ext fun ω => ?_))))
  change ω ∈ (A n : Set Ω) ∧ f.1 n ω = c ↔ (indicators A * f).1 n ω = c
  rw [indicators_mul]; by_cases m : ω ∈ (A n : Set Ω) <;> simp [m, Ne.symm ne]

theorem integ_overlap (A : ℕ → 𝒞) (c : Γ →₀ ℝ) (f) : Colours.IsBoundedChargeSeq (fun n B => overlap B c (A n)) ∧
    Colours.integ (fun n B => overlap B c (A n)) f = 𝒞.mean (𝒞.toCoeff (indicators A) * linearCombination ℝ (𝒞.rep Γ · f) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simpa using ⟨Colours.IsBoundedChargeSeq.zero, LinearMap.congr_fun Colours.integ_zero f⟩
  | add c d a b => simp only [map_add, mul_add, ← a.2, ← b.2]; exact ⟨a.1.add b.1, LinearMap.congr_fun (a.1.integ_add b.1) f⟩
  | single γ r =>
    obtain ⟨h, e⟩ := integ_inf A
    have h' : Colours.IsBoundedChargeSeq fun n B => 𝒞.mass (A n ⊓ γ • B) :=
      ⟨fun n _ _ d => by rw [𝒞.smul_sup]; exact h.sup n ((𝒞.disjoint_smul γ).2 d), h.bounded.imp fun _ b _ _ => b _ _⟩
    simp only [overlap, linearCombination_single]
    refine ⟨h'.smul r, (LinearMap.congr_fun (h'.integ_smul r) f).trans ?_⟩
    rw [LinearMap.smul_apply, ← h.integ_rep h' fun _ _ => rfl, e, ← map_smul, ← mul_smul_comm]; rfl

theorem negligible {f : 𝒞.Coeff} (h : ∀ A, 𝒞.mean (𝒞.toCoeff (indicators A) * f) = 0) (g) : 𝒞.mean (f * g) = 0 := by
  obtain ⟨f, s, rfl⟩ := Colours.exists_steps f
  obtain ⟨g, rfl⟩ := 𝒞.toCoeff_surjective g
  obtain ⟨c, b⟩ := g.2.2
  let u : Fin 4 → ℂ := ![1, -1, .I, -.I]
  have int (i n) : Integrable (fun ω => max (u i * f.1 n ω).re 0) 𝒞.μ := ((f.2.1 n).integrable.const_mul _).re.pos_part
  have t (i) : Tendsto (fun n => ∫ ω, max (u i * f.1 n ω).re 0 ∂𝒞.μ) (hyperfilter ℕ) (𝓝 0) := by
    let A (n) := (s n).colour {v | 0 < (u i * v).re}
    have := (Complex.continuous_re.tendsto _).comp ((Colours.tendsto_mean (indicators A * f)).const_mul (u i))
    rw [map_mul, h, mul_zero] at this
    refine this.congr fun n => ?_
    rw [Function.comp_apply, ← integral_const_mul]
    refine (integral_re (((indicators A * f).2.1 n).integrable.const_mul _)).symm.trans (congrArg _ (funext fun ω => ?_))
    rw [indicators_mul]
    obtain l | l := lt_or_ge 0 (u i * f.1 n ω).re
    · rw [Set.indicator_of_mem (show ω ∈ (A n : Set Ω) from l), max_eq_left l.le]; rfl
    · rw [Set.indicator_of_notMem (show ω ∉ (A n : Set Ω) from l.not_gt), max_eq_right l]; simp
  refine tendsto_nhds_unique (Colours.tendsto_mean (f * g)) (squeeze_zero_norm (fun n => ?_)
    (by simpa only [Finset.sum_const_zero, zero_mul] using (tendsto_finsetSum .univ fun i _ => t i).mul_const c))
  rw [← integral_finsetSum _ fun i _ => int i n, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((integrable_finsetSum _ fun i _ => int i n).mul_const c) (.of_forall fun ω =>
    norm_mul_le_of_le ((Complex.norm_le_abs_re_add_abs_im _).trans ?_) (b n ω))
  generalize f.1 n ω = v
  simp [Fin.sum_univ_four, u, add_assoc, add_comm (max (-v.im) 0)]

include hz

theorem isClasses_cross (h : IsWeight π.Z w) {φ : ℕ → (𝒞 → ℝ) →ₗ[ℝ] ℝ} (s : ∀ n, IsSmall (φ n)) :
    π.IsClasses fun n x V A => φ n (overlap A (cross π w z x V)) :=
  ⟨fun _ => h.isClass hz _, fun _ _ => ⟨_, fun n A => ((s n).overlap_le _ A).trans
    (mul_le_mul_of_nonneg_left (𝒞.mass_mono le_top) (Finset.sum_nonneg fun _ _ => abs_nonneg _))⟩⟩

theorem eval_cross (h : IsWeight π.Z w) (A : ℕ → 𝒞) (ζ) :
    π.eval (fun n x V B => overlap B (cross π w z x V) (A n)) ζ = 𝒞.mean (𝒞.toCoeff (indicators A) * dot π w z _ ζ) := by
  induction ζ using Test.symbol_induction with
  | zero => simp
  | add _ _ a b => simp only [map_add, mul_add, a, b]
  | symbol x hx V o m =>
    rw [dot_symbol hz h hx o]
    exact ((isClasses_cross hz h (φ := fun n => .proj (A n)) fun _ _ _ _ b => b _).eval_symbol hx o m).trans (integ_overlap ..).2

end RamanujanBound.Average
