import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.FreeModuleOnSurface

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Finset Submodule Products Products.Rough Filter Topology

variable {ι : Type} {u v : ι → ℝ × ℝ × ℝ} {U V : ℝ × ℝ × ℝ} {e r ρ φ : ℝ}

variable (ι) in
structure Scales where
  l : Filter ι
  (m p : ι → ℝ)
  pos (i : ι) : 0 < m i ∧ 0 < p i
  top : Tendsto m l atTop ∧ Tendsto p l atTop

abbrev degree (e : ℝ) (U : ℝ × ℝ × ℝ) : ℝ := U.2.2 + e * U.1

namespace Scales
variable (σ : Scales ι)

def unit (i : ι) : ℝ := σ.p i * σ.m i

theorem unit_pos (i) : 0 < σ.unit i := mul_pos (σ.pos i).2 (σ.pos i).1

structure Lim (u : ι → ℝ × ℝ × ℝ) (U : ℝ × ℝ × ℝ) : Prop where
  wall : Tendsto (fun i => (u i).1 / σ.m i) σ.l (𝓝 U.1)
  fast : Tendsto (fun i => (u i).2.1 / σ.p i) σ.l (𝓝 U.2.1)
  slow : Tendsto (fun i => (u i).2.2 / σ.m i) σ.l (𝓝 U.2.2)

theorem lim_const (U : ℝ × ℝ × ℝ) : σ.Lim (fun i => (U.1 * σ.m i, U.2.1 * σ.p i, U.2.2 * σ.m i)) U := by
  constructor <;> simpa [(σ.pos _).1.ne', (σ.pos _).2.ne'] using tendsto_const_nhds

theorem exists_whole {x y : ℝ} (p : 0 < y) (q : 0 < x) : ∃ v : ι → ℕ × ℕ, (∀ i, 0 < (v i).1 ∧ 0 < (v i).2) ∧ σ.Lim (fun i => (0, (v i).1, (v i).2)) (0, y, x) ∧
    ∀ ⦃f r⦄, Rate f r → Tendsto (fun i => f (0, (v i).1, (v i).2) / σ.unit i) σ.l (𝓝 (r * (y * x))) := by
  have a := (tendsto_nat_ceil_mul_div_atTop p.le).comp σ.top.2
  have b := (tendsto_nat_ceil_mul_div_atTop q.le).comp σ.top.1
  have pos (i) := And.intro (Nat.ceil_pos.2 (mul_pos p (σ.pos i).2)) (Nat.ceil_pos.2 (mul_pos q (σ.pos i).1))
  refine ⟨fun i => (⌈y * σ.p i⌉₊, ⌈x * σ.m i⌉₊), pos, ⟨by simpa using tendsto_const_nhds, a, b⟩, fun f r h => ((h.comp ((tendsto_nat_ceil_atTop.comp
    (σ.top.2.const_mul_atTop p)).prodMk (tendsto_nat_ceil_atTop.comp (σ.top.1.const_mul_atTop q)) |>.mono_right prod_atTop_atTop_eq.le)).mul (a.mul b)).congr fun i => ?_⟩
  obtain ⟨_, _⟩ := pos i
  dsimp [unit]; field_simp

variable {σ}

theorem Lim.add (a : σ.Lim u U) (b : σ.Lim v V) : σ.Lim (u + v) (U + V) :=
  ⟨(a.1.add b.1).congr fun _ => (add_div ..).symm, (a.2.add b.2).congr fun _ => (add_div ..).symm, (a.3.add b.3).congr fun _ => (add_div ..).symm⟩

theorem Lim.sub (a : σ.Lim u U) (b : σ.Lim v V) : σ.Lim (u - v) (U - V) :=
  ⟨(a.1.sub b.1).congr fun _ => (sub_div ..).symm, (a.2.sub b.2).congr fun _ => (sub_div ..).symm, (a.3.sub b.3).congr fun _ => (sub_div ..).symm⟩

theorem Lim.mul (a : σ.Lim u U) (V) : σ.Lim (V * u ·) (V * U) :=
  ⟨(a.1.const_mul _).congr fun _ => mul_div .., (a.2.const_mul _).congr fun _ => mul_div .., (a.3.const_mul _).congr fun _ => mul_div ..⟩

theorem Lim.fast_pos (a : σ.Lim u U) (p : 0 < U.2.1) : ∀ᶠ i in σ.l, 0 < (u i).2.1 := (a.2.eventually_const_lt p).mono fun i => (div_pos_iff_of_pos_right (σ.pos i).2).1

theorem le {f : ι → ℝ} (t : Tendsto (fun i => f i / σ.unit i) σ.l (𝓝 ρ)) (l : ρ < r) : ∀ᶠ i in σ.l, f i ≤ r * σ.unit i :=
  (t.eventually_le_const l).mono fun i => (div_le_iff₀ (σ.unit_pos i)).1

end Scales

theorem rate_area : Rate (fun u => u.2.1 * u.2.2) 1 := tendsto_const_nhds.congr' <| (eventually_ge_atTop (1, 1)).mono fun v ⟨(_ : 1 ≤ v.1), (_ : 1 ≤ v.2)⟩ =>
  (div_self (show (v.1 * v.2 : ℝ) ≠ 0 by positivity)).symm

variable {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K]
  {M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {C : AddSubmonoid G} {deg : ℝ × ℝ × ℝ →+ G} {σ : Scales ι} {a b c g h : G} {N : GradedSubmodules M}

theorem Broad.exists_left (τ : Broad M C g) (k : g + h ∈ C) {x} (m : x ∈ 𝒜 h) :
    ∃ t ∈ 𝒜 (g + h), ∀ ⦃a b c⦄, a ∈ C → b ∈ C → a + g = b → b + h = c → ∀ v, M.act b c x (τ.app a b v) = M.act a c t v := (τ.mul k x m).imp fun t ⟨n, e⟩ =>
  ⟨n, fun a b c p q r s v => by
    simpa using τ.act_app p q r 1 (SetLike.one_mem_graded 𝒜) m (t := t) (by simpa) (by simpa) (by rw [← s, ← r, add_assoc]; exact add_mem p k) (add_zero a) s v⟩

variable (M C deg σ e) in
structure IsBase : Prop extends Surface M C deg where
  nonneg : 0 ≤ e
  siu_theorem ⦃u : ι → ℝ × ℝ × ℝ⦄ ⦃U : ℝ × ℝ × ℝ⦄ : σ.Lim u U → 0 < U.2.1 → 0 < degree e U → ∀ᶠ i in σ.l, Nonempty (Broad M C (deg (u i)))

variable (N deg a ρ) in
def HasRank : Prop := ∀ g ≥ 0, Rate (fun u => dm (N.1 (a + deg u + deg g))) ρ

variable [HasLengths M]

theorem Surface.dim_le_of_injects (F : Surface M C deg) (p : a ∈ C) (full : Rate (fun u => dm (⊤ : Submodule Kᵐᵒᵖ (M.obj (a + deg u)))) φ)
    (rate : Rate (fun u => dm (N.1 (a + deg u + g))) ρ) {y : Subring.center B} (inj : Injects M C g y) {v w : ℕ} (v0 : 0 < v) (w0 : 0 < w) : letI b := a + deg (0, v, w)
    dm ((N.1 (b + g)).comap (M.act b _ y).hom) ≤ dm (⊤ : Submodule Kᵐᵒᵖ (M.obj b)) - (φ - ρ) * (v * w) := by
  let V (b) := (N.1 (b + g)).comap (M.act b _ y).hom
  have kept : IsKept M V := fun a b z m => map_le_iff_le_comap.2 fun x k =>
    (congrArg (· ∈ N.1 (b + g)) (act_comm z m inj.2 (add_sub_cancel ..) rfl x)).mpr (GradedSubmodules.act_mem N k ..)
  have convex (v w : ℕ) : a + deg (0, v, w) ∈ C := add_mem p (F.unit (by simp [Prod.le_def])).choose_spec.1
  have top : Tendsto (fun j => (2 ^ j * v, 2 ^ j * w)) atTop atTop := have t := tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two
    ((t.atTop_mul_const' v0).prodMk (t.atTop_mul_const' w0)).mono_right prod_atTop_atTop_eq.le
  rw [le_sub_comm, ← ex_of_le le_top, ← le_div_iff₀ (by positivity)]
  refine le_of_tendsto' ((full.sub rate).comp top) fun j => ?_
  have one := F.double (u := (0, 1, 0)) kept (by simp) (convex 0 (2 ^ j * w)) v j
  have two := F.double (u := (0, 0, 1)) kept (by simp) (convex v 0) w j
  have three := (length_map_of_injective (f := (M.act _ _ y).hom) (inj.inj (convex (2 ^ j * v) (2 ^ j * w)) rfl) (V _)).ge.trans (dim_submodule_mono (map_comap_le ..))
  have e₁ (v w : ℕ) : a + deg (0, (0 : ℕ), w) + deg (v • (0, 1, 0)) = a + deg (0, v, w) := by rw [add_assoc, ← map_add]; simp
  have e₂ (v w : ℕ) : a + deg (0, v, (0 : ℕ)) + deg (w • (0, 0, 1)) = a + deg (0, v, w) := by rw [add_assoc, ← map_add]; simp
  rw [e₁, e₁, ex_of_le le_top] at one; rw [e₂, e₂] at two
  rw [Function.comp_apply, ← sub_div, div_le_iff₀ (by dsimp only; positivity)]
  refine (sub_le_sub_left three _).trans (one.trans ((mul_le_mul_of_nonneg_left two (by positivity)).trans_eq ?_))
  dsimp only [V]; push_cast; field_simp

namespace IsBase
variable (F : IsBase e M C deg σ) (p : a ∈ C) (lim : σ.Lim u U) (pos : ∀ i, 0 ≤ u i) (U0 : 0 ≤ U)
include F

theorem total {k} (m : h ∈ C) : IsBase e (Rough.total k M h) C deg σ := ⟨F.1.total m, F.2, fun _ _ l x y => (F.siu_theorem l x y).mono fun _ => .map (.total m)⟩

omit [HasLengths M] in
include p in
theorem mem (l : 0 ≤ V) : a + deg V ∈ C := add_mem p (F.unit l).choose_spec.1

include p lim pos U0

theorem upper (rate : HasRank ρ deg a N) (lt : ρ * (U.2.1 * degree e U) < r) : ∀ᶠ i in σ.l, ∀ g ≥ 0, ∀ y : Subring.center B, Injects M C (deg g) y →
    dm ((N.1 (a + deg (u i) + deg g)).comap (M.act (a + deg (u i)) _ y).hom) ≤ r * σ.unit i := by
  obtain ⟨δ, lt, (d : 0 < δ)⟩ := ((((by fun_prop : Continuous fun δ => ρ * ((U.2.1 + δ) * (degree e U + δ))).tendsto 0).eventually_lt_const (u := r)
    (by simpa)).filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := .Ioi 0))).exists
  obtain ⟨⟨v, v0, near, rates⟩, φ, full⟩ := And.intro (σ.exists_whole (add_pos_of_nonneg_of_pos U0.2.1 d)
    (add_pos_of_nonneg_of_pos (add_nonneg U0.2.2 (mul_nonneg F.2 U0.1)) d)) (F.rate a p)
  filter_upwards [F.siu_theorem (near.sub lim) (by simpa) (by dsimp [degree]; linarith), Scales.le (r := r)
    (((rates full).sub ((rates rate_area).const_mul (φ - ρ))).congr fun _ => by rw [mul_div, ← sub_div]) (by linarith)] with i ⟨τ⟩ le g g0 y inj
  obtain ⟨z, k⟩ := F.unit (pos i)
  have big : (0 : ℝ × ℝ × ℝ) ≤ (0, ((v i).1 : ℝ), ((v i).2 : ℝ)) := by simp [Prod.le_def]
  have eq : a + deg (u i) + deg ((0, ((v i).1 : ℝ), ((v i).2 : ℝ)) - u i) = a + deg (0, (v i).1, (v i).2) := by simp
  obtain ⟨t, m, same⟩ := τ.exists_left (by simpa using F.mem (zero_mem _) big) k.2
  refine le_trans ?_ ((F.dim_le_of_injects p full (rate _ (add_nonneg g0 (pos i))) (y := y * z) (deg.map_add .. ▸ inj.mul k) (v0 i).1 (v0 i).2).trans le)
  rw [← length_map_of_injective (τ.injective (F.mem p (pos i)) (F.mem p big) eq)]
  refine dim_submodule_mono (map_le_iff_le_comap.2 fun x o => show M.act _ _ (y * z : B) _ ∈ N.1 _ from ?_)
  rw [← act_act k.2 rfl, same (F.mem p (pos i)) (F.mem p big) eq rfl, ← act_comm y inj.2 m rfl (by simp; abel)]
  exact GradedSubmodules.act_mem N o ..

variable (cone : U.2.2 = 0 → U.1 = 0)
include cone

theorem lower (rate : Rate (fun u => dm (N.1 (a + deg u))) ρ) (lt : r < ρ * (U.2.1 * degree e U)) : ∀ᶠ i in σ.l, r * σ.unit i ≤ dm (N.1 (a + deg (u i))) := by
  obtain r0 | r0 := le_or_gt r 0
  · exact .of_forall fun i => (mul_nonpos_of_nonpos_of_nonneg r0 (σ.unit_pos i).le).trans (ex_nonneg ..)
  have Y0 : 0 < U.2.1 := U0.2.1.lt_of_ne' fun (z : _ = (0 : ℝ)) => by simpa [z] using r0.trans lt
  have X0 : 0 < U.2.2 := U0.2.2.lt_of_ne' fun (z : _ = (0 : ℝ)) => by simpa [degree, z, cone z] using r0.trans lt
  have A0 : 0 < degree e U := add_pos_of_pos_of_nonneg X0 (mul_nonneg F.2 U0.1)
  obtain ⟨θ, lt, θ0, θ1⟩ := ((((by fun_prop : Continuous fun θ => ρ * (θ * U.2.1 * (θ * degree e U))).tendsto 1).eventually_const_lt (u := r)
    (by simpa)).filter_mono nhdsWithin_le_nhds |>.and (Ioo_mem_nhdsLT one_pos)).exists
  obtain ⟨j, large⟩ := pow_unbounded_of_one_lt (θ * degree e U / U.2.2) one_lt_two
  rw [div_lt_comm₀ X0 (by positivity)] at large
  obtain ⟨⟨v, -, near, rates⟩, φ, full⟩ := And.intro (σ.exists_whole (x := θ * degree e U / 2 ^ j) (mul_pos θ0 Y0) (by positivity)) (F.rate a p)
  have far : Rate (fun u => dm (⊤ : Submodule Kᵐᵒᵖ (M.obj (a + deg ((1, 1, 2 ^ j) * u))))) (2 ^ j * φ) :=
    ((full.comp (show Tendsto (Prod.map id (2 ^ j * ·)) atTop atTop by
      rw [← prod_atTop_atTop_eq]; exact tendsto_id.prodMap (tendsto_id.const_mul_atTop' (by simp)))).const_mul (2 ^ j)).congr fun v => by
        dsimp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id]
        rw [show ((1, 1, 2 ^ j) * (0, (v.1 : ℝ), (v.2 : ℝ)) : ℝ × ℝ × ℝ) = (0, (v.1 : ℝ), ((2 ^ j * v.2 : ℕ) : ℝ)) by simp]
        generalize dm (⊤ : Submodule Kᵐᵒᵖ (M.obj _)) = x; push_cast; field_simp
  filter_upwards [F.siu_theorem (lim.sub (near.mul (1, 1, 2 ^ j))) (by simpa [Y0]) (by simp [degree, mul_div_cancel₀]; linarith [mul_lt_of_lt_one_left A0 θ1]),
    (lim.sub near).fast_pos (by simpa [Y0]), (lim.sub near).slow.eventually_const_lt (sub_pos.2 large),
    ((rates far).sub (((rates full).sub (rates rate)).const_mul (2 ^ j))).eventually_const_le (lt.trans_eq (by field_simp; ring))] with i ⟨τ⟩ fast slow le
  simp only [← sub_div, mul_div, le_div_iff₀ (σ.unit_pos i)] at le
  let o := a + deg (0, (v i).1, (v i).2)
  let V (b) := ⨆ (y : Subring.center B) (_ : y.1 ∈ 𝒜 (b - o)), (N.1 o).map (M.act o b y).hom
  have kept : IsKept M V := fun b c z m => map_le_iff_le_comap.2 <| iSup₂_le fun y n => map_le_iff_le_comap.2 fun x k =>
    mem_iSup_of_mem (z * y) (mem_iSup_of_mem (by simpa using SetLike.mul_mem_graded m n) ⟨x, k, (act_act n (add_sub_cancel ..) z x).symm⟩)
  have one := F.double (u := (0, 0, 1)) kept (by simp) (F.mem (V := (0, (v i).1, 0)) p (by simp [Prod.le_def])) (v i).2 j
  rw [show a + deg (0, (v i).1, 0) + deg ((v i).2 • (0, 0, 1)) = o by rw [add_assoc, ← map_add]; simp [o],
    show a + deg (0, (v i).1, 0) + deg _ = a + deg ((1, 1, 2 ^ j) * (0, ((v i).1 : ℝ), ((v i).2 : ℝ))) by rw [add_assoc, ← map_add]; simp, ex_of_le le_top, ex_of_le le_top] at one
  grw [← dim_submodule_mono (show N.1 o ≤ V o from fun x m => mem_iSup_of_mem 1 (mem_iSup_of_mem (by simpa using SetLike.one_mem_graded 𝒜) ⟨x, m, by simp⟩))] at one
  have first := F.mem (V := (1, 1, 2 ^ j) * (0, ((v i).1 : ℝ), ((v i).2 : ℝ))) p (by simp [Prod.le_def])
  refine (le.trans (sub_le_comm.1 one)).trans ((length_map_of_injective (τ.injective first (F.mem p (pos i)) (by simp)) _).ge.trans (dim_submodule_mono ?_))
  refine map_le_iff_le_comap.2 <| iSup₂_le fun y n => map_le_iff_le_comap.2 fun x k => ?_
  have convex := F.mem (V := u i - (0, ((v i).1 : ℝ), ((v i).2 : ℝ))) (zero_mem _) ⟨by simpa using (pos i).1, fast.le, ((div_pos_iff_of_pos_right (σ.pos i).1).1 slow).le⟩
  rw [deg.map_sub] at convex
  obtain ⟨t, m, eq⟩ := τ.mul ((congrArg (· ∈ C) (by simp only [o, Pi.sub_apply, deg.map_sub]; abel)).mp convex) y n
  have := τ.act_app first (F.mem p (pos i)) (by simp) y n (SetLike.one_mem_graded 𝒜) (t := t) (by rwa [zero_add]) (by rwa [one_mul]) (F.mem p (pos i)) (add_sub_cancel ..) (add_zero _) x
  rw [M.act_one] at this
  exact (congrArg (· ∈ N.1 _) this).mpr (GradedSubmodules.act_mem N k ..)

theorem tendsto (rate : HasRank ρ deg a N) : Tendsto (fun i => dm (N.1 (a + deg (u i))) / σ.unit i) σ.l (𝓝 (ρ * (U.2.1 * degree e U))) := by
  obtain ⟨y, inj⟩ := F.unit le_rfl
  refine tendsto_order.2 ⟨fun s l => ?_, fun s l => ?_⟩ <;> obtain ⟨r, lo, hi⟩ := exists_between l
  · exact (F.lower (N := N) p lim pos U0 cone ((rate 0 le_rfl).congr fun _ => by dsimp only; rw [map_zero, add_zero]) hi).mono fun i k => lo.trans_le ((le_div_iff₀ (σ.unit_pos i)).2 k)
  · exact (F.upper p lim pos U0 rate lo).mono fun i k => ((div_le_iff₀ (σ.unit_pos i)).2 ((k 0 le_rfl y inj).trans' (dim_submodule_mono fun _ m => GradedSubmodules.act_mem N m ..))).trans_lt hi

end IsBase
end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
