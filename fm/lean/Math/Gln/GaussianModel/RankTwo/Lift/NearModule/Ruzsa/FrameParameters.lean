import Gln.GaussianModel.RankTwo.Lift.FixedFrame.Defs
import Gln.GaussianModel.RankTwo.Lift.NearModule.Defs
import Gln.GaussianModel.RankTwo.Lift.NearModule.Ruzsa.Copies
import Gln.GaussianModel.RankTwo.Lift.NearModule.Ruzsa.GeneralSubspaceProduct
import Gln.GaussianModel.RankTwo.Lift.NearModule.Ruzsa.BalancedProduct

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Heights Points Set ValuedField Fixed
open Heights.Cuts (small)

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {V : Set Lattices.Lat} {e κ : ℝ} {T : Form 𝓛}

abbrev used : Set Site := reserved ∪ zone 6 ∪ zone 7

variable (E) in
structure Params where
  (ε θ u₀ : ℝ)
  t : Finset (Sys (Fun E))

def params : Filter (Params E) := (𝓝[>] 0).bind fun ε => (𝓝[>] 0).bind fun θ => (𝓝[>] 0).bind fun u => atTop.map (Params.mk ε θ u)

omit [Complete E] [IsRich E] in
theorem eventually_params {p : Params E → Prop} :
    (∀ᶠ π in params, p π) ↔ ∀ᶠ ε in 𝓝[>] 0, ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ u in 𝓝[>] 0, ∀ᶠ t in atTop, p ⟨ε, θ, u, t⟩ := .rfl

theorem eventually_Icc {p : MainLog → Prop} (h : ∀ᶠ u in 𝓝 0, p u) : ∀ᶠ v in 𝓝[>] 0, ∀ u ∈ legBox 0 v, p u :=
  let ⟨_, r, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h
  eventually_of_mem (Ioc_mem_nhdsGT r) fun _ l _ m => h (mem_closedBall_zero_iff.2 (mem_legBox_neg.1 (legBox_mono (neg_nonpos.2 r.le) l.2 m)))

theorem eventually_legBox {p : MainLog → Prop} (h : ∀ᶠ u in 𝓝 0, p u) (e0 : 0 < e) : ∀ᶠ v in 𝓝[>] 0, ∀ u ∈ legBox 0 v, p u ∧ u ∈ legBox 0 e :=
  ((eventually_Icc h).and (Ioc_mem_nhdsGT e0)).mono fun _ h u m => ⟨h.1 u m, legBox_mono le_rfl h.2.2 m⟩

variable (𝓛 V) in
abbrev planeSide (i : Bool) : Set 𝓛.Q.P := 𝓛.Q.plane ⁻¹' {Λ | Λ ∈ V ↔ i}

theorem planeSide_not (i) : planeSide 𝓛 V (!i) = (planeSide 𝓛 V i)ᶜ := by ext; cases i <;> simp

namespace Params
variable (π : Params E)

structure IsBase (κ : ℝ) (T : Form 𝓛) : Prop where
  copy (u) : Copy 𝓛 u T.N T.A (T.space u)
  valid : T.Valid
  off : Disjoint used T.sites
  frame : IsFrame S j π.t π.ε (fun _ => 2) κ (sys (Fun.const E T.N) T.A)

variable (V) in
def HasDisjointFrame (T : Form 𝓛) (u : MainLog) (O : Space 𝓛.K 𝓛.Q.P) (Y : 𝓛.K.Sub Unit) (a : Fin 2 → ℝ) : Prop := ∃ s X κ C R, Disjoint used C.sites ∧
  IsFrame S j π.t π.ε a κ (X * Heights.prod S j s) ∧ IsFrame S j π.t (2 * π.ε) (a + fun _ => 2) κ (sys (Fun.const E T.N) T.A * (X * Heights.prod S j s)) ∧
    IsBaseProductFrame V π.ε π.θ u (T.space u) O (lat Y) a s X κ C R

variable (𝓛 V) in
def HasKernelBlockPair (i : Bool) (e A : ℝ) (a : Fin 2 → ℝ) (X X' : (Fun E).Sub Unit) (Z : Set Site) : Prop := ∀ ⦃κ⦄ ⦃T : Form 𝓛⦄, π.IsBase κ T →
  ∃ R ≤ T.N, On (T.sites ∪ Z) R ∧ ∀ ⦃u O Y F F'⦄, u ∈ legBox 0 π.u₀ → (T.space u).toSample₂.BalancedAt 𝓛.Q.w π.θ π.ε (4 * κ) → Disjoint used O.sites →
    Part (T.space u * O) (lat Y) → π.HasDisjointFrame V T u O Y a → Copy 𝓛 u ⊤ X F → Copy 𝓛 u ⊤ X' F' → Z ⊆ F.sites → F.sites ∪ F'.sites ⊆ used →
    Disjoint F.sites F'.sites → ∃ C μ, HasUnitSideAlong 𝓛.Q.w π.θ e κ (T.space u) O Y (planeSide 𝓛 V i) F F' C A μ (𝓛.emb u R) ∧
      𝓛.Q.w.share (T.space u * F).kernel (𝓛.emb u R) ≤ e / 2 * (T.space u * F).rank

end Params

theorem IsFrame.pos {t ε a X} : IsFrame S j t ε a κ X → 0 < κ | ⟨_, _, _, o, _⟩ => o.pos

def vec (i : Bool) (x y : ℝ) : Fin 2 → ℝ := bif i then ![x, y] else ![y, x]

theorem eventually_hasKernelBlockPair (poised : 𝓛.Q.Poised 𝓛.Q.w) (seeds : 𝓛.HasSeeds) (meas : MeasurableSet V) (c c' : Leg) (e0 : 0 < e) (e1 : e ≤ 1) (i) :
    ∀ᶠ A in atTop, ∀ A' ≥ 0, ∃ a : Fin 2 → ℝ, (∀ k, 0 < a k) ∧ ∀ᶠ p in Descent.late, ∀ X X' Z, sys ⊤ X = Heights.prod S j (blocksFor c c' p (vec i A 0)) →
      sys ⊤ X' = Heights.prod S j (blocksFor c c' p (vec i 0 A')) → On Z X → Z ⊆ used → ∀ᶠ π in params, π.HasKernelBlockPair 𝓛 V i e A a X X' Z := by
  classical
  obtain ⟨τ, t0, sq⟩ : ∃ τ > 0, 18 * τ = e ^ 2 := ⟨e ^ 2 / 18, by positivity, by ring⟩
  have te : 18 * τ ≤ e := by nlinarith
  have z0 : 0 < τ ^ 3 / 393 := by positivity
  filter_upwards [(tendsto_id.const_mul_atTop z0).eventually_ge_atTop 2, eventually_gt_atTop 0] with A (big : 2 ≤ _ * A) A0 A' A1
  obtain ⟨B, B0, b₁ : 2 ≤ τ * B, b₂ : A' ≤ e / 2 * B⟩ := ((eventually_gt_atTop 0).and (((tendsto_id.const_mul_atTop t0).eventually_ge_atTop 2).and
    ((tendsto_id.const_mul_atTop (half_pos e0)).eventually_ge_atTop A'))).exists
  have a0 (k) : 0 < vec i τ B k := by cases i <;> fin_cases k <;> simpa [vec]
  refine ⟨vec i τ B, a0, ?_⟩
  filter_upwards [eventually_serves (x := vec i A 0) (μ := A * B) poised c c' a0 t0 (by linarith) z0 (by linarith)
      (by cases i <;> simp [vec, Fin.forall_fin_two] <;> right <;> linarith) (by positivity) (by cases i <;> simp [vec] <;> nlinarith only [t0, B0]),
    eventually_serves (a := fun _ => 2) (x := vec i A 0) (μ := 2 * A) poised c c' (fun _ => two_pos) t0 (by linarith) z0 (by linarith)
      (by cases i <;> simp [vec, Fin.forall_fin_two, big]) (by positivity) (by cases i <;> simp [vec]; linarith),
    eventually_narrow S j (a := fun _ => 2) (x := vec i A 0) (μ := 2 * A) (ξ := 2 * τ) c c' (fun _ => two_pos)
      (by cases i <;> simp [vec, Pi.le_def, Fin.forall_fin_two, A0.le]) (by positivity) (by linarith) (by
        have : τ ^ 3 ≤ τ := pow_le_of_le_one t0.le (by linarith) three_ne_zero
        cases i <;> simp [vec] <;> nlinarith only [this, big, A0, t0]),
    eventually_narrow S j (a := vec i τ B + fun _ => 2) (x := vec i 0 A') (μ := 2 * ((τ + 1) * (B + 2))) c c' (fun k => add_pos (a0 k) two_pos)
      (by cases i <;> simp [vec, Pi.le_def, Fin.forall_fin_two, A1]) e0 e1 (by
        have := mul_le_mul (show τ + 2 ≤ 2 * (τ + 1) by linarith) (show B + 2 + A' ≤ (1 + e / 2) * (B + 2) by linarith) (by positivity) (by positivity)
        cases i <;> simp [vec] <;> linarith only [this])] with p serves serves' narrow wide X X' Z eq eq' on zone
  refine eventually_params.2 ?_
  filter_upwards [serves, serves', narrow, eventually_nhdsGT_zero_mul_left two_pos wide, small t0] with ε serves serves' narrow wide ⟨ε0, ε1⟩
  rw [← eq] at serves serves' narrow; rw [← eq'] at wide
  filter_upwards [exists_separator seeds (V := {Λ | Λ ∈ V ↔ i}) (e := 2 * τ) (by measurability) (by positivity) ε0, self_mem_nhdsWithin] with θ ⟨D, deg, sep⟩ (θ0 : 0 < θ)
  filter_upwards [eventually_legBox sep ε0] with u₀ near
  filter_upwards [eventually_ge_atTop {sys ⊤ X, sys ⊤ X', D * sys ⊤ X}] with t list κ T base
  have κ0 := base.frame.pos; have := base.off; have := base.valid.source_on; have := base.valid.kernel_on
  obtain ⟨R, le, on, rel⟩ := exists_rel 𝓛 (N := T.N) (A := T.A ⊔ X) (T := T.sites ∪ Z) (ξ := 2 * τ) (μ := 2 * A * κ) (by
    simpa only [sys_mul (S := T.sites) ((Fun.const E).on base.valid.source_on) this (Class.top _) (A' := X) (by sites), inf_top_eq]
      using narrow.fits base.frame (list (by simp))) (by sites) (by sites)
  refine ⟨R, le, on, fun u O Y F F' hu bal off y ⟨s, Q, κ', C, R', offC, frame, frame', later⟩ f f' sub sub' d => ?_⟩
  dsimp only at hu bal frame frame' later ⊢
  obtain ⟨sep, hu'⟩ := near u hu
  have κ1 := frame.pos; have hT := base.copy u; have hC : 𝓛.Holds u _ C := ⟨later.valid, later.reduces.isLattice⟩
  have red := f.reduces; have hF := f.holds; have hF' := f'.holds
  rw [(Fun.const E).map_top] at red hF hF'
  have dC : Disjoint (T.sites ∪ O.sites) C.sites := later.disjoint
  have dF : Disjoint T.sites F.sites := by sites
  have depth : ε * θ ≤ θ := mul_le_of_le_one_left θ0.le (by linarith)
  have bal := serves' base.frame (list (by simp)) hu' θ0 hT.holds (by convert bal using 2; norm_num) f.valid red dF
  have rel := rel (hT.mul f dF) (union_subset_union_right _ sub)
  have := y.valid.rank_pos; have := later.valid.rank_pos; have := rel.valid.rank_pos
  have page (k) {N : Space 𝓛.K 𝓛.Q.P} {I} (l : I ≤ N.lat) : N.share (page 𝓛 V k) (fun _ => θ) I = N.share 𝓛.Q.w (depthOn θ (planeSide 𝓛 V k)) I := (share_depthOn l).symm
  have one : mult (vec i τ B) i = (τ + 1) * (B + 2) := by cases i <;> simp [mult, vec, mul_comm]
  have two : mult (vec i τ B) (!i) ≤ 3 * ((τ + 1) * (B + 2)) := by cases i <;> simp [mult, vec] <;> nlinarith only [t0, B0]
  have err : ε ≤ (τ + 1) * (B + 2) * e := (by linarith : ε ≤ e).trans (le_mul_of_one_le_left e0.le (by nlinarith only [t0, B0]))
  refine ⟨C, (τ + 1) * (B + 2) * κ', ⟨f.valid, by simp [f.source], later.valid, by rw [Form.space_sites]; sites, dC, by sites, by sites, A0, by positivity, ?_,
    ⟨_, .zero later.rel θ, (later.rel.share_zero fun _ => le_rfl).trans (by gcongr; linarith), fun I l o => ?_⟩, ?_, ?_, bal.mono le_rfl (by linarith),
    isRel_mono rel (by linarith), (𝓛.emb u).mono le, ?_⟩, rel.share_le.trans (by gcongr; linarith)⟩
  · rw [mul_comm F]
    refine ((serves frame (list (by simp)) hu' θ0 hC (later.balanced.mono depth le_rfl (by positivity) (mul_pos (mul_pos (a0 0) (a0 1)) κ1).le) f.valid red
      (by sites)).raise (τ := 2 * τ) ?_).mono le_rfl (by linarith)
    linear_combination A * κ' * (b₁ + (2 + 2 * τ * (B + 2)) * t0)
  · have h := later.len_le l o; have l := l.trans y.le
    rw [show ∀ f : Bool → ℝ, ∑ k, f k = f i + f (!i) by cases i <;> simp [add_comm], page _ l, page _ l, one, planeSide_not, Space.mul_rank _ C] at h
    linear_combination h + κ' * (T.space u * O).rank * C.rank * (θ * err + (τ + 1) * (B + 2) * share_depthOn_add_share_depthOn_compl 𝓛.Q.w θ (planeSide 𝓛 V i) l +
      mul_le_mul_of_nonneg_right two (y.valid.share_nonneg 𝓛.Q.w (depthOn θ (planeSide 𝓛 V i)ᶜ) I l.within))
  · obtain ⟨Z, l, w, o, s, h⟩ := later.pages i
    refine ⟨Z, ⟨⟨later.rel.valid, l, o⟩, w⟩, by rw [← page i l]; nlinarith only [s, ε1, te, t0, θ0], fun I l o => ?_⟩
    replace h := h I l o
    rw [page _ (l.trans y.le), one, Space.mul_rank _ C] at h
    linear_combination h + κ' * (T.space u * O).rank * C.rank * θ * err
  · have n := hT.holds.mul hC (by rw [Form.space_sites]; sites)
    have d : Disjoint (T.sites ∪ C.sites) F'.sites := by sites
    obtain ⟨R, -, r⟩ := (wide.fits frame' (list (by simp))).exists_isRel (n.mul hF' d)
    have := a0 0; have := a0 1
    rw [mul_right_comm (T.space u), ← mul_assoc 2, Space.toSample_mul n.valid f'.valid d]
    refine ⟨hF'.lattice.balancedAt ((later.balanced'.raise (τ := τ) ?_).mono depth (by linarith)), R, r _ Huge.w_mem⟩
    rw [← mul_assoc]; gcongr ?_ * _
    cases i <;> simp [vec] <;> linear_combination (B + 2) * (2 * τ + 1) * t0
  · obtain ⟨M, I, hM, d, full, hi, lo⟩ := sep _ rel.valid.countable
    obtain ⟨R, -, r⟩ := (mul_left_comm _ D _ ▸ narrow base.frame deg (list (by simp))).exists_isRel (hM.mul (hT.holds.mul hF dF) d)
    exact exists_splits rel.valid full d bal (r _ Huge.w_mem) hi lo (by linarith) e1

end RankTwoForms.Lift.Near
