import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.Tubes.Bernstein
import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.Tubes.HaarMeasure
import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.Tubes.Sheets
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.ApproximateUnitVanishing

namespace SteinbergForms.Canonical.Graph
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology Set Filling SteinbergForms.Atom MeasureTheory
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt)
open IsLattice (prob)
open scoped MatrixGroups NNReal Pointwise BigOperators

set_option linter.unusedSectionVars false

theorem exists_tendsto {I X : Type} [TopologicalSpace X] {𝒰 : Ultrafilter I} {s : I → X} {C} (c : IsCompact C) (h : ∀ᶠ i in 𝒰, s i ∈ C) : ∃ w ∈ C, Tendsto s 𝒰 (𝓝 w) :=
  c.ultrafilter_le_nhds' (𝒰.map s) h

theorem mean_comm {P ι : Type} [Finite ι] (w : Weight P) [w.IsMean] (k : P → ι) {f : ι → P → ℝ} (h : ∀ n, Bdd (f n)) : (w fun y => w (f (k y))) = w fun x => w fun y => f (k y) x := by
  classical
  have := Fintype.ofFinite ι
  have e (g : ι → ℝ) : (w fun y => g (k y)) = ∑ n, w.prob {y | k y = n} * g n := by
    simp only [← Weight.ite_const]; rw [← Weight.map_sum]; simp
  rw [e (w <| f ·), funext fun x => e (f · x), Weight.map_sum]
  exact Finset.sum_congr rfl fun n _ => (Weight.const_mul ..).symm

variable [SteinbergRankThree.Datum] {m r j : ℕ} [NeZero m] [(m + 1).AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Λ G I O : Type} [Group Λ] [Countable Λ] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [MeasureSpace (G × SL(m + 1, ℚ_[ℓ]))] [BorelSpace (G × SL(m + 1, ℚ_[ℓ]))] [T2Space G] [SecondCountableTopology G]
  [LocallyCompactSpace (G × SL(m + 1, ℚ_[ℓ]))] [(volume : Measure (G × SL(m + 1, ℚ_[ℓ]))).IsHaarMeasure] [(volume : Measure (G × SL(m + 1, ℚ_[ℓ]))).IsMulRightInvariant]
  {d : Λ →* G × SL(m + 1, ℚ_[ℓ])} [IsLattice d] {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {V : ValuedPow 𝒰 1 K} [IsScaled V] {out : I → O}
  {b : O → Leaf.Roots SteinbergRankThree.Half.Cl} {Y : Filled d.range V out b} {𝒜 : Set (Set (Pt (m + 1)))} {c : ℝ≥0} {Ω T B N : Set (G × SL(m + 1, ℚ_[ℓ]))} {κ : ℝ}
  {W : Finset (Wall (m + 1))} {f : I → G × Pt (m + 1) → ℝ} {u : (I → G × Pt (m + 1)) → ℝ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[ℓ]} {U : OpenSubgroup SL(m + 1, ℚ_[ℓ])}

variable (Y f B) in
def Dominated (y : Y.Pt) (γ : SL(m + 1, ℚ_[ℓ])) (μ : ℝ) : Prop := ∀ N, IsCompact N → ∀ ε > 0, ∀ᶠ i in 𝒰,
  ∃ F, Dens d F ∧ (∀ v ∈ N, f i (v.1, v.2 • γ⁻¹ • (Y.pt y i).2) ≤ F v) ∧ ∫ x, B.indicator F x ∂prob d ≤ μ + 6 * ε

variable {X : SpectralGapData d.range} (haar : X.IsHaar) (S : Sound Y) (level : IsLevel r A U)
include haar S level

theorem dominated {e : O → ℝ} (e0 : ∀ o, 0 < e o) (small : Tendsto (e <| out ·) 𝒰 (𝓝 0)) (h : Super Y 𝒜 W f u κ) {p} (meas : MeasurableSet (orbit d p T)) (cl : IsClosed (orbit d p B))
    (nhd : N ∈ 𝓝 1) (thick : T * N ⊆ B) {φ} (bd : Bdd φ) (φ0 : ∀ x, 0 ≤ φ x) (le : ∀ x, Tidy Y x → ∀ w ∈ orbit d p B, Spot r Y A x w → u (Y.pt x) ≤ φ x) :
    ∀ᶠ w in X.walks e, ∀ y γ, Tidy Y y → (∀ᶠ i in 𝒰, Close r (A • (γ : SL(m + 1, ℚ_[ℓ]))⁻¹ • (Y.pt y i).2)) → Dominated Y (orbit d p T) f y γ (w.kernel Y y φ) := by
  classical
  obtain ⟨⟨M, k, near⟩, v, bv, -, eq⟩ := And.intro (h.exists_modulus X S.sized e0 small) (h.tendsto_along S.sized)
  obtain ⟨t, top⟩ := h.top
  replace k (o) := inter_mem (k o) (inv_mem_nhds_one _ nhd)
  filter_upwards [show _ ∈ X.walks e from mem_iInf_of_mem _ (mem_iInf_of_mem k (mem_principal_self _))] with w ⟨back, good⟩ y γ ty close C cC ε ε0
  let s (i g) := w.back ((Y.pt y i).1 * g) * ((Y.pt y i).1 * g, γ)
  have cpt := X.compact.mul (isCompact_singleton (x := (1, γ)))
  have mem (i g) : s i g ∈ X.home * {(1, γ)} := ⟨_, X.mem ((Y.pt y i).1 * g, 1), _, rfl, by simp [s, back, mul_assoc]⟩
  have step (i g) : ((s i g).1, (s i g).2 • γ⁻¹ • (Y.pt y i).2) = w.step g (Y.pt y i) := by simp [s, Walk.step, mul_smul]
  have gauss := S.sized.smul ty.1 (isCompact_singleton (x := γ⁻¹)) (γ := fun _ => γ⁻¹) (by simp)
  have lim := Weight.tendsto_ultralimit₃ (𝒰 := 𝒰) (fun i => w.law (out i)) (f := fun i g => if s i g ∈ orbit d p B then f i (w.step g (Y.pt y i)) else 0)
    (F := fun g => if ∀ᶠ i in 𝒰, s i (g i) ∈ orbit d p B then v (w.next Y y g) else 0) (fun g => by
      split_ifs with o; swap; · exact tendsto_nhds_of_eventually_eq ((Ultrafilter.eventually_not.2 o).mono fun _ h => ite_eq_right h)
      have t := ((eq y ty).2 w).1 g
      exact (eq _ t).1 ▸ (h.tendsto _ (tidy_points t _)).congr' (o.mono fun _ o => by simp [o, Walk.next])) (by fun_prop)
  have less := (Weight.ulim 𝒰 fun i => w.law (out i)).mono (f := fun g => if ∀ᶠ i in 𝒰, s i (g i) ∈ orbit d p B then v (w.next Y y g) else 0) (g := (φ <| w.next Y y ·)) fun g => by
    split_ifs with o; swap; · exact φ0 _
    obtain ⟨⟨z, ⟨-, i⟩, lim⟩, t⟩ := And.intro (exists_tendsto (cpt.inter_right cl) (o.mono fun i => And.intro (mem i (g i)))) (((eq y ty).2 w).1 g)
    refine (eq _ t).1.trans_le (le _ t z i ⟨by simpa [Walk.next, ← step] using lim.fst_nhds, ?_⟩)
    filter_upwards [close, (lim.snd_nhds.const_mul z.2⁻¹).eventually_mem (s := U) (by simpa using U.mem_nhds_one)] with i c u
    simpa only [Walk.next, Equiv.apply_symm_apply, ← step, mul_smul] using (level.iff c).2 u
  filter_upwards [lim.eventually_le_const (less.trans_lt (lt_add_of_pos_right _ ε0)), super_nonneg S.sized h gauss X.compact ε0,
    near _ (tidy_points (gauss.tidy (g := 1) ⟨{1}, by simp⟩) W) _ (X.compact.union (cpt.union cC)) ε ε0,
    (small.const_mul (max t 0 + ε)).eventually_le_const (u := ε) (by simpa)] with i lim low near err
  simp only [Equiv.apply_symm_apply] at near
  obtain ⟨F, D, a, b⟩ := exists_density (h := fun v => f i (v.1, v.2 • γ⁻¹ • (Y.pt y i).2)) (B := B) (x := ((Y.pt y i).1, γ)) (s := s i) haar ε0 (le_max_right t 0) (k (out i)) subset_union_left
    (fun v k => ⟨low v k, le_sup_of_le_left (top ..)⟩) (fun γ g a x b y l => near γ g a x b y l.1) meas ((mul_subset_mul_left (inv_subset.2 inter_subset_right)).trans thick) (good _) (w.nonneg _) (w.sum _)
    fun g => ⟨.inr (.inl (mem i g)), _, w.back_mem ((Y.pt y i).1 * g), by simp [s]⟩
  refine ⟨F, D, fun v k => a v (.inr (.inr k)), ?_⟩
  simp only [indicator_apply (orbit d p B), step] at b
  simp only [Walk.law, Weight.ofFinset_apply] at lim
  change _ ≤ w.kernel Y y φ + ε at lim; linarith

variable (set : Setup r j c Y) (det : A.det = (ℓ : ℚ_[ℓ])⁻¹ ^ j) {pos : Y.Pt → G × SL(m + 1, ℚ_[ℓ])} (spot : ∀ᶠ x in Y.gauss.mean.ae, Spot r Y A x (pos x))
  (cΩ : IsCompact Ω) (cT : IsCompact T) (thick : Ω * N ⊆ T) (fine : ∀ k ∈ U, (1, k) ∈ N)

variable (T) in
def Centre.patch {Γ : Subgroup (G × SL(m + 1, ℚ_[ℓ]))} {Y : Filled Γ V out b} (C : Centre m r 𝒰 out c Y.disc) (y : Y.Pt) (γ : SL(m + 1, ℚ_[ℓ])) (i : I) :
    Set (G × Pt (m + 1)) := image2 (fun v z => ((Y.pt y i).1 * v.1, (γ * v.2) • z)) T (C.core i (39 / 100))

include set det spot cΩ cT thick fine

theorem tile_le (P : Poles Y 𝒜) {C : Centre m r 𝒰 out c Y.disc} {y γ p ω κ'} {t μ : ℝ} (ty : Tidy Y y) (eA : C.A = A) (ey : C.y = fun i => A • (γ : SL(m + 1, ℚ_[ℓ]))⁻¹ • (Y.pt y i).2)
    (inside : ∀ᶠ i in 𝒰, orbit d p Ω ⊆ orbit d ((Y.pt y i).1, γ) T) (h₁ : Super Y 𝒜 W f u κ') (dom : Dominated Y (orbit d p T) f y γ μ) (g : Graded Y 𝒜 ω κ)
    (H : ∀ᶠ x in Y.large, Tidy Y x → (∀ᶠ i in 𝒰, Y.pt x i ∈ C.patch T y γ i) → t ≤ u (Y.pt x) + ω x) :
    (t - 8 * (κ * ((3 * m + 5) * (ℓ ^ j : ℕ)))) * (prob d).real (orbit d p Ω) ≤ 2 * μ + 8 * Y.gauss.mean ω := by
  subst eA
  obtain ⟨⟨e, e0, small⟩, L, cL, leaf⟩ := And.intro S.slack ty.compact
  obtain ⟨bw, stat, _, f₂, u₂, h₂, e₂⟩ := g
  have := X.neBot e0; have Z := S.sized
  have gauss {y} (h : Tidy Y y) (γ : SL(m + 1, ℚ_[ℓ])) := Z.smul h.1 (isCompact_singleton (x := γ⁻¹)) (γ := fun _ => γ⁻¹) (by simp)
  have calm := C.calm_ball_of_gaussian Z (norm_det det) (gauss ty γ) ey
  obtain ⟨M, cM, inM⟩ : ∃ M, IsCompact M ∧ ∀ᶠ i in 𝒰, ∀ v ∈ T, ((Y.pt y i).1, γ) * v ∈ M :=
    ⟨_, (cL.prod (isCompact_singleton (x := γ))).mul cT, leaf.mono fun _ h _ => mul_mem_mul ⟨h, rfl⟩⟩
  have tidy {x} (h : ∀ᶠ i in 𝒰, Y.pt x i ∈ C.patch T y γ i) : Tidy Y x := by
    obtain ⟨v, h⟩ := h.choice
    obtain ⟨z, k⟩ := (h.mono fun _ => And.right).choice
    have t := gaussian_shift Z (calm.gaussian z (k.mono fun _ k => C.ball_anti (by norm_num) k.1.1)) cM (inM.mp (h.mono fun _ h k => k _ h.1))
    have ⟨⟨⟨R, l, a⟩, b, c⟩, L, o, e⟩ := t
    simp only [Equiv.apply_symm_apply] at a b c e
    exact ⟨⟨⟨R, l, a.mp (k.mono fun _ k => k.2 ▸ id)⟩, b.mp (k.mono fun _ k => k.2 ▸ id), fun l => (c l).congr' (k.mono fun _ k => by simp only [← k.2]; rfl)⟩,
      L, o, e.mp (k.mono fun _ k => k.2 ▸ id)⟩
  refine le_of_forall_pos_le_add fun η η0 => ?_
  obtain ⟨ε, ε0, tiny⟩ := exists_pos_mul_lt η0 104
  obtain ⟨_, f₃, u₃, h₃, e₃, huge⟩ := P.saturate S.stationary Z (A := fun i => {x ∈ C.patch T y γ i | f i x + f₂ i x ≤ t - ε}) (fun _ h => tidy (h.mono fun _ => And.left)) (by
    filter_upwards [H, e₂] with x H e₂
    refine Ultrafilter.eventually_not.2 fun h => ?_
    have k := tidy (h.mono fun _ => And.left)
    linarith [H k (h.mono fun _ => And.left), e₂ k, le_of_tendsto ((h₁.tendsto _ (tidy_points k _)).add (h₂.tendsto _ (tidy_points k _))) (h.mono fun _ => And.right)]) t
  replace huge : ∀ᶠ i in 𝒰, ∀ x ∈ C.patch T y γ i, t - 2 * ε ≤ f i x + (f₂ + f₃) i x := uniformly <| Y.pt.surjective.forall.2 fun x h => by
    have k := tidy h
    filter_upwards [huge, h, ((h₁.add h₂).tendsto _ (tidy_points k _)).eventually_const_le ((neg_neg_of_pos ε0).trans_le ((h₁.add h₂).nonneg k)),
      (h₃.tendsto _ (tidy_points k _)).eventually_const_le ((neg_neg_of_pos ε0).trans_le (h₃.nonneg k))] with i huge h a b
    simp only [Pi.add_apply] at a ⊢; by_contra; linarith [huge _ ⟨h, by linarith⟩]
  replace h₂ := h₂.add h₃; generalize f₂ + f₃ = f' at h₂ huge
  obtain ⟨v, bv, v0, eq⟩ := h₂.tendsto_along Z
  have all : orbit d 1 univ = univ := by simp [orbit]
  obtain ⟨w, dom'⟩ := (dominated (T := univ) (B := univ) (p := 1) haar S level e0 small h₂ (by simp [all]) (by simp [all]) univ_mem (subset_univ _) bv v0
    fun x t _ _ _ => (eq x t).1.ge).exists
  have mean := (S.walk_le w bv bw (by filter_upwards [e₂, e₃] with x a b t; simp [(eq x t).1, a t, b])).trans_eq (stat w)
  suffices ∀ᶠ x in Y.gauss.mean.ae, ((t - 8 * (κ * ((3 * m + 5) * (ℓ ^ j : ℕ))) - 44 * ε) * (prob d).real (orbit d p Ω) - 2 * μ - 60 * ε) / 8 ≤ w.kernel Y x v by
    have := Y.gauss.mean.mono_ae this
    rw [Weight.const, Weight.IsMean.mass_eq] at this
    linarith [mul_le_of_le_one_right ε0.le (measureReal_le_one (μ := prob d) (s := orbit d p Ω))]
  filter_upwards [spot, S.tidy, Y.incidence j] with x spot tx inc
  have big := cM.mul ((isCompact_singleton (x := (1 : G))).prod level.compact)
  have close := ey ▸ C.close
  have key := C.bernstein Z (norm_det det) calm P.mem level (W := (cond · _ _)) (f := (cond · _ _)) (u := (cond · _ _)) (κ := (cond · _ _)) (Bool.rec h₂ h₁) cM
    (y := fun i => γ⁻¹ • (Y.pt y i).2) ((close.and (gauss ty γ).base).mono fun i h => ⟨⟨h.1.isNearStandardTorsion_of_close C.big, h.2, by simp [Centre.dist, ey]⟩, h.1⟩) (gauss tx _)
    (set.central det (gauss tx _) (by simpa [Leaf.Shtuka.incidence, Leaf.Shtuka.dual_sl_smul, fun z : Pt (m + 1) =>
      show ((pos x).2⁻¹ • z).period = _ from z.period_smul (pos x).2⁻¹.det_ne_zero] using inc) spot.close (C.near.mono fun _ h b k => (h b k).2)) spot.close (t - 2 * ε) ε0
  refine (eventually_const (f := 𝒰.1)).1 ?_
  filter_upwards [key, dom _ big ε ε0, dom' x _ tx spot.close _ big ε ε0, huge, inside, inM] with i ⟨ι, _, _, k, hk, key⟩ ⟨F, E, a, x⟩ ⟨F', E', b, z⟩ huge inside inM
  rw [all, indicator_univ] at z
  have D := (E.indicator (isClosed_orbit (p := p) cT).measurableSet).const_mul zero_le_two; have D' := E'.const_mul (t := 8) (by simp)
  have := (D.add D').le_integral (t := t - 8 * (κ * ((3 * m + 5) * (ℓ ^ j : ℕ))) - 44 * ε) (fun n => (1, k n)) (isClosed_orbit (d := d) (p := p) cΩ).measurableSet fun w mem => by
    obtain ⟨δ, o⟩ := inside mem
    replace inM := inM _ o; replace key := key _ ⟨inM, fun z h => huge _ ⟨_, o, z, h, rfl⟩⟩
    simp only [mul_inv_cancel_left, cond] at key inM
    have this (n) : ((d δ * w).1, (d δ * w).2 * k n) = d δ * (w * (1, k n)) := by simp [Prod.ext_iff, mul_assoc]
    have mul (n) : ((d δ * w).1, (d δ * w).2 * k n) ∈ M * {1} ×ˢ (U : Set _) := ⟨_, inM, (1, k n), ⟨rfl, hk n⟩, Prod.ext (mul_one _) rfl⟩
    replace a := Finset.expect_le_expect (s := .univ) fun n _ => (a _ (mul n)).trans_eq ((congrArg F (this n)).trans (E.1 ..))
    replace b := Finset.expect_le_expect (s := .univ) fun n _ => (b _ (mul n)).trans_eq ((congrArg F' (this n)).trans (E'.1 ..))
    simp only [indicator_of_mem (orbit_mul thick (fine _ (hk _)) mem), Finset.expect_add_distrib, ← Finset.mul_expect] at a b ⊢
    linarith
  rw [integral_add (by simpa using D.integrable 1) (by simpa using D'.integrable 1), integral_const_mul, integral_const_mul] at this
  linarith

theorem exists_local_mean {ι : Type} [Fintype ι] {p : ι → _} {k : Y.Pt → ι} {Q s v θ} (cB : IsCompact B) (nhd : N ∈ 𝓝 1) (wide : T * N ⊆ B)
    (cover : ∀ y, ∀ᶠ w in 𝓝 (pos y), orbit d (p (k y)) Ω ⊆ orbit d w T) (law : ∀ x, Y.gauss.mean.prob {y | x ∈ orbit d (p (k y)) Q} ≤ s) (hv : v ∈ integralFormColengthConeCost Y.toFibre) (θ0 : 0 ≤ θ)
    (shield : ∀ n, ∃ σ ∈ Y.ring, (∀ᶠ x in Y.gauss.mean.ae, ‖σ x‖ ≤ 1 ∧ (pos x ∉ orbit d (p n) Q → (σ x).lattice = ball 0)) ∧
      ∀ᶠ x in Y.large, Tidy Y x → ∀ w ∈ orbit d (p n) B, Spot r Y A x w → Deep θ (σ x)) :
    ∃ μ, Bdd μ ∧ 0 ≤ μ ∧ Y.gauss.mean μ ≤ s * Y.gauss.mean (v θ) ∧ ∀ y, Tidy Y y → Spot r Y A y (pos y) → ∀ C : Centre m r 𝒰 out c Y.disc, C.A = A →
      (C.y = fun i => A • (pos y).2⁻¹ • (Y.pt y i).2) → ∀ δ ≥ 0, ∀ f, Y.Integral (.std _ fun _ => δ) f → ∀ a ∈ defects Y.toFibre, ∀ t,
        (∀ᶠ x in Y.large, (∀ᶠ i in 𝒰, Y.pt x i ∈ C.patch T y (pos y).2 i) → t ≤ v θ x + (cost θ (f x) + a x)) →
          (t - 16 * ((3 * m + 5) * (ℓ ^ j : ℕ)) * δ) * (prob d).real (orbit d (p (k y)) Ω) ≤ 2 * μ y + 8 * Y.gauss.mean fun x => cost θ (f x) + a x := by
  classical
  obtain ⟨⟨e, e0, small⟩, 𝒜, P⟩ := And.intro S.slack S.poles
  obtain ⟨_, bv, -, _, _, _, h, same⟩ := P.cost_exists_graded_of_mem_cone S.stationary S.sized hv θ0
  obtain ⟨v', b', v0, eq⟩ := h.tendsto_along S.sized
  have := X.neBot e0; have nonneg := nonneg_of_mem_lengthDefects_for_cost hv θ0
  let φ (n) := {x | ∃ w ∈ orbit d (p n) B, Spot r Y A x w}.indicator v'
  have bd (n) : Bdd (φ n) := by fun_prop
  have φ0 (n x) : 0 ≤ φ n x := indicator_nonneg (fun x _ => v0 x) x
  have under (n) : Under Y (X.walks e) (φ n) (Y.gauss.mean fun x => if pos x ∈ orbit d (p n) Q then v θ x else 0) := by
    obtain ⟨σ, mem, unit, deep⟩ := shield n
    refine (cost_bdd_and_under_indicator_deep S X e0 small hv mem (unit.mono fun _ => And.left) θ0).2.mono S (bd n) ?_
      (Weight.mono_ae _ (unit.mono fun x h => indicator_apply_le' (fun o => (ite_eq_left (not_imp_comm.1 h.2 o)).ge) fun _ => ite_nonneg (nonneg x) le_rfl))
    filter_upwards [deep, same] with x deep same t
    exact indicator_apply_le' (fun ⟨w, a, b⟩ => by rw [indicator_of_mem (by exact deep t w a b), (eq x t).1, same t]) fun _ => indicator_nonneg (fun x _ => nonneg x) x
  obtain ⟨w, H⟩ := (eventually_all.2 fun n => (dominated (p := p n) haar S level e0 small h (isClosed_orbit cT).measurableSet (isClosed_orbit cB) nhd wide (bd n) (φ0 n)
    fun x t w a b => (eq x t).1.ge.trans (indicator_of_mem (by exact ⟨w, a, b⟩) _).ge).and (under n).2).exists
  choose dom z bz le zero using H
  have B : Bdd fun y => w.kernel Y y (φ (k y)) := b'.imp fun _ h _ => Weight.abs_le_const _ fun x => (norm_indicator_le_norm_self v' x).trans (h x)
  refine ⟨_, B, fun _ => Weight.const_le _ (φ0 _), ?_, fun y ty sy C eA ey δ δ0 f hf a ha t H => le_of_forall_pos_le_add fun η η0 => ?_⟩
  · have : Bdd fun y => Y.gauss.mean fun x => if pos x ∈ orbit d (p (k y)) Q then v θ x else 0 := by fun_prop
    refine (Y.gauss.mean.mono (g := fun y => (Y.gauss.mean fun x => if pos x ∈ orbit d (p (k y)) Q then v θ x else 0) + ∑ n, z n y) fun y =>
      (le _ y).2.trans (add_le_add le_rfl (Finset.single_le_sum (fun n _ => (le n y).1) (Finset.mem_univ _)))).trans ?_
    rw [Weight.map_add, Weight.map_sum, mean_comm _ k (f := fun n x => if pos x ∈ orbit d (p n) Q then v θ x else 0) (by fun_prop), ← Weight.const_mul]
    exact add_le_of_le_of_nonpos (Weight.mono _ fun x => by rw [Weight.ite_const]; exact mul_le_mul_of_nonneg_right (law _) (nonneg x)) (Finset.sum_nonpos fun n _ => zero n)
  obtain ⟨ε, ε0, tiny⟩ := exists_pos_mul_lt η0 (8 * ((3 * m + 5) * (ℓ ^ j : ℕ)) + 8)
  obtain ⟨a', g, less, mean⟩ := P.defect S.stationary S.sized ha ε ε0
  have F := P.translate (g := 1) S.stationary S.sized hf (integral _ G).one_mem δ0 θ0
  simp only [Y.toric.move_one, id] at F
  have key := tile_le haar S level set det spot cΩ cT thick fine P ty eA ey ((sy.leaf.prodMk_nhds tendsto_const_nhds).eventually (cover y)) h (dom _ y _ ty sy.close) (F.add g) (t := t) (by
    filter_upwards [H, same] with x H same t k; linarith [H k, same t, less x])
  have := F.bdd; have := g.bdd; have := (defect_spec ha).1
  rw [Weight.map_add] at key ⊢
  linarith [mul_le_of_le_one_right (show 0 ≤ (3 * m + 5) * (ℓ ^ j : ℕ) * ε by positivity) (measureReal_le_one (μ := prob d) (s := orbit d (p (k y)) Ω))]

end SteinbergForms.Canonical.Graph
