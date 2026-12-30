import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Polytope.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Polytope
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing FormsAsCovers.Language Real Finset Filter Topology ZeroObject FormsAsCovers.Summit.Transport FormsAsCovers.Summit.Transport.Frame
open FormsAsCovers.Shear (tw twAdd twZero)
open Grand.Limit (Divisors IsConvex)
open scoped ENNReal

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r m : ℕ} [Module ℝ G]
  {𝔸 : Axes 𝒜 r} {A : Rich 𝔸} {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)} {g h k : G} {θ C ξ : ℝ} {X Y Z : 𝔸.Mod R} {z : Fin (r + 1) → ℂ}
  {δ : GrMod 𝒜 (ModuleCat.{0} R) → G → ℝ≥0∞}

variable (A) in
def EventuallyRemovesDefect (σ : Stability (𝔸.Mod R)) (θ : ℝ) (k : G) (δ : GrMod 𝒜 (ModuleCat.{0} R) → G → ℝ≥0∞) (X : 𝔸.Mod R) : Prop :=
  ∃ c, ∀ ε > 0, ∀ L : Lens A σ θ ε k, L.w * stray δ (L.rows.obj X) 0 ≤ c * ε

theorem EventuallyRemovesDefect.eventuallyRemovesDefect_of_neat (d : IsDefect {g | Dom A 0 g} δ) (nef : k ∈ A.nef) (n : IsNearlyRegularComplex A {δ} h 0 X) (l : h - (4 * (r + 1) : ℝ) • k ∈ A.nef) : EventuallyRemovesDefect A σ θ k δ X := ⟨0, fun ε _ L => by
  obtain ⟨c, -, h⟩ := L.exists_cone (𝒟 := {δ}) (forall_eq.2 d) nef (zero_mem _)
  grw [h le_rfl (.zero_id (isZero_zero _) X) (.zero (forall_eq.2 d)) n (.zero (by simpa)) δ rfl]
  exacts [by simp, L.pos.le]⟩

theorem EventuallyRemovesDefect.sub (u : EventuallyRemovesDefect A σ θ k δ Y) (f : IsSharp A h C z σ) (d : IsDefect {g | Dom A 0 g} δ) (t : IsExt X Y Z) (b : σ.above (θ - π / 2) Z) : EventuallyRemovesDefect A σ θ k δ X :=
  let ⟨_, u⟩ := u
  ⟨_, fun ε p L => (L.stray_sub (u := 0) (κ := 0) f p.le le_rfl t (by rwa [zero_smul]) (.zero (by simp)) (b.mono (by simp))).trans
    ((add_le_add (u ε p L) (mul_comm ..).le).trans (add_mul ..).ge)⟩

theorem EventuallyRemovesDefect.quot {T} (u : EventuallyRemovesDefect A σ θ k δ Y) (f : IsSharp A h C z σ) (d : IsDefect T δ) (t : IsExt X Y Z) (b : σ.below (θ + π / 2) X) : EventuallyRemovesDefect A σ θ k δ Z :=
  let ⟨_, u⟩ := u
  ⟨_, fun ε p L => (L.stray_quot (κ := 0) f p.le le_rfl t d (.zero (by simp)) (b.mono (by simp))).trans ((add_le_add (u ε p L) (mul_comm ..).le).trans (add_mul ..).ge)⟩

theorem EventuallyRemovesDefect.of_sec {x : Subring.center B} (b : σ.Between (θ - π / 2) (θ + π / 2) X) (e : Shear.sec x g X = 0) : EventuallyRemovesDefect A σ θ k (offSupport g x.1) X := by
  refine ⟨σ.mass ((tw 𝔸 R 0).obj X) + σ.mass ((tw 𝔸 R (0 + g)).obj X) + σ.mass ((tw 𝔸 R 0).obj (Descent.cone (Shear.sec x g X))), fun ε p L => ?_⟩
  obtain ⟨u, i⟩ := (Descent.tri_cone (Shear.sec x g X)).desc (𝟙 _) (by rw [e, zero_comp])
  have k := le_of_abs_le (L.abs_rank_le (g := g) (x := x) (a := 0) (X := X) (b.of_iso (twZero rfl X).symm))
  rw [← σ.rk_iso (twAdd (add_comm g 0) X)] at k
  linarith [rk_retract (σ := σ) (θ := θ) ((tw 𝔸 R 0).map (Descent.toCone (Shear.sec x g X))) ((tw 𝔸 R 0).map u) (by rw [← Functor.map_comp, i, CategoryTheory.Functor.map_id])]

theorem isLimit_of {𝒟 T} (f : IsSharp A ((m : ℝ) • h) C z σ) (am : IsAmple A h) (M : Rate.Moves 𝒜 .univ) (m1 : (1 : ℝ) ≤ m) (fin : Set.Finite 𝒟) (d : ∀ δ ∈ 𝒟, IsDefect T δ)
    (p : 0 < ξ) (cures : ∀ δ ∈ 𝒟, EventuallyRemovesDefect A σ θ (ξ • (m : ℝ) • h) δ X) (b : σ.Between (θ - π / 3) (θ + π / 3) X) (n : cos θ ≠ 0) {K U : ℝ} {s : ℕ} (K0 : 0 ≤ K) (lt : K < s)
    (le : s ≤ U) (long : C * ((r + 5) * (K + s) / m) ≤ 1 / 2) :
    IsLimit A 𝒟 h K (2 * (cost r 1 * (lensCostConstant r C * cost r m)) * cost r U) X (op h (.X ^ s * turned z m θ) X.obj.chi) := by
  have := pi_gt_three
  have e0 (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := by positivity
  have L (i : ℕ) := (f.lens n (e0 i) p).some
  choose! c cures using cures
  obtain ⟨y, l₁, l₂⟩ := ((eventually_ge_atTop (C * cost r ((r + 5) * (K + s) / m) * size ((m : ℝ) • h) X)).and (fin.eventually_all.2 fun δ _ => eventually_ge_atTop (c δ))).exists
  refine ⟨fun i => (L i).w, fun i => (tw 𝔸 R ((s : ℝ) • h)).obj ((L i).on X), (r + 1 + defectConstantCost r) * y, fun i => ⟨?_, ?_⟩, tendsto_pi_nhds.2 fun g => ?_⟩
  · simpa only [mul_one] using (Below.twist am.nef (.of_abs (x := s) am.nef ((Nat.abs_cast s).trans_le le)) _).trans
      (((L i).below f M (div_le_self zero_le_one (by simp)) X).of_smul am.nef m1)
  · rw [mul_assoc, mul_div_assoc]
    refine neat_twist_of_irreg_le d am lt (fun a e => (le_div_iff₀' (L i).pos).2 ?_) fun δ e => (le_div_iff₀' (L i).pos).2 ?_
    · replace e : Dom A (((r + 5) * (K + s) / m) • (m : ℝ) • h) a := by rwa [smul_smul, div_mul_cancel₀ _ (by positivity)]
      grw [(L i).irreg_le (((f.turns (by positivity) e).between b).mono (by linarith) (by linarith)), f.mass_tw e, l₁, mul_comm]
    · grw [(d δ e).stray_iso ((L i).iso X), cures δ e _ (e0 i), l₂ δ e]
  rw [map_mul, ← tendsto_sub_nhds_zero_iff]
  refine tendsto_of_le fun i => le_of_eq_of_le (congrArg₂ (|· - ·|) ?_ ((op_pow ..).trans (f.proj_tw ..).symm)) (((L i).euler X (g + s • h)).trans_eq (mul_comm ..))
  simp only [Pi.smul_apply, smul_eq_mul, chi_shift, Nat.cast_smul_eq_nsmul]

end

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}

def Passes (h k : Deg H) (σ : Stability (Y.Cx H)) (θ c : ℝ) : Prop := ∀ ⦃t D κ B ε E ω⦄, Tamed X t D h κ B ε → D.Finite → (∀ Z ∈ D, 0 ≤ Z) →
  (∀ δ ∈ defects Y H D, EventuallyRemovesDefect (Y.all.rich H) σ θ k δ E) → σ.Between (θ - π / 3) (θ + π / 3) E → IsSlim h κ ω E → |value t E| ≤ c * (B * size h E + ε * ω)

theorem chi_eq_of_range [NeZero d] {I : Type} [Fintype I] {Y' : X.Over} {F : I → Y'.Cx H} {E : Y.Cx H} {u : I → ℝ} {k} (am : IsAmple (Y.all.rich H) k)
    (chi : ∀ a, Dom (Y.all.rich H) k a → E.obj.chi a = ∑ i, u i * (F i).obj.chi a) : E.obj.chi = ∑ i, u i • (F i).obj.chi := funext fun g => by
  have val g : (∑ i, u i • Grand.GradedComplexes.hilbert (F i)) g = ∑ i, u i * (F i).obj.chi g := by
    induction (univ : Finset I) using cons_induction with
    | empty => rfl
    | cons _ _ _ ih => rw [sum_cons, sum_cons, ← ih]; rfl
  exact (DFunLike.congr_fun (polyFun_ext_range (p := Grand.GradedComplexes.hilbert E) am fun a i => (chi a i).trans (val a).symm) g).trans ((val g).trans (by simp))

set_option maxHeartbeats 800000 in
theorem eventually_passes (d : ℕ) [NeZero d] (C : ℝ) {z : Fin (d + 1) → ℂ} (sum : ∑ n, z n = 1) : ∀ᶠ m : ℕ in atTop, ∀ θ, cos θ ≠ 0 → ∀ᶠ c in atTop,
    ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h} {σ : Stability (Y.Cx H)}, X.IsBig H → IsAmple (Y.all.rich H) h →
      IsSharp (Y.all.rich H) ((m : ℝ) • h) C z σ → ∀ ξ > (0 : ℝ), Passes h (ξ • (m : ℝ) • h) σ θ c := by
  obtain ⟨k, long⟩ := exists_nat_ge (d + 1 : ℝ)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ), tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * (C * ((d + 5) * (26 * k + (26 * k + 1 + d)))))]
    with m m1 coarse θ angle
  obtain ⟨u, deg, v, inv⟩ := exists_quot d (p := .X ^ (26 * k + 1) * turned z m θ) (by simpa [eval_turned sum] using angle) 1
  obtain ⟨a, ha⟩ : ∃ a, a = coneLimitCostConstant d (2 * (cost d 1 * (lensCostConstant d C * cost d m)) * cost d (26 * k + 1 + d)) := ⟨_, rfl⟩
  filter_upwards [eventually_ge_atTop ((∑ i : Fin (d + 1), |u.coeff i|) * ((2 + cost d 1) * 2 * a))] with c large P _ X Y H h σ big am f ξ p t D κ B ε E ω bound fin pos cures b slim
  have C1 := f.one_le; have c₁ := cost_twist_constant_pos d 1
  have a0 : 0 ≤ a := by have := cost_twist_constant_pos d d; have := cost_twist_constant_pos d m; have := cost_twist_constant_pos d (26 * k + 1 + d); have := Frame.slope_pos d; rw [ha, coneLimitCostConstant, lensCostConstant]; positivity
  have defect : ∀ δ ∈ defects Y H D, IsDefect .univ δ := Set.forall_mem_insert.2 ⟨isDefect_field trivial, Set.forall_mem_image.2 fun _ _ => isDefect_support (Set.mem_univ _) _⟩
  choose F fine chi within using fun i : Fin (d + 1) => have l := i.is_le
    (isLimit_of (K := 26 * k) (U := 26 * k + 1 + d) (s := 26 * k + 1 + i) f am (moves Y H) m1 (((fin.preimage Subtype.val_injective.injOn).image _).insert _) defect p cures b angle
      (by positivity) (by norm_cast; omega) (by norm_cast; omega) (by push_cast; grw [l, ← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith)).exists_fine big am
        (slim.thick am bound.mem.1) defect pos long
  have same : E.obj.chi = ∑ i : Fin (d + 1), u.coeff i • op h (.X ^ (26 * k + 1 + i) * turned z m θ) E.obj.chi := by
    have : op h (u * (.X ^ (26 * k + 1) * turned z m θ)) E.obj.chi = op h 1 E.obj.chi :=
      sub_eq_zero.1 (by rw [← _root_.sub_apply, ← map_sub, inv, mul_comm, map_mul]; exact (congrArg (op h v) (op_chi am.nef E)).trans (map_zero _))
    rw [map_one, u.as_sum_range' _ deg, sum_mul, map_sum, _root_.sum_apply, sum_range] at this
    exact this.symm.trans (sum_congr rfl fun n _ => by rw [← Polynomial.smul_X_eq_monomial, smul_mul_assoc, map_smul, ← mul_assoc, ← pow_add, add_comm n.1]; rfl)
  have k1 : (1 : ℝ) ≤ k := by linarith only [long, d.cast_nonneg (α := ℝ)]
  obtain ⟨B0, ε0⟩ := bound.nonneg
  have ω0 := slim.nonneg; have s0 := size_nonneg h E
  rw [value, chi_eq_of_range (F := F) (u := (u.coeff ·)) (E := E) (am.smul (one_pos.trans_le k1)) fun g i => by
    rw [congrFun same g, Finset.sum_apply]; exact sum_congr rfl fun j _ => by rw [chi j g i]; rfl, map_sum]
  grw [abs_sum_le_sum_abs, ← large, mul_assoc, sum_mul]
  refine sum_le_sum fun i _ => ?_
  have w := ha ▸ within i
  rw [map_smul, smul_eq_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ((bound.le ((fine i).of_subset fun _ e => Dom.of_le (x := 1) e.nef e.congr k1) (slim.within (by exact am.nef) bound.mem a0 w)).trans ?_) (abs_nonneg _)
  grw [w.small]; linarith only [show 0 ≤ (3 + 2 * cost d 1) * a * B * size h E by positivity]

end FormsAsCovers.Summit.Fibres.Polytope
