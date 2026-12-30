import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Curves.CongruentSubspaces
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Curves.BoundedShape
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Curves.Potential
import Gln.GaussianModel.AllRanks.Laplacian.ExactQuotient
import Gln.GaussianModel.AllRanks.Weight.Sections.Cells
noncomputable section
namespace FormsAsCovers.Blur.Curves
open Grand GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Set Filter Topology MeasureTheory
open Maass (Profile)
open Maass (Divisor Margin)
open FunField FunField.System
open Laplace (sat)
open scoped Pointwise

open Sections GaussianFoundations.Sheaf in
theorem zeros_self {Ω : Lin} [Tensor Ω] [Complete Ω] [Maass.IsRich Ω] {G : Maass.HaarGroup} {P : Type} [MulAction G P] [Maass.Points G P] {C : Maass.Curve Ω G P} [C.IsAdditive]
    {v : C.Var} {T} {α γ χ : Profile G} {y} (top : ∀ ⦃ι : Type⦄ [Finite ι] (A : Ω.Sub ι), v.field A) (t : T ∈ v.frames) (r : v.Rational y) (p : 0 < α.mass)
    (w : α.mass + α.mass ≤ T.width) (le : γ ≤ α) (h : Margin γ χ α) :
    StableZeros v (T.K 0) (T.K (α.about v.pt)) (T.K (α.about y)) (γ.mass * χ.mass / α.mass) χ.mass := by
  replace top : v.field = ⊤ := top_unique fun _ _ A _ => top A
  let _ := Maass.Slopes.world top
  have W : v.IsFunctionFieldOf := Maass.Slopes.functionFieldOfVariable top
  have z := Maass.Ideals.K_vanishes (γ := γ) W t (r.div α) (r.div χ) (fun u x a b => by
    obtain ⟨x, c, rfl⟩ := Divisor.about_pos.1 b
    rw [← mul_smul, C.about_smul_eq, C.about_smul_eq]; exact h u x a c) fun x _ => (C.smul_injective x).injOn
  have b := v.subbundle_kernel t α
  have n := v.const_K_zero t
  have l := K_lt (T := T) (E := α.about v.pt) (by simpa) (by simp; linarith)
  have deg := (W.divisorDegree_div (r.div χ)).trans (χ.mass_about y)
  refine .mono (fun Y => hasZeros_len W b n l (v.const_K t (r.div α)) (W.div_nonneg (χ.about y)) (sup_K_eq r w) ?_) b n l le_rfl deg.le
  have i := sheaf_mono (W.neutral_iff.2 n).1 (T.K_le (γ.about v.pt))
  have j := sheaf_mono (W.bdl_iff.2 (v.subbundle_kernel t γ)) (T.K_anti (Divisor.about_mono le v.pt))
  refine le_trans ?_ (len_anti_right (sup_le (sup_le (j.trans le_sup_left) z) le_sup_right) (by simp [sat_ideal]))
  rw [Sheaf.len, ← sup_assoc, sup_eq_left.2 i, height_sheaf_sup_ideal (W.div_nonneg _) (W.bdl_iff.2 (v.subbundle_kernel t γ)), height_sheaf_sup_ideal (W.div_nonneg _) (W.neutral_iff.2 n).1, deg,
    T.rk_K_of_le (by simp; linarith), T.rk_K_of_le (by simp; linarith), T.rk_K_of_le (by simp; linarith [Divisor.mass_mono le])]
  simp only [Divisor.mass_about, Divisor.mass_zero]; apply le_of_eq; field

variable {E E' : Type} [VField E] [VField E'] {n : ℕ} [NeZero n] {F : FunField (lin E) (FarGroup n)} {T : Maass.Frame F.K (FarGroup n) F.P}
  {α ψ ψ' : Profile (FarGroup n)} {η δ τ C f : ℝ} {B K : Set (V n)}

omit [NeZero n] in
theorem eventually_le_trap {S : F.System} {b : 𝒪 E} {m D s ε : ℝ} (l : ran (b : E) ≤ S.N) (z : S.Zeros (ran (b : E)) m D) (g : C(F.Space, ℝ))
    (o : ∀ x, s ≤ g x → S.OntoAt b x) (p : 0 < ε) : ∀ᶠ k in atTop, m - ε ≤ (cap l k).trap {x | g x ≤ s} := by
  obtain ⟨τ, q, e⟩ := exists_pos_mul_lt p D
  filter_upwards [(tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).eventually (S.eventually_exponent_le l (isClosed_le continuous_const g.2) o q)] with k h
  exact le_trans (by linarith) ((sub_le_cap_innerMass l k z q).trans ((cap l k).capturedWeight_mono fun x i => le_of_not_ge fun j => (h x j).not_ge i))

theorem excess_shift_le_drift (y : F.VPoint E') (p : 0 < α.mass) (w : α.mass ≤ T.width) (a u) :
    exc (y.K T (α.about (shift (a + u)))) (y.K T (α.about (shift a))) ≤ drift α u * (T.unit * α.mass) := by
  have l := rk_mono (le_inf (y.K_anti (T := T) (le_sup_right (a := α.about (shift a)) (b := α.about (shift (a + u))))) (y.K_anti (T := T) le_sup_left))
  have e := rk_sup_add_inf (y.K T (α.about (shift (a + u)))) (y.K T (α.about (shift a)))
  simp only [exc, y.rk_K, mass_sup p, Divisor.mass_about, max_eq_left (sub_nonneg.2 w)] at l e ⊢
  have := T.unit_pos
  linear_combination l + e + T.unit * le_max_left (T.width - (1 + drift α u) * α.mass) 0

variable [F.Line]

def plus (y : F.VPoint E') (a : V n) : F.VPoint E' := (F.affine 1 (F.tor (shift a))).point y

@[simp] theorem plus_hom (y : F.VPoint E') (a) : (plus y a).hom = y.hom := rfl
theorem plus_pt (t : T ∈ F.var.frames) (y : F.VPoint E') (a) : (plus y a).pt (T.K (α.about F.var.pt)) = y.K T (α.about (shift a)) := by
  change y.pt ((F.affine _ _).emb _) = _
  rw [affine_apply, F.var.val_K _ t, VPoint.K, Divisor.about_about, Translates.smul_eq (shift a) F.var.pt, add_comm]; simp
theorem emb_origin (t : T ∈ F.var.frames) (ψ) : F.emb ((F.point 0).K T ψ) = T.K (ψ.about 0) := by rw [VPoint.K, emb_point, F.var.val_K _ t]; rfl

variable (T) in
def lat (ψ : Profile (FarGroup n)) : 𝒪 E := sat ((F.point 0).K T ψ)

theorem drift_mul_le_exc_point_zero (t : T ∈ F.var.frames) (p : 0 < α.mass) (w : 2 * α.mass ≤ T.width) (a u) :
    drift α u * (T.unit * α.mass) ≤ exc ((F.point 0).K T (α.about (shift a))) ((F.point 0).K T (α.about (shift (a + u)))) := by
  have sub (ψ φ : Profile (FarGroup n)) : (F.point 0).K T ψ ⊓ (F.point 0).K T φ ≤ (F.point 0).K T (ψ ⊔ φ) := F.emb.le_iff.1 <| by
    suffices T.K (ψ.about 0 ⊔ φ.about 0) ≤ T.K ((ψ ⊔ φ).about 0) by simpa [emb_origin t, T.K_sup]
    refine T.K_anti (Divisor.le_def.2 fun x => (le_or_gt ((ψ ⊔ φ).about 0 x) 0).elim (·.trans (Divisor.nonneg ..)) fun h => ?_)
    obtain ⟨g, -, rfl⟩ := Divisor.about_pos.1 h; simp
  have l := rk_mono (sub (α.about (shift a)) (α.about (shift (a + u))))
  have e := rk_sup_add_inf ((F.point 0).K T (α.about (shift a))) ((F.point 0).K T (α.about (shift (a + u))))
  simp only [exc, VPoint.rk_K, mass_sup p, Divisor.mass_about] at l e ⊢
  rw [max_eq_left (by nlinarith [drift_le (α := α) u])] at l e ⊢
  linarith

variable [HasPure E] [F.Closed]

theorem plus_space (y : F.VPoint E') (a) : (plus y a).space = Ball.tor (X := F.Space) a + y.space :=
  ((F.affine ..).space_point y).trans (Ball.shift_eq (X := F.Space) (F.tor (shift a)) _)
theorem tor_eq (a : V n) : Ball.tor (X := F.Space) a = (plus (F.point 0) a).space := ((F.affine ..).space_point _).symm

variable (t : T ∈ F.var.frames) (p : 0 < α.mass) (l : α.mass ≤ T.width)

omit [HasPure E] [F.Closed] in
theorem lat_le (ψ) : ran (lat T ψ : E) ≤ (cell t p l).N := by
  rw [← F.emb.le_iff, lat, Laplace.ran_sat, emb_origin t, cell_N, F.emb_down (F.var.const_K_zero t)]; exact T.K_le _

theorem onto_lat {a x} (le : ψ ≤ (T.width / α.mass - 1) • α.about (shift a)) (h : ∀ u ∈ tsupport (α ∘ shift) - tsupport (α ∘ shift), Ball.tor (X := F.Space) (a + u) ≠ x) :
    (cell t p l).OntoAt (lat T ψ) x := by
  let c : Laplace.Cell F := ⟨T, (T.width / α.mass - 1) • α.about (shift a), α, t, p, by simp [(one_le_div p).2 l]; field⟩
  refine squeeze_zero (fun _ => tail_nonneg _ _ (lat_le t p l ψ)) (fun _ => tail_le_of_dvd _ _ ⟨lat T c.ψ, 𝒪.ext ?_⟩) (c.onto (x := x) ?_)
  · exact ((ran_le_idem (Laplace.sat_idem _)).1 (by rw [Laplace.Cell.lattice, Laplace.ran_sat, Laplace.ran_sat]; exact VPoint.K_anti _ le)).symm
  rintro ⟨_, ⟨g, i, k, j, rfl⟩, e⟩
  obtain ⟨g, rfl⟩ := shift.surjective g
  obtain ⟨k, rfl⟩ := shift.surjective k
  have supp : tsupport (α ∘ shift) = shift ⁻¹' tsupport α := tsupport_comp_eq_preimage ..
  have sub : tsupport c.ψ ⊆ (· * shift (-a)) ⁻¹' tsupport α :=
    closure_minimal (fun x h => subset_tsupport _ fun e => h (by simp_all [c])) ((isClosed_tsupport _).preimage (by fun_prop))
  refine h (k + -a - -g) (sub_mem_sub (supp.ge (sub j)) (supp.ge i)) (.trans ?_ e)
  rw [show a + (k + -a - -g) = g + k by abel, tor_eq, plus, Aut.space_point]; simp

variable (S : Shape α δ C) (w : 2 * α.mass ≤ T.width) (q : 0 < δ) (q' : δ ≤ 1)
include w q q'

theorem exists_weight (a) (g : C(F.Space, ℝ)) (pos : ∀ x, 0 ≤ g x) (big : ∀ u, drift α u ≤ δ → τ ≤ g (Ball.tor (X := F.Space) (a + u))) (pτ : 0 < τ) (pη : 0 ≤ η) :
    ∃ u : F.Weight, u.sys = .single (cell t p l) 1 ∧ (∀ x, 0 ≤ u x) ∧ (∀ x, (cell t p l).tail (lat T (α.about (shift a))) η x ≤ 1 - δ → u x ≤ η) ∧
      u.upper (-g) ≤ -(τ / 2) * (δ * S.χ.mass / 4) := by
  obtain ⟨b, trim⟩ := (cell t p l).exists_trims (lat_le t p l (α.about (shift a))) (τ := 1 - δ) (by linarith) (by linarith)
  have pχ : 0 < S.χ.mass := S.χ.mass_nonneg.lt_of_ne fun e => p.not_ge (by simpa [← e] using S.thick)
  have top : F.emb (cell t p l).N = T.K 0 := F.emb_down (F.var.const_K_zero t)
  have z := zeros_self (fun _ _ => F.field) t (F.rational_zero.smul (shift a)) p (by linarith) S.le S.margin
  rw [← top, ← Divisor.about_about, ← emb_origin t, ← Laplace.ran_sat (VPoint.K ..)] at z
  have zeros : (cell t p l).Zeros (ran (b : E)) (δ * S.χ.mass / 2) S.χ.mass :=
    (z _ (F.const_emb _) (F.emb.mono trim.le)).mono (cell t p l).bdl (F.const_emb _) (cell t p l).lt (F.const_emb _) le_rfl (by
      have a := (div_le_iff₀ (cell t p l).unit_pos).2 trim.exc_le
      have b := (le_div_iff₀ p).2 S.most
      simp only [System.unit, cell_B, lat] at a
      simp only [Emb.excess_hom_eq, Emb.rk_eq]; linear_combination S.χ.mass * (a + b)) le_rfl
  have onto (x) (h : -(τ / 2) ≤ (-g) x) : (cell t p l).OntoAt b x := by
    obtain ⟨r, le, lim⟩ : ∃ r ≤ 1 - δ, Tendsto ((cell t p l).tail (lat T (α.about (shift a))) · x) atTop (𝓝 r) := by
      obtain ⟨u, rfl⟩ | out := em (∃ u : V n, Ball.tor (X := F.Space) (a + u) = x)
      · have far : δ ≤ drift α u := le_of_not_ge fun k => by rw [ContinuousMap.neg_apply] at h; linarith [big u k]
        rw [tor_eq]
        refine ⟨_, sub_le_sub_left (far.trans ((le_div_iff₀ (cell t p l).unit_pos).2 ?_)) 1, tendsto_tail ..⟩
        rw [cell_unit, cell_B, plus_pt t]
        exact (drift_mul_le_exc_point_zero t p w a u).trans_eq (congrArg (exc · _) (Laplace.ran_sat _).symm)
      refine ⟨0, by linarith, onto_lat t p l (a := a) (Divisor.le_def.2 fun x => ?_) fun u _ e => out ⟨u, e⟩⟩
      exact le_mul_of_one_le_left (Divisor.nonneg ..) (le_max_of_le_left (by linarith [(le_div_iff₀ p).2 w]))
    have := (lim.sub_const (1 - δ)).max (tendsto_const_nhds (x := 0))
    rw [max_eq_right (sub_nonpos.2 le)] at this
    exact this.congr' ((eventually_ge_atTop 0).mono fun _ k => (trim.tail x k).symm)
  obtain ⟨k, trap, high⟩ := ((eventually_le_trap trim.le zeros (-g) onto (ε := δ * S.χ.mass / 4) (by positivity)).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop η)).exists
  refine ⟨cap trim.le k, rfl, cap_nonneg _ k, fun x h => ?_, ?_⟩
  · have := ((cell t p l).exponent_sub_mem b x pη (t := k + 1) (by linarith)).2
    rw [trim.tail x pη, max_eq_right (sub_nonpos.2 h), mul_zero, sub_nonpos] at this
    exact this.trans (exponent_le ..)
  simpa only [zero_mul, zero_add] using (cap trim.le k).upper_le_of_le_innerMass (g := -g) (M := 0) (fun x => neg_nonpos.2 (pos x)) (by linarith) (le_trans (by linarith) trap) le_rfl le_rfl

omit w q q' in
theorem exists_reference (a : V n) : ∃ u : ℕ → F.Weight, (∀ k, (u k).sys = .single (cell t p l) 1) ∧ ∀ g : C(F.Space, ℝ),
    (∀ u ∈ tsupport (α ∘ shift) - tsupport (α ∘ shift), g (Ball.tor (X := F.Space) (a + u)) = 0) → ∀ ε > 0, ∀ᶠ k in atTop, (u k).upper g ≤ ε := by
  let ψ := (T.width / α.mass - 1) • α.about (shift a)
  have mass : ψ.mass = T.width - α.mass := by simp [ψ, (one_le_div p).2 l]; field
  refine ⟨cap (lat_le t p l ψ), fun _ => rfl, fun g z ε e => ?_⟩
  obtain ⟨s, pos, small⟩ := exists_pos_mul_lt e (2 * (‖g‖ + 1) + ψ.mass)
  have ps : 0 < min s 1 := by positivity
  obtain ⟨D, zeros⟩ := exists_zeros_cell (ψ := ψ) t p l F.rational_zero (by linarith) pos
  rw [← emb_origin t, down_emb, ← Laplace.ran_sat (VPoint.K ..)] at zeros
  filter_upwards [eventually_le_trap (s := min s 1) (lat_le t p l ψ) zeros g (fun x h => onto_lat t p l le_rfl fun u m e => by linarith [e ▸ z u m]) pos] with k h
  refine (CappedLatticeSystems.Weight.upper_le_of_le_innerMass _ (M := ‖g‖ + 1) (d := ψ.mass) (fun x => by linarith [g.apply_le_norm x]) (by simp) h (by rw [cap_deg, deg_cell_eq, mass]) (by positivity)).trans ?_
  nlinarith [min_le_left s 1, ψ.mass_nonneg]

include t p in
theorem schwarz [P : Fact (0 < η)] (d : Disc F.Space K f τ) {y : F.VPoint E'} (e : y.space = d.e) (sub : (B + S.Q) - (B + S.Q) ⊆ K) (pC : 0 < C) (long : 32 * C ^ 2 * η ≤ δ * τ) :
    TranslateVolumeLe B (C * ((32 * C / δ + 1) * T.width))
      {a | ¬Inside η (3 * δ * (T.unit * α.mass)) (linEmb y.hom.toOpHom ((F.point 0).K T (α.about (shift a)))) (y.K T (α.about (shift a)))} := by
  classical
  have l : α.mass ≤ T.width := by linarith
  have pW := p.trans_le l
  have pη := P.out
  have pτ := d.pos
  have := T.unit_pos
  have nonneg : S.φ.Nonneg := fun u => (S.range u).1
  refine S.translateVolumeLe_of_separated p (by positivity) fun z s mem bad sep => ?_
  replace bad (a) (m : a ∈ s) (u) (h : S.φ u ≠ 0) : (cell t p l).tail (lat T (α.about (shift (z + a)))) η (Ball.tor (X := F.Space) (z + a + u) + d.e) ≤ 1 - δ := by
    rw [← e, ← plus_space, tail_space, cell_B, plus_pt t, cell_unit, sub_le_sub_iff_left, le_div_iff₀ (by positivity)]
    refine le_of_not_ge fun k => bad a m ?_
    rw [← Laplace.ran_sat ((F.point 0).K ..), linEmb_ran]
    refine ((Inside.of_proj (ε := δ * (T.unit * α.mass)) (by rw [← map_mul, Laplace.sat_idem]) ((div_le_iff₀' pη).2 ?_)).trans (.of_excess_le₂ (excess_shift_le_drift y p l (z + a) u))).mono
      (by linear_combination T.unit * α.mass * S.near u h)
    simpa [lenQuot, lat] using lenQuot_le_add (Y := (⊥ : (lin E).Sub Unit)) (b := 0) (ε := δ * (T.unit * α.mass)) pη.le fun r i => ((rksQuot_mono _ _ i.2).trans k).trans (by simp)
  have value {a b u} (i : a ∈ s) (j : b ∈ s) (k : u ∈ S.Q) : d.pot S.φ (z + a) (Ball.tor (X := F.Space) (z + b + u)) = τ * S.φ (z + b + u - (z + a)) :=
    d.value _ _ fun (x : V n) h => sub ⟨_, add_mem_add (mem a i) (S.mem (z + b + u + x - (z + a)) h), _, add_mem_add (mem b j) k, by dsimp only; abel⟩
  obtain rfl | ⟨b, j⟩ := s.eq_empty_or_nonempty
  · rw [Finset.card_empty, Nat.cast_zero, zero_mul]; positivity
  obtain ⟨u, sys, upper⟩ := exists_reference t p l (z + b)
  obtain ⟨ε, pε, eε⟩ : ∃ ε > 0, ε * (32 * C) = δ * τ * α.mass := ⟨_, by positivity, div_mul_cancel₀ _ (by positivity)⟩
  obtain ⟨k, small⟩ := ((eventually_all_finset (s.erase b)).2 fun a i => upper (d.pot S.φ (z + a)) (fun u m => by
    obtain ⟨ne, i⟩ := Finset.mem_erase.1 i
    exact (value i j (S.poles m)).trans (mul_eq_zero_of_right _ (by_contra fun h => sep i j ne ⟨_, S.poles m, _, S.mem _ h, by dsimp only; abel⟩))) ε pε).exists
  have deg : (u k).deg ≤ T.width := by rw [CappedLatticeSystems.Weight.deg, sys, CappedLatticeSystems.degree_single]; simpa using (deg_cell_eq t p l).trans_le (sub_le_self _ p.le)
  have sum := (Finset.card_nsmul_le_sum (s.erase b) _ (2 * ε) fun a m => ?_).trans <|
    (d.sum_le (φ := S.φ) S.range S.mem sub (fun a i => mem a (Finset.mem_of_mem_erase i)) (sep.mono (by simp)) z (F.laplacian.Δ (u k).fn)).trans
      (mul_le_mul_of_nonneg_right (Laplace.Setting.norm_Δ (Ω := Laplace.setting F) (CappedLatticeSystems.deg_fn deg)) pτ.le)
  · have : (s.erase b).card * α.mass ≤ 32 * C * T.width / δ := (le_div_iff₀ q).2 <| le_of_mul_le_mul_right
      (by rw [nsmul_eq_mul] at sum; linear_combination 16 * C * sum - (s.erase b).card * eε) pτ
    rw [← Finset.card_erase_add_one j, Nat.cast_succ]; linear_combination this + l
  have i := Finset.mem_of_mem_erase m
  obtain ⟨x, sys', pos, low, trap⟩ := exists_weight t p l S w q q' (z + a) (d.pot S.φ (z + a)) (d.potential_nonneg₂ nonneg _)
    (fun u h => ((value i i (S.mem u (by simp [S.one u h]))).trans (by rw [add_sub_cancel_left, S.one u h, mul_one])).ge) pτ pη.le
  have fit : F.laplacian.Δ (x.fn - (u k).fn) _ ≤ _ :=
    Laplace.Setting.Δ_le (Ω := Laplace.setting F) (CappedLatticeSystems.bound_sub (sys'.trans (sys k).symm) le_rfl fun _ => le_rfl) (-d.pot S.φ (z + a))
  have jensen : F.laplacian.Δ x.fn (d.pot S.φ (z + a)) ≤ C * α.mass * η := by
    refine (d.jensen x.mem_domain S.φ _).trans_le ((sub_le_self _ (bumpMean_pos (X := F.Space) nonneg _ _ pos)).trans ?_)
    refine (integral_mono_of_nonneg (g := fun u : V n => S.φ u * η) (.of_forall fun u => mul_nonneg (nonneg u) (pos _)) (S.φ.integrable.mul_const _) (.of_forall fun (u : V n) => ?_)).trans
      ((integral_mul_const ..).trans_le (mul_le_mul_of_nonneg_right S.integral_le pη.le))
    by_cases h : S.φ u = 0
    exacts [(mul_eq_zero_of_left h _).trans_le (by simp [h]), mul_le_mul_of_nonneg_left (low _ (bad a i u h)) (nonneg u)]
  simp only [map_sub, map_neg, neg_neg, sub_apply] at fit
  have a₁ : C * α.mass * η ≤ ε := le_of_mul_le_mul_right (by linear_combination (α.mass * long - eε) / 32) pC
  have a₂ : 4 * ε ≤ τ / 2 * (δ * S.χ.mass / 4) := le_of_mul_le_mul_right (by linear_combination (eε + δ * τ * S.thick) / 8) pC
  exact le_abs.2 (.inr (by linarith [small a m]))

end FormsAsCovers.Blur.Curves
