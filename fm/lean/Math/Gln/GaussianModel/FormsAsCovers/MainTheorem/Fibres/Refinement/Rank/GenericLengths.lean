import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Rank.DensityBrackets
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.UniformModulus
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.JetAction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.BoxRanks

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Filter Topology Products Products.Rough Prime.Yoneda Finset
open Grand.Limit (Divisors IsConvex)
open Model.Over (Flat)
open Transport (IsAmple)
open scoped NNReal

variable {P F ι : Type} [OpField F] [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {J : Site ↪ Site} {a b h o Φ z z' : Deg H} {e r s η : ℝ}
  {E : Y.Sheaf H} {L : Flat fun _ => E.M} [Consts Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {K V W : GradedSubmodules (moved J L)} {𝒰 : Ultrafilter ι} {m p : ι → ℝ} {n : ℕ}

local notation "𝐭" => twists Φ z z'

def part (V : GradedSubmodules (moved J L)) : Generic.Part (moved J L) := ⟨V.1, fun a b x _ => V.2 a b x⟩

variable (J L) in
theorem hasRows_moved : FormsAsCovers.Rate.Fast.HasRows (moved J L) := fun a => (inferInstance : Finite' Y.flat.C ((moved J L).obj a)).1

local notation "𝐟" => hasRows_moved J L

omit [NeZero d] in
theorem gauge_ex {M : Type} [AddCommGroup M] [Module Fᵐᵒᵖ M] (A B : Submodule Fᵐᵒᵖ M) : (Grand.ParametrisedFamilies.gauge Fᵐᵒᵖ A B).toReal = ex A B := congrArg _ (Transport.Frame.gauge_eq A B)

variable (T V b r) in
def HasRate : Prop := Grows (fun v => dm (V.1 (b + T.deg v))) r

theorem defect_part_le (𝔸 : Axes (Y.all.deg H) d) (a) : Robustness.Ranks.koszulHomologyLength₃ 𝔸 ((part V).sp (part K) 𝐟) a ≤ submoduleKoszulLength 𝔸.cen 𝔸.h (GradedSubmodules.map (GradedSubmodules.proj K) V) a := by
  have : HasLengths ((part V).mod (part K)) := fun a => ⟨Generic.Part.finite_mod _ _ 𝐟 a⟩
  let q : (part K).quot ⟶ GradedSubmodules.quot K := GrMod.homMk (fun _ => CategoryTheory.CategoryStruct.id _) fun a b x _ => ModuleCat.hom_ext <| Submodule.linearMap_qext _ <|
    congr(($((part K).proj.comm a b x)).hom).symm.trans congr(($((GradedSubmodules.proj K).comm a b x)).hom)
  exact (Prime.Split.koszulLength_spaces_le 𝔸 _ a).trans_eq ((koszulDefect_map_of_injective (z := 𝔸.cen) 𝔸.mem (CategoryTheory.CategoryStruct.comp (Generic.Part.ι _) q) (fun _ => Subtype.val_injective) ⊤ a).symm.trans
    (congrArg (submoduleKoszulLength _ _ · a) (GradedSubmodules.ext fun _ => Submodule.map_subtype_top _)))

variable (h Φ z z' m p) in
abbrev long (i : ι) : Deg H := h + twists Φ z z' (m i, m i + p i, m i)

variable (𝒰 m p) in
structure IsRay : Prop where
  pos (i : ι) : 0 < m i ∧ 0 < p i
  top : Tendsto (fun i => (m i, p i)) 𝒰 (atTop.curry atTop)

variable (ray : IsRay 𝒰 m p)
include ray

def IsRay.weight (i : ι) : ℝ≥0 := ⟨(p i * m i)⁻¹, (inv_pos.2 (mul_pos (ray.pos i).2 (ray.pos i).1)).le⟩

theorem IsRay.eventually {q : ℝ → ℝ → Prop} (k : ∀ᶠ m in atTop, ∀ᶠ p in atTop, q m p) : ∀ᶠ i in 𝒰, q (m i) (p i) := ray.top.eventually ((eventually_curry_iff (p := fun x : ℝ × ℝ => q x.1 x.2)).2 k)

theorem IsRay.le_iff {i} : ray.weight i * r ≤ s ↔ r ≤ s * (p i * m i) := inv_mul_le_iff₀' (mul_pos (ray.pos i).2 (ray.pos i).1)

theorem IsRay.fits (t : ℕ) {R : ℕ} (l : 2 * t + 1 ≤ R) : ∀ᶠ i in 𝒰, Fits R (m i) (p i) (t * m i, t * (m i + p i), t * m i) :=
  (ray.eventually (.of_forall eventually_ge_atTop)).mono fun i k => by
    obtain ⟨x, y⟩ := ray.pos i
    refine ⟨by refine ⟨?_, ?_, ?_⟩ <;> dsimp <;> positivity, le_mul_of_one_le_left (by positivity) (by norm_cast; omega), ?_, ?_⟩ <;> dsimp only <;> grw [← l]
    exacts [by grw [k]; push_cast; linarith, by push_cast; linarith [show 0 ≤ t * m i by positivity]]

theorem IsRay.tendsto {f} (k : IsArea f e r) (t : ℕ) : Tendsto (fun i => ray.weight i * f (t * m i, t * (m i + p i), t * m i)) 𝒰 (𝓝 (r * (t ^ 2 * (1 + e)))) := by
  have small : Tendsto (fun i => m i / p i) 𝒰 (𝓝 0) := tendsto_def.2 fun _ k => ray.eventually (.of_forall fun m => (tendsto_const_nhds (x := m)).div_atTop tendsto_id k)
  refine Tendsto.congr_dist (by simpa using (small.add_const 1).mul_const (r * (t ^ 2 * (1 + e))) : Tendsto (fun i => (m i / p i + 1) * (r * (t ^ 2 * (1 + e)))) _ _)
    (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε pos => ?_)
  filter_upwards [ray.eventually (k _ ε pos), ray.fits t le_rfl] with i k fits
  obtain ⟨x, y⟩ := ray.pos i
  refine mem_closedBall_zero_iff.2 (le_of_eq_of_le ?_ (ray.le_iff.2 (k _ fits)))
  rw [Real.norm_eq_abs, abs_dist, Real.dist_eq]; nth_rw 2 [← NNReal.abs_eq]; rw [← abs_mul, abs_sub_comm, show (ray.weight i : ℝ) = (p i * m i)⁻¹ from rfl]
  exact congrArg _ (by dsimp only [degree]; field_simp)

variable (fit : IsFit L T) (slant : Slant X Φ.1 z.1 z'.1 e) (legs : AreLegs z z' T) (tors : ∀ ⦃a : Deg H⦄, IsConvex a.1 → K.1 a = T.generic (L := L) ⊥ a)
include fit slant legs tors

theorem areThin (am : IsAmple (Y.all.rich H) h) (c : IsConvex o.1) : AreThin 𝐟 o 𝒰 (long h Φ z z' m p) ray.weight (part K) := fun N => by
  have line := slant.twist (u := 1) zero_le_one
  obtain ⟨n, top⟩ : ∃ n : ℕ, n • h - o ∈ (Y.all.rich H).nef := let ⟨c, k⟩ := exists_dom am o
    ⟨⌈c⌉₊, Nat.cast_smul_eq_nsmul ℝ _ h ▸ (k.of_le am.nef (Nat.le_ceil c)).2⟩
  obtain ⟨μ, μ0, ν, lim, le, thin⟩ := exists_modulus line (add_pos_of_pos_of_nonneg one_pos (mul_nonneg slant.nonneg zero_le_one)) (a := h) am.nef fit.thick fit.big
    (isTorsion J L T E.regular fit.thick fit.big line legs tors fit.null).1 (N + n)
  refine ⟨μ, μ0.le, ν, lim, le, (ray.eventually (thin.mono fun _ k => (eventually_ge_atTop _).mono k)).mono fun i thin b x y => ?_⟩
  rw [show h + twists (𝐭 1) z z' (m i, p i, 0) = long h Φ z z' m p i by ext; simp [twists]; ring] at thin
  obtain ⟨size, thin⟩ := thin (b + o) (Lat.conv (Divisors.add_mem x c) (by ext; simp; ring)) (Lat.conv (Divisors.add_mem y (Divisors.add_mem top (Divisors.smul_mem n.cast_nonneg
    (slant.isConvex (u := (m i, m i + p i, m i)) ⟨(ray.pos i).1.le, (add_pos (ray.pos i).1 (ray.pos i).2).le, (ray.pos i).1.le⟩)))) (by ext; simp; ring))
  refine ⟨ray.le_iff.2 (((Generic.Part.len_subquotient_eq ..).trans (gauge_ex ..)).trans_le size), ?_⟩
  rintro _ g δ ⟨f, s, sec, unit, rfl⟩ deg dom
  obtain rfl : f = g := DirectSum.degree_eq_of_mem_mem (Y.all.deg H) (Tests.Filtration.of_mem ..) deg fun z => (unit.map Y.fn).ne_zero (by
    rw [← Tests.Filtration.value_of (F := Y.all) (g := f) sec, z, map_zero, map_zero])
  refine ray.le_iff.2 (le_of_eq_of_le ?_ (((thin δ).mono dom s sec unit).trans (mul_assoc ..).ge))
  rw [Generic.Part.len_subquotient_eq, Generic.Part.rank_act _ (by simpa using deg), reached, add_sub_right_comm, ex_of_le le_top, gauge_ex, gauge_ex]
  change ex ⊤ (K.1 _) - ex (Submodule.map _ ⊤) (K.1 _) = _
  rw [ex_of_le le_top, ex_eq' (Submodule.map _ _), Submodule.map_top]; ring

variable (pole : ∃ k : ℕ, ∃ s ∈ Y.all.sec (twists Φ z z' (-1, k, k)), IsUnit s)
include pole

omit ray in
theorem HasRate.hasRank (t : HasRate b r T V) (c : IsConvex b.1) : HasRank r 𝐭 b V := fun u pos => by
  have null := isTorsion J L T E.regular fit.thick fit.big slant legs tors fit.null
  have rate : Rate (fun u => dm (V.1 (b + 𝐭 u))) r := t.congr fun v => by
    obtain ⟨n, φ, k⟩ := legs v.1 v.2
    exact congrArg (· / _) (dim_eq_of_unit_twist V (k.trans (by ext; simp [twists, whole_apply]))).symm
  have step {a g : Deg H} {s y w} (c : IsConvex a.1) (p : 0 ≤ w) (i : s ∈ Y.all.sec g) (j : y ∈ Y.all.sec ↑(𝐭 w - g)) (unit : IsUnit (y * s)) : dm (V.1 a) ≤ dm (V.1 (a + g)) + dm (K.1 a) := by
    have inj := (null.injects slant p (sub_add_cancel (𝐭 w) g ▸ Y.all.mul j i) unit).inj (a := a) c rfl
    refine (ex_triangle ..).trans (add_le_add ((ex_map ((moved J L).act a (a + g) (Y.all.of g s)).hom _ ⊥).ge.trans (dim_submodule_mono (Submodule.map_le_iff_le_comap.2 fun _ m => GradedSubmodules.act_mem V m ..)))
      (dim_submodule_mono fun v m => (Submodule.Quotient.mk_eq_zero _).1 (inj ((congrArg (K.1 _).mkQ (a₂ := 0) ?_).trans (map_zero _).symm))))
    rw [Tests.Filtration.of_mul j i (sub_add_cancel ..), ← (moved J L).act_comp (b := a + g) (by simpa using Tests.Filtration.of_mem ..)]
    exact (congrArg ((moved J L).act _ (a + 𝐭 w) (Y.all.of (𝐭 w - g) y)).hom m).trans (map_zero _)
  obtain ⟨k, s, sec, unit⟩ := pole
  have power (n : ℕ) : s ^ n ∈ Y.all.sec ↑(n • 𝐭 (-1, k, k)) := by
    induction n with
    | zero => rw [pow_zero, zero_smul]; exact Y.all.one le_rfl
    | succ n ih => rw [pow_succ, succ_nsmul]; exact Y.all.mul ih sec
  obtain ⟨⟨n, l⟩, y, mem, inv⟩ := And.intro (exists_nat_ge (u.1 ⊔ u.2.1 ⊔ u.2.2)) (Y.exists_central (slant.isConvex pos))
  simp only [sup_le_iff] at l
  obtain ⟨x, rest, more⟩ := Y.exists_central (slant.isConvex (sub_nonneg.2 (show u ≤ ((n : ℝ), (n : ℝ), (n : ℝ)) from ⟨l.1.1, l.1.2, l.2⟩)))
  have whole (v : ℕ × ℕ) := slant.isConvex (u := (0, v.1, v.2)) (by simp [Prod.le_def])
  have late : Tendsto (· + (n * k + n, n * k + n)) atTop atTop := tendsto_atTop_mono (fun _ => le_self_add) tendsto_id
  have one : Tendsto (fun i : ℕ => (i + (n * k + n) : ℕ) / (i : ℝ)) atTop (𝓝 1) := by simpa using (tendsto_natCast_div_add_atTop (n * k + n : ℝ)).inv₀ one_ne_zero
  have high := ((rate.comp late).mul (((one.comp tendsto_fst).mul (one.comp tendsto_snd)).mono_left prod_atTop_atTop_eq.ge)).add (null.null (a := b + 𝐭 u) (Divisors.add_mem c (slant.isConvex pos)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (sub_zero r ▸ rate.sub (null.null c)) (by simpa only [mul_one, add_zero] using high) (.of_forall fun v => ?_) ?_
  · dsimp only; grw [step (a := b + _) (Divisors.add_mem c (whole v)) pos mem (Y.all.one (by simp)) (by simpa), add_div, add_sub_cancel_right]
  filter_upwards [eventually_ge_atTop (1, 1)] with v ⟨(v₁ : 0 < v.1), (v₂ : 0 < v.2)⟩
  grw [step (a := b + _ + 𝐭 u) (w := (0, n * k + n, n * k + n)) (g := 𝐭 (((0, n * k + n, n * k + n) : ℝ × ℝ × ℝ) - u)) (Divisors.add_mem (Divisors.add_mem c (whole v)) (slant.isConvex pos))
    ⟨le_rfl, by dsimp; positivity, by dsimp; positivity⟩ (Lat.sec_of (Y.all.mul (power n) rest) (by ext; simp [twists]; ring)) (by rwa [map_sub, sub_sub_cancel]) (inv.mul ((unit.pow n).mul more)),
    show b + 𝐭 (0, v.1, v.2) + 𝐭 u + 𝐭 (((0, n * k + n, n * k + n) : ℝ × ℝ × ℝ) - u) = b + 𝐭 (0, (v.1 + (n * k + n) : ℕ), (v.2 + (n * k + n) : ℕ)) by ext; simp [twists]; ring, add_right_comm b]
  exact le_of_eq (by dsimp only [Function.comp, id, Prod.fst_add, Prod.snd_add]; field_simp)

theorem tendsto_gap (x : HasRate (a + n • h) r T (V ⊔ W)) (y : HasRate (a + n • h) s T W) (le : K ≤ W) (c : IsConvex (a + n • h).1) :
    Tendsto (fun i => ray.weight i * ex (V.1 (n • long h Φ z z' m p i + a)) (W.1 _)) 𝒰 (𝓝 ((r - s) * (n ^ 2 * (1 + e)))) := by
  have null := isTorsion J L T E.regular fit.thick fit.big slant legs tors fit.null
  obtain ⟨_, full⟩ := null.full slant c
  convert ray.tendsto ((null.areas slant c full (y.hasRank fit slant legs tors pole c) fun _ _ => le _).2.sub
    (null.areas slant c full (x.hasRank fit slant legs tors pole c) fun _ _ => le_sup_of_le_right (le _)).2) n using 3 with i
  · rw [show n • long h Φ z z' m p i + a = a + n • h + 𝐭 (n * m i, n * (m i + p i), n * m i) by ext; simp [twists]; ring, Pi.sub_apply, ex_eq', ex_of_le le_top, ex_of_le le_top]
    exact (sub_sub_sub_cancel_left ..).symm
  ring

omit ray fit slant legs tors pole

irreducible_def slantCount (d R : ℕ) : ℕ := (exists_defect_map_proj_le d (2 * R + 3)).choose
irreducible_def longTwistFlawConstantCost (d R : ℕ) : ℝ := (exists_defect_map_proj_le d (2 * R + 3)).choose_spec.choose

omit [NeZero d] in
theorem longTwistFlawConstantCost_pos (R) : 0 < longTwistFlawConstantCost d R := longTwistFlawConstantCost_def d R ▸ (exists_defect_map_proj_le ..).choose_spec.choose_spec.1

include ray fit slant legs tors pole in
theorem eventually_weight_mul_defect_le (R : ℕ) (small : e ≤ 2) (c : IsConvex o.1) (ch : IsConvex h.1) {x : Fin (d + 1) → Subring.center Y.Ring}
    (div : Lat.Divides Y x h (d • h.1)) (rates : ∀ j : ℕ, ∃ r, HasRate (o + j • h) r T V) (pos : 0 < η)
    (flaws : ∀ j ≤ slantCount d R, ∃ r ≤ η, Grows (fun v => submoduleKoszulLength (Y.all.cen h <| x ·) h V (o + j • h + T.deg v)) r) (am : ∀ i, IsAmple (Y.all.rich H) (long h Φ z z' m p i)) :
    ∀ᶠ i in 𝒰, ∀ t ∈ Icc 1 R, ray.weight i * Robustness.Ranks.koszulHomologyLength₃ (am i).axes ((part V).sp (part K) 𝐟) (t • long h Φ z z' m p i + o) ≤ longTwistFlawConstantCost d R * (2 * η) := by
  have main := (exists_defect_map_proj_le d (2 * R + 3)).choose_spec.choose_spec.2 (N := V) slant (small.trans (by norm_cast; omega)) (isTorsion J L T E.regular fit.thick fit.big slant legs tors fit.null) c ch div
    (fun j => (rates j).imp fun _ k => k.hasRank fit slant legs tors pole (Divisors.add_mem c (nsmul_mem (S := cone H) ch j)))
    (fun j l => (flaws j (slantCount_def d R ▸ l)).imp fun _ => .imp_right fun k => k.congr fun v => by
      obtain ⟨_, _, k⟩ := legs v.1 v.2
      exact congrArg (· / _) (defect_eq_of_unit_twist _ _ (k.trans (by ext; simp [twists, whole_apply]))).symm) pos.le (lt_two_mul_self pos)
  refine (Icc 1 R).eventually_all.2 fun t l => ?_
  rw [mem_Icc] at l
  filter_upwards [ray.eventually main, ray.fits 1 (R := 2 * R + 3) (by omega), ray.fits t (R := 2 * R + 3) (by omega)] with i main x y
  rw [ray.le_iff, longTwistFlawConstantCost_def]
  exact (defect_part_le ..).trans (le_of_eq_of_le (congrArg _ (by ext; simp [twists]; ring)) (main x y t (by omega) (am i).axes (by simp)))

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
