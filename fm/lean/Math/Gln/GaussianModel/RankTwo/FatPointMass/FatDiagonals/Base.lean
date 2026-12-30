import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.Defs
import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.Base.Frame
import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.Base.BoundedDegree
import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.FrobeniusScaling.Main
import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.FrobeniusScaling.PaddingImage
import Gln.GaussianModel.RankTwo.Descent.DirectImage.AuxiliarySystems.DegreeAdditivity

noncomputable section
namespace RankTwoForms.Diagonals
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Varieties Filter Topology Descent.Image

theorem fatPointFilter_absorbed {K : Ground} {O : Origin K} {B u P} (p : (K.scaled u).Line P) :
    ∀ᶠ T in fatPointFilter O B u, (K.scaled u).Absorbed (T.frame.sys * P * O.power B.members u) T.frame.κ := by
  obtain ⟨F, f⟩ := (K.scaled u).exists_box (a := 1) (by simp)
  filter_upwards [eventually_countable_forall.2 fun m => fatPointFilter_line (O := O) (B := B) (p.mul (f.line.pow m))] with T h
  have v := O.line_power T.top B.members
  have x := (T.frame.line.mul p).mul v
  have o := x.over
  have k := T.frame.isPad.unit_pos
  refine Scale.absorbed_of_fits (fun ε e => ?_) f o k fun m => (hullIn_le (o.mul (f.even.over.pow m)) k (by positivity)).antisymm ?_
  · filter_upwards [eventually_all.2 fun i => eventually_sq_le ((K.scaled u).deg (T.frame.sys * P * O.power B.members u) i) e] with m l
    have c := ((h m).counts 1).hull (Λ := m ^ 2 / ε) (by positivity)
    have y := x.even.mul (f.even.pow m)
    rw [pow_one, mul_left_comm _ P, ← mul_assoc, ← mul_assoc] at c
    refine c.trans_le ((min_le_left ..).trans ((Nef.cls _).vol_le.trans ?_))
    simp only [degree_cls y.rational, y.deg_eq, Pi.add_apply, Pi.smul_apply, Pi.one_apply, Fin.prod_univ_two]
    rw [nsmul_one]
    linarith [(two_mul_le_add_sq _ _).trans (add_le_add (l 0) (l 1))]
  · rw [mul_assoc T.frame.sys, mul_right_comm]
    exact (T.frame.isPad.hullIn_box_pow f m).ge.trans (hullIn_le_mul (T.frame.line.over.mul (f.even.over.pow m)) (p.mul v).over k (by positivity))

variable {Ω : Lin} [Tensor Ω] [Complete Ω] (S : GenericSurface Ω) (u : ℕ → ℕ) {X : Sys Ω} {a r s ε Λ : ℝ}

theorem zoom_sys (s X) : (zoom S s).sysMap X = S.toSurf.sys ((S.act (.of s s)).sysMap X) := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  simp only [SitedFieldEmbedding.sysMap_sys]
  exact (S.toFun.sysMap_sys ..).symm

theorem zoom_injective (s) : Function.Injective (zoom S s).sysMap := fun X Y => by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨M, B, rfl⟩ := Y.exists_rep
  simp [sys_eq_iff, ← SitedFieldEmbedding.map_perm]

theorem over_zoom (x : X.Over S.const ⊤) (s) : ((zoom S s).sysMap X).Over S.surf.V.const S.surf.V.field :=
  zoom_sys S .. ▸ S.toSurf.over_sys (S.over_act.2 x)

theorem hull_zoom (x : X.Over S.const ⊤) (l : 0 ≤ Λ) : ((zoom S s).sysMap X).hull S.surf.V.const Λ = X.hull S.const Λ :=
  zoom_sys S .. ▸ (S.toSurf.hull_sys (S.over_act.2 x) l).trans S.hull_act

theorem surf_hull_zoom (x : X.Over S.const ⊤) (p : 0 < s) (a0 : 0 < a) (l : 0 ≤ Λ) :
    S.surf.V.hull ((zoom S s).sysMap X) (fun _ => s * a) (s ^ 2 * Λ) = s ^ 2 * S.hull X (fun _ => a) Λ :=
  zoom_sys S .. ▸ (S.toSurf.hull_eq (S.over_act.2 x) (fun _ => by positivity) (by positivity)).trans (S.hull_diagonal x p (fun _ => a0) l)

variable {S u} in
theorem exists_sysMap_eq_tilt_le {X} (x : ((ground S).scaled u).Rational X) (p : 0 < r) (h : ∑ i, ((ground S).scaled u).deg X i < ε * r) :
    ∃ Z : ℕ → Sys Ω, ∀ Λ ≥ 0, ∀ᶠ n in hyperfilter ℕ,
      (Z n).Over S.const ⊤ ∧ (zoom S (r * ((ground S).scaled u).unit n)).sysMap (Z n) = X n ∧ ∀ i, (S.height i).tilt (Z n) Λ ≤ ε := by
  let e := S.toSurf.family.scale u
  obtain ⟨Y, y⟩ := skolem.1 <| show ∀ᶠ n in hyperfilter ℕ, ∃ Y : Sys Ω, Y.Over S.const ⊤ ∧ X n = S.toFun.sysMap Y from
    x.over.mono fun n ⟨⟨N, k, a⟩, ⟨A, _, b⟩, z⟩ =>
      have e : X n = S.toFun.sysMap (sys N A) := (X n).sys_source.symm.trans ((congrArg₂ sys a b).symm.trans (S.toFun.sysMap_sys N A).symm)
      ⟨sys N A, Sys.over_sys.2 ⟨k, trivial, by simpa [e] using z⟩, e⟩
  have o : (S.variety.family.scale u).Over Y := y.mono fun _ h => h.1
  have eq : ∀ᶠ n in hyperfilter ℕ, X n = e.sys Y n := y.mono fun _ h => h.2
  have w := ((ground S).scaled u).unit_pos
  obtain ⟨z, d⟩ := S.rational_diagonal (𝓕 := S.variety.family.scale u) (𝓖 := Scale.scaled S (inv_pos.2 p)) (s := fun n => (r * ((ground S).scaled u).unit n)⁻¹)
    (fun _ => rfl) (fun _ => rfl) rfl (fun n => by rw [mul_inv]; exact (inv_mul_cancel_right₀ (w n).ne' _).symm) ((e.rational_iff o).1 (x.congr eq))
  rw [deg_congr eq, e.deg o] at h
  refine ⟨fun n => (S.act (.of (r * ((ground S).scaled u).unit n)⁻¹ (r * ((ground S).scaled u).unit n)⁻¹)).sysMap (Y n), fun Λ l => ?_⟩
  filter_upwards [y, eventually_all.2 fun i => z.over.eventually_tilt_le (Λ := Λ * r) (by positivity) <| (z.over.tilt_le_of_nat (z.tilt_le i) (by positivity)).trans_lt <|
    ((Finset.single_le_sum (fun _ _ => deg_nonneg ..) (Finset.mem_univ i)).trans d).trans_lt h] with n y t
  have q := mul_pos p (w n)
  simp only [mul_inv_cancel_right₀ p.ne'] at t
  refine ⟨S.over_act.2 y.1, ?_, t⟩
  generalize r * ((ground S).scaled u).unit n = s at q
  rw [zoom_sys, S.act_act_sys, show Member.of s⁻¹ s⁻¹ * .of s s = 1 by ext : 1 <;> simp [Leg.real_inv, funext_iff], S.act_one_sys]
  exact y.2.symm

def smallAxisMember (i : Fin 2) (n : ℕ) : Member := ⟨1, fun j => .real (((if j = i then 1 else 0) + 1 / (n + 1)) / (n + 1))⟩

theorem tendsto_smallAxisMember (i j) : Tendsto (fun n : ℕ => (n + 1) * (smallAxisMember i n).scale j) (hyperfilter ℕ) (𝓝 (if j = i then 1 else 0)) :=
  (add_zero (ite (j = i) 1 0 : ℝ) ▸ (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop).const_add _).congr fun n => by
    rw [Member.scale, smallAxisMember, Leg.coe_real (by positivity), mul_div_cancel₀ _ (by positivity)]

def axis (i : Fin 2) (n : ℕ) : Sys (Fun (ground S).k) := (zoom S (((ground S).scaled u).unit n)).sysMap (S.sys (smallAxisMember i n) ^ (n + 1))

theorem box_axis (i) : ((ground S).scaled u).Box (axis S u i) (Pi.single i 1) := by
  let w := (S.variety.family.scale u).unit
  have := S.even_members (𝓕 := S.variety.family.scale u) (a := Pi.single i 1) (m := fun n => smallAxisMember i n * .of (w n) (w n)) (fun _ => rfl)
    ((tendsto_add_atTop_nat 1).mono_left Nat.hyperfilter_le_atTop) fun j => Pi.single_apply i (1 : ℝ) j ▸ (tendsto_smallAxisMember i j).congr fun n => by
      have p : 0 < w n := unit_pos ..
      rw [Member.mul_scale, Member.scale_diag p, ← mul_assoc, mul_div_cancel_right₀ _ p.ne', Nat.cast_succ]
  refine ((S.toSurf.family.scale u).box (this.box (i := i) (by simp +contextual))).congr (.of_forall fun n => ?_)
  rw [axis, zoom_sys, map_pow, S.act_sys]; rfl

theorem exists_axes (x : ℕ) (x0 : 0 < x) (p : 0 < r) : ∃ F : ℕ → Sys Ω, S.variety.family.Box F (fun _ => x / r) ∧
    (∀ n, (zoom S (r * ((ground S).scaled u).unit n)).sysMap (F n) = ((axis S u 0 * axis S u 1) ^ x) n) ∧
    ∀ η > 0, ∀ᶠ n in hyperfilter ℕ, ∀ i, ∀ Λ ≥ 0, (S.height i).tilt (F n) Λ ≤ x / r + η := by
  let m (i n) := smallAxisMember i n * .of r⁻¹ r⁻¹
  have t (i j) : Tendsto (fun n => ((n + 1) * x : ℕ) * (m i n).scale j) (hyperfilter ℕ) (𝓝 (if j = i then x / r else 0)) := by
    convert (tendsto_smallAxisMember i j).mul_const (x / r) using 2
    · simp only [m, Member.mul_scale, Member.scale_diag (inv_pos.2 p)]; push_cast; ring
    · simp
  refine ⟨_, S.box_members (𝓕 := S.variety.family) (m := m) (k := fun _ n => (n + 1) * x) (fun _ => rfl)
    (fun _ => ((tendsto_add_atTop_nat 1).atTop_mul_const' x0).mono_left Nat.hyperfilter_le_atTop) fun i j => by simpa using t i j, fun n => ?_, fun η e => ?_⟩
  · have w := ((ground S).scaled u).unit_pos n
    have this (i) : (zoom S (r * ((ground S).scaled u).unit n)).sysMap (S.sys (m i n)) = (zoom S (((ground S).scaled u).unit n)).sysMap (S.sys (smallAxisMember i n)) := by
      generalize ((ground S).scaled u).unit n = s at w
      rw [zoom_sys, zoom_sys, S.act_sys, S.act_sys, mul_assoc]
      congr 3
      ext : 1 <;> simp [Leg.real_inv, Leg.real_mul p w, funext_iff]
    simp only [Fin.prod_univ_two, map_mul, map_pow, this, Pi.pow_apply, Pi.mul_apply, axis, mul_pow, pow_mul]
  · refine eventually_all.2 fun j => (((t 0 j).add (t 1 j)).eventually_le_const (u := x / r + η) (by fin_cases j <;> simpa)).mono fun n h Λ l => ?_
    have := S.tilt_prod (∑ i, .replicate ((n + 1) * x) (m i n)) j l
    simp only [Fin.sum_univ_two, S.prod_add, S.prod_replicate, Member.degree_add, Member.degree_replicate] at this
    simpa only [Fin.prod_univ_two] using this.trans h

theorem eventually_hull_le (p : 0 < a) (e : 0 < ε) : ∀ᶠ b in 𝓝 a, a < b → ∀ X : Sys Ω, X.Over S.const ⊤ → ∀ Λ ≥ 0,
    S.hull X (fun _ => b) Λ ≤ S.hull X (fun _ => a) Λ + ε * Λ := by
  have : Continuous fun b => (1 + (b - a) / a) ^ 2 := by fun_prop
  filter_upwards [(this.tendsto a).eventually_le_const (u := 1 + ε) (by simpa)] with b h lt X x Λ l
  obtain ⟨lo, hi⟩ : S.hull X _ Λ ∈ _ := hull_mem S.variety x p l
  have := (hull_add_le S.variety x p (sub_pos.2 lt) l).trans (mul_le_mul_of_nonneg_right h lo)
  rw [add_sub_cancel] at this
  simp only [GenericSurface.variety_hull] at this
  nlinarith

variable {S u}

theorem eventually_base (m : S.HasMass) (B : Ball) (top : Tendsto u (hyperfilter ℕ) atTop) (a0 : 0 < a) (e : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ t : ℕ → Finset (Sys Ω), ∀ᶠ T in fatPointFilter (origin m) B u, ∀ δ > 0, ∀ᶠ n in hyperfilter ℕ, ∀ (N A) (T₀ T₁ : Set Site),
      T₀.Countable → T₁.Countable → Disjoint T₀ T₁ → On T₁ N → On T₁ A →
      (zoom S (r * u n)).sysMap (sys N A) = sys (T.probe n).part (T.probe n).kernel * ((axis S u 0 * axis S u 1) ^ ⌈a * r⌉₊) n →
        ∃ O : Descent.Base S T₀ (t n) a ε, T₁ ⊆ O.T ∧ O.N = N ∧ O.κ = T.frame.κ n * r ^ 2 ∧ dist (N ⊓ O.A) (N ⊓ A) ≤ δ * exc N A := by
  have g : 0 < ε / 10 := by positivity
  have v := ((origin m).line_power top B.members).rational
  obtain ⟨η, η0, base⟩ := exists_base S a e
  obtain ⟨y, y0, lo⟩ := exists_le_frame v.over g
  obtain ⟨z, z0, hi⟩ := exists_frame_le v g
  have lim := tendsto_nat_ceil_mul_div_atTop a0.le
  filter_upwards [eventually_gt_atTop 0, lim (Metric.closedBall_mem_nhds a η0),
    ((lim.add (tendsto_id.const_div_atTop z)).mono_right (congrArg 𝓝 (add_zero a)).le).eventually (eventually_hull_le S a0 g),
    (tendsto_id.const_mul_atTop η0).eventually_gt_atTop (∑ i, (1 + ((ground S).scaled u).deg ((origin m).power B.members u) i))] with r r0 near cont large t
  let w := ((ground S).scaled u).unit
  have w0 (n) : 0 < w n := unit_pos ..
  have le : a ≤ ⌈a * r⌉₊ / r := (le_div_iff₀ r0).2 (Nat.le_ceil _)
  obtain ⟨F, box, axes, tilt⟩ := exists_axes S u ⌈a * r⌉₊ (by positivity) r0
  obtain ⟨η₁, p₁, add₁⟩ := exists_hull_add S.variety (a0.trans_le le) (div_pos y0 r0) g
  obtain ⟨η₂, p₂, add₂⟩ := exists_hull_add S.variety (a0.trans_le le) (div_pos z0 r0) g
  classical
  obtain ⟨P, p, hi⟩ := hi (fun n => (t n).image fun X => (zoom S (r * w n)).sysMap (F n * X)) (fun n => (r * w n) ^ 2 * (ε / 2)) fun n => by have := w0 n; positivity
  filter_upwards [fatPointFilter_absorbed p.line] with T ab δ d
  obtain ⟨τ, τ0, base⟩ := base δ d
  obtain ⟨Z, un⟩ := exists_sysMap_eq_tilt_le (ε := η) (T.frame.line.rational.mul v) r0
    (by simpa only [deg_mul T.frame.line.rational v, T.frame.isPad.box.even.deg_eq] using! large)
  filter_upwards [un τ τ0, lo T.frame.isPad, hi T.frame.isPad ab, box _ (lt_min η0 (lt_min p₁ p₂)), tilt η η0, top.eventually_ge_atTop 1]
    with n ⟨o, eq, low⟩ lo hi ⟨V, b, prod⟩ tilt one N A T₀ T₁ c₀ c₁ off oN oA h
  simp only [Variety.family_unit, mul_one] at b
  have k := T.frame.isPad.unit_pos n
  have := w0 n
  rw [show (u n : ℝ) = w n by simpa [w] using one, T.eq] at h
  refine base o low near (b.mono (by simp) (by simp)) (prod ▸ tilt) (by positivity) (fun X mem x Λ l => ?_) c₀ c₁ off oN oA
    (zoom_injective S _ (h.trans (by rw [prod, map_mul, eq, axes]; rfl)))
  have fx : (F n * X).Over S.const ⊤ := prod ▸ (Sys.Over.prod fun i _ => b.over i).mul x
  have scale {c} (p : 0 < c) := surf_hull_zoom S (s := r * w n) fx (by positivity) (div_pos p r0) l
  have cancel (c) : r * w n * (c / r) = c * w n := by field
  have same : (T.frame.sys n * (origin m).power B.members u n * (zoom S (r * w n)).sysMap (F n * X)).hull S.surf.V.const
      ((r * w n) ^ 2 * Λ * (T.frame.κ n / w n ^ 2)) / (T.frame.κ n / w n ^ 2) =
      (r * w n) ^ 2 * ((Z n * (F n * X)).hull S.const (Λ * (T.frame.κ n * r ^ 2)) / (T.frame.κ n * r ^ 2)) := by
    rw [← hull_zoom S (s := r * w n) (o.mul fx) (by positivity), map_mul _ (Z n), eq, Pi.mul_apply]
    field_simp
  simp only [cancel] at scale
  replace lo := (scale y0).ge.trans ((lo _ (over_zoom S fx _) _ (by positivity)).trans_eq (congrArg (· + _) same))
  replace hi := same.ge.trans ((hi _ (Finset.mem_image_of_mem _ mem) (over_zoom S fx _) _ (by positivity)).trans_eq (congrArg (· + _ + _) (scale z0)))
  simp only [mul_left_comm _ ((r * w n) ^ 2), ← mul_add, mul_le_mul_iff_right₀ (show 0 < (r * w n) ^ 2 by positivity)] at lo hi
  have h₁ := neg_le_of_abs_le (add₁ (b.mono (by simp) (by simp)) x l)
  have h₂ := le_of_abs_le (add₂ (b.mono (by simp) (by simp)) x l)
  have h₃ := hull_mono S.variety x a0 (le.trans (le_add_of_nonneg_right (div_pos y0 r0).le)) l
  simp only [prod, GenericSurface.variety_hull, id] at h₁ h₂ h₃ cont ⊢
  rw [abs_le]
  constructor <;> linarith [cont (le.trans_lt (lt_add_of_pos_right _ (div_pos z0 r0))) X x Λ l, mul_nonneg e.le l]

end RankTwoForms.Diagonals
