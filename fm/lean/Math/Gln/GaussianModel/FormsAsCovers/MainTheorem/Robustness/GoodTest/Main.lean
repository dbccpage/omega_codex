import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.GoodTest.NearlyFinite
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Statement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.ProductWithLine.TranslatedBounds

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Good
open Filter Topology Summit.Main _root_.FormsAsCovers.Summit.Joint Far.Short
open Real (exp exp_pos)
open Grand (resGL frank)
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Cover.Model (Special)
open FormsAsCovers.Summit.Fibres (polars)
open FormsAsCovers.Summit.Transport (IsAmple Dom cost cost_twist_constant_pos)
open FormsAsCovers.Summit.Exact (Pulls)

variable {G : Given} {C : Choices G} [C.HasGrids] {a : Choices.signs} {Λ : Subgroup (Special G.n)} {H : (convex (C.T.P × ℝ)).Convex}

abbrev scale (s : ℝ) (b : Bool) (z : Deg H) : Robustness.Scale ℕ H where
  l := atTop
  N i := i + 1
  top := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  𝒵 i := {((i + 1 : ℝ) • z).1}
  t i := prime C s b H (i + 1)

variable (C a Λ) in
structure IsBase (s c K : ℝ) (Z : C.T.P × ℝ → ℝ) : Prop where
  nonneg : 0 ≤ Z
  round : IsConvex (K • Z - ExactTestTheory.half C.classes.far.Z c ∘ spot C s - C.classes.far.Z ∘ spot C s)
  flat : IsConvex fun y => Z y - (C.classes.far.Z ((spot C s y).1, 0) + 2 * c * |(spot C s y).2|)
  point : IsConvex (Z - FormsAsCovers.Near.Line.pt ∘ spot C s)
  above : IsConvex (K • Z - ((walls (C.shortWing a) s).sum + pencils (C.shortWing a)))
  fixed : ∀ g ∈ Λ, Z ∘ turn C g = Z ∧ C.classes.far.Z ∘ spot C s ∘ turn C g = C.classes.far.Z ∘ spot C s

variable (C a Λ) in
structure IsEquation (s ε : ℝ) (j : ℕ) (Z z : C.T.P × ℝ → ℝ) : Prop where
  lies : ∃ y ≥ (0 : ℝ), z ∈ Set.Icc 0 (y • (core (C.shortWing a) s [] j)⁺)
  small : (convex _).Dominates (ε • Z) z
  fixed : ∀ g ∈ Λ, z ∘ turn C g = z

variable (C Λ) in
def Receives (X : Summit.Model (C.T.P × ℝ) (dim C.total.line)) : Prop := ∀ g ∈ Λ, ∃ (f : C.total.line.EventualHom X (· ∘ turn C g)) (κ : _), ∀ᶠ n in atTop, f.change n = κ

theorem IsEquation.has {s ε j Z} {z : Deg H} (k : IsEquation C a Λ s ε j Z z) {g} (m : g ∈ Λ) (b i) :
    ExactTestTheory.Has H ((scale s b z).𝒵 i) (ExactTestTheory.strict (C.T.moved C.k · |>.chain.z) C.classes.V j ∘ spot C s ∘ turn C g) := by
  obtain ⟨y, y0, z0, l⟩ := k.lies
  have N0 : (0 : ℝ) ≤ i + 1 := by positivity
  refine ⟨_, rfl, smul_nonneg N0 z0, _, mul_nonneg N0 y0, fun p => (mul_le_mul_of_nonneg_left (((congrFun (k.fixed g m) p).ge.trans (l _)).trans
    (mul_le_mul_of_nonneg_left (sup_le_sup_right ?_ 0) y0)) N0).trans (mul_assoc ..).ge⟩
  change _ ≤ ExactTestTheory.strict _ _ j (spot C s (turn C g p))
  generalize turn C g p = p
  have e : (C.T.moved C.k (spot C s p).1).chain.z = C.fast p.1 := Summit.Exact.scale_z.trans (Infinity.Pole.legs_det (C.pr p.1)).1.symm
  have : 0 ≤ j * C.fast p.1 := mul_nonneg j.cast_nonneg ((C.shortWing a).grid.first.nonneg p)
  change C.classes.V (spot C s p).1 - (max (spot C s p).2 0 + 0) - j • C.fast p.1 ≤ _
  rw [ExactTestTheory.strict, e, nsmul_eq_mul]
  exact le_min (by linarith only [this, le_max_left (spot C s p).2 0]) (by linarith only [le_max_right (spot C s p).2 0])

set_option maxHeartbeats 6400000 in
theorem exists_good (long : IsSound (C.oneFactorWithLines a)) (short : IsSound (C.shortWing a)) (five : HasFive (C.oneFactorWithLines a)) (s : ℚ) (b : Bool) [Countable Λ] :
    ∃ slack : ℝ, ∃ U, IsConvex U ∧ ∃ A > 0, ∀ᶠ ε in 𝓝[>] 0, ∃ β ∈ moves C Λ, β ⊆ turn C '' Λ ∧ ∀ ⦃X⦄, Receives C Λ X → ∀ ⦃c⦄, ExactTestTheory.IsSloped C.classes.far.Z c → ∀ K > 0, ∀ Δ > 0,
    ∀ᶠ j in atTop, ∀ᶠ H in polars _, ∀ ⦃F : Robustness.Factor X⦄ ⦃h Z z : Deg H⦄, F.slack = slack → F.moves = moves C Λ → (∀ W ∈ F.𝓦, IsConvex W ∧ 0 ≤ W) → C.total.line.IsBig H.1 →
    (∀ g ∈ Λ, ∀ u, u ∘ turn C g ∈ Deg H ↔ u ∈ Deg H) → IsAmple (X.self.all.rich H) h → 0 ≤ h.1 → IsConvex (h.1 - U) → IsBase C a Λ s c K Z → IsEquation C a Λ s ε j Z z →
    (∀ N > (0 : ℝ), (ε * N) • Z.1 - N • z.1 ∈ F.bases) → F.IsGood (scale s b z) h Z β A Δ ε := by
  obtain ⟨l₁, l₂, l₃⟩ := least_base short s
  obtain ⟨δ, δ0, U, cU, R, R1, bound⟩ := five.single long short s b l₁ l₂ l₃
  obtain ⟨L, L0, narrow⟩ := ExactTestTheory.exists_narrow (dim C.total.line)
  have pulls := pulls_spot s short; have cH := C.classes.far.convex; have cW := convex_wall C; have B0 := C.classes.far.pos; have R0 := one_pos.trans_le R1
  have c₁ := cost_twist_constant_pos (dim C.total.line) 1; have c₂ := cost_twist_constant_pos (dim C.total.line) (dim C.total.line)
  obtain ⟨S, rich, full⟩ := ExactTestTheory.hasFull (d := dim C.total.line) (C.classes.far.exact b) B0 short.costs pulls cH cW
  obtain ⟨_, walled⟩ := ((C.classes.far.deep b).lower short.costs).walled
  refine ⟨δ⁻¹, δ⁻¹ • U + C.classes.far.H ∘ spot C s, (cU.const_mul (inv_pos.2 δ0).le).add (pulls cH),
    (dim C.total.line + 1) * cost (dim C.total.line) (dim C.total.line) * (L * (C.classes.far.B * 1 ^ (frank G.n - 1 + 1))), by positivity, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT δ0, Ioc_mem_nhdsGT (inv_pos.2 (one_pos.trans_le (Hecke.one_le_supportFrameCostConst (dim C.total.line)))), Ioc_mem_nhdsGT one_pos] with ε ⟨ε0, ε₁⟩ ⟨_, ε₂⟩ ⟨_, ε₃⟩
  obtain ⟨B, -, drift⟩ := ExactTestTheory.exists_linear (Q := C.T.P × ℝ) (d := dim C.total.line) (C.classes.calm b) short.costs cH cW le_rfl (div_pos ε0 L0)
  refine ⟨_, image_mem_map (((tendsto_inv Λ).eventually drift).and (mem_inf_of_right (mem_principal_self _))), Set.image_mono fun _ => And.right, fun X receives c sloped K K0 Δ Δ0 => ?_⟩
  have turns {g} (m : g ∈ Λ) : Pulls (turn C g) := fun _ => (receives g m).choose.isPull.convex
  obtain ⟨⟨Δ₁, p₁, own⟩, Δ₂, p₂, steady⟩ := And.intro (narrow K K0.le (C.classes.far.B * 1 ^ (frank G.n - 1 + 1)) (by positivity)) (narrow K K0.le _ (div_pos ε0 L0))
  obtain ⟨M, M0, hM⟩ : ∃ M > 0, δ * M = R * K := ⟨R * K / δ, by positivity, by field_simp⟩
  filter_upwards [ExactTestTheory.eventually_ends (Q := C.T.P × ℝ) walled (lt_min p₁ (half_pos p₂)),
    bound (Δ / ((dim C.total.line + 1) * cost (dim C.total.line) (dim C.total.line) * (M * cost (dim C.total.line) 1))) (by positivity)] with j ends bound
  have moved {g} (m : g ∈ Λ) : Summit.Exact.Slope.Moved (C.T.moved C.k) (resGL G.n g⁻¹.toGL) (spot C s) (spot C s ∘ turn C g) :=
    ⟨pulls, pulls.comp (turns m), fun _ => takes_place _ s _, fun _ => rfl⟩
  have each (g : Λ) : ∀ᶠ H in polars (C.T.P × ℝ), ∀ k : resGL G.n g.1⁻¹.toGL ∈ (⟨_, drift⟩ : (𝓝 (1 : GL _ _)).sets).1, H ∈ (k (Grand.restrictScalarsGL_mem _ _) (moved g.2)).choose :=
    eventually_all.2 fun k => ExactTestTheory.polars_le (k (Grand.restrictScalarsGL_mem _ _) (moved g.2)).choose_spec.1
  filter_upwards [eventually_countable_forall.2 fun g : Λ => ends (hasEnds s short (turns g.2) b), bound.boundary δ0 (by positivity), own pulls cW sloped, steady pulls cW sloped,
    ExactTestTheory.polars_le rich, eventually_countable_forall.2 each, eventually_imp_distrib_left.2 (eventually_finite (Λ := Λ) s short b)]
    with H ends bound own steady rich each finite F h Z z slack eq zeros big keeps am h0 dom base k bases
  have N1 (i : ℕ) : (1 : ℝ) ≤ i + 1 := by simp
  have N0 (i : ℕ) := i.cast_add_one_pos (α := ℝ)
  have top := (scale s b z).top
  have cZ : IsConvex Z.1 := ((base.above.add l₁.1).const_mul (inv_pos.2 K0).le).congr fun _ => by dsimp; field_simp; ring
  have small {h : Deg H} (cv : IsConvex h.1) (i : ℕ) {y} (l : ε ≤ y) : Dom (X.self.all.rich H) (y • (h + (i + 1 : ℝ) • Z)) ((i + 1 : ℝ) • z) :=
    Dom.more (Y := X.self) (h := (i + 1 : ℝ) • Z) (smul_comm (i + 1 : ℝ) ε Z ▸ Dom.smul (A := X.self.all.rich H) (h := ε • Z) (g := z) k.small (N0 i).le) (cZ.const_mul (N0 i).le)
      (by rwa [add_sub_cancel_right]) (ε0.le.trans l) l
  have z0 (i : ℕ) : 0 ≤ ((i + 1 : ℝ) • z).1 := smul_nonneg (N0 i).le k.lies.choose_spec.2.1
  have slender {X : Summit.Model _ (dim C.total.line)} {h} (am : IsAmple (X.self.all.rich H) h) :
      ExactTestTheory.IsSlender X (spot C s) C.classes.far.Z c K h Z (scale s b z).N (scale s b z).𝒵 := ⟨N1, am, base.round, base.flat, fun i _ e => (small am.nef i ε₃).congr (one_smul ..) (Subtype.ext e).symm⟩
  have fine {h} (am : IsAmple (X.self.all.rich H) h) (i : ℕ) : IsAmple (X.self.all.rich H) (h + (i + 1 : ℝ) • Z) ∧
      Transport.AreSmall X.self ((scale s b z).𝒵 i) ((Hecke.supportFrameCostConst (dim C.total.line))⁻¹ • (h + (i + 1 : ℝ) • Z)) :=
    ⟨am.add (cZ.const_mul (N0 i).le), forall_eq.2 ⟨z0 i, _, rfl, small am.nef i ε₂⟩⟩
  have fits {h p : Deg H} {i : ℕ} {u} (am : IsAmple (X.self.all.rich H) h) (cv : IsConvex (p.1 - (h + (i + 1 : ℝ) • Z).1 - (i + 1 : ℝ) • C.classes.far.Z ∘ spot C s))
      (l : IsConvex (h.1 - u)) := ExactTestTheory.above (u := u) (fine am i).1 cv (pulls cW) (N1 i) le_rfl ((l.add (cZ.const_mul (N0 i).le)).congr fun _ => by dsimp; ring)
  have round : IsConvex (h.1 - C.classes.far.H ∘ spot C s) := (dom.add (cU.const_mul (inv_pos.2 δ0).le)).congr fun _ => by dsimp; ring
  have first := @ends 1; have has := k.has Λ.one_mem b
  simp only [OneMemClass.coe_one, turn_one, Function.comp_id] at first has
  have deep := (own (t := (scale s b z).t) (slender (X := C.total.line) am) fun p cv => ⟨.of_thin (B := 0) fun _ _ =>
    Eventually.mono (full C.total.line (l := atTop) (H := fun _ => H) le_rfl (.of_forall fun i => ⟨rich, (fits am (cv i) round).1, N1 i, (fits am (cv i) round).2⟩)) fun _ k _ _ _ _ _ e =>
      (k (ExactTestTheory.Belongs.along e)).trans (by simp), fun _ e => let ⟨_, l, k⟩ := first (X := C.total.line) top has e fun i => fits am (cv i) round
        (k.isLinear fun _ _ => Layers.abs_limit_le).mono (l.trans (min_le_left ..))⟩).deep (fine am)
  have edge ⦃W⦄ ⦃u : Deg H⦄ (cv : IsConvex W) (W0 : 0 ≤ W) (more : IsConvex (u.1 - δ⁻¹ • W)) : Transport.Deep C.total.line atTop (H := fun _ => H) (scale s b z).t
      (fun i => insert W ((scale s b z).𝒵 i)) (fun i : ℕ => h + u + (i + 1 : ℝ) • Z) (Δ / ((dim C.total.line + 1) * cost (dim C.total.line) (dim C.total.line))) := by
    obtain ⟨y, -, l⟩ := k.lies
    have := Far.Spare.deep_smul (bound big (l := atTop) (N := fun i : ℕ => (i + 1) / M) (𝒵 := (scale s b z).𝒵) (h := h) (b := M • Z) (K := M • z.1) (c := M * y)
      (fun i => ⟨by positivity, by rw [smul_smul, div_mul_cancel₀ _ M0.ne']; rfl⟩) (top.atTop_div_const M0) am h0 (smul_nonneg M0.le base.nonneg)
      (((dom.add (pulls cH)).const_mul δ0.le).congr fun _ => by dsimp; field_simp; ring) ((base.above.const_mul R0.le).congr fun _ => by dsimp; rw [← mul_assoc δ, hM]; ring)
      ⟨smul_nonneg M0.le l.1, (smul_le_smul_of_nonneg_left l.2 M0.le).trans (mul_smul ..).ge⟩
      (Dom.more (Y := X.self) (h := M • Z) (h' := M • Z) (Z := M • z) (smul_comm M ε Z ▸ Dom.smul (A := X.self.all.rich H) (h := ε • Z) (g := z) k.small M0.le) (cZ.const_mul M0.le)
        (by simp) δ0.le ε₁) cv W0 more) M0
    convert this using 2 with i i
    · rw [Pick.test_eq _ rfl rfl]; exact ((smul_smul ..).trans (congrArg (· • _) (mul_div_cancel₀ _ M0.ne'))).symm
    · rw [smul_smul, div_mul_cancel₀ _ M0.ne']
    · field_simp
  have val {g} (m : g ∈ Λ) : (ExactTestTheory.relabel (turn C g) h).1 = h.1 ∘ turn C g := congrArg Subtype.val (dite_eq_left ((keeps g m _).2 h.2))
  have bounded {g} (m : g ∈ Λ) : F.IsBounded (scale s b z) (ExactTestTheory.relabel (turn C g) h) Z (fun i => ExactTestTheory.moved (turn C g) ((scale s b z).t i))
      ((dim C.total.line + 1) * cost (dim C.total.line) (dim C.total.line) * (L * (C.classes.far.B * 1 ^ (frank G.n - 1 + 1)))) Δ := by
    obtain ⟨f, κ, same⟩ := receives g m
    have stays (i : ℕ) : ∀ y ∈ (scale s b z).𝒵 i, y ∘ turn C g = y := forall_eq.2 (congrArg ((i + 1 : ℝ) • ·) (k.fixed g m))
    refine ⟨Far.Spare.deep_moved f same (keeps g m) deep (by positivity) (fine am · |>.1) (fun i => (cZ.const_mul le_rfl).congr fun p => ?_)
      fun i y e => (stays i y e).symm ▸ e, fun W i y y0 u _ more => ?_⟩
    · have := congrFun (base.fixed g m).1 p; dsimp at this ⊢; rw [val m, this]; dsimp; ring
    rw [← mul_div_cancel₀ Δ (show (dim C.total.line + 1) * cost (dim C.total.line) (dim C.total.line) ≠ 0 by positivity)]
    exact Far.Spare.boundary_moved f same (keeps g m) (ρ' := turn C g⁻¹) (fun _ => (turns (inv_mem m) ·)) (by simp) (by positivity) (inv_pos.2 δ0).le am ⟨cZ, (base.fixed g m).1⟩
      (fun i => ⟨(N0 i).le, stays i⟩) edge ((zeros W i).1.const_mul y0.le) (smul_nonneg y0.le (zeros W i).2) (slack ▸ more)
  have one : ExactTestTheory.relabel (H := H) id = id := funext fun g => dite_eq_left g.2
  refine {
    small := .of_forall fun i => ⟨Set.finite_singleton _, forall_eq.2 ⟨z0 i, _, rfl, by simpa only [zero_add, smul_smul] using small (h := 0) (convex _).Convex.zero_mem i le_rfl⟩⟩
    full := ⟨K * (C.classes.far.B * 1 ^ (frank G.n - 1 + 1)), ?_⟩
    own := by simpa only [turn_one, ExactTestTheory.moved, one] using! bounded Λ.one_mem
    moved := Set.forall_mem_image.2 fun _ m => bounded m.2
    steady := Set.forall_mem_image.2 fun g ⟨near, m⟩ => ?_
    whole := .of_forall fun i => ⟨i + 1, (Nat.cast_succ i).symm⟩
    few := ⟨1, .of_forall fun i => ⟨by simp, forall_eq.2 (bases _ (N0 i))⟩⟩
    finite := fun X' _ u ν y am large y0 fast => eq ▸ finite (fun g m => ⟨turns m, (base.fixed g m).2⟩) K0 cZ base.above top X' am large base.nonneg y0 fast }
  · refine Eventually.mono (full X (l := atTop) (H := fun _ => H) (N := fun i : ℕ => (i + 1) / K) le_rfl (((top.atTop_div_const K0).eventually_ge_atTop 1).mono fun i l =>
      ⟨rich, (fine am i).1, l, (round.add (cZ.const_mul (N0 i).le)).congr fun _ => by dsimp; ring, (IsConvex.add (show IsConvex h.1 from am.nef) ((base.round.add (pulls
        (Divisors.sup_mem cW (Divisors.add_mem (Line.isConvex_fst (Line.isConvex_middle cW)) (Line.isConvex_snd c)) : IsConvex (ExactTestTheory.half _ c)))).const_mul (zero_le_one.trans l))).congr
          fun _ => by dsimp [ExactTestTheory.half]; field_simp; ring⟩)) fun i k _ _ _ _ E e => ?_
    grw [mul_assoc K, ← k e, ← abs_of_pos K0, ← abs_mul, abs_of_pos K0]
    exact (congrArg abs ((mul_assoc ..).symm.trans (congrArg (· * _) (mul_div_cancel₀ _ K0.ne')))).ge
  have ch : IsConvex (ExactTestTheory.relabel (turn C g) h).1 := val m ▸ turns m (show IsConvex h.1 from am.nef)
  have r₁ : IsConvex ((h + ExactTestTheory.relabel (turn C g) h).1 - C.classes.far.H ∘ spot C s) := (round.add ch).congr fun _ => by dsimp; ring
  have r₂ : IsConvex ((h + ExactTestTheory.relabel (turn C g) h).1 - C.classes.far.H ∘ spot C s ∘ turn C g) := ((turns m round).add (show IsConvex h.1 from am.nef)).congr fun _ => by dsimp; rw [val m]; dsimp; ring
  refine mul_div_cancel₀ ε L0.ne' ▸ (steady (slender (am.add ch)) fun p cv => ?_).deep (fine (am.add ch))
  have f₁ (i) := fits (am.add ch) (cv i) r₁; have f₂ (i) := fits (am.add ch) (cv i) r₂
  rw [← (base.fixed g m).2] at f₂
  refine ⟨.of_thin (B := B) fun θ i => ((near (Grand.restrictScalarsGL_mem _ _) (moved m)).choose_spec.2 X (H := fun _ => H) top (.of_forall fun i => ⟨each ⟨g, m⟩ near, keeps g m, (f₁ i).1,
    (((cv i).add (show IsConvex (h + ExactTestTheory.relabel (turn C g) h).1 from (am.add ch).nef)).add ((base.point.add (pulls cW)).const_mul (N0 i).le)).congr fun _ => by dsimp; ring, by rintro _ (rfl | rfl); exacts [(f₁ i).2, (f₂ i).2]⟩)
      (θ * 2) ⟨mul_pos i.1 two_pos, (le_div_iff₀ two_pos).1 i.2⟩).mono fun _ k _ _ _ _ _ e => mul_div_cancel_right₀ θ two_ne_zero ▸ k (ExactTestTheory.Belongs.along e), fun _ e => ?_⟩
  obtain ⟨⟨_, u, x⟩, _, v, y⟩ := And.intro (first top has e f₁) (ends ⟨g, m⟩ top (k.has m b) e f₂)
  have same (N) : prime C s b H N - ExactTestTheory.moved (turn C g) (prime C s b H N) = N • (prime C s b H 1 - ExactTestTheory.moved (turn C g) (prime C s b H 1)) := by
    ext; simp [ExactTestTheory.exact, ExactTestTheory.moved, mul_sub]
  simp only [fun i : ℕ => same (i + 1)]
  refine ((x.sub y).isLinear fun F c h => ?_).mono (by linarith only [u, v, min_le_right Δ₁ (Δ₂ / 2)])
  rw [prime, ExactTestTheory.exact, one_smul]
  exact ExactTestTheory.abs_sub_moved_le (keeps g m) (h.mono fun j h => by rwa [← Summit.Exact.Class.pull_poly, Summit.Exact.Class.pull_pull])

end FormsAsCovers.Summit.Robustness.Good
