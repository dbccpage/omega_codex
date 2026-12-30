import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.GoodTest.SlightBases
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Degrees.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FactorSteps.StableDegrees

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

variable {G : Given} {C : Choices G} [C.HasGrids] {a : Choices.signs} {Λ : Subgroup (Special G.n)}

variable (a) in
def Decides {X : Summit.Model C.T.P (dim C.total)} (F : Robustness.Factor X.line) (𝓘 : Set (C.T.P × ℝ → ℝ)) (s : ℝ) : Prop :=
  ∃ K > (0 : ℕ), ∃ r > 0, ∃ t > (0 : ℚ), ∃ M ∈ 𝓘, (∀ x, M x = M (x.1, 0)) ∧ ∃ m : ℝ, ∀ α > 0, ∃ (J : ℕ) (𝓣 : Finset ℚ), (∀ t ∈ 𝓣, (t : ℝ) ∈ Set.Icc 0 1) ∧ ∃ δ > 0, ∃ ε > (0 : ℝ),
    ∀ᶠ j in atTop, ∃ᶠ H : (convex _).Convex in polars _, majorant ≤ H.1 ∧ ∃ Q h : Deg H, Q.1 = F.Q j ∧ IsAmple (X.line.self.all.rich H) h ∧ h.1 ∈ Set.Icc majorant (m • majorant) ∧
    ∀ σ > 0, ∃ Z₀ : Deg H, IsSlight F.bases 𝓘 t σ M Z₀ ∧ ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ᶠ l in atTop, ∀ ⦃Z z : Deg H⦄, Z.1 ∈ F.bases → IsConvex (Z - Z₀).1 → Z₀.1 ≤ Z.1 →
      (∃ y ≥ (0 : ℝ), z.1 ∈ Set.Icc 0 (y • (core (C.shortWing a) s [] l)⁺)) → (ε • Z - z).1 ∈ F.bases → IsConvex (ε • Z + z).1 →
        ∀ (b) ⦃ω⦄, Tendsto ω (𝓝[>] 0) (𝓝 0) → ∀ᶠ θ in 𝓝[>] 0, Degrees.Decided F (scale s b z) (c • h) Q Z J 𝓣 K δ θ α r ω

variable (C) in
structure AreBases (𝓑 : Set (C.T.P × ℝ → ℝ)) : Prop where
  convex {Z} : Z ∈ 𝓑 → IsConvex Z
  fixed {Z} : Z ∈ 𝓑 → ∀ g, Z ∘ turn C g = Z
  mix {Z W} {x y : ℝ} : Z ∈ 𝓑 → W ∈ 𝓑 → 0 < x → 0 < y → x • Z + y • W ∈ 𝓑

omit [C.HasGrids] in
theorem areBases {d} {X : Summit.Model (C.T.P × ℝ) d} (R : Diagonal.True.Footed C.𝓖 X fun g : Unit → _ => turn C (g ())) :
    AreBases C {Z | (R.Comes Z ∧ ∃ a > (0 : ℝ), R.size ≤ a • Z) ∧ R.IsInner Z} := by
  refine ⟨(·.1.1.convex), fun k g => k.1.1.fixed fun _ => g, ?_⟩
  rintro Z W x y ⟨⟨-, u, u0, p⟩, i⟩ ⟨⟨-, v, v0, q⟩, j⟩ x0 y0
  have k := (i.smul x0.le).add (j.smul y0.le)
  refine ⟨⟨k.comes, (x / u + y / v)⁻¹, by positivity, (le_inv_smul_iff_of_pos (by positivity)).2 ?_⟩, k⟩
  rw [add_smul, div_eq_mul_inv, div_eq_mul_inv, mul_smul, mul_smul]
  exact add_le_add (smul_le_smul_of_nonneg_left ((inv_smul_le_iff_of_pos u0).2 p) x0.le) (smul_le_smul_of_nonneg_left ((inv_smul_le_iff_of_pos v0).2 q) y0.le)

theorem IsBase.more {s c K Z W} (h : IsBase C a Λ s c K Z) (K0 : 0 ≤ K) (cv : IsConvex (W - Z)) (le : Z ≤ W) (fixed : ∀ g, W ∘ turn C g = W) : IsBase C a Λ s c K W :=
  ⟨h.nonneg.trans le, (h.round.add (cv.const_mul K0)).congr fun _ => by dsimp; ring, (h.flat.add cv).congr fun _ => by dsimp; ring, (h.point.add cv).congr fun _ => by dsimp; ring,
    (h.above.add (cv.const_mul K0)).congr fun _ => by dsimp; ring, fun g m => ⟨fixed g, (h.fixed g m).2⟩⟩

variable (long : IsSound (C.oneFactorWithLines a)) (short : IsSound (C.shortWing a)) (five : HasFive (C.oneFactorWithLines a))
include long short five

set_option maxHeartbeats 3200000 in
theorem decides_of [Countable Λ] (s : ℚ) : ∃ slack, ∀ {X : Summit.Model C.T.P (dim C.total)} {X₀} {F : Robustness.Factor X.line} {F₀ : Robustness.Factor X₀} {𝓡 𝓘}, F.HasStableTests F₀ 𝓡 →
    𝓡.Countable → (∀ ρ ∈ 𝓡, Pulls ρ ∧ ∃ τ ∈ 𝓡, τ ∘ ρ = id) → Receives C Λ X₀ → HasBases C a Λ s F.bases 𝓘 → F₀.slack = slack → F.moves = moves C Λ → F₀.moves = moves C Λ →
    F₀.bases = F.bases → (∀ j, IsConvex (F.Q j)) → (∀ W ∈ F₀.𝓦, IsConvex W ∧ 0 ≤ W) → AreBases C F.bases → Decides a F 𝓘 s := by
  choose slack U cU A _ good using fun b => exists_good (Λ := Λ) long short five s b
  have both (f : Bool → ℝ) (b) : f b ≤ max (f true) (f false) := by cases b <;> simp
  use max (slack true) (slack false)
  rintro X X₀ F F₀ 𝓡 𝓘 ⟨K, K0, r, r0, robust⟩ count group receives ⟨-, c, sloped, t, t0, M, mM, flat, Z₀, Ω, cZ, cΩ, bases⟩ e₁ e₂ e₃ e₄ cQ zeros cone
  obtain ⟨V, cV, V0, large, more, -⟩ := Far.Spare.exists_large ((cU true).add (cU false)) one_pos
  replace more (b) : IsConvex (V - U b) := (more.add (cU !b)).congr fun _ => by cases b <;> simp only [Bool.not_false, Bool.not_true, Pi.sub_apply] <;> ring
  obtain ⟨m, bound⟩ := Divisors.exists_le cV
  refine ⟨K, K0, r, r0, t, t0, M, mM, flat, m + 1, fun α α0 => ?_⟩
  obtain ⟨ε, ε0, robust⟩ := robust (m + 1) (max (A true) (A false)) α α0
  obtain ⟨ε', good, ε0', less⟩ := ((eventually_all.2 good).and (Ioc_mem_nhdsGT ε0)).exists
  choose β mβ _ good using good
  obtain ⟨J, 𝓣, unit, δ, δ0, robust⟩ := robust (⋂ b, β b) (e₂ ▸ iInter_mem.2 mβ)
  obtain ⟨η, η0, η₁, η₂⟩ := ((eventually_lt_nhds ε0').and (eventually_lt_nhds δ0)).exists_gt
  refine ⟨J, 𝓣, unit, δ, δ0, η, η0, robust.mono fun j robust => ?_⟩
  choose start good using fun b (n k : ℕ) => eventually_atTop.1 (good b receives sloped _ (n.cast_add_one_pos (α := ℝ)) _ (k.one_div_pos_of_nat (α := ℝ)))
  have mem {u : C.T.P × ℝ → ℝ} (c : IsConvex u) := Summit.Fibres.polars_mem (Tests.Space.mem_div (Y := convex _) c)
  have all : ∀ ρ ∈ 𝓡 ∪ turn C '' Λ, Pulls ρ ∧ ∃ τ ∈ 𝓡 ∪ turn C '' Λ, τ ∘ ρ = id := by
    rintro _ (m | ⟨g, m, rfl⟩)
    exacts [(group _ m).imp_right (.imp fun _ => .imp_left .inl), ⟨fun _ => (receives g m).choose.isPull.convex, _, .inr ⟨g⁻¹, inv_mem m, rfl⟩, by ext <;> simp⟩]
  refine (Far.WingBlurStep.frequently_stable (count.union ((Set.countable_coe_iff.1 ‹Countable Λ›).image (turn C))) (all · · |>.1)).mp ?_
  filter_upwards [robust, mem (cQ j), mem cV, mem cZ, mem cΩ, eventually_all.2 fun b =>
    eventually_countable_forall.2 fun n => eventually_countable_forall.2 fun k => eventually_countable_forall.2 fun l => eventually_all.2 (good b n k l)]
    with H robust mQ mV mZ mΩ good ⟨le, stable⟩
  have keeps {ρ} (m : ρ ∈ 𝓡 ∪ turn C '' Λ) {u} (i : u ∈ Deg H) : u ∘ ρ ∈ Deg H := (Summit.IsPull.deg (pull := (· ∘ ρ)) ⟨fun _ => .inl ⟨_, fun _ => rfl⟩, ((all ρ m).1 ·)⟩ (stable ρ m) ⟨u, i⟩).2
  have polar := ExactTestTheory.ample_polar (Y := X.line.self) (H := H)
  have same (ρ) (m : ρ ∈ 𝓡) : SameDegrees H H ρ := by
    obtain ⟨p, τ, i, e⟩ := group ρ m
    obtain ⟨k, z, -, l⟩ := ((eventually_gt_atTop (0 : ℝ)).and (polar.eventually ⟨_, stable τ (.inl i)⟩)).exists
    exact ⟨stable ρ (.inl m), _, inv_pos.2 z, ((p (show IsConvex (k • H.1 - H.1 ∘ τ) from l)).const_mul (inv_pos.2 z).le).congr fun x => by
      dsimp; rw [show τ (ρ x) = x from congrFun e x]; field_simp⟩
  obtain ⟨n, top⟩ := Divisors.exists_le H.2
  obtain ⟨y, y0, tiny⟩ := exists_pos_mul_lt one_pos n
  have am := (polar.smul y0).add (show (⟨V, mV⟩ : Deg H) ∈ _ from cV)
  have size : y • H.1 + V ∈ Set.Icc majorant ((m + 1) • majorant) := ⟨fun x => le_add_of_nonneg_of_le (mul_nonneg y0.le ((Grand.Limit.majorant_pos x).le.trans (le x))) (large x),
    fun x => by dsimp; nlinarith only [le_of_abs_le (top x), le_of_abs_le (bound x), Grand.Limit.majorant_pos x, y0, tiny]⟩
  refine ⟨le, ⟨_, mQ⟩, _, rfl, am, size, fun σ σ0 => ?_⟩
  obtain ⟨n, slight, base⟩ := ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).eventually (bases σ σ0)).exists
  let Z₁ : Deg H := ⟨_, mZ⟩ + (n + 1 : ℝ)⁻¹ • ⟨_, mΩ⟩
  refine ⟨Z₁, slight, (robust (Q := ⟨_, mQ⟩) (Z₀ := Z₁) (Far.Spare.isBig_of_le H.2 le) le same rfl am ⟨1, one_pos, size.1.trans (one_smul ..).ge⟩
    ⟨fun x => (Grand.Limit.majorant_pos x).le.trans (size.1 x), size.2⟩ slight.mem).mono fun _ ⟨Δ, Δ0, robust⟩ => ?_⟩
  obtain ⟨k, lt⟩ := exists_nat_one_div_lt Δ0
  filter_upwards [eventually_all.2 fun b => eventually_ge_atTop (start b n k)] with l late Z z mB cv above lies left right b
  have N0 (i : ℕ) := i.cast_add_one_pos (α := ℝ)
  have rest {e N : ℝ} (q : η < e) (p : 0 < N) : (e * N) • Z.1 - N • z.1 ∈ F₀.bases :=
    e₄ ▸ Set.mem_of_eq_of_mem (by push_cast; module) (cone.mix left mB p (mul_pos (sub_pos.2 q) p))
  have dom {e} (q : η < e) : Dom (X.line.self.all.rich H) (e • Z) z := have w := (Covers.Cvx.of (cone.convex mB)).smul (sub_pos.2 q).le
    ⟨((Covers.Cvx.of right).add w).congr (b := e • Z + z), ((Covers.Cvx.of (cone.convex left)).add w).congr (b := e • Z - z)⟩
  have small {e} (q : η < e) (i : ℕ) : Transport.AreSmall X.line.self ((scale s b z).𝒵 i) ((e * (i + 1)) • Z) :=
    forall_eq.2 ⟨smul_nonneg (N0 i).le lies.choose_spec.2.1, _, rfl, ((dom q).smul (N0 i).le).congr ((smul_smul ..).trans (congrArg (· • Z) (mul_comm _ e))) rfl⟩
  replace good := good b n k l (late b) (F := { F₀ with slack := slack b }) (Z := Z) (z := z) rfl e₃ zeros (Far.Spare.isBig_of_le H.2 le)
    (fun g m u => ⟨fun i => Set.mem_of_eq_of_mem (y := (u ∘ turn C g) ∘ turn C g⁻¹)
      (funext fun x => congrArg u (Prod.ext (by simp) (by rfl))) (keeps (.inr ⟨g⁻¹, inv_mem m, rfl⟩) i), keeps (.inr ⟨g, m, rfl⟩)⟩) am
    (fun x => (Grand.Limit.majorant_pos x).le.trans (size.1 x)) (((IsConvex.const_mul H.2 y0.le).add (more b)).congr fun _ => (add_sub_assoc ..).symm)
    (base.more (N0 n).le cv above (cone.fixed mB)) ⟨lies, dom η₁, fun g _ => funext fun x => by
      have p := congrFun (cone.fixed left g) x; have q := congrFun (cone.fixed mB g) x
      dsimp at p q ⊢; linear_combination η * q - p⟩ fun _ => rest η₁
  have wider {h t} (q : Robustness.Factor.IsBounded { F₀ with slack := slack b } (scale s b z) h Z t (A b) (1 / (k + 1))) : F₀.IsBounded (scale s b z) h Z t (max (A true) (A false)) Δ :=
    ⟨Whole.Data.deep_le q.1 (both A b), fun W m y p u c d => Whole.Data.deep_le (q.2 W m y p u c
      ((d.add ((zeros W m).1.const_mul (mul_nonneg (sub_nonneg.2 ((both slack b).trans e₁.ge)) p.le))).congr fun _ => by dsimp; ring)) lt.le⟩
  exact robust mB above _ ⟨.of_forall fun i => ⟨Set.finite_singleton _, small (η₁.trans_le less) i⟩, good.full, wider good.own, fun ρ m => wider (good.moved ρ (Set.mem_iInter.1 m b)),
    fun ρ m => Whole.Data.deep_le (good.steady ρ (Set.mem_iInter.1 m b)) less, good.whole, ⟨1, .of_forall fun i => ⟨by simp, forall_eq.2 (rest (η₁.trans_le less) (N0 i))⟩⟩, good.finite⟩
    (fun i => (i + 1 : ℝ) • z) (fun _ => rfl) (.of_forall fun i => mul_smul δ (i + 1 : ℝ) Z ▸ small η₂ i)

set_option maxHeartbeats 3200000 in
theorem exists_decides (large : Summit.Total.HasGauge C.target.square.full C.o) {V : Set (Grand.Test (Fin G.n) ℝ)} {𝓐} (cV : Set.Countable V) (c𝓐 : Set.Countable 𝓐) : ∃ Λ : Subgroup (Special G.n), Countable Λ ∧
    ∀ᶠ A₀ in C.T.counted.aligned, ∃ R : Far.ModelWithoutLines C.o C.𝓖 A₀.model (fun (g : Unit → Special G.n) p => (g ())⁻¹ • p) (C.T.place · |>.1.det),
    Summit.Total.IsInnerBase C.target.square.full R.toFooted ∧ ∃ (c : Polytopes.Ready _ G.n) (j : GaussianFoundations.Laurent.OpHom c.M.X.F C.T.source.F) (e : c.V →+ Grand.Exponent G.n),
      c.𝓖 = C.𝓖 ∧ V ⊆ c.V ∧ 𝓐 ⊆ c.A ∧ (∀ a, j (Grand.Variety.emb _ _ a) = C.target.square.full.fibres.f () a) ∧
      (∀ v, j (c.M.x v) = C.T.source.x ((C.T.source.has (some true)).exp (e v))) ∧ ∀ᶠ A in C.T.counted.aligned, ∀ s : ℚ,
        Decides (C := C) (X := A.model) a (Whole.trueFactor (W := C.T.counted) C.target.square.full.fibres (C.T.place · |>.1.chain) c.Θ Λ R.toFooted (Set.range j) 0 A)
          {Z | R.toFooted.line.IsInner Z ∧ IsSolid C (Z ⟨·, 0⟩)} s := by
  obtain ⟨Λ, count, data⟩ := Summit.Total.exists_data C.target.square.full C.hasGenerators large cV c𝓐
  refine ⟨Λ, count, ?_⟩
  filter_upwards [data, Whole.eventually_eventuallyMapsCharts (W := C.T.counted) C.atlases.one fun g : Λ => C.T.symmetry g] with A₀ ⟨R, inner, c, j, e, h₁, h₂, h₃, h₄, h₅, data⟩ outruns
  refine ⟨R, inner, c, j, e, h₁, h₂, h₃, h₄, h₅, data.mono fun A ⟨D, eq⟩ s => ?_⟩
  have total := Summit.Total.isTotal C.target.square.full
  have receives : Receives C Λ A₀.model.line := fun g m => by
    obtain ⟨⟨f, e, -⟩, n, k⟩ := And.intro ((outruns ⟨g, m⟩).exists_hom (total.move g)) (outruns ⟨g, m⟩).maps.exists
    exact ⟨f.line, f.line.change n, (outruns ⟨g, m⟩).maps.mono fun i l => by simp only [Summit.Model.EventualHom.line, e i l, e n k]⟩
  obtain ⟨slack, key⟩ := decides_of (Λ := Λ) long short five s
  have robust := (congrArg₂ (fun (F : Robustness.Factor _) (x : Σ X, Robustness.Factor X) => F.HasStableTests x.2 (D.turn '' D.labels)) (eq slack).1 (eq slack).2).mp (D.reads slack).isStableModuleTest_slowFactor
  have hull {Φ : Set _} (f : Φ.Finite) (ne γ) := Line.isConvex_fst (Polytopes.isHull_hull (total.shtukas A).units f ne γ).convex
  exact (key (X := A.model) robust ((Set.countable_coe_iff.1 D.countable).image _) (Set.forall_mem_image.2 fun g m =>
    ⟨fun _ => (D.shift m).isPull.convex, _, ⟨g⁻¹, inv_mem m, rfl⟩, by rw [← D.turn_mul, mul_inv_cancel, D.turn_one]⟩) receives (hasBases a Λ s inner) rfl rfl rfl rfl
    (fun j => hull (c.Θ.finite j) (c.Θ.nonempty j) _)
    (Set.forall_mem_range.2 fun _ => ⟨Divisors.sup_mem (hull (c.Θ.finite _).smul_set (c.Θ.nonempty _).smul_set _) (convex _).Convex.zero_mem, le_sup_right⟩)
    (areBases R.toFooted.line) :)

end FormsAsCovers.Summit.Robustness.Good
