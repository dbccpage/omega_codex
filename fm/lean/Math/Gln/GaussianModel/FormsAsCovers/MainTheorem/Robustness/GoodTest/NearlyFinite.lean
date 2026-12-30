import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.GoodTest.UniformDepth
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.ProductWithLine.SingleLine
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalConstancy
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.NearlyFiniteTests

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

theorem nearlyFinite_smul {P I : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {𝓖} {l : Filter I} {H : I → _} {p : ∀ i, Deg (H i)} {t} {c : ℝ} (pos : 0 < c) :
    Diagonal.NearlyFinite X 𝓖 l p t → Diagonal.NearlyFinite X 𝓖 l p (c • t ·) := fun ⟨M, z, k⟩ => ⟨c * M, mul_pos pos z, fun ε e =>
  (k (ε / c) (div_pos e pos)).imp fun _ => .imp_right (.imp fun _ => .imp_right fun k _ _ _ _ dom lim each => (k dom lim each).imp fun _ => .imp_right (.imp
    (fun k j _ _ t => (k j t).imp_right fun l => by rwa [LinearMap.smul_apply, smul_eq_mul, mul_assoc, ← mul_sub, abs_mul, abs_of_pos pos, ← le_div_iff₀' pos, mul_div_right_comm]) (div_div ε c M ▸ ·)))⟩

variable {G : Given} (C : Choices G) (Λ : Subgroup (Special G.n)) (s : ℝ)

abbrev dim {P : Type} [Divisors P] {d : ℕ} (_ : Summit.Model P d) : ℕ := d

abbrev turn (g : Special G.n) : C.T.P × ℝ → C.T.P × ℝ := Prod.map (g⁻¹ • ·) id

abbrev moves : Filter (C.T.P × ℝ → C.T.P × ℝ) := (comap (resGL G.n ·.toGL) (𝓝 1) ⊓ 𝓟 Λ).map (turn C)

abbrev spot := place (C := C) s id

abbrev prime (b : Bool) := ExactTestTheory.exact (dim C.total.line) (C.classes.far.ζ b) C.classes.V (spot C s)

theorem turn_one : turn C 1 = id := by ext <;> simp

theorem tendsto_inv : Tendsto (fun g : Special G.n => resGL G.n g⁻¹.toGL) (comap (resGL G.n ·.toGL) (𝓝 1) ⊓ 𝓟 Λ) (𝓝 1) := by
  simpa using (tendsto_comap (f := fun g : Special G.n => resGL G.n g.toGL) (x := 𝓝 1)).inv.mono_left inf_le_left

theorem convex_wall : IsConvex C.classes.far.Z := (C.classes.far.dominates _ (.inl rfl)).convex

variable {C Λ} [C.HasGrids] {a : Choices.signs} (short : IsSound (C.shortWing a))
include short

theorem unit_spot : (spot C s · |>.2) ∈ Grand.Limit.units _ := Submodule.smul_mem _ (exp s) ((C.shortWing a).factors.each _ (.head _)).2.1

theorem pulls_spot : Pulls (spot C s) := (Basic.pulls (C.shortWing a) s (.head _)).line (unit_spot s short)

theorem hasEnds {g} (k : Pulls (turn C g)) (b) : ExactTestTheory.HasEnds (dim C.total.line) (frank G.n - 1) C.classes.far.Z C.classes.far.H (C.classes.far.ζ b) (C.T.moved C.k · |>.chain.z)
    C.classes.V (spot C s ∘ turn C g) := by
  obtain ⟨ρ, -⟩ := ((exists_rig short).choose_spec.2 s).choose_spec 1 le_rfl 1 one_pos
  have p : Pulls (spot C s ∘ turn C g) := (pulls_spot s short).comp k
  have div {u} (c : IsConvex u) := Tests.Space.mem_div (Y := convex _) (p c)
  exact ⟨((C.classes.far.deep b).lower short.costs).walled, (C.classes.far.valid b).pull (Pulls.fst.comp p), p, unit_spot s short, ⟨C.classes.far.convex, convex_wall C⟩,
    C.classes.far.dominates _ (.inr (.inr rfl)), neg_mem_iff.1 (div (Pulls.fst (ρ.source b).concave)),
    (add_mem_cancel_left (div (convex_wall C))).1 (div (C.classes.far.dominates _ (.inl rfl)).1)⟩

set_option maxHeartbeats 1600000 in
theorem eventually_finite (b) [Countable Λ] (fixed : ∀ g ∈ Λ, Pulls (turn C g) ∧ C.classes.far.Z ∘ spot C s ∘ turn C g = C.classes.far.Z ∘ spot C s) :
    ∀ᶠ H in polars _, ∀ {Z : Deg H} {K : ℝ}, 0 < K → IsConvex Z.1 → IsConvex (K • Z.1 - ((walls (C.shortWing a) s).sum + pencils (C.shortWing a))) →
    ∀ {I : Type} {l : Filter I} {N : I → ℝ}, Tendsto N l atTop → ∀ (X : Summit.Model _ (dim C.total.line)) ⦃u : Deg H⦄ ⦃ν : I → ℝ⦄ ⦃c : ℝ⦄, IsAmple (X.self.all.rich H) u →
      Diagonal.IsLarge u.1 → 0 ≤ Z.1 → 0 < c → (∀ᶠ i in l, c * N i ≤ ν i) → Diagonal.NearlyFinite X (moves C Λ) l (u + ν · • Z) fun i => prime C s b H (N i) := by
  obtain ⟨L, rig⟩ := (exists_rig short).choose_spec.2 s
  choose ρ _ eq using fun n : ℕ => rig (n + 1) (by simp) (n + 1)⁻¹ (by positivity)
  have serves (n) := (ρ n).serves _ (.head _) b
  have label : ∀ᶠ g in comap (resGL G.n ·.toGL) (𝓝 1) ⊓ 𝓟 Λ, g ∈ Λ := mem_inf_of_right (mem_principal_self _)
  have keeps (n) {g} (m : g ∈ Λ) : Pulls (turn C g) ∧ (ρ n).b.Z ∘ turn C g = (ρ n).b.Z := (fixed g m).imp_right fun e => by
    rw [(ρ n).base]; exact funext fun p => congrArg (· + _) (congrFun e p)
  have all (n) := Diagonal.eventually_nearlyFinite [(serves n).factorPolynomialData] (𝓖 := moves C Λ) (Γ := turn C '' Λ)
    (fun _ m => let ⟨_, k, l⟩ := mem_inf_principal.1 m; turn_one C ▸ l (a := 1) (by simpa using mem_of_mem_nhds k) Λ.one_mem)
    (label.mono fun _ => keeps n) (List.forall_mem_singleton.2 <| by
      obtain ⟨e₁, e₂, e₃⟩ := (ρ n).same b
      exact (serves n).settles (by rw [e₁, e₂, e₃]; exact (C.classes.far.cauchy _).lower short.costs) (by rw [e₁, e₂, e₃]; exact (C.classes.calm _).lower short.costs) fun U u =>
        (((tendsto_inv Λ).eventually_mem u).and label).mono fun g k => ⟨(keeps n k.2).1, (keeps n k.2).2, _, k.1, Grand.restrictScalarsGL_mem _ _, fun p => ⟨takes_place _ s _, rfl⟩⟩)
    ((Set.countable_coe_iff.1 ‹Countable Λ›).image _)
  have mem {u : C.T.P × ℝ → ℝ} (c : IsConvex u) := Summit.Fibres.polars_mem (Tests.Space.mem_div (Y := convex _) c)
  have cF : IsConvex (C.fast ∘ (C.shortWing a).σ) := (C.shortWing a).grid.first.convex
  have cS : IsConvex (∑ j, (C.shortWing a).s j) := (convex _).Convex.sum_mem fun j _ => ((C.shortWing a).grid.segment j).convex
  have cW : IsConvex (walls (C.shortWing a) s).sum := (ρ 0).base ▸ (ρ 0).b.convex.2
  filter_upwards [eventually_countable_forall.2 all, mem (ρ 0).b.convex.1, mem (cW.add cF)] with H all m₁ m₂ Z K K0 cZ above I l N top X u ν c am large Z0 c0 fast
  have deg : (rounds (C.shortWing a) s).sum + L.1 ∈ Deg H := Set.mem_of_eq_of_mem (by rw [eq]; ext; simp; ring) (sub_mem m₁ m₂)
  obtain ⟨n, dom⟩ := ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).eventually (am.eventually ((2 : ℝ) • ⟨_, deg⟩))).exists
  have pos : 0 < K / c := by positivity
  have more {y : ℝ} {i} (z : 0 ≤ y) (k : y * K ≤ ν i) := ((above.add cS).const_mul z).add (cZ.const_mul (sub_nonneg.2 k))
  have := nearlyFinite_smul pos (all n X (H := fun _ => H) (p := (u + ν · • Z)) (top.atTop_div_const pos) <| (fast.and (top.eventually_ge_atTop (2 * K / c))).mono fun i ⟨x, y⟩ => by
    have two := ((div_le_iff₀' c0).1 y).trans x
    have N0 : 0 ≤ N i := le_trans (by positivity) y
    exact ⟨large.imp fun _ k => ⟨k.1, k.2.trans (smul_le_smul_of_nonneg_left (le_add_of_nonneg_right (smul_nonneg (le_trans (by positivity) two) Z0)) k.1.le)⟩,
      ((convex _).polar H).2, ((IsConvex.const_mul (show IsConvex ((n + 1 : ℝ) • u.1 - (2 : ℝ) • ((rounds (C.shortWing a) s).sum + L.1)) from dom.2)
        (inv_pos.2 n.cast_add_one_pos).le).add (more zero_le_two two)).congr fun _ => by rw [eq, pencils]; dsimp; field_simp; ring,
      ((IsConvex.add (show IsConvex u.1 from am.nef) (more (y := N i / (K / c)) (by positivity) (le_of_eq_of_le (by field_simp) x))).add (cF.const_mul (div_nonneg N0 pos.le))).congr fun _ => by
        rw [(ρ n).base, pencils]; dsimp; ring⟩)
  rw [inf_of_le_left (le_principal_iff.2 (show turn C '' Λ ∈ moves C Λ from image_mem_map label))] at this
  convert this using 2 with i
  rw [List.length_singleton, pow_one, smul_smul, mul_div_cancel₀ _ pos.ne']
  simp only [Far.Scales.global, Far.Scales.product, List.map_singleton, List.prod_singleton, Far.Scales.Source.Serves.theta_eq_poly_point, ((ρ n).same b).1, (ρ n).eq.2.1]
  refine congrArg (N i • ·) (LinearMap.ext fun F => ?_)
  simp [Layers.limit, Near.lifted]; rfl

end FormsAsCovers.Summit.Robustness.Good
