import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.ThickRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.DyadicRates
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.GermRoundings
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Strong
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram RamanujanBound.Axes Filter Topology Transport
open Products.Rough (HasLengths Finite' ex ex_mono ex_map_le)
open Products.Rough.Remote (Agrees)
open Products (GradedSubmodules)
open Fibres.Finer (Mirrors)
open Prime.Ends (Wide Lim nearSectionMul)
open scoped NNReal
local notation "Cvx" => Grand.Limit.IsConvex
local notation "Modulus" => Fibres.Finer.FibreRefinement.HasModulus

section
variable {P K : Type} [OpField K] [Grand.Limit.Divisors P] {d n : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {a b h l u v : Deg H} {μ η : ℝ} {ν : ℝ → ℝ}

omit [NeZero d] in
theorem modulus_mono {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {μ' ν'} (k : Modulus l μ ν M n) (pos : 0 ≤ μ) (le : ∀ δ, δ ≤ ν δ) (x : μ ≤ μ') (y : ν ≤ ν') : Modulus l μ' ν' M n :=
  fun c p q => ⟨(k c p q).1.trans x, fun δ o s m u => ((k c p q).2 δ o s m u).trans (mul_le_mul (y δ) x pos (le_trans o ((le δ).trans (y δ))))⟩

theorem exists_modulus (E : Y.Sheaf H) [HasLengths E.M] (big : X.IsBig H) (x : Fibres.Finer.FibreRefinement.IsLeg X u.1) (y : Fibres.Finer.FibreRefinement.IsLeg X v.1) (cv : Cvx h.1) (n) :
    ∃ μ > 0, ∃ ν : ℝ → ℝ, Tendsto ν (𝓝[>] 0) (𝓝 0) ∧ (∀ δ, δ ≤ ν δ) ∧ ∀ i j : ℕ, Modulus (h + (2 ^ i • u + 2 ^ j • v)) (μ * (2 ^ i * 2 ^ j)) ν E.M n := by
  obtain ⟨V, f, same, tidy⟩ := Prime.Yoneda.exists_tidy E
  obtain ⟨L⟩ : Nonempty (Model.Over.Flat fun _ => V.M) :=
    Model.Over.nonempty_flat big (fun a => (ENNReal.exists_nat_gt (V.plain.isOver a).finite).imp fun _ l _ => l.le) tidy.thick
  have : HasLengths V.M := fun a => ⟨V.finite a⟩
  obtain ⟨μ, p, ν, lim, le, k⟩ := Fibres.Finer.FibreRefinement.exists_grid_modulus (E := V) (.refl _) L x y cv tidy.thick big n
  refine ⟨μ, p, ν, lim, le, fun i j c lo hi => ?_⟩
  replace cv : Cvx (h + (2 ^ i • u + 2 ^ j • v)).1 := cv.add ((x.nsmul _).isConvex.add (y.nsmul _).isConvex)
  obtain ⟨size, thin⟩ := (k i j).sheaf cv c lo hi
  generalize h + (2 ^ i • u + 2 ^ j • v) = l at cv lo thin
  have := same.iso c (by rw [← sub_add_cancel c l]; exact lo.add cv)
  have back {A B} (k : A ≤ Submodule.map (f.app c).hom B) : ex ⊤ B ≤ ex ⊤ A := (ex_map_le (inv (f.app c)).hom ⊤ A).trans' (ex_mono
    (fun w _ => Submodule.mem_map.2 ⟨f.app c w, trivial, IsIso.hom_inv_id_apply (f.app c) w⟩)
    (Submodule.map_le_iff_le_comap.2 (k.trans fun _ ⟨w, m, e⟩ => e ▸ Set.mem_of_eq_of_mem (s := B) (IsIso.hom_inv_id_apply (f.app c) w) m)))
  replace size := (back (B := ⊥) bot_le).trans size
  refine ⟨size, fun δ o s m unit => ?_⟩
  obtain large | small := le_total 1 δ
  · exact (ex_mono le_rfl bot_le).trans (size.trans (le_mul_of_one_le_left (by positivity) (large.trans (le δ))))
  have := same.iso (c - δ • l) (by rw [show c - δ • l = c - l + (1 - δ) • l by module]; exact lo.add (cv.const_mul (sub_nonneg.2 small)))
  refine (back (sup_le ?_ bot_le)).trans (thin δ o s m unit)
  rintro _ ⟨w, rfl⟩
  obtain ⟨w, rfl⟩ := (ConcreteCategory.bijective_of_isIso (f.app (c - δ • l))).2 w
  exact ⟨_, Submodule.mem_sup_left ⟨w, rfl⟩, Products.Rough.hom_act f _ w⟩

variable (Y H) in
abbrev toEvens : Y.wide.Map Y.wide H H := ⟨.id _, moveHom GaussianFoundations.TestsBoundedBy.even, fun {_ s} m => let ⟨γ, e⟩ := exists_move_eq GaussianFoundations.TestsBoundedBy.even s
  (congrArg (· ∈ Y.wide.sec _) e).mpr ((Robustness.Link.Wide.hasSwaps Y).copy γ m)⟩

abbrev onEvenSites (V : Wide Y H) := (Y.constantSectionMap H).res ((toEvens Y H).res V)

omit [NeZero d] in
theorem act_onEvenSites (V : Wide Y H) {s} (m : s ∈ Y.all.sec ↑(b - a)) : ((onEvenSites V).act a b (Y.all.of (b - a) s)).hom = nearSectionMul V a b (QuaternionForms.move GaussianFoundations.TestsBoundedBy.even (Y.steady s)) := by
  rw [(Y.constantSectionMap H).res_act _ m]; exact congrArg (·.hom) ((toEvens Y H).res_act (a := a) (b := b) V (Model.Over.steady_mem m))

omit [NeZero d] in
theorem modulus_onEvenSites {V : Wide Y H} [∀ a, Finite' Y.flat.C (V.obj a)] {M : Y.Mod H} [HasLengths M] (k : Modulus l μ ν M n) (A : Lim M V) : Modulus l μ ν (onEvenSites V) n :=
  fun c p q => ((k.lim A GaussianFoundations.TestsBoundedBy.even) c p q).imp_right fun k δ o s m unit => by
    have := k δ o s m unit
    generalize δ • l = g at m this
    obtain ⟨a, rfl⟩ : ∃ a, c - a = g := ⟨_, sub_sub_cancel ..⟩
    rw [Fibres.Finer.FibreRefinement.reached, sub_sub_cancel] at this ⊢
    rw [(Fibres.Finer.FibreRefinement.leftMap Y H _).res_act _ m] at this
    rw [act_onEvenSites V m, show QuaternionForms.move GaussianFoundations.TestsBoundedBy.even (Y.steady s) = Fibres.Finer.FibreRefinement.left Y GaussianFoundations.TestsBoundedBy.even s from (QuaternionForms.map_move _ Y.steady (fun γ s => Prime.Yoneda.seq_smul γ fun _ => s) s).symm.trans (congrArg Y.steady (funext fun n => QuaternionForms.map_move _ (fun s : Y.Ring => s n) (fun _ _ => rfl) s))]; exact this

def Rounded.scale (T : Rounded Y l η ν) {c : ℝ≥0} (pos : 0 < c) : Rounded Y l (c * η) (c * ν ·) :=
  { T with
    c := c * T.c, pos := mul_pos pos T.pos
    under := by simpa only [NNReal.coe_mul, mul_div_mul_left _ _ (NNReal.coe_pos.2 pos).ne'] using T.under
    reads := by simpa only [NNReal.coe_mul, mul_div_mul_left _ _ (NNReal.coe_pos.2 pos).ne'] using T.reads }

end

set_option maxHeartbeats 3200000 in
theorem exists_sides (d : ℕ) [NeZero d] : ∃ (n : ℕ) (D₁ D₂ : ℝ), ∀ {P : Type} [Grand.Limit.Divisors P] {X : Summit.Model P d} {H} {b : Deg H} {𝒯 U} {a r K κ μ η ε : ℝ},
    HasNorm X 𝒯 U ∅ b a → X.IsBig H.1 → 0 < a → Cvx b.1 → 0 < r → 0 < K → 0 < κ → 0 ≤ μ → 0 ≤ η → 0 < ε → ∀ᶠ N : ℝ in atTop,
    ∀ {Y : X.Over} {V : Wide Y H} [∀ a, Finite' Y.flat.C (V.obj a)] {M : Y.Sheaf H} [HasLengths M.M] (_ : Lim M.M V) {E : Y.flat.Sheaf H} [HasLengths E.M]
    (ψ : E.M ≅ (Y.flatMap H).res ((toEvens Y H).res V)) (Z : Generic.Part ((toEvens Y H).res V)) (Z₁ : GradedSubmodules (onEvenSites V)) (Z₂ : GradedSubmodules ((Y.flatMap H).res ((toEvens Y H).res V)))
    (S : GradedSubmodules E.M) {c h k u v} {Q G₀ : Y.flat.Cx H} (p : E.M ⟶ Frame.rowsOf Q) {w : ℝ} {m : ℕ}, Z₁.1 = Z.row → Z₂.1 = Z.row → (∀ a, (S.1 a).map (ψ.hom.app a).hom = Z₂.1 a) →
    AreLegs Y.flat K c (h + (u + v)) k u v → Fibres.Finer.FibreRefinement.IsLeg X u.1 → Fibres.Finer.FibreRefinement.IsLeg X v.1 → (∃ t : ℝ, Cvx (t • (u + v) - b).1) →
    Cvx h.1 → Cvx c.1 → Cvx (m • (h + (u + v)) - c).1 → Cvx (h + (u + v) - r • (Tests.Space.polar H + N • b)).1 → Cvx (h.1 - U) → 0 < w → IsThick Q → Products.Rough.IsTame k κ (μ * w) Q →
    Products.Rough.IsTame k κ (μ * w) G₀ → BoundsCokernels G₀ E.M →
    (∀ j ∈ Finset.Icc 1 n, ∀ᶠ t : ℕ × ℕ in atTop, Agrees p (c + j • h + t.1 • u + t.2 • v) (S.1 _) (η * (t.1 * t.2 * w))) →
    ∃ ω, Tendsto ω (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ t : ℕ × ℕ in atTop, ∀ {l} {x : ℝ≥0}, h + (2 ^ t.1 • u + 2 ^ t.2 • v) = l → x = (2 ^ t.1 * 2 ^ t.2 * w)⁻¹ →
      ∃ T : Rounded Y l (D₁ * η) ω, Mirrors (M := onEvenSites V) T x (Prime.Split.part (M := onEvenSites V) ⊤) (Prime.Split.part (M := onEvenSites V) Z₁) c ∧
        ∀ τ ∈ 𝒯 l, |τ T.chi - x * τ (Products.Rough.shift c Q.obj.chi)| ≤ a * (D₂ * η) + 2 * ε := by
  obtain ⟨⟨n, germ⟩, n', D, middle⟩ := And.intro (Fibres.Finer.FibreRefinement.eventually_germ d).exists (exists_middle d)
  obtain ⟨C, C0, C₁, C₂⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((eventually_ge_atTop D).and (eventually_ge_atTop (n * (6 * Robustness.Ranks.weight d : ℝ))))).exists
  refine ⟨Generic.reach d + n + d + 2 + n', C * (Generic.reach d + n + d + 2 + n' : ℕ) ^ 2, Generic.Scale.slack d * (C + D) * (Generic.reach d + n + d + 2 + n' : ℕ) ^ 2,
    fun {P} _ X H b 𝒯 U a r K κ μ η ε norm big a0 nb r0 K0 κ0 μ0 η0 ε0 => ?_⟩
  have proper : ¬Cvx (-H.1) := fun k => by
    have := (Model.Effective.vol_le (X := X) (A := H.1) (B := (0 : ℝ) • H.1) (.of_convex (by simpa)) H.2 (Grand.Limit.Divisors.smul_mem le_rfl H.2)).trans_eq (X.vol_smul H.2 le_rfl)
    rw [zero_pow (NeZero.ne d), zero_mul] at this; exact this.not_gt big.pos
  filter_upwards [eventually_ge_atTop 0, middle (η := (Generic.reach d + n + d + 2 + n' : ℕ) ^ 2 * η) norm proper a0 nb r0 K0 κ0 μ0 (by positivity) ε0]
  intro N N0 middle Y V fin M _ A E _ ψ Z Z₁ Z₂ S c h k u v Q G₀ p w m e₁ e₂ same legs fast slow ⟨s, long⟩ cv start top rest has w0 thick tame own overs agrees
  obtain ⟨μ₁, p₁, ν₁, l₁, g₁, k₁⟩ := exists_modulus M big fast slow cv (n + m)
  obtain ⟨μ₂, p₂, ν₂, l₂, g₂, k₂⟩ := exists_modulus E big fast slow cv (n + m)
  obtain ⟨μ₃, -, ν₃, l₃, -, k₃⟩ := exists_modulus E big fast slow cv (n' + m)
  obtain ⟨ω, lim, middle⟩ := middle (μ₁ := μ₃ / w) E legs start rest
    (by rw [Submodule.coe_add, add_sub_right_comm]; exact has.add (fast.isConvex.add slow.isConvex)) w0 thick tame own overs l₃
  have both : Tendsto (fun θ => max (ω θ) (max (ν₁ θ) (ν₂ θ) * (2 * n * ((μ₁ + μ₂) / w)))) (𝓝[>] 0) (𝓝 0) := by simpa using lim.max ((l₁.max l₂).mul_const _)
  obtain ⟨L, L0, like⟩ := ((eventually_ge_atTop 0).and (norm.like (Y := Y.flat) (η := C * ((Generic.reach d + n + d + 2 + n' : ℕ) ^ 2 * η)) a0 nb r0 both (by positivity) ε0)).exists
  have two : Tendsto (fun t : ℕ × ℕ => ((2 ^ t.1, 2 ^ t.2) : ℕ × ℕ)) atTop atTop := by
    have := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ)); rw [← prod_atTop_atTop_eq]; exact this.prodMap this
  refine ⟨_, both, ?_⟩
  filter_upwards [two.eventually ((by rw [← prod_atTop_atTop_eq]; exact (tendsto_sub_atTop_nat 1).prodMap (tendsto_sub_atTop_nat 1) :
    Tendsto (fun t : ℕ × ℕ => (t.1 - 1, t.2 - 1)) atTop atTop).eventually middle), two.eventually (eventually_ge_atTop (⌈r * L * s + 1⌉₊, ⌈r * L * s + 1⌉₊)), two.eventually ((eventually_all_finset _).2 fun j i =>
    (tendsto_atTop_mono (f := id) (g := fun t : ℕ × ℕ => (j * t.1, j * t.2)) (fun _ => Prod.le_def.2 ⟨Nat.le_mul_of_pos_left _ (Finset.mem_Icc.1 i).1, Nat.le_mul_of_pos_left _ (Finset.mem_Icc.1 i).1⟩)
      tendsto_id).eventually (agrees j i))] with ⟨i, j⟩ middle large agrees l x eq weight
  dsimp only at eq weight middle agrees
  obtain ⟨W, area, W0⟩ : ∃ W, 2 ^ i * 2 ^ j * w = W ∧ 0 < W := ⟨_, rfl, by positivity⟩
  rw [area] at weight
  have x0 : 0 < x := NNReal.coe_pos.1 (weight ▸ inv_pos.2 W0)
  have part {u : Deg H} (k : Fibres.Finer.FibreRefinement.IsLeg X u.1) {y : ℝ} {i : ℕ} (le : y ≤ (2 ^ i : ℕ)) : Cvx (2 ^ i • u - y • u).1 := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← sub_smul]; exact k.isConvex.const_mul (sub_nonneg.2 le)
  replace top : Cvx (m • l - c).1 := by
    rw [show m • l - c = m • (h + (u + v)) - c + m • (2 ^ i • u - (1 : ℝ) • u + (2 ^ j • v - (1 : ℝ) • v)) by rw [← eq]; module]
    exact top.add ((convex P).Convex.nsmul_mem ((part fast (mod_cast Nat.one_le_two_pow)).add (part slow (mod_cast Nat.one_le_two_pow))) m)
  have far : Cvx (l - r • (Tests.Space.polar H + L • b)).1 := by
    rw [show l - r • (Tests.Space.polar H + L • b) = h + (u + v) - r • (Tests.Space.polar H + N • b) + (r * N) • b + (r * L) • (s • (u + v) - b) +
      (2 ^ i • u - (r * L * s + 1) • u + (2 ^ j • v - (r * L * s + 1) • v)) by rw [← eq]; module]
    exact ((rest.add (nb.const_mul (by positivity))).add (long.const_mul (by positivity))).add ((part fast (Nat.ceil_le.1 large.1)).add (part slow (Nat.ceil_le.1 large.2)))
  replace agrees (t) (o : t ∈ Finset.Icc 1 (Generic.reach d + n + d + 2 + n')) : Agrees p (t • l + c) (S.1 _) ((Generic.reach d + n + d + 2 + n' : ℕ) ^ 2 * η * W) := by
    rw [show t • l + c = c + t • h + (t * 2 ^ i) • u + (t * 2 ^ j) • v by rw [← eq]; module]
    exact agrees_mono (agrees t o) (le_of_eq_of_le (b := t ^ 2 * η * W) (by rw [← area]; push_cast; ring) (by gcongr; exact (Finset.mem_Icc.1 o).2))
  have unit : (μ₁ + μ₂) / w / x = (μ₁ + μ₂) * (2 ^ i * 2 ^ j) := by rw [weight, ← area]; field_simp
  have : ∀ g, Finite' Y.flat.C (((toEvens Y H).res V).obj g) := fun _ => fin _
  obtain ⟨T, T', chi, mirrors, c', ranks⟩ := germ (l := l) (o := c) (μ := (μ₁ + μ₂) / w) (η := (Generic.reach d + n + d + 2 + n' : ℕ) ^ 2 * η) (ν := fun θ => max (ν₁ θ) (ν₂ θ)) (c := x) Z Z₁ Z₂ e₁ e₂ ⟨r, r0, by
    rw [show l - r • (Y.all.axes H).h = l - r • (Tests.Space.polar H + L • b) + (r * L) • b by change l - r • Tests.Space.polar H = _; module]; exact far.add (nb.const_mul (by positivity))⟩
    start top x0 (le_max_of_le_left <| g₁ ·) (modulus_onEvenSites (modulus_mono (eq ▸ k₁ i j) (by positivity) g₁ (by grw [unit, ← p₂.le, add_zero]) fun _ => le_max_left ..) A) S ψ same
    (modulus_mono (eq ▸ k₂ i j) (by positivity) g₂ (by grw [unit, ← p₁.le, zero_add]) fun _ => le_max_right ..) p fun t o => by
      rw [weight, div_inv_eq_mul]; exact agrees t (Finset.Icc_subset_Icc_right le_self_add o)
  obtain ⟨G, reads, under, close⟩ := middle (S := S) (W := W) (l := l) p (by rw [← eq, ← Nat.sub_add_cancel (@Nat.one_le_two_pow i), ← Nat.sub_add_cancel (@Nat.one_le_two_pow j)]; simp only [Nat.add_sub_cancel]; module)
    (by grw [Nat.sub_le, Nat.sub_le]; exact mod_cast area.le) top
    (by rw [show μ₃ / w * W = μ₃ * (2 ^ i * 2 ^ j) by rw [← area]; field_simp, ← eq]; exact k₃ i j) fun t o => agrees t (Finset.Icc_subset_Icc_right le_add_self o)
  have le : n * (6 * Robustness.Ranks.weight d * ((Generic.reach d + n + d + 2 + n' : ℕ) ^ 2 * η)) ≤ C * ((Generic.reach d + n + d + 2 + n' : ℕ) ^ 2 * η) := by grw [← C₂]; exact le_of_eq (by ring)
  let R : Rounded Y.flat l (D * ((Generic.reach d + n + d + 2 + n' : ℕ) ^ 2 * η)) ω := ⟨_, G, _, x, x0, by simpa only [weight, div_inv_eq_mul] using under, by rw [weight, div_inv_eq_mul]; exact reads⟩
  refine ⟨T.weaken (le.trans_eq (mul_assoc ..).symm) fun _ => le_max_right .., mirrors, fun τ admits => ?_⟩
  have first := like l (by rw [← eq, Submodule.coe_add, add_sub_right_comm]; exact has.add ((fast.nsmul _).isConvex.add (slow.nsmul _).isConvex)) far
    (Bool.rec (R.weaken (by grw [C₁]) fun _ => le_max_left ..) (T'.weaken le fun _ => le_max_right ..)) (fun a b s m => congrArg₂ (fun (x : ℝ≥0) y => (x : ENNReal) * y) c' (ranks a b s m)) τ admits
  change |τ T'.chi - τ ((x : ℝ) • G.obj.chi)| ≤ _ at first; change |τ T.chi - _| ≤ _
  rw [map_smul, smul_eq_mul] at first
  grw [chi, abs_sub_le _ (x * τ G.obj.chi), first, ← mul_sub, abs_mul, close τ admits, NNReal.abs_eq, weight]; exact le_of_eq (by field)

end FormsAsCovers.Summit.Strong
