import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.TwoModuli
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.QuotientRoundings
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.SubspaceFamilyImage

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Strong
open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram RamanujanBound.Axes Filter Topology Transport
open Products.Rough (HasLengths ex ex_mono)
open Products.Rough.Remote (Agrees)
open Products (GradedSubmodules)
open Robustness.Hodge (thinOf)
open _root_.FormsAsCovers.Shear (tw)
local notation "Cvx" => Grand.Limit.IsConvex

section
variable {P R : Type} [Ring R] [Algebra ℚ R] [BigLength R] [Grand.Limit.Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {l g k : Deg H} {η δ : ℝ}

theorem Reads.weaker {V} {Q : (Y.all.axes H).Mod R} (h : Reads l V Q η) (le : η ≤ δ) : Reads l V Q δ :=
  ⟨h.1.imp fun _ k => ⟨⟨k.1.1, k.1.2.imp fun _ l n m => (l n m).trans le⟩, k.2.mono le⟩, (h.2 · · |>.trans le)⟩

omit [NeZero d] in
theorem mul_injective {s t} : s ∈ injective Y H → t ∈ injective Y H → s * t ∈ injective Y H := by
  rintro ⟨g, s, m, u, rfl⟩ ⟨k, t, n, v, rfl⟩; exact ⟨g + k, _, Y.all.mul m n, u.mul v, Tests.Filtration.of_mul m n rfl⟩

omit [NeZero d] in
theorem dom_of (x : Cvx g.1) (y : Cvx (l - g).1) : Dom (Y.all.rich H) l g := ⟨by rw [show l + g = l - g + g + g by abel]; exact (y.add x).add x, y⟩

def BoundsCokernels (G : Y.Cx H) (M : Y.Mod H) : Prop := ∀ ⦃a b : Deg H⦄ x, Cvx a.1 → Cvx b.1 → Rk ⊤ (M.act a b x).hom.range ≤ .ofReal (lossAt a b x G)

end

set_option maxHeartbeats 1600000 in
theorem exists_middle (d : ℕ) [NeZero d] : ∃ (n : ℕ) (D : ℝ), ∀ {P : Type} [Grand.Limit.Divisors P] {X : Summit.Model P d} {H} {b : Deg H} {𝒯 U} {a r K κ μ η ε : ℝ},
    HasNorm X 𝒯 U ∅ b a → ¬Cvx (-H.1) → 0 < a → Cvx b.1 → 0 < r → 0 < K → 0 < κ → 0 ≤ μ → 0 ≤ η → 0 < ε → ∀ᶠ N : ℝ in atTop,
    ∀ {Y : X.Over} (E : Y.Sheaf H) [HasLengths E.M] {c h k u v} {Q G₀ : Y.Cx H} {w μ₁ : ℝ} {ν₁ : ℝ → ℝ}, AreLegs Y K c h k u v → Cvx c.1 → Cvx (h - r • (Tests.Space.polar H + N • b)).1 →
    Cvx (h.1 - U) → 0 < w → IsThick Q → Products.Rough.IsTame k κ (μ * w) Q → Products.Rough.IsTame k κ (μ * w) G₀ → BoundsCokernels G₀ E.M → Tendsto ν₁ (𝓝[>] 0) (𝓝 0) →
    ∃ ω, Tendsto ω (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ t : ℕ × ℕ in atTop, ∀ {l m W} {S : GradedSubmodules E.M} (p : E.M ⟶ Frame.rowsOf Q), h + t.1 • u + t.2 • v = l → t.1 * t.2 * w ≤ W →
      Cvx (m • l - c).1 → Fibres.Finer.FibreRefinement.HasModulus l (μ₁ * W) ν₁ E.M (n + m) → (∀ j ∈ Finset.Icc 1 n, Agrees p (j • l + c) (S.1 _) (η * W)) →
      ∃ G : Y.Cx H, Reads l ((Frame.rowModuleFunctor _ _).obj ((Prime.Split.sq ⊤ S).twist c)) G (D * η * W) ∧ (thicks Y H).Under l (ω · * W) G ∧
        ∀ τ ∈ 𝒯 l, |τ G.obj.chi - τ (Products.Rough.shift c Q.obj.chi)| ≤ (a * Generic.Scale.slack d * (D * η) + ε) * W := by
  obtain ⟨n, n0, middle⟩ := ((eventually_ge_atTop 1).and (eventually_middle d)).exists
  obtain ⟨D, D₁, D₂⟩ := exists_ge_ge (2 : ℝ) (n * (6 * Robustness.Ranks.weight d))
  refine ⟨Generic.reach d + n + d + 2, D, fun {P} _ X H b 𝒯 U a r K κ μ η ε norm proper a0 nb r0 K0 κ0 μ0 η0 ε0 => ?_⟩
  obtain ⟨C, C0, mild⟩ := exists_mild X H K0
  have c0 := cost_twist_constant_pos d 1; have cn := cost_twist_constant_pos d n; have n1 : (1 : ℝ) ≤ n := mod_cast n0
  obtain ⟨x, x1, x₂, x₃, x₄⟩ := ((eventually_ge_atTop (1 : ℝ)).and <| (eventually_ge_atTop (cost d n * (1 + cost d 1))).and <|
    (eventually_ge_atTop (cost d n * (1 + cost d 1) * (2 * C * μ))).and (eventually_ge_atTop (2 * C * μ))).exists
  obtain ⟨y, y₁, y₂⟩ := exists_ge_ge (n * x) (2 * (1 + cost d 1) * (n * x))
  have xy : x ≤ y := (le_mul_of_one_le_left (by positivity) n1).trans y₁; have y1 := x1.trans xy
  let f (θ : ℝ) := θ + 2 * C * μ * ((θ * K) ^ κ + 2 * θ)
  have slow : Tendsto f (𝓝[>] 0) (𝓝 0) := have := Real.continuous_rpow_const κ0.le; (Continuous.tendsto' (by fun_prop) 0 0 (by simp [f, κ0.ne'])).mono_left nhdsWithin_le_nhds
  filter_upwards [eventually_gt_atTop 0, norm.both (η := D * η / y) (ε := ε / y) a0 nb r0 slow (by positivity) ⌈2 * K⌉₊ (by positivity)]
  intro N N0 both Y E _ c h k u v Q G₀ w μ₁ ν₁ legs start rest has w0 thick tame own overs lim
  let F (θ : ℝ) := θ + |ν₁ θ * μ₁|
  refine ⟨fun θ => (2 + (1 + cost d 1) * N) * F θ * (n * x), by
    simpa [F] using (((tendsto_id.mono_left nhdsWithin_le_nhds).add (lim.mul_const μ₁).abs).const_mul (2 + (1 + cost d 1) * N)).mul_const (n * x), ?_⟩
  have late := ((tendsto_inv_atTop_nhds_zero_nat.const_mul (2 * C * μ)).eventually_le_const (u := N⁻¹ / 2) (by simpa)).and (eventually_gt_atTop 0)
  filter_upwards [(late.prod_mk late).filter_mono prod_atTop_atTop_eq.ge] with ⟨A, B⟩ ⟨⟨lA, A0⟩, lB, B0⟩ l m W S p eq area top full agrees
  dsimp only at lA A0 lB B0 eq area
  have W0 : 0 < W := area.trans_lt' (by positivity)
  have ng : Cvx (r • (Tests.Space.polar H + N • b)).1 := nef_round (Y := Y) nb r0 N0.le
  have step : Cvx (l - h).1 := by rw [show l - h = A • u + B • v by rw [← eq]; abel]; exact add_mem (nsmul_mem legs.1.1 A) (nsmul_mem legs.2.1 B)
  obtain ⟨sz, mild⟩ := eq ▸ mild legs ng rest (Q ⊞ G₀) A0 B0
  replace rest : Cvx (l - r • (Tests.Space.polar H + N • b)).1 := by rw [← sub_add_sub_cancel l h]; exact step.add rest
  have order {θ δ : ℝ} (k : Cvx (δ • l - θ • l).1) : θ ≤ δ := not_lt.1 fun lt => proper <| by
    replace lt := sub_pos.2 lt
    rw [show -H.1 = (r⁻¹ • ((θ - δ)⁻¹ • (δ • l - θ • l) + (l - r • (Tests.Space.polar H + N • b))) + N • b).1 from
      congrArg Subtype.val (show -Tests.Space.polar H = _ by match_scalars <;> field)]
    exact (((k.const_mul (inv_pos.2 lt).le).add rest).const_mul (inv_pos.2 r0).le).add (nb.const_mul N0.le)
  have am : IsAmple (Y.all.rich H) l := ⟨r, r0, by
    rw [show l - r • (Y.all.axes H).h = l - r • (Tests.Space.polar H + N • b) + (r * N) • b by change l - r • Tests.Space.polar H = _; module]; exact rest.add (nb.const_mul (mul_pos r0 N0).le)⟩
  generalize r • (Tests.Space.polar H + N • b) = g at both mild rest ng
  have nef : Cvx l.1 := by rw [← sub_add_cancel l g]; exact rest.add ng
  have part {g : Deg H} (p : Cvx g.1) (q : Cvx (l - g).1) {θ : ℝ} (m : θ ∈ Set.Icc 0 1) : Dom (Y.all.rich H) l (θ • g) :=
    dom_of (p.const_mul m.1) (by rw [show l - θ • g = l - g + (1 - θ) • g by module]; exact q.add (p.const_mul (sub_nonneg.2 m.2)))
  have self {θ : ℝ} (m : θ ∈ Set.Icc 0 1) : Dom (Y.all.rich H) ((1 : ℝ) • l) (θ • l) := by rw [one_smul]; exact part nef (by rw [sub_self]; exact .zero) m
  have sum {θ} (m : θ ∈ Set.Ioc 0 1) : thinOf k θ (Q ⊞ G₀) + θ * size k (Q ⊞ G₀) ≤ 2 * (μ * w * θ ^ κ) := by
    have := m.1.le; have ext : IsExt Q (Q ⊞ G₀) G₀ := .biprod Q G₀
    grw [(isSize_size k).le_add ext, thinOf, (isSize_thin ..).le_add ext, two_mul]; exact le_of_eq_of_le (by unfold Transport.gauge; ring) (add_le_add (tame θ m) (own θ m))
  have bounded : size k (Q ⊞ G₀) ≤ 2 * (μ * w) := by simpa using (le_add_of_nonneg_left (thin_nonneg ..)).trans (sum (θ := 1) (by simp))
  have left := (Retract.mk biprod.inl biprod.fst biprod.inl_fst : Retract Q (Q ⊞ G₀)).map (tw _ _ c)
  have right := (Retract.mk biprod.inr biprod.snd biprod.inr_snd : Retract G₀ (Q ⊞ G₀)).map (tw _ _ c)
  generalize (tw _ _ c).obj (Q ⊞ G₀) = Ω at sz mild left right
  replace sz : size l Ω ≤ 2 * C * μ * W := by grw [sz, bounded, ← area]; exact le_of_eq (by ring)
  have coker {e g : Deg H} (s) (lo : Cvx (e - l).1) (hi : Cvx (n • l - e).1) (cv : Cvx g.1) : ex ⊤ (E.M.act (e + c) (e + g + c) s).hom.range ≤ cost d n * loss l g s Ω := by
    have row : Cvx e.1 := by rw [← sub_add_cancel e l]; exact lo.add nef
    refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg cn.le (loss_nonneg ..)) ((overs (a := e + c) (b := e + g + c) s (row.add start) ((row.add cv).add start)).trans
      (ENNReal.ofReal_le_ofReal ?_))
    grw [← lossAt_tw, cost_lossAt_le_const_mul_loss (A := Y.all.rich H) (h := l) (K := n) nef (by rw [Nat.cast_smul_eq_nsmul]; exact dom_of row hi), (isSize_loss ..).retract right]
  obtain ⟨G, reads, light, losses⟩ := middle S (l := l) (o := c) (μ := x * W) (ν := fun δ => min (F δ) (f δ + N⁻¹)) p am
    (fun δ _ => le_min (le_add_of_nonneg_right (abs_nonneg _)) (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity))) (fun e lo hi => by
      have := coker (g := (0 : ℝ) • l) 0 lo hi (nef.const_mul le_rfl)
      grw [loss_le_size (A := Y.all.rich H) nef (self (by simp)), sz] at this
      rw [zero_smul, add_zero, map_zero] at this
      exact (ex_mono le_rfl LinearMap.range_zero.le).trans (this.trans (by grw [← x₃]; exact le_of_eq (by ring)))) agrees
  have narrow {θ δ : ℝ} {s e} (θ0 : 0 ≤ θ) (inj : s ∈ injective Y H) (mem : s ∈ Y.all.deg H (θ • l)) (le : θ ≤ δ) (lo : Cvx (e - l).1) (hi : Cvx (n • l - (e + θ • l)).1) :
      ex ⊤ (E.M.act (e + c) (e + θ • l + c) s).hom.range ≤ F δ * (x * W) := by
    obtain ⟨g, t, sec, unit, rfl⟩ := inj
    obtain rfl := DirectSum.degree_eq_of_mem_mem (Y.all.deg H) (Tests.Filtration.of_mem g t) mem fun z => unit.ne_zero (by simpa [Tests.Filtration.value_of sec] using congrArg Y.all.value z)
    have k := ((full (e + θ • l + c) (by rw [show e + θ • l + c - l = e - l + θ • l + c by abel]; exact (lo.add (nef.const_mul θ0)).add start) (by
      rw [show (Generic.reach d + n + d + 2 + m) • l - (e + θ • l + c) = n • l - (e + θ • l) + (m • l - c) + (Generic.reach d + d + 2) • l by module]
      exact (hi.add top).add ((convex P).Convex.nsmul_mem nef _))).2 δ (θ0.trans le)).mono
      (show Cvx (δ • l - θ • l).1 by rw [show δ • l - θ • l = (δ - θ) • l by module]; exact nef.const_mul (sub_nonneg.2 le)) t sec unit
    rw [Fibres.Finer.FibreRefinement.reached, show e + θ • l + c - θ • l = e + c by abel] at k
    have := θ0.trans le
    exact (ex_mono le_rfl (sup_le le_rfl bot_le)).trans (k.trans (by grw [← x1, one_mul, ← mul_assoc, le_abs_self (ν₁ δ * μ₁)]; gcongr; exact le_add_of_nonneg_left this))
  have key {θ s} (m : θ ∈ Set.Icc 0 1) (inj : s ∈ injective Y H) (mem : s ∈ Y.all.deg H (θ • l))
      (k : ∀ e, Cvx (e - l).1 → Cvx (n • l - (e + θ • l)).1 → ex ⊤ (E.M.act (e + c) (e + θ • l + c) s).hom.range ≤ (f θ + N⁻¹) * (x * W)) :=
    losses θ m s inj mem fun δ _ le e lo hi => by
      rw [min_mul_of_nonneg _ _ (by positivity)]; have := m.1; replace le := order le
      exact le_min (narrow m.1 inj mem le lo hi) ((k e lo hi).trans (by unfold f; gcongr))
  have under : (thicks Y H).Under l (fun θ => (2 + (1 + cost d 1) * N) * F θ * (n * x) * W) G := fun θ m => by
    have θ0 := m.1; have F0 : 0 ≤ F θ := by positivity
    suffices thin (injective Y H) l (θ • l) G ≤ (F θ + (1 + cost d 1) * (N * F θ)) * (n * (x * W)) by
      grw [Robustness.Ranks.Kind.gauge, this, light]; linarith only [mul_le_mul_of_nonneg_right (show θ ≤ F θ from le_add_of_nonneg_right (abs_nonneg _)) (show 0 ≤ n * (x * W) by positivity)]
    obtain small | large := le_total (F θ) N⁻¹
    · exact thin_le_of (by positivity) fun s inj mem => (key m inj mem fun e lo hi => (narrow θ0 inj mem le_rfl lo hi).trans
        (by gcongr ?_ * _; exact le_add_of_nonneg_of_le (by positivity) small)).trans (by gcongr ?_ * _; exact le_add_of_le_of_nonneg (min_le_left ..) (by positivity))
    grw [thin_le_size (A := Y.all.rich H) nef (self m), light, ← (inv_le_iff_one_le_mul₀' N0).1 large, ← F0]; simp
  replace reads := reads.weaker (δ := D * η * W) (by grw [← D₂]; exact le_of_eq (by ring))
  refine ⟨G, reads, under, fun τ admits => ?_⟩
  have scale : D * η / y * (y * W) = D * η * W := by field_simp
  rw [← show _ = Products.Rough.shift c Q.obj.chi from funext (Frame.chi_shift Q c)]
  refine (both (l := l) (Q := Bool.rec ((tw _ _ c).obj Q) G) (m := y * W) (by positivity) (fun e => absurd (order (θ := 1) (δ := 0) (by rw [e, smul_zero, smul_zero, sub_self]; exact .zero))
    (by simp)) (sub_add_sub_cancel l.1 h.1 U ▸ step.add has) rest (Bool.forall_bool.2 ⟨⟨⟨thick_iff.2 ((thick.twist c).tendsto nef), ((isSize_size l).retract left).trans (by grw [sz, x₄, xy])⟩,
      (Reads.of_agrees (p := p) fun j i => agrees j (Finset.Icc_subset_Icc_right (by omega) i)).weaker (by grw [scale, ← D₁, mul_assoc])⟩,
      ⟨thick_iff.2 (squeeze_zero' (.of_forall fun _ => thin_nonneg ..) (Eventually.mono (Icc_mem_nhdsGT one_pos) fun θ m =>
        (le_add_of_nonneg_right (mul_nonneg m.1 (size_nonneg ..))).trans (under θ m)) (by
        simpa [F] using ((((tendsto_id.mono_left nhdsWithin_le_nhds).add (lim.mul_const μ₁).abs).const_mul (2 + (1 + cost d 1) * N)).mul_const (n * x)).mul_const W)),
      light.trans (by grw [← mul_assoc, y₁])⟩, scale ▸ reads⟩) (fun i big => ?_) τ admits).trans_eq (by field_simp)
  replace big := Nat.ceil_le.1 big
  have i0 : (0 : ℝ) < i := by linarith only [big, K0]
  obtain ⟨z, inj, mem, le⟩ := mild i big
  have m : (i : ℝ)⁻¹ ∈ Set.Icc 0 1 := ⟨by positivity, Nat.cast_inv_le_one i⟩
  grw [(le_add_of_nonneg_right (mul_nonneg (by positivity) (size_nonneg ..))).trans (sum (θ := (i : ℝ)⁻¹ * K) ⟨by positivity, inv_mul_le_one_of_le₀ (by linarith only [big, K0]) i0.le⟩),
    bounded] at le
  generalize (i : ℝ)⁻¹ = θ at m mem le
  have θ0 := m.1
  replace le : thin (injective Y H) l (θ • g) Ω + loss l (θ • (l - g)) z Ω ≤ (f θ + N⁻¹) * W := le.trans <| by
    have p : (0 : ℝ) ≤ A * B * w := by positivity
    grw [← area]; unfold f; linarith only [mul_le_mul_of_nonneg_right (add_le_add lA lB) p, mul_nonneg θ0 p]
  have factor {g k : Deg H} {s t} (e : θ • g + θ • k = θ • l) (p : Dom (Y.all.rich H) l (θ • g)) (q : Dom (Y.all.rich H) l (θ • k)) (u : s ∈ injective Y H) (v : t ∈ injective Y H)
      (a : s ∈ Y.all.deg H (θ • g)) (b : t ∈ Y.all.deg H (θ • k)) (le : loss l (θ • g) s Ω + loss l (θ • k) t Ω ≤ (f θ + N⁻¹) * W) :
      loss l (θ • g) s G ≤ (1 + cost d 1) * ((f θ + N⁻¹) * (n * (x * W))) := by
    have both {s} (u : s ∈ injective Y H) (a : s ∈ Y.all.deg H (θ • l)) (le : loss l (θ • l) s Ω ≤ (1 + cost d 1) * ((f θ + N⁻¹) * W)) : loss l (θ • l) s G ≤ (f θ + N⁻¹) * (n * (x * W)) :=
      (key m u a fun e lo hi => (coker (g := θ • l) s lo (by rw [show n • l - e = n • l - (e + θ • l) + θ • l by abel]; exact hi.add (nef.const_mul θ0)) (nef.const_mul θ0)).trans
        (by grw [le, ← x₂]; exact le_of_eq (by ring))).trans (by grw [min_le_right])
    have e' := (add_comm ..).trans e
    grw [loss_factor nef q a b, e, both (mul_injective v u) (e' ▸ SetLike.mul_mem_graded b a) (by grw [← e, loss_mul nef p a, le]),
      both (mul_injective u v) (e ▸ SetLike.mul_mem_graded a b) (by grw [← e', loss_mul nef q b, add_comm (loss ..), le])]
    exact le_of_eq (by ring)
  have p := part ng rest m; have q := part rest (by rwa [sub_sub_cancel]) m
  obtain ⟨s, sec, unit, -⟩ := Free.exists_scalar Y (D := (θ • g).1) (ng.const_mul θ0)
  have some : Y.all.of (θ • g) s ∈ injective Y H := ⟨_, s, sec, unit, rfl⟩
  refine ⟨z, inj, mem, Bool.forall_bool.2 ⟨(add_le_add ((isSize_thin ..).retract left) ((isSize_loss ..).retract left)).trans (by grw [le, ← y1, one_mul]), ?_⟩⟩
  exact (add_le_add (thin_le_of (by positivity) fun s u a => factor (by module) p q u inj a mem (by grw [loss_le_thin u a, le]))
    (factor (by module) q p inj some mem (Tests.Filtration.of_mem ..) (by grw [loss_le_thin some (Tests.Filtration.of_mem ..), add_comm, le]))).trans (by grw [← y₂]; exact le_of_eq (by ring))

end FormsAsCovers.Summit.Strong
