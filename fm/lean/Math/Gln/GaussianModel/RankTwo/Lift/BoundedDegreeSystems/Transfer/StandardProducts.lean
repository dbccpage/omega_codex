import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Transfer.LinkedFrames
import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Transfer.ExactFrames
import Gln.GaussianModel.RankTwo.Heights.Frames.SmallFrames
import Gln.GaussianModel.RankTwo.Heights.Frames.PolynomialRates

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lift Points Set Filter Topology Fine Space

structure Fine.Tiny (C x y : ℝ) : Prop where
  pos : 0 < y
  le : y ≤ x
  half : x ≤ 1 / 2
  le_pow : C * y ≤ x ^ 99

theorem Fine.moderate_tiny (C : ℝ) : Moderate (Tiny C) := (moderate_le C 99).mono fun _ _ _ h p l k => ⟨p, l, h, k⟩

theorem Fine.Tiny.bound {C x y : ℝ} (h : Tiny C x y) (c : ℝ) (m n : ℕ) (l : c ≤ C := by linarith) (k : n + m ≤ 99 := by norm_num) : c * x⁻¹ ^ m * y ≤ x ^ n := by
  have p := h.pos; have q := p.trans_le h.le
  rw [mul_right_comm, inv_pow, mul_inv_le_iff₀ (by positivity), ← pow_add]
  grw [l, h.le_pow]; exact pow_le_pow_of_le_one q.le (by linarith [h.half]) k

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E}

def Huge.Matched (ℋ : Huge S j) (B X X' : Samp ℋ.K ℋ.Q.P) (H η c : ℝ) : Prop := ∃ (M N N' G G' : Space ℋ.K ℋ.Q.P) (R : _),
  ℋ.Multiplier (M * N * G) (N' * G') R H η c ∧ M.Valid ∧ N.Valid ∧ N'.Valid ∧ G.IsConst ∧ G'.IsConst ∧ Disjoint M.sites N.sites ∧
    Disjoint (M * N).sites G.sites ∧ Disjoint N'.sites G'.sites ∧ M.toSample₂ = B ∧ N.toSample₂ = X ∧ N'.toSample₂ = B * X'

namespace Huge.Matched
variable {ℋ : Huge S j} {B X X' V : Samp ℋ.K ℋ.Q.P} {𝒰 : Set (Set ℋ.Q.P)} {H η c e κ a b A ε ζ μ : ℝ} (h : ℋ.Matched B X X' H η c)
include h

theorem numbers (x : (B * X').Hulls ℋ.Q.w ℋ.γ 𝒰 κ a b H ε) (y : (B * X').Matches V ℋ.γ κ a b A H ε) (k : 0 < κ) (s : 2 * η * H ≤ e) (f : c ≤ e * κ)
    (e0 : 0 ≤ e) (o : 1 ≤ H) (la : a ≤ H) (lb : b ≤ H) (lA : A ∈ Icc 0 H) :
    (B * X).Hulls ℋ.Q.w ℋ.γ 𝒰 κ a b H (ε + 7 * H ^ 3 * e) ∧ (B * X).Matches V ℋ.γ κ a b A H (ε + 7 * H ^ 3 * e) := by
  obtain ⟨M, N, N', G, G', R, h, m, n, n', g, g', d, d₁, d₂, rfl, rfl, q⟩ := h
  rw [← q] at x y; rw [← Space.toSample_mul m n d]
  exact ⟨(h.hulls (m.mul n d) n' g g' d₁ d₂ k s f e0 la lb x).mono le_rfl (by gcongr; nlinarith [sq_nonneg H]),
    (h.matched (m.mul n d) n' g g' d₁ d₂ k s f e0 la lb y lA).mono le_rfl (by gcongr; nlinarith [sq_nonneg H])⟩

theorem maximum (x : (B * X').Maximum ℋ.Q.w ℋ.γ 𝒰 H ε) (bal : B.BalancedAt ℋ.γ H ζ μ) (p : 0 < μ) (H0 : 0 < H) (f : c ≤ e * μ) :
    X.Maximum ℋ.Q.w ℋ.γ 𝒰 H (ε + 4 * η * H + e + H * ζ) := by
  obtain ⟨M, N, N', G, G', R, h, m, n, n', g, g', d, d₁, d₂, rfl, rfl, q⟩ := h
  rw [mul_comm M, mul_assoc] at h; have ⟨d₃, d₄⟩ := disjoint_union_left.1 d₁; have := g.1.rank_pos
  exact h.maximum n n' (m.mul g.1 d₃) g' (d.symm.union_right d₄) d₂ (Space.toSample_mul m g.1 d₃ ▸ bal.mul (g.1.hasRank _)) p H0 f (q ▸ x)

end Huge.Matched

namespace Legs
variable [Complete E] [IsRich E] {𝓛 : Legs S j}

theorem HasMultipliers.matched (h : 𝓛.HasMultipliers) : Moderate fun η ζ => ∀ H ≥ 1, ∀ᶠ z in 𝓝[>] 0, ∀ᶠ δ in 𝓝[>] 0, ∀ ⦃a s s' D D' Z b⦄,
    Plain ζ δ a s → Plain ζ δ a s' → Degrees S j (fun _ => ζ) D → Degrees S j (fun _ => ζ) D' → Degrees S j (fun _ => b) Z → (∀ i, a i ∈ Icc 0 H) → b ≤ H →
    ∀ᶠ p in bases S j z, 𝓛.Likely η fun u => ∀ ⦃M Y Y'⦄, 𝓛.Holds u (p.1 * Z) M → 𝓛.Holds u D Y → 𝓛.Holds u D' Y' →
      (M.toSample₂ * 𝓛.plain u s).BalancedAt 𝓛.Q.w H ζ ((a 0 + b) * (a 1 + b) * p.2) → (M.toSample₂ * 𝓛.plain u s').BalancedAt 𝓛.Q.w H ζ ((a 0 + b) * (a 1 + b) * p.2) →
      𝓛.Matched M.toSample₂ (Y.toSample₂ * 𝓛.plain u s) (Y'.toSample₂ * 𝓛.plain u s') H η (η * H ^ 3 * p.2) := Moderate.mono h fun η ζ _ _ ζ0 _ h H o => by
  have l := le_mul_of_one_le_right ζ0.le o; have H0 : 0 < H := one_pos.trans_le o
  refine (h H H0).mono fun z h => h.mono fun δ h a s s' D D' Z b ps ps' d d' dZ la lb => ?_
  filter_upwards [h a (cond · s s') (cond · D D') {Z} la (Bool.forall_bool.2 ⟨ps'.mono l, ps.mono l⟩)
    (Bool.forall_bool.2 ⟨d'.mono fun _ => l, d.mono fun _ => l⟩), Heights.eventually_isUpperBaseAt ∅] with p h late
  refine h.mono fun u h M Y Y' m y y' bal bal' => ?_
  have copy {D Y} (y : 𝓛.Holds u D Y) (s) {T} (c : Set.Countable T) : ∃ N : Space _ _, N.Valid ∧ Disjoint T N.sites ∧ N.toSample₂ = Y.toSample₂ * 𝓛.plain u s :=
    let ⟨_, n, e⟩ := y.exists_mul_plain s
    let ⟨N, v, d, _, f⟩ := Space.exists_off (congrFun n.valid.rank_toSample) n.valid.rank_pos c; ⟨N, v, d, f.trans e⟩
  obtain ⟨N, n, d₁, e⟩ := copy y s m.valid.countable
  obtain ⟨N', n', d₂, e'⟩ := copy y' s' (m.valid.countable.union n.countable)
  obtain ⟨d₂, d₃⟩ := disjoint_union_left.1 d₂
  obtain ⟨G, A, g, link, h⟩ := h (cond · N N') (Bool.forall_bool.2 ⟨⟨n', _, y'.lattice, e'⟩, n, _, y.lattice, e⟩) d₃ _ m.valid.countable (Bool.forall_bool.2 ⟨d₂, d₁⟩)
  have := late.pos; have := (la 0).1; have := (la 1).1; have : 0 ≤ b := dZ.nonneg 0
  obtain ⟨R, oR, sh, f⟩ := h Z (by simp) _ M dZ (fun _ => lb) m le_rfl <| Bool.forall_bool.2
    ⟨by rw [cond, Space.toSample_mul m.valid n' d₂, e', mul_comm Y'.toSample₂, ← mul_assoc]; exact y'.lattice.balancedAt bal',
     by rw [cond, Space.toSample_mul m.valid n d₁, e, mul_comm Y.toSample₂, ← mul_assoc]; exact y.lattice.balancedAt bal⟩
  refine ⟨M, N, M * N', G true, G false, R, ?_, m.valid, n, m.valid.mul n' d₂, (g _).1, (g _).1, d₁, (g true).2, (g false).2, rfl, e,
    e' ▸ Space.toSample_mul m.valid n' d₂⟩
  rw [mul_assoc M, mul_assoc M]
  exact ⟨H0.le, ⟨_, link.mul m.valid (d₁.union_right (disjoint_union_left.1 (g true).2).1) H0.le, sh⟩, oR, f true, f false⟩

theorem HasMultipliers.fine (h : 𝓛.HasMultipliers) (F : 𝓛.HasBaseFrames) (P : 𝓛.SeesPoints) : Moderate fun η ζ => ∀ 𝒰, ∀ A ∈ Icc η η⁻¹,
    ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ x in Fine.filter, ∃ W, Degrees S j (fun _ => η) (prod S j W) ∧ ∀ ⦃a s D⦄, (∀ i, a i ∈ Icc η η⁻¹) → Plain ζ δ a s →
      Degrees S j (fun _ => ζ) D → ∀ᶠ p in bases S j x.1⁻¹, 𝓛.Likely η fun u => ∀ ⦃M Y⦄, 𝓛.IsFine 𝒰 x u p M → 𝓛.Holds u D Y →
        let Z := M.toSample₂ * 𝓛.plain u W * (Y.toSample₂ * 𝓛.plain u s)
        let 𝒱 := preimage 𝓛.Q.plane '' 𝒰
        (Y.toSample₂ * 𝓛.plain u s).Maximum 𝓛.Q.w 𝓛.γ 𝒱 η⁻¹ η ∧ Z.Hulls 𝓛.Q.w 𝓛.γ 𝒱 (p.2 / u.1.exp) (a 1) (u.1.exp * a 0) η⁻¹ η ∧
          Z.Matches (𝓛.plain u (exactly x (Pi.single 1 A))) 𝓛.γ (p.2 / u.1.exp) (a 1) (u.1.exp * a 0) A η⁻¹ η := by
  obtain ⟨c, c1, ex⟩ := 𝓛.exists_exp_le
  have T := moderate_tiny (99 + 2 * c)
  refine (T.trans <| T.trans <| P.balancedAt.trans <| T.trans <| h.matched.trans <| T.trans <| Moderate.trans F T).mono ?_
  rintro η ζ η0 η1 ζ0 - ⟨h, -, hη, t₁, g, -, gh, t₂, σ, ζσ, σg, sees, e, -, eσ, t₃, ξ, -, ξe, link, ν, -, νξ, t₄, τ, -, τν, F, t₅⟩ 𝒰 A lA
  have h0 := t₁.pos; have σ0 := ζ0.trans_le ζσ; have e0 := t₃.pos; have ν0 := t₄.pos; have ξ0 := ν0.trans_le νξ; have τ0 := ζ0.trans_le t₅.le
  have i1 : 1 ≤ η⁻¹ := (one_le_inv₀ η0).2 (by linarith)
  have cH : 2 * c * η⁻¹ ≤ h⁻¹ := by rw [← one_div h, le_div_iff₀ h0]; simpa using t₁.bound (2 * c) 1 0
  have b₁ := t₂.bound 99 4 1; have b₂ := t₃.bound 2 4 3; have b₃ := t₄.bound 99 0 2; have b₄ := t₅.bound 2 0 2; have b₅ := t₄.bound 1 1 1
  grw [← inv_anti₀ σ0 (σg.trans gh)] at b₂; grw [← inv_anti₀ ξ0 (by linarith : ξ ≤ h)] at b₅
  generalize h⁻¹ = H at *
  simp only [pow_zero, pow_one, mul_one, one_mul] at b₁ b₃ b₄ b₅
  have iH : 2 * η⁻¹ ≤ H := by nlinarith only [cH, c1, i1]
  have H1 : 1 ≤ H := by linarith
  have pw (x) (_ : 0 < x) (n) (_ : n ≤ 4) : H ^ n * x ≤ H ^ 4 * x := by gcongr
  have := pw σ σ0 0 (by simp); have := pw σ σ0 1 (by simp); have := pw σ σ0 3 (by simp); have := pw e e0 1 (by simp); have := pw e e0 3 (by simp)
  have : σ ^ 3 ≤ σ := pow_le_of_le_one σ0.le (by linarith) (by simp)
  have : ξ ^ 2 ≤ ξ := pow_le_of_le_one ξ0.le (by linarith) (by simp)
  have ζτ := t₅.le; have := pw g t₂.pos 1 (by simp); have : H ^ 4 * σ ≤ H ^ 4 * g := by gcongr
  obtain ⟨z, ⟨link, F⟩, z0, zτ⟩ := (((link H H1).and (F H H1 τ ⟨τ0, le_rfl⟩)).and (Ioc_mem_nhdsGT τ0)).exists
  filter_upwards [link, F, Ioc_mem_nhdsGT ζ0] with δ link F ⟨δ0, δζ⟩
  filter_upwards [eventually_pos, eventually_plain δ0 H, tendsto_inv.eventually (Ioc_mem_nhdsGT z0), 𝓛.eventually_isBaseOn 𝒰 τ0 δ0,
    𝓛.eventually_models 𝒰 σ0 σ0 H H 3, 𝓛.eventually_balanced 𝒰 σ0 (one_pos.trans_le H1) σ0 H 3] with x x0 pl ⟨_, xz⟩ base models small
  have p₁ := pl (fun _ => τ) fun _ => ⟨τ0.le, by linarith⟩; have p₂ := pl (fun _ => σ) fun _ => ⟨σ0.le, by linarith⟩
  have nW := (near_exactly x0 fun _ => τ0.le).add (near_exactly x0 fun _ => σ0.le)
  have dW := ((p₁.add p₂).degrees (j := j)).mono (b := fun _ => σ + 3 * τ) fun _ => by dsimp; linarith
  refine ⟨_, dW.mono fun _ => by linarith, fun a s D la ps dD => ?_⟩
  have a0 (i) : a i ∈ Icc 0 H := ⟨η0.le.trans (la i).1, by linarith [(la i).2]⟩
  have pe := (pl a a0).mono δζ
  replace F {s} (p : Plain ζ δ a s) := F _ _ _ (fun i => by dsimp; constructor <;> linarith [(la i).1, (la i).2]) ((p₂.add p).mono (by linarith)) p₁
  refine Eventually.filter_mono (bases_mono xz) ?_
  filter_upwards [F ps, F pe, Heights.eventually_isUpperBaseAt ∅, link (ps.mono (by linarith)) (pe.mono (by linarith)) (dD.mono fun _ => by linarith)
    (Degrees.one.mono fun _ => ξ0.le) dW a0 (by linarith)] with p F₁ F₂ late link
  refine (((F₁.and F₂).and link).of_le (by linarith)).mem.mono fun u ⟨m, ⟨F₁, F₂⟩, link⟩ M Y f y => ?_
  obtain ⟨B, b, eB⟩ := f.exists_mul_plain ((exactly x fun _ => τ) + exactly x fun _ => σ)
  obtain ⟨⟨_, _⟩, _, _⟩ := And.intro (la 0) (la 1)
  have κ0 := f.pos; have := (a0 0).1; have := (a0 1).1
  have raise {s} (h : (M.toSample₂ * 𝓛.plain u ((exactly x fun _ => τ) + ((exactly x fun _ => σ) + s))).BalancedAt 𝓛.Q.w H ν ((σ + a 0) * (σ + a 1) * p.2)) :
      (B.toSample₂ * 𝓛.plain u s).BalancedAt 𝓛.Q.w H ξ ((a 0 + (σ + 3 * τ)) * (a 1 + (σ + 3 * τ)) * p.2) := by
    rw [eB, mul_assoc, ← Huge.plain_add, add_assoc]
    refine (h.raise (τ := ξ / 2) ?_).mono le_rfl (by linarith)
    have k (i) : (1 - ξ / 4) * (a i + (σ + 3 * τ)) ≤ σ + a i := by
      linarith [mul_le_mul_of_nonneg_left (by linarith [(la i).1] : ξ ≤ a i + (σ + 3 * τ)) ξ0.le]
    have : 0 ≤ 1 - ξ / 4 := by linarith
    grw [← k 0, ← k 1, (by linarith [sq_nonneg ξ] : 1 - ξ / 2 ≤ (1 - ξ / 4) ^ 2)]; apply le_of_eq; ring
  replace link := link b y .one (raise (F₁ M (base u m f))) (raise (F₂ M (base u m f)))
  rw [samp_one_eq_one, one_mul, eB] at link
  have lA' : A ∈ Icc 0 (2 * η⁻¹) := ⟨η0.le.trans lA.1, by linarith [lA.2]⟩
  have X := (models u m f (nW.add (near_exactly x0 (a0 · |>.1))) (by norm_num) (fun i => by dsimp; constructor <;> linarith [(la i).1, (la i).2]) A
    ⟨by linarith [lA.1], lA'.2.trans iH⟩).near (a' := a) (d := 2 * σ) κ0.le σ0.le (ex u m).1 c1 (by linarith) (by linarith)
    (fun i => by simp only [mem_Icc, abs_le, Pi.add_apply]; and_intros <;> linarith [(la i).1, (la i).2]) ⟨lA', lA', by simp [σ0.le]⟩
  rw [Huge.plain_add, ← mul_assoc] at X
  have cH' : c ≤ H := by nlinarith only [cH, c1, i1]
  have : 40 * H ^ 3 * (c * (2 * σ)) ≤ 40 * H ^ 3 * (H * (2 * σ)) := by gcongr
  have gauss := sees m ((late.degrees.mul dW).mono (b := fun _ => 2 * σ) fun _ => by linarith) (eB ▸ b.lattice)
    (small u m f nW (by norm_num) fun _ => by dsimp; constructor <;> linarith) (by nlinarith only [iH, i1, σ0]) (by positivity) (by dsimp; positivity) _ Huge.γ_mem
  obtain ⟨r₁, r₂⟩ := link.numbers (e := σ) (by simpa only [mul_assoc] using X.hulls) (by simpa only [mul_assoc] using X.matched) (by positivity) (by linarith)
    (by rw [← mul_div_assoc, le_div_iff₀ u.1.exp_pos]; grw [(ex u m).1, cH']; linarith [mul_le_mul_of_nonneg_right (by linarith : H ^ 4 * e ≤ σ) κ0.le])
    σ0.le H1 (a0 1).2 (by grw [(ex u m).1, (la 0).2]; linarith) ⟨lA'.1, lA'.2.trans iH⟩
  refine ⟨(link.maximum (e := σ) (by simpa only [mul_assoc] using X.maximum) gauss (by dsimp; positivity) (by positivity) ?_).mono (by linarith) (by linarith),
    r₁.mono (by linarith) (by linarith), r₂.mono (by linarith) (by linarith)⟩
  refine le_trans (b := σ * (σ * σ * p.2)) ?_ (by dsimp; gcongr <;> linarith)
  linarith [mul_le_mul_of_nonneg_right (by linarith [pow_pos σ0 3] : H ^ 3 * e ≤ σ ^ 3) κ0.le]

end Legs
end RankTwoForms.Heights
