import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Degrees.Main

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Degrees

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Set Link Summit.Prime.StrongRankDescent
open Grand.Limit (Divisors IsConvex)
open Transport (ground fixed IsAmple)
open Covers (Cvx In)
open Robustness.Exact (plan HasCorners)

variable {P₀ P κ J : Type} [Divisors P₀] [Divisors P] {d₀ d n : ℕ} {X₀ : Summit.Model P₀ d₀} {X : Summit.Model P d} {H : (convex P).Convex} {H' : (convex (P × ℝ)).Convex} {W : P → ℝ}

theorem exists_lean (k : Prime.Strong.IsAbove X H H') : ∃ u : Deg H', ∃ c ≥ 0, IsLean u.1 0 c ∧ (u.1 ⟨·, 0⟩) = H.1 ∧ H'.1 ≤ u.1 ∧ Cvx (u - Tests.Space.polar H') := by
  obtain ⟨c, pos, le⟩ := (ExactTestTheory.eventually_sloped (Z := H'.1) H'.2).exists
  refine ⟨Tests.Space.polar H' + c • ⟨_, k.ends⟩, 2 * c, by positivity, fun x => ?_, .trans (funext fun x => show H'.1 (x, 0) + c * |0| = _ by simp) k.polar,
    fun x => le_add_of_nonneg_right (mul_nonneg pos (abs_nonneg _)), ((Cvx.of (a := ⟨_, k.ends⟩) Prime.Strong.convex_ends).smul pos).congr⟩
  change H'.1 x + c * |x.2| - (H'.1 (x.1, 0) + c * |0|) ∈ _
  rw [abs_zero]; constructor <;> linarith [abs_le.1 (le x)]

variable (X H' W) in
structure Fixed (σ : ℝ) where
  (w q u Z E : Deg H')
  t : ℚ
  R : ℕ
  eq : w.1 = W ∘ Prod.fst ∧ E.1 = (|·.2|)
  ample : IsAmple (X.line.self.all.rich H') u
  eff : ∃ c > (0 : ℝ), c • H'.1 ≤ (w + u).1
  lean : ∃ c ≥ 0, IsLean q.1 0 0 ∧ IsLean u.1 0 c ∧ IsLean Z.1 t σ
  nef : Cvx q ∧ Cvx ((stretch d)⁻¹ • w - q) ∧ Cvx (Z - (t : ℝ) • E)
  bounded : ∃ C > (0 : ℝ), Z.1 ∈ Icc 0 (C • H'.1)
  pos : 0 < (t : ℝ) ∧ 0 < σ
  big : X.line.IsBig H' ∧ ∃ c > (0 : ℝ), c • X.line.first ≤ H'.1

structure Aimed [NeZero d] {V σ δ} (S : Shape X H' V σ) (A : PolarisationComparisonData X.line H' V δ) (m : Middle H H') (z : Deg H') (B : Set X.F) (a : κ → Deg H × X.F) (φ : ℝ → J → X.line.F) (ε : ℝ) : Prop where
  eq : A.k = S.k ∧ A.p = S.p ∧ A.𝒵 = {z.1}
  slight : σ ≤ ε * S.t
  placed {L : ℕ} {ζ Λ : ℝ} : 2 * (L + 1) * ε < ζ → S.t ≤ Λ → IsPlaced A L (ζ * Λ)
  orders {Y : X.Over} (T : PolarisedCircleProduct Y H H') {ψ : X.line.F →+* X.F} : IsSubst ψ → (∀ k, ∃ e σ q, Covers.IsRatio (m.μ S.p) A.θ (a k).1 e (ground X.self (ev (a k).2)) σ q) ∧
    ∀ N K ⦃y η⦄, 2 * ε ≤ η → (S.t : ℝ) ≤ T.L → (∀ t ∈ (plan (d + 1)).steps, y t ∈ monomials X (m.μ (t • S.e))) →
      Orders T A ψ (S.order m N K z B (range a) y) φ (X.toLine.change.hom <| y ·) N K η

theorem exists_within {α : Type} [MulAction 𝔖 α] [Nominal α] (x : α) {S T : Set Site} (count : S.Countable) (inf : (T \ S).Infinite) :
    ∃ γ : 𝔖, (∀ s ∈ S, γ s = s) ∧ Lies (S ∪ T) (γ • x) := by
  classical
  obtain ⟨C, -, few, fix⟩ := Nominal.lies x
  obtain ⟨⟨n, inj⟩, ⟨e⟩⟩ := And.intro (countable_iff_exists_injOn.1 few) (Nonempty.intro inf.natEmbedding)
  obtain ⟨γ, eq⟩ := Site.exists_extend (count.union few) (f := fun s => if s ∈ S then s else e (n s)) fun s a t b h => by
    dsimp only at h; split_ifs at h with p q q
    exacts [h, ((e _).2.2 (h ▸ p)).elim, ((e _).2.2 (h ▸ q)).elim, inj (a.resolve_left p) (b.resolve_left q) (e.injective (Subtype.ext h))]
  refine ⟨γ, fun s m => (eq s (.inl m)).trans (if_pos m), ((show Lies C x from ⟨C, le_rfl, few, fix⟩).image γ).mono (image_subset_iff.2 fun s m => ?_)⟩
  rw [mem_preimage, eq s (.inr m)]; split_ifs with p
  exacts [.inl p, .inr (e _).2.1]

theorem ratio_copy {p u e : Deg H} {θ f σ q} (h : Covers.IsRatio p θ u e (ground X.self f) σ q) (γ : 𝔖) : Covers.IsRatio p θ u e (ground X.self (γ • f)) (γ • σ) (γ • q) := by
  have fn s : X.self.fn (γ • s) = γ • X.self.fn s := (UltraPower.smul_mk ..).symm
  refine ⟨h.1, h.2, X.self.hasSwaps.copy _ h.den, X.self.hasSwaps.copy _ h.num, by rw [fn, Laurent.rank_smul]; exact h.rank, ?_⟩
  rw [show ground X.self (γ • f) = γ • ground X.self f from map_smul ((UltraPower.diag _).comp ((UltraPower.diag _).comp X.self.change.hom)) .., fn, fn, ← smul_mul', ← smul_sub,
    Laurent.rank_smul]
  exact h.near

variable {ν : Type} [Fintype ν]

set_option maxHeartbeats 600000 in
theorem exists_summed {ρ} (f : X₀.Hom X (· ∘ ρ)) (le : d₀ ≤ d) (J : ℕ) {𝓣 : Finset ℚ} {U : P₀ × ℝ → ℝ} {O : ν → _} {q} (unit : ∀ t ∈ 𝓣, (t : ℝ) ∈ Icc 0 1)
    (poly : ∀ p, ∀ t ∈ 𝓣, IsPoly X.line ((t : ℝ) • U ∘ Prod.map ρ id + O p) ∧ IsPoly X.line (q - ((t : ℝ) • U ∘ Prod.map ρ id + O p))) :
    ∃ C : ν → ℝ, (∀ p, 0 < C p) ∧ ∃ (κ : Type) (_ : Finite κ), ∀ {H₀ : (convex (P₀ × ℝ)).Convex} {H'} (dom : H₀.1 ∘ Prod.map ρ id ∈ Deg H') {F : ν → _} {B I} {𝒮 : Scale I H₀} {τ : ν → _} {coef : ν → ℝ} {test : I → Transport.Test H'}
    {u Q Z : Deg H₀} {o : ν → Deg H'} {K δ θ α s ω},
    letI π := f.line.isPull.deg dom
    (∀ p, Decided (F p) { 𝒮 with t := τ p } u Q Z J 𝓣 K (C p * δ) θ α s (Covers.modulus (d₀ + 1) ω 1)) → (∀ p, HasBase f (F p) B) →
    (∀ i (Y : X.line.Over) (E : Y.Cx H'), Transport.IsThick E → test i E.obj.chi = ∑ p, coef p * τ p i (E.obj.chi <| π · + o p)) →
    (∀ p, (F p).letters ⊆ range X₀.toLine.change.hom) → (∀ p, (K • Q).1 = U ∧ (o p).1 = O p) →
    0 < K ∧ s ≤ 1 ∧ 0 ≤ δ ∧ θ ∈ Ioc 0 1 ∧ 10 * ω θ ≤ δ ∧ Tendsto ω (𝓝[>] 0) (𝓝 0) → IsAmple (X₀.line.self.all.rich H₀) u ∧ Cvx Q ∧ Cvx Z → LinearIndependent ℝ ![π Q, π Z] →
    ∀ ⦃T : Set Site⦄, T.Infinite → ∃ a : κ → X.F, Lies T a ∧
      ∀ᶠ i in 𝒮.l, ∀ {V σ} (S : Shape X H' V σ), S.q.1 = q → S.Z = π (K • 𝒮.N i • Z) → Cvx (S.p - (2 * (d₀ + 2) : ℝ) • π (K • (Q + u + 𝒮.N i • Z))) → (∀ p, In 1 S.p (o p)) →
      (∀ z ∈ 𝒮.𝒵 i, 0 ≤ z) → ∃ (𝓕 : _) (g : κ → _), Decide₂ 𝓕 S.p 0 S.q S.Z ((· ∘ Prod.map ρ id) '' 𝒮.𝒵 i) (test i) δ θ ((∑ p, |coef p|) * α) ω (range g) s ∧
        (∀ k, (∃ e σ q, Covers.IsRatio S.p θ S.q e (ground X.line.self (g k)) σ q) ∧ ∃ r, g k = coord X r * X.toLine.change.hom (a k)) ∧
        ∀ ψ, IsSubst (X := X) ψ → ∀ b : ℝ, 𝓕 b ≤ sections X.line ↑(b • S.Z) ∧ ∀ᶠ f in 𝓕 b, ev (ψ (ev (od f))) ∈ (B : Set X.F) ∩ {x | Lies takenᶜ x} := by
  choose C pos κ fin main using fun p => exists_withLetters f le J unit (poly p)
  refine ⟨C, pos, Σ p, κ p, inferInstance, ?_⟩
  intro H₀ H' dom F B I 𝒮 τ coef test u Q Z o K δ θ α s ω decided base sum letters eq numbers nef free T inf
  choose a each using fun p => main p (H' := H') dom (decided p) (base p) (letters p) (eq p) numbers nef free
  obtain ⟨γ, -, on⟩ := exists_within (fun k : Σ p, κ p => a k.1 k.2) (T := T) countable_empty (by rwa [diff_empty])
  refine ⟨fun k => γ • a k.1 k.2, on.mono (empty_union T).le, (eventually_all.2 each).mono fun i each V σ S e₁ e₂ fits inside zero => ?_⟩
  choose 𝓕 g D ratio near using fun p => each p S e₁ e₂ fits (inside p) zero
  refine ⟨(⨆ p, 𝓕 p ·), fun k => γ • g k.1 k.2, fun Y E R sites taken apart fine tied keeps => ?_, fun k => (ratio k.1 k.2).imp (fun ⟨_, _, _, h⟩ => ⟨_, _, _, ratio_copy h γ⟩)
    (.imp fun r e => by dsimp only; rw [e, smul_mul', map_smul, word_fixed (new_word r)]),
    fun ψ sub b => ⟨iSup_le (near · ψ sub b |>.1), eventually_iSup.2 (near · ψ sub b |>.2)⟩⟩
  rw [sum i Y _ (fine true).1.thick, sum i Y _ (fine false).1.thick, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [← mul_sub, abs_mul]; refine (mul_le_mul_of_nonneg_left · (abs_nonneg _)) 
    (D p (taken := γ.toEmbedding.trans taken) (apart.mono_right (range_comp_subset_range γ taken)) fine (fun a m => ?_) (forall_mem_range.2 fun k => by
      rw [← Values.move_smul_eq (J := taken) (g := γ) (Nominal.lies (g p k)) fun _ _ => rfl]; exact keeps _ ⟨⟨p, k⟩, rfl⟩))
  exact ⟨(tied a m).graph, fun b x c y l δ z => ((tied a m).base b x c y l δ z).imp fun _ => .imp_right (·.filter_mono (Filter.map_mono (le_iSup (𝓕 · (c - b)) p)))⟩

set_option maxHeartbeats 600000 in
theorem exists_aimed [NeZero d] [Fintype κ] [Finite J] {ρ} (f : X₀.Hom X (· ∘ ρ)) (le : d₀ ≤ d) {v : κ → X.E n} (top : HasCorners v W) {φ : ℚ≥0 → ℝ → J → X.line.F}
    (words : Exact.AreWords (corners v) φ) (mono : ∀ i, ∀ t ∈ (plan (d + 1)).steps, ∀ j, φ i t j ∈ monomials X.line (t • fun x => W x.1 + (i.1 : ℝ) * |x.2|)) (J₀ : ℕ) {𝓣 : Finset ℚ}
    {U : P₀ × ℝ → ℝ} {O : ν → _} {q} (unit : ∀ t ∈ 𝓣, (t : ℝ) ∈ Icc 0 1)
    (poly : ∀ p, ∀ t ∈ 𝓣, IsPoly X.line ((t : ℝ) • U ∘ Prod.map ρ id + O p) ∧ IsPoly X.line (q - ((t : ℝ) • U ∘ Prod.map ρ id + O p))) :
    ∃ C : ν → ℝ, (∀ p, 0 < C p) ∧ ∃ (ι : Type) (_ : Finite ι), ∀ {H₀ : (convex (P₀ × ℝ)).Convex} {H H'} (dom : H₀.1 ∘ Prod.map ρ id ∈ Deg H') (m : Middle H H') {F : ν → _} {B I} {𝒮 : Scale I H₀} {τ : ν → _} {coef : ν → ℝ} {test : I → Transport.Test H'}
    {u Q Z : Deg H₀}
    {z : I → Deg H₀} {o : ν → Deg H'} {K δ θ θ' α s ω σ} (G : Fixed X H' W σ), letI π := f.line.isPull.deg dom
    (∀ p, Decided (F p) { 𝒮 with t := τ p } u Q Z J₀ 𝓣 K (C p * δ) θ α s (Covers.modulus (d₀ + 1) ω 1)) → (∀ p, HasBase f (F p) B) →
    (∀ i (Y : X.line.Over) (E : Y.Cx H'), Transport.IsThick E → test i E.obj.chi = ∑ p, coef p * τ p i (E.obj.chi <| π · + o p)) →
    (∀ p, (F p).letters ⊆ range X₀.toLine.change.hom) → (∀ p, (K • Q).1 = U ∧ (o p).1 = O p) →
    0 < K ∧ s ≤ 1 ∧ 0 ≤ δ ∧ θ ∈ Ioc 0 1 ∧ 10 * ω θ ≤ δ ∧ Tendsto ω (𝓝[>] 0) (𝓝 0) → IsAmple (X₀.line.self.all.rich H₀) u ∧ Cvx Q ∧ Cvx Z → LinearIndependent ℝ ![π Q, π Z] →
    θ' ∈ Ioc θ 1 → G.q.1 = q ∧ G.Z = K • π Z → 2 * (d₀ + 2) * stretch d ≤ G.R → Cvx ((stretch d)⁻¹ • (G.w + G.u) - (2 * (d₀ + 2) : ℝ) • K • π (Q + u)) →
    (∀ p, In (stretch d)⁻¹ (G.w + G.u) (o p)) → (∀ᶠ i in 𝒮.l, (∃ N : ℕ, 𝒮.N i = N) ∧ 𝒮.𝒵 i = {(z i).1} ∧ 0 ≤ (z i).1 ∧ In (K * 𝒮.N i) Z (z i)) →
    ∀ ⦃T : Set Site⦄, T.Infinite → ∃ a : ι → Deg H × X.F, (∀ k, Lies T (a k).2) ∧
      (∀ k, Cvx (a k).1 ∧ (a k).1 ∈ Submodule.span ℝ {m.μ G.w, m.μ G.q}) ∧ ∀ᶠ i in 𝒮.l, ∃ (t : ℚ≥0) (σ' : _) (S : Shape X H' (fun x => W x.1 + (t.1 : ℝ) * |x.2|) σ') (A : PolarisationComparisonData _ _ _ δ), Aimed S A m (π (z i)) B a (φ t) (2 * σ / G.t) ∧
      (S.k = G.w + G.u + (G.R * 𝒮.N i) • G.Z ∧ S.e = G.u + (G.R * 𝒮.N i) • (G.Z - (G.t : ℝ) • G.E) ∧ S.q = G.q ∧ S.Z = 𝒮.N i • G.Z ∧ S.t = G.R * 𝒮.N i * G.t) ∧
      A.τ = test i ∧ A.θ = θ ∧ A.θ' = θ' ∧ A.α = (∑ p, |coef p|) * α ∧ A.s = s ∧ A.ω = ω := by
  obtain ⟨⟨C, C0, ι, _, main⟩, g, old⟩ := And.intro (exists_summed f le J₀ unit poly) (exists_words top words)
  refine ⟨C, C0, ι ⊕ (plan (d + 1)).steps × J, inferInstance, ?_⟩
  intro H₀ H H' dom m F B I 𝒮 τ coef test u Q Z z o K δ θ θ' α s ω σ G decided base sum letters eq numbers nef free wide ⟨eq', eZ⟩ large fits inside scales sites inf
  obtain ⟨⟨a, on, main⟩, c, c0, lean⟩ := And.intro (main dom decided base sum letters eq numbers nef free inf) G.lean
  obtain ⟨t0, σ0⟩ := G.pos
  have s0 := stretch_pos d
  have R2 : 2 * stretch d ≤ G.R := large.trans' (by gcongr; linarith only [d₀.cast_nonneg (α := ℝ)])
  have two : (2 : ℝ) ≤ G.R := by linarith only [R2, one_le_stretch d]
  have up {a} (c : Cvx a) : Cvx (f.line.isPull.deg dom a) := f.line.isPull.convex c
  have cZ : Cvx G.Z := eZ ▸ (up nef.2.2).smul numbers.1.le
  have cw : Cvx G.w := ((G.nef.2.1.add G.nef.1).smul s0.le).congr (by rw [sub_add_cancel, smul_inv_smul₀ s0.ne'])
  refine ⟨Sum.elim (m.μ G.q, a ·) fun k => (m.μ (k.1.1 • G.w), g k.1 k.2),
    Sum.forall.2 ⟨on.apply, fun k => ⟨∅, empty_subset _, countable_empty, fun γ _ => (old _ k.1.2 k.2).1.1 γ⟩⟩,
    Sum.forall.2 ⟨fun _ => ⟨m.nef G.nef.1, Submodule.mem_span_pair.2 ⟨0, 1, by simp⟩⟩,
      fun k => ⟨m.nef (cw.smul ((plan _).steps_mem _ k.1.2).1.le), Submodule.mem_span_pair.2 ⟨k.1.1, 0, by simp⟩⟩⟩, ?_⟩
  filter_upwards [main, scales, 𝒮.top.eventually_gt_atTop 0, 𝒮.top.eventually_ge_atTop (c / (G.R * σ))] with i main ⟨⟨N, eN⟩, one, z0, small⟩ N0 late
  rw [eN] at main small N0 late ⊢
  have shape := exists_shape (X := X) (w := G.w) (R := G.R) (N := N) G.eq.2 G.ample G.eff ⟨G.eq.1 ▸ .flat W, lean⟩ G.nef G.bounded ⟨t0, c0, σ0.le, mod_cast N0⟩ (by linarith only [R2, s0])
  obtain ⟨t₁, e₁⟩ : ∃ t : ℚ≥0, t.1 = G.R * N * G.t := ⟨⟨G.R * N * G.t, mul_nonneg (by positivity) (mod_cast t0.le)⟩, rfl⟩
  rw [show (G.w + ((G.R * N * G.t : ℚ) : ℝ) • G.E).1 = fun x => W x.1 + (t₁.1 : ℝ) * |x.2| by rw [e₁, Submodule.coe_add, Submodule.coe_smul, G.eq.1, G.eq.2]; rfl] at shape
  obtain ⟨S, ek, ee, eq, ez, et⟩ := shape
  replace et : (S.t : ℝ) = G.R * N * G.t := mod_cast et
  have far := (cZ.smul (mul_nonneg G.R.cast_nonneg N0.le)).smul (inv_pos.2 s0).le
  obtain ⟨𝓕, 𝓢, D, each, near⟩ := main S (eq ▸ eq') (by rw [ez, eZ]; simp only [_root_.map_smul]; module)
    ((fits.add (cZ.smul (mul_nonneg (sub_nonneg.2 ((le_div_iff₀ s0).2 large)) N0.le))).congr (by rw [Shape.p, ek, eZ]; simp only [_root_.map_smul, map_add]; module))
    (by rw [Shape.p, ek]; exact fun p => ⟨((inside p).1.add far).congr, ((inside p).2.add far).congr⟩) (one ▸ fun _ e => e ▸ z0)
  rw [one, image_singleton, show (z i).1 ∘ Prod.map ρ id = (f.line.isPull.deg dom (z i)).1 from rfl] at D
  have slight : c + G.R * N * σ ≤ 2 * σ / G.t * S.t := by
    rw [et, div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ t0.ne']; linarith only [(div_le_iff₀ (by positivity)).1 late]
  have θ0 := numbers.2.2.2.1.1
  have ε0 : 0 < 2 * σ / G.t := by positivity
  have flat (t : ℝ) : (m.μ (t • G.w)).1 = t • W := by rw [m.eq, Submodule.coe_smul, G.eq.1]; rfl
  refine ⟨t₁, _, S, S.aim D G.big.1 wide.1 ⟨(θ0.trans wide.1).le, wide.2⟩,
    ⟨⟨rfl, rfl, rfl⟩, slight, fun {L ζ Λ} l k => S.isPlaced _ _ _ _ ?_, fun T ψ sub => ⟨?_, fun N K y η l k units => ?_⟩⟩, ⟨ek, ee, eq, ez, et⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · grw [slight, k, ← mul_assoc, ← mul_assoc]; exact mul_lt_mul_of_pos_right l (S.pos.1.trans_le k)
  · rintro (k | ⟨t, j⟩)
    · obtain rfl := m.unique T
      obtain ⟨⟨_, _, _, ratio⟩, r, e⟩ := each k
      rw [e, eq] at ratio; exact ⟨_, ratio_of_isSubst T sub ratio⟩
    have mem := flat t ▸ (old t t.2 j).1
    rw [Sum.elim_inr, show ev (g t j) = _ from move_fixed mem.1 _]
    exact ⟨_, _, _, ratio_mono (monomials_ratio mem) (m.nef (u := S.p) (S.isAmple X.line.self).nef) θ0.le⟩
  refine Shape.orders (S := S) (φ := φ t₁) (z := f.line.isPull.deg dom (z i)) D _ _ _ T sub θ0.le G.big.2 ⟨fun _ => z0 _, ?_⟩ (by grw [slight, k, ← mul_assoc, l]) units (fun t n j => ⟨mono t₁ t n j, ?_⟩)
    (forall_mem_range.2 fun k => (each k).imp_right (.imp fun r e => ⟨_, ⟨.inl k, by rw [eq]; rfl⟩, e⟩)) (near ψ sub)
  · have rest := ((((G.nef.2.1.add G.nef.1).smul s0.le).add (Cvx.of (a := G.u) G.ample.nef)).add (cZ.smul (mul_nonneg (sub_nonneg.2 two) N0.le))).smul (inv_pos.2 (two_pos (α := ℝ))).le
    rw [sub_add_cancel, smul_inv_smul₀ s0.ne'] at rest
    exact ⟨(rest.add (up small.1)).congr (by rw [ek, eZ, map_add, _root_.map_smul]; module), (rest.add (up small.2)).congr (by rw [ek, eZ, map_sub, _root_.map_smul]; module)⟩
  refine ((old t n j).2 t₁).imp fun r e => ⟨_, ⟨.inr (⟨t, n⟩, j), Prod.ext (Subtype.ext ((flat t).trans ?_)) rfl⟩, move_fixed (old t n j).1.1 _, e⟩
  rw [m.eq, Submodule.coe_smul, S.rest]; exact funext fun _ => by simp

end FormsAsCovers.Summit.Robustness.Degrees
