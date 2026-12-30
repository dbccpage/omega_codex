import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Assembly.LargestOrder
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Degrees.Polytopes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Comparison.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Degrees
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Set Link Summit.Prime.StrongRankDescent
open Grand.Limit (Divisors)
open Transport (IsAmple AreSmall)
open Covers (Cvx In)
open Robustness.Exact (plan)
variable {P₀ P κ ν I : Type} [Divisors P₀] [Divisors P] {d₀ d : ℕ} {X₀ : Summit.Model P₀ d₀} {X : Summit.Model P d} {H : (convex P).Convex} {H' : (convex (P × ℝ)).Convex}
  {H₀ : (convex (P₀ × ℝ)).Convex} {W : P → ℝ} {σ : ℝ}

theorem Decided.less {F : Factor X₀.line} {𝒮 : Scale I H₀} {u Q Z J 𝓣 K δ δ' θ α s s' ω} (h : Decided F 𝒮 u Q Z J 𝓣 K δ θ α s ω) (le : δ' ≤ δ) (small : s' ≤ s) :
    Decided F 𝒮 u Q Z J 𝓣 K δ' θ α s' ω := have more := ENNReal.ofReal_le_ofReal le
  h.imp fun _ => .imp fun _ => .imp_right (·.mono fun _ D _ _ _ _ _ apart fine alike keeps => D apart (fine · |>.imp_right (.imp_left (·.trans small)))
    ⟨fun t m b n j => (alike.graph t m b n j).trans more, alike.base⟩ fun k b m _ _ _ r => (keeps k b m r).trans more)

theorem Fixed.independent (G : Fixed X H' W σ) {q Z : Deg H'} {K : ℝ} (flat : IsLean q.1 0 0) (ne : q ≠ 0) (eq : G.Z = K • Z) : LinearIndependent ℝ ![q, Z] :=
  LinearIndependent.pair_iff.2 fun s t h => by
    obtain ⟨⟨p⟩, -, -, -, -, lean⟩ := And.intro (Divisors.nonempty P) G.lean
    obtain rfl : t = 0 := by
      have a := congr(($h).1 (p, 1)); have b := congr(($h).1 (p, 0)); have low := (eq ▸ lean (p, 1)).1
      have same : q.1 (p, 1) = q.1 (p, 0) := by simpa [sub_eq_zero] using flat (p, 1)
      refine (mul_eq_zero.1 ?_).resolve_right ((mul_pos G.pos.1 (abs_pos.2 one_ne_zero)).trans_le low).ne'
      dsimp at a b ⊢; linear_combination K * (a - b - s * same)
    simpa [ne] using h

variable {ρ : P → P₀} (f : X₀.Hom X (· ∘ ρ)) (dom : H₀.1 ∘ Prod.map ρ id ∈ Deg H') (m : Middle H H') (G : Fixed X H' W σ)

local notation "π" => f.line.isPull.deg dom

structure Decisive (F : Factor X₀.line) (B : Subring X.F) (𝒮 : Scale I H₀) (τ : ν → I → Transport.Test H₀) (u Q Z : Deg H₀) (z : I → Deg H₀) (J : ℕ) (𝓣 : Finset ℚ) (K δ α s : ℝ) : Prop where
  decided (p : ν) ⦃ω⦄ : Tendsto ω (𝓝[>] 0) (𝓝 0) → ∀ᶠ θ in 𝓝[>] 0, Decided F { 𝒮 with t := τ p } u Q Z J 𝓣 K δ θ α s ω
  base : HasBase f F B
  letters : F.letters ⊆ range X₀.toLine.change.hom
  nef : IsAmple (X₀.line.self.all.rich H₀) u ∧ Cvx Q ∧ Cvx Z
  ne : π Q ≠ 0
  nonneg : 0 ≤ G.u.1
  eq : 0 < K ∧ G.Z = K • π Z
  large : 2 * (d₀ + 2) * stretch d ≤ G.R
  fits : Cvx ((stretch d)⁻¹ • (G.w + G.u) - (2 * (d₀ + 2) : ℝ) • K • π (Q + u))
  scales : ∀ᶠ i in 𝒮.l, (∃ N : ℕ, 𝒮.N i = N) ∧ 𝒮.𝒵 i = {(z i).1} ∧ 0 ≤ (z i).1 ∧ In (K * 𝒮.N i) Z (z i)
  some : 𝒮.l.NeBot
  free : m.μ G.u ∉ Submodule.span ℝ {m.μ G.Z, m.μ G.w, m.μ G.q} ∧ m.μ G.Z ∉ Submodule.span ℝ {m.μ G.u, m.μ G.w, m.μ G.q}
  exists_shift_rep : ∃ (Y : X.Over) (T : ShiftRepresentation Y), ∀ q, T.op q ∈ range Y.change.j

abbrev Fixed.plot (D : ℕ) (𝓛 : κ → Deg H × X.F) (T : Set Site) (B : Set X.F) : Plot κ X H := ⟨m.μ G.w, m.μ G.q, m.μ G.u, G.R, D, 𝓛, T, B⟩

def Aims [NeZero d] [Fact (X.IsBig H.1)] [Fact (X.line.IsBig H'.1)] (𝒮 : Scale I H₀) (z : I → Deg H') (test : I → Transport.Test H') (Γ : Plot κ X H) (𝒳 : Finset (ℝ × ℝ × ℝ))
    (n J o N : ℕ) (ζ C η θ' B ω θ α : ℝ) : Prop :=
  ∀ ⦃ι : Type⦄ ⦃𝒰 : Ultrafilter ι⦄ ⦃𝕋 : ι → Summit.Near.EvenSiteBaseChange X.self⦄ ⦃v : ι → I⦄ ⦃h : ι → Deg H⦄ ⦃p e : ι → Deg H'⦄ ⦃M t τ⦄ ⦃Y : ι → X.F⦄ (S : ∀ i, SmallSlopeLinePolarisation (h i) (p i) M ζ)
    (T : ∀ i, ShiftRepresentation (𝕋 i).base.flat) (am : ∀ i, IsAmple (X.self.all.rich H) (h i)), N ≤ M → Tendsto v 𝒰 𝒮.l →
    (∀ i, IsAmple (X.line.self.all.rich H') (p i) ∧ ∀ q, (T i).op q ∈ range (𝕋 i).base.flat.change.j) →
    Prime.Rays.IsMeter (H := fun _ => H) (H' := fun _ => H') 𝒰 n J (fun i => (S i).toCircleProduct (T i)) h p (fun i => {(e i).1}) t τ →
    (∀ᶠ i in 𝒰, (p i = G.w + G.u + (G.R * 𝒮.N (v i)) • G.Z ∧ e i = z (v i) ∧ ∀ χ, t i χ = test (v i) (χ <| · + o • p i)) ∧ G.R * 𝒮.N (v i) * G.t ≤ (S i).L ∧
      AreSmall X.line.self {(e i).1} ((M : ℝ)⁻¹ • p i) ∧ Y i ∈ monomials X ↑((Γ.D : ℝ)⁻¹ • (G.R * 𝒮.N (v i)) • m.μ G.Z)) →
    Prime.Rays.HasComparableRanks 𝒰 (fun i => Γ.order 𝒳 (am i) (m.μ (e i)) (Y i)) N C η θ' B ω θ α τ

theorem eventually_times (t : ℝ) {y : ℝ} (z : 0 < y) : ∀ᶠ x in 𝓝[>] (0 : ℝ), t * x < y := nhdsWithin_le_nhds (((continuous_const_mul t).tendsto 0).eventually_lt_const (by simpa))

set_option maxHeartbeats 1600000 in
variable (d) in
theorem exists_comparableQuotients_bound [NeZero d] (n J : ℕ) : ∃ o N N₁ N₂ : ℕ, ∃ c ≥ (0 : ℝ), ∀ s > (0 : ℝ), ∀ᶠ C : ℝ in atTop, ∀ {P₀ P : Type} [Divisors P₀] [Divisors P] {d₀} {X₀ : Summit.Model P₀ d₀}
    {X : Summit.Model P d} {ρ} (f : X₀.Hom X (· ∘ ρ)) (ν : Type) [Fintype ν] (J₀ : ℕ) {𝓣 : Finset ℚ} {W q} {U : P₀ → ℝ}, d₀ ≤ d → (∀ t ∈ 𝓣, (t : ℝ) ∈ Icc 0 1) →
    IsPoly X W → IsPoly X (U ∘ ρ) → IsPoly X (q - U ∘ ρ) → ∃ (κ : Type) (_ : Finite κ), ∀ δ > 0, ∀ ε > 0, ∃ η > 0, ∀ᶠ ζ in 𝓝[>] 0, ∀ B, ∃ ω > 0,
    ∀ {I : Type} {H₀ : (convex (P₀ × ℝ)).Convex} {H H'} [Fact (X.IsBig H.1)] [Fact (X.line.IsBig H'.1)] {dom} {m : Middle H H'} {σ} {G : Fixed X H' W σ} {F 𝓑} {𝒮 : Scale I H₀} {τ : ν → _}
      {u Q Z z K α T} (coef : ν → ℝ) (test : I → Transport.Test H'), Decisive f dom m G F 𝓑 𝒮 τ u Q Z z J₀ 𝓣 K δ α s → (K • Q).1 = U ∘ Prod.fst ∧ G.q.1 = q ∘ Prod.fst → σ ≤ ζ * G.t → Set.Infinite T ∧ T ⊆ taken →
      (∀ i (Y : X.line.Over) (E : Y.Cx H'), Transport.IsThick E → test i E.obj.chi = ∑ p, coef p * τ p i (E.obj.chi ∘ f.line.isPull.deg dom)) →
      ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ θ' in 𝓝[>] 0, ∃ x ≥ (0 : ℝ), ∃ 𝓛 : κ → _, (∀ l, Compare.HasFraction T θ' (m.μ G.u + x • m.μ G.Z) (𝓛 l)) ∧ ∀ D, (G.plot m D 𝓛 T 𝓑).IsFree (m.μ G.Z) ∧
        ((∀ t ∈ (plan (d + 1)).steps, (⌊t * D⌋₊ / D : ℝ) = t) →
          Aims m G 𝒮 (f.line.isPull.deg dom <| z ·) test (G.plot m D 𝓛 T 𝓑) (coords d N₁ N₂) n J o N ζ C η θ' B ω θ (c * ((∑ p, |coef p|) * α) + ε)) := by
  obtain ⟨o, N, L, M, K₁, c, pos, alike⟩ := exists_alike d n J
  refine ⟨o, M + (N + 1) + K₁, N, M + (d + 1), ∑ t ∈ (plan (d + 1)).rows, |(plan (d + 1)).coef t|, by positivity, fun s s0 => (alike _ (lt_min s0 one_pos)).mono ?_⟩
  intro C alike P₀ P _ _ d₀ X₀ X ρ f ν _ J₀ 𝓣 W q U le unit poly first rest
  obtain ⟨_, V, _, _, v, top⟩ := exists_corners poly
  obtain ⟨_, _, φ, words, mono, alike⟩ := alike (hasCorners top)
  obtain ⟨A, A0, κ, _, aimed⟩ := exists_aimed f le top words mono J₀ (O := fun _ : ν => 0) (U := U ∘ Prod.fst) (q := q ∘ Prod.fst) unit fun _ t m =>
    ⟨(congrArg _ (add_zero _)).mpr (poly_pull X.toLine (poly_smul first (t := t) (mod_cast (unit t m).1))), (congrArg (IsPoly X.line) (funext fun _ => by dsimp; push_cast; ring)).mp
      (poly_pull X.toLine (poly_add rest (poly_smul first (t := 1 - t) (sub_nonneg.2 (mod_cast (unit t m).2)))))⟩
  refine ⟨κ, ‹_›, fun δ₀ δ₀0 ε ε0 => ?_⟩
  obtain ⟨⟨δ, less, δ0 : 0 < δ⟩, ε', cheap, ε0'⟩ := And.intro ((eventually_all.2 fun p => eventually_times (A p) δ₀0).and self_mem_nhdsWithin).exists
    ((eventually_times c ε0).and self_mem_nhdsWithin).exists
  obtain ⟨η, η0, ζ₀, ζ₀0, alike⟩ := alike δ δ0 ε' ε0'
  refine ⟨η, η0, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT ζ₀0, eventually_times (4 * (L + 1)) ζ₀0, eventually_times 4 η0] with ζ ζ₁ ζ₂ ζ₃ B
  obtain ⟨ω, ω0, alike⟩ := alike B
  refine ⟨ω, ω0, ?_⟩
  intro I H₀ H H' _ _ dom m σ G F 𝓑 𝒮 τ u Q Z z K α T coef test h eq slight sites sum
  obtain ⟨seats, inf, seat⟩ := exists_sheafLayout X H sites.1 sites.2
  filter_upwards [alike] with θ ⟨k, _, alike⟩
  filter_upwards [alike, Ioc_mem_nhdsGT one_pos] with θ' alike θ₁
  have lim : Tendsto (fun x : ℝ => C * (k * x)) (𝓝[>] 0) (𝓝 0) := (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have s₀ := inv_pos.2 (stretch_pos d)
  have cu : Cvx G.u := G.ample.nef
  have cp : Cvx ((stretch d)⁻¹ • (G.w + G.u)) := ((G.nef.2.1.add G.nef.1).add (cu.smul s₀.le)).congr
  obtain ⟨r, -, above⟩ := (G.ample.eventually ((stretch d)⁻¹ • (G.w + G.u))).exists
  obtain ⟨θ₀, ⟨decided, θ₂⟩, thick, narrow⟩ := (((eventually_all.2 (h.decided · (Covers.tendsto_modulus lim (d₀ + 1) 1))).and (Ioo_mem_nhdsGT θ₁.1)).and
    (((lim.const_mul 10).eventually_le_const (u := δ) (by simpa)).and (eventually_times r one_pos))).exists
  have level : IsLean (f.line.isPull.deg dom Q).1 0 0 := (congrArg (IsLean · 0 0) (funext fun x => (eq_inv_mul_iff_mul_eq₀ h.eq.1.ne').2 (congrFun eq.1 (Prod.map ρ id x)))).mpr
    (.flat fun p => K⁻¹ * U (ρ p))
  obtain ⟨a, on, flat, aimed⟩ := aimed dom m (F := fun _ => F) (coef := coef) (test := test) (z := z) (o := 0) (θ' := θ') G (fun p => (decided p).less (less p).le (min_le_left s 1))
    (fun _ => h.base) (by simpa only [Pi.zero_apply, add_zero] using! sum) (fun _ => h.letters) (fun _ => ⟨eq.1, rfl⟩)
    ⟨h.eq.1, min_le_right .., δ0.le, ⟨θ₂.1, θ₂.2.le.trans θ₁.2⟩, thick, lim⟩ h.nef (G.independent level h.ne h.eq.2) ⟨θ₂.2, θ₁.2⟩ ⟨eq.2, h.eq.2⟩ h.large h.fits
    (fun _ => ⟨cp.congr (add_zero _).symm, cp.congr (sub_zero _).symm⟩) h.scales inf
  have := h.some
  obtain ⟨i₀, ⟨_, _, S₀, A₀, one, ⟨ek, -⟩, -, eθ, -⟩, N0⟩ := (aimed.and (𝒮.top.eventually_gt_atTop 0)).exists
  have θ₀0 := θ₂.1
  have free (D) : (G.plot m D (seated <| a ·) T 𝓑).IsFree (m.μ G.Z) :=
    ⟨le_trans (one_le_mul_of_one_le_of_one_le (by linarith only [d₀.cast_nonneg (α := ℝ)]) (one_le_stretch d)) h.large, h.free, flat⟩
  refine ⟨θ₀ * (stretch d)⁻¹ * (G.R * 𝒮.N i₀), by positivity, (seated <| a ·), fun l => ?_, fun D => ⟨free D, fun whole => ?_⟩⟩
  · obtain ⟨Y, R, ground⟩ := h.exists_shift_rep
    obtain ⟨ψ, -, iso, old, new⟩ := R.exists_ground ground
    obtain ⟨_, _, _, ratio⟩ := (one.orders ⟨R, 1, m.polar⟩ ⟨iso, old, new⟩).1 l
    refine seat (on l) (hasFraction ratio (eθ.trans_le θ₂.2.le) ((m.nef (((Cvx.of (a := r • G.u - (stretch d)⁻¹ • (G.w + G.u)) above).smul θ₀0.le).add (cu.smul (sub_nonneg.2 narrow.le)))).congr ?_))
    rw [eθ, Shape.p, ek]; simp only [map_add, map_sub, _root_.map_smul]; module
  intro ι 𝒰 𝕋 j mid p e M' t meter Y S R am long top each reads scales V len supply
  let S' (i) : SmallSlopeLinePolarisation (mid i) (p i) (M + (N + 1)) ζ₀ := { S i with
    slight := (S i).slight.trans (by gcongr; exact ζ₁.2)
    short := (le_total 0 (breadth (p i))).elim (fun z => le_trans (by gcongr; omega) (S i).short) fun z => (mul_nonpos_of_nonneg_of_nonpos (by positivity) z).trans (by positivity) }
  have middle (i) : ((S' i).toCircleProduct (R i)).mid (p i) = mid i := Subtype.ext (S i).mid
  have small {i} (k : AreSmall X.line.self {(e i).1} ((M' : ℝ)⁻¹ • p i)) {l : ℕ} (x : l ∈ Icc 1 M') : AreSmall X.line.self {(e i).1} ((l : ℝ)⁻¹ • p i) := fun Z m =>
    (k Z m).imp_right (.imp fun _ => .imp_right fun k => In.mono (K := (M' : ℝ)⁻¹) (K' := (l : ℝ)⁻¹) (p := p i) k (each i).1.nef (inv_anti₀ (Nat.cast_pos.2 x.1) (Nat.cast_le.2 x.2)))
  refine (alike (H := fun _ => H) (H' := fun _ => H') S' R (each · |>.1) (D := fun i => {(e i).1}) (t := t) (m := len) (α := (∑ p, |coef p|) * α) V (by rwa [funext middle]) ?_ ?_).trans
    (add_le_add le_rfl cheap.le)
  · filter_upwards [scales, supply] with i scale supply l x
    exact ⟨small scale.2.2.1 ⟨x.1, x.2.trans (by omega)⟩, fun j => by rw [middle]; exact supply.1 j l ⟨x.1, x.2.trans (by omega)⟩⟩
  filter_upwards [scales, supply, top.eventually (aimed.and (𝒮.top.eventually_gt_atTop 0))]
  rintro i ⟨⟨ep, ee, et⟩, circle, tiny, scalar⟩ ⟨-, supply, hall⟩ ⟨⟨l, _, S₁, A, aimed, ⟨e₁, e₂, e₃, e₄, e₅⟩, eτ, -, eθ, eα, es, eω⟩, N0⟩
  obtain ⟨ψ, ground, iso, old, new⟩ := (R i).exists_ground (each i).2
  have R0 := one_pos.trans_le (free D).large
  have ends : m.μ G.E = 0 := Subtype.ext (by rw [m.eq, G.eq.2]; exact funext fun _ => abs_zero)
  have same := m.unique ((S' i).toCircleProduct (R i))
  have low : 2 * σ / G.t ≤ 2 * ζ := (div_le_iff₀ G.pos.1).2 (by linarith only [slight])
  obtain ⟨units, grid⟩ := S₁.grid (N := N) (K := M + (d + 1)) (R := G.R) (u := m.μ G.u) (a := a) m (f.line.isPull.deg dom (z (j i))) 𝓑
    ⟨by rw [e₁, map_add, map_add, _root_.map_smul, add_right_comm], by simp only [e₂, map_add, _root_.map_smul, map_sub, ends, smul_zero, sub_zero], congrArg _ e₃,
      by rw [e₄, _root_.map_smul, smul_smul, inv_mul_cancel_left₀ R0.ne']⟩ (free D).large ((m.eq _).symm ▸ fun _ => h.nonneg _)
    ((free D).smul (mul_pos R0 N0).ne').free flat whole scalar
  have ray : m.μ S₁.k = mid i := by rw [e₁, ← ep, ← middle, same]; rfl
  obtain ⟨served, bed⟩ := Plot.exists_order_on_grid_eq _ supply grid ⟨ray, S₁.order_p ..⟩ (by rw [ee]; exact subset_rfl) sites.2 subset_rfl
  refine ⟨small tiny ⟨pos, by omega⟩, l, A, ⟨aimed.eq.1.trans (e₁.trans ep.symm), by rw [ee]; exact aimed.eq.2.2, eα, eθ⟩, eτ ▸ et, es.ge, fun _ _ => by rw [eω], ?_,
    aimed.placed (by grw [low]; linarith only [ζ₂]) (e₅.trans_le circle), ?_⟩
  · rw [aimed.eq.2.1]; exact (Middle.of ((S' i).toCircleProduct (R i))).ample (S₁.isAmple X.line.self)
  rw [eθ, middle]
  refine ⟨ψ, _, _, served, ⟨iso, old, new⟩, ground, (aimed.orders _ ⟨iso, old, new⟩).2 _ _ (by linarith only [low, ζ₃]) (e₅.trans_le circle) units, ?_⟩
  rwa [bed, show (S₁.order ..).k = mid i from ray]

end FormsAsCovers.Summit.Robustness.Degrees
