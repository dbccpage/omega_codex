import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.UniformModulus.TermData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Decision.Main

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Inner.Folding.Uniform
open GaussianFoundations.Laurent Filter Topology Summit.Prime.Strong
open Robustness.Covers (Cvx)
variable {ι : Type}

theorem eventually_single {B : Prime.Ground} {A : B.Tame tripleUltrafilter} {N Pole : Type} {T : Type*} {𝒰 : Filter N} (idx : T → N) (pos : N → ℕ) (V : T → Tuple A) {η α k r}
    {Ours Goal : T → (∀ c : B.Cell tripleUltrafilter, c.Sub → c.Sub → ℝ) → Prop} (Low : Pole → Prop) (Has : T → Pole → (ι → Op A.L) → Prop) (zero : ∃ p, Low p)
    (key : ∀ (L) {ν : Type} (t : ν → T) (u : ν → _), ν → (∀ l, Ours (t l) (u l) ∧ pos (idx (t l)) = L) →
      ∃ (p : _) (a : ν → _), Low p ∧ (∀ l, Has (t l) p (a l)) ∧ ∀ some, Prime.Decide A (V <| t ·) u a η α k some r)
    (polar : ∀ p : ℕ → Pole, (∀ L, Low (p L)) → ∀ᶠ n in 𝒰, ∀ t, idx t = n → ∀ u a, Has t (p (pos n)) a →
      Prime.Decide A (fun _ : Unit => V t) (fun _ => u) (fun _ => a) η α k {()} r → Goal t u) : ∀ᶠ n in 𝒰, ∀ t, idx t = n → ∀ u, Ours t u → Goal t u := by
  choose t same u ours bad using fun n : {n // ∃ t, idx t = n ∧ ∃ u, Ours t u ∧ ¬Goal t u} => n.2
  have each (L) : ∃ p, Low p ∧ ∀ n, pos (idx (t n)) = L → ∃ a, Has (t n) p a ∧ Prime.Decide A (fun _ : Unit => V (t n)) (fun _ => u n) (fun _ => a) η α k {()} r := by
    by_cases any : ∃ n, pos (idx (t n)) = L; swap; · exact zero.imp fun _ z => ⟨z, fun n e => (any ⟨n, e⟩).elim⟩
    obtain ⟨p, a, low, has, decide⟩ := key L (ν := {n // pos (idx (t n)) = L}) (t ·.1) (u ·.1) ⟨_, any.choose_spec⟩ fun l => ⟨ours _, l.2⟩
    exact ⟨p, low, fun n e => ⟨a ⟨n, e⟩, has ⟨n, e⟩, @Decide.single _ _ _ _ _ _ _ _ _ _ _ _ (@decide {⟨n, e⟩})⟩⟩
  choose p low each using each
  filter_upwards [polar p low] with n polar t' e u' mine
  by_contra no
  have m : ∃ t, idx t = n ∧ ∃ u, Ours t u ∧ ¬Goal t u := ⟨t', e, u', mine, no⟩
  obtain ⟨a, has, decide⟩ := each (pos n) ⟨n, m⟩ (congrArg pos (same _))
  exact bad ⟨n, m⟩ (polar _ (same _) _ a has @decide)

theorem decide_extend {B : Prime.Ground} {A : B.Tame tripleUltrafilter} {V : ℕ → Tuple A} {t : ℕ → _} {η α k r} {s s' : Finset ℕ} (sub : s ⊆ s') {a : s' → ι → Op A.L} {p : ℕ → Op A.L → Prop}
    (h : Prime.Decide A (fun l : s' => V l) (t ·) a η α k .univ r) (zero : ∀ l, p l 0) (each : ∀ l i, p l.1 (a l i)) :
    ∃ a : ℕ → ι → _, (∀ l i, p l (a l i)) ∧ Prime.Decide A V t a η α k s r := by
  obtain ⟨b, good, rfl⟩ : ∃ b : ℕ → ι → _, (∀ l i, p l (b l i)) ∧ (b ·.1) = a :=
    ⟨fun l => if m : l ∈ s' then a ⟨l, m⟩ else 0, fun l i => by beta_reduce; split; exacts [each ⟨l, _⟩ i, zero l], funext (dite_eq_left ·.2)⟩
  refine ⟨b, good, ?_⟩
  intro I κ _ _ n 𝒰 c π on X Y Z Z' R T U m few mem
  exact h (fun l => ⟨n l, sub (mem l)⟩) c π on X Y Z Z' R T U m few fun _ => Finset.mem_univ _

section
variable {B : Ground} {A : B.Tame tripleUltrafilter} {N Pole : Type} {Task : Type*} {T : Task → Type*} (idx : ∀ x, T x → N) (V : ∀ x, T x → Tuple A)
  (Owns : ∀ x, T x → (∀ c : B.Cell tripleUltrafilter, c.Sub → c.Sub → ℝ) → Prop) (Thin : ∀ x, T x → ℝ → ℝ → ℝ → Prop) (Wide : Task → N → ℝ → Prop) (Low : Pole → Prop)
  (Has : ∀ x, T x → Pole → Op A.L → Prop)

theorem exists_clauses {𝒰 : Filter N} (pos : N → ℕ) {few letters : ℕ} {tol η α : ℝ} {Goal : ∀ x, ℕ → ℝ → T x → _ → Prop} {Lie : Op A.L → Prop} (le : η ≤ tol) (zero : (∃ p, Low p) ∧ Lie 0)
    (key : ∀ n, n = few ∨ n = letters → ∀ {ν : Type} {x : ν → Task} (t : ∀ l, T (x l)) (u : ν → _), ν → (∀ l, Owns _ (t l) (u l)) → (∃ V > 0, ∀ ε > 0, ∃ θ > 0, ∀ l, Thin _ (t l) V θ ε) →
      (∃ γ > (0 : ℝ), ∀ l, ∀ c ∈ Set.Icc 0 γ, Wide (x l) (idx _ (t l)) c) → ∀ k r, ∃ (pole : Fin n → Pole) (a : ν → Fin n → _), (∀ i, Low (pole i)) ∧
        (∀ l i, Has _ (t l) (pole i) (a l i) ∧ Lie (a l i)) ∧ ∀ some, Decide A (fun l => V _ (t l)) u a tol α k some r)
    (mem : ∀ x t p a, Has x t p a → a ∈ (V x t).ops) (null : ∀ x t, 0 ∈ (V x t).ops) (mono : ∀ x t V V' θ θ' ε, Thin x t V θ ε → V ≤ V' → θ' ≤ θ → Thin x t V' θ' ε)
    (thin : ∀ x, ∃ V > 0, ∃ 𝓢 ∈ 𝒰, ∀ ε > 0, ∃ θ > 0, ∀ t, idx x t ∈ 𝓢 → Thin x t V θ ε) (wide : ∀ x, ∃ γ : ℕ → ℝ, ∀ᶠ n in 𝒰, 0 < γ (pos n) ∧ ∀ c ∈ Set.Icc 0 (γ (pos n)), Wide x n c)
    (polar : ∀ (x k r) (p : ℕ → Fin few → Pole), (∀ L i, Low (p L i)) → ∀ᶠ n in 𝒰, ∀ t, idx x t = n → ∀ (u) (a : Fin few → _), (∀ i, Has x t (p (pos n) i) (a i) ∧ Lie (a i)) →
      Decide A (fun _ : Unit => V x t) (fun _ => u) (fun _ => a) tol α k {()} r → Goal x k r t u) :
    ∃ Ours : ∀ ⦃x⦄, T x → _ → Prop, (∀ x, ∀ᶠ n in 𝒰, ∀ t, idx x t = n → ∀ u, Owns x t u → Ours t u) ∧ (∀ x k r, ∀ᶠ n in 𝒰, ∀ t, idx x t = n → ∀ u, Ours t u → Goal x k r t u) ∧
      ∀ (x : ℕ → Task) (t : ∀ l, T (x l)) (u : ℕ → _), (∀ l, Ours (t l) (u l)) → ∀ β ≥ α, ∀ k s r,
        ∃ a : ℕ → Fin letters → _, (∀ l i, a l i ∈ (V _ (t l)).ops ∧ Lie (a l i)) ∧ Decide A (fun l => V _ (t l)) u a η β k s r := by
  choose C C0 𝓢 late θ θ0 thin using thin
  choose γ above using wide
  refine ⟨fun x t u => Owns x t u ∧ idx x t ∈ 𝓢 x ∧ 0 < γ x (pos (idx x t)) ∧ ∀ c ∈ Set.Icc 0 (γ x (pos (idx x t))), Wide x (idx x t) c, fun x => ?_, fun x k r => ?_,
    fun x t u ours β large k s r => ?_⟩
  · filter_upwards [late x, above x]; rintro _ late above t rfl u owns; exact ⟨owns, late, above⟩
  · exact eventually_single (idx x) pos (V x) (fun p : Fin few → Pole => ∀ i, Low (p i)) (fun t p a => ∀ i, Has x t (p i) (a i) ∧ Lie (a i)) ⟨_, fun _ => zero.1.choose_spec⟩
      (fun L ν t u l₀ ours => key _ (.inl rfl) (x := fun _ => x) t u l₀ (ours · |>.1.1) ⟨C x, C0 x, fun ε z => ⟨_, θ0 x ε z, fun l => thin x ε z _ (ours l).1.2.1⟩⟩
        ⟨γ x L, (ours l₀).1.2.2.1.trans_eq (congrArg _ (ours l₀).2), fun l c m => (ours l).1.2.2.2 c ⟨m.1, m.2.trans (congrArg _ (ours l).2).ge⟩⟩ k r) (polar x k r)
  obtain ⟨W, W0, bound⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun l : (insert 0 s : Finset ℕ) => eventually_ge_atTop (C (x l)))).exists
  obtain ⟨_, a, -, has, decide⟩ := key _ (.inr rfl) (ν := (insert 0 s : Finset ℕ)) (x := (x ·.1)) (t ·.1) (u ·.1) ⟨0, by simp⟩ (ours ·.1 |>.1)
    ⟨W, W0, fun ε z => (eventually_all.2 fun l : (insert 0 s : Finset ℕ) => eventually_le_nhds (θ0 (x l) ε z)).exists_gt.imp fun _ => .imp_right fun k l =>
      mono _ _ _ _ _ _ _ (thin _ ε z _ (ours l).2.1) (bound l) (k l)⟩
    ((eventually_all.2 fun l : (insert 0 s : Finset ℕ) => eventually_le_nhds (ours l).2.2.1).exists_gt.imp fun _ => .imp_right fun k l c m => (ours l).2.2.2 c ⟨m.1, m.2.trans (k l)⟩) k r
  exact decide_extend (Finset.subset_insert 0 s) (V := fun l => V _ (t l)) (t := u) (a := a) (p := fun l a => a ∈ (V _ (t l)).ops ∧ Lie a)
    (@Decide.weaken _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@decide _) le large) (fun _ => ⟨null _ _, zero.2⟩) fun l i => (has l i).imp_left (mem _ _ _ _)
end

theorem exists_both {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p n) : ∃ a, ∀ᶠ b in atTop, a + a ≤ b ∧ ∀ n, n = a ∨ n = b → p n :=
  h.exists.imp fun _ k => (eventually_ge_atTop _).and (h.mono fun _ l _ e => e.elim (· ▸ k) (· ▸ l))

set_option maxHeartbeats 1600000 in
theorem exists_family (d : ℕ) [NeZero d] (ρ : Type) [Fintype ρ] [Nonempty ρ] (N₁ N₂ o G J : ℕ) : ∀ᶠ T : ℕ in atTop, ∃ n D, ∀ᶠ N : ℕ in atTop, ∀ᶠ W : ℕ in atTop, n ≤ W ∧
    ∀ C ≥ 1, ∀ α > 0, ∃ α' > 0, ∃ ε₀ > 0, ∀ η > 0, ∀ᶠ tol in 𝓝[>] 0, ∀ (ι : Type) [Finite ι], ∀ᶠ count : ℕ in atTop, ∀ [NeZero N] {B : Ground} {P P₀ F ν : Type} [Grand.Limit.Divisors P]
    [Grand.Limit.Divisors P₀] {d₀ j β} {𝕏 : Model P d} {𝕏₀ : Model P₀ d₀} {H} {A : B.Tame tripleUltrafilter} {h} {f : 𝕏.self.C →ₒ B.E} [Algebra ℚ (Op A.L)]
    [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {V : ν → Tuple A} {pull S 𝓒 𝓕 Ψ Z K ε E} {low : 𝕏₀.Lower 𝕏 pull} {e : F → _} {ψ} {w q : Deg H} {Good : ρ → _} {ω : ρ → ℝ → ℝ} {u : ν → _}
    {step : ν → Deg H} {Thin : ν → ℝ → ℝ → ℝ → ℝ → Prop} {Has : ν → Set (Deg H) → Op A.L → Prop},
    (∀ l, ∃ (b : Bundle N W H A h f) (𝓞 U : _), b.IsSet (V l) 𝓞 (Robustness.Along.exps low 𝓒) e ψ Ψ U Z K β ∧ Nonempty (b.Probe Good K β n G J ε E (u l)) ∧ b.Θ.𝔹.h = step l ∧
      (∀ ⦃D C θ ε⦄, Thin l D C θ ε → b.IsThin 𝓞 Ψ D C θ ε) ∧ ∀ ⦃𝓠 a⦄, b.F.IsFraction b.p 𝓠 a → Has l 𝓠 a) →
    (∀ p, (∀ B, 0 < ω p B) ∧ Rays.Likens ι (Robustness.Degrees.coords d N₁ N₂) 𝓕 w q Z K (fun m => β * (m + 1)) J j o T (T + T : ℕ) ε C η α' (ω p) (Good p)) → ν →
    j ≤ J ∧ ε ∈ Set.Icc 0 ε₀ ∧ 1 ≤ E → (∃ V > 0, ∀ ε > 0, ∃ θ > 0, ∀ l, Thin l D V θ ε) → 𝕏.IsBig H ∧ Cvx q ∧ Cvx (w - q) ∧ 0 < β → (∀ x, f x ∈ B.consts) → B.Splits →
    (letI T := (Yoneda.spectators B).1 ⁻¹' B.sites; T.Infinite ∧ T ⊆ Robustness.Degrees.taken) →
    (∀ i, (∀ t > (0 : ℝ), Robustness.Along.IsBase (Y := 𝕏.self) (t • Z i) low S 𝓒) ∧ 0 ≤ (K i).1) →
    (∀ y ∈ S, Lies ((Yoneda.spectators B).1 ⁻¹' B.sites)ᶜ y → ∃ x, e x = y ∧ Lies B.sitesᶜ (ψ x)) → (∀ x ∈ 𝓕, Transport.ground 𝕏.self x ∈ S) →
    (∃ γ > (0 : ℝ), ∀ l, ∀ c ∈ Set.Icc 0 γ, Rays.IsLow (step l) (w + c • FormsAsCovers.Tests.Space.polar H) 1) → ∀ k r,
    ∃ (pole : Fin count → Deg H) (a : ν → Fin count → _), (∀ i, Below 𝕏 Ψ (pole i)) ∧ (∀ l i, Has l {0, pole i} (a l i) ∧ Lies B.sites (a l i)) ∧ ∀ some, Decide A V u a tol α k some r := by
  filter_upwards [exists_whole d ρ N₁ N₂ o G J] with T main
  replace main := main.exists
  choose o₀ L D main using main
  refine ⟨T + o₀, D, ?_⟩
  filter_upwards [Generic.eventually_nonempty_reading d L, eventually_gt_atTop 0] with N reads N0
  have := NeZero.of_pos N0
  filter_upwards [eventually_ge_atTop (T + o₀ + L + N + J + 2 * d + 2)] with W wide
  refine ⟨by omega, fun C C1 α α0 => (main C C1 α α0).imp fun α' => .imp_right <| .imp fun ε₀ => .imp_right fun main η z => (main η z N).mono fun tol main ι _ => (main ι).mono ?_⟩
  intro count main _ B P P₀ F ν _ _ d₀ j β 𝕏 𝕏₀ H A h f _ _ V pull S 𝓒 𝓕 Ψ Z K ε E low e ψ w q Good ω u step Thin Has each likens l₀ numbers thin nef consts splits sites base value ring above k r
  choose b 𝓞 U set probe same slim fraction using each
  choose γ γ0 above using above
  replace probe l := (probe l).some
  simp only [← same] at above
  have flat l : Rays.IsLow (b l).Θ.𝔹.h w 1 := by simpa only [zero_smul, add_zero] using above l 0 ⟨le_rfl, γ0.le⟩
  have first := exists_setting l₀ set (thin.imp fun _ => .imp_right fun k ε z => (k ε z).imp fun _ => .imp_right fun k l => slim l (k l)) nef (flat l₀).2.1 consts splits sites base value ring
    (Eventually.mono (Ioc_mem_nhdsGT γ0) fun c m l => above l c ⟨m.1.le, m.2⟩)
  choose 𝓨 𝓩 setting below using first
  have last := main (M := L) (g := (probe · |>.g)) (depth := (probe · |>.i)) (t := u) (probe · |>.tail) (probe · |>.O) (probe · |>.read) (probe · |>.τ)
    setting ⟨by omega, by omega, numbers⟩ likens (fun l => ⟨(probe l).low, (flat l).1.2.congr⟩) (fun l _ => Set.forall_mem_range.2 (probe l).spreads)
    (fun l _ => (probe l).small) (fun l _ c => ⟨(probe l).usual c, reads _, (probe l).eq c⟩) k r
  exact last.imp fun pole => .imp fun a k => ⟨fun i => let ⟨Z, m, x, _, e⟩ := k.1 i; e ▸ below Z m x, fun l i => ⟨fraction l (k.2.2.1 l trivial i), (k.2.1 l i).2⟩,
    have all := k.2.2.2; fun some => @all some (Set.subset_univ _)⟩

end FormsAsCovers.Summit.Prime.Inner.Folding.Uniform
