import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.UniformModulus.Family
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.UniformModulus.GroundRingPole
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.UniformModulus.FractionPole
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Assembly.FunctionalsAndRank

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Inner.Folding
open GaussianFoundations.Laurent Filter Summit.Prime.Strong
open Robustness.Covers (Cvx)
variable {B : Ground} {P ρ : Type} [Grand.Limit.Divisors P] [Fintype ρ] {d N W : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {h : B.SplitsAt tripleUltrafilter}
  {f : 𝕏.self.C →ₒ B.E} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]

structure Bundle.Probe (b : Bundle N W H A h f) (Good : ρ → Deg H → (ℕ → Deg H) → Deg H → ∀ 𝕋, Rays.Rank (X := 𝕏) H 𝕋 → Prop) (K : ℕ → Deg H) (β n G J : ℕ) (ε E : ℝ)
    (t : ∀ c : B.Cell tripleUltrafilter, c.Sub → c.Sub → ℝ) where
  tail : b.Tail n W
  O (c) : CellChoice f c
  read (c) : (tail.S.weak (O c)).FiniteModuleReading (J + 2 * d + 2)
  τ (𝕋) : Rays.Rank (X := 𝕏) H 𝕋
  (g : ρ → Deg H) (i : ℕ)
  low (p) : Rays.IsLow b.Θ.𝔹.h (g p) G
  small : ∀ᶠ m in hyperfilter ℕ, letI e := (β * (m + 1)) • K i; Transport.AreSmall 𝕏.self {e.1} ((J : ℝ)⁻¹ • b.Θ.D.h m) ∧ Cvx (b.Θ.D.h m + e)
  spreads (c) : letI Φ m := b.Θ.D.h m - b.Θ.𝔹.h; Strong.Spreads Good (fun _ => K i) (fun m => β * (m + 1)) J ε b.Θ.𝔹.h Φ g (O c).𝕋 (τ _) ∧
    ∀ σ, (σ = τ (O c).𝕋 ∨ ∃ p, Good p b.Θ.𝔹.h Φ (g p) (O c).𝕋 σ) →
      Robustness.Ranks.IsRank (hyperfilter ℕ) (L := fun i => Robustness.Values.stage ((O c).𝕋 i) (b.Θ.D.ample i) (Rays.bare 𝕏.self H)) J σ
  usual (c) : (O c).IsUsual
  eq (c X Y) : E * t c X Y = -τ (O c).𝕋 ((read c).mod (tail.S.sub (O c) Y) (tail.S.sub (O c) X))

def coneIn (𝓞 : AddSubmonoid (Deg H)) (U : P → ℝ) : AddSubmonoid (Deg H) where
  carrier := {e | (∀ x ≥ (0 : ℝ), x • e ∈ 𝓞) ∧ ∃ c : ℝ, e.1 ≤ c • U}
  zero_mem' := ⟨by simp, 0, by simp⟩
  add_mem' {a b} := fun ⟨p, x, i⟩ ⟨q, y, j⟩ => ⟨fun t z => smul_add t a b ▸ add_mem (p t z) (q t z), x + y, (add_le_add i j).trans (add_smul ..).ge⟩

theorem smul_mem_coneIn {𝓞 U} {e : Deg H} {x : ℝ} (z : 0 ≤ x) : e ∈ coneIn 𝓞 U → x • e ∈ coneIn 𝓞 U := fun ⟨p, c, l⟩ =>
  ⟨fun y k => mul_smul y x e ▸ p _ (mul_nonneg k z), x * c, (smul_le_smul_of_nonneg_left l z).trans (mul_smul ..).ge⟩
end FormsAsCovers.Summit.Prime.Inner.Folding

namespace FormsAsCovers.Summit.Prime.Term
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Yoneda Summit.Prime.Strong Summit.Prime.Inner.Folding
open Robustness.Covers (Cvx)
variable {P F G ρ : Type} [Limit.Divisors P] [OpField F] [Fintype ρ] {d s n : ℕ} [NeZero d] [NeZero n] {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F]
  {Ξ : Exchange Y.C F} {T : NearSectionPair H Ξ} {B : Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {M : Y.Mod H} {Q : Products.GradedSubmodules M} {ω : Windows} {o h : Deg H} {V : Piece N Q ω o h s}
  {j : Y.C →ₒ B.E} {Λ : RegularPieceModule V j}

variable (Λ) in
def RegularPieceModule.IsThin (Ψ : P → ℝ) (S : Deg H) (C θ ε : ℝ) : Prop := ∀ ⦃𝓩⦄ ⦃r : ℕ⦄ ⦃p g : Deg H⦄ (cv : Cvx g), 0 < r → Cvx p ∧ Cvx (S - (p + g)) →
  (∀ Z ∈ 𝓩, (∀ x ≥ (0 : ℝ), ∃ y, (Λ.inner.allPoles N.splits).Mem (x • Z) y) ∧ X.Effective (r • (Ψ - Z.1))) →
    ∃ L, ((Λ.inner.under (.root _)).twist cv).IsThin N.splits (j.comp (CompatibleModelChange.root Y).j) p 𝓩 C θ ε L

variable [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {a : Λ.AdaptedRay n}

set_option maxHeartbeats 1600000 in
theorem RegularPieceModule.AdaptedRay.exists_bundle {k W J β m n₁ : ℕ} {C ε' ε E u 𝓑 Ψ ψ} {e : G → _} {Good : ρ → _} {Z K : ℕ → Deg H}
    (owns : ∃ (l : ℝ) (ours : a.PieceTestData V.poles k W J C l ε' E u) (g : ρ → Deg H) (i : ℕ), letI Θ := a.Θ; letI Φ m := Θ.D.h m - Θ.𝔹.h
      Θ.β ≤ β ∧ (∀ p, Rays.IsLow Θ.𝔹.h (g p) m) ∧ (∀ᶠ m in hyperfilter ℕ, letI e := (β * (m + 1)) • K i; Transport.AreSmall X.self {e.1} ((J : ℝ)⁻¹ • Θ.D.h m) ∧ Cvx (Θ.D.h m + e)) ∧
      ∀ (c : B.Cell tripleUltrafilter) (O : CellChoice (j.comp (CompatibleModelChange.root Y).j) c), Spreads Good (fun _ => K i) (fun m => β * (m + 1)) J ε Θ.𝔹.h Φ g O.𝕋 (ours.τ O.𝕋 (-1)) ∧
        ∀ σ, (σ = ours.τ O.𝕋 (-1) ∨ ∃ p, Good p Θ.𝔹.h Φ (g p) O.𝕋 σ) →
          Robustness.Ranks.IsRank (hyperfilter ℕ) (L := fun i => Robustness.Values.stage (O.𝕋 i) (Θ.D.ample i) (Rays.bare X.self H)) J σ)
    (c : B.Cell tripleUltrafilter) (lean : Λ.inner.IsLean 𝓑) (poles : ∀ {u y}, (Λ.inner.allPoles N.splits).Mem u y → (V.inner.allPoles N.splits).Mem u y)
    (site : N.site = spectators B) (obeys : Robustness.Along.Obeys (Λ.inner.under (.root Y)) e ψ ⊤) (large : ∃ δ > (0 : ℝ), δ • Limit.majorant ≤ H.1) (ch : Cvx h)
    (early : ∀ j ≤ W, ∃ i, ω.start i + j * ω.step = k) (start : ∀ j ∈ Finset.Icc 1 W, ∃ i, ω.start i = j * ω.step + k) (le : n₁ ≤ W) (E0 : E ≠ 0)
    (flow : 0 ≤ Ψ ∧ Below X Ψ (T.deg 1)) (low : ∃ D ≥ 0, Below X (T.deg 1) D ∧ ∀ i, ∃ c : ℝ, (Z i).1 ≤ c • D) (on : ∀ i, Robustness.Link.Wide.OnBase 𝓑 (Z i) ∧ Cvx (Z i))
    (walls : ∀ i, 0 ≤ (K i).1 ∧ (∃ c ≥ (0 : ℝ), Cvx (c • Z i + K i)) ∧ ∀ p, a.Θ.W.1 p ≤ (K i).1 p + i * a.Θ.z.1 p) (fading : ∃ Ω, Generic.HasNarrowDenominators X a.Θ.z.1 Ω)
    {f} (same : j.comp (CompatibleModelChange.root Y).j = f) (splits) :
    ∃ (b : Bundle n W H A splits (𝕏 := X) f) (𝓞 U : _), b.IsSet (V.plain V.poles) 𝓞 𝓑 e ψ Ψ U Z K β ∧ Nonempty (b.Probe Good K β n₁ m J ε E u) ∧ b.Θ.𝔹.h = ω.step • h ∧
      (∀ ⦃D C θ ε⦄, Λ.IsThin Ψ ((D * ω.step + k : ℝ) • h) C θ ε → b.IsThin 𝓞 Ψ D C θ ε) ∧
      ∀ ⦃𝓠 a⦄, b.F.IsFraction b.p 𝓠 a → (V.G.under (.root _)).IsFraction (V.poles.under (.root _)) 𝓠 a := by
  obtain ⟨l, ours, row, i, steep, rows, small, spreads⟩ := owns
  obtain ⟨D, D0, below, bounded⟩ := low
  subst same
  have step : a.Θ.𝔹.h = ω.step • h := (congrArg (·.h) a.axes).trans a.𝔸.deg
  obtain ⟨k', ek⟩ : ∃ k', k' + n₁ * ω.step = k := (early _ le).elim fun _ e => ⟨_, e⟩
  have windows (j) (m : j ∈ Finset.Icc 1 W) : ∃ i, ω.start i = j * ω.step + k' := by
    obtain l | l := le_or_gt j n₁
    · obtain ⟨e, eq⟩ := exists_add_of_le l; exact (early e (by omega)).imp fun _ k => by rw [eq] at ek; linarith only [k, ek]
    obtain ⟨e, rfl⟩ := exists_add_of_le l.le
    exact (start e (by rw [Finset.mem_Icc] at m ⊢; omega)).imp fun _ k => by linarith only [k, ek]
  obtain ⟨first, -, twist, -⟩ := Λ.exists_under a.𝔸 c (p := V.poles) (fun a b c => ⟨poles a, b, c⟩) a.axes a.image a.suit a.pole ch windows
  have U0 : 0 ≤ D + a.Θ.Φ.1 := add_nonneg D0 (a.Θ.le.1.trans a.Θ.le.2)
  replace below : Below X (T.deg 1) (D + a.Θ.Φ.1) := below.add a.suit.base
  let 𝓞 := coneIn (Λ.inner.allPoles N.splits).degrees (D + a.Θ.Φ.1)
  have degrees {e} (m : e ∈ 𝓞) : e ∈ (V.poles.under (.root Y)).degrees := Λ.mem_under c lean poles (one_smul ℝ e ▸ m.1 1 zero_le_one) (below.mono U0 _ m.2.choose_spec)
  have bases (i) : Z i ∈ 𝓞 := ⟨fun x z => Sites.exists_pole c Λ.R lean ((on i).1.smul z) ((on i).2.smul z), (bounded i).elim fun x l =>
    ⟨|x|, l.trans ((smul_le_smul_of_nonneg_right (le_abs_self x) D0).trans (smul_le_smul_of_nonneg_left (le_add_of_nonneg_right (a.Θ.le.1.trans a.Θ.le.2)) (abs_nonneg x)))⟩⟩
  have own : a.Θ.Φ ∈ 𝓞 := ⟨fun x z => (congrArg (fun e => ∃ y, (Λ.inner.allPoles N.splits).Mem e y) (show x • a.Θ.Φ = x • (a.Θ.Φ - a.Θ.z) + x • a.Θ.z by module)).mpr
    ⟨_, Inner.Poles.mul _ (a.suit.rest ⟨c⟩ x z).choose_spec.2 ((a.suit.unit.1.smul z).mem c)⟩, 1, (le_add_of_nonneg_left D0).trans (one_smul ..).ge⟩
  have tail : ours.S.o = n₁ • a.Θ.𝔹.h + first.o := by rw [ours.twist, twist, step, ← ek]; module
  obtain ⟨r, eff⟩ := flow.2.trans below
  have kills (i c m) := (walls i).2.1.elim fun x ⟨x0, dom⟩ => have z := mul_nonneg (β * (m + 1)).cast_nonneg x0
    @id (∀ ⦃p q : Deg H⦄, Cvx p → Cvx q → ∀ s ∈ X.self.all.sec ↑(q - p - (β * (m + 1)) • K i), (Λ.inner.under (.root Y)).on c m p q (fun _ => s) = 0) <|
    a.kills (l := (β * (m + 1) : ℕ) * i) c lean fading.choose_spec large ((on i).1.smul z) ((on i).2.smul z) (show Cvx _ from (dom.smul (β * (m + 1)).cast_nonneg).congr)
      (nsmul_nonneg (walls i).1 _) fun p _ => by
        have x : 0 ≤ (K i).1 p := (walls i).1 p; have y : 0 ≤ a.Θ.z.1 p := a.Θ.le.1 p
        grw [(walls i).2.2 p, steep]; exact le_of_eq (by simp; ring)
  have thin ⦃D C θ ε⦄ (thin : Λ.IsThin Ψ ((D * ω.step + k : ℝ) • h) C θ ε) {r} (r0 : 0 < r) {𝓨} {p e : Deg H} (cv : Cvx e) (cp : Cvx p) (near : Cvx (D • a.Θ.𝔹.h + first.o - (p + e))) :=
    @thin 𝓨 r p e cv r0 ⟨cp, (near.add (ch.smul (n₁ * ω.step).cast_nonneg)).congr (by rw [twist, step, ← ek]; module)⟩
  refine ⟨⟨{ ours.S with o := first.o, cv := first.cv, rows := first.rows }⟩, 𝓞, D + a.Θ.Φ.1, ⟨ours.tuple, ?_, ⟨own, r + 1, r.succ_pos, ?_⟩, U0, site, obeys, ?_, kills⟩, ?_, step, ?_, fun _ _ k => k⟩
  · exact fun e m => ⟨⟨fun _ z => smul_mem_coneIn z m, degrees m⟩, m.2.elim fun x l => ⟨max 1 x, by positivity, l.trans (smul_le_smul_of_nonneg_right le_sup_right U0)⟩⟩
  · exact eff.mono (sub_le_sub_right (nsmul_le_nsmul_left flow.1 r.le_succ) _)
  · exact fun i => ⟨bases i, fun x z => ⟨⟨Y, Λ.inner, .root Y, rfl, lean⟩, 1, one_pos, degrees (smul_mem_coneIn zero_le_one (smul_mem_coneIn z.le (bases i)))⟩⟩
  · exact ⟨⟨ours.S.o, ours.S.cv, tail, ours.S.rows⟩, ours.O, ours.ρ, (ours.τ · (-1)), row, i, rows, small, fun c => spreads c (ours.O c), ours.usual,
      fun c X Y => (congrArg (E * ·) (ours.eq c X Y)).trans (mul_div_cancel₀ _ E0)⟩
  exact fun D C θ ε k r r0 𝓨 each p e cv cp near => thin k r0 cv cp near fun Z m => (each Z m).imp_left And.left

end FormsAsCovers.Summit.Prime.Term
