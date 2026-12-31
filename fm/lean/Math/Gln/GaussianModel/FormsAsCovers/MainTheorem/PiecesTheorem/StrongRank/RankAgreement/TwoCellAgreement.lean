import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.RoundToStrong

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Generic Finset
open FormsAsCovers.Summit.Strong.Defect (twists slots home)
open Grand.Limit (Divisors)
open scoped NNReal
local notation "Cvx" => Grand.Limit.IsConvex

section
variable {P K₀ K₁ : Type} [OpField K₀] [OpField K₁] {𝓡 : Subring K₀} (splits : Splits 𝓡) [Divisors P] {d : ℕ} {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {K : ℕ → Type}
  [∀ m, OpField (K m)] {n : Deg H → ℕ} {S : Acts 𝓡 𝕐 n} {U V W} {J : Chart S 𝓡.subtype U} (full : J.IsFull) {e : K₁ →+* K₀} (B : Base S W e) {𝒰 : Ultrafilter ℕ}
  (F : Fibre (K := K) e.range S 𝒰 V 1) {X Y : Generic.Part W} {𝔹 : RamanujanBound.Axes (𝕐.all.deg H) d} (cv : Cvx 𝔹.h.1) {t : ℕ}
include full cv

theorem Base.koszul_le {δ} (one : 1 ≤ t) (h : ∀ᶠ m in 𝒰, Generic.koszul 𝔹 ((F.parts splits J (B.up J Y) m).mod (F.parts splits J (B.up J X) m)) (t • 𝔹.h) ≤ δ) :
    Generic.koszul 𝔹 (Y.mod X) (t • 𝔹.h) ≤ δ := by
  have low : Cvx (t • 𝔹.h - 𝔹.h).1 := by simpa only [one_nsmul] using! Robustness.Ranks.nef_sub (A := 𝕐.all.rich H) cv one
  have := le_of_tendsto (F.tendsto_koszul splits J _ _ ⟨B.isTame (X := Y) splits full, B.isTame (X := X) splits full⟩ cv low) h
  rwa [(B.same full).2 cv low, ENNReal.coe_one, one_mul] at this

theorem Base.gap_le {δ ε : ℝ} (h : ∀ᶠ m in 𝒰, ε * (ParametrisedFamilies.gauge _ ((F.parts splits J (B.up J Y) m).row (t • 𝔹.h)) ((F.parts splits J (B.up J X) m).row _)).toReal ≤ δ) :
    ε * (Rk (Y.row (t • 𝔹.h)) (X.row _)).toReal ≤ δ := by
  have p : Cvx (t • 𝔹.h).1 := (convex P).Convex.nsmul_mem cv t
  have := F.tendsto_gap splits J _ _ ⟨B.isTame (X := Y) splits full, B.isTame (X := X) splits full⟩ p
  rw [ENNReal.coe_one, one_mul, ← gauge_eq, (B.same full).1 p, gauge_eq] at this
  exact le_of_tendsto (((ENNReal.tendsto_toReal ((Rk.map_eq (B.I.inj p) ..).symm.trans_ne (Rk.ne_top _ _))).comp this).const_mul ε) (by simpa only [gauge_eq] using! h)

end

set_option maxHeartbeats 1600000 in
theorem eventually_agree (d K : ℕ) [NeZero d] (wide : reach d ≤ K + 2 * d + 2) {C : ℝ} (C0 : 0 ≤ C) : ∀ᶠ N : ℕ in atTop, ∃ (top : ℕ) (C' : ℝ), ∀ [NeZero N] {P : Type} [Divisors P]
    {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} [HasStandard (𝕐.all.axes H)] {B : Ground} {A : B.Tame tripleUltrafilter} [Algebra ℚ (Op A.L)]
    [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {h : B.SplitsAt tripleUltrafilter} {f : 𝕐.C →ₒ B.E} {Θ : Ray 𝕐 H N} {R : Inner 𝕐 H A} (k : R.IsReady h f Θ) {J} (φ : Fresh (R.acts h J))
    {X Y : Generic.Part (R.nearCone J).module} {δ ε l L : ℝ} {c : Bool → B.Cell tripleUltrafilter} {O : ∀ b, CellChoice f (c b)} (μ : ∀ b, (O b).StrongRankData K Θ.D C l L ε Θ.Φ)
    (ρ : ∀ b, ((O b).weak (k.weak (c b)) rfl).FiniteModuleReading (K + 2 * d + 2)) {π : ∀ b m, Rep ((O b).𝕋 m).base.C h.ring}
    (e : ∀ b m, (R.acts h J).Gives (π b m).ψ ((R.cone h (c b) m).map ((O b).φ m))) {r : ℝ≥0} {a : ℕ → ℝ≥0},
    (∀ b m {n} (P E : Matrix (Fin n) (Fin n) h.ring), Weak.Invariant (Mx.img ((P.map φ.hom).map (π b m).ψ) ⊓ (π b m).fixed (E.map φ.hom))) →
    (∀ Z ∈ [X, Y], Shuts Θ.pole Z) →
    (∀ x ∈ A.ι.toRingHom.range, φ.e x ∈ A.ι.toRingHom.range) → letI up := (R.base h J).up (R.farChart h J)
    φ.IsFixed (R.farChart h J) (up X) → φ.IsFixed (R.farChart h J) (up Y) → X ≤ Y → 0 < δ → ε ∈ Set.Ioc 0 1 → 0 ≤ l →
    0 < r → Tendsto (fun m => (a m : ℝ)) Θ.D.𝒰 (𝓝 r) →
    (∀ {α β : Type} [Fintype α] [Fintype β] (T : Matrix β α h.ring), IsTame A.ι.toRingHom.range (T.map h.ring.subtype) →
      Tendsto (π false · |>.rank T) Θ.D.𝒰 (𝓝 ((Rep.generic h.ring).rank T))) →
    (∀ᶠ m in Θ.D.𝒰, a m ≤ 1 ∧ ∀ {α β : Type} [Fintype α] [Fintype β] (T : Matrix β α h.ring), (π true m).rank T = a m * (π false m).rank T) → ∀ s,
    letI p (b Z m) := (R.farChart h J).special h.matrices (π b m) (Acts.Gives.chart (e b m)) (up Z)
    (∀ᶠ m in Θ.D.𝒰, ∀ t ∈ Icc 1 top, letI a := t • Θ.𝔹.h; Generic.koszul Θ.𝔹 ((p false Y m).mod (p false X m)) a ≤ .ofReal δ ∧
      Generic.koszul Θ.𝔹 ((p false ⊤ m).mod (p false X m)) a ≤ .ofReal δ ∧ ε * (ParametrisedFamilies.gauge _ ((p false Y m).row a) ((p false X m).row a)).toReal ≤ δ) →
    |(μ true).τ s ((ρ true).mod (p true Y) (p true X)) + r * (μ false).τ (-s) ((ρ false).mod (p false Y) (p false X))| ≤ C' * r * δ := by
  filter_upwards [eventually_strong d K wide C0] with N strong
  obtain ⟨top, j, C', yields⟩ := exists_yields d (N + (N + (K + 2 * d + 2) + 0))
  refine ⟨top + N, 8 * C' * CellChoice.unit d N K C + 8 * (K + 2 * d + 2 : ℕ) ^ 2 * N, ?_⟩
  intro _ P _ 𝕏 𝕐 H _ B A _ _ h f Θ R k J φ X Y δ ε l L c O μ ρ π e r a odd closed keeps fixX fixY le δ0 mem l0 r0 lim generic ranks s cell
  let F : Fibre (K := fun m => ((O false).𝕋 m).base.C) A.ι.toRingHom.range (R.acts h J) Θ.D.𝒰 (fun m => ((R.cone h (c false) m).map ((O false).φ m)).module) 1 :=
    ⟨π false, fun m => Acts.Gives.chart (e false m), fun _ => Acts.Gives.full _, (R.base h J).acts, fun T t => by rw [ENNReal.coe_one, one_mul]; exact generic T t⟩
  have full : (R.farChart h J).IsFull := Acts.Gives.full _
  have ch := Weak.isConvex_of_ample Θ.ample.1
  have first (t i) := (R.base h J).koszul_le (X := X) (Y := Y) h.matrices full F ch (mem_Icc.1 i).1 (cell.mono fun _ k => (k t i).1)
  have second (t i) := (R.base h J).koszul_le (X := X) (Y := ⊤) h.matrices full F ch (mem_Icc.1 i).1 (cell.mono fun _ k => (k t i).2.1)
  have third (t i) := (R.base h J).gap_le (X := X) (Y := Y) h.matrices full F ch (cell.mono fun _ k => (k t i).2.2)
  have tends (b) {α β : Type} [Fintype α] [Fintype β] (T : Matrix β α h.ring) (t : IsTame A.ι.toRingHom.range (T.map h.ring.subtype)) :
      Tendsto (π b · |>.rank T) Θ.D.𝒰 (𝓝 ((cond b r 1 : ℝ≥0) * (Rep.generic h.ring).rank T)) := by
    cases b; exacts [by simpa using generic T t, (ENNReal.Tendsto.mul (ENNReal.tendsto_coe.2 (NNReal.tendsto_coe.1 lim)) (.inr (Rep.rank_ne_top _ T)) (generic T t)
      (.inr ENNReal.coe_ne_top)).congr' (ranks.mono fun _ k => (k.2 T).symm)]
  have low := k.isGood J
  replace yields := yields (.plain (R.nearCone J).module) (Φ := Θ.pole) (𝔹 := Θ.𝔹) Θ.ample.1 Θ.central (Θ.zero 1) low.inverts low.good low.finite (closed X (by simp)).keeps
    (closed Y (by simp)).keeps le δ0 ⟨mem.1.le, mem.2⟩ fun t i => have i := Icc_subset_Icc_right le_self_add i; ⟨first t i, second t i, third t i⟩
  replace strong := strong (w := 0) (j := j) (C' := C') k φ low (X := X) (Y := Y) (δ := δ) (u := 1)
    (L' := l / CellChoice.unit d N K C * ((Scale.slack d + 6 * reach d ^ 2) * N * 3 + 12 * reach d ^ 2 * N)) μ ρ e (r := r) (ν := fun _ => 0) odd yields (·.shuts) closed keeps fixX fixY
  replace strong := strong δ0 mem.1 l0 r0 ⟨zero_le_one, le_rfl⟩ tends (first · <| Icc_subset_Icc_right le_add_self ·) fun _ => isMeasure_zero _ _ _ _
  replace strong := strong (fun n cv F eq ρ => by
    have := round_of_ranks (D := Θ.D) (K := fun b m => ((O b).𝕋 m).base.C) (M := fun b => (O b).weak ((k.sum cv).weak (c b)) rfl) (a := a) h.matrices ((R.farChart h J).sum cv)
      ((R.base h J).sum cv) F ρ Θ.𝔹 (((Runs.plain (R.nearCone J).module).twists (slots Θ.𝔹.h j n)).Keeps Θ.pole) 0 ε (l / CellChoice.unit d N K C)
      ((φ.sum cv).part h.matrices ((R.farChart h J).sum cv)) (div_nonneg l0 (CellChoice.unit_pos C0).le) r0 lim
    rw [eq true, eq false] at this; exact this ranks) s
  have key {x y U T : ℝ} (h : |x + r * (1 * y + U * 0)| ≤ T) : |x + r * y| ≤ T := by simpa using h
  exact strong.elim fun _ => key

end FormsAsCovers.Summit.Prime.Strong
