import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.KernelRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.RayBaseChange

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Inner.Folding
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone
open FormsAsCovers.Summit.Strong.Defect (twists slots home)
local notation "Cvx" => Grand.Limit.IsConvex

section
variable {P K₁ ι : Type} [OpField K₁] [Limit.Divisors P] {d N W : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {B : Ground} {A : B.Tame tripleUltrafilter}
  [Fintype ι] [DecidableEq ι] {𝔸 : ι → Window 𝕏.self H d} {R Q : Inner 𝕐 H A} {h : B.SplitsAt tripleUltrafilter} {g : ι → Deg H}
  {F : Q.Folding fun l : Finset (Fin (d + 1)) × ι => g l.2 + #l.1 • (𝔸 l.2).h} {p : Q.Poles h} {f₀ : 𝕏.self.C →ₒ B.E} {Θ : Ray 𝕏.self H N} [Algebra ℚ (Op A.L)]
  [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {T U : Set Site} {o : Deg H}

abbrev layoutUnder {cv : Cvx o.1} (Λ : SheafLayout T U (R.twist cv)) : SheafLayout T U ((R.under (.root 𝕐)).twist cv) := ⟨Λ.toLayout, Λ.J, Λ.site, Λ.rows⟩

variable (S : (F.under (.root 𝕐)).Term (p.under (.root 𝕐)) (R.under (.root 𝕐)) f₀ Θ W) (π : R.Map Q) {Λ : SheafLayout (B.rows ∪ T) ∅ (R.twist S.cv)} {φ : K₁ →ₒ Op A.L}
  (δ : Descent (R.twist S.cv) Λ.J φ.toRingHom) {z : Op A.L}

abbrev Term.lowBase : Strong.Base (((R.under (.root 𝕐)).twist S.cv).acts h (layoutUnder Λ).J) (Generic.lowered δ.C.module) (A.ι.toRingHom.comp φ.toRingHom) :=
  (δ.base h).lower ((R.twist S.cv).acts_under h Λ.J)

theorem Term.haveSameConvexRows_up (Z) : (((R.under (.root 𝕐)).twist S.cv).farChart h Λ.J).HaveSameConvexRows ((R.twist S.cv).farChart h Λ.J)
    ((S.lowBase δ).up (((R.under (.root 𝕐)).twist S.cv).farChart h Λ.J) (lowPart Z)) ((δ.base h).up ((R.twist S.cv).farChart h Λ.J) Z) :=
  Strong.Chart.HaveSameConvexRows.up ((R.twist S.cv).acts_under h Λ.J) (fun _ _ => rfl) (Acts.Gives.full _) (Acts.Gives.full _)

theorem Term.mem_lowBase {a : Deg H} (q : Cvx a.1) {Z} {M : Matrix Unit (Fin (R.n (a + S.o))) (UltraPower B.E tripleUltrafilter)}
    (k : ∀ v, v ∈ ((δ.base h).up ((R.twist S.cv).farChart h Λ.J) Z).row a ↔ M *ᵥ ((R.twist S.cv).farChart h Λ.J).ι q v = 0) (v) :
    letI J := ((R.under (.root 𝕐)).twist S.cv).farChart h Λ.J; v ∈ ((S.lowBase δ).up J (lowPart Z)).row a ↔ M *ᵥ J.ι q v = 0 := by
  have := S.haveSameConvexRows_up δ Z q
  rw [show ((δ.base h).up ((R.twist S.cv).farChart h Λ.J) Z).row a = (Mx.lin M).ker.comap (((R.twist S.cv).farChart h Λ.J).ι q) from Submodule.ext k,
    ← Strong.Chart.map_comap_eq_of_isFull (J₀ := ((R.under (.root 𝕐)).twist S.cv).farChart h Λ.J) ((R.twist S.cv).acts_under h Λ.J) (Acts.Gives.full _) (Acts.Gives.full _)] at this
  exact SetLike.ext_iff.1 (Submodule.map_injective_of_injective (Strong.Chart.inj _ q) this) v

variable (F φ z) in
def IsOver : Prop := ∀ i r c, (z • F.row i * π.app (g i.2 + #i.1 • (𝔸 i.2).h)) r c ∈ Set.range φ

set_option maxHeartbeats 800000 in
theorem Term.shows_low (same : S.π.app = π.app) (k : S.tuple.IsKernel T z) (cut : F.Cuts p T z) (entries : F.IsOver π φ z) :
    S.Shows (Λ := layoutUnder Λ) (S.lowBase δ) z (lowPart (F.low p π δ z)) := by
  refine ⟨k, fun n i => ⟨_, Term.isRow (layoutUnder Λ) k i, ?_⟩⟩
  have key (i : Finset (Fin (d + 1)) × ι) {b} (e : g i.2 + #i.1 • (𝔸 i.2).h = b) : ∃ M : Matrix Unit (Fin (R.n b)) (Op A.L), (∀ r c, M r c ∈ Set.range φ) ∧
      (∀ v, v ∈ F.zeros p T π z b ↔ M *ᵥ v = 0) ∧ ∀ v, v ∈ (F.under (.root 𝕐)).zeros (p.under (.root 𝕐)) T S.π z b ↔ M *ᵥ v = 0 := by
    subst e
    exact ⟨_, entries i, fun _ => zeros_iff cut.out cut.keeps i,
      fun _ => (zeros_iff (F := F.under (.root 𝕐)) cut.out (fun x m l => FormsAsCovers.Summit.Prime.keeps_ker.1 (k.4 x m l)) i).trans (by rw [same]; rfl)⟩
  obtain ⟨j, e, -⟩ := S.rows n i
  obtain ⟨M, entries, x, y⟩ := key (∅, j) (b := n • Θ.𝔹.h + S.o) (by simpa)
  have q := Term.nef Θ n
  have first := S.mem_lowBase (Z := F.low p π δ z) δ q (mem_up_low (π := π) (a := n • Θ.𝔹.h) δ cut S.site entries x q)
  have row (v) := (mem_generic (F := F.under (.root 𝕐)) (p := p.under (.root 𝕐)) (π := S.π) (cv := S.cv) (J := Λ.J) (z := z) (v := v) cut.out
    (site_out (Q := Q) (R := R) S.site Λ) q).trans (y _)
  have second := Term.mem_base (X := (F.under (.root 𝕐)).generic (p.under (.root 𝕐)) T S.π S.cv Λ.J z) ((R.under (.root 𝕐)).twist S.cv) h Λ.J q M row
  exact Submodule.ext fun v => (first v).trans (second v).symm

variable {f : 𝕐.C →ₒ B.E} {c : Bool → B.Cell tripleUltrafilter} (Ξ : Θ.Above 𝕐) (ready : R.IsReady h f Ξ.ray) (O : ∀ b, CellChoice f (c b))

def Term.IsRound (j w : ℕ) (ε l u L : ℝ) (ν : ∀ n, ℤˣ → Generic.Part (twists δ.C.module (slots Θ.𝔹.h j n)) → Generic.Part (twists δ.C.module (slots Θ.𝔹.h j n)) → ℝ) : Prop :=
  ∀ n (cv : ∀ i, Cvx (slots Θ.𝔹.h j n i).1), letI M (b) := (O b).weak (((ready.twist S.cv).sum cv).weak (c b)) rfl; letI J := ((R.twist S.cv).farChart h Λ.J).sum cv
    ∀ G : ∀ b, Fibre (K := fun m => ((O b).𝕋 m).base.C) (A.ι.toRingHom.comp φ.toRingHom).range (((R.twist S.cv).acts h Λ.J).sum (slots Θ.𝔹.h j n)) Ξ.D.𝒰 (M b).V (cond b 1 1),
    (∀ b, (G b).ρ = fun m => Λ.rep (m := m) h .bot (Term.isSub_all h (c b)) bot_le ((O b).φ m)) →
    ∀ ρ, Round (D := Ξ.D) (K := fun b m => ((O b).𝕋 m).base.C) (M := M) h.matrices J ((δ.base h).sum cv) G ρ Ξ.ray.𝔹 ((δ.ρ.twists (slots Θ.𝔹.h j n)).Keeps Ξ.ray.pole) w ε l
      (((freshOf h Λ).sum cv).part h.matrices J) u L (ν n)

theorem gives_sum {R : Inner 𝕐 H A} {J c m} {K : Type} [OpField K] {ψ : h.ring →+* K} {χ} (e : (R.acts h J).Gives ψ ((R.cone h c m).map χ)) {u : ι → Deg H} (cv : ∀ i, Cvx (u i).1) :
    ((R.acts h J).sum u).Gives ψ (((R.sum h cv).cone h c m).map χ) := fun {x y t} p q i => by
  change _ = (((R.sum h cv).on c m x y fun _ => t).map R.hide).map χ
  rw [Acts.map_sum, Inner.on_sum, diagOf_map _ (map_zero _), diagOf_map _ (RingHom.map_zero _)]
  exact congrArg diagOf (funext fun u => e (Weak.Cone.up (cv u) p) (Weak.Cone.up (cv u) q) (Model.Over.mem_shift i _))

set_option maxHeartbeats 1600000 in
theorem Term.IsRound.lower [Generic.HasStandard (𝕏.self.all.axes H)] {j w n ε l u L ν} (round : S.IsRound δ Ξ ready O j w ε l u L ν) (good : (δ.base h).IsGood Ξ.ray)
    (reads : ∀ {𝒰 : Ultrafilter ℕ} {L : ℕ → Robustness.Ranks.Stage d} (M : Generic.Weak N 𝒰 L), Nonempty (M.FiniteModuleReading (Generic.reach d))) (l0 : 0 ≤ l) (u0 : 0 ≤ u)
    (keeps : ∀ x ∈ (A.ι.toRingHom.comp φ.toRingHom).range, (freshOf h Λ).e x ∈ (A.ι.toRingHom.comp φ.toRingHom).range) (cv : ∀ i, Cvx (slots Θ.𝔹.h j n i).1)
    {K : Bool → ℕ → Type} [∀ b m, OpField (K b m)] [∀ b m, Algebra ℚ (K b m)] {M : ∀ b, Generic.Weak N Θ.D.𝒰 fun m => Θ.D.stage (K b m)ᵐᵒᵖ m} {χ : ∀ b m, Op ((c b).Λ m).L →+* K b m}
    (G : ∀ b, Fibre (K := K b) (A.ι.toRingHom.comp φ.toRingHom).range ((((R.under (.root 𝕐)).twist S.cv).acts h Λ.J).sum (slots Θ.𝔹.h j n)) Θ.D.𝒰 (M b).V (cond b 1 1))
    (eq : ∀ b, (G b).ρ = fun m => Λ.rep (m := m) h .bot (Term.isSub_all h (c b)) bot_le (χ b m)) (ρ) : letI J := (((R.under (.root 𝕐)).twist S.cv).farChart h Λ.J).sum cv
    Round (D := Θ.D) (K := K) (M := M) h.matrices J ((S.lowBase δ).sum cv) G ρ Θ.𝔹 (∃ Z, (δ.ρ.twists (slots Θ.𝔹.h j n)).Keeps Ξ.ray.pole Z ∧ lowSum Z = ·) (w + N) ε l
      (((S.fresh (layoutUnder Λ)).sum cv).part h.matrices J) u (L + l * (1 + u) * (2 * ((Generic.Scale.slack d + 6 * Generic.reach d ^ 2) * N))) (lowRank (ν n)) := by
  obtain ⟨π, suit⟩ := (ready.twist S.cv).suit
  let E (b) := (O b).weak (((ready.twist S.cv).sum cv).weak (c b)) rfl
  let r (b m) := Λ.rep (m := m) h .bot (Term.isSub_all h (c b)) bot_le ((O b).φ m)
  have e (b m) : (((R.twist S.cv).acts h Λ.J).sum (slots Θ.𝔹.h j n)).Gives (r b m).ψ ((((R.twist S.cv).sum h cv).cone h (c b) m).map ((O b).φ m)) :=
    gives_sum (R := R.twist S.cv) (h := h) (J := Λ.J) (c := c b) (m := m) (ψ := (r b m).ψ) (χ := (O b).φ m)
      (fun p q k => Matrix.ext fun i j => congrArg ((O b).φ m) (Λ.ψ_act h p q k (c b) m i j (congrFun₂ ((R.twist S.cv).gives h Λ.J p q k) i j))) cv
  have ranks (b m) {α β : Type} [Fintype α] [Fintype β] (T : Matrix β α h.ring) : ((G b).ρ m).rank T = (r b m).rank T := by
    rw [eq]; exact (Λ.rank_rep (m := m) (a := 1) (c' := c b) h .bot (Term.isSub_all h (c b)) bot_le (χ b m) (by simp) T).trans
      (Λ.rank_rep (m := m) (a := 1) (c' := c b) h .bot (Term.isSub_all h (c b)) bot_le ((O b).φ m) (by simp) T).symm
  let V (b) : Fibre (K := fun m => ((O b).𝕋 m).base.C) (A.ι.toRingHom.comp φ.toRingHom).range (((R.twist S.cv).acts h Λ.J).sum (slots Θ.𝔹.h j n)) Ξ.D.𝒰 (E b).V (cond b 1 1) :=
    ⟨r b, fun m => Acts.Gives.chart (e b m), fun m => Acts.Gives.full (e b m), ((δ.base h).sum cv).acts, fun T t => by
      rw [Ξ.link.filter]; exact ((G b).lim T t).congr fun m => ranks b m T⟩
  exact Round.lower (fun a b s p q m => by simp only [Acts.sum, fun i => (R.twist S.cv).acts_under h Λ.J (Weak.Cone.up (cv i) p) (Weak.Cone.up (cv i) q) (Model.Over.mem_shift m _)])
    h.matrices Ξ.link G ρ ((round n cv V (fun _ => rfl) fun b => (reads (E b)).some).mono le_self_add) (down := lowSum) (fun _ _ _ => rfl) id
    (Strong.Chart.IsFull.sum (Acts.Gives.full _) cv) (Strong.Chart.IsFull.sum (Acts.Gives.full _) cv) rfl l0 u0 (fun _ _ _ => lowRank_eq) (fun b m _ _ _ _ T => ranks b m T) (isSlim_low (Θ.exists_axes_baseChange 𝕐)).1
    (fun b _ k => (V b).steady_odd (M := E b) h.matrices _ _ _ ((Poles.inverts (Φ := Ξ.ray.pole) Λ.J suit.pole.1 A.ι.toRingHom).twists _) (good.inverts.twists _)
      (fun m y i => let ⟨⟨_, a, b⟩, c⟩ := suit.units m y i; ⟨⟨(Poles.isPole Λ.J a b).1.sum cv, (good.pole m y i).sum cv⟩, c⟩) k.shuts)
    keeps Ξ.ray.central (Weak.isConvex_of_ample Θ.ample.1) (fun _ _ => rfl) le_add_self

end

open _root_.FormsAsCovers.Summit.Prime.Inner.Folding.Term in
set_option maxHeartbeats 1600000 in
theorem eventually_strong_comparison (d K : ℕ) [NeZero d] (wide : Generic.reach d ≤ K + 2 * d + 2) {C : ℝ} (C0 : 0 ≤ C) : ∀ᶠ N : ℕ in atTop, ∀ w, ∃ (W₀ j : ℕ) (C' : ℝ), ∀ [NeZero N] {B : Ground}
    {P ι K₁ : Type} [OpField K₁] [Algebra ℚ K₁] [Limit.Divisors P] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} [Generic.HasStandard (𝕏.self.all.axes H)] {A : B.Tame tripleUltrafilter}
    [Fintype ι] [DecidableEq ι] {𝔸 : ι → Window 𝕏.self H d} {R Q : Inner 𝕐 H A} {h : B.SplitsAt tripleUltrafilter} {g : ι → Deg H}
    {F : Q.Folding fun l : Finset (Fin (d + 1)) × ι => g l.2 + #l.1 • (𝔸 l.2).h} {p : Q.Poles h} {f f₀} {Θ : Ray 𝕏.self H N} [Algebra ℚ (Op A.L)]
    [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {W} {l L L' ε η u : ℝ} (S : (F.under (.root 𝕐)).Term (p.under (.root 𝕐)) (R.under (.root 𝕐)) f₀ Θ W) (π : R.Map Q)
    (Ξ : Θ.Above 𝕐) (ready : R.IsReady h f Ξ.ray) {c : Bool → B.Cell tripleUltrafilter} (O : ∀ b, CellChoice f (c b)) {O₀ : ∀ b, CellChoice f₀ (c b)} (μ : ∀ b, (O₀ b).StrongRankData K Θ.D C l L ε Θ.Φ)
    (ρ : ∀ b, (S.weak (O₀ b)).FiniteModuleReading (K + 2 * d + 2)) {T z} {Λ : SheafLayout (B.rows ∪ T) ∅ (R.twist S.cv)} {φ : K₁ →ₒ Op A.L} {δ : Descent (R.twist S.cv) Λ.J φ.toRingHom} {ν},
    S.IsRound δ Ξ ready O j w ε (l / CellChoice.unit d N K C) u L' ν → (∀ n, IsMeasure Ξ.ray.𝔹 ((δ.ρ.twists (slots Θ.𝔹.h j n)).Keeps Ξ.ray.pole) w ε (ν n)) →
    W₀ ≤ W → S.π.app = π.app → (δ.base h).IsGood Ξ.ray → S.tuple.IsKernel T z → F.Cuts p T z → F.IsOver π φ 1 → F.IsOver π φ z → ε ∈ Set.Ioc 0 1 → 0 ≤ l → u ∈ Set.Icc 0 1 →
    S.tuple.irr z.ker + S.tuple.irr ⊤ + ε < η → ∀ s, ∃ n, letI t (b s) := (μ b).τ s ((ρ b).mod (S.sub (O₀ b) ((c b).space (A.ι z))) (S.sub (O₀ b) ⊥))
    |t true s + (u * t false (-s) + CellChoice.unit d N K C * ν n s (home _ j n (F.low p π δ z)) (home _ j n (F.low p π δ 1)))| ≤ C' * η := by
  filter_upwards [eventually_strong d K wide C0, Generic.eventually_nonempty_reading d (Generic.reach d)] with N strong reads w
  obtain ⟨top, j, C', yields⟩ := exists_yields d (N + (N + (K + 2 * d + 2) + (w + N)))
  refine ⟨top + N + (K + 2 * d + 2), j, (8 * C' * CellChoice.unit d N K C + 8 * (K + 2 * d + 2 : ℕ) ^ 2 * N) * (d + 2), ?_⟩
  intro _ B P ι K₁ _ _ _ 𝕏 𝕐 H _ A _ _ 𝔸 R Q h g F p f f₀ Θ _ _ W l L L' ε η u S π Ξ ready c O O₀ μ ρ T z Λ φ δ ν round other large same good k cut one entries small l0 u01 o s
  obtain ⟨k₀, k₁⟩ := kernel_const _ k
  have cut₁ : F.Cuts p T 1 := ⟨cut.out, .of_fixed smul_one, fun x _ _ => ⟨x, by simp⟩⟩
  have i₁ := k.irr_nonneg' h (c true); have i₀ := k₀.irr_nonneg' h (c true); have ε0 := small.1
  rw [Tuple.ker_zero'] at i₀
  have η0 : 0 < η := by linarith only [o, i₀, i₁, ε0]
  have y := S.shows_low π δ same k cut entries; have x := S.shows_low π δ same k₁ cut₁ one
  have all := shows_top (Λ := layoutUnder Λ) (base := S.lowBase δ) k₀ fun n v => (S.mem_lowBase (Z := ⊤) δ (nef Θ n)
    (mem_coneBase (C := δ.C) (e := A.ι.toRingHom.comp φ.toRingHom) (X := ⊤) (T := 0) ((R.twist S.cv).farChart h Λ.J) _ (nef Θ n) fun _ => iff_of_true trivial (by simp)) v).2 (by simp)
  have first {t} := y.koszul_le_of_irr_ker_lt (O₀ true) x (η := η) (t := t) (by linarith only [o, i₀, ε0])
  have second {t} := all.koszul_le_of_irr_ker_lt (O₀ true) x (η := η) (t := t) (by rw [Tuple.ker_zero']; linarith only [o, i₁, ε0])
  have pole : p.Mem Θ.Φ (rooted 𝕐 Θ.y) := let ⟨_, _, m, e⟩ := S.poles.1; (congrArg (p.Mem Θ.Φ) (Subtype.ext e)).mp m
  have kx := keeps_low (π := π) (Φ := Ξ.ray.pole) δ cut₁ pole; have ky := keeps_low (π := π) (Φ := Ξ.ray.pole) δ cut pole
  replace yields := (yields δ.ρ (Φ := Ξ.ray.pole) (𝔹 := Ξ.ray.𝔹) (δ := (d + 2) * η) (ε := ε) Θ.ample.1 Ξ.ray.central (Ξ.ray.zero 1) good.inverts good.good good.finite kx ky (low_mono δ)
    (by positivity) ⟨ε0.le, small.2⟩ fun t i => by
      rw [mem_Icc] at i
      exact ⟨(koszul_lowPart (Θ.exists_axes_baseChange 𝕐) _ _).ge.trans (first i.1 (by omega)), (koszul_lowPart (Θ.exists_axes_baseChange 𝕐) ⊤ _).ge.trans (second i.1 (by omega)),
        (mul_le_of_le_one_right ε0.le (y.length (O₀ true) x (mem_Icc.2 (by omega)))).trans (by linarith only [o, i₀, i₁, η0, mul_nonneg (d.cast_nonneg (α := ℝ)) η0.le])⟩).lower (Θ.exists_axes_baseChange 𝕐)
  have keeps : ∀ x ∈ (A.ι.toRingHom.comp φ.toRingHom).range, (freshOf h Λ).e x ∈ (A.ι.toRingHom.comp φ.toRingHom).range := by
    rintro _ ⟨x, rfl⟩; exact ⟨QuaternionForms.move Λ.fresh x, (congrArg A.ι (QuaternionForms.map_move Λ.fresh φ (_root_.map_smul φ) x)).trans (QuaternionForms.map_move Λ.fresh A.ι (_root_.map_smul A.ι) _)⟩
  have low : (S.lowBase δ).IsGood Θ := Ξ.isGood good
  let G (b) := S.whole (Λ := layoutUnder Λ) (O₀ b) (S.lowBase δ)
  replace strong := strong (w := w + N) (j := j) (C' := C') (S.ready.twist S.cv) (S.fresh (layoutUnder Λ)) low (u := u)
    (L' := L' + l / CellChoice.unit d N K C * (1 + u) * (2 * ((Generic.Scale.slack d + 6 * Generic.reach d ^ 2) * N))) μ ρ (π := (G · |>.ρ))
    (fun b => S.gives (O₀ b) (layoutUnder Λ) .bot (isSub_all h (c b)) bot_le) (r := 1) (ν := (lowRank <| ν ·))
    (fun b => S.invariant (O₀ b) (layoutUnder Λ) .bot (isSub_all h (c b)) bot_le) yields (by rintro _ _ ⟨Z, k, rfl⟩; exact Ξ.shuts_sum k.shuts)
    (List.forall_mem_cons.2 ⟨Ξ.shuts kx.shuts, List.forall_mem_singleton.2 (Ξ.shuts ky.shuts)⟩) keeps
  replace strong := strong ((S.haveSameConvexRows_up δ _).isFixed (φ := freshOf h Λ) rfl (isFixed_low δ cut₁ S.site)) ((S.haveSameConvexRows_up δ _).isFixed (φ := freshOf h Λ) rfl (isFixed_low δ cut S.site))
    (by positivity) ε0 l0 one_pos u01 (Bool.rec (G false).lim (G true).lim) (fun t i => first (mem_Icc.1 i).1 (by rw [mem_Icc] at i; omega))
    fun n => ((other n).mono le_self_add).lower (Θ.exists_axes_baseChange 𝕐)
  replace strong := strong (fun n cv V eq ρ => IsRound.lower (K := fun b m => ((O₀ b).𝕋 m).base.C) (M := fun b => (O₀ b).weak (((S.ready.twist S.cv).sum cv).weak (c b)) rfl)
    (χ := (O₀ · |>.φ)) S δ Ξ ready O round good reads (div_nonneg l0 (CellChoice.unit_pos C0).le) u01.1 keeps cv V eq ρ) s
  have value (b s) := y.value (O₀ b) x low (Ξ.shuts kx.shuts) (Ξ.shuts ky.shuts) ((μ b).rank s) (ρ b) (by omega)
  have last {x y v x' y' v' U E : ℝ} (a : x = x') (b : y = y') (c : v = v') (h : |x + (1 : NNReal) * (u * y + U * v)| ≤ E * (1 : NNReal) * ((d + 2) * η)) :
      |x' + (u * y' + U * v')| ≤ E * (d + 2) * η := by simpa [a, b, c, mul_assoc] using h
  exact strong.imp fun n => last (value true s) (value false (-s)) (lowRank_eq (ν := ν n) (Y := home _ j n (F.low p π δ z)) (X := home _ j n (F.low p π δ 1)))

end FormsAsCovers.Summit.Prime.Inner.Folding
