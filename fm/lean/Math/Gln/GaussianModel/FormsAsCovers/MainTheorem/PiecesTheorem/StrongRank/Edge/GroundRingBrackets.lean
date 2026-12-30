import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Edge.Brackets
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Edge.DescentToGroundRing
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Edge.Main

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Rays.Edge
open Prime.Inner Inner.Folding Inner.Folding.Term
open GaussianFoundations.Laurent QuaternionForms Filter Topology Finset Summit.Prime.Strong
open Generic (koszul)
open Transport.Frame (gauge_eq)
open Tests.Filtration (of_mem of_mul)
open scoped ENNReal

open Generic (lowered)

variable {B : Ground} {P ν : Type} [Grand.Limit.Divisors P] {d N N' : ℕ} [NeZero d] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {Q : Inner 𝕐 H A}
  {h : B.SplitsAt tripleUltrafilter} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {c : B.Cell tripleUltrafilter}

variable (Q) in
structure Divided (u b : Deg H) (T : ℕ) (γ : ℝ) (x W' : Deg H) (σ : 𝕐.Ring) : Prop where
  mem : IsTiny u 1 W' ∧ σ ∈ 𝕐.all.sec W'
  divides : ∃ g, IsTiny u T g ∧ ∃ y ∈ 𝕐.all.sec (x + g - W').1, y * σ ∈ 𝕐.all.sec g ∧ Q.length b < Mx.rk (Q.act (b - g) b fun _ => y * σ) + γ

structure Rooted (Θ : Ray 𝕏.self H N) (Θ' : Ray 𝕏.self H N') (K k j rim : ℕ) (r : ℕ × ℕ) (U : ∀ m, Bool → Generic.Part (Q.module h c m)) (o v e W' : Deg H) (σ : 𝕐.Ring) (ℓ η : ℝ) : Prop where
  le (m : ℕ) (a : Deg H) : Nef a → (U m false).row a ≤ (U m true).row a
  short : ∀ᶠ m in Θ.D.𝒰, ∀ i, ∀ j ∈ Icc 1 N, koszul Θ.𝔹 (lowered (U m i).quot) (j • Θ.𝔹.h + o) ≤ .ofReal η
  fine : ∀ᶠ m in Θ.D.𝒰, ∀ y ∈ Icc (k + (d + 2)) rim, (∀ i, koszul Θ.𝔹 (lowered (U m i).quot) (y • v + o) ≤ .ofReal η) ∧
    ∀ X Y : Submodule (Op (c.Λ m).L)ᵐᵒᵖ ((Q.module h c m).obj (y • v + o)), Rk X Y ≤ .ofReal ℓ
  long : ∀ᶠ m in Θ.D.𝒰, ∀ j ∈ Icc 1 N', koszul Θ'.𝔹 (lowered (U m true).quot) (j • Θ'.𝔹.h + o) ≤ .ofReal η
  size (m : ℕ) : ∀ j ∈ Icc 1 K, Rk ⊤ ((U m true).row (j • Θ'.𝔹.h + o)) ≤ .ofReal ℓ
  grid : ∀ᶠ m in Θ.D.𝒰, IsGrid (lowered (U m true).quot) k r v e o η ℓ
  dies : ∀ᶠ m in Θ.D.𝒰, letI b := j • Θ.𝔹.h + o; Rk (((U m true).row b).map ((Q.module h c m).act b (b + W') (𝕐.all.of W' σ)).hom) ((U m false).row _) ≤ .ofReal η

section
variable {K : Type} [OpField K] [Algebra ℚ Kᵐᵒᵖ] {V : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {X Y : Generic.Part V}

def turned (X : Generic.Part V) (o : Deg H) : Generic.Part (V.twist o) := ⟨(X.row <| · + o), fun _ _ _ k => X.keeps (by rwa [add_sub_add_right_eq_sub])⟩

set_option maxHeartbeats 800000 in
theorem vanishes_on {𝔹 : RamanujanBound.Axes (𝕏.self.all.deg H) d} {n j : ℕ} {o g e x : Deg H} {σ y} {η : ℝ≥0∞} (j0 : 0 < j) (co : Nef o) (pos : η ≠ 0 ∧ η ≠ ⊤) (le : ∀ a, Nef a → X.row a ≤ Y.row a)
    (size : (d + 1) * Rk ⊤ (X.row ((j + 1) • 𝔹.h + o)) ≤ n * η) (tiny : IsTiny 𝔹.h ((d + 1) * (n + 1)) g) (small : IsTiny 𝔹.h 1 e)
    (mem : σ ∈ 𝕐.all.sec e ∧ y ∈ 𝕐.all.sec (x + g - e).1 ∧ y * σ ∈ 𝕐.all.sec g) (onto : Rk ⊤ (V.act (j • 𝔹.h + o - g) (j • 𝔹.h + o) (𝕐.all.of g (y * σ))).hom.range ≤ η) {δ}
    (flaws : ∀ i < (d + 1) * (j + 1), koszul 𝔹 (lowered Y.quot) (j • 𝔹.h + o + i • 𝔹.h) ≤ δ) (less : (d + 2) ^ ((d + 1) * (j + 1)) * δ ≤ η)
    (dies : Rk ((Y.row (j • 𝔹.h + o)).map (V.act _ (j • 𝔹.h + o + e) (𝕐.all.of e σ)).hom) (X.row _) ≤ η) :
    Vanishes X Y (j • 𝔹.h + o) ((d + 1) • (j + 1) • 𝔹.h + o) x ((3 * d + 5) * η) := fun b late ρ lies broad => by
  have ch : Nef 𝔹.h := (small.gap 0).of
  rw [add_right_comm] at dies ⊢; rw [add_sub_right_comm] at onto
  refine vanishes (X := turned X o) (Y := turned Y o) (c := j • 𝔹.h) (q := (j + 1) • 𝔹.h) ⟨ch.times _, pos, size⟩ (fun a p => le _ (p.add co)) ⟨tiny.1, (tiny.2.add (ch.gap j 1)).of⟩ small.1 small.2.of mem
    ((Rk.anti_right le_sup_left).trans onto) (((torsion_root (q := (d + 1) • (j + 1) • 𝔹.h + o) (ch.times j).of flaws).trans less).trans' (Rk.mono_left fun v k => mem_hull.2 fun a i s deg => ?_))
    dies (show Nef (j • 𝔹.h + b - (d + 1) • (j + 1) • 𝔹.h) from late.of) ρ lies broad
  obtain ⟨b, rfl⟩ : ∃ b, b + o = a := ⟨_, sub_add_cancel ..⟩
  exact (mem_hull (V := V.twist o)).1 k b (Nef.of i) s (by rwa [add_sub_add_right_eq_sub] at deg)

end

variable (d) in
set_option maxHeartbeats 3200000 in
theorem exists_both (K n k N N' : ℕ) [NeZero N] [NeZero N'] (wide : Generic.reach d ≤ K + 2 * d + 2 ∧ K + 2 * d + 2 ≤ n) : ∃ j > 0, ∃ rim r₀ : ℕ, ∃ E > (0 : ℝ), ∃ G > (0 : ℝ), ∀ ℓ ≥ 0, ∀ α > 0,
    ∃ r T : ℕ, ∃ γ > 0, ∀ ε ∈ Set.Icc 0 1, ∀ C L l₀, ∀ᶠ η in 𝓝[>] 0, ∀ l ∈ Set.Icc (0 : ℝ) l₀,
    ∀ {B : Ground} {P ν : Type} [Grand.Limit.Divisors P] {W} {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H} {A : B.Tame tripleUltrafilter} [Fintype ν] [DecidableEq ν] {𝔸 : ν → Window 𝕏.self H d} {R Q : Inner 𝕐 H A} {h}
      {g : ν → Deg H} {F : Q.Folding fun l : Finset (Fin (d + 1)) × ν => g l.2 + #l.1 • (𝔸 l.2).h} {p : Q.Poles h} {f} {Θ : Ray 𝕏.self H N} {Θ' : Ray 𝕏.self H N'} [Algebra ℚ (Op A.L)]
      [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {c : B.Cell tripleUltrafilter} {S : (F.under (.root 𝕐)).Term (p.under (.root 𝕐)) (R.under (.root 𝕐)) f Θ W}
      {along : IsAlong (R.under (.root 𝕐)) (p.under (.root 𝕐)) f Θ'} {O : CellChoice f c} (ρ : (S.weak O).FiniteModuleReading (K + 2 * d + 2)) {𝓑 v e x W' σ τ β} {a : ℕ} {Z : Bool → c.Sub}
      {U : ∀ m, Bool → Generic.Part (Q.module h c m)} {y δ}, K + 2 * d + 2 ≤ W ∧ n ≤ a → R.IsLean 𝓑 → Fit Θ Θ' k v e → Gauged S O Θ' K n k C l L ε x (a • x) τ → LongRayReadings c S along O K β →
      HasTinyBoundary 𝕏 Θ.𝔹.h Θ.Φ (T * a) x → Divided Q Θ.𝔹.h (j • Θ.𝔹.h + S.o) T γ x W' σ → S.tuple.IsTrue c ⊤ → (∀ i, S.tuple.IsTrue c (Z i)) → (∀ m i, Lift.Extends F p (Z i m) (U m i)) →
      Rooted Θ Θ' K k j rim (r₀, r) U S.o v e W' σ ℓ η → (∀ᶠ m in Θ.D.𝒰, (β m).BoundedRoundingTestNear (Θ'.D.κ m) (Θ'.D.h m) ((lowered (U m true).quot).twist S.o) (Θ'.D.t ·) (E * η) y δ) →
        |τ (ρ.mod (S.sub O (Z true)) (S.sub O (Z false)))| ≤ G * (ε * ℓ) + α ∧ |-τ (ρ.mod (S.sub O ⊤) (S.sub O (Z true))) - l * y| ≤ (n + C) * (ε * ℓ) + α + l * δ := by
  obtain ⟨⟨rim, j, j0, G, G0, edge⟩, E, E0, r₀, round⟩ := And.intro (exists_edge d k n (by omega)) (exists_round d K n k N N')
  replace j0 := (mem_Icc.1 j0).1
  refine ⟨j, j0, rim + (j + (d + 1) * (j + 1)) * (k + (d + 2)), r₀, E, E0, G, G0, fun ℓ ℓ0 α α0 => ?_⟩
  obtain ⟨γ, γ0, tiny⟩ := exists_pos_mul_lt α0 (G + G * N * (3 * d + 5))
  obtain ⟨⟨T, edge⟩, ⟨r, round⟩, M, many⟩ := And.intro (edge ℓ ℓ0 γ γ0) (And.intro (round ℓ ℓ0 α α0) ((tendsto_natCast_atTop_atTop.atTop_mul_const γ0).eventually_ge_atTop ((d + 1) * ℓ)).exists)
  refine ⟨r, T + (d + 1) * (M + 1), γ, γ0, fun ε unit C L l₀ => ?_⟩
  filter_upwards [round ε C L l₀, Ioc_mem_nhdsGT γ0, Ioc_mem_nhdsGT (show 0 < γ / (d + 2) ^ ((d + 1) * (j + 1)) by positivity)] with η round ⟨_, below⟩ ⟨_, less⟩
  intro l ratio B P ν _ W 𝕏 𝕐 H A _ _ 𝔸 R Q h g F p f Θ Θ' _ _ c S along O ρ 𝓑 v e x W' σ τ β a Z U y δ few lean fit gauged readings border ⟨⟨small, mem⟩, u, tu, s, ms, product, onto⟩ top isTrue ext rows worth
  have up (m) := (nonempty_raises (m := m) Q h c).some
  have ray (i) := Nef.add (nef Θ i) S.cv; have ray' (i) := Nef.add (nef Θ' i) S.cv; have ch : Nef Θ.𝔹.h := (small.gap 0).of
  have cv : Nef v := Weak.isConvex_of_ample (fine_step fit.short.1 fit.short.2.choose_spec 0).1
  have short := rows.short.mono fun m l i j k => ((up m).koszul_le (U m i) Θ.𝔹 (ray j) ch).trans (l i j k)
  have more : ENNReal.ofReal η ≤ .ofReal ((3 * d + 5) * γ) := ENNReal.ofReal_le_ofReal (below.trans (le_mul_of_one_le_left γ0.le (by norm_cast; omega)))
  refine ⟨(edge S O ρ (U := fun m i => (up m).part (U m i)) (η := (3 * d + 5) * γ) (.lower lean) few.2 ⟨wide.2, few.1⟩ fit.short.1 fit.short.2 gauged.killed gauged.rank gauged.blind unit
      ⟨border.1, border.2.imp fun _ => .imp_left fun k => ⟨k.1, k.gap _ (Nat.mul_le_mul_right _ le_self_add)⟩⟩ (by positivity)
      ⟨isTrue, fun m i => (up m).extend _ (ext m i), fun m a q => ((up m).row _ q).trans_le ((Submodule.comap_mono (rows.le m a q)).trans ((up m).row _ q).ge),
        short.mono fun _ l i j k => (l i j k).trans more, rows.fine.mono fun m l y i => (l y (Icc_subset_Icc_right le_self_add i)).imp
          (fun l i => ((up m).koszul_le _ _ ((cv.times y).add S.cv) ch).trans ((l i).trans more)) fun l _ _ => ((up m).len ((cv.times y).add S.cv) ..).trans_le (l _ _), ?_⟩).trans (by linarith only [tiny]),
    round l ratio ρ (U := fun m => (up m).part (U m true)) ⟨wide.1, wide.2, few.1⟩ fit gauged readings top (isTrue _) (fun m => (up m).extend _ (ext m _)) (short.mono fun _ l => l _)
      ⟨rows.long.mono fun m l j i => ((up m).koszul_le _ _ (ray' j) (Weak.isConvex_of_ample Θ'.ample.1)).trans (l j i), fun m j i => ((up m).rest _ (ray' j)).trans_le (rows.size m j i),
        rows.grid.mono fun m l q i => (l q i).imp fun 𝔹 ⟨deg, l⟩ => ⟨deg, fun y z b i same => ?_⟩⟩
      (worth.mono fun m l _ _ casts => l ((up m).casts _ (fun b => Nef.add (((along.ready.twist S.cv).weak c).nef_window m b.2) S.cv) casts))⟩
  swap
  · have cb : Nef b := same ▸ ((cv.times y).add (fit.nef.times z)).add S.cv
    refine (l y z i same).imp ((up m).koszul_le _ _ cb (deg ▸ (cv.times _).add (fit.nef.times _))).trans (le_of_eq_of_le ?_)
    rw [Generic.Part.elen_mod_obj, Generic.elen_eq_top_bot, gauge_eq, gauge_eq]; exact ((up m).rest _ cb).trans (Rk.top_bot_quotient _).symm
  have late := eventually_onto (h := h) (c := c) (Q := Q) (a := j • Θ.𝔹.h + S.o - u) (α := γ) (((tu.gap 1 (Nat.succ_le_of_lt (by positivity))).add (ch.gap j 1)).add S.cv).of tu.1 product
  rw [sub_add_cancel] at late
  filter_upwards [rows.fine, rows.dies, Θ.on.filter ▸ late onto] with m fine dies onto
  have row {i} (l : i ≤ (d + 1) * (j + 1)) := fine ((j + i) * (k + (d + 2))) (mem_Icc.2 ⟨Nat.le_mul_of_pos_left _ (by omega), le_add_left (by gcongr)⟩)
  replace row {i} (l) := (show ((j + i) * (k + (d + 2))) • v = (j + i) • Θ.𝔹.h by rw [mul_smul, fit.short.1]) ▸ @row i l
  rw [show ENNReal.ofReal ((3 * d + 5) * γ) = (3 * d + 5) * .ofReal γ by rw [ENNReal.ofReal_mul' γ0.le]; norm_cast]
  refine (up m).vanishes (vanishes_on (n := M) j0 S.cv ⟨(ENNReal.ofReal_pos.2 γ0).ne', ENNReal.ofReal_ne_top⟩ (rows.le m) ?_ ⟨tu.1, tu.gap _⟩ small ⟨mem, ms, product⟩ onto
    (fun i l => (congrArg _ (by module)).trans_le ((row l.le).1 true)) ?_ (dies.trans (ENNReal.ofReal_le_ofReal below))) (ray j) (((ch.times _).times _).add S.cv)
  · grw [(row (i := 1) (Nat.succ_le_of_lt (by positivity))).2]
    simpa [ENNReal.ofReal_mul' ℓ0, ENNReal.ofReal_mul' γ0.le, ENNReal.ofReal_add] using ENNReal.ofReal_le_ofReal many
  grw [← (le_div_iff₀' (by positivity)).1 less, ENNReal.ofReal_mul (by positivity)]; norm_cast

end FormsAsCovers.Summit.Prime.Rays.Edge
