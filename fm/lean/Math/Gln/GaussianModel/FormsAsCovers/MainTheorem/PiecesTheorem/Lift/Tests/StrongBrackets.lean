import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Rounding.ReadingUniformModulus

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Rays

open Prime.Inner Inner.Folding Inner.Folding.Term GaussianFoundations.Laurent Filter Topology Finset Summit.Prime.Strong
open QuaternionForms (Rk)
open Generic (koszul reach)
open Grand.Limit (Divisors)
open Robustness.Ranks (IsRank)
open scoped ENNReal

local notation "Cvx" => Grand.Limit.IsConvex

variable {B : Ground} {P ν : Type} [Divisors P] {d N N' W : ℕ} [NeZero d] [NeZero N] [NeZero N'] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter}

section

variable {K : Type} [OpField K] {V : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (𝔸 : RamanujanBound.Axes (𝕐.all.deg H) d) (a : Deg H) {X Y X' Y' : Generic.Part V}

local notation "𝐫" => fun T : Finset (Fin (d + 1)) => a + Finset.card T • RamanujanBound.Axes.h 𝔸

abbrev chainsOf (X : Generic.Part V) : Submodule Kᵐᵒᵖ (∀ T, V.obj (𝐫 T)) := .pi .univ fun T => X.row (𝐫 T)

theorem koszul_sum {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] (𝔸 : RamanujanBound.Axes 𝒜 d)
    (M : RamanujanBound.GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)) (a) : letI b (T : Finset (Fin (d + 1))) := a + #T • 𝔸.h; letI D := Generic.matrix M b b fun T U => (RamanujanBound.Koszul.coef 𝔸.cen U T).1
    D.range ≤ D.ker ∧ koszul 𝔸 M a + 2 * Rk D.range ⊥ = ∑ T, RamanujanBound.elen (M.obj (b T)) := by
  rw [← koszul_whole, Submodule.map_top, ← Lift.gauge_rows, show Generic.matrix M _ _ _ = Products.Whole.diff M 𝔸.cen 𝔸.h a from (Lift.block_eq ..).symm]
  have twice : (Products.Whole.diff M 𝔸.cen 𝔸.h a).range ≤ (Products.Whole.diff M 𝔸.cen 𝔸.h a).ker := by rintro _ ⟨v, rfl⟩; exact Model.koszul_koszul ..
  refine ⟨twice, ?_⟩
  rw [← Lift.rank_add_ker (Products.Whole.diff M 𝔸.cen 𝔸.h a), ← QuaternionForms.Gauge.add_of_le (Grand.ParametrisedFamilies.gauge _) twice bot_le]
  simp only [Transport.Frame.gauge_eq]; ring

variable (V) in
set_option maxHeartbeats 400000 in
theorem exists_diff : ∃ D : Module.End Kᵐᵒᵖ (∀ T, V.obj (𝐫 T)), D.range ≤ D.ker ∧ ∀ X Y : Generic.Part V,
    koszul 𝔸 (Y.mod X) a + 2 * Rk ((chainsOf 𝔸 a Y).map D) (chainsOf 𝔸 a X) = Rk (chainsOf 𝔸 a Y) (chainsOf 𝔸 a X) := by
  refine ⟨_, (koszul_sum 𝔸 V a).1, fun X Y => ?_⟩
  rw [← rank_mod Y X 𝐫 𝐫 fun T U => Interior.coef_mem (z := 𝔸.cen) 𝔸.mem a U T, QuaternionForms.Rk.pi]
  exact (koszul_sum 𝔸 (Y.mod X) a).2.trans (sum_congr rfl fun _ _ => (Generic.Part.elen_mod_obj ..).trans (Transport.Frame.gauge_eq ..))

variable {𝔸 a} (fin : ∀ k : ℕ, ∀ U Z : Submodule Kᵐᵒᵖ (V.obj (a + k • 𝔸.h)), Rk U Z ≠ ∞)

include fin

theorem koszul_rows (e : ∀ k ≤ d + 1, X.row (a + k • 𝔸.h) = X'.row _ ∧ Y.row (a + k • 𝔸.h) = Y'.row _) : koszul 𝔸 (Y.mod X) a = koszul 𝔸 (Y'.mod X') a := by
  obtain ⟨D, -, sum⟩ := exists_diff V 𝔸 a
  replace e (T : Finset (Fin (d + 1))) := e T.card (by simpa using T.card_le_univ)
  have k := sum X Y
  rw [show chainsOf 𝔸 a X = chainsOf 𝔸 a X' from congrArg (Submodule.pi _) (funext (e · |>.1)),
    show chainsOf 𝔸 a Y = chainsOf 𝔸 a Y' from congrArg (Submodule.pi _) (funext (e · |>.2))] at k
  exact (ENNReal.add_left_inj (ENNReal.add_ne_top.1 ((k.trans (QuaternionForms.Rk.pi ..)).trans_ne (ENNReal.sum_ne_top.2 fun T _ => fin T.card _ _))).2).1 (k.trans (sum X' Y').symm)

theorem koszul_between (l : ∀ k : ℕ, X.row (a + k • 𝔸.h) ≤ Y.row _) : koszul 𝔸 (Y.mod X) a ≤ koszul 𝔸 (Generic.Part.mod ⊤ X) a + koszul 𝔸 (Generic.Part.mod ⊤ Y) a := by
  obtain ⟨D, twice, sum⟩ := exists_diff V 𝔸 a
  have le : chainsOf 𝔸 a X ≤ chainsOf 𝔸 a Y := Submodule.pi_mono fun _ _ => l _
  have top : chainsOf 𝔸 a (⊤ : Generic.Part V) = ⊤ := Submodule.pi_top _
  replace fin (U Z : Submodule Kᵐᵒᵖ (∀ T, V.obj (𝐫 T))) : Rk U Z ≠ ∞ := ne_top_of_le_ne_top ((QuaternionForms.Rk.pi (fun _ => ⊤) fun _ => ⊥).trans_ne (ENNReal.sum_ne_top.2 fun T _ => fin T.card ⊤ ⊥))
    (QuaternionForms.Rk.mono (by simp) (by simp))
  have one := sum X Y; have two := sum X ⊤; have three := sum Y ⊤
  rw [top] at two three
  generalize chainsOf 𝔸 a X = U, chainsOf 𝔸 a Y = Z at le one two three
  have key : Rk (.map D ⊤) U + Rk (.map D ⊤) Z ≤ Rk ⊤ Z + Rk (Z.map D) U := by
    grw [QuaternionForms.Gauge.triangle _ (.map D ⊤) (Z.map D) U, add_right_comm, QuaternionForms.Rk.map_map, ← QuaternionForms.Gauge.sup_self Rk (.map D ⊤) Z, sup_comm _ Z,
      ← QuaternionForms.Gauge.add_of_le _ (le_top (a := Z ⊔ .map D ⊤)) le_sup_left]
    exact add_le_add_left (add_le_add_left (QuaternionForms.Gauge.anti_right _ (sup_le_sup_left (LinearMap.map_le_range.trans twice) _)) _) _
  rw [← QuaternionForms.Gauge.add_of_le _ le_top le, ← one] at two
  refine ENNReal.le_of_add_le_add_right (a := 2 * (Rk ⊤ Z + Rk (Z.map D) U)) (ENNReal.mul_ne_top (by simp) (by simp [fin])) (.trans (le_of_eq ?_) (add_le_add_right (mul_le_mul_right key 2) _))
  exact .trans (by ring) ((congrArg₂ (· + ·) two three).symm.trans (by ring))

end

variable [Fintype ν] [DecidableEq ν] {𝔸 : ν → Window 𝕐 H d} {R Q : Inner 𝕐 H A} {h : B.SplitsAt tripleUltrafilter} {g : ν → Deg H} {F : Q.Folding fun l : Finset (Fin (d + 1)) × ν => g l.2 + #l.1 • (𝔸 l.2).h}
  {p : Q.Poles h} {f : 𝕐.C →ₒ B.E} {Θ : Ray 𝕐 H N} {Θ' : Ray 𝕐 H N'} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {c : B.Cell tripleUltrafilter} (S : F.Term p R f Θ W)

structure Dials where
  (K n k N N' rim : ℕ)
  (a G x ε C l L : ℝ)

variable {S} {Z : Bool → c.Sub} {U : ∀ m, Bool → Generic.Part (Q.module h c m)} {η : ℝ}

set_option maxHeartbeats 800000 in
theorem flawed_sub (O : CellChoice f c) (wide : N + d + 1 ≤ W) (z : ∀ i, S.tuple.IsTrue c (Z i)) (ext : ∀ m i, Lift.Extends F p (Z i m) (U m i))
    (le : ∀ m (a : Deg H), Cvx a.1 → (U m false).row a ≤ (U m true).row a) (pos : 0 ≤ η)
    (l : ∀ᶠ m in Θ.D.𝒰, ∀ i, ∀ j ∈ Icc 1 N, koszul Θ.𝔹 ((⊤ : Generic.Part _).mod (U m i)) (j • Θ.𝔹.h + S.o) ≤ .ofReal η) :
    (S.weak O).KoszulHomologyLE (S.sub O (Z true)) (S.sub O (Z false)) ((d + 2) * η) := l.mono fun m l j i => by
  have cv (k : ℕ) := (nef Θ j).add (nef Θ k)
  have up (k : ℕ) : Cvx (j • Θ.𝔹.h + S.o + k • Θ.𝔹.h).1 := ((nef Θ j).add S.cv).add (nef Θ k)
  have same := moved S O (U · false) (U · true) m
  refine (koszul_rows (X' := part S O (U · false) m) (Y' := part S O (U · true) m) (fun k => Weak.Cone.ne_top _ (cv k)) fun k u => ?_).trans_le
    ((Weak.Cone.koszul_eq (π := (· + S.o)) (fun _ _ => add_right_comm ..) ((zero_add S.o).symm ▸ S.cv) same.gap same.rank Θ.𝔹 (Weak.isConvex_of_ample Θ.ample.1)
      (Products.Rough.convex_of (nef Θ (j - 1)) (show j • Θ.𝔹.h - _ = _ by rw [sub_nsmul _ (mem_Icc.1 i).1]; module))).trans_le
        ((koszul_between (fun k => Weak.Cone.ne_top _ (up k)) fun k => le m _ (up k)).trans ((add_le_add (l _ j i) (l _ j i)).trans ?_)))
  · have n : j + k ∈ Icc 1 W := by rw [mem_Icc] at i ⊢; omega
    erw [← add_smul]; exact ⟨row_eq (U := (U · false)) S O (z _) (ext m _) n, row_eq (U := (U · true)) S O (z _) (ext m _) n⟩
  rw [← ENNReal.ofReal_add pos pos]; exact ENNReal.ofReal_le_ofReal (by linarith only [mul_nonneg d.cast_nonneg pos])

variable (S Θ' Z U) in
structure Shown (D : Dials) (r : ℕ × ℕ) (v e W' : Deg H) (s : 𝕐.Ring) (ℓ η : ℝ) : Prop where
  isTrue : S.tuple.IsTrue c ⊤ ∧ ∀ i, S.tuple.IsTrue c (Z i)
  ext (m i) : Lift.Extends F p (Z i m) (U m i)
  le (m) (a : Deg H) : Cvx a.1 → (U m false).row a ≤ (U m true).row a
  short : ∀ᶠ m in Θ.D.𝒰, ∀ i, ∀ j ∈ Icc 1 N, koszul Θ.𝔹 ((⊤ : Generic.Part _).mod (U m i)) (j • Θ.𝔹.h + S.o) ≤ .ofReal η
  fine : ∀ᶠ m in Θ.D.𝒰, ∀ y ∈ Icc (D.k + (d + 2)) D.rim, (∀ i, koszul Θ.𝔹 ((⊤ : Generic.Part _).mod (U m i)) (y • v + S.o) ≤ .ofReal η) ∧
    ∀ X Y : Submodule (Op (c.Λ m).L)ᵐᵒᵖ ((Q.module h c m).obj (y • v + S.o)), Rk X Y ≤ .ofReal ℓ
  long : ∀ᶠ m in Θ.D.𝒰, ∀ j ∈ Icc 1 N', koszul Θ'.𝔹 ((⊤ : Generic.Part _).mod (U m true)) (j • Θ'.𝔹.h + S.o) ≤ .ofReal η
  size (m) : ∀ j ∈ Icc 1 D.K, Rk ⊤ ((U m true).row (j • Θ'.𝔹.h + S.o)) ≤ .ofReal ℓ
  grid : ∀ᶠ m in Θ.D.𝒰, IsGrid ((⊤ : Generic.Part _).mod (U m true)) D.k r v e S.o η ℓ
  dies : ∀ᶠ m in Θ.D.𝒰, ∀ j ∈ Icc 1 D.rim, letI b := j • Θ.𝔹.h + S.o
    Rk (((U m true).row b).map ((Q.module h c m).act b (b + W') (𝕐.all.of W' s)).hom) ((U m false).row _) ≤ .ofReal η

variable (S) in
structure Gauges (T : IsAlong R p f Θ') (D : Dials) (v W' : Deg H) (s : 𝕐.Ring) (ℓ : ℝ) (σ : c.Sub → c.Sub → ℝ) where
  O : CellChoice f c
  ρ : (S.weak O).FiniteModuleReading (D.K + 2 * d + 2)
  more : (T.weak S O).FiniteModuleReading (D.K + 2 * d + 2) × (T.weak S O).FiniteModuleReading (reach d) × ((T.ready.twist S.cv).weak c).FiniteModuleReading (reach d)
  β : ℕ → Lift.Bounds (Deg H)
  tame : Gives more.2.2 fun m => (β m).Hold (Θ'.D.κ m) (Θ'.D.h m)
  τ : Robustness.Values.Ground (fun _ => H) O.𝕋 → ℝ
  eq (X Y) : σ X Y = -τ (ρ.mod (S.sub O Y) (S.sub O X))
  μ : O.StrongRankData D.K Θ'.D D.C D.l D.L D.ε Θ'.Φ
  V : ℕ → Deg H
  killed : ∀ᶠ m in Θ.D.𝒰, IsKilled S O m (V m) ∧ Transport.AreSmall 𝕐 {(V m).1} ((D.n : ℝ)⁻¹ • Θ.D.h m)
  rank : IsRank Θ.D.𝒰 (L := fun m => Robustness.Values.stage (O.𝕋 m) (Θ.D.ample m) (bare 𝕐 H)) (D.K + 2 * d + 2) τ
  rank' : IsRank Θ.D.𝒰 (L := fun m => Robustness.Values.stage (O.𝕋 m) (Θ'.D.ample m) (bare 𝕐 H)) (D.K + 2 * d + 2) (μ.τ (-1))
  edge {Z : Bool → c.Sub} {U r e η} : 0 < η → Shown (Θ' := Θ') S Z U D r v e W' s ℓ η → |τ (ρ.mod (S.sub O (Z true)) (S.sub O (Z false)))| ≤ D.a + D.G * η
  agree : Agrees (𝕋 := O.𝕋) Θ.D.𝒰 D.n D.k Θ.D.h (Θ'.D.h - Θ.D.h) V D.x D.ε τ (μ.τ (-1))

variable (Θ Θ' p W) in
structure AreRays (D : Dials) (v e W' : Deg H) : Prop where
  size : D.N = N ∧ D.N' = N' ∧ N + d + 1 ≤ W ∧ reach d ≤ D.K + 2 * d + 2 ∧ D.K + 2 * d + 2 ≤ D.n ∧ D.K + 2 * d + 2 ≤ W
  ample : Transport.IsAmple (𝕐.all.rich H) v ∧ Cvx e.1 ∧ Cvx W'.1
  poles (m) : ∃ π π' y y', p.Mem π y ∧ p.Mem π' y' ∧ Θ.D.h m = (D.k + (d + 2)) • (v + π) ∧ Θ'.D.h m - Θ.D.h m = e + π'

variable (d) in
set_option maxHeartbeats 3200000 in
theorem exists_brackets (K n k N N' rim : ℕ) [NeZero N] [NeZero N'] : ∃ E > (0 : ℝ), ∃ r₀ : ℕ,
    ∀ x ≥ 0, ∀ ℓ ≥ 0, ∀ α > 0, ∃ r, ∀ a G ε C L, ∀ l ≥ 0, ∀ᶠ η in 𝓝[>] 0, letI D : Dials := ⟨K, n, k, N, N', rim, a, G, x, ε, C, l, L⟩
    ∀ {B : Ground} {P ν : Type} [Divisors P] {W} {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H} {A : B.Tame tripleUltrafilter} [Fintype ν] [DecidableEq ν] {𝔸 : ν → Window 𝕐 H d} {R Q : Inner 𝕐 H A} {h} {g : ν → Deg H}
      {F : Q.Folding fun l : Finset (Fin (d + 1)) × ν => g l.2 + #l.1 • (𝔸 l.2).h} {p : Q.Poles h} {f} {Θ : Ray 𝕐 H N} {Θ' : Ray 𝕐 H N'} [Algebra ℚ (Op A.L)]
      [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {c : B.Cell tripleUltrafilter} {S : F.Term p R f Θ W} {T : IsAlong R p f Θ'} {v e W' s} {σ : c.Sub → c.Sub → ℝ} {Z : Bool → c.Sub}
      {U : ∀ m, Bool → Generic.Part (Q.module h c m)} {y δ} (G : Gauges S T D v W' s ℓ σ), AreRays (W := W) (p := p) (Θ := Θ) (Θ' := Θ') D v e W' → Shown (Θ' := Θ') S Z U D (r₀, r) v e W' s ℓ η →
      (∀ᶠ m in Θ.D.𝒰, (G.β m).BoundedRoundingTestNear (Θ'.D.κ m) (Θ'.D.h m) ((U m true).quot.twist S.o) (Θ'.D.t ·) (E * η) y δ) →
      |σ (Z false) (Z true)| ≤ a + α ∧ |x * σ (Z true) ⊤ - l * y| ≤ (n + C) * (ε * ℓ) + α + l * δ := by
  obtain ⟨M, M0, r₀, mapped⟩ := exists_mapped d k (n + (d + 2)) (K + 2 * d + 2)
  have N0 := NeZero.pos N; have N1 := NeZero.pos N'
  refine ⟨N' * (N * M : ℕ), by positivity, r₀, fun x x0 ℓ ℓ0 α α0 => ?_⟩
  obtain ⟨γ, γ0, tiny⟩ := exists_pos_mul_lt α0 (2 * (K + 2 * d + 2 : ℕ) ^ 2 * (x * 3) : ℝ)
  obtain ⟨r, mapped⟩ := mapped ℓ ℓ0 γ γ0
  refine ⟨r, fun a G ε C L l l0 => ?_⟩
  have near {f : ℝ → ℝ} {b} (k : Continuous f) (l : f 0 < b) : ∀ᶠ η in 𝓝[>] 0, f η ≤ b := ((k.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_le_const l
  filter_upwards [self_mem_nhdsWithin, (show Tendsto (fun η : ℝ => (N * N' : ℕ) * η) (𝓝[>] 0) (𝓝[>] (0 : ℝ)) by
    simpa using TendstoNhdsWithinIoi.const_mul (c := 0) (b := ((N * N' : ℕ) : ℝ)) (by positivity) tendsto_id).eventually mapped,
    near (f := (a + G * ·)) (b := a + α) (by fun_prop) (by simpa),
    near (f := fun η => letI δ := N * ((N' * M : ℕ) * η); letI θ := (N * M : ℕ) * η
      2 * (K + 2 * d + 2 : ℕ) ^ 2 * (x * (3 * γ) + (x + 1) * (2 * (d + 4) * δ)) + n * (subquotientRuleConstant d * δ + ε * (ℓ + subquotientRuleConstant d * δ)) +
        (L * (CellChoice.loss d K * (N' * θ)) + C * (ε * ℓ) + l * (((Generic.Scale.slack d + 16 * reach d ^ 2) * N' + 2) * θ))) (b := (n + C) * (ε * ℓ) + α) (by fun_prop) (by linarith only [tiny])]
    with η (pos : 0 < η) mapped first second B P ν _ W 𝕏 𝕐 H A _ _ 𝔸 R Q h g F p f Θ Θ' _ _ c S T v e W' s σ Z U y δ ⟨O, ρ, ⟨ρ₂, ρ₃, ρ₄⟩, β, tame, τ, eq, μ, V, killed, rank, rank', edge, agree⟩
      ⟨⟨_, _, wide, low, le⟩, ⟨am, ce, cw⟩, poles⟩ k worth
  have filter := Θ'.on.filter.trans Θ.on.filter.symm
  have more {j : ℕ} (p : 0 < j) : ENNReal.ofReal η ≤ .ofReal (j * η) := ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left pos.le (mod_cast p))
  rw [eq, eq, abs_neg]
  refine ⟨(edge pos k).trans first, ?_⟩
  have one := round_part S O T ρ ρ₂ (η := (N' * M : ℕ) * η) (η' := (N * M : ℕ) * η) (killed.mono fun _ => And.left) (add_sub_cancel ..)
    (fun m => let ⟨_, _, _, _, _, u, _, e⟩ := poles m; (show (Θ'.D.h - Θ.D.h) m = _ from e) ▸ ce.add (p.isConvex u)) agree rank rank' le (by positivity) (by push_cast; ring) ℓ0 x0 γ0.le
    (k.isTrue.2 true) k.isTrue.1 (k.ext · true) (by
      filter_upwards [k.grid, k.short, k.long, killed] with m grid short long killed
      obtain ⟨π, π', _, _, u, w, e₁, e₂⟩ := poles m
      refine ⟨?_, killed.2, fun j i => (short _ j i).trans (more (by positivity)), fun j i => (long j i).trans (more (by positivity))⟩
      rw [Pi.sub_apply, e₂, e₁, show N * ((N' * M : ℕ) * η) = M * ((N * N' : ℕ) * η) by push_cast; ring]
      exact mapped (fun q i => (grid q i).imp fun _ => .imp_right fun k y z _ i e => (k y z i e).imp_left (·.trans (more (by positivity))))
        (isPole_of (U := (U · true)) (k.ext m true) u).some (isPole_of (U := (U · true)) (k.ext m true) w).some am ce S.cv fun _ => finite_mod _ _)
  obtain ⟨_, E, hold, two⟩ := exists_rounding S (-1) O T μ ρ₂ ρ₃ ρ₄ ρ₄ tame ⟨low, le_rfl⟩ (η := (N * M : ℕ) * η) (by positivity) ℓ0 l0 (k.ext · true)
    (filter ▸ k.long.mono fun m l => ⟨fun j i => (l j i).trans (more (by positivity)), fun j i => ENNReal.toReal_le_of_le_ofReal ℓ0 (k.size m j i)⟩)
  replace two := (two.and hold).filter_mono (congrArg Ultrafilter.toFilter filter).ge
  rw [mul_assoc] at worth
  obtain ⟨m, ⟨⟨cast, near, two⟩, hold⟩, worth⟩ := (two.and worth).exists
  have three := abs_le.1 (worth cast near hold)
  push_cast [Units.val_neg, Units.val_one] at one two second
  rw [abs_le] at one two ⊢
  exact ⟨by linarith only [one.2, two.2, second, mul_le_mul_of_nonneg_left three.1 l0], by linarith only [one.1, two.1, second, mul_le_mul_of_nonneg_left three.2 l0]⟩

end FormsAsCovers.Summit.Prime.Rays
