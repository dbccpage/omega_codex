import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Edge.LiftsAlongRay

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

variable {B : Ground} {P ν : Type} [Grand.Limit.Divisors P] {d N W m : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ν] [DecidableEq ν]
  {𝔸 : ν → Window 𝕐 H d} {R Q : Inner 𝕐 H A} {h : B.SplitsAt tripleUltrafilter} {first : ν → Deg H} {F : Q.Folding fun l : Finset (Fin (d + 1)) × ν => first l.2 + #l.1 • (𝔸 l.2).h} {p : Q.Poles h}
  {f : 𝕐.C →ₒ B.E} {Θ : Ray 𝕐 H N} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {c : B.Cell tripleUltrafilter} (S : F.Term p R f Θ W) (O : CellChoice f c)
  {U U' : ∀ m, Generic.Part (Q.module h c m)} {a g : Deg H} {s : 𝕐.Ring}

open Generic (reach)

variable {N' : ℕ} [NeZero N'] {Θ' : Ray 𝕐 H N'}

variable (Θ') in
structure Gauged (K n k : ℕ) (C l L ε : ℝ) (x e : Deg H) (τ : Robustness.Values.Ground (fun _ => H) O.𝕋 → ℝ) where
  μ : O.StrongRankData K Θ'.D C l L ε Θ'.Φ
  V : ℕ → Deg H
  killed : ∀ᶠ m in Θ.D.𝒰, IsKilled S O m (V m) ∧ Transport.AreSmall 𝕐 {(V m).1} ((n : ℝ)⁻¹ • Θ.D.h m)
  rank : Robustness.Ranks.IsRank Θ.D.𝒰 (L := fun m => Robustness.Values.stage (O.𝕋 m) (Θ.D.ample m) (bare 𝕐 H)) (K + 2 * d + 2) τ
  rank' : Robustness.Ranks.IsRank Θ.D.𝒰 (L := fun m => Robustness.Values.stage (O.𝕋 m) (Θ'.D.ample m) (bare 𝕐 H)) (K + 2 * d + 2) (μ.τ (-1))
  blind : HasBlindSmallBoundaryRank Θ O k n x e V ε τ
  agree : Agrees (𝕋 := O.𝕋) Θ.D.𝒰 n k Θ.D.h (Θ'.D.h - Θ.D.h) V 1 ε τ (μ.τ (-1))

variable (Θ') in
structure Rounds (K k : ℕ) (r : ℕ × ℕ) (U : ∀ m, Generic.Part (Q.module h c m)) (v e : Deg H) (ℓ η : ℝ) : Prop where
  long : ∀ᶠ m in Θ.D.𝒰, ∀ j ∈ Icc 1 N', koszul Θ'.𝔹 ((⊤ : Generic.Part _).mod (U m)) (j • Θ'.𝔹.h + S.o) ≤ .ofReal η
  size (m : ℕ) : ∀ j ∈ Icc 1 K, Rk ⊤ ((U m).row (j • Θ'.𝔹.h + S.o)) ≤ .ofReal ℓ
  grid : ∀ᶠ m in Θ.D.𝒰, IsGrid ((⊤ : Generic.Part _).mod (U m)) k r v e S.o η ℓ

variable (c) in
structure LongRayReadings (T : IsAlong R p f Θ') (O : CellChoice f c) (K : ℕ) (β : ℕ → Lift.Bounds (Deg H)) where
  more : (T.weak S O).FiniteModuleReading (K + 2 * d + 2) × (T.weak S O).FiniteModuleReading (reach d) × ((T.ready.twist S.cv).weak c).FiniteModuleReading (reach d)
  tame : Gives more.2.2 fun m => (β m).Hold (Θ'.D.κ m) (Θ'.D.h m)

variable (Θ Θ') in
structure Fit (k : ℕ) (v e : Deg H) : Prop where
  short : Θ.𝔹.h = (k + (d + 2)) • v ∧ k + (d + 2) ∣ N
  nef : Nef e
  long (m : ℕ) : ∃ i : ℕ, Θ'.D.h m - Θ.D.h m = e + i • Θ.Φ

variable (d) in
set_option maxHeartbeats 3200000 in
theorem exists_round (K n k N N' : ℕ) [NeZero N] [NeZero N'] : ∃ E > (0 : ℝ), ∃ r₀ : ℕ, ∀ ℓ ≥ 0, ∀ α > 0, ∃ r, ∀ ε C L l₀, ∀ᶠ η in 𝓝[>] 0, ∀ l ∈ Set.Icc (0 : ℝ) l₀,
    ∀ {B : Ground} {P ν : Type} [Grand.Limit.Divisors P] {W} {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H} {A : B.Tame tripleUltrafilter} [Fintype ν] [DecidableEq ν] {𝔸 : ν → Window 𝕐 H d} {R Q : Inner 𝕐 H A} {h}
      {g : ν → Deg H} {F : Q.Folding fun l : Finset (Fin (d + 1)) × ν => g l.2 + #l.1 • (𝔸 l.2).h} {p : Q.Poles h} {f} {Θ : Ray 𝕐 H N} {Θ' : Ray 𝕐 H N'} [Algebra ℚ (Op A.L)]
      [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {c : B.Cell tripleUltrafilter} {S : F.Term p R f Θ W} {T : IsAlong R p f Θ'} {O : CellChoice f c} (ρ : (S.weak O).FiniteModuleReading (K + 2 * d + 2))
      {v e x u τ β Z} {U : ∀ m, Generic.Part (Q.module h c m)} {y δ}, reach d ≤ K + 2 * d + 2 ∧ K + 2 * d + 2 ≤ n ∧ K + 2 * d + 2 ≤ W → Fit Θ Θ' k v e → Gauged S O Θ' K n k C l L ε x u τ →
      LongRayReadings c S T O K β → S.tuple.IsTrue c ⊤ → S.tuple.IsTrue c Z → (∀ m, Lift.Extends F p (Z m) (U m)) →
      (∀ᶠ m in Θ.D.𝒰, ∀ j ∈ Icc 1 N, koszul Θ.𝔹 ((⊤ : Generic.Part _).mod (U m)) (j • Θ.𝔹.h + S.o) ≤ .ofReal η) → Rounds S Θ' K k (r₀, r) U v e ℓ η →
      (∀ᶠ m in Θ.D.𝒰, (β m).BoundedRoundingTestNear (Θ'.D.κ m) (Θ'.D.h m) ((U m).quot.twist S.o) (Θ'.D.t ·) (E * η) y δ) →
        |-τ (ρ.mod (S.sub O ⊤) (S.sub O Z)) - l * y| ≤ (n + C) * (ε * ℓ) + α + l * δ := by
  obtain ⟨M, M0, r₀, mapped⟩ := exists_mapped d k (n + (d + 2)) (K + 2 * d + 2)
  have N0 := NeZero.pos N; have N1 := NeZero.pos N'
  refine ⟨N' * (N * M : ℕ), by positivity, r₀, fun ℓ ℓ0 α α0 => ?_⟩
  obtain ⟨γ, γ0, tiny⟩ := exists_pos_mul_lt α0 (2 * (K + 2 * d + 2 : ℕ) ^ 2 * 3 : ℝ)
  obtain ⟨r, mapped⟩ := mapped ℓ ℓ0 γ γ0
  refine ⟨r, fun ε C L l₀ => ?_⟩
  have near {f : ℝ → ℝ} {b} (k : Continuous f) (l : f 0 < b) : ∀ᶠ η in 𝓝[>] 0, f η ≤ b := ((k.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_le_const l
  filter_upwards [self_mem_nhdsWithin, (show Tendsto (fun η : ℝ => (N * N' : ℕ) * η) (𝓝[>] 0) (𝓝[>] (0 : ℝ)) by
    simpa using TendstoNhdsWithinIoi.const_mul (c := 0) (b := ((N * N' : ℕ) : ℝ)) (by positivity) tendsto_id).eventually mapped,
    near (f := fun η => letI δ := N * ((N' * M : ℕ) * η); letI θ := (N * M : ℕ) * η
      2 * (K + 2 * d + 2 : ℕ) ^ 2 * (1 * (3 * γ) + (1 + 1) * (2 * (d + 4) * δ)) + n * (subquotientRuleConstant d * δ + ε * (ℓ + subquotientRuleConstant d * δ)) +
        (L * (CellChoice.loss d K * (N' * θ)) + C * (ε * ℓ) + l₀ * (((Generic.Scale.slack d + 16 * reach d ^ 2) * N' + 2) * θ))) (b := (n + C) * (ε * ℓ) + α) (by fun_prop) (by linarith only [tiny])]
    with η (pos : 0 < η) mapped second l ⟨l0, most⟩ B P ν _ W 𝕏 𝕐 H A _ _ 𝔸 R Q h g F p f Θ Θ' _ _ c S T O ρ v e x u τ β Z U y δ ⟨low, le⟩ ⟨⟨step, N₀, eN⟩, ce, poles⟩
      ⟨μ, V, killed, rank, rank', _, agree⟩ ⟨⟨ρ₂, ρ₃, ρ₄⟩, tame⟩ top z ext short k worth
  have filter := Θ'.on.filter.trans Θ.on.filter.symm
  have more {j : ℕ} (p : 0 < j) : ENNReal.ofReal η ≤ .ofReal (j * η) := ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left pos.le (mod_cast p))
  have one := round_part S O T ρ ρ₂ (η := (N' * M : ℕ) * η) (η' := (N * M : ℕ) * η) (killed.mono fun _ => And.left) (add_sub_cancel ..)
    (fun m => (poles m).elim fun i same => (ce.add (.times Θ.cvx i)).of same) agree rank rank' le (by positivity) (by push_cast; ring) ℓ0 zero_le_one γ0.le z top ext (by
      filter_upwards [k.grid, short, k.long, killed] with m grid short long killed
      obtain ⟨⟨i, rest⟩, ⟨pole⟩⟩ := And.intro (poles m) (isPole_of (ext m) S.poles.1)
      refine ⟨?_, killed.2, fun j i => (short j i).trans (more (by positivity)), fun j i => (long j i).trans (more (by positivity))⟩
      rw [Pi.sub_apply, rest, (fine_step step eN m).2, show N * ((N' * M : ℕ) * η) = M * ((N * N' : ℕ) * η) by push_cast; ring]
      exact mapped (fun q i => (grid q i).imp fun _ => .imp_right fun k y z _ i e => (k y z i e).imp_left (·.trans (more (by positivity))))
        (pole.nsmul _) (pole.nsmul _) (fine_step step eN m).1 ce S.cv fun _ => finite_mod _ _)
  obtain ⟨_, E, hold, two⟩ := exists_rounding S (-1) O T μ ρ₂ ρ₃ ρ₄ ρ₄ tame ⟨low, le_rfl⟩ (η := (N * M : ℕ) * η) (by positivity) ℓ0 l0 ext
    (filter ▸ k.long.mono fun m l => ⟨fun j i => (l j i).trans (more (by positivity)), fun j i => ENNReal.toReal_le_of_le_ofReal ℓ0 (k.size m j i)⟩)
  replace two := (two.and hold).filter_mono (congrArg Ultrafilter.toFilter filter).ge
  rw [mul_assoc] at worth
  obtain ⟨m, ⟨⟨cast, near, two⟩, hold⟩, worth⟩ := (two.and worth).exists
  have three := abs_le.1 (worth cast near hold)
  replace two := two.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right most (by have := Transport.cost_twist_constant_pos d (reach d); rw [Generic.Scale.slack_def]; positivity)))
  push_cast [Units.val_neg, Units.val_one] at one two second
  rw [abs_le] at one two ⊢
  exact ⟨by linarith only [one.2, two.2, second, mul_le_mul_of_nonneg_left three.1 l0], by linarith only [one.1, two.1, second, mul_le_mul_of_nonneg_left three.2 l0]⟩

end FormsAsCovers.Summit.Prime.Rays.Edge
