import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RayComparison.TermRanks

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open CategoryTheory Filter Topology Transport RamanujanBound Robustness.Link
open Grand.Limit (Divisors IsConvex majorant)
open Fibres (polars sharp)
open Products.Rough (shift)
open Robustness.Covers (Cvx)
open Robustness.Degrees (IsLean)
open GaussianFoundations.Laurent (Op)

set_option maxHeartbeats 6400000 in
theorem exists_long (d : ℕ) [NeZero d] : ∀ᶠ J : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ (k a : ℝ) (l : ℝ → ℝ), ∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ L₀ > (0 : ℝ), ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∃ L,
    ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {H} [Fact (X.IsBig H.1)] {z W U : Deg H} {t Θ 𝓦 o σ S} (Λ : SlopedWallSystem (X := X) N z W t Θ U 𝓦 (twistStepBound d o k) a σ S) {E R},
    (Rays.lag d + (2 * d + 3) : ℕ) ≤ k → S ≤ E ∧ 8 * N ^ 2 * (σ + 2) ≤ ε * E → Λ.Rounds U (twistStepBound d o k) S R l → ∃ F ≥ E, ∀ κ > 0, ∀ᶠ i in atTop,
    ∀ ⦃Y : X.Over⦄ ⦃D : Generic.Scale ℕ (Y.all.rich H)⦄ ⦃n h s Ψ q g⦄ ⦃e : Deg H⦄, 0 ≤ e.1 ∧ IsConvex (e.1 - ((Rays.lag d + 2) * y) • R) → (∀ m, IsRound X.self z W t (D.h m) L₀) →
      SlopedWallSystem.Holds F i 0 κ (σ + 1) Λ n h s → (D.h = h + fun _ => e) → Cvx (Ψ - Λ.D i) → (∀ m, Dom (X.self.all.rich H) (k • h m) g) →
      IsTestCompatible D z W (g + (Rays.lag d + (2 * d + 3)) • e) t Θ n q → ∀ x : ℝ, |x| * (2 * (a + N)) ≤ 1 →
      ∀ {B : Prime.Ground} {f} {c : B.Cell tripleUltrafilter} [∀ m, Algebra ℚ (Op (c.Λ m).L)] (O : CellChoice (Y := Y) f c) {T : ∀ m, ShiftRepresentation (O.𝕋 m).base.flat}, (∀ m, StrongRankDescent.Wheel (T m)) →
        ∃ μ : O.StrongRankData N D (18 * N ^ 2 + 1) (x * q / (3 * N)) L ε Ψ, ∀ u : ℤˣ,
          Robustness.Ranks.IsRank D.𝒰 (L := fun m => Robustness.Values.stage (O.𝕋 m) (D.ample m) (Robustness.Values.kind Y H ∅)) N (μ.τ u) ∧
          ∀ ρ, SlopedWallSystem.Reads E i J Λ n h s D.𝒰 T (((u : ℤ) * x) • Λ.test E n (Λ.twist E n o g h)) ρ →
            Rays.Agrees D.𝒰 (H := fun _ => H) N (Rays.lag d) h (fun _ => e) (fun m => Λ.k.mid (n m • (Λ.w i).K)) 1 ε ρ (μ.τ u) := by
  obtain ⟨J₀, metered⟩ := exists_eventuallyHasRankFunctions d
  filter_upwards [exists_reads d, exists_doublings d, eventually_ge_atTop J₀] with J reads chain later
  filter_upwards [reads, chain, metered, (eventually_ge_atTop (Generic.reach d)).and (eventually_ge_atTop (Generic.reach (d + 1))), eventually_gt_atTop (Rays.lag d),
    exists_leg d J 0 ⟨le_rfl, le_self_add⟩] with N reads chain ⟨C, C0, metered⟩ wide lagged leg
  intro k a l y ⟨y0, y1⟩ L₀ L0 ε ⟨ε0, ε1⟩
  obtain ⟨c, ec⟩ : ∃ c, (|a⁻¹ * (L₀ * cost d (k + (2 * d + 3)))| + |a⁻¹ * l y|) * C = c := ⟨_, rfl⟩
  obtain ⟨δ, δ0, one, tiny⟩ := ((eventually_le_nhds one_pos).and (eventually_mul_le (1 + c) (half_pos ε0))).exists_gt
  obtain ⟨r, far⟩ := pow_unbounded_of_one_lt (1 / δ) one_lt_two
  refine ⟨9 * N ^ 2 + 7 * c + (r + 1) * N + 4 * (N ^ 2 + 1), ?_⟩
  rintro P _ X H _ z W U t Θ 𝓦 o σ S Λ E R steps ⟨long, slight⟩ ⟨u, cu, lean, rfl, linear⟩
  obtain ⟨⟨a0, σ0, S0⟩, l1, linear⟩ := And.intro Λ.pos (linear y y0)
  have N0 := lagged.pos; have E0 := S0.trans_le long; have N1 : (1 : ℝ) ≤ N := mod_cast N0; have k0 := (Nat.cast_nonneg _).trans steps
  obtain ⟨F, eF⟩ : ∃ F, 2 ^ r * (2 * E) = F := ⟨_, rfl⟩
  have most : E ≤ F := eF ▸ (Nat.le_mul_of_pos_left _ two_pos).trans (Nat.le_mul_of_pos_left _ (by positivity))
  replace far : 2 * (σ + 2) ≤ δ * F := by
    have := E.cast_nonneg (α := ℝ)
    rw [← eF]; push_cast; nlinarith only [(div_lt_iff₀ δ0).1 far, this, slight, ε1, σ0, one_le_pow₀ (n := 2) N1]
  refine ⟨F, most, fun κ κ0 => ?_⟩
  obtain ⟨l₂, l0, work⟩ := Λ.work κ κ0
  filter_upwards [(eventually_all_finset (Finset.Icc E F)).2 fun _ m => work _ (long.trans (Finset.mem_Icc.1 m).1) δ δ0, linear F (long.trans most)]
    with i work linear Y D n h s₀ Ψ q g₀ e₀ ⟨eff, room⟩ round short degree above twist tested x small _ f cell _ O T wheel
  obtain ⟨⟨bend, eb⟩, g, eg⟩ := And.intro (exists_eq (a' := Λ.k.up (e₀ - y • Λ.k.mid u) + y • u)) (exists_eq' (a' := g₀ + (Rays.lag d + (2 * d + 3)) • e₀))
  rw [eg] at tested
  have spare (v : ℝ) (p : 0 ≤ v := by positivity) := (Cvx.of (a := e₀ - ((Rays.lag d + 2) * y) • Λ.k.mid u) room).add ((Λ.k.convex_mid₂ cu).smul (mul_nonneg p y0.le))
  have bent (v : ℝ) (p : 0 ≤ v := by positivity) := cu.smul (mul_nonneg p y0.le)
  have ce : Cvx e₀ := (spare (Rays.lag d + 2)).congr
  have b : SlopedWallSystem.Holds F i 0 κ (σ + 2) Λ n D.h (s₀ + fun _ => bend) := by
    refine ⟨⟨⟨κ0, by positivity⟩, short.late, fun m => (((short.past m).add (bent 1)).add (Λ.k.convex_up₂ (spare (Rays.lag d + 1)))).congr ?_,
      fun m => eb ▸ ((short.lean m).add ((IsLean.flat (e₀ - y • Λ.k.mid u).1).add (lean.smul y0.le))).mono (by simp) (by linarith only [y1, show (1 : ℝ) ≤ n m from Nat.one_le_cast.2 (short.late m).pos]), fun m => ?_,
      short.eff.imp fun _ => .imp_right fun l m => degree ▸ le_add_of_le_of_nonneg (l m) eff⟩,
      fun m => (((short.upper m).add (bent 1)).add (Λ.k.convex_up₂ ((spare (Rays.lag d)).smul (x := 2⁻¹) (by simp)))).congr ?_, fun m => ((short.lower m).add ce).congr ?_⟩
    all_goals simp only [Pi.add_apply, eb, map_add, map_sub, map_smul, degree, Ribs.least, short.mid, show ∀ a, Λ.k.mid (Λ.k.up a) = a from fun _ => rfl]; module
  have dom (m) : Dom (X.self.all.rich H) (k • D.h m) g := ((twist m).add (.of_abs (x := (Rays.lag d + (2 * d + 3) : ℕ)) (nef_of ce) ((Nat.abs_cast _).trans_le steps))).congr
    (by rw [degree]; exact (smul_add ..).symm) (by rw [← eg, Nat.cast_smul_eq_nsmul])
  have twice : |2 * x| * a ≤ 1 := by rw [abs_mul, abs_two]; linarith only [small, show 0 ≤ |x| * N by positivity]
  have once : |x| * a ≤ 1 := by nlinarith only [small, abs_nonneg x, a0, N1]
  let line := b.line (E₀ := E) (o := o) (k := Rays.delay d) (y := k + (2 * d + 3)) wide (work F (by simpa)) round
    ⟨most, by positivity, add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl⟩ ⟨L0, l0⟩ ⟨N0, E0.trans_le most⟩ ⟨far, one⟩
  obtain ⟨rig, deep⟩ := line.rig₀ (g := fun m => g - (2 * d + 3) • D.h m) fun m =>
    ((dom m).add (.of_abs (x := -(2 * d + 3)) (D.ample m).nef ((abs_neg _).trans_le (abs_of_pos (by positivity)).le))).congr (add_smul ..).symm (by module)
  replace linear := linear (j := 0) (s := s₀ + fun _ => bend) (g := fun m => Λ.twist E n o g D.h m + -((2 * (d + 1) + 3 + Rays.delay d) • Λ.ray F n (s₀ + fun _ => bend) m)) short.late
    (fun m => (((short.past m).add ((Cvx.of (a := Tests.Space.polar Λ.H') Λ.H'.2).smul κ0.le)).add (Λ.k.convex_up₂ (spare (Rays.lag d + 1)))).congr
      (by simp only [Pi.add_apply, eb, map_add, map_sub, map_smul, Ribs.least]; module))
    fun m => .of_le (b.ample F m).nef (add_smul (2 * (k + (2 * d + 3)) + o : ℝ) ((2 * (d + 1) + 3 + Rays.delay d : ℕ) : ℝ) (Λ.ray F n (s₀ + fun _ => bend) m) ▸
      (b.dom_twist b.half o k0 dom most m).add (by
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← neg_smul]; exact .of_abs (b.ample F m).nef (by rw [abs_neg, Nat.abs_cast]))) (add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl)
  rw [← funext (SlopedWallSystem.test_twist (Λ.twist E n o g D.h) _), show Λ.test F n (Λ.twist E n o g D.h) = _ from (funext (SlopedWallSystem.test_twist _ fun m => Λ.k.up (g - (2 * d + 3) • D.h m))).symm] at linear
  have : Fact (X.line.IsBig line.H'.1) := ⟨Λ.k.big⟩
  obtain ⟨μ, eqs, meter⟩ := metered (l₁ := l y) (x := x) (Φ := Ψ) line (c := c) (by simp only [← ec, abs_mul x, abs_mul a⁻¹]; grw [show |x| ≤ a⁻¹ from one_div a ▸ (le_div_iff₀ a0).2 once, ← le_abs_self a⁻¹])
    { rig with pos := ⟨rig.pos.1, l1⟩, linear } deep (by positivity) small ⟨δ0.le, one⟩ tiny (fun _ => le_rfl) tested rfl (fun u m => (Λ.low i u m).mono above) line.linePolarisation (fun _ => rfl) O wheel
  rw [show (line.test fun m => g - (2 * d + 3) • D.h m) = Λ.test F n (Λ.twist E n o g D.h) from funext (SlopedWallSystem.test_twist _ fun m => Λ.k.up (g - (2 * d + 3) • D.h m))] at meter
  obtain ⟨γ, γ0, eγ⟩ : ∃ γ > 0, 4 * N ^ 2 * γ = ε := ⟨ε / (4 * N ^ 2), by positivity, by field_simp⟩
  have fine : 2 * (σ + 2) ≤ γ * E ∧ γ ≤ 1 := ⟨le_of_mul_le_mul_left (a := 4 * (N : ℝ) ^ 2) (by rw [← eγ] at slight; linarith only [slight]) (by positivity),
    ε1.trans' (eγ ▸ le_mul_of_one_le_left γ0.le (by nlinarith only [N1]))⟩
  obtain ⟨ρ, bottom⟩ := reads (b.less most) E0 fine D.𝒰 (𝕋 := O.𝕋) T
  have size (e : ℤˣ) (x : ℝ) : |(e : ℤ) * x| = |x| := by rw [abs_mul, abs_unit_intCast, one_mul]
  have norm (e : ℤˣ) := (b.less most).deep (work E (by simpa)) tested.late ((size e x).symm ▸ once) (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg _))
    (b.dom_twist b.half o k0 dom le_rfl)
  have near (e) := chain b.1 (fun E' m => ⟨work E' m, b.dom_twist b.half o k0 dom (Finset.mem_Icc.1 m).1⟩) ⟨E0, by rwa [mul_left_comm, size], tested.late,
    le_add_of_le_of_nonneg (by linarith only [(Rays.lag d).cast_nonneg (α := ℝ)]) (Nat.cast_nonneg _)⟩ r ⟨le_rfl, eF⟩ (ε := N * γ)
    ⟨fine.1.trans (by gcongr; exact le_mul_of_one_le_left γ0.le N1), ε1.trans' (eγ ▸ mul_le_mul_of_nonneg_right (by nlinarith only [N1]) γ0.le)⟩ (bottom.reads (norm e))
    (.mono ⟨fun _ => (meter e).1, (meter e).2.1⟩ later)
  rw [show 2 * N * (N * γ) = 2 * N ^ 2 * γ by ring] at near
  obtain ⟨ν, eq, -⟩ := μ.exists_change N0 _ (fun m => eqs ▸ ⟨_, ⟨_, .inr rfl, rfl⟩, rfl⟩) ⟨⟨by positivity, by linarith only [eγ, ε1]⟩, by linarith only [eγ]⟩
    (fun e => List.forall_mem_cons.2 ⟨(bottom.reads (norm e)).1 _, List.forall_mem_singleton.2 (meter e).1⟩) near fun M Γ η m pos uniform cover => by
      simpa only [UnitsInt.univ, Finset.sum_pair (show (1 : ℤˣ) ≠ -1 by decide), abs_one, one_add_one_eq_two, one_mul, Pi.zero_apply, sub_zero, Pi.neg_apply, sub_neg_eq_add] using
        bottom.linear (fun _ => 1) norm (fun _ _ _ _ => by simp [-LinearMap.coe_comp]) pos uniform cover
  refine ⟨ν, fun e => ⟨eq ▸ (bottom.reads (norm e)).1 _, fun ρ first => ?_⟩⟩
  refine leg (𝕋 := O.𝕋) (T := T) (c := fun _ => bend) (g' := Λ.twist E n o g D.h) (short.less most) (show SlopedWallSystem.Bears E i 0 κ (σ + 2) Λ n (h + fun _ => e₀) _ from degree ▸ b.less most)
    (work E (by simpa)) ⟨E0, le_rfl, by linarith only, slight.trans' (mul_le_mul_of_nonneg_right (by
      push_cast; nlinarith only [N1, show (Rays.lag d + 1 : ℝ) ≤ N from mod_cast lagged]) (by positivity))⟩ ⟨ε1, (size e x).symm ▸ once, tested.late⟩
    ⟨by positivity, le_add_of_le_of_nonneg (by linarith only [(Rays.lag d).cast_nonneg (α := ℝ)]) (Nat.cast_nonneg _)⟩ (short.dom_twist short.half o k0 twist le_rfl)
    (fun m => ⟨⟨((Λ.k.convex_up₂ (spare (Rays.lag d + 1))).add (bent 1)).congr ?_, ce⟩, fun v => ?_, (((short.nef m).add (Λ.k.convex_up₂ (spare 1))).add (bent (Rays.lag d + 1))).congr ?_, ?_⟩) first
    (by rw [← degree, eq]; exact bottom.reads (norm e))
  pick_goal 2
  · rw [eb]; change e₀.1 v.1 ≤ e₀.1 v.1 - y * u.1 (v.1, 0) + y * u.1 v
    nlinarith only [(lean v).1, y0]
  all_goals simp only [SlopedWallSystem.twist, degree, Pi.add_apply, ← eg, eb, map_add, map_sub, map_smul, map_nsmul]; module

end FormsAsCovers.Summit.Prime.Strong
