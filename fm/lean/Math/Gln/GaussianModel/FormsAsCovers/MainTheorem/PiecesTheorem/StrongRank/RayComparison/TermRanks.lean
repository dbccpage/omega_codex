import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RayComparison.IteratedDoubling

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open CategoryTheory Filter Topology Transport RamanujanBound Robustness.Link
open Grand.Limit (Divisors IsConvex majorant)
open Fibres (polars sharp)
open Products.Rough (shift)
open Robustness.Covers (Cvx)
open Robustness.Degrees (IsLean)
open FormsAsCovers.Shear (tw)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex}
variable {N S E E' i j J : ℕ} {z W U : Deg H} {t : Generic.Test (X.self.all.axes H)} {Θ : Set P} {𝓦 : Set (P → ℝ)} {K a σ κ δ ε l Δ x : ℝ} {Λ : SlopedWallSystem N z W t Θ U 𝓦 K a σ S} {n : ℕ → ℕ}
  {h : ℕ → Deg H} {s g : ℕ → Deg Λ.H'} {Y : X.Over} {𝕋 : ℕ → Summit.Near.EvenSiteBaseChange Y} {𝒰 : Ultrafilter ℕ}

open GaussianFoundations.Laurent (Op)

set_option maxHeartbeats 1600000 in
theorem _root_.FormsAsCovers.Summit.Prime.CellChoice.StrongRankData.exists_change {D : Generic.Scale ℕ (Y.all.rich H)} {B : Prime.Ground} {f} {c : B.Cell tripleUltrafilter} [∀ m, Algebra ℚ (Op (c.Λ m).L)] {O : CellChoice (Y := Y) f c} {L A Φ} {V : ℕ → Deg H}
    (μ : O.StrongRankData N D (18 * N ^ 2 + 1) l L (ε / 2) Φ) (N0 : 0 < N) (ρ : ℤˣ → _) (mem : ∀ m, (V m).1 ∈ μ.E m) (slight : δ ∈ Set.Icc 0 1 ∧ δ ≤ ε / 2)
    (rank : ∀ e, ∀ σ ∈ [ρ e, μ.τ e], Robustness.Ranks.IsRank D.𝒰 (L := fun m => Robustness.Values.stage (O.𝕋 m) (D.ample m) (Robustness.Values.kind Y H ∅)) N σ)
    (near : ∀ e, Rays.RanksNearlyAgree D.𝒰 (H := fun _ => H) N D.h V A δ (ρ e) (μ.τ e)) (odd : Rays.RanksNearlyAgree D.𝒰 (H := fun _ => H) N D.h V (2 * N ^ 2) δ (ρ 1) (-ρ (-1))) :
    ∃ ν : O.StrongRankData N D (18 * N ^ 2 + 1) l (L + A + 4 * (N ^ 2 + 1)) ε Φ, ν.τ = ρ ∧ ν.E = μ.E := by
  refine ⟨⟨ρ, fun e => (isRank_units D (rank e _ (by simp))).mono (show N ≤ N + 2 * d + 2 by omega), μ.E, μ.small, fun {Γ M U M' Q} u v η ℓ pos ℓ0 uniform deep hyp => ?_⟩, rfl, rfl⟩
  have new (e) := rank_across (rank e (ρ e) (by simp)) u v (hyp.mono fun _ k => k.2.2)
  have cover : ∀ᶠ m in D.𝒰, Robustness.Values.Covers (Γ m) {(V m).1} (D.h m) N η (M' m) ∧ ∀ k ∈ Set.Icc 1 N, len ((M' m).obj (k • D.h m)) + η ≤ ℓ + 4 * η :=
    (hyp.and (new 1).2).mono fun m k => ⟨⟨k.1.1.1, k.1.1.2, fun _ e => k.1.1.3 _ (e ▸ mem m), fun _ e => k.1.1.4 (Set.mem_of_eq_of_mem e (mem m))⟩, fun j l => by linarith only [k.2 j l]⟩
  have less : δ * (ℓ + 4 * η) ≤ ε / 2 * ℓ + 4 * η := by linarith only [mul_le_mul_of_nonneg_right slight.2 ℓ0, mul_le_mul_of_nonneg_right slight.1.2 pos.le]
  have z := mul_nonneg (slight.1.1.trans slight.2) ℓ0; have sq := sq_nonneg (N : ℝ)
  have three {p q r s a b : ℝ} (x : |p - q| ≤ a) (y : |q - r| ≤ b) (z : |s - r| ≤ a) : |p - s| ≤ 2 * a + b := by clear * - x y z; grind
  refine ⟨(sub_neg_eq_add (ρ 1 M) _ ▸ three (new 1).1 (odd pos uniform cover) (s := -ρ (-1) M) (by rw [Pi.neg_apply, neg_sub_neg, abs_sub_comm]; exact (new _).1)).trans
    (by linarith only [less, z, mul_nonneg sq z, mul_nonneg sq pos.le, mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) (Nat.one_le_cast (α := ℝ) |>.2 N0)) pos.le]), fun e =>
      ((μ.close u v pos ℓ0 uniform deep hyp).2 e).mono fun m k => (abs_sub_le ..).trans ((add_le_add (three (new e).1 (near e pos uniform cover)
        (rank_across (rank e (μ.τ e) (by simp)) u v (hyp.mono fun _ k => k.2.2)).1) k).trans (by linarith only [less, mul_nonneg sq z]))⟩

variable (Λ i) in
abbrev SlopedWallSystem.base : Deg H := Λ.F 0 + Λ.k.mid (Λ.Ω i) + Λ.D i + z

variable (Λ E i J κ ε) in
def SlopedWallSystem.Serves [Fact (X.IsBig H.1)] (o : ℕ) (k L : ℝ) (h Φ : Deg H) : Prop := ∀ ⦃Y : X.Over⦄ ⦃D : Generic.Scale ℕ (Y.all.rich H)⦄ ⦃Ψ β M l g⦄, letI n m := β * (m + 1)
  D.IsOn z W h Ψ β M → 0 < β → 0 < M → 0 ≤ Ψ.1 → Cvx (Ψ - Φ) → Dom (X.self.all.rich H) (k • h) g → IsTestCompatible D z W g t Θ n l → (∀ m, Dom (X.self.all.rich H) (k • D.h m) g) ∧
  ∃ s, (Holds E i 0 κ (σ + 1) Λ n D.h s ∧ ∀ F : ℕ, Cvx (Ψ - (4 * F + 2 * N + 2 : ℝ) • Λ.base i) → Holds F i 0 κ (σ + 1) Λ n D.h s) ∧
    ∀ x : ℝ, |x| * (2 * (a + N)) ≤ 1 → ∀ {B : Prime.Ground} {f} {c : B.Cell tripleUltrafilter} [∀ m, Algebra ℚ (Op (c.Λ m).L)] (O : CellChoice (Y := Y) f c)
    {T : ∀ m, ShiftRepresentation (O.𝕋 m).base.flat}, (∀ m, StrongRankDescent.Wheel (T m)) → ∃ ρ, TestRanks E i J (ε / (4 * N ^ 2)) Λ n D.h s D.𝒰 T ρ ∧
      ∃ μ : O.StrongRankData N D (18 * N ^ 2 + 1) (x * l / (3 * N)) L ε Ψ, μ.τ = fun e : ℤˣ => ρ (((e : ℤ) * x) • Λ.test E n (Λ.twist E n o g D.h))

variable (d) in
set_option maxHeartbeats 1200000 in
theorem exists_term : ∀ᶠ J : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {H} [Fact (X.IsBig H.1)] {z W U h : Deg H} {t Θ 𝓦 o k a σ S}
    (Λ : SlopedWallSystem (X := X) N z W t Θ U 𝓦 (twistStepBound d o k) a σ S) {E L₀} {ε : ℝ}, 0 ≤ k ∧ ε ∈ Set.Ioc 0 1 → S ≤ E ∧ 8 * N ^ 2 * (σ + 1) ≤ ε * E → IsAmple (X.self.all.rich H) h →
    (∃ δ > (0 : ℝ), δ • H.1 ≤ h.1) → Cvx (h - (4 : ℝ) • U) → 0 < L₀ → IsRound X.self z W t h L₀ →
      ∃ κ > 0, ∃ L, ∃ c ≥ (0 : ℝ), ∀ᶠ i in atTop, Λ.Serves E i J κ ε o k L h (c • Λ.base i) := by
  obtain ⟨J₀, metered⟩ := exists_eventuallyHasRankFunctions d
  filter_upwards [exists_reads d, exists_doublings d, eventually_ge_atTop J₀] with J reads chain later
  filter_upwards [reads, chain, metered, (eventually_ge_atTop (Generic.reach d)).and (eventually_ge_atTop (Generic.reach (d + 1))), eventually_gt_atTop 0] with N reads chain ⟨C, C0, metered⟩ wide N0
  intro P _ X H _ z W U h t Θ 𝓦 o k a σ S Λ E L₀ ε ⟨k0, ε0, ε1⟩ ⟨long, slight⟩ am eff poly L0 round
  obtain ⟨⟨a0, σ0, S0⟩, u, v, v0, lean, mid, -, cu⟩ := And.intro Λ.pos (Robustness.Degrees.exists_lean Λ.k)
  have E0 := S0.trans_le long; have N1 : (1 : ℝ) ≤ N := mod_cast N0
  obtain ⟨R, (R0 : 0 < R), steep, top⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop v).and (am.eventually ((4 : ℝ) • Tests.Space.polar H)))).exists
  obtain ⟨κ, κ0, gentle, room⟩ : ∃ κ > (0 : ℝ), κ * v ≤ 1 ∧ Cvx (h - (4 * κ) • Tests.Space.polar H) :=
    ⟨_, inv_pos.2 R0, inv_mul_le_one_of_le₀ steep R0.le, (Cvx.smul (of_nef top.2) (inv_pos.2 R0).le).congr (by match_scalars <;> field_simp)⟩
  obtain ⟨l, l0, work⟩ := Λ.work κ κ0
  obtain ⟨c, ec⟩ : ∃ c, (|a⁻¹ * (L₀ * cost d (k + (2 * d + 3)))| + |a⁻¹ * l|) * C = c := ⟨_, rfl⟩
  obtain ⟨δ, δ0, one, tiny⟩ := ((eventually_le_nhds one_pos).and (eventually_mul_le (1 + c) (half_pos ε0))).exists_gt
  obtain ⟨r, far⟩ := pow_unbounded_of_one_lt ((σ + 1) / δ) one_lt_two
  obtain ⟨F, eF⟩ : ∃ F, 2 ^ r * (2 * E) = F := ⟨_, rfl⟩
  have most : E ≤ F := eF ▸ (Nat.le_mul_of_pos_left _ two_pos).trans (Nat.le_mul_of_pos_left _ (by positivity))
  replace far : 2 * (σ + 1) ≤ δ * F := by grw [← eF, ← show 1 ≤ E from E0]; push_cast; linarith only [(div_lt_iff₀ δ0).1 far]
  refine ⟨κ, κ0, 9 * N ^ 2 + 7 * c + (r + 1) * N + 4 * (N ^ 2 + 1), 4 * F + 2 * N + 2, by positivity,
    ((eventually_all_finset (Finset.Icc E F)).2 fun _ m => work _ (long.trans (Finset.mem_Icc.1 m).1) δ δ0).mono fun i work Y D Ψ β M q g on β0 M0 Ψ0 above twist tested => ?_⟩
  have degree := on.degree
  have mix (p q e f : ℝ) (p0 : 0 ≤ p := by positivity) (q0 : 0 ≤ q := by positivity) (e0 : 0 ≤ e := by positivity) (f0 : 0 ≤ f := by positivity) :=
    (((Λ.nef.2.1 0).smul p0).add ((Λ.k.convex_mid₂ (Λ.nef.2.2.1 i)).smul q0)).add (((Cvx.of (convex_of_dominates (Λ.low i _ (.inl rfl)))).smul e0).add ((Cvx.of (Λ.nef.2.2.2 _ (.inl rfl)).1).smul f0))
  have cΨ : Cvx Ψ := (above.add ((mix 1 1 1 1).smul (x := 4 * F + 2 * N + 2) (by positivity))).congr
  obtain ⟨n, en⟩ : ∃ n, (fun m => β * (m + 1)) = n := ⟨_, rfl⟩
  replace degree (m) : D.h m = h + (M * n m : ℝ) • Ψ := by rw [degree, ← en]; module
  have late (m) : m < n m := en ▸ Nat.le_mul_of_pos_left _ β0
  rw [en] at tested ⊢
  have longer (m) : Cvx (D.h m - h) := (cΨ.smul (x := M * n m) (by positivity)).congr (by rw [degree]; module)
  have dom (m) : Dom (X.self.all.rich H) (k • D.h m) g := twist.mono (nef_of <| ((longer m).smul k0).congr)
  obtain ⟨s, holds⟩ : ∃ s, ∀ F : ℕ, Cvx (Ψ - (4 * F + 2 * N + 2 : ℝ) • Λ.base i) → SlopedWallSystem.Holds F i 0 κ (σ + 1) Λ n D.h s := by
    refine ⟨fun m => Λ.k.up (D.h m - κ • Tests.Space.polar H - (n m : ℝ) • Λ.k.mid (Λ.Ω i)) + κ • u + (n m : ℝ) • Λ.Ω i, fun F above => ?_⟩
    have rest (m) := (above.add (cΨ.smul (sub_nonneg.2 (Nat.one_le_cast.2 M0)))).smul (n m).cast_nonneg
    have n1 (m) : (0 : ℝ) ≤ n m - 1 := sub_nonneg.2 (Nat.one_le_cast.2 (late m).pos)
    have upper (m) := (Λ.k.convex_up₂ (((poly.add room).smul (x := 4⁻¹) (by simp)).add (((rest m).add ((mix (2 * N + 2) (4 * F + 2 * N) (4 * F + 2 * N + 2)
      (4 * F + 2 * N + 2)).smul (n m).cast_nonneg)).smul (x := 2⁻¹) (by simp)))).add (cu.smul κ0.le)
    refine ⟨⟨⟨κ0, by positivity⟩, late, fun m => ((upper m).add ((Λ.k.convex_up₂ (of_nef (D.ample m).nef)).smul (x := 2⁻¹) (by simp))).congr ?_, fun m => ((IsLean.flat
      (D.h m - κ • Tests.Space.polar H - (n m : ℝ) • Λ.k.mid (Λ.Ω i)).1 |>.add (lean.smul κ0.le)).add
      ((Λ.lean i).smul (n m).cast_nonneg)).mono (by simp) (by linarith only [gentle, n1 m]), fun m => ?_, eff.imp fun _ => .imp_right fun l m =>
        degree m ▸ le_add_of_le_of_nonneg l (smul_nonneg (by positivity) Ψ0)⟩, fun m => (upper m).congr ?_, fun m => ((((room.add (of_nef am.nef)).smul (x := 2⁻¹) (by simp)).add ((rest m).add
          ((mix (4 * F + 2 * N + 2) (4 * F + 2 * N + 2) (4 * F + 2) (4 * F + 2 * N)).smul (n m).cast_nonneg))).add ((mix 0 0 0 2).smul (n1 m))).congr ?_⟩
    all_goals simp only [map_add, map_sub, map_smul, degree, SlopedWallSystem.base, Ribs.least, show ∀ a, Λ.k.mid (Λ.k.up a) = a from fun _ => rfl, show Λ.k.mid u = Tests.Space.polar H from Subtype.ext mid]; module
  refine ⟨dom, s, ⟨holds E (above.add ((mix 4 4 4 4).smul (sub_nonneg.2 (Nat.cast_le.2 most)))).congr, holds⟩, fun x small _ f cell _ O T wheel => ?_⟩
  have b := holds F above; have twice : |2 * x| * a ≤ 1 := by rw [abs_mul, abs_two]; linarith only [small, show 0 ≤ |x| * N by positivity]
  have once : |x| * a ≤ 1 := by nlinarith only [small, abs_nonneg x, a0, N1]
  let line := b.line (E₀ := E) (o := o) (k := Rays.delay d) (y := k + (2 * d + 3)) wide (work F (by simpa)) (fun m j _ am l => round j am ((l.add (isConvex_val (longer m))).congr fun _ => sub_add_sub_cancel ..))
    ⟨most, by positivity, add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl⟩ ⟨L0, l0⟩ ⟨N0, E0.trans_le most⟩ ⟨far, one⟩
  obtain ⟨rig, deep⟩ := line.rig₀ (g := fun m => g - (2 * d + 3) • D.h m) fun m =>
    ((dom m).add (Dom.refl (nsmul_mem (nef_of (of_nef (D.ample m).nef)) (2 * d + 3))).neg).congr (by module) (by module)
  have : Fact (X.line.IsBig line.H'.1) := ⟨Λ.k.big⟩
  obtain ⟨μ, eqs, meter⟩ := metered (x := x) (Φ := Ψ) line (c := c) (by simp only [← ec, abs_mul x, abs_mul a⁻¹]; grw [show |x| ≤ a⁻¹ from one_div a ▸ (le_div_iff₀ a0).2 once, ← le_abs_self a⁻¹])
    rig deep (by positivity) small ⟨δ0.le, one⟩ tiny (fun _ => le_rfl) tested rfl (fun u m => (Λ.low i u m).mono (show Cvx (Ψ - Λ.D i) from
      (above.add (mix (4 * F + 2 * N + 2) (4 * F + 2 * N + 2) (4 * F + 2 * N + 1) (4 * F + 2 * N + 2))).congr)) line.linePolarisation (fun _ => rfl) O wheel
  obtain ⟨γ, γ0, eγ⟩ : ∃ γ > 0, 4 * N ^ 2 * γ = ε := ⟨ε / (4 * N ^ 2), by positivity, by field_simp⟩
  have fine : 2 * (σ + 1) ≤ γ * E ∧ γ ≤ 1 := ⟨le_of_mul_le_mul_left (a := 4 * (N : ℝ) ^ 2) (by rw [← eγ] at slight; linarith only [slight]) (by positivity),
    ε1.trans' (eγ ▸ le_mul_of_one_le_left γ0.le (by nlinarith only [N1]))⟩
  obtain ⟨ρ, bottom⟩ := reads (b.less most) E0 fine D.𝒰 T
  have size (e : ℤˣ) (x : ℝ) : |(e : ℤ) * x| = |x| := by rw [abs_mul, abs_unit_intCast, one_mul]
  have norm (e : ℤˣ) := (b.less most).deep (work E (by simpa)) tested.late ((size e x).symm ▸ once) (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg _))
    (b.dom_twist b.half o k0 dom le_rfl)
  have near (e) := chain b.1 (fun E' m => ⟨work E' m, b.dom_twist b.half o k0 dom (Finset.mem_Icc.1 m).1⟩) ⟨E0, by rwa [mul_left_comm, size], tested.late,
    le_add_of_le_of_nonneg (by linarith only [(Rays.lag d).cast_nonneg (α := ℝ)]) (Nat.cast_nonneg _)⟩ r ⟨le_rfl, eF⟩ (ε := N * γ)
    ⟨fine.1.trans (by gcongr; exact le_mul_of_one_le_left γ0.le N1), ε1.trans' (eγ ▸ mul_le_mul_of_nonneg_right (by nlinarith only [N1]) γ0.le)⟩ (bottom.reads (norm e))
    (.mono ⟨fun _ => (meter e).1, meter_congr (meter e).2.1 (fun m => congrArg (((e : ℤ) * x) • ·)
      (SlopedWallSystem.test_twist (Λ := Λ) (E := F) (n := n) (fun m => (o * (E * n m) : ℝ) • Λ.k.tips) (fun m => Λ.k.up (g - (2 * d + 3) • D.h m)) m).symm) rfl⟩ later)
  rw [show 2 * N * (N * γ) = 2 * N ^ 2 * γ by ring] at near
  obtain ⟨ν, eq, -⟩ := μ.exists_change N0 _ (fun m => eqs ▸ ⟨_, ⟨_, .inr rfl, rfl⟩, rfl⟩) ⟨⟨by positivity, by linarith only [eγ, ε1]⟩, by linarith only [eγ]⟩
    (fun e => List.forall_mem_cons.2 ⟨(bottom.reads (norm e)).1 _, List.forall_mem_singleton.2 (meter e).1⟩) near fun M Γ η m pos uniform cover => by
      simpa only [UnitsInt.univ, Finset.sum_pair (show (1 : ℤˣ) ≠ -1 by decide), abs_one, one_add_one_eq_two, one_mul, Pi.zero_apply, sub_zero, Pi.neg_apply, sub_neg_eq_add] using
        bottom.linear (fun _ => 1) norm (fun _ _ _ _ => by simp [-LinearMap.coe_comp]) pos uniform cover
  exact ⟨ρ, by rwa [← eγ, mul_div_cancel_left₀ _ (by positivity)], ν, eq⟩

end FormsAsCovers.Summit.Prime.Strong
