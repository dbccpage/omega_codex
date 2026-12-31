import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Edge.Brackets
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Edge.LineRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Edge.LongRayRank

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

open Transport (IsAmple Dom)

section
variable {P : Type} [Grand.Limit.Divisors P] {d n N k : ℕ} [NeZero d] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {𝒰 : Ultrafilter ℕ} {𝕋 : ℕ → Summit.Near.EvenSiteBaseChange 𝕐} {h e V : ℕ → Deg H}
  {τ τ' : Robustness.Values.Ground (fun _ => H) 𝕋 → ℝ} {ε η : ℝ} (le : n ∈ Set.Icc 1 N)
include le

theorem covers_less {𝕋 : Summit.Near.EvenSiteBaseChange 𝕐} {Γ : Robustness.Values.Bed H 𝕋} {D h M} (k : Robustness.Values.Covers Γ D h N η M) (cv : Nef h) : Robustness.Values.Covers Γ D h n η M :=
  ⟨k.onto.imp fun _ => .imp fun _ => .imp fun _ => .imp_right fun l j i => l j ⟨i.1, i.2.trans le.2⟩,
    k.flaw.imp fun _ => .imp_right fun l j i => l j ⟨i.1, i.2.trans le.2⟩, Robustness.Values.small_of_le k.small cv (inv_anti₀ (mod_cast le.1) (mod_cast le.2)),
    fun _ m j i => k.kills m j ⟨i.1, i.2.trans le.2⟩⟩

theorem uniform_less {Γ} (k : Robustness.Values.IsUniform (𝕋 := 𝕋) 𝒰 h N Γ) : Robustness.Values.IsUniform 𝒰 h n Γ :=
  k.imp fun _ l ω p => (l ω p).mono fun _ l => l.mono fun _ l x i => l x ⟨i.1, i.2.trans (mod_cast le.2)⟩

theorem agrees_more (l : Agrees (𝕋 := 𝕋) 𝒰 n k h e V 1 ε τ τ') (ε0 : 0 ≤ ε) : Agrees (𝕋 := 𝕋) 𝒰 N k h e V 1 ε τ τ' := fun M Γ η m pos u wide => by
  have := (add_pos_of_nonneg_of_pos (RamanujanBound.len_nonneg _) pos).trans_le (wide.exists.choose_spec.1.len_le 1 ⟨le_rfl, le.1.trans le.2⟩ (.inl rfl))
  exact (l pos (uniform_less le u) (wide.mono fun _ ⟨w, c⟩ => ⟨{ w with rows := fun q i => (w.rows q i).imp fun _ => .imp_right fun l j i => l j ⟨i.1, i.2.trans le.2⟩ },
    covers_less le c (Nef.add w.ample.nef w.cv)⟩)).trans (by grw [le.2])

theorem small_more {D} (l : IsSmall (𝕋 := 𝕋) 𝒰 n h D ε τ) (ε0 : 0 ≤ ε) (cv : ∀ m, Nef (h m)) : IsSmall (𝕋 := 𝕋) 𝒰 N h D ε τ := fun M Γ η m pos u rows => by
  have := (add_pos_of_nonneg_of_pos (RamanujanBound.len_nonneg _) pos).trans_le (rows.exists.choose_spec.2 1 ⟨le_rfl, le.1.trans le.2⟩)
  exact (l pos (uniform_less le u) (rows.mono fun i k => ⟨covers_less le k.1 (cv i), fun j i => k.2 j ⟨i.1, i.2.trans le.2⟩⟩)).trans (by grw [le.2])

end

set_option maxHeartbeats 3200000 in
theorem exists_gauged (d : ℕ) [NeZero d] : ∀ᶠ J : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ (k a : ℝ) (l : ℝ → ℝ), ∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ L₀ > (0 : ℝ), ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∃ L,
    ∀ {P : Type} [Grand.Limit.Divisors P] {X : Model P d} {H} [Fact (X.IsBig H.1)] {z W U : Deg H} {t Ω 𝓦 o σ S} (Λ : SlopedWallSystem (X := X) N z W t Ω U 𝓦 (twistStepBound d o k) a σ S) {E D},
    (lag d + (2 * d + 3) : ℕ) ≤ k → S ≤ E ∧ 8 * N ^ 2 * (σ + 2) ≤ ε * E → Λ.Rounds U (twistStepBound d o k) S D l → ∃ F ≥ E, ∀ κ > 0, ∀ᶠ i in atTop,
    ∀ {B : Ground} {ν : Type} {M w : ℕ} [NeZero M] {𝕐 : X.Over} {A : B.Tame tripleUltrafilter} [Fintype ν] [DecidableEq ν] {𝔸 : ν → Window 𝕐 H d} {R Q : Inner 𝕐 H A} {h} {first : ν → Deg H}
      {G : Q.Folding fun l : Finset (Fin (d + 1)) × ν => first l.2 + #l.1 • (𝔸 l.2).h} {p : Q.Poles h} {f} {Θ Θ' : Ray 𝕐 H M} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]
      {c : B.Cell tripleUltrafilter} (term : G.Term p R f Θ w) (O : CellChoice f c) {n s g q q' τ L₁} {x : ℝ} {u e : Deg H} {r : ℕ} {T : ∀ m, Robustness.Link.ShiftRepresentation (O.𝕋 m).base.flat}, (∀ m, StrongRankDescent.Wheel (T m)) →
      0 ≤ e.1 ∧ Grand.Limit.IsConvex (e.1 - ((lag d + 2) * y) • D) → 0 < L₁ → (∀ m, IsRound X.self z W t (Θ.D.h m) L₁) → (∀ m, IsRound X.self z W t (Θ'.D.h m) L₀) →
      (∀ E' ∈ [E, F], SlopedWallSystem.Holds E' i 0 κ (σ + 1) Λ n Θ.D.h s) → (Θ'.D.h = Θ.D.h + fun _ => e) → Nef (Θ.Φ - Λ.D i) ∧ Nef (Θ'.Φ - Λ.D i) → (∀ m, Dom (X.self.all.rich H) (k • Θ.D.h m) g) →
      IsTestCompatible Θ.D z W g t Ω n q → IsTestCompatible Θ'.D z W (g + (lag d + (2 * d + 3)) • e) t Ω n q' → |x| * (2 * (a + N)) ≤ 1 → u.1 ∈ 𝓦 ∧ 2 * (a + N) ≤ r →
      SlopedWallSystem.Reads E i J Λ n Θ.D.h s Θ.D.𝒰 T ((((-1 : ℤˣ) : ℤ) * x) • Λ.test E n (Λ.twist E n o g Θ.D.h)) τ →
        Nonempty (Gauged term O Θ' N (N + 2 * d + 2) (lag d) (18 * N ^ 2 + 1) (x * q' / (3 * N)) L ε u (r • u) τ) := by
  filter_upwards [exists_long d] with J long
  filter_upwards [long, blind_eventually_boundary_independent d J, (eventually_ge_atTop (Generic.reach d)).and (eventually_ge_atTop (Generic.reach (d + 1))), eventually_gt_atTop (2 * d + 2)] with N long blind wide many
  refine fun k a l y unit L₀ L0 ε ⟨ε0, ε1⟩ => (long k a l y unit L₀ L0 ε ⟨ε0, ε1⟩).imp fun L long P _ X H _ z W U t Ω 𝓦 o σ S Λ E D steps circle round => ?_
  obtain ⟨⟨F, most, long⟩, a0, σ0, S0⟩ := And.intro (long Λ steps circle round) Λ.pos
  refine ⟨F, most, fun κ κ0 => ?_⟩
  obtain ⟨l, l0, work⟩ := Λ.work κ κ0
  filter_upwards [long κ κ0, work E circle.1 _ (half_pos ε0)] with i long work
  intro B ν M w _ 𝕐 A _ _ 𝔸 R Q h first G p f Θ Θ' _ _ c term O n s g q q' τ L₁ x u e r T wheel more L1 rounds rounds' holds degree above dom tested obj597 small border reads
  have b := holds E (.head _); have N0 := many.pos; have N1 : (1 : ℝ) ≤ N := mod_cast N0; have k0 := (Nat.cast_nonneg _).trans steps
  have le : N ∈ Set.Icc 1 (N + 2 * d + 2) := ⟨N0, by omega⟩
  obtain ⟨μ, meter⟩ := long more rounds' (holds F (by simp)) degree above.2 dom obj597 x small O wheel
  obtain ⟨⟨rank, agree⟩, cu, u0⟩ := And.intro (meter (-1)) (Λ.nef.2.2.2 _ (.inr border.1))
  rw [Θ'.on.filter.trans Θ.on.filter.symm] at rank agree
  rw [show (fun m => Λ.k.mid (n m • (Λ.w i).K)) = (n · • (Λ.w i).K₀) from funext fun m => Subtype.ext (congrArg (n m • ·) (Λ.w i).mid.symm)] at agree
  let line := b.line (E₀ := E) (o := o) (k := delay d) (y := k + (2 * d + 3)) wide work rounds ⟨le_rfl, by positivity, add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl⟩ ⟨L1, l0⟩
    ⟨N0, S0.trans_le circle.1⟩ ⟨by nlinarith only [circle.2, σ0, one_le_pow₀ (n := 2) N1], by linarith only [ε1]⟩
  have : Fact (X.line.IsBig line.H'.1) := ⟨Λ.k.big⟩
  have rigged : IsAdmissibleRayTwist X Θ.D.h (k + (2 * d + 3)) 0 fun m => g - (2 * d + 3) • Θ.D.h m := fun m => ⟨⟨.zero, le_rfl⟩,
    ((dom m).add (.of_abs (x := -(2 * d + 3)) (Θ.D.ample m).nef ((abs_neg _).trans_le (abs_of_pos (by positivity)).le))).congr (by rw [Pi.zero_apply]; module) (by module)⟩
  obtain ⟨τ', one, two⟩ := blind line (𝒰 := Θ.D.𝒰) (𝕋 := O.𝕋) (T := T) (x := ((-1 : ℤˣ) : ℤ) * x) (ε := ε) (ρ := τ) (u := u) (e := r • u) tested.late ⟨by positivity, by simpa using small⟩
    ⟨by positivity, by linarith only [ε1]⟩ (by rw [abs_mul, abs_unit_intCast]; nlinarith only [ε0, show |x| ≤ 1 by nlinarith only [small, abs_nonneg x, a0, N1]])
    (le_add_of_le_of_nonneg (steps.trans' (Nat.cast_le.2 le_self_add)) (by positivity)) rigged
    (Eq.subst (motive := fun y => IsMeter _ _ _ _ _ _ _ (_ • y) τ) (funext (SlopedWallSystem.test_twist _ fun m => Λ.k.up (g - (2 * d + 3) • Θ.D.h m))).symm reads.2) border.1 ⟨Nef.times cu r, nsmul_nonneg u0 r⟩
    ((cu.const_mul (sub_nonneg.2 border.2)).congr fun _ => by simp [sub_mul])
  refine ⟨μ, (n · • (Λ.w i).K₀), .of_forall fun m => ⟨fun y p q => ?_, forall_eq.2 ⟨(line.areSmall (Y := 𝕐) ((line.rig rigged).1.fits m).low _ (line.smul_mem_equations (i := m))).1, _, rfl, ?_⟩⟩,
    (reads.1 _).mono le.2, rank.mono le.2, ⟨τ', agrees_more le one ε0.le, small_more le two ε0.le fun m => Nef.add (Θ.D.ample m).nef (.times cu r)⟩, ?_⟩
  · exact line.kills (i := m) (u := Θ.D.h m) (y := Θ.form) (by simpa only [add_zero] using ((line.rig rigged).1.fits m).low)
      ((term.weak O).weak m) tested.fading (by dsimp only; rw [tested.kind]; rfl) (tested.large m)
      (fun v mem => (Λ.low i v mem).mono above.1) line.smul_mem_equations ⟨p, q⟩
  · have gap : (0 : ℝ) ≤ N - (2 * d + 2) := sub_nonneg.2 (mod_cast many.le)
    have := dominates_of (E := (((N + 2 * d + 2 : ℕ) : ℝ)⁻¹ • Θ.D.h m).1) (Λ.low i _ (.inr (.inl rfl))) (n m).cast_nonneg (show Nef (((N + 2 * d + 2 : ℕ) : ℝ)⁻¹ • Θ.D.h m - (n m : ℝ) • Λ.D i) from
      (((Nef.add (b.lower m) (((Nef.smul (a := Tests.Space.polar H) H.2 κ).add (Λ.nef.2.2.2 _ (.inl rfl)).1).times 2)).add
        (Nef.smul (convex_of_dominates (Λ.low i _ (.inl rfl))) ((N - (2 * d + 2)) * n m))).smul ((N + 2 * d + 2 : ℕ) : ℝ)⁻¹).of (by match_scalars <;> field_simp <;> ring))
    rw [← Nat.cast_smul_eq_nsmul ℝ]; exact ⟨this.1, this.2⟩
  rw [sub_eq_of_eq_add' degree]; exact agrees_more le (agree τ reads) ε0.le

end FormsAsCovers.Summit.Prime.Rays.Edge
