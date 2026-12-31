import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Lifts.ExtensionBracket
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Lifts.FixedGridHypotheses

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Rays

open Prime.Inner Inner.Folding Inner.Folding.Term
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Ground.Cell (limit)
open Generic (gap koszul Casts IsNear reach)
open Transport.Frame (rowModuleFunctor gauge_eq)
open RamanujanBound (elen)
open scoped ENNReal

local notation "Cvx" => Grand.Limit.IsConvex

variable {B : Ground} {P ν : Type} [Limit.Divisors P] {d N K W m : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ν] [DecidableEq ν]
  {𝔸 : ν → Window 𝕐 H d} {R Q : Inner 𝕐 H A} {h : B.SplitsAt tripleUltrafilter} {g : ν → Deg H} {F : Q.Folding fun l : Finset (Fin (d + 1)) × ν => g l.2 + #l.1 • (𝔸 l.2).h} {p : Q.Poles h}
  {f : 𝕐.C →ₒ B.E} {Θ : Ray 𝕐 H N} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {c : B.Cell tripleUltrafilter} {X Y Z X₁ Y₁ : c.Sub} {a : Deg H} {C l L ε : ℝ}
  (S : F.Term p R f Θ W) (O : CellChoice f c) {U : ∀ m, Generic.Part (Q.module h c m)} {N' : ℕ} [NeZero N'] {Θ' : Ray 𝕐 H N'} {k n : ℕ} {η δ ℓ : ℝ}

theorem along : (S : F.Term p R f Θ W) → IsAlong R p f Θ := fun S => ⟨S.ready, S.poles.1, S.poles.2.1⟩

theorem koszul_part (𝔹 : RamanujanBound.Axes (𝕐.all.deg H) d) (nef : Cvx 𝔹.h.1) (cv : Cvx (a - 𝔹.h).1) :
    koszul 𝔹 ((part S O ⊤ m).mod (part S O U m)) a = koszul 𝔹 ((⊤ : Generic.Part _).mod (U m)) (a + S.o) :=
  Weak.Cone.koszul_eq (π := (· + S.o)) (fun _ _ => add_right_comm ..) ((zero_add S.o).symm ▸ S.cv) (moved S O U ⊤ m).gap (moved S O U ⊤ m).rank 𝔹 nef cv

theorem flawed_part (T : IsAlong R p f Θ') (l : ∀ᶠ m in Θ'.D.𝒰, ∀ j ∈ Icc 1 N', koszul Θ'.𝔹 ((⊤ : Generic.Part _).mod (U m)) (j • Θ'.𝔹.h + S.o) ≤ .ofReal η) :
    (T.weak S O).KoszulHomologyLE (part S O ⊤) (part S O U) η := l.mono fun _ l j i => (koszul_part S O Θ'.𝔹 (Weak.isConvex_of_ample Θ'.ample.1)
  (Products.Rough.convex_of (nef Θ' (j - 1)) (by rw [sub_nsmul _ (mem_Icc.1 i).1]; module))).trans_le (l j i)

set_option maxHeartbeats 1600000 in
theorem known_part {e V : Deg H} (killed : IsKilled S O m V) (ce : Cvx e.1) (pos : 0 ≤ δ) (dom : Cvx (Θ.D.h m + V).1)
    (l : IsMapped ((⊤ : Generic.Part _).mod (U m)) k n K (Θ.D.h m) e S.o η δ ℓ) : letI M := (part S O ⊤ m).mod (part S O U m); letI u := (k + (2 * d + 3)) • e
    IsKnown (Inner.bed O h (S.ready.twist S.cv).sound m) (part S O ⊤ m) (part S O U m) V (stops (routes d k (Θ.D.h m) e) n) η ∧
      (∀ q ∈ routes d k (Θ.D.h m) e, Runs (𝕋 := O.𝕋 m) M n η ℓ q) ∧
      ∃ z : Subring.center (𝕐.all.Alg H), z.1 ∈ 𝕐.all.deg H u ∧ ∀ j ∈ Set.Icc 1 K, Generic.error (M.act (j • Θ.D.h m) (j • Θ.D.h m + u) z) ≤ 3 * δ := by
  have same := moved S O U ⊤ m
  have ch : Cvx (Θ.D.h m).1 := (Θ.D.ample m).nef
  have cg := Products.Rough.convex_add ch ce rfl
  obtain ⟨ι, of, val⟩ := O.exists_of (h := h) (S.ready.twist S.cv).sound m
  obtain ⟨t, t0, last, clear⟩ := l.clear
  have ct := Robustness.Values.convex_nsmul cg t
  refine ⟨⟨⟨ι, of, fun a am => have q := Weak.isConvex_of_ample am; val a q ▸ odd_part (Z := ⊤) (U := ⊤) S O extends_top q⟩,
    fun a q => by rw [Generic.elen_eq_top_bot, gauge_eq]; exact Weak.Cone.ne_top _ q _ _, killed,
    _, Robustness.Values.ample_nsmul ((Θ.D.ample m).add (show e ∈ (𝕐.all.rich H).nef from ce)) t0,
    Products.Rough.convex_add (Robustness.Values.convex_nsmul cg (t - 1)) (Products.Rough.convex_add dom ce rfl) (by rw [sub_nsmul _ t0]; module),
    same.clear ct (Robustness.Values.convex_nsmul ct _) last, fun b mem => ?_⟩, fun q mem => (l.runs q mem).imp fun 𝔹 ⟨deg, l⟩ => ⟨deg, fun j i => ?_⟩, l.loss.imp fun z ⟨mem, l⟩ => ⟨mem, fun j i => ?_⟩⟩
  · obtain ⟨x, y, z⟩ := clear b mem
    exact ⟨⟨add_sub_cancel (Θ.D.h m) b ▸ (Weak.ample H).add (Θ.D.ample m) x, Products.Rough.convex_add x dom (by module)⟩, y, same.clear (Products.Rough.convex_add x ch (by module)) ct z⟩
  · obtain ⟨x, y⟩ : Cvx q.1.1 ∧ Cvx q.2.1 := (isAmple_and_nef_of_mem_routes (Θ.D.ample m) ce mem).imp_left (·.nef)
    rw [koszul_part S O 𝔹 (deg ▸ x) (Products.Rough.convex_add (Robustness.Values.convex_nsmul x (j - 1)) y (by rw [deg, sub_nsmul _ i.1]; module)),
      same.length_mod_obj_twist (Products.Rough.convex_add (Robustness.Values.convex_nsmul x j) y rfl)]
    exact l j i
  have x := Robustness.Values.convex_nsmul ch j; have y := Products.Rough.convex_add x (Robustness.Values.convex_nsmul ce (k + (2 * d + 3))) rfl
  have := same.socle (s := fun _ : Unit => z.1) x y fun _ => by rwa [add_sub_cancel_left]
  rw [iInf_const, iInf_const] at this
  exact error_le _ ((same.length_mod_obj_twist x).trans_ne (same.finite x)) pos (this.trans_le (l j i).1) (by rw [same.length_mod_obj_twist x, same.length_mod_obj_twist y]; exact (l j i).2)

set_option maxHeartbeats 1600000 in
theorem round_part (T : IsAlong R p f Θ') (ρ : (S.weak O).FiniteModuleReading K) (ρ' : (T.weak S O).FiniteModuleReading K) {τ τ' : Robustness.Values.Ground (fun _ => H) O.𝕋 → ℝ} {x η'}
    {e V : ℕ → Deg H} (killed : ∀ᶠ m in Θ.D.𝒰, IsKilled S O m (V m)) (eq : Θ.D.h + e = Θ'.D.h) (ce : ∀ m, Cvx (e m).1)
    (agree : Agrees (𝕋 := O.𝕋) Θ.D.𝒰 n k Θ.D.h e V x ε τ τ')
    (rank : Robustness.Ranks.IsRank Θ.D.𝒰 (L := fun m => Robustness.Values.stage (O.𝕋 m) (Θ.D.ample m) (bare 𝕐 H)) K τ)
    (rank' : Robustness.Ranks.IsRank Θ.D.𝒰 (L := fun m => Robustness.Values.stage (O.𝕋 m) (Θ'.D.ample m) (bare 𝕐 H)) K τ') (le : K ≤ n ∧ K ≤ W)
    (pos : 0 < η) (same : N' * η' = N * η) (ℓ0 : 0 ≤ ℓ) (x0 : 0 ≤ x) (δ0 : 0 ≤ δ) (z : S.tuple.IsTrue c Z) (top : S.tuple.IsTrue c ⊤) (ext : ∀ m, Lift.Extends F p (Z m) (U m))
    (l : ∀ᶠ m in Θ.D.𝒰, letI M := (⊤ : Generic.Part _).mod (U m); IsMapped M k (n + (d + 2)) K (Θ.D.h m) (e m) S.o (N * η) δ ℓ ∧
      Transport.AreSmall 𝕐 {(V m).1} ((n : ℝ)⁻¹ • Θ.D.h m) ∧
      (∀ j ∈ Icc 1 N, koszul Θ.𝔹 M (j • Θ.𝔹.h + S.o) ≤ .ofReal η) ∧ ∀ j ∈ Icc 1 N', koszul Θ'.𝔹 M (j • Θ'.𝔹.h + S.o) ≤ .ofReal η') :
    |x * τ (ρ.mod (S.sub O ⊤) (S.sub O Z)) - τ' (ρ'.mod (part S O ⊤) (part S O U))| ≤
      2 * K ^ 2 * (x * (3 * δ) + (x + 1) * (2 * (d + 4) * (N * η))) + n * (subquotientRuleConstant d * (N * η) + ε * (ℓ + subquotientRuleConstant d * (N * η))) := by
  have filter := Θ'.on.filter.trans Θ.on.filter.symm
  have η0 : 0 < N * η := mul_pos (Nat.cast_pos.2 (NeZero.pos N)) pos
  have u := steady_part S O (along S) ext; have t := steady_part (Z := ⊤) (U := ⊤) S O (along S) fun _ => extends_top
  rw [eq_of_meets (σ := τ) S O (isRank_scale O rank) ρ (S.steady O Z) (S.steady O ⊤) u t (.of_forall fun m j i => by
    replace i := Icc_subset_Icc_right le.2 i
    unfold Meets; rw [row_eq S O z (ext m) i, row_eq (U := ⊤) S O top extends_top i]; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩)]
  obtain ⟨_, -, short⟩ := ρ.rounds u t pos (flawed_part S O (along S) (l.mono fun _ l => l.2.2.1))
  obtain ⟨_, -, long⟩ := ρ'.rounds (steady_part S O T ext) (steady_part (Z := ⊤) (U := ⊤) S O T fun _ => extends_top) (pos_of_mul_pos_right (same ▸ η0) N'.cast_nonneg)
    (flawed_part S O T (filter ▸ l.mono fun _ l => l.2.2.2))
  have known := (l.and killed).mono fun m k => have l := k.1; And.intro l.2.1 (known_part S O k.2 (ce m) δ0 (one_smul ℝ (Θ.D.h m) ▸ (l.2.1.dom rfl).of_le (Θ.D.ample m).nef n.cast_inv_le_one).1 l.1)
  have am m := (Θ.D.ample m).add (show e m ∈ (𝕐.all.rich H).nef from ce m)
  have key (g : ℕ → Deg H) (ag : ∀ m, Transport.IsAmple (𝕐.all.rich H) (g m)) (eq : Θ.D.h + e = g)
      (k : Robustness.Ranks.IsRank Θ.D.𝒰 (L := fun m => Robustness.Values.stage (O.𝕋 m) (ag m) (bare 𝕐 H)) K τ') :
      Robustness.Ranks.IsRank Θ.D.𝒰 (L := fun m => Robustness.Values.stage (O.𝕋 m) (am m) (bare 𝕐 H)) K τ' := by subst eq; exact k
  exact agree.round (κ := Θ.D.κ) (κ' := Θ'.D.κ) (X := part S O U) (Y := part S O ⊤) (Γ := Inner.bed O h (S.ready.twist S.cv).sound) rank (key _ _ eq rank') ⟨le.1, le_rfl⟩ η0 ℓ0 x0 (by positivity)
    (by rw [eq, ← filter]; exact (T.ready.twist S.cv).uniform O n)
    (known.mono fun m k => ⟨k.2.1, k.2.2.1, ce m, k.1.more (Θ.D.ample m).nef (by rw [add_sub_cancel_left]; exact ce m) (by positivity) le_rfl⟩) (known.mono fun _ k => k.2.2.2)
    (short.mono fun _ => And.left) ((long.filter_mono (congrArg Ultrafilter.toFilter filter).ge).mono fun m k => by rw [← Pi.add_apply, eq, ← same]; exact k.1)

end FormsAsCovers.Summit.Prime.Rays
