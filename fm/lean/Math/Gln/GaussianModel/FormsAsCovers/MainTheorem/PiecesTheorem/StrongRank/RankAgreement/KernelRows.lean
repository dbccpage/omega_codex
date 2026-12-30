import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.GenericKernel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Cells.TupleTest

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Inner.Folding.Term
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone
open Generic (gap koszul)
local notation "Cvx" => Grand.Limit.IsConvex
variable {P K₁ ν : Type} [OpField K₁] [Limit.Divisors P] {d N W K : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {B : Ground} {A : B.Tame tripleUltrafilter}
  [Fintype ν] [DecidableEq ν] {𝔸 : ν → Window 𝕐 H d} {R Q : Inner 𝕐 H A} {h : B.SplitsAt tripleUltrafilter} {g : ν → Deg H}
  {F : Q.Folding fun l : Finset (Fin (d + 1)) × ν => g l.2 + #l.1 • (𝔸 l.2).h} {p : Q.Poles h} {f : 𝕐.C →ₒ B.E} {Θ : Ray 𝕐 H N} [Algebra ℚ (Op A.L)]
  [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] (S : F.Term p R f Θ W) {c : B.Cell tripleUltrafilter} (O : CellChoice f c) {T : Set Site} {Λ : SheafLayout (B.rows ∪ T) ∅ (R.twist S.cv)}
  {φ : K₁ →+* Op A.L} {M : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} K₁ᵐᵒᵖ)} (base : Strong.Base ((R.twist S.cv).acts h Λ.J) M (A.ι.toRingHom.comp φ)) {z : Op A.L} {X Y : Generic.Part M}

theorem mem_base (R : Inner 𝕐 H A) (h J) {a : Deg H} (q : Cvx a.1) {X : Generic.Part (R.nearCone J).module} (T : Matrix Unit (Fin (R.n a)) (Op A.L))
    (row : ∀ v, v ∈ X.row a ↔ T *ᵥ (R.nearCone J).val q v = 0) (v) : v ∈ ((R.base h J).up (R.farChart h J) X).row a ↔ T.map A.ι *ᵥ (R.farChart h J).ι q v = 0 :=
  mem_coneBase (C := R.nearCone J) (e := A.ι.toRingHom) (R.farChart h J) (fun p q m => (R.gives h J p q m).symm) q row v

theorem isSub_all (h : B.SplitsAt tripleUltrafilter) (c : B.Cell tripleUltrafilter) : c.IsSub ∅ (⊤ : c.Sub) :=
  (funext (Tuple.space_top h c) : c.space 0 = ⊤) ▸ c.isSub_space Set.countable_empty (.of_fixed smul_zero)

set_option maxHeartbeats 800000 in
def whole : Fibre (K := fun m => (O.𝕋 m).base.C) (A.ι.toRingHom.comp φ).range ((R.twist S.cv).acts h Λ.J) Θ.D.𝒰 (S.weak O).V 1 :=
  ⟨fun m => Λ.rep (m := m) h .bot (isSub_all h c) bot_le (O.φ m), (Acts.Gives.chart <| S.gives O Λ .bot (isSub_all h c) bot_le ·),
    (Acts.Gives.full <| S.gives O Λ .bot (isSub_all h c) bot_le ·), base.acts, fun M ⟨U, V, X, e⟩ => by
    let i := Subring.inclusion (show (A.ι.toRingHom.comp φ).range ≤ A.ι.toRingHom.range from fun _ ⟨x, e⟩ => ⟨φ x, e⟩)
    rw [ENNReal.coe_one, one_mul, Λ.rank_generic, show Mx.rk (M.map (moved h Λ.first · |>.1)) = _ from
      Weak.Action.rk_map (moveHom Λ.first : UltraPower B.E tripleUltrafilter →+* _) (M.map h.ring.subtype)]
    exact ((ENNReal.tendsto_ofReal (tendsto_tame (A := A) Λ.toLayout c ⟨U.map i, V.map i, X.map i, e⟩)).mono_left (congrArg Ultrafilter.toFilter Θ.on.filter).le).congr
      fun m => ((Λ.rank_rep (m := m) (a := 1) (c' := c) h .bot (isSub_all h c) bot_le (O.φ m) (by simp) M).trans (congrArg _ (one_mul _))).symm⟩

abbrev plain (X : Generic.Part M) : (S.weak O).Parts := (S.whole O base).parts h.matrices ((R.twist S.cv).farChart h Λ.J) (base.up ((R.twist S.cv).farChart h Λ.J) X)

variable (z X) in
def Shows : Prop := S.tuple.IsKernel T z ∧ ∀ n ∈ Icc 1 W, ∃ G, S.IsRow (a := n • Θ.𝔹.h) Λ z G ∧
  (base.up ((R.twist S.cv).farChart h Λ.J) X).row (n • Θ.𝔹.h) = (S.raised Λ G).row (n • Θ.𝔹.h)

variable {S base}

theorem shows_top (k : S.tuple.IsKernel T 0) (all : ∀ (n : ℕ) v, v ∈ (base.up ((R.twist S.cv).farChart h Λ.J) ⊤).row (n • Θ.𝔹.h)) : S.Shows base 0 ⊤ := ⟨k, fun n i =>
  let ⟨x, y, a, b, c, d, e, _, f⟩ := isRow Λ k i
  ⟨⊤, ⟨x, y, a, b, c, d, e, fun _ _ => iff_of_true trivial (by simp), f⟩, Submodule.ext fun v => iff_of_true (all n v)
    ((mem_base (X := ⊤) (R.twist S.cv) h Λ.J (nef Θ n) 0 (fun _ => iff_of_true trivial (by simp)) v).2 (by simp))⟩⟩

variable (y : S.Shows base z Y) (x : S.Shows base 1 X)
include y x

set_option maxHeartbeats 800000 in
theorem Shows.matches {n} (i : n ∈ Icc 1 W) (m) : Matches (𝕐 := 𝕐) (S.plain O base Y m) (S.plain O base X m) (S.sub O (c.space (A.ι z)) m) (S.sub O ⊥ m) (n • Θ.𝔹.h) := by
  let J := (R.twist S.cv).farChart h Λ.J
  have same {X G} (e : (base.up J X).row (n • Θ.𝔹.h) = (S.raised Λ G).row (n • Θ.𝔹.h)) :
      (S.plain O base X m).row (n • Θ.𝔹.h) = (S.fibre O Λ .bot (isSub_all h c) bot_le G m).row (n • Θ.𝔹.h) :=
    (J.row_special _ _ _ (nef Θ n)).trans (.trans (congrArg (fun U => (((S.whole O base).ρ m).fixed (h.matrices (.map (J.ι (nef Θ n)) U)).choose).comap
      (((S.whole O base).I m).ι (nef Θ n))) e) (J.row_special _ _ _ (nef Θ n)).symm)
  obtain ⟨⟨_, a, e⟩, _, b, e'⟩ := And.intro (y.2 n i) (x.2 n i)
  have := a.matches (m := m) (c' := c) O .bot (isSub_all h c) bot_le b y.1 x.1 (by simp) (nef Θ n) (by simp)
  simp only [space_one h, bot_sup_eq, inf_top_eq] at this
  unfold Matches at this ⊢; rwa [same e, same e']

include O in
set_option maxHeartbeats 800000 in
theorem Shows.koszul_le_of_irr_ker_lt {η t} (lt : S.tuple.irr z.ker < η) (one : 1 ≤ t) (le : t + (d + 1) ≤ W) : koszul Θ.𝔹 (Y.mod X) (t • Θ.𝔹.h) ≤ .ofReal ((d + 2) * η) :=
  base.koszul_le (J := (R.twist S.cv).farChart h Λ.J) h.matrices (Acts.Gives.full _) (S.whole O base) (Weak.isConvex_of_ample Θ.ample.1) one <|
    (flawed (O := O) .bot (y.1.cellKoszulLength_bot_eq_irr_ker h c).1 bot_le ((y.1.cellKoszulLength_bot_eq_irr_ker h c).2.trans_lt lt)).mono fun m l =>
      (koszul_matches Θ.𝔹 fun j _ => by rw [← add_smul]; exact ⟨nef Θ _, y.matches O x (mem_Icc.2 (by omega)) m⟩).trans_le (l t (mem_Icc.2 (by omega)))

include O in
set_option maxHeartbeats 800000 in
theorem Shows.length {t} (i : t ∈ Icc 1 W) : (Rk (Y.row (t • Θ.𝔹.h)) (X.row _)).toReal ≤ 1 := (one_mul _).ge.trans <|
  base.gap_le (J := (R.twist S.cv).farChart h Λ.J) h.matrices (Acts.Gives.full _) (S.whole O base) (Weak.isConvex_of_ample Θ.ample.1) <| .of_forall fun m => by
    have e := (y.matches O x i m).gap; have k := (y.1.cellKoszulLength_bot_eq_irr_ker h c).1; have len := gap_le (O := O) .bot k k k bot_le le_rfl m i
    rw [← gauge_eq, ← gauge_eq] at e
    rw [show Generic.gap (S.sub O (c.space (A.ι z)) m) (S.sub O (c.space (A.ι z)) m) _ = 0 from congrArg ENNReal.toReal (QuaternionForms.Gauge.eq_zero _ le_rfl)] at len
    exact (one_mul _).trans_le ((congrArg ENNReal.toReal e).trans_le (le_trans (by simpa using! len) (rk_le_one (c.space (A.ι z) m))))

set_option maxHeartbeats 800000 in
theorem Shows.value (good : base.IsGood Θ) (u : Shuts Θ.pole X) (v : Shuts Θ.pole Y) {σ} (rank : Robustness.Ranks.IsRank Θ.D.𝒰 K σ) (ρ : (S.weak O).FiniteModuleReading K) (le : K ≤ W) :
    σ (ρ.mod (S.plain O base Y) (S.plain O base X)) = σ (ρ.mod (S.sub O (c.space (A.ι z))) (S.sub O ⊥)) := by
  obtain ⟨π, s⟩ := (S.ready.twist S.cv).suit
  have steady {Z} (k : Shuts Θ.pole Z) : (S.weak O).Steady (S.plain O base Z) := fun m =>
    (S.whole O base).steady h.matrices _ ((S.weak O).weak m) (fun y i => let ⟨_, a, b⟩ := (s.units m y i).1; (Poles.isPole Λ.J a b).1) (base.isSteady _ (good.pole m)
      (good.inverts.steady_lift (s.units m · · |>.2) _ k) ((Poles.inverts (Φ := Θ.pole) Λ.J s.pole.1 A.ι.toRingHom).steady_lift (s.units m · · |>.2) ⊤ fun _ _ _ _ => trivial))
  exact S.eq_of_matches O rank ρ (steady u) (steady v) (S.steady _ _) (S.steady _ _) (.of_forall fun m n i => y.matches O x (Icc_subset_Icc_right le i) m)

end FormsAsCovers.Summit.Prime.Inner.Folding.Term
