import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Lifts.TwistedSubquotientRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Cells.SubquotientBrackets
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Quotients.ConvexRows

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
  (S : F.Term p R f Θ W) (O : CellChoice f c) {U U' : ∀ m, Generic.Part (Q.module h c m)} {N' : ℕ} [NeZero N'] {Θ' : Ray 𝕐 H N'}

def part (U : ∀ m, Generic.Part (Q.module h c m)) (m) := (S.onto O m).pull (larger (((Q.cone h c m).twist S.cv).map (O.φ m)) (O.φ m) (Weak.Cone.closure (shift S.cv (U m))))

theorem row_part (q : Cvx a.1) : (part S O U m).row a =
    (Robustness.Values.grow (O.φ m) (Rk.closure (rowOf (U m) (up S.cv q)))).comap (Mx.lin ((S.onto O m).app a) ∘ₗ (((R.twist S.cv).cone h c m).map (O.φ m)).val q) := by
  have := ((Q.cone h c m).twist S.cv).isLat q
  rw [part, (S.onto O m).row_pull q, rowOf_larger _ (S.copies O m), ← rowOf_shift S.cv (X := U m) q]; exact congrArg (fun T => (Robustness.Values.grow _ T).comap _) (map_closure ..)

theorem finite_mod (X Y : Generic.Part (Q.module h c m)) (q : Cvx a.1) : elen ((Y.mod X).obj a) ≠ ⊤ := by rw [Generic.Part.elen_mod_obj, gauge_eq]; exact Weak.Cone.ne_top _ q _ _

theorem moved (U U' m) : Moved (U m) (U' m) (part S O U m) (part S O U' m) S.o :=
  ⟨fun q => finite_mod _ _ (up S.cv q), fun q => ((S.onto O m).same.gap q).trans (((S.copies O m).same.gap q).trans (gap_shift S.cv q)),
    fun x y z => ((S.onto O m).same.rank x y z).trans (((S.copies O m).same.rank x y z).trans (rank_shift S.cv x y z))⟩

theorem odd_part (k : Lift.Extends F p (Z m) (U m)) (q : Cvx a.1) : Weak.Invariant (rowOf (part S O U m) q) := fun t _ ⟨v, l, e⟩ => by
  subst e
  let D := ((R.twist S.cv).cone h c m).map (O.φ m); have r := up S.cv q
  obtain ⟨w, val⟩ := (D.range_val q).ge (Weak.Invariant.img (fun i j => odd_into O (odd_hide (Q := R) (R.isLocal (.one r) i j)
    (A.ι.lies_iff.2 (((lies_scalar 1 (.one r)).apply i).apply j)))) t _ ((D.range_val q).le ⟨v, rfl⟩))
  have old : Weak.Invariant (rowOf (U m) r) := by
    obtain ⟨_, M, inv, e⟩ := k.ker r
    rw [rowOf, e, LinearMap.ker_comp, Submodule.map_comap_eq, (Q.cone h c m).range_val r]
    exact fun t v l => ⟨Weak.Invariant.img (fun i j => odd_hide (Q.isLocal (.one r) i j) (A.ι.lies_iff.2 (((lies_scalar 1 (.one r)).apply i).apply j))) t v l.1, inv t v l.2⟩
  obtain ⟨M, e⟩ := Weak.exists_odd_img (Rk.closed_closure _) old.closure
  have inv : Weak.Invariant (Robustness.Values.grow (O.φ m) (Rk.closure (rowOf (U m) r))) := by rw [← e, Robustness.Values.grow_img]; exact .img fun _ _ => odd_into O (lies_range_odd_oddEmbedding _)
  refine ⟨w, (row_part S O q).ge (Submodule.mem_comap.2 (Set.mem_of_eq_of_mem ?_ (inv t _ ((row_part S O q).le l)))), val⟩
  exact (congrArg (_ *ᵥ ·) val).trans (spare_mulVec (fun i j => odd_into O (odd_hide (Q := R) (S.π.isLocal i j r).1 (A.ι.lies_iff.2 (S.π.isLocal i j r).2))) ..)

variable (p R f Θ') in
structure IsAlong : Prop where
  ready : R.IsReady h f Θ'
  poles : p.Mem Θ'.Φ Θ'.y ∧ p.Mem Θ'.z 1

abbrev IsAlong.weak (T : IsAlong R p f Θ') := O.weak ((T.ready.twist S.cv).weak c) rfl

theorem steady_part (T : IsAlong R p f Θ') (ext : ∀ m, Lift.Extends F p (Z m) (U m)) : (T.weak S O).Steady (part S O U) := fun m z n a (q : Cvx a.1) => by
  obtain ⟨y, k, e⟩ : ∃ y, p.Mem z.g y ∧ 𝕐.all.value z.x = y := by
    obtain rfl | (n : z ∈ (Θ'.D.κ m).unit) := n; exact ⟨_, T.poles.1, Tests.Filtration.value_of (p.sec T.poles.1)⟩
    rw [Θ'.on.kind] at n; obtain rfl := n; exact ⟨1, T.poles.2, (congrArg _ (ite_eq_left Θ'.le.1)).trans (Tests.Filtration.value_of (𝕐.all.one Θ'.le.1))⟩
  have r : Cvx (a + z.g : Deg H).1 := up (p.isConvex k) q; have mem (a : Deg H) : z.x ∈ 𝕐.all.deg H (a + z.g - a) := by rw [add_sub_cancel_left]; exact z.mem
  have act a : (Q.module h c m).act a (a + z.g) z.x = ModuleCat.ofHom ((Q.cone h c m).step (Model.Over.mem_step (p.sec k) a)) := by rw [(Q.cone h c m).act_eq (mem a)]; simp only [e]
  have := ((Q.cone h c m).twist S.cv).isLat q; have := ((Q.cone h c m).twist S.cv).isLat r; have := (((Q.cone h c m).twist S.cv).map (O.φ m)).isLat q
  refine (S.onto O m).steady q r (mem a) (((T.weak S O).weak m).unit q z n rfl).2 (LinearMap.ker_eq_bot.1 (le_bot_iff.1 (saturated_bot ?_)))
    (larger_steady (S.copies O m) (fun g => e ▸ central_fixed g y) q r (mem a) ((map_closure ..).trans (congrArg _ (shift_steady _ q r (mem a) ?_))))
  · rw [ker_map _ _ q r (mem a), ker_twist _ _ q r (mem a), add_right_comm, act]; exact Rk.eq_zero (LinearMap.ker_eq_bot.2 (Poles.bijective c m k _).1).le
  rw [add_right_comm, act]
  exact (congrArg _ (Submodule.ext fun _ => ((ext m).steady k _ (up S.cv q)).symm)).trans (Submodule.map_comap_eq_of_surjective (Poles.bijective c m k _).2 _)

theorem extends_top : Lift.Extends (c := c) (m := m) F p ⊤ ⊤ :=
  ⟨fun _ e => iff_of_true ((map_dvd od ((Lift.range_le_iff (a := 1)).1 (le_top.trans e.ge))).trans (by rw [map_one]; exact one_dvd _)) fun _ => trivial, fun _ _ _ => .rfl,
    fun _ => ⟨0, 0, fun _ _ _ => Subsingleton.elim (α := Fin 0 → _) .., (eq_top_iff.2 fun _ _ => Subsingleton.elim (α := Fin 0 → _) ..).symm⟩, _, (proj_spec (⊤ : c.Sub) m).2⟩

theorem row_eq (x : S.tuple.IsTrue c Z) (ext : Lift.Extends F p (Z m) (U m)) {n} (i : n ∈ Icc 1 W) : (S.sub O Z m).row (n • Θ.𝔹.h) = (part S O U m).row (n • Θ.𝔹.h) := by
  classical
  have same (l : Finset (Fin (d + 1)) × ν) : (F.parts p Z m).row (g l.2 + #l.1 • (𝔸 l.2).h) = (U m).row _ := Submodule.ext fun v => by
    have key (T : Generic.Part (Q.module h c m)) : (∀ j, Pi.single (M := fun l : Finset (Fin (d + 1)) × ν => (Q.cone h c m).Row (g l.2 + #l.1 • (𝔸 l.2).h)) l v j ∈ T.row _) ↔ v ∈ T.row _ :=
      ⟨fun k => by simpa using k l, fun k j => by obtain rfl | n := eq_or_ne j l; exacts [by rwa [Pi.single_eq_same], by rw [Pi.single_eq_of_ne n]; exact zero_mem _]⟩
    exact (key _).symm.trans (((kept x (proj_spec Z m).1 (proj_spec Z m).2).mem_iff.symm.trans (ext.rows _ (proj_spec Z m).2)).trans (key _))
  obtain ⟨k, e, -⟩ := S.rows n i
  specialize same (∅, k); dsimp only at same; rw [card_empty, zero_smul, add_zero, e] at same
  refine (row_part S O (U := F.parts p Z) (nef Θ n)).trans (.trans ?_ (row_part S O (nef Θ n)).symm)
  rw [rowOf, rowOf, same]

def Meets {K : Type} [OpField K] {V : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (Y X Y' X' : Generic.Part V) (a : Deg H) : Prop :=
  X.row a ≤ X'.row a ∧ Y.row a ≤ Y'.row a ∧ Rk (Y.row a) (X.row a) ≤ Rk (Y.row a) (X'.row a) ∧ Rk (Y'.row a) (X'.row a) ≤ Rk (Y.row a) (X'.row a)

set_option maxHeartbeats 800000 in
theorem eq_of_meets {σ} (rank : Robustness.Ranks.IsRank Θ.D.𝒰 K σ) (ρ : (S.weak O).FiniteModuleReading K) {X Y X' Y'} (x : (S.weak O).Steady X) (y : (S.weak O).Steady Y) (x' : (S.weak O).Steady X')
    (y' : (S.weak O).Steady Y') (k : ∀ᶠ m in Θ.D.𝒰, ∀ n ∈ Icc 1 K, Meets (𝕐 := 𝕐) (Y m) (X m) (Y' m) (X' m) (n • Θ.𝔹.h)) : σ (ρ.mod Y X) = σ (ρ.mod Y' X') := by
  have inf {X X'} (x : (S.weak O).Steady X) (x' : (S.weak O).Steady X') : ∃ Z, (S.weak O).Steady Z ∧ Z ≤ X ∧ Z ≤ X' ∧ ∀ m a, (X m).row a ≤ (X' m).row a → (Z m).row a = (X m).row a :=
    ⟨fun m => ⟨fun a => (X m).row a ⊓ (X' m).row a, fun _ _ _ k => inf_le_inf ((X m).keeps k) ((X' m).keeps k)⟩, fun m _ n _ p =>
      (Submodule.map_inf _ (((S.weak O).weak m).unit p _ n rfl).1).trans (congrArg₂ _ (x m n p) (x' m n p)), fun _ _ => inf_le_left, fun _ _ => inf_le_right, fun _ _ => inf_eq_left.2⟩
  obtain ⟨⟨U, u, u₁, u₂, e⟩, V, v, v₁, v₂, f⟩ := And.intro (inf x x') (inf y y')
  have p := ρ.near (η := 0) rank u v x y u₁ v₁ (k.mono fun m k n i => by simp only [gap, e m _ (k n i).1, f m _ (k n i).2.1]; linarith)
  have q := ρ.near (η := 0) rank u v x' y' u₂ v₂ <| k.mono fun m k n i => by
    have fin := (((R.twist S.cv).cone h c m).map (O.φ m)).ne_top (nef Θ n)
    simp only [gap, e m _ (k n i).1, f m _ (k n i).2.1, gauge_eq]; linarith [ENNReal.toReal_mono (fin _ _) (k n i).2.2.1, ENNReal.toReal_mono (fin _ _) (k n i).2.2.2]
  rw [mul_zero, abs_nonpos_iff] at p q; linarith

theorem isRank_scale {σ} (k : Robustness.Ranks.IsRank Θ.D.𝒰 (L := fun i => Robustness.Values.stage (O.𝕋 i) (Θ.D.ample i) (bare 𝕐 H)) K σ) :
    Robustness.Ranks.IsRank Θ.D.𝒰 (L := fun i => Θ.D.stage (O.𝕋 i).base.Cᵐᵒᵖ i) K σ := by
  have fit {M} (f : Robustness.Ranks.IsFit Θ.D.𝒰 (L := fun i => Θ.D.stage (O.𝕋 i).base.Cᵐᵒᵖ i) K M) :
    Robustness.Ranks.IsFit Θ.D.𝒰 (L := fun i => Robustness.Values.stage (O.𝕋 i) (Θ.D.ample i) (bare 𝕐 H)) K M := f.imp fun _ l => l.mono fun _ l j m => ⟨(l j m).1, nofun⟩
  obtain ⟨a, b, c⟩ := k
  constructor <;> intros <;> [apply a; apply b; apply c] <;> first | exact fit ‹_› | assumption

def IsKilled (m : ℕ) (V : Deg H) : Prop := ∀ a : Deg H, Cvx a.1 → Cvx (a + V).1 → (((R.twist S.cv).cone h c m).map (O.φ m)).module.act a (a + V) (𝕐.all.of V 1) = 0

theorem isPole_of (ext : Lift.Extends F p (Z m) (U m)) {u y} (k : p.Mem u y) : Nonempty (IsPole ((⊤ : Generic.Part _).mod (U m)) u) := by
  refine ⟨𝕐.all.cen u y, p.isConvex k, Tests.Filtration.of_mem .., ?_⟩
  rintro a _ q rfl
  have mem : 𝕐.all.of u y ∈ 𝕐.all.deg H (a + u - a) := by rw [add_sub_cancel_left]; exact Tests.Filtration.of_mem ..
  have act : ((Q.module h c m).act a (a + u) (𝕐.all.of u y)).hom = (Q.cone h c m).step (Model.Over.mem_step (p.sec k) a) := by
    rw [(Q.cone h c m).act_eq mem]; simp only [Tests.Filtration.value_of (p.sec k)]; rfl
  rw [show (𝕐.all.cen u y).1 = 𝕐.all.of u y from rfl]
  rw [Generic.Part.act_mod mem]
  refine ⟨(injective_iff_map_eq_zero _).2 ?_, ?_⟩ <;> rintro ⟨_, v, _, rfl⟩
  · exact fun z => Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 ((ext.steady k v q).1 (act ▸ (Submodule.Quotient.mk_eq_zero ((U m).row _)).1 (congrArg Subtype.val z))))
  obtain ⟨w, rfl⟩ := (act ▸ Poles.bijective c m k a).2 v
  exact ⟨⟨_, w, trivial, rfl⟩, rfl⟩

end FormsAsCovers.Summit.Prime.Rays
