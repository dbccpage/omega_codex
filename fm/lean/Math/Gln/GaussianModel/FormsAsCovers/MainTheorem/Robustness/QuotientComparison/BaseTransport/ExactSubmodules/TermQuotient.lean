import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.ScalarsPreserveSubmodules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.ScalarsPreserveTorsion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Summands.EventualTorsion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Degrees.Bertini
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.CellProducts.ModelRestriction

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Inner
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone Pairs
open Robustness.Along (Obeys Stem)
local notation "Cvx" => Grand.Limit.IsConvex
variable {B : Ground} {P ν : Type} [Limit.Divisors P] {d N W m : ℕ} {𝕏 : Model P d} {𝕐 𝕐' : 𝕏.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {R Q : Inner 𝕐 H A}
  {h : B.SplitsAt tripleUltrafilter} {a o Z : Deg H} {𝓑 : ∀ n, Submodule ℚ (𝕏.E n)}

theorem _root_.FormsAsCovers.Summit.Robustness.Along.Obeys.twist {F : Type} {j : F → _} {ψ 𝓕} (k : Obeys R j ψ 𝓕) (cv : Cvx o.1) : Obeys (R.twist cv) j ψ 𝓕 := fun a b p q => by
  rw [← add_sub_add_right_eq_sub b a o] at q ⊢; exact k ((Weak.ample H).add p cv) q

theorem _root_.FormsAsCovers.Summit.Robustness.Along.Obeys.under {F F' : Type} {j : F → _} {ψ 𝓕 𝓖} (k : Obeys R j ψ 𝓕) (u : CompatibleModelChange 𝕐' 𝕐) {i : F' → F} {j' : F' → 𝕐'.Fn} (lim : Tendsto i 𝓖 𝓕)
    (same : ∀ x, j (i x) = UltraPower.map late (UltraPower.map late u.c.hom) (j' x)) : Obeys (R.under u) j' (ψ ∘ i) 𝓖 := fun a b p q ε z =>
  (k p q ε z).imp fun η => .imp_right fun k => (lim.eventually k).mono fun x k s ms t mt e => by
    have mem {s} (n : s ∈ 𝕐'.all.sec ↑(b - a)) := (u.joins (s := fun _ => s) ⟨Weak.isConvex_of_ample p, add_sub_cancel a b ▸ (Weak.isConvex_of_ample p).add q, fun _ => n⟩).3 0
    have fn (s : 𝕐'.Ring) : 𝕐.fn (Weak.spread u.c s) = UltraPower.map late (UltraPower.map late u.c.hom) (𝕐'.fn s) := (UltraPower.map_mk ..).symm
    exact k _ (mem ms) _ (mem mt) (by rwa [fn, fn, same, ← _root_.map_mul, ← _root_.map_sub, OpHom.rank_map])

variable (R 𝓑) in
def IsLeanOnExtension : Prop := ∃ (Y : 𝕏.Over) (R' : Inner Y H A) (u : CompatibleModelChange 𝕐 Y), R = R'.under u ∧ R'.IsLean 𝓑

theorem IsLeanOnExtension.isFlat (k : R.IsLeanOnExtension 𝓑) (cv : Cvx o.1) (h c m) {K : Type} [OpField K] (φ : _ →+* K) : Robustness.Along.IsFlat 𝓑 (((R.twist cv).rows h c m).map φ) := by
  obtain ⟨Y, R, u, rfl, lean⟩ := k
  refine ⟨_, inferInstance, 𝕏.self, _, φ.comp R.hide, Robustness.Degrees.isFlat_lower (lean.isFlat h c m) cv, fun ψ p q =>
    (congrArg (Matrix.map · φ) (((R.under u).twist cv).rows_act h c m p q)).trans (congrArg (fun s => (R.on c m _ _ fun _ => s).map (φ.comp R.hide)) ?_)⟩
  exact .trans (funext fun _ => (UltraPower.map_mk ..).trans (congrArg (UltraPower.diag late) (u.same _))) (Robustness.Degrees.ground_fixed _).symm

namespace Folding.Term
variable [NeZero d] [NeZero N] [Fintype ν] [DecidableEq ν] {𝔸 : ν → Window 𝕐 H d} {g : ν → Deg H} {F : Q.Folding fun l : Finset (Fin (d + 1)) × ν => g l.2 + #l.1 • (𝔸 l.2).h}
  {p : Q.Poles h} {f : 𝕐.C →ₒ B.E} {Θ : Ray 𝕐 H N} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {c : B.Cell tripleUltrafilter} {X Y : c.Sub}
  (S : F.Term p R f Θ W) (O : CellChoice f c) (m) (le : X ≤ Y)

abbrev below := ((R.twist S.cv).rows h c m).map (O.φ m)

theorem injective_val {S : F.Term p R f Θ W} (O : CellChoice f c) (le : X ≤ Y) (q : Cvx a.1) : Function.Injective ((S.leaf m O le).val a) := by
  rw [show (S.leaf m O le).val a = _ from S.val'_eq m O q]; exact val_injective _ q

def stem : Stem (S.leaf m O le) (S.below m O) :=
  have stiff : StrongRankDescent.Stiff (S.below m O) := Robustness.Along.stiff_map (StrongRankDescent.stiff_action (((S.ready.twist S.cv).sound.choose_spec h).low O h m)) _
  { down _ := 1, top := stiff, stiff, comm _ _ _ := (Matrix.one_mul _).trans (Matrix.mul_one _).symm
    odd _ i j := .of_fixed fun g => by rw [Matrix.one_apply]; split <;> simp
    ker x v e := (injective_val m O le (Weak.isConvex_of_ample x) (a₁ := v) (a₂ := 0) (by simpa using e)).symm ▸ zero_mem _ }

theorem app_val : (S.stem m O le).app a = (S.leaf m O le).val a := LinearMap.ext fun _ => Matrix.one_mulVec _

theorem app_stem (q : Cvx a.1) : (S.stem m O le).app a = (((R.twist S.cv).cone h c m).map (O.φ m)).val q := (S.app_val m O le).trans (S.val'_eq m O q)

include S in
theorem hide_eq : (O.φ m).comp R.hide = (O.φ m).comp Q.hide := congrArg (fun J : Site ↪ Site => (O.φ m).comp (moveHom (exists_back (J.trans TestsBoundedBy.even)).choose)) S.site.symm

variable {S}

theorem row_eq (V) (q : Cvx a.1) : (S.sub O V m).row a = (Robustness.Values.grow (O.φ m) (Rk.closure (rowOf (F.parts p V m) (up S.cv q)))).comap (S.down m O q) :=
  S.rowOf_lower O V m q ▸ (S.onto O m).row_pull q

include h in
theorem isNearlyRegularRemainder_loc {x} (loc : B.IsLocal (A.ι x)) (l : Lies B.rows x) : Robustness.Along.IsWellBehaved (Robustness.Along.scalars m c ((O.φ m).comp Q.hide)) (O.φ m (Q.hide (c.loc m (A.ι x)))) :=
  ⟨odd_into O (odd_hide loc (A.ι.lies_iff.2 l)), fun _ ⟨_, off, e⟩ => e ▸ (commute_loc h loc (A.ι.lies_iff.2 l) (Lies.mono off fun _ n => n ∘ .inl)).map ((O.φ m).comp Q.hide)⟩

theorem isNearlyRegularRemainder_onto (q : Cvx a.1) (i j) : Robustness.Along.IsWellBehaved (Robustness.Along.scalars m c ((O.φ m).comp Q.hide)) ((S.onto O m).app a i j) :=
  have k := S.π.isLocal i j (up S.cv q); S.hide_eq m O ▸ isNearlyRegularRemainder_loc (Q := R) (h := h) m O k.1 k.2

theorem isNearlyRegularRemainder_act {b : Deg H} (q : Cvx a.1) (r : Cvx b.1) (y : Subring.center 𝕐.Ring) (mem : y.1 ∈ 𝕐.all.sec ↑(b - a)) (i j) :
    Robustness.Along.IsWellBehaved (Robustness.Along.scalars m c ((O.φ m).comp Q.hide)) ((((R.twist S.cv).cone h c m).map (O.φ m)).act a b y i j) :=
  have J := Joins.twist (s := fun _ => y.1) ⟨q, r, fun _ => mem⟩ S.cv
  S.hide_eq m O ▸ isNearlyRegularRemainder_loc (Q := R) (h := h) m O (R.isLocal J i j) (((lies_scalar y J).apply i).apply j)

theorem isScalar_lower {V} (x : S.tuple.IsTrue c V) (q : Cvx a.1) (T) :
    Robustness.Along.IsScalar (Robustness.Along.scalars m c ((O.φ m).comp Q.hide)) T (Robustness.Values.grow (O.φ m) (Rk.closure (rowOf (F.parts p V m) (up S.cv q)))) := by
  obtain ⟨_, count, -, sub, -⟩ := x
  have inv := invariant_whole (F := F) (p := p) (up S.cv q) (proj V m)
  obtain ⟨M, on, eq⟩ := Stays.liesOn (S := ∅) (fun g _ => inv.closure g) Set.countable_empty Robustness.Compare.fg_closure
  replace eq := eq.trans ((Robustness.Along.le_of_zero Robustness.Compare.fg_closure ((Rk.closure_left ..).trans (Rk.eq_zero le_rfl))).antisymm (Rk.le_closure _))
  rw [parts, ← eq, Robustness.Values.grow_img]
  refine .img (fun g _ => ⟨1, (Matrix.ext fun i j => odd_mod O (on i j) nofun).trans (Matrix.mul_one _).symm⟩) ?_
  rintro _ ⟨z, off, rfl⟩
  replace off : Lies B.rowsᶜ z.1 := Lies.mono off fun _ n => n ∘ .inl
  have keeps := StrongRankDescent.closure_maps (U := rowOf (F.whole p (proj V m)) (up S.cv q)) (T := rowOf (F.whole p (proj V m)) (up S.cv q))
    (f := DistribSMul.toLinearMap (Op (c.Λ m).L)ᵐᵒᵖ _ (Q.hide (c.ρ m (B.ofFixed _ z)))) fun _ =>
    smul_mem_whole (up S.cv q) inv off (od_dvd_mul_of_idempotent ((B.countable.mono Set.subset_union_left).union count) sub (proj_spec V m) off)
  rw [← eq] at keeps
  choose C spec using fun j => @keeps (M · j) ⟨Pi.single j 1, by ext; simp⟩
  refine ⟨(Matrix.of fun i j => C j i).map (O.φ m), ?_⟩
  rw [← Matrix.map_mul]
  exact Matrix.ext fun i j => (_root_.map_mul (O.φ m) ..).symm.trans (congrArg (O.φ m) (congrFun (spec j) i).symm)

theorem isScalar {V} (x : S.tuple.IsTrue c V) (q : Cvx a.1) (T) :
    Robustness.Along.IsScalar (Robustness.Along.scalars m c ((O.φ m).comp Q.hide)) T (((S.sub O V m).row a).map ((S.stem m O le).app a)) := by
  have key := (Robustness.Along.IsScalar.map (T := T) (U := ⊤) ⟨Module.Finite.fg_top, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩
    (isNearlyRegularRemainder_act (S := S) m O q q 1 (𝕐.all.one (by simp)))).inf_comap (isScalar_lower m O x q T) (isNearlyRegularRemainder_onto (S := S) m O q)
  rw [row_eq m O V q, S.app_stem m O le q]
  rw [Submodule.map_top] at key
  erw [Submodule.comap_comp, Submodule.map_comap_eq, Weak.Cone.range_val]
  exact key

theorem _root_.FormsAsCovers.Summit.Prime.Inner.Poles.rk_same {u : Deg H} {y} (k : p.Mem u y) (q : Cvx a.1) : Mx.rk (Q.on c m (a + u) (a + u) 1) = Mx.rk (Q.on c m a a 1) := by
  obtain ⟨V, mem, left, right⟩ := p.inv k q
  have J := Poles.joins k q
  have x := (h.mat_mul c m (mem · · |>.1) (Q.isLocal J)).symm.trans (congrArg _ left)
  have y := (h.mat_mul c m (Q.isLocal J) (mem · · |>.1)).symm.trans (congrArg _ right)
  exact le_antisymm ((congrArg Mx.rk y).ge.trans ((Mx.rk_mul_le_left ..).trans ((Q.bare h c m).rk_le q J.2 (J.3 0)).1))
    ((congrArg Mx.rk x).ge.trans ((Mx.rk_mul_le_right ..).trans ((Q.bare h c m).rk_le q J.2 (J.3 0)).2))

theorem isLevel (am : Weak.ample H a) (big : 𝕏.IsBig H) (lean : R.IsLeanOnExtension 𝓑) (on : Robustness.Link.Wide.OnBase 𝓑 Z) {w} (pole : p.Mem Z w) :
    (S.stem m O le).IsLevel a (a + Z) := by
  have cZ := p.isConvex pole; have q := Weak.isConvex_of_ample am; have later := (Weak.ample H).add am cZ
  have dim := (lean.isFlat S.cv h c m (O.φ m)).dim_eq big on cZ am
  have top := (Stem.Rk_top (S.leaf m O le) later).trans ((congrArg _ dim).trans (Stem.Rk_top (S.leaf m O le) am).symm)
  have size {a : Deg H} (q : Cvx a.1) (U) : Rk (.map ((S.stem m O le).app a) U) ⊥ = Rk U ⊥ := by
    rw [Rk.map_bot, app_val, LinearMap.ker_eq_bot_of_injective (injective_val m O le q)]
  refine ⟨dim, by rwa [LinearMap.range_eq_map, LinearMap.range_eq_map, size q, size (a := a + Z) (q.add cZ)], ?_⟩
  suffices ∀ V, Rk (((S.sub O V m).row (a + Z)).map ((S.stem m O le).app _)) ⊥ = Rk (((S.sub O V m).row a).map ((S.stem m O le).app a)) ⊥ from
    List.forall_mem_cons.2 ⟨this X, List.forall_mem_singleton.2 (this Y)⟩
  have range : Rk (S.down (a := a + Z) m O (q.add cZ)).range ⊥ = Rk (S.down m O q).range ⊥ := by
    have rk (a : Deg H) (q : Cvx a.1) : Rk (S.down m O q).range ⊥ = .ofReal (Mx.rk (Q.on c m (a + S.o) (a + S.o) 1)) := by
      rw [range_down, Mx.Rk_img]; exact congrArg _ ((Weak.Action.rk_map (O.φ m) _).trans (Weak.Action.rk_map Q.hide _))
    rw [rk, rk, add_right_comm, Poles.rk_same m pole (up S.cv q)]
  have ker := (Rk.range_add_ker (S.down (a := a + Z) m O (q.add cZ))).trans (top.trans (Rk.range_add_ker (S.down m O q)).symm)
  rw [range, ENNReal.add_right_inj Robustness.Along.finite] at ker
  have eq {n} (U : Submodule (Op (c.Λ m).L)ᵐᵒᵖ (Fin n → Op (c.Λ m).L)) : Rk (Robustness.Values.grow (O.φ m) (Rk.closure U)) ⊥ = Rk U ⊥ := by
    obtain ⟨M, e⟩ := Robustness.Along.exists_img (Robustness.Compare.fg_closure (S := U))
    rw [← Rk.closure_left U, e, Robustness.Values.grow_img, Mx.Rk_img, Mx.Rk_img, Weak.Action.rk_map]
  intro V
  have sum {a : Deg H} (q : Cvx a.1) : Rk ((S.sub O V m).row a) ⊥ = Rk (rowOf (F.parts p V m) (up S.cv q)) ⊥ + Rk (S.down m O q).ker ⊥ := by
    rw [← eq, ← Rk.map_add_ker (S.down m O q), row_eq m O V q, inf_eq_right.2 (LinearMap.ker_le_comap _), Submodule.map_comap_eq_self]
    exact S.rowOf_lower O V m q ▸ LinearMap.map_le_range.trans ((range_val _ q).trans (range_down q).symm).le
  rw [size q, size (a := a + Z) (q.add cZ), sum q, sum (a := a + Z) (q.add cZ), ker]
  exact congrArg (· + _) (size_whole pole _ _ _ (add_right_comm ..))

theorem isLevel_clean (am : Weak.ample H a) (big : 𝕏.IsBig H) (lean : R.IsLeanOnExtension 𝓑) (filled : Robustness.Along.IsFilled Z 𝓑) (cZ : Cvx Z.1) (pole : ∃ x > (0 : ℝ), ∃ y, p.Mem (x • Z) y)
    {𝒯} (inv : ∀ u ∈ p.degrees, ∃ y, IsInverted u ((S.leaf m O le).Y.mod ((S.leaf m O le).torsion 𝒯)) y) :
    ∀ x ≥ (0 : ℝ), ((S.stem m O le).clean 𝒯).IsLevel a (a + x • Z) := fun x z => by
  obtain ⟨t, t0, next⟩ := pole
  obtain ⟨n, large⟩ := Archimedean.arch x t0
  have far : (n • t) • Z ∈ p.degrees := smul_assoc n t Z ▸ p.degrees.nsmul_mem next n
  obtain ⟨⟨_, pole⟩, y, cv, -, bij⟩ := And.intro far (inv _ far)
  refine ((S.stem m O le).clean 𝒯).isLevel_all big filled cZ (and_self_iff.2 (lean.isFlat S.cv h c m (O.φ m))) am z large
    ((isLevel m O le am big lean (filled.onBase.smul (z.le.trans large)) pole).clean 𝒯 am ((Weak.ample H).add am cv) ?_)
  rw [← rk_mod, ← rk_mod]
  exact Robustness.Along.Rk_of_off (bij (Weak.isConvex_of_ample am) rfl)

theorem isScalar_clean (x : S.tuple.IsTrue c X) (y : S.tuple.IsTrue c Y) (𝒯) (am : Weak.ample H a) (T) :
    Robustness.Along.IsScalar (Robustness.Along.scalars m c ((O.φ m).comp Q.hide)) T ((((S.leaf m O le).torsion 𝒯).row a).map ((S.stem m O le).app a)) := by
  refine (S.stem m O le).isScalar_clean 𝒯 am (fun b q => List.forall_mem_cons.2 ⟨isScalar m O le x (Weak.isConvex_of_ample q) _,
    List.forall_mem_singleton.2 (isScalar m O le y (Weak.isConvex_of_ample q) _)⟩) (Inner.bed O h (S.ready.twist S.cv).sound m).smul ?_ T
  rw [← S.hide_eq m O]
  rintro _ ⟨z, off, rfl⟩
  obtain ⟨V, sub, few, l⟩ := Lies.exists_countable off
  refine ⟨_, few.preimage R.site.injective, fun b q s k far i j => ?_⟩
  have J := Joins.twist (s := fun _ => s) ⟨Weak.isConvex_of_ample am, Weak.isConvex_of_ample q, fun _ => k⟩ S.cv
  rw [show (S.below m O).act a b s i j = _ from congrArg (O.φ m) (congrFun₂ ((R.twist S.cv).rows_act h c m am q) i j)]
  exact (commute_loc (c := c) (m := m) h (R.isLocal J i j) (A.ι.lies_iff.2 (((R.lies J (lies_pi.2 fun _ => far)).apply i).apply j))
    (l.mono (by rintro _ n (r | ⟨t, r, rfl⟩); exacts [sub n (.inl r), r n]))).map ((O.φ m).comp R.hide)

theorem marks (x : S.tuple.IsTrue c X) (y : S.tuple.IsTrue c Y) (q : Cvx a.1) {i u z} (k : p.Mem u z) (e) :
    (S.stem m O le).Marks (Robustness.Along.scalars m c ((O.φ m).comp Q.hide)) (row (i := i) m O x y le q k e) :=
  have J : Joins _ (a + S.o) fun _ => z.1 := e ▸ Poles.joins k (F.isConvex i)
  ⟨S.app_val m O le, isNearlyRegularRemainder_onto m O q,
    fun u v => isNearlyRegularRemainder_loc (h := h) m O (mul_mem (act_mem (h := h) (R := Q) J) (F.col_mem i) u v).1 (((lies_mul (lies_scalar z J) (F.lies_col i)).apply u).apply v)⟩

theorem exists_matrix_app_eq_mulVec {b : Deg H} (q : Cvx a.1) (r : Cvx b.1) (y : Subring.center 𝕐.Ring) (mem : y.1 ∈ 𝕐.all.sec ↑(b - a)) : ∃ M : Matrix _ _ _,
    (∀ i j, Robustness.Along.IsWellBehaved (Robustness.Along.scalars m c ((O.φ m).comp Q.hide)) (M i j)) ∧
      ∀ v, (S.stem m O le).app b (Robustness.Compare.hit (S.leaf m O le).V a b y v) = M *ᵥ (S.stem m O le).app a v := by
  refine ⟨_, isNearlyRegularRemainder_act (S := S) m O q r y mem, fun v => ?_⟩
  rw [S.app_stem m O le q, S.app_stem m O le r]
  exact (val_act _ q r (Tests.Filtration.of_mem ..) v).trans (by rw [Tests.Filtration.value_of mem])

theorem kills_clean (𝒯) (am : Weak.ample H a) {z : Deg H} (k : ∀ ⦃a b : Deg H⦄, Cvx a.1 → Cvx b.1 → ∀ t ∈ 𝕐.all.sec ↑(b - a - z), R.on c m a b (fun _ => t) = 0)
    (one : 1 ∈ 𝕐.all.sec ↑(a + z - a)) : ∀ v ∈ (S.leaf m O le).Y.row a, Robustness.Compare.hit (S.leaf m O le).V a (a + z) 1 v ∈ ((S.leaf m O le).torsion 𝒯).row _ := fun v i => by
  refine Leaf.mem_torsion.2 ⟨(S.leaf m O le).Y.keeps (Tests.Filtration.of_mem ..) i, fun b _ q t mem => (S.stem m O le).ker q ?_⟩
  have zero : (S.below m O).act a b t = 0 := (congrArg (Matrix.map · (O.φ m)) ((R.twist S.cv).rows_act h c m am q)).trans <| Matrix.ext fun i j =>
    (congrArg (fun M : Matrix _ _ _ => O.φ m (R.hide (M i j))) (k (up S.cv (Weak.isConvex_of_ample am)) (up S.cv (Weak.isConvex_of_ample q)) t
      (by rwa [add_sub_add_right_eq_sub, sub_sub]))).trans ((O.φ m).comp R.hide).map_zero
  rw [LinearMap.mem_ker, Robustness.Compare.sectionAction_sectionAction one mem, (S.stem m O le).act am q (𝕐.all.mul_mem_sub one mem), mul_one, zero, zero_mulVec]

end Folding.Term
end FormsAsCovers.Summit.Prime.Inner
