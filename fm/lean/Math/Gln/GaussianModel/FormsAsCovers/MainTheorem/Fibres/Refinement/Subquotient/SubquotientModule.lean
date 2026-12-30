import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.GenericallyClosed
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.RightLimits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.DefectRanks

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Filter Topology Products Products.Rough Submodule
open GenericFibreTheory.Rational (Spaces toQuot serreQuotientLength_obj)

attribute [local instance] Abelian.hasFiniteBiproducts

section
variable {K V W α β : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W] [Fintype α] [Fintype β] [i : Finite' K V] [Finite' K W]

theorem ex_le_coker (f : V →ₗ[Kᵐᵒᵖ] W) (A B) : ex A (map f B) ≤ ex ⊤ f.range + ex (comap f A) B :=
  (ex_triangle _ (map f (comap f A)) _).trans (add_le_add (le_of_eq_of_le (by rw [map_comap_eq, ex_eq, ex_eq A f.range, inf_comm _ A, inf_left_idem]) (ex_mono le_top le_rfl)) (ex_map_le ..))

omit i [Finite' K W] in
theorem dm_range_eq_ex {A B : Type} [AddCommGroup A] [Module Kᵐᵒᵖ A] [AddCommGroup B] [Module Kᵐᵒᵖ B] {f : V →ₗ[Kᵐᵒᵖ] W} {p : A →ₗ[Kᵐᵒᵖ] V} {q : A →ₗ[Kᵐᵒᵖ] B} {U Z}
    (onto : Function.Surjective p) (e : q.range = U) (h : ∀ v, f (p v) = 0 ↔ q v ∈ Z) : dm f.range = ex U Z := by
  rw [← e, ← LinearMap.range_comp_of_range_eq_top f (LinearMap.range_eq_top.2 onto), ← Submodule.map_top (f ∘ₗ p), ← Submodule.map_top q, dm, ex_map, ex_map]; exact congrArg _ (Submodule.ext h)

omit [Fintype α] [Finite' K W] in
theorem dm_range_eq_ex_pi {A V : α → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module Kᵐᵒᵖ (A i)] [∀ i, AddCommGroup (V i)] [∀ i, Module Kᵐᵒᵖ (V i)] (N : ∀ i, Submodule Kᵐᵒᵖ (A i))
    (p : ∀ i, N i →ₗ[Kᵐᵒᵖ] V i) (onto : ∀ i, Function.Surjective (p i)) {f : (∀ i, V i) →ₗ[Kᵐᵒᵖ] W} {Z : Submodule Kᵐᵒᵖ (∀ i, A i)}
    (h : ∀ v : ∀ i, N i, f (fun i => p i (v i)) = 0 ↔ (fun i => (v i).1) ∈ Z) : dm f.range = ex (.pi .univ N) Z :=
  dm_range_eq_ex (A := ∀ i, N i) (p := LinearMap.piMap p) (q := LinearMap.piMap fun i => (N i).subtype) (.piMap onto)
    (Submodule.ext fun v => ⟨by rintro ⟨w, rfl⟩ i -; exact (w i).2, fun m => ⟨fun i => ⟨v i, m i trivial⟩, rfl⟩⟩) h

variable (K V) in
abbrev space : Spaces Kᵐᵒᵖ := ⟨(toQuot _).obj (.of _ V), serreQuotientLength_obj.trans_ne i.1⟩

def spaceMap : (V →ₗ[Kᵐᵒᵖ] W) →+ (space K V ⟶ space K W) := .mk' (fun f => ObjectProperty.homMk ((toQuot _).map (ModuleCat.ofHom f))) fun f g =>
  ObjectProperty.hom_ext _ ((toQuot _).map_add (f := ModuleCat.ofHom f) (g := ModuleCat.ofHom g))

theorem spaceMap_comp {U : Type} [AddCommGroup U] [Module Kᵐᵒᵖ U] [Finite' K U] (f : U →ₗ[Kᵐᵒᵖ] V) (g : V →ₗ[Kᵐᵒᵖ] W) : spaceMap f ≫ spaceMap g = spaceMap (g ∘ₗ f) :=
  ObjectProperty.hom_ext _ ((toQuot _).map_comp ..).symm

theorem spaceMap_id : spaceMap .id = 𝟙 (space K V) := ObjectProperty.hom_ext _ ((toQuot _).map_id _)

theorem rank_spaceMap (f : V →ₗ[Kᵐᵒᵖ] W) : RamanujanBound.rank (spaceMap f) = dm f.range :=
  (Language.Thick.rank_eq_erank _ (ModuleCat.ofHom f) (.refl _)).trans (congrArg _ (Rk.top_bot_subtype f.range))

abbrev earlyOf {G 𝔽 : Type} [AddCommGroup G] [Module ℝ G] [Ring 𝔽] {near : G → AddSubgroup 𝔽} {g : G} {V : G → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module Kᵐᵒᵖ (V a)]
    [∀ a, Finite' K (V a)] (f : ∀ a b, 𝔽 → V a →ₗ[Kᵐᵒᵖ] V b) (one : ∀ a, f a a 1 = .id) (add : ∀ {a b s t}, s ∈ near (b - a) → t ∈ near (b - a) → ∀ v, f a b (s + t) v = f a b s v + f a b t v)
    (mul : ∀ {a b c s t}, s ∈ near (b - a) → t ∈ near (c - b) → ∀ v, f b c t (f a b s v) = f a c (t * s) v) (mem : ∀ {θ : ℝ}, 0 ≤ θ → 1 ∈ near (θ • g))
    (ker : ∀ a, ∀ ε > 0, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ s ∈ Set.Ioc 0 t, dm (f (a + s • g) (a + s • g) 1).range ≤ dm (f (a + s • g) (a + t • g) 1).range + ε) : Early (Spaces Kᵐᵒᵖ) near g :=
  ⟨(space K <| V ·), fun a b s => spaceMap (f a b s), fun a => by rw [one, spaceMap_id], fun p q => (congrArg _ (LinearMap.ext (add p q))).trans (spaceMap.map_add ..),
    fun p q => (spaceMap_comp ..).trans (congrArg _ (LinearMap.ext (mul p q))), mem, by simpa [← rank_spaceMap, one, spaceMap_id, -LinearMap.range_id] using ker⟩

theorem isoError_spaceMap (f : V →ₗ[Kᵐᵒᵖ] W) : isoError (spaceMap f) = dm (.id : V →ₗ[Kᵐᵒᵖ] V).range + dm (.id : W →ₗ[Kᵐᵒᵖ] W).range - 2 * dm f.range := by
  simp [isoError_eq, ← rank_spaceMap, spaceMap_id, -LinearMap.range_id]

theorem rank_blocks {V : α → Type} {W : β → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module Kᵐᵒᵖ (V i)] [∀ i, Finite' K (V i)] [∀ i, AddCommGroup (W i)] [∀ i, Module Kᵐᵒᵖ (W i)]
    [∀ i, Finite' K (W i)] (f : ∀ i j, V i →ₗ[Kᵐᵒᵖ] W j) : RamanujanBound.rank (biproduct.matrix fun i j => spaceMap (f i j)) = dm (LinearMap.pi fun j => ∑ i, f i j ∘ₗ .proj i).range := by
  classical
  let x {α : Type} [Fintype α] (V : α → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module Kᵐᵒᵖ (V i)] [∀ i, Finite' K (V i)] : Summands (space K <| V ·) (space K (∀ i, V i)) :=
    ⟨fun i => spaceMap (.single _ V i), fun i => spaceMap (.proj i), fun i => by rw [spaceMap_comp, LinearMap.proj_comp_single_same, spaceMap_id],
      fun n => by rw [spaceMap_comp, LinearMap.proj_comp_single_ne _ _ _ _ n.symm, map_zero]⟩
  rw [(x V).rank_eq (x W), ← rank_spaceMap]
  simp only [x, spaceMap_comp, ← map_sum]
  exact congrArg _ (congrArg _ (LinearMap.ext fun v => funext fun j => by simp))

end

theorem rank_unit {C : Type*} [Category C] [Abelian C] [Length C] {X Y : C} (f : X ⟶ Y) : RamanujanBound.rank (biproduct.matrix fun _ _ : Unit => f) = RamanujanBound.rank f := by
  let x (X : C) : Summands (fun _ : Unit => X) X := ⟨fun _ => 𝟙 _, fun _ => 𝟙 _, by simp, by simp⟩
  rw [(x X).rank_eq (x Y)]; simp [x]

theorem defect_axes_eq_of_mrank_eq {G B S R R' : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r} (𝔸 : Axes 𝒜 r) [Ring R]
    [BigLength R] [Ring R'] [BigLength R'] {O : Finer.Over 𝒜} {V : GrMod O.deg (Spaces R)} {W : GrMod 𝒜 (Spaces R')} {Γ : Set G} {c} (good : ∀ n : ℕ, c + n • 𝔸.h ∈ Γ)
    (h : ∀ {α β : Type} [Fintype α] [Fintype β] (a : α → G) (b : β → G) (s), (∀ i, a i ∈ Γ) → (∀ j, b j ∈ Γ) → (∀ i j, s i j ∈ 𝒜 (b j - a i)) →
      mrank a b (fun i j => O.hom (s i j)) V = mrank a b s W) : Robustness.Ranks.koszulHomologyLength₃ (O.axes 𝔸) V c = Robustness.Ranks.koszulHomologyLength₃ 𝔸 W c := by
  have size {a} (m : a ∈ Γ) : RamanujanBound.len (V.obj a) = RamanujanBound.len (W.obj a) := by
    have := h (fun _ : Unit => a) (fun _ : Unit => a) (fun _ _ => 1) (fun _ => m) (fun _ => m) fun _ _ => (sub_self a).symm ▸ SetLike.one_mem_graded 𝒜
    rw [mrank, mrank, rank_unit, rank_unit, map_one, V.act_one, W.act_one] at this; simpa using this
  have coef (U T) : (Koszul.coef (O.axes 𝔸).cen U T).1 = O.hom (Koszul.coef 𝔸.cen U T).1 := by
    rw [Koszul.coef, Koszul.coef, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs; exacts [(map_zsmul O.hom _ (𝔸.x i)).symm, O.hom.map_zero.symm]
  have key (p q : ℤ) {a b} (x : 0 ≤ p → a ∈ Γ) (y : b ∈ Γ) (e : b - a = 𝔸.h) : Far.Line.deltaRank (O.axes 𝔸) V p q a b = Far.Line.deltaRank 𝔸 W p q a b := by
    have := h (fun _ : {T : Finset (Fin (r + 1)) // (T.card : ℤ) = p} => a) (fun _ : {T : Finset (Fin (r + 1)) // (T.card : ℤ) = q} => b) (fun T U => (Koszul.coef 𝔸.cen U.1 T.1).1) (fun T => x ((Int.natCast_nonneg _).trans_eq T.2))
      (fun _ => y) fun _ _ => by
        rw [e, Koszul.coef, AddSubmonoidClass.coe_finsetSum]
        exact _root_.sum_mem fun i _ => by split_ifs; exacts [zsmul_mem (𝔸.mem i) _, zero_mem _]
    simpa only [Far.Line.deltaRank, Far.Line.matRank, mrank, coef] using this
  rw [Far.Line.flaw_eq_sum_ranks, Far.Line.flaw_eq_sum_ranks]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show (O.axes 𝔸).h = 𝔸.h from rfl, size (good p), key p (p + 1) (fun _ => good p) (by rw [add_assoc, ← succ_nsmul]; exact good _) (add_sub_cancel_left ..),
    key (p - 1) p (fun l => ?_) (good p) (sub_sub_cancel ..)]
  obtain _ | p := p; exacts [by omega, by rw [succ_nsmul, ← add_assoc, add_sub_cancel_right]; exact good p]

open Grand.Limit (Divisors IsConvex)
open Free (act)
open Prime.Yoneda.NearSectionPair (Preserves commute_steady)
open Model.Over (Flat steady_mem)

variable {P α β : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {a b g : Deg H} {ε : ℝ} {E : Y.Sheaf H} {L : Flat fun _ => E.M}
  {s : Y.flat.Fn} [Fintype α] [Fintype β]

def IsRight (N : ∀ a, Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj a)) (a : Deg H) : Prop :=
  ∀ ⦃g : Deg H⦄, IsConvex g.1 → 0 ≤ g.1 → ∀ ε > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ex ((N (a + θ • g)).comap (act L a _ 1)) (N a) ≤ ε

variable (L) in
theorem eventually_coker (p : IsConvex a.1) (c : IsConvex g.1) (g0 : 0 ≤ g.1) (pos : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝[>] 0, ex ⊤ (act L a (a + θ • g) 1).range ≤ ε := by
  filter_upwards [(E.tendsto_thin p c).eventually_le_const pos, self_mem_nhdsWithin] with θ l (o : 0 < θ)
  replace l := (Model.Over.loss_le_thin (v := θ • g) (E.finite a) (E.finite _) (Y.all.one (smul_nonneg o.le g0)) isUnit_one).trans l
  have top (a) : dm (⊤ : Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj a)) = _ := dm_top_moved_eq_dim (.refl _) L a
  rw [Model.Over.loss_eq (E.finite _) (E.finite _)] at l
  rw [ex_of_le le_top, dim_range_eq_sub_dim_ker, dim_ker_act_one (g := θ • g) (Divisors.smul_mem o.le c) (smul_nonneg o.le g0), top, top]
  linarith [Model.reach_le_left (b := a + θ • g) (s := 1) (E.finite a)]

variable (L) in
structure Subquotient (J : Site ↪ Site) (near : (P → ℝ) → AddSubgroup Y.flat.Fn) where
  wide {D : P → ℝ} {s : Y.flat.Fn} : s ∈ near D → s ∈ Y.wideSec D
  mul {D D' : P → ℝ} {s t : Y.flat.Fn} : s ∈ near D → t ∈ near D' → s * t ∈ near (D + D')
  mem {D : P → ℝ} {s : Y.Ring} : s ∈ Y.all.sec D → left Y J s ∈ near D
  (K N : ∀ a, Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj a))
  good : Set (Deg H)
  round {a : Deg H} : a ∈ good → IsConvex a.1
  up {a g : Deg H} : a ∈ good → IsConvex g.1 → a + g ∈ good
  fixed {g : Deg H} {s : Y.flat.Fn} : s ∈ Y.wideSec g → Preserves K g s
  socle {a g : Deg H} {x : Fin (d + 1) → Subring.center Y.Ring} : IsConvex a.1 → IsConvex g.1 → Lat.Divides Y x g (d • g.1) →
    ∀ v, (∀ j, act L a (a + g) (Y.steady (x j)) v ∈ K _) → v ∈ K a
  keeps {a b : Deg H} {s : Y.flat.Fn} : b ∈ good → s ∈ near ↑(b - a) → N a ≤ (N b).comap (act L a b s)
  low {a : Deg H} : IsConvex a.1 → IsRight K a
  high {a : Deg H} : a ∈ good → IsRight N a

namespace Subquotient
variable {J : Site ↪ Site} {near} (Q : Subquotient L J near)

def tors (a : Deg H) : Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj a) :=
  ⨅ p : {p : Deg H × Subring.center Y.Ring // IsConvex (a + p.1).1 ∧ p.2.1 ∈ Y.all.sec p.1}, (Q.K (a + p.1.1)).comap (act L a _ (Y.steady p.1.2))

def gen (a : Deg H) := ⨆ p : {p : Deg H × _ // p.1 ∈ Q.good ∧ p.2 ∈ near ↑(a - p.1)}, (Q.N p.1.1).map (act L _ a p.1.2)

theorem exists_chart (Y : X.Over) (a : Deg H) : ∃ g : Deg H, IsConvex g.1 ∧ IsConvex (a + g).1 ∧ ∃ x : Fin (d + 1) → _, Lat.Divides Y x g (d • g.1) :=
  let ⟨n, c⟩ := (Tests.Space.eventually_convex a).exists; ⟨n • Tests.Space.polar H, nsmul_mem H.2 n, add_comm _ a ▸ c, Lat.exists_divides Y (nsmul_mem H.2 n)⟩

theorem mem_of_chart {x : Fin (d + 1) → _} (c : IsConvex g.1) (h : Lat.Divides Y x g (d • g.1)) {v} (k : ∀ j, act L a (a + g) (Y.steady (x j)) v ∈ Q.K _)
    (m : s ∈ Y.wideSec ↑(b - a)) : act L a b s v ∈ Q.tors b := (mem_iInf _).2 fun ⟨⟨e, y⟩, p, n⟩ => Q.socle p c h _ fun j => by
  have w := Y.wide.mul_mem_sub m (wide_step (steady_mem n) b)
  rw [Free.act_act L m (wide_step (steady_mem n) _), act_swap (steady_mem (h.mem j)) w (commute_steady ..)]
  exact (Q.fixed w).2 (add_sub_add_right_eq_sub ..) (k j)

theorem tors_le (m : s ∈ Y.wideSec ↑(b - a)) : Q.tors a ≤ (Q.tors b).comap (act L a b s) := fun _ k =>
  let ⟨g, c, p, x, h⟩ := exists_chart Y a; Q.mem_of_chart c h (fun j => (mem_iInf _).1 k ⟨(g, x j), p, h.mem j⟩) m

theorem tors_eq (c : IsConvex a.1) : Q.tors a = Q.K a := le_antisymm (fun v m => let ⟨g, k, p, x, h⟩ := exists_chart Y a
  Q.socle c k h v fun j => (mem_iInf _).1 m ⟨(g, x j), p, h.mem j⟩) (le_iInf fun p => (Q.fixed (steady_mem p.2.2)).2 (add_sub_cancel_left ..))

include Q in
theorem one (l : 0 ≤ g.1) : 1 ∈ near g := map_one (left Y J) ▸ Q.mem (Y.all.one l)

include Q in
theorem comp {c : Deg H} {t} (p : s ∈ near ↑(b - a)) (q : t ∈ near ↑(c - b)) : t * s ∈ near ↑(c - a) := sub_add_sub_cancel c b a ▸ Q.mul q p

theorem gen_le (m : s ∈ near ↑(b - a)) : Q.gen a ≤ (Q.gen b).comap (act L a b s) := iSup_le fun p => map_le_iff_le_comap.2 fun v k =>
  mem_iSup_of_mem ⟨(_, s * p.1.2), p.2.1, Q.comp p.2.2 m⟩ ⟨v, k, (Free.act_act L (Q.wide p.2.2) (Q.wide m) v).symm⟩

theorem gen_eq (m : a ∈ Q.good) : Q.gen a = Q.N a := le_antisymm (iSup_le fun p => map_le_iff_le_comap.2 (Q.keeps m p.2.2)) fun v k =>
  mem_iSup_of_mem ⟨(a, 1), m, Q.one (by simp)⟩ ⟨v, k, Free.act_one L v⟩

def Row (a : Deg H) : ModuleCat.{0} Y.flat.Cᵐᵒᵖ := .of _ ((Q.gen a).map (Q.tors a).mkQ)

instance (a) : Finite' Y.flat.C (Q.Row a) := inferInstanceAs (Finite' Y.flat.C ((Q.gen a).map (Q.tors a).mkQ))

def cls (a) : Q.gen a →ₗ[Y.flat.Cᵐᵒᵖ] Q.Row a := (Q.tors a).mkQ.submoduleMap _

theorem cls_onto (a) : Function.Surjective (Q.cls a) := LinearMap.submoduleMap_surjective _ _

open Classical in
def map (a b : Deg H) (s : Y.flat.Fn) : Q.Row a →ₗ[Y.flat.Cᵐᵒᵖ] Q.Row b :=
  if m : s ∈ near ↑(b - a) then (mapQ _ _ _ (Q.tors_le (Q.wide m))).restrict (Set.forall_mem_image.2 fun _ k => ⟨_, Q.gen_le m k, rfl⟩) else 0

theorem map_cls (m : s ∈ near ↑(b - a)) (v) : Q.map a b s (Q.cls a v) = Q.cls b ⟨_, Q.gen_le m v.2⟩ := by rw [map, dif_pos m]; rfl

theorem cls_zero {v} : Q.cls a v = 0 ↔ v.1 ∈ Q.tors a := Subtype.ext_iff.trans (Quotient.mk_eq_zero _)

attribute [irreducible] map

theorem rank_map (m : s ∈ near ↑(b - a)) : dm (Q.map a b s).range = ex (Q.gen a) ((Q.tors b).comap (act L a b s)) :=
  dm_range_eq_ex (Q.cls_onto a) (range_subtype _) fun v => (Eq.congr_left (Q.map_cls m v)).trans Q.cls_zero

theorem map_id (a) : Q.map a a 1 = .id :=
  LinearMap.ext ((Q.cls_onto a).forall.2 fun v => (Q.map_cls (Q.one (by simp)) v).trans (congrArg (Q.cls a) (Subtype.ext (Free.act_one L _))))

theorem len_row (a) : dm (Q.map a a 1).range = ex (Q.gen a) (Q.tors a) :=
  (Q.rank_map (Q.one (by simp))).trans (congrArg _ (Submodule.ext fun _ => by rw [Submodule.mem_comap, Free.act_one]))

theorem map_plus {t} (p : s ∈ near ↑(b - a)) (q : t ∈ near ↑(b - a)) : ∀ v, Q.map a b (s + t) v = Q.map a b s v + Q.map a b t v := (Q.cls_onto a).forall.2 fun v => by
  rw [Q.map_cls (add_mem p q), Q.map_cls p, Q.map_cls q, ← (Q.cls b).map_add]; exact congrArg (Q.cls b) (Subtype.ext (act_add (Q.wide p) (Q.wide q) v.1))

theorem map_times {c t} (p : s ∈ near ↑(b - a)) (q : t ∈ near ↑(c - b : Deg H)) : ∀ v, Q.map b c t (Q.map a b s v) = Q.map a c (t * s) v := (Q.cls_onto a).forall.2 fun v => by
  rw [Q.map_cls p, Q.map_cls q, Q.map_cls (Q.comp p q)]; exact congrArg (Q.cls c) (Subtype.ext (Free.act_act L (Q.wide p) (Q.wide q) v.1))

variable (c : IsConvex g.1) (g0 : 0 ≤ g.1)

include c g0 in
theorem eventually_kernel (a) (ε) (pos : ε > 0) : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ s ∈ Set.Ioc 0 t,
      dm (Q.map (a + s • g) (a + s • g) 1).range ≤ dm (Q.map (a + s • g) (a + t • g) 1).range + ε := by
    obtain ⟨⟨η, η0, lt⟩, e, k, p, x, div⟩ := And.intro (exists_pos_mul_lt pos (d + 1)) (exists_chart Y a)
    obtain ⟨δ, z, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 ((eventually_coker L p c g0 (half_pos η0)).and (Q.low p c g0 _ (half_pos η0)))
    filter_upwards [Ioc_mem_nhdsGT z] with t o s m
    have step (a : Deg H) : 1 ∈ near ↑(a + t • g - (a + s • g)) := Q.one (by rw [add_sub_add_left_eq_sub, ← sub_smul t s g]; exact smul_nonneg (sub_nonneg.2 m.2) g0)
    have first := Q.wide (Q.one (g := s • g) (smul_nonneg m.1.le g0))
    have key : ex ((Q.K (a + e + t • g)).comap (act L (a + e + s • g) _ 1)) (Q.K _) ≤ η := by
      refine (ex_mono le_rfl (map_le_iff_le_comap.2 ((Q.fixed first).2 (add_sub_cancel_left ..)))).trans ((ex_le_coker ..).trans
        ((add_le_add (h ⟨m.1, m.2.trans o.2⟩).1 ((ex_mono (fun v m => ?_) le_rfl).trans (h o).2)).trans_eq (add_halves η)))
      rwa [Submodule.mem_comap, Submodule.mem_comap, Free.act_act L (wide_step first _) (Q.wide (step _)), one_mul] at m
    rw [add_right_comm a e, add_right_comm a e] at key
    rw [len_row, Q.rank_map (step a)]
    refine (ex_triangle ..).trans (add_le_add le_rfl ((ex_mono (A' := ⨅ j, (Q.K (a + s • g + e)).comap (act L _ _ (Y.steady (x j)))) le_rfl fun v m =>
      Free.act_one L v ▸ Q.mem_of_chart k div ((mem_iInf _).1 m) (Y.wide.one_mem_sub _)).trans ((ex_iInf_le ..).trans
        ((Finset.sum_le_card_nsmul _ _ η fun j _ => ?_).trans (by simpa using lt.le)))))
    refine (ex_map ..).ge.trans ((ex_mono (map_le_iff_le_comap.2 fun v m => ?_) le_rfl).trans key)
    rw [Submodule.mem_comap, Submodule.mem_comap, ← act_swap (steady_mem (div.mem j)) (Q.wide (step a)) (commute_steady ..)]
    exact (mem_iInf _).1 m ⟨(e, x j), by rw [add_right_comm]; exact Divisors.add_mem p (Divisors.smul_mem o.1.le c), div.mem j⟩

abbrev early := earlyOf (K := Y.flat.C) (near := fun a : Deg H => near a) (g := g) Q.map Q.map_id Q.map_plus Q.map_times (fun l => Q.one (smul_nonneg l g0)) (Q.eventually_kernel c g0)

theorem isSteady (m : a ∈ Q.good) : (Q.early c g0).IsSteady a := tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (add_nonneg (RamanujanBound.len_nonneg _) (RamanujanBound.len_nonneg _)),
  fun ε pos => by
    have z : 0 < ε / 4 := by positivity
    filter_upwards [eventually_coker L (Q.round m) c g0 z, Q.low (Q.round m) c g0 _ z, Q.high m c g0 _ z, self_mem_nhdsWithin] with θ x y w (o : 0 < θ)
    have k := Q.up (g := θ • g) m (Divisors.smul_mem o.le c)
    refine (isoError_spaceMap (Q.map a (a + θ • g) 1)).trans_lt ?_
    rw [← Q.map_id a, ← Q.map_id, len_row, len_row, Q.rank_map (Q.one (by rw [add_sub_cancel_left]; exact smul_nonneg o.le g0)), Q.gen_eq m, Q.gen_eq k, Q.tors_eq (Q.round m), Q.tors_eq (Q.round k)]
    linarith [ex_triangle (Q.N a) ((Q.K _).comap (act L a (a + θ • g) 1)) (Q.K a), ex_triangle (Q.N _) ((Q.N a).map (act L a (a + θ • g) 1)) (Q.K _),
      ex_le_coker (act L a (a + θ • g) 1) (Q.N _) (Q.N a), ex_map (act L a (a + θ • g) 1) (Q.N a) (Q.K _)]⟩

def rank (a : α → Deg H) (b : β → Deg H) (s : α → β → Y.flat.Fn) : ℝ :=
  ex ((Submodule.pi .univ (Q.N <| a ·)).map (.pi fun j => ∑ i, act L (a i) (b j) (s i j) ∘ₗ .proj i)) (.pi .univ (Q.K <| b ·))

theorem rank_eq {a : α → Deg H} {b : β → Deg H} {s} (p : ∀ i, a i ∈ Q.good) (q : ∀ j, b j ∈ Q.good) (m : ∀ i j, s i j ∈ near ↑(b j - a i)) :
    RamanujanBound.rank (biproduct.matrix fun i j => spaceMap (Q.map (a i) (b j) (s i j))) = Q.rank a b s := by
  rw [rank_blocks, rank, ex_map]
  simp only [← Q.gen_eq (p _), ← Q.tors_eq (Q.round (q _))]
  refine dm_range_eq_ex_pi (Q.gen <| a ·) (Q.cls <| a ·) (Q.cls_onto <| a ·) fun v => funext_iff.trans (.trans (forall_congr' fun j => ?_) Set.mem_univ_pi.symm)
  simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Q.map_cls (m _ _), ← map_sum]
  exact Q.cls_zero.trans (by simp)

def lower : GradedSubmodules (moved J L) := subs Q.tors fun _ _ _ m => Q.tors_le (Q.wide (Q.mem m))

def upper : GradedSubmodules (moved J L) := subs Q.gen fun _ _ _ m => Q.gen_le (Q.mem m)

structure IsModule {R : Type} [Ring R] [BigLength R] (O : Finer.Over (Y.all.deg H)) (φ : O.B' →+* ℕ → Y.flat.Fn) (V : GrMod O.deg (Spaces R)) : Prop where
  kill (y : Axes.Form O.deg) : φ y.x = 0 → ∀ c, V.act c (c + y.g) y.x = 0
  rank {α β : Type} [Fintype α] [Fintype β] {a : α → Deg H} {b : β → Deg H} {x : α → β → O.B'} {s : α → β → Y.flat.Fn} : (∀ i, a i ∈ Q.good) → (∀ j, b j ∈ Q.good) →
    (∀ i j, x i j ∈ O.deg (b j - a i) ∧ s i j ∈ near ↑(b j - a i) ∧ φ (x i j) = fun _ => s i j) → mrank a b x V = Q.rank a b s

omit c g0 in
theorem exists_module {O : Finer.Over (Y.all.deg H)} {φ : O.B' →+* ℕ → Y.flat.Fn}
    (h : ∃ e : Deg H, 0 ≤ e.1 ∧ ∀ g, ∀ x ∈ O.deg g, ∀ᶠ ρ : ℕ in atTop, ∀ q : ℕ, φ x q ∈ near ↑(g + (ρ / (q + 1) : ℝ) • e)) (pos : 0 ≤ H.1) :
    ∃ (R : Type) (_ : Ring R) (_ : Algebra ℚ R) (_ : BigLength R) (V : GrMod O.deg (Spaces R)), Q.IsModule O φ V := by
  obtain ⟨e, z, h⟩ := h
  obtain ⟨n, c⟩ := (Tests.Space.eventually_convex e).exists
  obtain ⟨R, _, _, _, V, kill, rank⟩ := (Q.early c (add_nonneg (nsmul_nonneg pos n) z)).exists_module (𝒜 := O.deg) (φ := φ) fun g x m => (h g x m).mono fun ρ k q => by
    rw [smul_add, add_left_comm, ← one_mul (φ x q)]
    exact Q.mul (Q.one (g := (ρ / (q + 1) : ℝ) • n • Tests.Space.polar H) (smul_nonneg (by positivity) (nsmul_nonneg pos n))) (k q)
  exact ⟨R, _, inferInstance, _, V, fun y e _ => kill _ _ _ (by simpa using y.mem) e, fun p q k =>
    (rank _ _ _ _ (fun i => Q.isSteady _ _ (p i)) (fun j => Q.isSteady _ _ (q j)) k).trans (Q.rank_eq p q fun i j => (k i j).2.1)⟩

omit c g0 in
theorem IsModule.subquotient_koszulDefect_le {Q : Subquotient L J near} {R : Type} [Ring R] [BigLength R] {O φ} {V : GrMod _ (Spaces R)} (h : Q.IsModule O φ V)
    (old : ∀ g : Deg H, ∀ s ∈ Y.all.sec g, φ (O.hom (Y.all.of g s)) = fun _ => left Y J s) (𝔸 : Axes (Y.all.deg H) d) (c : IsConvex 𝔸.h.1) (m : a ∈ Q.good) :
    Robustness.Ranks.koszulHomologyLength₃ (O.axes 𝔸) V a ≤ submoduleKoszulLength 𝔸.cen 𝔸.h (GradedSubmodules.map (GradedSubmodules.proj Q.lower) Q.upper) a := by
  let Z := GradedSubmodules.map (GradedSubmodules.proj Q.lower) Q.upper
  have fin : HasLengths (GradedSubmodules.mod Z) := fun a => inferInstanceAs (Finite' Y.flat.C (Q.Row a))
  refine (defect_axes_eq_of_mrank_eq (Γ := Q.good) 𝔸 (fun n => Q.up m (nsmul_mem (S := cone H) c n)) fun a b x p q k => ?_).trans_le
    ((Prime.Split.koszulLength_spaces_le (M := GradedSubmodules.mod Z) 𝔸 (fin · |>.1) a).trans_eq ((koszulDefect_map_of_injective (z := 𝔸.cen) 𝔸.mem (GradedSubmodules.incl Z) (fun _ => Subtype.val_injective) ⊤ a).symm.trans
      (congrArg (submoduleKoszulLength _ _ · a) (GradedSubmodules.ext fun _ => map_subtype_top _))))
  choose s mem eq using fun i j => Tests.Filtration.exists_of (k i j)
  refine (h.rank p q fun i j => ⟨O.mem (k i j), Q.mem (mem i j), eq i j ▸ old _ _ (mem i j)⟩).trans ((Q.rank_eq p q fun i j => Q.mem (mem i j)).symm.trans
    (congrArg (fun f => RamanujanBound.rank (biproduct.matrix f)) (funext₂ fun i j => congrArg (spaceMap (V := Q.Row (a i)) (W := Q.Row (b j)))
      (LinearMap.ext (g := ((GradedSubmodules.mod Z).act (a i) (b j) (x i j)).hom) ((Q.cls_onto _).forall.2 fun v => ?_)))))
  refine (Q.map_cls (Q.mem (mem i j)) v).trans (.trans ?_ (congrArg (fun x => ((GradedSubmodules.mod Z).act (a i) (b j) x).hom (Q.cls (a i) v)) (eq i j)))
  exact Subtype.ext (congrArg (Q.tors _).mkQ congr($(moved_act J L (mem i j) (add_sub_cancel ..)) v.1).symm)

end Subquotient
end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
