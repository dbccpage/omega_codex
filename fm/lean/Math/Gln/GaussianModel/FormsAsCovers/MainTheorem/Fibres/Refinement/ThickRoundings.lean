import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.SubalgebraRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.ModuleRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.QuotientRoundings
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.LimitStability

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Filter Topology Products Products.Rough Finset
open Products.Rough.Remote (Agrees)
open Grand.Limit (Divisors IsConvex)
open Transport.Frame (rowsOf irreg)
open Language.Thick (coh)
open Prime.Split (sqMap len_sq rank_sq rank_sqMap part)
open scoped NNReal

attribute [local instance] Abelian.hasFiniteBiproducts

variable {P K : Type} [Divisors P] [OpField K] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {a h l o z z' : Deg H} {μ δ : ℝ} {ν : ℝ → ℝ}
  {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}

variable (M l μ ν) in
def HasModulus (n : ℕ) : Prop := ∀ c, IsConvex (c - l).1 → IsConvex (n • l - c).1 → ex ⊤ ((⊥ : GradedSubmodules M).1 c) ≤ μ ∧ ∀ δ ≥ (0 : ℝ), IsThin (⊥ : GradedSubmodules M) c (δ • l) (ν δ * μ)

theorem exists_grid_modulus {E : Y.Sheaf H} (J) (L : Model.Over.Flat fun _ => E.M) (x : IsLeg X z.1) (y : IsLeg X z'.1) (start : IsConvex a.1)
    (thick : Model.Over.AreUniformlyThick tripleUltrafilter.1 fun _ => E.M) (big : X.IsBig H) (n : ℕ) :
    ∃ μ > 0, ∃ ν, Tendsto ν (𝓝[>] 0) (𝓝 0) ∧ (∀ δ, δ ≤ ν δ) ∧ ∀ i j : ℕ, HasModulus (a + (2 ^ i • z + 2 ^ j • z')) (μ * (2 ^ i * 2 ^ j)) ν (moved J L) n := by
  have := E.plain.space
  have F : IsFree z z' (⊤ : GradedSubmodules (moved J L)) := ⟨moved_exact J L E.regular, by intros; trivial, by intros; trivial⟩
  obtain ⟨B, B0, area⟩ := exists_area x y start E
  obtain ⟨μ, lt⟩ := exists_gt ((d + 1 : ℝ) ^ (n * d + 1) * B * 4)
  have μ0 : 0 < μ := lt.trans_le' (by positivity)
  let h (i j : ℕ) := a + (2 ^ i • z + 2 ^ j • z')
  have row (i j) : IsConvex (h i j).1 := Divisors.add_mem start (Divisors.add_mem (x.nsmul _).isConvex (y.nsmul _).isConvex)
  have size {i j c} (lo : IsConvex (c - h i j).1) (hi : IsConvex (n • h i j - c).1) : ex ⊤ ((⊥ : GradedSubmodules (moved J L)).1 c) ≤ μ * (2 ^ i * 2 ^ j) := by
    have two (i : ℕ) : ((2 ^ i : ℕ) + 1 : ℝ) ≤ 2 * 2 ^ i := by push_cast; linarith [one_le_pow₀ (n := i) (one_le_two (α := ℝ))]
    grw [F.window (isKept_submodule ⊥) (row i j) lo hi, (ex_mono le_rfl bot_le).trans ((dm_top_moved_eq_dim J L _).trans_le (area _ _)), two, two, ← lt]; exact le_of_eq (by ring)
  let S (δ : ℝ) := {ε | 0 ≤ ε ∧ ∀ i j c, IsConvex (c - h i j).1 → IsConvex (n • h i j - c).1 → IsThin (⊥ : GradedSubmodules (moved J L)) c (δ • h i j) (ε * (μ * (2 ^ i * 2 ^ j)))}
  have some (δ) : (S δ).Nonempty := ⟨1, zero_le_one, fun _ _ _ lo hi _ _ _ => (ex_mono le_rfl le_sup_right).trans ((size lo hi).trans (one_mul _).ge)⟩
  refine ⟨μ, μ0, fun δ => max δ (sInf (S δ)), tendsto_order.2 ⟨fun _ l => eventually_mem_nhdsWithin.mono fun _ o => lt_max_of_lt_left (l.trans o), fun ε pos => ?_⟩,
    fun _ => le_max_left .., fun i j c lo hi => ⟨size lo hi, fun δ _ s mem unit => ?_⟩⟩
  · obtain ⟨η, η0, lt⟩ := exists_pos_mul_lt pos ((d + 1) ^ (n * d + 1))
    filter_upwards [Ioo_mem_nhdsGT pos, nhdsWithin_le_nhds (eventually_grid x y start thick big (⊥ : GradedSubmodules (moved J L)) (mul_pos η0 μ0))] with δ o thin
    exact max_lt o.2 (lt.trans_le' (csInf_le ⟨0, fun _ => And.left⟩ ⟨by positivity, fun i j c lo hi s m u => by
      grw [F.window (isKept_reached ⊥ _ s) (row i j) lo hi, thin i j s m u]; exact le_of_eq (by ring)⟩))
  have pos : 0 < μ * (2 ^ i * 2 ^ j) := by positivity
  exact (div_le_iff₀ pos).1 (le_max_of_le_right (le_csInf (some δ) fun ε o => (div_le_iff₀ pos).2 (o.2 i j c lo hi s mem unit)))

set_option maxHeartbeats 600000 in
theorem HasModulus.sheaf {E : Y.Sheaf H} [HasLengths E.M] {L : Model.Over.Flat fun _ => E.M} {n} (k : HasModulus l μ ν (moved (.refl _) L) n) (cv : IsConvex l.1) :
    HasModulus l μ ν E.M n := fun c lo hi => by
  have := E.plain.space
  obtain ⟨le, thin⟩ := k c lo hi
  have size (c) : dm (⊤ : Submodule Y.Cᵐᵒᵖ (E.M.obj c)) = Model.dim E.M c := by rw [Model.dim, Summit.Generic.elen_eq_top_bot, Transport.Frame.gauge_eq]; rfl
  refine ⟨(size c).trans_le ((dm_top_moved_eq_dim (.refl _) L c).ge.trans le), fun δ p s m u => ?_⟩
  have ker := dim_ker_act_moved (g := δ • l) (.refl _) L (Divisors.smul_mem p cv) m (c - δ • l)
  have e : mover Y (.refl _) s = s := funext fun k => Transport.move_id (s k)
  have co := Model.coker_eq (a := c - δ • l) (s := s) (E.finite c)
  rw [sub_add_cancel, e] at ker; rw [sub_sub_cancel] at co
  replace thin := (ex_mono le_rfl (sup_le le_rfl bot_le)).trans (thin δ p s m u)
  rw [ex_of_le le_top, dim_range_eq_sub_dim_ker, ker, dm_top_moved_eq_dim, dm_top_moved_eq_dim, sub_sub_cancel] at thin
  exact (ex_mono le_rfl le_sup_left).trans (co.trans_le thin)

variable [HasLengths M] [NeZero d] {U : GradedSubmodules M}

theorem defect_le_weight_of_agrees {E : (Y.all.axes H).Mod Kᵐᵒᵖ} {p : M ⟶ rowsOf E} (𝔸) [Transport.Same (Y.all.axes H) 𝔸] (k : ∀ n < d + 2, Agrees p (a + n • 𝔸.h) (U.1 _) δ) :
    Robustness.Ranks.koszulHomologyLength₃ 𝔸 (Prime.Split.sq ⊤ U) a ≤ 6 * Robustness.Ranks.weight d * δ := by
  obtain ⟨y, ry⟩ : ∃ y : Prime.Split.sq ⊤ (U ⊓ pre p ⊥) ⟶ coh 0 E, ∀ a, RamanujanBound.rank (y.app a) = dm (p.app a).hom.range := by
    refine ⟨Summit.Generic.spacesMap _ (Summit.Generic.hasRows_rowModule _) (Summit.Generic.Part.ι _ ≫ GrMod.homMk (E := (part (U ⊓ pre p ⊥)).quot) (F := rowsOf E)
      (fun a => ModuleCat.ofHom (Submodule.liftQ (U.1 a ⊓ _) (p.app a).hom inf_le_right)) fun a b s m => ?_) ≫ (Summit.Generic.pointRowsModuleIso _).inv, fun a => ?_⟩
    · rw [GrMod.mk'_act m]; exact ModuleCat.hom_ext (LinearMap.ext (Quot.ind (hom_act p s)))
    rw [GrMod.comp_app, rank_comp_mono, Summit.Generic.rank_spacesMap, GrMod.comp_app, Summit.Generic.Part.erank_ι, Transport.Frame.gauge_eq]
    exact congrArg dm ((Submodule.map_comp ..).symm.trans (Submodule.map_top (p.app a).hom))
  have key {a} (k : Agrees p a (U.1 a) δ) : isoError ((sqMap (le_refl ⊤) (inf_le_left (a := U) (b := pre p ⊥))).app a) ≤ 2 * δ ∧ isoError (y.app a) ≤ 2 * δ ∧ irreg E a ≤ 2 * δ := by
    obtain ⟨m, low, high⟩ := k
    have pos := (ex_nonneg ..).trans low
    rw [Remote.missed, cokerLen, ex_of_le le_top, length_top_rowModule] at m
    rw [ex_eq] at low high; rw [inf_comm] at high
    simp only [isoError_eq, rank_sqMap, len_sq, show ∀ a, (⊤ : GradedSubmodules M).1 a = ⊤ from fun _ => rfl, show (U ⊓ pre p ⊥).1 a = U.1 a ⊓ (p.app a).hom.ker from rfl]
    refine ⟨?_, ?_, ?_⟩ <;> linarith only [m, low, high, pos, ry a, ex_of_le (le_top (a := U.1 a)), ex_of_le (le_top (a := U.1 a ⊓ (p.app a).hom.ker)),
      dim_range_eq_sub_dim_ker (p.app a).hom, rank_le_tgt (y.app a), Transport.Frame.irreg_nonneg E a]
  grw [(Robustness.Ranks.defect_le_add_of_isoError_le _ fun n m => (key (k n m)).1).2, (Robustness.Ranks.defect_le_add_of_isoError_le y fun n m => (key (k n m)).2.1).1, Robustness.Ranks.defect_coh_le_sum_irreg,
    sum_le_card_nsmul _ _ _ fun n m => (key (k n (mem_range.1 m))).2.2]
  simp [Robustness.Ranks.weight]; linarith only

theorem defect_eq_of_mrank_eq {G B S B' S' R R' : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring B'] [SetLike S' B']
    [AddSubgroupClass S' B'] {ℬ : G → S'} [GradedRing ℬ] {r} {𝔸 : Axes 𝒜 r} {𝔹 : Axes ℬ r} [Ring R] [BigLength R] [Ring R'] [BigLength R'] (f : B →+* B') (deg : 𝔹.h = 𝔸.h)
    (same : ∀ i, 𝔹.x i = f (𝔸.x i)) {V : GrMod ℬ (GenericFibreTheory.Rational.Spaces R)} {W : GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R')} {Γ : Set G} {c} (good : ∀ n : ℕ, c + n • 𝔸.h ∈ Γ)
    (h : ∀ {α β : Type} [Fintype α] [Fintype β] (a : α → G) (b : β → G) (s), (∀ i, a i ∈ Γ) → (∀ j, b j ∈ Γ) → (∀ i j, s i j ∈ 𝒜 (b j - a i)) →
      mrank a b (fun i j => f (s i j)) V = mrank a b s W) : Robustness.Ranks.koszulHomologyLength₃ 𝔹 V c = Robustness.Ranks.koszulHomologyLength₃ 𝔸 W c := by
  have size {a} (m : a ∈ Γ) : RamanujanBound.len (V.obj a) = RamanujanBound.len (W.obj a) := by
    have := h (fun _ : Unit => a) (fun _ : Unit => a) (fun _ _ => 1) (fun _ => m) (fun _ => m) fun _ _ => (sub_self a).symm ▸ SetLike.one_mem_graded 𝒜
    rw [mrank, mrank, rank_unit, rank_unit, map_one, V.act_one, W.act_one] at this; simpa using this
  have coef (U T) : (Koszul.coef 𝔹.cen U T).1 = f (Koszul.coef 𝔸.cen U T).1 := by
    rw [Koszul.coef, Koszul.coef, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs; exacts [(congrArg (_ • ·) (same i)).trans (map_zsmul f _ (𝔸.x i)).symm, f.map_zero.symm]
  have key (p q : ℤ) {a b} (x : 0 ≤ p → a ∈ Γ) (y : b ∈ Γ) (e : b - a = 𝔸.h) : Far.Line.deltaRank 𝔹 V p q a b = Far.Line.deltaRank 𝔸 W p q a b := by
    have := h (fun _ : {T : Finset (Fin (r + 1)) // (T.card : ℤ) = p} => a) (fun _ : {T : Finset (Fin (r + 1)) // (T.card : ℤ) = q} => b) (fun T U => (Koszul.coef 𝔸.cen U.1 T.1).1) (fun T => x ((Int.natCast_nonneg _).trans_eq T.2))
      (fun _ => y) fun _ _ => by
        rw [e, Koszul.coef, AddSubmonoidClass.coe_finsetSum]
        exact _root_.sum_mem fun i _ => by split_ifs; exacts [zsmul_mem (𝔸.mem i) _, zero_mem _]
    simpa only [Far.Line.deltaRank, Far.Line.matRank, mrank, coef] using this
  rw [Far.Line.flaw_eq_sum_ranks, Far.Line.flaw_eq_sum_ranks]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [deg, size (good p), key p (p + 1) (fun _ => good p) (by rw [add_assoc, ← succ_nsmul]; exact good _) (add_sub_cancel_left ..),
    key (p - 1) p (fun l => ?_) (good p) (sub_sub_cancel ..)]
  obtain _ | p := p; exacts [by omega, by rw [succ_nsmul, ← add_assoc, add_sub_cancel_right]; exact good p]

variable {A R : Type} [Ring A] [Algebra ℚ A] [Ring R] [Algebra ℚ R] [BigLength R] {F : Tests.Filtration (convex P) d A}

variable (X l o μ ν) in
structure Side (V : GrMod (F.deg H) (GenericFibreTheory.Rational.Spaces R)) (n : ℕ) where
  Y : X.Over
  ring : Y.Ring →+* A
  mem {g : Deg H} {s : Y.Ring} : s ∈ Y.all.sec g → ring s ∈ F.sec g
  proper : (⟨.id _, ring, mem⟩ : Y.all.Map F H H).IsProper
  {K : Type}
  [field : OpField K]
  {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}
  [lengths : HasLengths M]
  U : GradedSubmodules M
  thin : HasModulus l μ ν M n
  ranks {α β : Type} [Fintype α] [Fintype β] (a : α → Deg H) (b : β → Deg H) (s : α → β → Y.all.Alg H) : (∀ i, IsConvex (a i - l).1) → (∀ j, IsConvex (b j - l).1) →
    (∀ i j, s i j ∈ Y.all.deg H (b j - a i)) → mrank a b ((⟨.id _, ring, mem⟩ : Y.all.Map F H H).alg <| s · ·) V = mrank a b s ((Prime.Split.sq ⊤ U).twist o)

attribute [instance] Side.field Side.lengths

variable {V : GrMod (F.deg H) (GenericFibreTheory.Rational.Spaces R)} {n : ℕ}

abbrev Side.map (S : Side X l o μ ν V n) : S.Y.all.Map F H H := ⟨.id _, S.ring, S.mem⟩

set_option maxHeartbeats 600000 in
theorem Side.thick (S : Side X l o μ ν V n) (start : IsConvex o.1) {c} (lo : IsConvex (c - l).1) (hi : IsConvex (n • l - (c + o)).1) : len (V.obj c) ≤ μ ∧
    ∀ ⦃a s δ⦄, 0 ≤ δ → IsConvex (a - l).1 → s ∈ S.Y.all.sec ↑(c - a) → IsUnit s → IsConvex (δ • l - (c - a)).1 →
      len (V.obj c) ≤ RamanujanBound.rank (V.act a c (S.map.alg (S.Y.all.of (c - a) s))) + ν δ * μ := by
  have rank {a s} (p : IsConvex (a - l).1) (m : s ∈ S.Y.all.deg H (c - a)) : RamanujanBound.rank (V.act a c (S.map.alg s)) = RamanujanBound.rank ((Prime.Split.sq ⊤ S.U).act (a + o) (c + o) s) := by
    have := S.ranks (fun _ : Unit => a) (fun _ : Unit => c) (fun _ _ => s) (fun _ => p) (fun _ => lo) fun _ _ => m
    rwa [mrank_unit, mrank_unit] at this
  have size := rank lo ((sub_self c).symm ▸ SetLike.one_mem_graded _)
  rw [map_one, GrMod.act_one, GrMod.act_one, rank_of_mono, rank_of_mono, len_sq] at size
  obtain ⟨le, thin⟩ := S.thin (c + o) (Lat.conv (Divisors.add_mem lo start) (add_sub_right_comm ..)) hi
  refine ⟨size.trans_le ((ex_mono le_top bot_le).trans le), fun a s δ δ0 p m u narrow => ?_⟩
  have k := (thin δ δ0).mono narrow s m u
  rw [reached, show c + o - (c - a) = a + o by abel] at k
  grw [size, rank p (Tests.Filtration.of_mem ..), rank_sq (by simpa using Tests.Filtration.of_mem (F := S.Y.all) (c - a) s), ← k, add_comm (G := ℝ)]
  have key (A B : Submodule S.Kᵐᵒᵖ (S.M.obj (c + o))) : ex ⊤ B ≤ ex ⊤ (A ⊔ ⊥) + ex A B := by
    rw [sup_bot_eq, ex_of_le le_top, ex_of_le le_top, ex_eq]; linarith [(ex_nonneg ..).trans_eq (ex_of_le (inf_le_right (a := A) (b := B)))]
  rw [show (⊤ : GradedSubmodules S.M).1 (a + o) = ⊤ from rfl, Submodule.map_top]
  exact key _ _

omit [Algebra ℚ R] in
theorem mrank_sp_of_ringHom {G B S B' S' α β : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring B'] [SetLike S' B']
    [AddSubgroupClass S' B'] {ℬ : G → S'} [GradedRing ℬ] [Fintype α] [Fintype β] {W : GrMod ℬ (ModuleCat.{0} R)} (f : B →+* B') (mem) (fin) (Z U : Summit.Generic.Part W) (fin')
    (Z' U' : Summit.Generic.Part (𝒜 := 𝒜) (W.restrict (.id G) f mem)) (x : Z'.row = Z.row) (y : U'.row = U.row) (o) {a : α → G} {b : β → G} {s : α → β → B}
    (m : ∀ i j, s i j ∈ 𝒜 (b j - a i)) : mrank a b (f <| s · ·) ((Z.sp U fin).twist o) = mrank a b s ((Z'.sp U' fin').twist o) := by
  obtain ⟨_, p⟩ := Z'; obtain ⟨_, q⟩ := U'
  dsimp only at x y; subst x y
  have key {a b s} (k : s ∈ 𝒜 (b - a)) : (Z.mod U).act a b (f s) = (Summit.Generic.Part.mod ⟨_, p⟩ ⟨_, q⟩).act a b s := by
    have l : f s ∈ ℬ (b - a) := mem _ _ k
    simp only [AddMonoidHom.mk'_apply, DirectSum.decompose_of_mem_same ℬ l, DirectSum.decompose_of_mem_same 𝒜 k]; rfl
  exact congrArg (RamanujanBound.rank <| Limits.biproduct.matrix ·) (funext₂ fun i j => ObjectProperty.hom_ext _ (congrArg (GenericFibreTheory.Rational.toQuot _).map
    (key (a := a i + o) (b := b j + o) (by simpa using m i j))))

theorem ranks_res {W : GrMod (F.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (fin : Rate.Fast.HasRows W) (Z : Summit.Generic.Part W) (ring mem) : letI φ : Y.all.Map F H H := ⟨.id _, ring, mem⟩
    ∀ [HasLengths (φ.res W)] (U : GradedSubmodules (φ.res W)), U.1 = Z.row → ∀ {α β : Type} [Fintype α] [Fintype β] (a : α → Deg H) (b : β → Deg H) (s), (∀ i j, s i j ∈ Y.all.deg H (b j - a i)) →
      mrank a b (φ.alg <| s · ·) ((Summit.Generic.Part.sp ⟨⊤, fun _ _ _ _ _ _ => trivial⟩ Z fin).twist o) = mrank a b s ((Prime.Split.sq ⊤ U).twist o) := by
  intro _ U e α β _ _ a b s m
  exact mrank_sp_of_ringHom (Tests.Filtration.Map.alg (⟨.id _, ring, mem⟩ : Y.all.Map F H H)) (Tests.Filtration.Map.alg_mem ⟨.id _, ring, mem⟩) fin _ Z (Prime.Split.hasRows _) (part ⊤) (part U) rfl e o m

set_option maxHeartbeats 800000 in
theorem eventually_sides (d : ℕ) [NeZero d] : ∀ᶠ N : ℕ in atTop, ∀ {P A R ι : Type} [Divisors P] [Ring A] [Algebra ℚ A] [Nontrivial A] [Ring R] [Algebra ℚ R] [BigLength R] {X : Summit.Model P d}
    {F : Tests.Filtration (convex P) d A} [F.IsWhole] {H} {V : GrMod (F.deg H) (GenericFibreTheory.Rational.Spaces R)} {l o μ η ν n} {c : ℝ≥0} (S : ι → Side X l o (μ / c) ν V (N + n)),
    Nonempty (Rate.Moves (F.deg H) .univ) → Transport.IsAmple (F.rich H) l → IsConvex o.1 → IsConvex (n • l - o).1 → 0 < c → (∀ δ, δ ≤ ν δ) →
    ∀ {i} {E : ((S i).Y.all.axes H).Mod (S i).Kᵐᵒᵖ} (p : (S i).M ⟶ rowsOf E), (∀ k ∈ Icc 1 (Summit.Generic.reach d + N + d + 2), Agrees p (k • l + o) ((S i).U.1 _) (η / c)) →
    ∃ χ : Deg H → ℝ, ∀ j, ∃ T : Strong.Rounded (S j).Y l (N * (6 * Robustness.Ranks.weight d * η)) (ν · * (2 * N * μ)), T.chi = χ ∧ T.c = c ∧
      Strong.SameRanks l T.V ((Transport.Frame.rowModuleFunctor _ _).obj ((Prime.Split.sq ⊤ (S j).U).twist o)) := by
  filter_upwards [eventually_rounded d]
  rintro N round P A R ι _ _ _ _ _ _ _ X F _ H V l o μ η ν n c S ⟨moves⟩ am start top c0 le i E p agrees
  have ample : Transport.IsAmple ((S i).Y.all.rich H) l := am
  obtain ⟨𝔸, x, old, deg, eq⟩ := Rough.exists_axes ample
  have central (k) : ∀ y, Commute ((S i).map.alg (𝔸.x k)) y := (eq k).2 ▸ (S i).proper.commute (eq k).1
  let 𝔹 := am.axesOf ((S i).map.alg <| 𝔸.x ·) (fun k => (S i).map.alg_mem l _ (by rw [(eq k).2]; exact Tests.Filtration.of_mem ..)) central
  have same : Transport.Same (F.axes H) 𝔹 := Transport.IsAmple.same (𝔸' := 𝔹) am fun k => Summit.Model.pow_mem_trans (S i).proper.commute_x ((F.axes H).central k)
    ((S i).proper.axes.noZero k) fun k => (old.1 k).imp fun _ m => by simpa only [Ideal.map_span, ← Set.range_comp, map_pow] using! Ideal.mem_map_of_mem (S i).map.alg m
  have ray {k : ℕ} (p : 1 ≤ k) : IsConvex (k • l - l).1 := show _ ∈ (F.rich H).nef by simpa using Robustness.Ranks.nef_sub am.nef p
  have thick (j) {c} (m : IsConvex (c - l).1 ∧ IsConvex (N • l - c).1) := (S j).thick start m.1 (Lat.conv (Divisors.add_mem m.2 top) (by ext; simp; ring))
  have flaws {k : ℕ} (a : 1 ≤ k) (b : k ≤ Summit.Generic.reach d + N + 1) : Robustness.Ranks.koszulHomologyLength₃ 𝔹 V (k • l) ≤ 6 * Robustness.Ranks.weight d * η / c := by
    rw [defect_eq_of_mrank_eq (𝔹 := 𝔹) (Γ := {c | IsConvex (c - l).1}) (S i).map.alg deg.symm (fun _ => rfl) (fun n => by rw [deg, ← add_smul]; exact ray (by omega)) (S i).ranks, Robustness.Hodge.koszulHomologyLength_twist, mul_div_assoc]
    exact defect_le_weight_of_agrees (p := p) _ fun n m => by rw [add_right_comm, deg, ← add_smul]; exact agrees _ (mem_Icc.2 (by omega))
  have units {a g s} {δ : ℝ} (p : IsConvex (a - l).1) (o : ∃ j, ∃ t ∈ Transport.injective (S j).Y H, (S j).map.alg t = s) (m : s ∈ F.deg H g) (δ0 : 0 ≤ δ) (narrow : IsConvex (δ • l - g).1)
      (row : IsConvex (a + g - l).1 ∧ IsConvex (N • l - (a + g)).1) : len (V.obj (a + g)) + 0 ≤ RamanujanBound.rank (V.act a (a + g) s) + ν δ * (μ / c) + 0 := by
    obtain ⟨j, _, ⟨h, t, sec, u, rfl⟩, rfl⟩ := o
    obtain rfl : h = g := DirectSum.degree_eq_of_mem_mem (F.deg H) ((S j).map.alg_mem h _ (Tests.Filtration.of_mem ..)) m fun z => (u.map (S j).ring).ne_zero <| by
      simpa [(S j).map.alg_of sec, Tests.Filtration.value_of ((S j).mem sec)] using congrArg F.value z
    simpa only [add_sub_cancel_left, add_zero] using (thick j row).2 δ0 p (by simpa only [add_sub_cancel_left]) u (by simpa only [add_sub_cancel_left])
  refine (@round P A R _ _ _ _ _ _ F H (F.rich H) _ same moves am {s | ∃ j, ∃ t ∈ Transport.injective (S j).Y H, (S j).map.alg t = s} μ _ ν c V c0 {
    le := fun _ => le _
    kill := fun _ m => m.elim
    thick := ⟨fun _ => 0, fun a m => ⟨⟨le_rfl, (add_zero _).trans_le (thick i m).1⟩, fun _ _ _ x y p d => units m.1 x y p d.2⟩⟩
    flaw := by
      intro a m n le
      obtain ⟨k, m, e⟩ : ∃ k ∈ Icc 1 (Summit.Generic.reach d + 1), (a : Deg H) = k • l :=
        m.elim (fun e => ⟨1, by simp, e.trans (one_smul ..).symm⟩) (.imp fun _ => .imp_left (Icc_subset_Icc_right (by omega) ·))
      rw [mem_Icc] at m
      exact le_of_eq_of_le (congrArg (Robustness.Ranks.koszulHomologyLength₃ 𝔹 V) ((congrArg (· + n • l) e).trans (add_smul ..).symm)) (flaws (by omega) (by omega)) }).imp fun χ k j => ?_
  obtain ⟨T, chi, weight, ranks⟩ := k (S j).ring (S j).mem (S j).proper fun s m => ⟨j, s, m, rfl⟩
  have row (a : Summit.Generic.window (Strong.bare (S j).Y H) l (Summit.Generic.reach d)) : IsConvex (a.1 - l).1 := by
    obtain ⟨_, n, m, rfl | ⟨_, ⟨⟩, _⟩⟩ := a; exact ray (mem_Icc.1 m).1
  exact ⟨T, chi, weight, fun a b s m => (ranks _ _ s m).trans ((congrArg _ ((S j).ranks _ _ s (row <| a ·) (row <| b ·) m)).trans (gauge_range_eq_rank ..).symm)⟩

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
