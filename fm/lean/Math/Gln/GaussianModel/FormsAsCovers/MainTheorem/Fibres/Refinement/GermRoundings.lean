import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.ThickRoundings
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.SubquotientRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.GeneratedSubmodule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.WideComplex

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Filter Topology Products Products.Rough Finset
open Products.Rough.Remote (Agrees)
open Grand.Limit (Divisors IsConvex)
open Prime.Ends (Wide nearSectionMul Lim)
open scoped NNReal

attribute [local instance] Abelian.hasFiniteBiproducts

variable {P K α β : Type} [Divisors P] [OpField K] [Fintype α] [Fintype β] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {l : Deg H} {μ : ℝ} {ν : ℝ → ℝ}

theorem mrank_sq {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] (U : GradedSubmodules M) (o) {a : α → Deg H} {b : β → Deg H} {s : α → β → Y.all.Alg H}
    (m : ∀ i j, s i j ∈ Y.all.deg H (b j - a i)) :
    mrank a b s ((Prime.Split.sq ⊤ U).twist o) = ex (Summit.Generic.matrix M (a · + o) (b · + o) s).range (.pi .univ (U.1 <| b · + o)) := by
  have fin (a) : Finite' K (((Prime.Split.part ⊤).mod (Prime.Split.part U)).obj a) := ⟨Summit.Generic.Part.finite_mod _ _ (Prime.Split.hasRows M) a⟩
  have e := Prime.rank_mod (Prime.Split.part ⊤) (Prime.Split.part U) (a · + o) (b · + o) (s := s) (by simpa only [add_sub_add_right_eq_sub] using m)
  rw [show Submodule.pi .univ ((Prime.Split.part (⊤ : GradedSubmodules M)).row <| a · + o) = ⊤ from Submodule.pi_top _, Submodule.map_top] at e
  exact (rank_blocks fun i j => (((Prime.Split.part ⊤).mod (Prime.Split.part U)).act (a i + o) (b j + o) (s i j)).hom).trans (congrArg ENNReal.toReal e)

theorem mrank_iso {M N : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] [HasLengths N] {U : GradedSubmodules M} {Z : GradedSubmodules N} (ψ : M ≅ N) (e : ∀ a, (U.1 a).map (ψ.hom.app a).hom = Z.1 a) (o)
    {a : α → Deg H} {b : β → Deg H} {s : α → β → Y.all.Alg H} (m : ∀ i j, s i j ∈ Y.all.deg H (b j - a i)) :
    mrank a b s ((Prime.Split.sq ⊤ Z).twist o) = mrank a b s ((Prime.Split.sq ⊤ U).twist o) := by
  let f {α : Type} (a : α → Deg H) := LinearEquiv.piCongrRight fun i => ((GrMod.eval _ _ (a i + o)).mapIso ψ).toLinearEquiv
  have comm : Summit.Generic.matrix N (a · + o) (b · + o) s ∘ₗ (f a).1 = (f b).1 ∘ₗ Summit.Generic.matrix M (a · + o) (b · + o) s :=
    LinearMap.ext fun v => funext fun j => by simp [f, Summit.Generic.matrix, hom_act]
  have pi : Submodule.pi .univ (Z.1 <| b · + o) = (Submodule.pi .univ (U.1 <| b · + o)).map (f b).1 := by
    simp only [← e]; exact SetLike.coe_injective (Set.piMap_image_univ_pi ..).symm
  rw [mrank_sq _ _ m, mrank_sq _ _ m, ← (f a).range_comp, comm, LinearMap.range_comp, pi]
  exact congrArg ENNReal.toReal (Rk.map_eq (f b).injective ..)

def MirrorsQuot [NeZero d] {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {η} (T : Strong.Rounded Y l η ν) (c : ℝ≥0) (U : GradedSubmodules M) (o : Deg H) : Prop :=
  Mirrors T c (Prime.Split.part ⊤) (Prime.Split.part U) o

theorem mirrors_of [NeZero d] {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] {U : GradedSubmodules M} {η o c} {T : Strong.Rounded Y l η ν} (e : T.c = c)
    (k : Strong.SameRanks l T.V ((Transport.Frame.rowModuleFunctor _ _).obj ((Prime.Split.sq ⊤ U).twist o))) : Mirrors T c (Prime.Split.part ⊤) (Prime.Split.part U) o := fun _ _ _ _ a b s m => by
  have r := Prime.rank_mod (Prime.Split.part ⊤) (Prime.Split.part U) (fun i => (a i).1 + o) (fun j => (b j).1 + o) (s := s) fun i j => (add_sub_add_right_eq_sub _ (a i).1 o).symm ▸ m i j
  rw [show Submodule.pi .univ (fun i => (Prime.Split.part (⊤ : GradedSubmodules M)).row ((a i).1 + o)) = ⊤ from Submodule.pi_top _, Submodule.map_top] at r
  refine congrArg₂ (fun (c : ℝ≥0) x => (c : ENNReal) * x) e ((k a b s m).trans ?_)
  conv_lhs => rw [gauge_range_eq_rank, mrank_sq _ _ m]
  rw [Transport.Frame.gauge_eq]
  exact (ENNReal.ofReal_toReal (Rk.ne_top (M := ∀ j, M.obj ((b j).1 + o)) _ _)).trans r.symm

variable {V : Wide Y H} [fin : ∀ a, Finite' Y.flat.C (V.obj a)]

instance {Y' : X.Over} (f : Y'.all.Map Y.wide H H) : HasLengths (f.res V) := fun _ => fin _

theorem HasModulus.lim {M : Y.Mod H} [HasLengths M] {n} (k : HasModulus l μ ν M n) (A : Lim M V) (J) : HasModulus l μ ν ((leftMap Y H J).res V) n := fun c lo hi => by
  have range {a s} (m : s ∈ Y.all.sec ↑(c - a)) : dm (nearSectionMul V a c (Y.steady s)).range = dm (M.act a c (Y.all.of (c - a) s)).hom.range := by
    have t := A.tendsto_len (p := fun _ => .id) (Q := fun _ => .id) (a := fun _ : Unit => a) (b := fun _ : Unit => c) (fun _ _ => rfl) (s := fun _ _ _ => s) (fun _ _ _ => m)
      fun _ _ => Model.Over.steady_mem m
    exact .trans (Prime.Yoneda.len_congr (.symm (.funUnique Unit _ _)) (.symm (.funUnique Unit _ _)) fun _ => by ext; simp [Prime.Ends.nearSectionBlockMap_apply]; rfl)
      ((tendsto_nhds_unique t tendsto_const_nhds).trans (Prime.Yoneda.len_congr (.funUnique Unit _ _) (.funUnique Unit _ _) fun _ => by simp [Prime.Ends.sectionBlockMap]))
  have size := range (a := c) (Y.all.one (by simp))
  rw [map_one, Prime.Ends.wideMul_self_one, sub_self, Tests.Filtration.of_one, GrMod.act_one, ModuleCat.hom_id, Module.End.one_eq_id, LinearMap.range_id, LinearMap.range_id] at size
  refine ⟨size.trans_le (k c lo hi).1, fun δ p s m u => le_trans ((ex_mono le_rfl le_sup_left).trans ?_)
    ((ex_mono le_rfl (sup_le le_rfl bot_le)).trans ((k c lo hi).2 δ p _ (mover_mem J m) (u.map (mover Y J))))⟩
  have e := range (a := c - δ • l) (s := mover Y J s) (by rw [sub_sub_cancel]; exact mover_mem J m)
  rw [nearSectionMul, sub_sub_cancel] at e
  rw [ex_of_le le_top, ex_of_le le_top, ← size, ← e, GrMod.restrict_act _ _ _ _ (show Y.all.of (δ • l) s ∈ Y.all.deg H (c - (c - δ • l)) by
    rw [sub_sub_cancel]; exact Tests.Filtration.of_mem ..), (leftMap Y H J).alg_of m]; rfl

theorem Side.pair [NeZero d] {A R : Type} [Ring A] [Algebra ℚ A] [Ring R] [Algebra ℚ R] [BigLength R] {F : Tests.Filtration (convex P) d A} {V : GrMod (F.deg H) (GenericFibreTheory.Rational.Spaces R)}
    {o n η ω c} (S S' : Side X l o μ ν V n) {χ} (k : ∀ i : Bool, ∃ T : Strong.Rounded (cond i S S').Y l η ω, T.chi = χ ∧ T.c = c ∧
      Strong.SameRanks l T.V ((Transport.Frame.rowModuleFunctor _ _).obj ((Prime.Split.sq ⊤ (cond i S S').U).twist o))) :
    ∃ (T : Strong.Rounded S.Y l η ω) (T' : Strong.Rounded S'.Y l η ω), T.chi = T'.chi ∧ MirrorsQuot T c S.U o ∧
      T'.c = c ∧ Strong.SameRanks l T'.V ((Transport.Frame.rowModuleFunctor _ _).obj ((Prime.Split.sq ⊤ S'.U).twist o)) := by
  let good (S : Side X l o μ ν V n) := ∃ T : Strong.Rounded S.Y l η ω, T.chi = χ ∧ T.c = c ∧ Strong.SameRanks l T.V ((Transport.Frame.rowModuleFunctor _ _).obj ((Prime.Split.sq ⊤ S.U).twist o))
  obtain ⟨⟨T, x, y, z⟩, T', x', rest⟩ := And.intro (Eq.subst (motive := good) (Bool.cond_true (a := S) (b := S')) (k true)) (Eq.subst (motive := good) (Bool.cond_false (a := S) (b := S')) (k false))
  exact ⟨T, T', x.trans x'.symm, mirrors_of y z, rest⟩

set_option maxHeartbeats 800000 in
theorem eventually_germ (d : ℕ) [NeZero d] : ∀ᶠ N : ℕ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {W : Wide Y H} [∀ a, Finite' Y.flat.C (W.obj a)]
    (Z : Summit.Generic.Part W) (U : GradedSubmodules ((Y.constantSectionMap H).res W)) (U' : GradedSubmodules ((Y.flatMap H).res W)) {l o μ η ν n} {c : ℝ≥0}, U.1 = Z.row → U'.1 = Z.row →
    Transport.IsAmple (Y.all.rich H) l → IsConvex o.1 → IsConvex (n • l - o).1 → 0 < c → (∀ δ, δ ≤ ν δ) → HasModulus l (μ / c) ν ((Y.constantSectionMap H).res W) (N + n) →
    ∀ {M : Y.flat.Mod H} [HasLengths M] (S : GradedSubmodules M) (ψ : M ≅ (Y.flatMap H).res W), (∀ a, (S.1 a).map (ψ.hom.app a).hom = U'.1 a) → HasModulus l (μ / c) ν M (N + n) →
    ∀ {E : Y.flat.Cx H} (p : M ⟶ Transport.Frame.rowsOf E), (∀ k ∈ Icc 1 (Summit.Generic.reach d + N + d + 2), Agrees p (k • l + o) (S.1 _) (η / c)) →
    ∃ (T : Strong.Rounded Y l (N * (6 * Robustness.Ranks.weight d * η)) (ν · * (2 * N * μ))) (T' : Strong.Rounded Y.flat l (N * (6 * Robustness.Ranks.weight d * η)) (ν · * (2 * N * μ))),
      T.chi = T'.chi ∧ MirrorsQuot T c U o ∧
        T'.c = c ∧ Strong.SameRanks l T'.V ((Transport.Frame.rowModuleFunctor _ _).obj ((Prime.Split.sq ⊤ S).twist o)) := by
  filter_upwards [eventually_sides d]
  intro N sides P _ X Y H W fin Z U U' l o μ η ν n c e e' am start top c0 le old M _ S ψ same flat E p agrees
  have rows : Rate.Fast.HasRows W := Prime.Split.hasRows ((Y.constantSectionMap H).res W)
  obtain ⟨V, x⟩ : ∃ V, V = (Summit.Generic.Part.sp ⟨⊤, fun _ _ _ _ _ _ => trivial⟩ Z rows).twist o := ⟨_, rfl⟩
  let A : Side X l o (μ / c) ν V (N + n) := .mk Y Y.steady Model.Over.steady_mem (Y.isProper_constantSectionMap H) (M := (Y.constantSectionMap H).res W) U old
    fun a b s _ _ => by rw [x]; exact ranks_res (Y := Y) rows Z Y.steady Model.Over.steady_mem U e a b s
  let B : Side X l o (μ / c) ν V (N + n) := .mk Y.flat Y.flat.fn Model.Over.fn_mem_wideSec (Y.isProper_flat H) (M := M) S flat
    fun a b s _ _ m => by rw [x, ← mrank_iso ψ same o m]; exact ranks_res (Y := Y.flat) rows Z Y.flat.fn Model.Over.fn_mem_wideSec U' e' a b s m
  obtain ⟨χ, k⟩ := sides (F := Y.wide) (V := V) (fun i : Bool => cond i A B) ⟨Robustness.Link.Wide.moves ..⟩ am start top c0 le (i := false) (E := E) p agrees
  exact A.pair B k

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
