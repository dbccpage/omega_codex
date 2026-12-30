import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.FramedSpaces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.ConstantExtension.ThickModuleMatrices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.SectionMaps
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Quotient

set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Near

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Finset Filter Topology Model Model.Over Matrix Second

section

variable {G B S R α : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R]
  {M : GrMod 𝒜 (ModuleCat.{0} R)} {t : α → G} {r : ℕ} {𝔸 : Axes 𝒜 r}

theorem Second.erank_twists [BigLength R] [Fintype α] (a b x) : erank ((twists M t).act a b x) = ∑ i, erank (M.act (a + t i) (b + t i) x) := by
  rw [erank, show LinearMap.range _ = .pi .univ fun i => (M.act (a + t i) (b + t i) x).hom.range from
    SetLike.ext' (Set.range_piMap fun i => M.act (a + t i) (b + t i) x), FormsAsCovers.Near.Lift.mlen_pi_eq_sum .univ _ (by simp)]
  rfl

theorem Second.isExactAt_twists {g} (h : ∀ i, IsExactAt 𝔸 (M.twist (t i)) g) : IsExactAt 𝔸 (twists M t) g := fun v => by
  have e (v T i) : koszul 𝔸 (twists M t) (g + #· • 𝔸.h) v T i = koszul 𝔸 (M.twist (t i)) (g + #· • 𝔸.h) (v · i) T := by
    rw [block_apply, block_apply, Finset.sum_apply]; rfl
  refine ⟨fun z => ?_, fun ⟨w, k⟩ => k ▸ koszul_koszul w⟩
  choose w k using fun i => (h i (v · i)).1 (funext fun T => (e v T i).symm.trans (congrFun₂ z T i))
  exact ⟨fun T i => w i T, funext₂ fun T i => (e ..).trans (congrFun (k i) T)⟩

end

variable {P α : Type} [Divisors P] [Fintype α] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M N : Y.Mod H} {t : α → Deg H} {a b : Deg H} {s : Y.Ring}

local notation "𝐡" => Tests.Space.polar H

namespace Second

theorem reach_twists (fin : ∀ a, elen (M.obj a) ≠ ⊤) (a b s) : reach (twists M t) a b s = ∑ i, reach M (a + t i) (b + t i) s := by
  simp only [Model.reach, add_sub_add_right_eq_sub]
  rw [← ENNReal.toReal_sum fun i _ => Rk_range_ne_top (fin _) _, ← Rk.top_bot_subtype]
  exact congrArg _ ((erank_twists (M := M) (t := t) a b _).trans (sum_congr rfl fun _ _ => Rk.top_bot_subtype _))

theorem dim_twists (fin : ∀ a, elen (M.obj a) ≠ ⊤) (a) : dim (twists M t) a = ∑ i, dim M (a + t i) := by simp only [← reach_one, reach_twists fin]

variable (M) in
structure Tidy : Prop where
  steady {h : Deg H} : IsConvex h.1 → IsSteady M h
  thick : AreUniformlyThick tripleUltrafilter.1 fun _ => M
  regular : Over.IsRegular M

namespace Tidy

variable (h : Tidy M)

include h

theorem plain : IsPlain M := (h.steady (h := 𝐡) H.2).plain

theorem finite (a) : elen (M.obj a) ≠ ⊤ := (h.plain.isOver a).finite

abbrev sheaf : Y.Sheaf H := ⟨M, h.plain, h.regular, h.regular.thick h.finite fun ε p => (eventually_mem_nhdsWithin.and ((h.steady (h := 𝐡) H.2).2 𝐡 ε p)).exists⟩

theorem shown : Nonempty (Shown M) := nonempty_shown (E := h.sheaf) (f := 𝟙 M) ⟨fun _ _ => IsIso.id _, h.steady, h.thick, id⟩

protected theorem spread : Tidy (Over.spread M) := by
  refine ⟨fun c => ⟨h.plain.spread, fun a ε p => ((h.steady c).2 a ε p).mono fun _ => .spread, by simpa only [dim_spread] using (h.steady c).3⟩,
    fun a ε p => (h.thick a ε p).imp fun δ k => ⟨k.1, k.2.mono fun _ k θ o s m l => ?_⟩, h.regular.spread⟩
  rw [loss_eq (h.plain.spread.isOver _).finite (h.plain.spread.isOver _).finite, dim_spread, dim_spread, reach_spread (by rwa [sub_sub_cancel]), ← loss_eq (h.finite _) (h.finite _)]
  exact k θ o _ (toEven_mem m) (by rwa [fn_toEven, RamanujanBound.norm_ringHom])

protected theorem twists (c : ∀ i, IsConvex (t i).1) : Tidy (Second.twists M t) := by
  have plain : IsPlain (Second.twists M t) := ⟨fun _ => have := h.plain.space; inferInstanceAs (IsLat _ (∀ _, _)), fun a => by
    obtain ⟨A⟩ := h.shown
    let e := Fintype.equivFin (Σ i, Fin (A.n (a + t i)))
    refine ⟨_, .pi fun p => LinearMap.proj (φ := fun _ => Y.C) (e.symm p).2 ∘ₗ A.ι _ ∘ₗ .proj (φ := fun i => M.obj (a + t i)) (e.symm p).1, ?_,
      fun c v => funext fun p => congrFun (congr(A.ι _ ($(Over.Sheaf.mul_twist (a := a) (b := a) (g := t (e.symm p).1) M (Y.const c)) (v _))).trans (A.even _ c (v _))) _⟩
    rw [LinearMap.ker_eq_bot.2 fun v w k => funext fun i => A.injective _ (funext fun j =>
      (e.symm.surjective.forall (p := fun p => A.ι _ (v p.1) p.2 = A.ι _ (w p.1) p.2)).2 (congrFun k) ⟨i, j⟩)]
    simp⟩
  have small {ε : ℝ} (p : 0 < ε) : ∃ η > 0, ∑ _i : α, η ≤ ε := (exists_pos_mul_lt p (Fintype.card α)).imp fun _ k => ⟨k.1, by simpa using k.2.le⟩
  refine ⟨fun {g} k => ⟨plain, fun a ε p => ?_, ?_⟩, fun a ε p => ?_, fun g k => ?_⟩
  · obtain ⟨η, p, l⟩ := small p
    filter_upwards [eventually_all.2 fun i => (h.steady k).2 (a + t i) η p] with δ k s m u
    grw [dim_twists h.finite, reach_twists h.finite, ← l, ← sum_add_distrib]
    exact sum_le_sum fun i _ => add_right_comm a (t i) _ ▸ k i s m u
  · simp only [dim_twists h.finite, add_right_comm g _ (t _)]
    exact tendsto_finsetSum _ fun i _ => (h.steady (h := g + t i) (Divisors.add_mem k (c i))).3
  · obtain ⟨η, p, l⟩ := small p
    choose δ pos k using fun i => h.thick (a + t i) η p
    obtain ⟨τ, z, le⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 fun i => Ioo_mem_nhdsGT (pos i))).exists
    refine ⟨τ, z, (eventually_all.2 k).mono fun _ k θ o s m u => ?_⟩
    grw [loss_eq (plain.isOver _).finite (plain.isOver _).finite, dim_twists h.finite, dim_twists h.finite, reach_twists h.finite, ← l, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← loss_eq (h.finite _) (h.finite _), sub_add_eq_add_sub]
    exact k i θ ⟨o.1, o.2.trans (le i).2.le⟩ s m (by linarith [(le i).2])
  · simpa only [zero_smul, add_zero] using (good_iff_exact (𝔸 := Y.all.axes H) (g := g)).2 (fun n => isExactAt_twists (M := M) (t := t) fun i =>
      good_iff_exact.1 ((h.sheaf.twist (t i) (c i)).regular.ray k) n) 0

end Tidy

variable (Y) in
def regroupRingHom : Y.C →+* Y.C := MulSemiringAction.toRingHom 𝔖 Y.C regroup

theorem regroupRingHom_ev (c) : regroupRingHom Y (ev (ev c)) = ev c := (regroup_smul c).1

end Second

namespace Shown

variable (A : Shown M) (B : Shown N)

theorem exists_back (a) : ∃ f : _ →ₗ[Y.Cᵐᵒᵖ] M.obj a, ∀ ξ, A.ι a (f ξ) = A.R.act a a 1 *ᵥ ξ := by
  obtain ⟨g, -, e⟩ := A.exists_columns a
  refine ⟨WildTensorProduct.comb _ g, fun ξ => funext fun i => ?_⟩
  simp [WildTensorProduct.comb_apply, mulVec, dotProduct, e (Y.all.one_mem_sub a), Over.mul, Tests.Filtration.of_one]

abbrev frame (a) : Second.Frame Y.C (M.obj a) := ⟨Fin (A.n a), A.ι a, (A.exists_back a).choose, fun v =>
  A.injective a (((A.exists_back a).choose_spec _).trans ((A.of.shows a).fix v))⟩

theorem mat_mul (m : s ∈ Y.all.sec ↑(b - a)) : (A.frame a).mat (A.frame b) (Over.mul M a b s).hom = A.R.act a b s := mulVec_ext fun ξ =>
  (Frame.mat_apply ..).trans ((A.of.comm m _).symm.trans ((congrArg _ ((A.exists_back a).choose_spec ξ)).trans (by rw [mulVec_mulVec, A.R.mul_one m])))

theorem mat_id : (A.frame a).mat (A.frame a) .id = A.R.act a a 1 := by rw [← A.mat_mul (Y.all.one_mem_sub a)]; simp [Over.mul, Tests.Filtration.of_one]

theorem lies_mat {u : M.obj a →ₗ[Y.Cᵐᵒᵖ] N.obj b} (h : ∀ c v, u (Over.mul M a a (Y.toEven (Y.const c)) v) = Over.mul N b b (Y.toEven (Y.const c)) (u v)) (i j) :
    Lies (.range GaussianFoundations.TestsBoundedBy.odd) (regroupRingHom Y ((A.frame a).mat (B.frame b) u i j)) := by
  refine (Transport.Seeds.lies_of_commute Set.countable_empty ((UltraPower.mk_surjective late).forall.2 fun c _ => ?_)).mono (by simp)
  rw [← regroupRingHom_ev (Y := Y)]; refine .map ?_ _
  have even {M : Y.Mod H} (A : Shown M) (a v) : A.ι a (Over.mul M a a (Y.toEven (Y.const c)) v) = ev (ev (UltraPower.mk late c)) • A.ι a v := by
    rw [show Y.toEven (Y.const c) = Y.const (ev <| c ·) from funext fun n => (map_ev ..).symm, A.even, ← ev_mk]
  generalize ev (UltraPower.mk late c) = x at *
  have back (ξ) : (A.frame a).back (ev x • ξ) = Over.mul M a a (Y.toEven (Y.const c)) ((A.frame a).back ξ) := A.injective a <| by
    rw [even, (A.exists_back a).choose_spec, (A.exists_back a).choose_spec, odd_mulVec (A.odd a)]
  have key (ξ) : (A.frame a).mat (B.frame b) u *ᵥ (ev x • ξ) = ev x • (A.frame a).mat (B.frame b) u *ᵥ ξ := by rw [Frame.mat_apply, Frame.mat_apply, back, h]; exact even ..
  simpa [-Frame.mat_apply, ← Pi.single_smul'] using! congrFun (key (Pi.single j 1)) i

abbrev spread (h : Tidy M) : Shown (Over.spread M) :=
  let ι (a) : (Over.spread M).obj a →ₗ[Y.Cᵐᵒᵖ] Fin (A.n a) → Y.C :=
    ⟨⟨fun v => regroup • A.ι a (unspread M a v), by simp⟩, MulOpposite.op_surjective.forall.2 fun c v => funext fun j => by simp [unspread_smul]⟩
  have mul {m n} (x : Matrix (Fin m) (Fin n) Y.C) (v) : x.map (regroupRingHom Y) *ᵥ (regroup • v) = regroup • (x *ᵥ v) := funext fun i => ((regroupRingHom Y).map_mulVec x v i).symm
  { n := A.n
    R := ⟨fun a b s => (A.R.act a b (Y.toEven s)).map (regroupRingHom Y), fun p q => by rw [map_add, A.R.add (toEven_mem p) (toEven_mem q), Matrix.map_add _ (map_add _)],
      fun p q => by rw [map_mul, ← A.R.mul (toEven_mem p) (toEven_mem q), Matrix.map_mul]⟩
    ι
    of := ⟨fun a => ⟨by rw [LinearMap.ker_eq_bot (f := ι a) |>.2 ((MulAction.injective regroup).comp ((A.injective a).comp (unspread M a).injective))]; simp,
      fun v => (mul ..).trans (congrArg _ (by rw [map_one]; exact (A.of.shows a).fix _)), Rk.eq_zero <| by
        rintro _ ⟨ξ, rfl⟩
        obtain ⟨ξ, rfl⟩ := MulAction.surjective regroup ξ
        refine ⟨(A.frame a).back ξ, .trans ?_ (mul ..).symm⟩
        rw [map_one]; exact congrArg (regroup • ·) ((A.exists_back a).choose_spec ξ)⟩,
      fun m v => (mul ..).trans (congrArg _ ((A.of.comm (toEven_mem m) _).trans (congrArg _ (unspread_mul M m v).symm)))⟩
    even a c v := funext fun j => show regroup • A.ι a (unspread M a _) j = _ * regroup • _ by
      rw [unspread_mul M (const_mem_sub c a), show Y.toEven (Y.const c) = Y.const (ev <| c ·) from funext fun n => (map_ev ..).symm, A.even, ← ev_mk, Pi.smul_apply,
        smul_eq_mul, smul_mul', (regroup_smul _).1]
    odd a i j := show Lies _ (regroupRingHom Y (A.R.act a a (Y.toEven 1) i j)) by rw [map_one, ← A.mat_id]; exact A.lies_mat A (fun _ _ => rfl) i j
    steady := h.spread.steady H.2
    thick := h.spread.thick }

end Shown

end FormsAsCovers.Summit.Near
