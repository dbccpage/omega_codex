import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.SmoothStage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.RoundingCompatibility

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Term
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Model Model.Over
open FormsAsCovers.Summit.Prime.Ends
open Yoneda (len)
open Interior (Sect)

variable {P α β R ρ : Type} [Limit.Divisors P] [Fintype α] [Fintype β] [Fintype ρ] [DecidableEq ρ] [OpField R] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H}
  (σ : Sect Y H) {a : α → Deg H} {b : β → Deg H} {s : β → α → Y.Ring}

abbrev mixed (s : Y.Ring) : Y.Ring := Fibres.Finer.FibreRefinement.mover Y TestsBoundedBy.odd σ.s * Y.toEven s

theorem odd_mem (b : Deg H) : Fibres.Finer.FibreRefinement.mover Y TestsBoundedBy.odd σ.s ∈ Y.all.sec ↑(b + σ.e - b) := by
  obtain ⟨g, e⟩ := exists_move_on TestsBoundedBy.odd (Set.countable_range σ.s)
  rw [add_sub_cancel_left, show Fibres.Finer.FibreRefinement.mover Y TestsBoundedBy.odd σ.s = g • σ.s from funext fun n => e _ ⟨n, rfl⟩]; exact Y.hasSwaps.copy g σ.mem

theorem odd_ranks (S : Interior.Odd M) (m : ∀ j i, s j i ∈ Y.all.sec ↑(b j - a i)) :
    (Rk (Model.block M a b fun j i => Y.all.of (b j - a i) (s j i)).range (.pi .univ ((S.ker σ).1 <| b ·))).toReal =
      blockRank M a (b · + σ.e) fun j i => Y.all.of (b j + σ.e - a i) (mixed σ (s j i)) := by
  obtain ⟨N, plain, rfl, e⟩ := S.source
  rw [Interior.isMultiple_spread plain, one_mul, show Submodule.pi .univ ((S.ker σ).1 <| b ·) = (LinearMap.piMap fun j => S.app σ.s (b j) (b j + σ.e)).ker from
    SetLike.ext fun _ => Set.mem_univ_pi.trans funext_iff.symm, ← Rk.map_bot, ← LinearMap.range_comp, eq_of_heq e]
  refine congrArg ENNReal.toReal (Free.Rk_transport (MulSemiringAction.toRingEquiv _ Y.C regroup⁻¹) (.piCongrRight fun j => unspread N (b j + σ.e)) (fun _ _ => rfl)
    (fun _ => exists_congr fun v => Eq.congr_left (funext fun j => ?_)) fun _ => by exact .rfl).symm
  refine (LinearMap.sum_apply ..).trans (.symm (((congrArg (Over.mul N (b j) (b j + σ.e) (Fibres.Finer.FibreRefinement.mover Y TestsBoundedBy.odd σ.s)).hom
    (LinearMap.sum_apply (M₂ := (Model.Over.spread N).obj (b j)) ..)).trans (map_sum ..)).trans (Finset.sum_congr rfl fun i _ => ?_)))
  exact (congrArg _ (unspread_mul N (m j i) (v i))).trans (Over.mul_mul (M := N) (toEven_mem (m j i)) (odd_mem σ _) _)

variable {V : Wide Y H} [∀ a, IsLat Y.flat.C (V.obj a)] (K : ∀ a, Submodule Y.flat.Cᵐᵒᵖ (V.obj a))

abbrev kernel (a : Deg H) := (K (a + σ.e)).comap (nearSectionMul V a (a + σ.e) (od (Y.steady σ.s)))

variable {K} {N : Products.GradedSubmodules M} {J : Lim M V}

set_option maxHeartbeats 800000 in
theorem rankMod_kernel (taut : IsTaut M) (fills : ∀ a, J.Fills (N.1 a) (K a)) (m : ∀ j i, s j i ∈ Y.all.sec ↑(b j - a i)) :
    Strong.rankMod (kernel σ K) TestsBoundedBy.even a b (Y.steady <| s · ·) = blockRank (Products.GradedSubmodules.quot N) a (b · + σ.e) fun j i => Y.all.of (b j + σ.e - a i) (mixed σ (s j i)) := by
  have := taut.space
  choose p Q sends e f using (fills · |>.exists_ker)
  have mem (j i) := Y.all.mul_mem_sub (toEven_mem (m j i)) (odd_mem σ (b j))
  have k := tendsto_nhds_unique (J.tendsto_len (a := a) (b := (b · + σ.e)) (s := fun j i _ => mixed σ (s j i)) sends (fun j i _ => mem j i) fun j i => steady_mem (mem j i)) tendsto_const_nhds
  refine .trans ?_ (k.trans (by rw [← len_quot e]))
  let g := LinearMap.piMap fun j => Q _ ∘ₗ nearSectionMul V (b j) (b j + σ.e) (od (Y.steady σ.s))
  rw [Strong.rankMod, show Submodule.pi .univ (kernel σ K <| b ·) = g.ker by ext; simp [g, ← f, funext_iff]]
  refine congrArg ENNReal.toReal ((Rk.map_bot ..).symm.trans (congrArg (Rk · ⊥) ((LinearMap.range_comp ..).symm.trans (congrArg _ (LinearMap.ext fun v => funext fun j => ?_)))))
  simp only [g, LinearMap.comp_apply, LinearMap.coe_piMap, Pi.map_apply, nearSectionBlockMap_apply, LinearMap.id_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [wideMul_wideMul_apply V (Strong.move_wide (steady_mem (m j i))) (auxMap_mem (by rw [add_sub_cancel_left]; exact steady_mem σ.mem))]
  have val : Y.seq (fun _ => mixed σ (s j i)) = od (Y.steady σ.s) * QuaternionForms.move TestsBoundedBy.even (Y.steady (s j i)) :=
    (map_mul Y.steady (Fibres.Finer.FibreRefinement.mover Y TestsBoundedBy.odd σ.s) (Y.toEven (s j i))).trans
      (congrArg₂ (· * ·) (Strong.left_eq (J := TestsBoundedBy.odd) σ.s) (Strong.left_eq (J := TestsBoundedBy.even) (s j i)))
  rw [val]

variable [Consts Y.C R] [Serves Y.C R] {Ξ : Yoneda.Exchange Y.C R} {T : Yoneda.NearSectionPair H Ξ} {B : Ground} {A : B.Tame tripleUltrafilter} {Z : Yoneda.Sites T A} {o o' : Deg H}

theorem face_ranks {U : Products.GradedSubmodules M} (F : Interior.Face o U Z) (x) : blockRank F.Q a b x = (Rk (Model.block M a b x).range (.pi .univ (U.1 <| b ·))).toReal := by
  rw [show Submodule.pi .univ (U.1 <| b ·) = (LinearMap.piMap fun j => (F.π.app (b j)).hom).ker by ext; simp [← F.ker, funext_iff], ← Rk.map_bot, ← LinearMap.range_comp]
  refine congrArg (Rk · ⊥ |>.toReal) ((LinearMap.range_comp_of_range_eq_top (f := .piMap fun i => (F.π.app (a i)).hom) _ (LinearMap.range_eq_top.2 (.piMap fun _ => F.onto _))).symm.trans
    (congrArg _ (LinearMap.ext fun v => funext fun j => ?_)))
  simp only [Model.block, LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.coe_piMap, Pi.map_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => congr($(F.π.comm (a i) (b j) (x j i)) (v i)).symm

theorem face_copies {Q : Y.Mod H} {w} (mul : IsMultiple w (Products.GradedSubmodules.quot N) Q) (taut : IsTaut M) (fills : ∀ a, J.Fills (N.1 a) (K a)) {S : Interior.Odd Q}
    (F : Interior.Face o (S.ker σ) Z) (sites : Site ↪ Site) (m : ∀ j i, s j i ∈ Y.all.sec ↑(b j - a i)) :
    Strong.rankMod (V := F.L.wide) (fun _ => ⊥) sites a b (Y.steady <| s · ·) = w * Strong.rankMod (kernel σ K) TestsBoundedBy.even a b (Y.steady <| s · ·) := by
  have := F.taut.space
  rw [rankMod_kernel σ taut fills m, ← mul, ← odd_ranks σ S m, ← face_ranks F, Strong.rankMod, Submodule.pi_univ_bot]
  exact (len_move (V := F.L.wide) sites fun j i => steady_mem (m j i)).trans <| tendsto_nhds_unique ((plainLim F.L F.big F.taut).tendsto_len (p := fun _ => .id) (Q := fun _ => .id)
    (a := a) (b := b) (s := fun j i _ => s j i) (fun _ _ => rfl) (fun j i _ => m j i) fun j i => steady_mem (m j i)) tendsto_const_nhds

omit [∀ a, IsLat Y.flat.C (V.obj a)] in
theorem exists_keptOff (h : IsWide K) : ∃ D : Set Site, D.Countable ∧ Strong.KeptOff (kernel σ K) (TestsBoundedBy.odd '' D) := by
  obtain ⟨D, -, count, on⟩ := (Nominal.lies (Y.steady σ.s)).exists_countable
  have mem (a : Deg H) : od (Y.steady σ.s) ∈ Y.wideSec ↑(a + σ.e - a) := auxMap_mem (by rw [add_sub_cancel_left]; exact steady_mem σ.mem)
  refine ⟨D, count, fun a b t m off v k => ?_⟩
  have up : t ∈ Y.wideSec ↑(b + σ.e - (a + σ.e)) := by rwa [add_sub_add_right_eq_sub]
  rw [Submodule.mem_comap, Submodule.mem_comap, wideMul_wideMul_apply V m (mem b), show od (Y.steady σ.s) * t = t * od (Y.steady σ.s) from Apart.commute ⟨_, lies_move TestsBoundedBy.odd on, off⟩,
    ← wideMul_wideMul_apply V (mem a) up]
  exact h up k

end FormsAsCovers.Summit.Prime.Term
