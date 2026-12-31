import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.BlockMatrices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.ConstantExtension.RegularSubspaces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.QuotientSheaf
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.AmpleDegreeAxes

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Near

open CategoryTheory QuaternionForms Grand Grand.Limit RamanujanBound Matrix Finset Model Model.Over Tests.Filtration Second
open Products (Shifted)

variable {P α β : Type} [Divisors P] [Fintype α] [Fintype β] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {n : Deg H → ℕ} (R : Matrices Y.all Y.C n)
  (Z : ∀ a, Submodule Y.Cᵐᵒᵖ (Fin (n a) → Y.C)) {a b t : Deg H}

def Second.full (a) := (Mx.lin (R.act a a 1) - .id).ker ⊓ ⨅ (b : Deg H) (_ : IsConvex b.1) (s ∈ Y.all.sec ↑(b - a)), (Z b).comap (Mx.lin (R.act a b s))

variable {R Z}

theorem Second.mem_full {v} : v ∈ full R Z a ↔ R.act a a 1 *ᵥ v = v ∧ ∀ b : Deg H, IsConvex b.1 → ∀ s ∈ Y.all.sec ↑(b - a), R.act a b s *ᵥ v ∈ Z b := by
  simp only [full, Submodule.mem_inf, Submodule.mem_iInf]; exact and_congr_left' sub_eq_zero

theorem Second.act_full (a b : Deg H) (s) (m : s ∈ Y.all.sec ↑(b - a)) (v) (k : v ∈ full R Z a) : R.act a b s *ᵥ v ∈ full R Z b :=
  mem_full.2 ⟨by rw [mulVec_mulVec, R.one_mul m], fun c p t n => by rw [mulVec_mulVec, R.mul m n]; exact (mem_full.1 k).2 c p _ (Y.all.mul_mem_sub m n)⟩

variable (R Z) in
def Second.incl : submodule (R := R) (fun _ _ m => ((mem_full (Z := Z)).1 m).1) act_full ⟶ R.module :=
  GrMod.homMk (fun a => ModuleCat.ofHom (Submodule.inclusion (p := full R Z a) fun v m => ⟨v, (mem_full.1 m).1⟩)) fun _ _ _ m =>
    by unfold submodule; rw [GrMod.mk'_act m, GrMod.mk'_act m]; rfl

theorem Second.mem_incl {v} : v ∈ ((incl R Z).app a).hom.range ↔ v.1 ∈ full R Z a := ⟨fun ⟨w, e⟩ => e ▸ w.2, fun m => ⟨⟨_, m⟩, rfl⟩⟩

namespace IsPiece

variable (h : IsPiece R Z)

include h

theorem full_eq (c : IsConvex a.1) : full R Z a = Z a := Submodule.ext fun _ =>
  mem_full.trans ⟨fun k => k.1 ▸ k.2 a c 1 (Y.all.one_mem_sub a), fun m => ⟨h.one c m, fun _ k _ p => h.mem c k p m⟩⟩

variable (fg : ∀ a, (Z a).FG) (plain : IsPlain R.module) (regular : Over.IsRegular R.module)
  (thick : ∀ ε > 0, ∃ θ > (0 : ℝ), Over.Kernels R.module ((convex P).polar H) (θ • (convex P).polar H) ε)

def sheaf : Y.Sheaf H :=
  have inj (a) : Function.Injective ((incl R Z).app a) := fun _ _ e => Subtype.ext congr($e.1)
  have lies a := (plain.isOver a).sub (incl R Z) (by rw [LinearMap.ker_eq_bot.2 (inj a)]; exact Rk.eq_zero le_rfl)
  have reg : Over.IsRegular (submodule (R := R) (fun _ _ m => ((mem_full (Z := Z)).1 m).1) act_full) := (exactOn_iff _ _).1 fun g c v m z =>
    (h.exact g c v (fun T => (h.full_eq (ray_convex c _)).le (m T)) z).imp fun _ => .imp_left fun m T => (h.full_eq (ray_convex c _)).ge (m T)
  quot (E := ⟨_, plain, regular, regular.thick (plain.isOver · |>.finite) thick⟩) (F := ⟨_, ⟨fun a => IsLat.of_fg <| saturated_iff_fg.1 fun U z v m => mem_full.2
      ⟨sub_eq_zero.1 (saturated_bot (le_zero_iff.1 (z.le.trans' ((Rk.map_left (Mx.lin (R.act a a 1) - .id) ..).trans_le (Rk.anti_right inf_le_left)))) ⟨v, m, rfl⟩),
        fun b c s k => saturated_iff_fg.2 (fg b) (le_zero_iff.1 (z.le.trans' ((Rk.map_left (Mx.lin (R.act a b s)) ..).trans_le
          (Rk.anti_right fun _ m => (mem_full.1 m).2 b c s k)))) ⟨v, m, rfl⟩⟩, lies⟩, reg,
    reg.thick (lies · |>.finite) fun ε p => (thick ε p).imp fun θ => .imp_right fun k s m u => by
      replace k := k s m u
      rw [← sub_le_iff_le_add', ← Model.ker_eq (lies _).finite]
      rw [← sub_le_iff_le_add', ← Model.ker_eq (plain.isOver _).finite] at k
      refine k.trans' (ENNReal.toReal_mono (Rk_row_ne_top (plain.isOver _).finite _ _) ((Rk.map_eq (f := ((incl R Z).app _).hom) (inj _) ..).ge.trans (Rk.mono ?_ bot_le)))
      rintro _ ⟨v, z, rfl⟩
      exact (map_mul_apply _ v).symm.trans ((congrArg _ z).trans (map_zero _))⟩) (incl R Z) inj

theorem exists_shifted (u : Shifted R.module t) (keeps : ∀ {a b : Deg H} {v}, IsConvex a.1 → IsConvex b.1 → a + t = b → v.1 ∈ Z a → (u.app a b v).1 ∈ Z b) :
    ∃ w : Shifted (h.sheaf fg plain regular thick).M t, ∀ {a b}, a + t = b → ∀ v, w.app a b ((toQuotient (incl R Z)).app a v) = (toQuotient (incl R Z)).app b (u.app a b v) := by
  let π := toQuotient (incl R Z)
  have zero {a v} : π.app a v = 0 ↔ v.1 ∈ full R Z a := (Submodule.Quotient.mk_eq_zero _).trans mem_incl
  have key (k : ℕ) {a b : Deg H} {v} (c : IsConvex b.1) (l : IsConvex (k • (convex P).polar H + a).1) (e : a + t = b) (z : π.app a v = 0) : π.app b (u.app a b v) = 0 := by
    induction k generalizing a b with
    | zero => rw [zero_smul, zero_add] at l; exact zero.2 ((h.full_eq c).ge (keeps l c e ((h.full_eq l).le (zero.1 z))))
    | succ k ih =>
      have e' : a + (Y.all.axes H).h + t = b + (Y.all.axes H).h := by rw [← e, add_right_comm]
      refine (isExactAt_of_good H.2 (h.sheaf fg plain regular thick).regular c).injective rfl rfl fun i => (app_act π ..).symm.trans ?_
      rw [← u.comm e e']
      exact ih (Divisors.add_mem c H.2) (by rwa [succ_nsmul, add_right_comm, add_assoc] at l) e' (by rw [app_act, z, map_zero])
  have all (a b : Deg H) : ∃ w : (quotient (incl R Z)).obj a →ₗ[Y.Cᵐᵒᵖ] (quotient (incl R Z)).obj b, a + t = b → ∀ v, w (π.app a v) = π.app b (u.app a b v) := by
    by_cases e : a + t = b; swap; exact ⟨0, (absurd · e)⟩
    refine ⟨Submodule.mapQ _ _ (u.app a b) fun v m => mem_incl.2 (mem_full.2 ⟨(R.of_module.shows b).fix _, fun c p s n => ?_⟩), fun _ _ => rfl⟩
    obtain ⟨k, l⟩ := (Tests.Space.eventually_convex (c - t)).exists
    refine Set.mem_of_eq_of_mem (R.of_module.comm n (u.app a b v)) ((h.full_eq p).le (zero.1 ?_))
    rw [← u.comm e (sub_add_cancel c t)]
    exact key k p l (sub_add_cancel ..) (by rw [app_act, zero.2 (mem_incl.1 m), map_zero])
  choose w e using all
  refine ⟨⟨w, fun a b a' b' p q x v => ?_⟩, e _ _⟩
  obtain ⟨v, rfl⟩ : ∃ y, π.app a y = v := Submodule.mkQ_surjective _ v
  exact (congrArg _ (app_act π ..).symm).trans ((e _ _ q _).trans (.trans (by rw [u.comm p q, app_act]) (congrArg ((quotient (incl R Z)).act a' b' x) (e _ _ p v).symm)))

theorem mapRank_eq {a : α → Deg H} {b : β → Deg H} (c : ∀ j, IsConvex (b j).1) {w : ∀ j i, (quotient (incl R Z)).obj (a i) ⟶ (quotient (incl R Z)).obj (b j)} 
    {x : ∀ j i, Matrix (Fin (n (b j))) (Fin (n (a i))) Y.C}
    (one : ∀ j i, x j i * R.act (a i) (a i) 1 = x j i) (e : ∀ j i v, ∃ y, w j i ((toQuotient (incl R Z)).app _ v) = (toQuotient (incl R Z)).app _ y ∧ y.1 = x j i *ᵥ v.1) :
    Transport.mapRank w = Rk.real (blockOf x).range (.pi .univ (Z <| b ·)) := by
  choose y e val using e
  refine congrArg ENNReal.toReal (Rk_congr (.piMap fun i => ((toQuotient (incl R Z)).app (a i)).hom ∘ₗ (Mx.lin (R.act (a i) (a i) 1)).rangeRestrict)
    (.piMap fun _ => (Submodule.mkQ_surjective _).comp (LinearMap.surjective_rangeRestrict _)) fun v => ?_).symm
  refine Submodule.mem_pi.trans (.trans (forall_congr' fun j => ?_) funext_iff.symm)
  have : ∑ i, w j i ((toQuotient (incl R Z)).app _ ((Mx.lin (R.act (a i) (a i) 1)).rangeRestrict (v i))) = 0 ↔ blockOf x v j ∈ Z (b j) := by
    rw [sum_congr rfl fun i _ => e j i ((Mx.lin (R.act (a i) (a i) 1)).rangeRestrict (v i)), ← map_sum]
    refine (Submodule.Quotient.mk_eq_zero _).trans (mem_incl.trans (iff_of_eq (congrArg₂ (· ∈ ·) ?_ (h.full_eq (c j)))))
    rw [Submodule.coe_sum, blockOf_apply]
    exact sum_congr rfl fun i _ => (val ..).trans ((mulVec_mulVec ..).trans (congrArg (· *ᵥ v i) (one j i)))
  exact true_imp_iff.trans (this.symm.trans (iff_of_eq (congrArg (· = 0) (by rw [LinearMap.pi_apply, LinearMap.sum_apply]; rfl))))

end IsPiece

end FormsAsCovers.Summit.Near
