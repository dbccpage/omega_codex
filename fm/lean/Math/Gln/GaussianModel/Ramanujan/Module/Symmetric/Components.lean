import Gln.GaussianModel.Ramanujan.Module.Symmetric.DescentBasis
import Gln.GaussianModel.Ramanujan.Module.Symmetric.Coinduction

noncomputable section
namespace RamanujanBound.Symmetric
open CategoryTheory Limits MvPolynomial Axes

variable {r : ℕ} {R : Type} [Ring R] (E : GrMod (spaceDeg r) (ModuleCat.{0} R)) {e : Fin r → ℤ} (b : Descent e) (c : ℤ)

theorem deg_sub_eq (n : ℤ) : (lines r).toSpace.deg n - ((lines r).toSpace.deg c + e) = (n - c) • 1 - e := by
  rw [← sub_sub, ← map_sub]; rfl

theorem Descent.val_mem : b.val ∈ linesDeg r ((lines r).toSpace.deg (c + b.deg) - ((lines r).toSpace.deg c + e)) := by
  rw [deg_sub_eq, add_sub_cancel_left]; exact b.valid.mem 1

def valueAt : (lines r).toSpace.coindPart E ((lines r).toSpace.deg c + e) →ₗ[R] E.obj (c + b.deg) where
  toFun u := u.1 _ ⟨_, b.val_mem c⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem valueAt_bijective [NeZero r] (he : ∀ i, e i = 0 ∨ e i = 1) : Function.Bijective fun u (b : Descent e) => valueAt E b c u := by
  have (n : ℤ) : ∃ f : linesDeg r ((lines r).toSpace.deg n - ((lines r).toSpace.deg c + e)) →+ coeffs e (n - c), ∀ t s, f t = s ↔ t.1 = comb e s := by
    rw [deg_sub_eq]
    exact ⟨(LinearEquiv.ofBijective _ (comb_bijective he (n - c))).symm, fun t s => (LinearEquiv.symm_apply_eq _).trans Subtype.ext_iff⟩
  choose f hf using this
  have mem (n t b) : (f n t).1 b ∈ spaceDeg r (n - (c + b.deg)) := sub_sub n c _ ▸ (mem_coeffs e).1 (f n t).2 b
  refine ⟨fun u v h => Subtype.ext (funext fun n => AddMonoidHom.ext fun t => ?_), fun v => ?_⟩
  · have : t = ∑ b, ⟨psi r ((f n t).1 b) * b.val, (congrArg (linesDeg r) (deg_sub_eq c n)).ge (mul_val_mem b ((mem_coeffs e).1 (f n t).2 b))⟩ :=
      Subtype.ext (((hf n t _).1 rfl).trans (by rw [Submodule.coe_sum, comb_apply]))
    rw [this, map_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have k (u : (lines r).toSpace.coindPart E _) (m) : u.1 n ⟨psi r ((f n t).1 b) * b.val, m⟩ = E.act _ n ((f n t).1 b) (valueAt E b c u) :=
      u.2 _ _ _ (mem n t b) _ _ rfl
    rw [k, k]; exact congrArg _ (congrFun h b)
  · refine ⟨⟨fun n => .mk' (fun t => ∑ b, E.act _ n ((f n t).1 b) (v b)) (by simp [Finset.sum_add_distrib]), fun n m s h t t' q => ?_⟩, funext fun b => ?_⟩
    · have := (hf m t' ⟨s • (f n t).1, smul_mem_coeffs (by rwa [sub_sub_sub_cancel_right]) (f n t).2⟩).2
        (by rw [q, comb_smul, ← (hf n t _).1 rfl])
      simp only [AddMonoidHom.mk'_apply, this, map_sum]
      exact Finset.sum_congr rfl fun b _ => congr($(E.act_comp (mem n t b) m s) (v b)).symm
    · classical
      change ∑ b', E.act _ _ ((f _ _).1 b') (v b') = _
      rw [(hf (c + b.deg) _ ⟨Pi.single b 1, by rw [add_sub_cancel_left]; exact single_mem b⟩).2 (comb_single b).symm,
        Fintype.sum_eq_single b fun b' n => by simp [n]]
      simp

theorem valueAt_act {d : ℤ} {s} (h : s ∈ spaceDeg r (d - c)) :
    ((lines r).toSpace.coindObj E).act _ _ (psi r s) ≫ ModuleCat.ofHom (valueAt E b d) = ModuleCat.ofHom (valueAt E b c) ≫ E.act _ _ s := by
  have k : psi r s ∈ linesDeg r ((lines r).toSpace.deg d + e - ((lines r).toSpace.deg c + e)) := by
    rw [add_sub_add_right_eq_sub, ← map_sub]; exact (lines r).toSpace.mem _ _ h
  have m : psi r s * b.val ∈ linesDeg r ((lines r).toSpace.deg (d + b.deg) - ((lines r).toSpace.deg c + e)) := by
    rw [deg_sub_eq]; exact mul_val_mem b (by rwa [sub_sub, add_sub_add_right_eq_sub])
  exact ModuleCat.hom_ext <| LinearMap.ext fun u => ((lines r).toSpace.coind_act k u (d + b.deg) ⟨_, b.val_mem d⟩ ⟨_, m⟩ (mul_comm (psi r s) b.val)).trans
    (u.2 (c + b.deg) _ s (by rwa [add_sub_add_right_eq_sub]) ⟨_, b.val_mem c⟩ ⟨_, m⟩ rfl)

variable (R) in
def component : (lines r).toSpace.coind R ⋙ GrMod.twistF _ _ e ⋙ GrMod.restrictF _ _ _ (lines r).toSpace.mem ⟶ GrMod.twistF _ _ b.deg where
  app E := GrMod.homMk (fun c => ModuleCat.ofHom (valueAt E b c)) fun c _ _ h =>
    (GrMod.restrict_act _ _ (lines r).toSpace.mem (((lines r).toSpace.coindObj E).twist e) h =≫ _).trans (valueAt_act E b c h)
  naturality _ _ _ := GrMod.hom_ext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

def componentsLimit [NeZero r] (he : ∀ i, e i = 0 ∨ e i = 1) : IsLimit (Fan.mk _ fun b : Descent e => (component R b).app E) :=
  GrMod.isLimit fun c => (isLimitMapConeFanMkEquiv _ _ _).symm <| (ModuleCat.productConeIsLimit fun b : Descent e => E.obj (c + b.deg)).ofIsoLimit <|
    .symm <| Fan.ext (LinearEquiv.ofBijective (LinearMap.pi fun b => valueAt E b c) (valueAt_bijective E c he)).toModuleIso fun _ => rfl

end RamanujanBound.Symmetric
