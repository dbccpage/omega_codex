import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.AmbientModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.SectionRanks

noncomputable section
namespace FormsAsCovers.Summit.Model.Over
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology RamanujanBound Tests.Filtration

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} (Y : X.Over) {H : (convex P).Convex}

def toEven : Y.Ring →+* Y.Ring := ev.compLeft ℕ

variable {Y} {s : Y.Ring} {a b : Deg H} {D : P → ℝ}

theorem fn_toEven : Y.fn (Y.toEven s) = ev (Y.fn s) := (ev_mk s).symm

theorem toEven_mem (m : s ∈ Y.all.sec D) : Y.toEven s ∈ Y.all.sec D :=
  let ⟨g, e⟩ := exists_move_on TestsBoundedBy.even (Set.countable_range s); Set.mem_of_eq_of_mem (funext fun n => e _ ⟨n, rfl⟩) (Y.hasSwaps.copy g m)

theorem toEven_central (x : Subring.center Y.Ring) : Y.toEven x = x := funext fun n => by
  obtain ⟨g, e⟩ := exists_move_eq TestsBoundedBy.even (x.1 n)
  obtain ⟨θ, u, -, k⟩ := OpField.swaps g ∅ (fun _ => x.1 n) Set.countable_empty nofun
  exact e.trans (u.mul_left_injective ((k 0).symm.trans (congrFun (Subring.mem_center_iff.1 x.2 fun _ => θ) n)))

variable (Y H) in
abbrev evenMap : Y.all.Map Y.all H H := ⟨.id _, Y.toEven, toEven_mem⟩

variable (M : Y.Mod H)

def spread : Y.Mod H := ((Y.evenMap H).res M).map (ModuleCat.restrictScalars (MulSemiringAction.toRingHom 𝔖 Y.C regroup⁻¹).op)

def unspread (a) : (spread M).obj a ≃+ M.obj a := .refl _

theorem unspread_smul (c : Y.C) (v) : unspread M a (MulOpposite.op c • v) = MulOpposite.op (regroup⁻¹ • c) • unspread M a v := rfl

theorem unspread_mul (m : s ∈ Y.all.sec ↑(b - a)) (v) : unspread M b (mul (spread M) a b s v) = mul M a b (Y.toEven s) (unspread M a v) :=
  congr($((Y.evenMap H).res_act M m) (unspread M a v))

variable {M}

theorem Rk_spread {U V : Submodule Y.Cᵐᵒᵖ ((spread M).obj a)} {U' V'} (u : ∀ x, unspread M a x ∈ U' ↔ x ∈ U) (v : ∀ x, unspread M a x ∈ V' ↔ x ∈ V) :
    Rk (A := Y.C) U' V' = Rk U V := Free.Rk_transport (MulSemiringAction.toRingEquiv 𝔖 Y.C regroup⁻¹) (unspread M a) (unspread_smul M) u v

@[simp] theorem dim_spread : dim (spread M) a = dim M a :=
  congrArg ENNReal.toReal (Rk_spread (M := M) (a := a) (U := ⊤) (V := ⊥) (U' := ⊤) (V' := ⊥) (by simp) (by simp)).symm

theorem reach_spread (m : s ∈ Y.all.sec ↑(b - a)) : reach (spread M) a b s = reach M a b (Y.toEven s) := by
  rw [reach, reach, Rk_spread (M := M) (U := (Over.mul (spread M) a b s).hom.range) (V := ⊥) (fun x => ?_) (by simp)]
  exact (unspread M a).surjective.exists.trans (exists_congr fun v => (unspread_mul M m v).congr_left.symm.trans (unspread M b).injective.eq_iff)

theorem IsPlain.spread (h : IsPlain M) : IsPlain (spread M) := by
  have key (a) : ∃ (n : ℕ) (ι : (Over.spread M).obj a →ₗ[Y.Cᵐᵒᵖ] Fin n → Y.C), Function.Injective ι ∧
      ∀ c v, ι (mul (Over.spread M) a a (Y.const c) v) = ev (UltraPower.mk late c) • ι v := by
    obtain ⟨n, ι, null, e⟩ := h.isOver a
    have := h.space a
    refine ⟨n, ⟨⟨fun v => regroup • ι (unspread M a v), by simp⟩, MulOpposite.op_surjective.forall.2 fun c v => funext fun j => by simp [unspread_smul]⟩,
      (MulAction.injective regroup).comp ((LinearMap.ker_eq_bot.1 (le_bot_iff.1 (QuaternionForms.saturated_bot null))).comp (unspread M a).injective), fun c v => funext fun j => ?_⟩
    have : Y.toEven (Y.const c) = Y.const (ev <| c ·) := funext fun n => (map_ev ..).symm
    change regroup • ι (unspread M a _) j = _ * regroup • _
    rw [unspread_mul M (const_mem_sub c a), this, e, ← ev_mk, Pi.smul_apply, smul_eq_mul, smul_mul', (regroup_smul _).1]
  refine ⟨fun a => ?_, fun a => let ⟨n, ι, i, e⟩ := key a; ⟨n, ι, by simp [LinearMap.ker_eq_bot.2 i], e⟩⟩
  obtain ⟨n, ι, i, -⟩ := key a
  have := h.space a
  have : RingHomSurjective (MulSemiringAction.toRingHom 𝔖 Y.C regroup).op := ⟨fun c => ⟨.op (regroup⁻¹ • c.unop), by simp⟩⟩
  have : Module.Finite Y.Cᵐᵒᵖ ((Over.spread M).obj a) := .of_surjective (σ := (MulSemiringAction.toRingHom 𝔖 Y.C regroup).op) (M := M.obj a)
    ⟨(unspread M a).symm, fun c v => (unspread M a).injective (.trans (by simp) (unspread_smul M (regroup • c.unop) _).symm)⟩ (unspread M a).symm.surjective
  exact .of_injective ι i

theorem IsRegular.spread (h : IsRegular M) : IsRegular (spread M) := fun g c => by
  suffices ∀ g : Deg H, IsConvex g.1 → IsExactAt (Y.all.axes H) (Over.spread M) g by
    simpa only [zero_smul, add_zero] using good_iff_exact.2 (fun n => this (g + n • _) (Divisors.add_mem c (nsmul_mem H.2 n))) 0
  obtain ⟨x, -, mem, e⟩ := (Y.all.exists_params (g' := (convex P).polar H) H.2).choose_spec.2.1
  intro g c
  have : ⇑(koszul (Y.all.axes H) (Over.spread M) (g + ·.card • (Y.all.axes H).h)) = koszul (Y.all.axes H) M (g + ·.card • (Y.all.axes H).h) := funext₂ fun v S =>
    (koszul_apply ..).trans <| .symm <| (koszul_apply ..).trans <| Finset.sum_congr rfl fun i k => congrArg (Koszul.sign i S • ·) <| by
      have : (convex P).polar H = g + S.card • (Y.all.axes H).h - (g + (S.erase i).card • (Y.all.axes H).h) := by
        rw [← Finset.card_erase_add_one k, succ_nsmul, ← add_assoc, add_sub_cancel_left]; rfl
      have k := unspread_mul M (this ▸ mem i) (v (S.erase i))
      rw [toEven_central, mul, mul, ← this, ← e] at k
      exact k.symm
  rw [IsExactAt, this]; exact isExactAt_of_good H.2 h c

theorem Kernels.spread {r} (h : Kernels M a b r) : Kernels (spread M) a b r := fun s m u => by
  rw [dim_spread, reach_spread (by rwa [add_sub_cancel_left])]; exact h _ (toEven_mem m) (u.map _)

theorem thin_spread (h : IsPlain M) (c : IsConvex b.1) : thin (spread M) a b ≤ thin M a b := by
  have := (kernels_iff (h.spread.isOver a).finite (h.spread.isOver _).finite c).1
    ((kernels_iff (r := (thin M a b - (dim M (a + b) - dim M a)) / 2) (h.isOver a).finite (h.isOver _).finite c).2 (by linarith)).spread
  rw [dim_spread, dim_spread] at this; linarith

theorem Kills.spread (h : Kills M D) (p : 0 ≤ D) : Kills (spread M) D := fun a b l => ModuleCat.hom_ext <| LinearMap.ext fun v => (unspread M b).injective <|
  (unspread_mul M (Y.all.one (p.trans (le_sub_iff_add_le'.2 l))) v).trans (by rw [map_one, h a b l]; rfl)

variable (M) in
def oddHom (m : s ∈ Y.all.sec b) : spread M ⟶ (spread M).twist b :=
  have k : (od <| s ·) ∈ Y.all.sec b :=
    let ⟨g, e⟩ := exists_move_on TestsBoundedBy.odd (Set.countable_range s); Set.mem_of_eq_of_mem (funext fun n => e _ ⟨n, rfl⟩) (Y.hasSwaps.copy g m)
  GrMod.homMk (fun a => (ModuleCat.restrictScalars _).map (mul M a (a + b) (od <| s ·))) fun a c x h => by
    obtain ⟨t, n, rfl⟩ := exists_of h
    have up : t ∈ Y.all.sec ↑(c + b - (a + b)) := by rwa [add_sub_add_right_eq_sub]
    have step (a : Deg H) : (od <| s ·) ∈ Y.all.sec ↑(a + b - a) := by rwa [add_sub_cancel_left]
    have e := unspread_mul M up
    rw [Over.mul.eq_def (spread M), add_sub_add_right_eq_sub] at e
    refine ModuleCat.hom_ext (LinearMap.ext fun v => (congrArg (mul M c (c + b) (od <| s ·)) (unspread_mul M n v)).trans (.trans ?_ (e _).symm))
    exact (mul_mul (toEven_mem n) (step c) _).trans (.trans (by rw [show (od <| s ·) * Y.toEven t = Y.toEven t * (od <| s ·) from funext fun _ => (commute_evenEmbedding_oddEmbedding ..).symm]; rfl)
      (mul_mul (step a) (toEven_mem up) _).symm)

@[simps] def Sheaf.spread (E : Y.Sheaf H) : Y.Sheaf H := ⟨Over.spread E.M, E.plain.spread, E.regular.spread, squeeze_zero' (.of_forall fun _ => thin_nonneg ..)
  (eventually_mem_nhdsWithin.mono fun _ p => thin_spread E.plain (Divisors.smul_mem (le_of_lt p) H.2)) E.thick⟩

end FormsAsCovers.Summit.Model.Over
