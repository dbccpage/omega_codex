import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.CommutingEndomorphisms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.PowerSubspaces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Correspondences.FreeSheafCover

noncomputable section

namespace FormsAsCovers.Summit.Products.Bridges

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Lat
open Summit.Model (dim)
open Summit.Model.Over (Kernels)
open Roofs (Cv)

variable {P : Type} [Divisors P] {d n₀ : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {Y : X.Over} {M : Y.Mod H} {a b f h v : Deg H} {r x δ ω : ℝ}

abbrev many (E : Y.Sheaf H) (κ : Type) [Fintype κ] : Y.Sheaf H := ⟨power E.M κ, isPlain_power κ E.plain, isRegular_power κ E.regular,
  (isRegular_power κ E.regular).thick ((isPlain_power κ E.plain).isOver · |>.finite) fun _ p => let ⟨_, q, l⟩ := exists_pos_mul_lt p (Fintype.card κ : ℝ)
    (eventually_mem_nhdsWithin.and ((E.eventually_kernels (a := Tests.Space.polar H) (v := Tests.Space.polar H) H.2 H.2 q).mono fun _ k => (kernels_power κ k).mono l.le)).exists⟩

def Site.Lies (S : Site n₀ M fun _ : Unit => h) (N : GradedSubmodules M) (a : Deg H) : Prop :=
  ∀ c (p : M.obj a →ₗ[Y.Cᵐᵒᵖ] M.obj c), N.1 a ≤ p.ker → (S.roof ()).1 a ≤ (S.copy.lim a c p).ker

theorem le_ker {K V U : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [Module.Finite Kᵐᵒᵖ V] [AddCommGroup U] [Module Kᵐᵒᵖ U] [IsLat K U] {f : V →ₗ[Kᵐᵒᵖ] U} {A}
    (h : xs A f.ker ≤ 0) : A ≤ f.ker :=
  Roofs.saturated_comap QuaternionForms.saturated_bot f (((ENNReal.toReal_eq_zero_iff _).1 (h.antisymm (relLength_nonneg ..))).resolve_right (Rk_finite _ _))

def double {Y' : X.Over} {E F : Y'.Sheaf H} (C : Products.Copy n₀ M E.M) (u : F.M ⟶ E.M.twist h) : Site n₀ M fun _ : Unit => h := ⟨_, E, many F Bool, C, fun _ => 0, fun _ c =>
  ⟨fun b => ModuleCat.ofHom ((u.app b).hom ∘ₗ .proj (φ := fun _ => F.M.obj b) c), fun a b x => ModuleCat.hom_ext (LinearMap.ext fun w => congr($(u.comm a b x) (w c)))⟩⟩

theorem roof_double_eq_map_inl {Y' : X.Over} {E F : Y'.Sheaf H} (C : Products.Copy n₀ M E.M) (u : Bool → (F.M ⟶ E.M.twist h)) {V : Submodule Y'.Cᵐᵒᵖ (Bool → E.M.obj (v + h))}
    (e : (LinearMap.pi fun c => (((u c).app v).hom : _ →ₗ[_] E.M.obj (v + h))).range = V) :
    ((double C (u true)).roof ()).1 (v + h) = (Submodule.pi .univ fun _ : Bool => V.map (.proj true)).map (.inl _ _ (Bool → F.M.obj (v + h))) := by
  subst e
  refine (Site.roof_eq_map_range_pi (double C (u true)) () v).trans (congrArg _ (le_antisymm ?_ fun w m => ?_))
  · rintro _ ⟨w, rfl⟩ c -; exact ⟨fun i => (u i).app v (w c), ⟨w c, rfl⟩, rfl⟩
  have k c : ∃ z, (u true).app v z = w c := by obtain ⟨_, ⟨z, rfl⟩, k⟩ := m c trivial; exact ⟨z, k⟩
  choose z e using k
  exact ⟨z, funext e⟩

theorem relLength_pi_bool_eq_two_mul {K V U : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [Module.Finite Kᵐᵒᵖ V] [AddCommGroup U] [Module Kᵐᵒᵖ U] (A : Submodule Kᵐᵒᵖ V) :
    xs ((Submodule.pi .univ fun _ : Bool => A).map (.inl _ _ U)) ⊥ = 2 * xs A ⊥ := by
  rw [relLength_map_bot_of_injective LinearMap.inl_injective, ← Submodule.pi_univ_bot, excess_pi_const]; simp

set_option maxHeartbeats 1000000 in
theorem exists_site (n₀) (big : X.IsBig H) (E : Y.Sheaf H) (N : GradedSubmodules E.M) (p : Cv h) (q : Cv v) (vol : 0 < X.vol v) (r0 : 0 < r) (ω0 : 0 ≤ ω) (δ0 : 0 < δ)
    (thin : Kernels E.M h (v + δ • (convex P).polar H) ω) (eq : v + h = a) (l : x < xs (N.1 h) ⊥ * (1 - 2 * dim E.M a / (r * X.vol v)) - 2 * ω) :
    ∃ S : Site n₀ E.M fun _ : Unit => h, S.E.IsLike E ∧ S.F.IsFree (2 * r) ∧ S.Lies N a ∧ 2 * x ≤ xs ((S.roof ()).1 a) ⊥ := by
  subst eq
  obtain ⟨M, f, ext, t⟩ := Products.exists_tidy E
  have k := Roofs.isNice t
  obtain ⟨C, nat⟩ := Extends.exists_copy (n₀ := n₀) ext t.iso
  obtain ⟨L⟩ := k.nonempty_flat big
  let E' := (k.isTidy.flat L big).spread
  have := k.plain.space
  have : ∀ a, IsLat Y.flat.C ((Model.Over.spread L.mod).obj a) := E'.plain.space
  obtain ⟨U, cover⟩ := Roofs.exists_cover n₀ L big k.thick q vol r0 ω0
  let side c := LinearMap.proj (R := Y.Cᵐᵒᵖ) (φ := fun _ : Bool => M.obj (v + h)) c
  let W := ⨅ (c) (p : E.M.obj (v + h) ⟶ E.M.obj c) (_ : N.1 _ ≤ p.hom.ker), (((C.map _ c p).hom ∘ₗ side true).prod (side false)).ker
  have mem {w} : w ∈ W ↔ ∀ c (p : E.M.obj (v + h) ⟶ E.M.obj c), N.1 _ ≤ p.hom.ker → C.map _ c p (w true) = 0 ∧ w false = 0 := by simp [W, side]
  obtain ⟨V, u, eq, sub, large⟩ := cover h (k.steady p) (k.kernels p q δ0 thin) ((N.1 h).map (.single _ (fun _ => M.obj h) true ∘ₗ (f.app h).hom)) W
    (Roofs.saturated_iInf fun _ => Roofs.saturated_iInf fun _ => Roofs.saturated_iInf fun _ => Roofs.saturated_comap QuaternionForms.saturated_bot _) <| by
      rintro s - _ ⟨z, m, rfl⟩
      exact mem.2 fun c w l => ⟨(congrArg _ (Model.Over.map_mul_apply f z).symm).trans (congr($(nat _ c w (q.add p)) _).trans
        ((congrArg (f.app c) (l (GradedSubmodules.act_mem N m ..))).trans (map_zero _))), map_zero (Model.Over.mul M h (v + h) s).hom⟩
  let S := double (E := E') (F := Summit.Free.sheaf Y r0 H) (C.trans (.ofUltra U)) (u true)
  have row : (S.roof ()).1 (v + h) = _ := roof_double_eq_map_inl (E := E') (F := Summit.Free.sheaf Y r0 H) (C.trans (.ofUltra U)) u eq
  rw [← k.size (q.add p), ← relLength_map_bot_of_injective (f := .single _ (fun _ => M.obj h) true ∘ₗ (f.app h).hom)
    ((Pi.single_injective (M := fun _ => M.obj h) true).comp ((ConcreteCategory.isIso_iff_bijective _).1 (t.iso h p)).1)] at l
  have := finite_sheaf E'
  have free := Summit.Free.isFree Y r0 H
  refine ⟨S, k.isLike L big, ⟨fun m u => (free.injective m u).comp_left, fun {g} c => (dim_power Bool g).trans ((congrArg _ (free.size c)).trans (by simp [mul_assoc]))⟩,
    fun c w l => ?_, ?_⟩ <;> rw [row]
  · rintro _ ⟨z, m, rfl⟩
    refine Prod.ext (funext fun i => ?_) rfl
    obtain ⟨y, m, e⟩ := m i trivial
    have := Roofs.mem_limit (W := fun _ => ⊥) m (fun _ _ => C.map _ c (ModuleCat.ofHom w)) (.of_forall fun n y m =>
      have k := mem.1 (sub n m) c (ModuleCat.ofHom w) l
      funext (Bool.rec ((congrArg _ k.2).trans (map_zero _)) k.1))
    exact (congrArg _ e.symm).trans (congrFun (le_ker (f := .id) (Roofs.dim_limit_le U (.of_forall fun _ => (relLength_eq_zero_of_le le_rfl).le)) this) true)
  · refine le_of_le_of_eq ?_ (relLength_pi_bool_eq_two_mul (K := Y.flat.C) (V := E'.M.obj (v + h)) (U := Bool → (Summit.Free.sheaf Y r0 H).M.obj (v + h)) _).symm
    refine mul_le_mul_of_nonneg_left (Roofs.le_dim_limit U ((large x l).mono fun n l => l.trans (show xs _ _ ≤ xs _ _ from ?_))) two_pos.le
    rw [relLength_map_left, ← relLength_self_inf (V n) (.comap ..)]
    exact relLength_mono₂ le_rfl fun y m => funext (Bool.rec (mem.1 (sub n m.1) 0 0 fun _ _ => rfl).2 m.2)

namespace Site

variable {S : Site n₀ M fun _ : Unit => h} {φ : Fin 2 → X.E n₀} (top : ∀ p, IsGreatest (.range fun j => X.val n₀ p (φ j)) (f.1 p)) (c : Cv f) (k : ℕ) (e : a + k • f = b)
include top c e

theorem Lies.along {N} (l : S.Lies N a) (p : Cv h) (q : Cv (a - h - f)) : S.Lies N b := fun t w m => by
  let A a := ⨆ _ : Cv a, ⨅ (c) (p : M.obj a →ₗ[Y.Cᵐᵒᵖ] M.obj c) (_ : N.1 a ≤ p.ker), (S.copy.lim a c p).ker
  have := ((flows_top (δ := (d + 1 : ℝ) ^ 2 • f) (divides_units S.Y' top) S.isRegular c).map (S.gen ())).relLength_le_succ_mul_of_isConvex
    (A := A) (b := a) (fun j a b e => iSup_le fun z v m => ?_) q.is k e c
  · rw [relLength_eq_zero_of_le (A := ((S.gen ()).map ⊤).1 a) (B := A a) (le_iSup_of_le ((q.add p).add c).is (le_iInf fun c => le_iInf₂ (l c))), mul_zero] at this
    exact le_ker (this.trans' (relLength_mono₂ le_rfl (iSup_le fun _ => (iInf_le _ t).trans (iInf₂_le w m))))
  obtain rfl := eq_sub_of_add_eq' e
  have y : Cv b := e ▸ z.add c
  have keep := S.keeps z y fun p => (top p).2 ⟨j, rfl⟩
  refine Submodule.mem_iSup_of_mem y ?_
  simp only [Submodule.mem_iInf] at m ⊢
  exact fun t w l => congr($(Rough.Copy.Takes.before ⟨z, y, keep, keep.trans (S.copy.corner_comm z y _)⟩ w) v).symm.trans (m t _ fun _ m => l (GradedSubmodules.act_mem N m ..))

theorem corank_le (q : Cv (a - f)) : 2 * dim S.E.M b - xs ((S.roof ()).1 b) ⊥ ≤ (k + 1) * (2 * dim S.E.M a - xs ((S.roof ()).1 a) ⊥) := by
  let A a : Submodule _ ((power S.E.M Bool).obj a) := ((S.roof ()).1 a).comap (.inl ..)
  have eq a : xs ⊤ (A a) = 2 * dim S.E.M a - xs ((S.roof ()).1 a) ⊥ := (relLength_of_le₂ le_top).trans <| congrArg₂ _ ((dim_power Bool a).trans (by simp))
    ((relLength_map_bot_of_injective LinearMap.inl_injective _).symm.trans (congrArg (xs · ⊥) (Submodule.map_comap_eq_self (q := (S.roof ()).1 a) fun _ ⟨_, _, e⟩ => ⟨_, e⟩)))
  rw [← eq, ← eq]
  exact (flows_top (δ := (d + 1 : ℝ) ^ 2 • f) (divides_units S.Y' top) (isRegular_power Bool S.E.regular) c).excess_le_mul_along_pencil (A := A) (fun a b x v m =>
    (congrArg (Prod.mk _) (map_zero (S.F.M.act a b x).hom)).subst (motive := (· ∈ (S.roof ()).1 b)) (GradedSubmodules.act_mem (S.roof ()) m b x)) q.is k e c

end Site

end FormsAsCovers.Summit.Products.Bridges
