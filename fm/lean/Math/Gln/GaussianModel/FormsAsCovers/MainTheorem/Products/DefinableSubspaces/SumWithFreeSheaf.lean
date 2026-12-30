import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.PencilConcavity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.LimitImageLength
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Correspondences.Defs

noncomputable section

namespace FormsAsCovers.Summit.Products.Bridges

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Products.Lat Tests.Filtration
open Summit.Model (dim reach)
open Summit.Model.Over (mul IsRegular IsPlain Kernels)

section
variable {K V U : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup U] [Module Kᵐᵒᵖ U]

theorem relLength_map_of_injective {f : V →ₗ[Kᵐᵒᵖ] U} (h : Function.Injective f) (A B) : xs (Submodule.map f A) (.map f B) = xs A B := by
  rw [relLength_map_left, Submodule.comap_map_eq_of_injective h]

theorem relLength_map_bot_of_injective {f : V →ₗ[Kᵐᵒᵖ] U} (h : Function.Injective f) (A) : xs (Submodule.map f A) ⊥ = xs A ⊥ := by simpa using relLength_map_of_injective h A ⊥

theorem relLength_prod_bot [Module.Finite Kᵐᵒᵖ V] [Module.Finite Kᵐᵒᵖ U] (A : Submodule Kᵐᵒᵖ V) (B : Submodule Kᵐᵒᵖ U) : xs (A.prod B) ⊥ = xs A ⊥ + xs B ⊥ := by
  rw [LinearMap.prod_eq_sup_map, relLength_sup₂, relLength_map_bot_of_injective LinearMap.inl_injective, relLength_map_left]
  congr; ext; simp [eq_comm]

end

variable {P κ : Type} [Divisors P] {d n₀ : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M N : Y.Mod H}

abbrev pair (M N : Y.Mod H) : Y.Mod H where
  obj a := .of _ (M.obj a × N.obj a)
  act a b := .mk' (fun x => ModuleCat.ofHom ((M.act a b x).hom.prodMap (N.act a b x).hom)) fun _ _ => by simp only [map_add]; rfl
  act_of_ne m h := by simp only [AddMonoidHom.mk'_apply, M.act_of_ne m h, N.act_of_ne m h]; rfl
  act_one _ := by simp only [AddMonoidHom.mk'_apply, GrMod.act_one]; rfl
  act_mul c y m h := by simp only [AddMonoidHom.mk'_apply, M.act_mul c y m h, N.act_mul c y m h]; rfl

theorem isRegular_pair (h : IsRegular M) (k : IsRegular N) : IsRegular (pair M N) := fun g c => by
  have key {a} (v T) : Model.koszul (Y.all.axes H) (pair M N) a v T = (Model.koszul (Y.all.axes H) M a (v · |>.1) T, Model.koszul (Y.all.axes H) N a (v · |>.2) T) := by
    rw [Model.block_apply, Model.block_apply, Model.block_apply]; exact Prod.ext Prod.fst_sum Prod.snd_sum
  simpa using Model.good_iff_exact.2 (fun n v => ⟨fun z => by
    obtain ⟨x, e⟩ := (Model.good_iff_exact.1 (h.ray c) n (v · |>.1)).1 (funext fun T => congrArg Prod.fst ((key v T).symm.trans (congrFun z T)))
    obtain ⟨y, f⟩ := (Model.good_iff_exact.1 (k.ray c) n (v · |>.2)).1 (funext fun T => congrArg Prod.snd ((key v T).symm.trans (congrFun z T)))
    exact ⟨fun T => (x T, y T), funext fun T => (key ..).trans (Prod.ext (congrFun e T) (congrFun f T))⟩, fun ⟨_, e⟩ => e ▸ Model.koszul_koszul (M := pair M N) _⟩) 0

section
variable [∀ a, IsLat Y.C (M.obj a)] [∀ a, IsLat Y.C (N.obj a)]

theorem reach_pair (a b s) : reach (pair M N) a b s = reach M a b s + reach N a b s :=
  (congrArg (xs · ⊥) (LinearMap.range_prodMap (mul M a b s).hom (mul N a b s).hom)).trans (relLength_prod_bot ..)

theorem dim_pair (a) : dim (pair M N) a = dim M a + dim N a := by simp only [← Model.reach_one, reach_pair]

theorem kernels_pair {a v r t} (h : Kernels M a v r) (k : Kernels N a v t) : Kernels (pair M N) a v (r + t) := fun s m u => by
  rw [dim_pair, reach_pair]; linarith [h s m u, k s m u]

theorem isPlain_pair (h : IsPlain M) (k : IsPlain N) : IsPlain (pair M N) := ⟨fun a => inferInstanceAs (IsLat _ (M.obj a × N.obj a)), fun a => by
  obtain ⟨m, f, y, p⟩ := h.isOver a
  obtain ⟨n, g, z, q⟩ := k.isOver a
  let u : M.obj a × N.obj a →ₗ[Y.Cᵐᵒᵖ] Fin (m + n) → Y.C := .pi (Fin.append (fun i => .proj i ∘ₗ f ∘ₗ .fst ..) fun i => .proj i ∘ₗ g ∘ₗ .snd ..)
  refine ⟨_, u, ((ENNReal.toReal_eq_zero_iff _).1 (le_antisymm ?_ (relLength_nonneg u.ker ⊥))).resolve_right (Rk_finite u.ker ⊥), fun c v => funext fun i => ?_⟩
  · refine (relLength_mono₂ (A' := f.ker.prod g.ker) (fun v l => ⟨funext fun i => ?_, funext fun i => ?_⟩) le_rfl).trans_eq (by rw [relLength_prod_bot]; simp [xs, y, z])
    exacts [by simpa [u] using congrFun l (i.castAdd n), by simpa [u] using congrFun l (i.natAdd m)]
  · induction i using Fin.addCases with
    | left i => simpa [u] using! congrFun (p c v.1) i
    | right i => simpa [u] using! congrFun (q c v.2) i⟩

end

def still (f : M ⟶ M) : Shifted M 0 := ⟨fun a b => (f.app b).hom ∘ₗ (M.act a b 1).hom, fun a b a' b' p q x v => by
  obtain rfl := (add_zero a).symm.trans p
  obtain rfl := (add_zero b).symm.trans q
  simp only [GrMod.act_one]; exact congr($(f.comm a b x) v)⟩

@[simp] theorem still_app (f : M ⟶ M) (a) : (still f).app a a = (f.app a).hom := by simp [still]

theorem still_map (f : M ⟶ M) (A : GradedSubmodules M) (a) : ((still f).map A).1 a = (A.1 a).map (f.app a).hom := by rw [Shifted.map_apply _ (add_zero a), still_app]

instance (E : Y.Sheaf H) (a) : IsLat Y.C (E.M.obj a) := E.plain.space a

structure Site (n₀ : ℕ) (M : Y.Mod H) (a : κ → Deg H) where
  Y' : X.Over
  (E F : Y'.Sheaf H)
  C : Products.Copy n₀ M E.M
  Λ : Bool → (E.M ⟶ E.M)
  u (i : κ) : Bool → (F.M ⟶ E.M.twist (a i))

instance (E : Y.Sheaf H) (a : κ → Deg H) : Nonempty (Site n₀ E.M a) :=
  ⟨Y, E, E, ⟨fun _ _ => .id _, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, id, fun _ _ => rfl⟩, fun _ => 0, fun _ _ => 0⟩

namespace Site

variable {a : κ → Deg H} (S : Site n₀ M a) {b b' : Deg H}

abbrev mod : S.Y'.Mod H := pair (power S.E.M Bool) S.F.M

instance (b) : IsLat S.Y'.C ((power S.E.M Bool).obj b) := (isPlain_power Bool S.E.plain).space b

theorem isPlain : IsPlain S.mod := isPlain_pair (isPlain_power _ S.E.plain) S.F.plain

theorem isRegular : IsRegular S.mod := isRegular_pair (isRegular_power _ S.E.regular) S.F.regular

theorem dim_mod (b) : dim S.mod b = 2 * dim S.E.M b + dim S.F.M b := by rw [dim_pair, dim_power]; simp

theorem kernels {v r t} (h : Kernels S.E.M b v r) (k : Kernels S.F.M b v t) : Kernels S.mod b v (2 * r + t) := by
  simpa using kernels_pair (kernels_power Bool h) k

def diag (f : Bool → S.E.M.obj b →ₗ[S.Y'.Cᵐᵒᵖ] S.E.M.obj b') : S.mod.obj b →ₗ[S.Y'.Cᵐᵒᵖ] S.mod.obj b' := (LinearMap.piMap f).prodMap 0

theorem diag_apply (f) (v : S.mod.obj b) : S.diag (b' := b') f v = (fun c => f c (v.1 c), 0) := rfl

theorem map_id (c : IsConvex b.1) : S.C.map b b (𝟙 _) = 𝟙 _ := by
  have k {Y : X.Over} (M : Y.Mod H) : mul M b b (Transport.fixed Y ((X.chart n₀).x 0)) = 𝟙 _ := by
    change mul M b b (unit Y (0 : X.E n₀)) = _; simp [Model.Over.mul, of_one]
  simpa only [k] using S.C.scalar (b := b) (φ := 0) c (by simp)

def copy : Rough.Copy 2 M S.mod where
  lim b b' := .mk' (fun u => S.diag fun _ => (S.C.map b b' (ModuleCat.ofHom u)).hom) fun u v => LinearMap.ext fun x =>
    Prod.ext (funext fun c => congr($(map_add (S.C.map b b') (ModuleCat.ofHom u) (ModuleCat.ofHom v)) (x.1 c))) (add_zero 0).symm
  comp p q u v := LinearMap.ext fun x => Prod.ext (funext fun c => congr($(S.C.comp p q (ModuleCat.ofHom u) (ModuleCat.ofHom v)) (x.1 c))) rfl
  rank {α β _ _ a b} u p q := by
    let T := LinearMap.pi fun j => ∑ i, (S.C.map _ _ (u j i)).hom ∘ₗ .proj (φ := (S.E.M.obj <| a ·)) i
    let e : (Bool → ∀ j, S.E.M.obj (b j)) →ₗ[S.Y'.Cᵐᵒᵖ] ∀ j, S.mod.obj (b j) :=
      ⟨⟨fun v j => ((v · j), 0), fun _ _ => funext fun _ => Prod.ext rfl (add_zero 0).symm⟩, fun c _ => funext fun _ => Prod.ext rfl (smul_zero c).symm⟩
    have k v : (LinearMap.pi fun j => ∑ i, (S.diag fun _ => (S.C.map _ _ (u j i)).hom) ∘ₗ .proj (φ := (S.mod.obj <| a ·)) i) v = e fun c => T fun i => (v i).1 c :=
      funext fun j => (LinearMap.sum_apply ..).trans <| Prod.ext (Prod.fst_sum.trans (funext fun c => (Finset.sum_apply ..).trans (by simp [T, e]; rfl)))
        (Prod.snd_sum.trans Finset.sum_const_zero)
    rw [← S.C.rank p q u]
    refine Eq.trans (congrArg (xs · ⊥) (le_antisymm ?_ ?_)) ((relLength_map_bot_of_injective (f := e) (fun _ _ h => funext₂ fun c j => congr(($h j).1 c))
      (.pi .univ fun _ => T.range)).trans (by rw [← Submodule.pi_univ_bot, relLength_pi₂, Fintype.sum_bool, two_mul]; rfl))
    · rintro _ ⟨v, rfl⟩; exact ⟨_, fun _ _ => ⟨_, rfl⟩, (k v).symm⟩
    · rintro _ ⟨w, m, rfl⟩
      choose v h using (m · trivial)
      exact ⟨fun i => ((v · i), 0), (k _).trans (congrArg e (funext h))⟩
  hom u := ⟨fun b b' => S.diag fun _ => (Shifted.ofHom (S.C.hom u.toHom)).app b b', fun _ _ _ _ p q x v =>
    Prod.ext (funext fun c => (Shifted.ofHom (S.C.hom u.toHom)).comm p q x (v.1 c)) (map_zero (S.F.M.act _ _ x).hom).symm⟩
  app u _ p _ := congrArg S.diag (funext fun _ => by rw [Shifted.ofHom_app, GrMod.act_one, S.C.app _ p]; rfl)

theorem corner_apply (c : IsConvex b.1) (v) : S.copy.lim b b .id v = (v.1, 0) := Prod.ext (funext fun i => congr($(S.map_id c) (v.1 i))) rfl

theorem keeps : S.copy.Keeps n₀ := fun b b' φ p _ l => LinearMap.ext fun v => by
  rw [LinearMap.comp_apply, S.corner_apply p]
  exact Prod.ext (funext fun c => congr($(S.C.scalar p l) (v.1 c))) (map_zero (mul S.F.M b b' _).hom).symm

def both (f : Bool → ∀ b, S.E.M.obj b →ₗ[S.Y'.Cᵐᵒᵖ] S.E.M.obj b) (h : ∀ c b b' x v, f c b' (S.E.M.act b b' x v) = S.E.M.act b b' x (f c b v)) : S.mod ⟶ S.mod :=
  ⟨fun b => ModuleCat.ofHom (S.diag (f · b)), fun b b' x => ModuleCat.hom_ext <| LinearMap.ext fun v =>
    Prod.ext (funext fun c => h c b b' x (v.1 c)) (map_zero (S.F.M.act _ _ x).hom).symm⟩

def port (c : Bool) : S.mod ⟶ S.mod := S.both (fun c' _ => if c' = c then .id else 0) fun _ _ _ _ _ => by split <;> simp

theorem summandInclusion_apply (c) (v : S.mod.obj b) : (S.port c).app b v = (Pi.single c (v.1 c), 0) :=
  (S.diag_apply _ v).trans (Prod.ext (funext fun c' => by cases c <;> cases c' <;> rfl) rfl)

def const (l : ℕ) : S.mod ⟶ S.mod := S.both (fun c b => ((S.Λ c).app b).hom ^ l) fun c b b' x v =>
  congr($(Module.End.commute_pow_left_of_commute (f := (S.E.M.act b b' x).hom) congr($((S.Λ c).comm b b' x).hom) l) v)

theorem excess_range_summandInclusion (c b) : xs ((S.port c).app b).hom.range ⊥ = dim S.E.M b := by
  refine Eq.trans (congrArg (xs · ⊥) (le_antisymm ?_ ?_)) (relLength_map_bot_of_injective (f := .inl _ _ (S.F.M.obj b) ∘ₗ .single S.Y'.Cᵐᵒᵖ (fun _ => S.E.M.obj b) c)
    (LinearMap.inl_injective.comp (Pi.single_injective (M := fun _ => S.E.M.obj b) c)) ⊤)
  · rintro _ ⟨v, rfl⟩; exact ⟨_, trivial, (S.summandInclusion_apply c v).symm⟩
  · rintro _ ⟨v, -, rfl⟩; exact ⟨(fun _ => v, 0), S.summandInclusion_apply ..⟩

def gen (i : κ) : Shifted S.mod (a i) := ⟨fun b b' => .inl .. ∘ₗ .pi (fun c => ((S.u i c).app b ≫ S.E.M.act (b + a i) b' 1).hom) ∘ₗ .snd .., by
  rintro b b' _ _ rfl rfl x v
  simp only [GrMod.act_one]
  exact Prod.ext (funext fun c => congr($((S.u i c).comm b b' x) v.2)) (map_zero (S.F.M.act _ _ x).hom).symm⟩

def roof (i : κ) : GradedSubmodules S.mod := (S.gen i).map ⊤

theorem roof_eq_map_range_pi (i b) : (S.roof i).1 (b + a i) = (LinearMap.pi fun c => (((S.u i c).app b).hom : _ →ₗ[_] S.E.M.obj (b + a i))).range.map (.inl ..) := by
  rw [roof, Shifted.map_apply _ rfl]
  simp only [gen, GrMod.act_one]
  exact le_antisymm (fun _ ⟨v, _, e⟩ => ⟨_, ⟨v.2, rfl⟩, e⟩) fun _ ⟨_, ⟨v, k⟩, e⟩ => ⟨(0, v), trivial, e ▸ k ▸ rfl⟩

end Site

end FormsAsCovers.Summit.Products.Bridges
