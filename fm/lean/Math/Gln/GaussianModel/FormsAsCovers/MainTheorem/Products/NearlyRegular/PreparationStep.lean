import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.LimitGenerators
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.FreeSheafCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Correspondences.TwistedExtension

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Finset Filter Topology
open Transport (Ultra IsAmple Same)
open Summit.Model.Over (Flat IsRegular IsPlain Kernels spread unspread mul)
open Summit.Model (dim)
open First (mat mat_apply copied limAll)

local notation "I" => ℕ × ℕ × ℕ

variable {P κ : Type} [Divisors P] [Fintype κ] {d : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {M' : Y'.Mod H} {a b a₀ t : Deg H} {ε : ℝ}

local notation "𝐡" => Tests.Space.polar H

variable {N : Y.Mod H}

theorem dim_submodule_prod₂ {K U V : Type} [OpField K] [AddCommGroup U] [Module Kᵐᵒᵖ U] [AddCommGroup V] [Module Kᵐᵒᵖ V] [Module.Finite Kᵐᵒᵖ U] [Module.Finite Kᵐᵒᵖ V] (A : Submodule Kᵐᵒᵖ U)
    (B : Submodule Kᵐᵒᵖ V) : dm (A.prod B) = dm A + dm B := by rw [dm, ← Submodule.prod_bot]; exact (Gauge.toReal_of_add (Rk.prod ..).symm (Rk_finite _ _)).symm

theorem isRegular_pair (h : IsRegular M) (k : IsRegular N) : IsRegular (pair M N) := fun g c => by
  have key {a} (v T) : Model.koszul (Y.all.axes H) (pair M N) a v T = (Model.koszul (Y.all.axes H) M a (v · |>.1) T, Model.koszul (Y.all.axes H) N a (v · |>.2) T) := by
    rw [Model.block_apply, Model.block_apply, Model.block_apply]; exact Prod.ext Prod.fst_sum Prod.snd_sum
  simpa using Model.good_iff_exact.2 (fun n v => ⟨fun z => by
    obtain ⟨x, e⟩ := (Model.good_iff_exact.1 (h.ray c) n (v · |>.1)).1 (funext fun T => congrArg Prod.fst ((key v T).symm.trans (congrFun z T)))
    obtain ⟨y, f⟩ := (Model.good_iff_exact.1 (k.ray c) n (v · |>.2)).1 (funext fun T => congrArg Prod.snd ((key v T).symm.trans (congrFun z T)))
    exact ⟨fun T => (x T, y T), funext fun T => (key ..).trans (Prod.ext (congrFun e T) (congrFun f T))⟩, fun ⟨_, e⟩ => e ▸ Model.koszul_koszul (M := pair M N) _⟩) 0

section
variable [∀ a, IsLat Y.C (M.obj a)] [∀ a, IsLat Y.C (N.obj a)]

theorem reach_pair (a b s) : Summit.Model.reach (pair M N) a b s = Summit.Model.reach M a b s + Summit.Model.reach N a b s :=
  (congrArg dm (LinearMap.range_prodMap (mul M a b s).hom (mul N a b s).hom)).trans (dim_submodule_prod₂ ..)

theorem dim_pair (a) : Summit.Model.dim (pair M N) a = Summit.Model.dim M a + Summit.Model.dim N a := by simp only [← Model.reach_one, reach_pair]

theorem kernels_pair {a v r t} (h : Kernels M a v r) (k : Kernels N a v t) : Kernels (pair M N) a v (r + t) := fun s m u => by
  rw [dim_pair, reach_pair]; linarith [h s m u, k s m u]

theorem isPlain_pair (h : IsPlain M) (k : IsPlain N) : IsPlain (pair M N) := ⟨fun a => inferInstanceAs (IsLat _ (M.obj a × N.obj a)), fun a => by
  obtain ⟨m, f, y, p⟩ := h.isOver a
  obtain ⟨n, g, z, q⟩ := k.isOver a
  let u : M.obj a × N.obj a →ₗ[Y.Cᵐᵒᵖ] Fin (m + n) → Y.C := .pi (Fin.append (fun i => .proj i ∘ₗ f ∘ₗ .fst ..) fun i => .proj i ∘ₗ g ∘ₗ .snd ..)
  refine ⟨_, u, ((ENNReal.toReal_eq_zero_iff _).1 (le_antisymm ?_ (ex_nonneg u.ker ⊥))).resolve_right (Rk_finite u.ker ⊥), fun c v => funext fun i => ?_⟩
  · refine (ex_mono (U' := f.ker.prod g.ker) (fun v l => ⟨funext fun i => ?_, funext fun i => ?_⟩) le_rfl).trans_eq ((dim_submodule_prod₂ ..).trans <| by simp [dm, ex, Gauge.real, y, z])
    exacts [by simpa [u] using congrFun l (i.castAdd n), by simpa [u] using congrFun l (i.natAdd m)]
  · induction i using Fin.addCases with
    | left i => simpa [u] using! congrFun (p c v.1) i
    | right i => simpa [u] using! congrFun (q c v.2) i⟩

end

def Copy.andThen {Y'' : X.Over} {M'' : Y''.Mod H} (f : Copy 1 M M') (g : Copy 1 M' M'') : Copy 1 M M'' where
  lim a b := (g.lim a b).comp (f.lim a b)
  comp p q u v := by simp [f.comp p q, g.comp p q]
  rank u p q := (g.rank (fun j i => ModuleCat.ofHom (f.lim _ _ (u j i).hom)) p q).trans ((one_mul _).trans (f.rank u p q))
  hom u := g.hom (f.hom u)
  app u _ p q := by simp [g.app _ p q, f.app _ p q]

def copyOfRoof (C : Products.Copy 0 M M') : Copy 1 M M' where
  lim a b := .mk' (fun u => (C.map a b (ModuleCat.ofHom u)).hom) fun _ _ => congrArg ModuleCat.Hom.hom (map_add (C.map a b) ..)
  comp p q u v := congrArg ModuleCat.Hom.hom (C.comp p q (ModuleCat.ofHom u) (ModuleCat.ofHom v))
  rank u p q := (C.rank p q u).trans (one_mul _).symm
  hom u := .ofHom (C.hom u.toHom)
  app u a p _ := by simp only [Shifted.ofHom, GrMod.act_one, Category.comp_id, C.app _ p]; rfl

variable (M N) in
def toPair : M ⟶ pair M N := ⟨fun _ => ModuleCat.ofHom (.inl ..), fun a b x => ModuleCat.hom_ext (LinearMap.ext fun _ => Prod.ext rfl (map_zero (N.act a b x).hom).symm)⟩

variable (M N) in
def copyLeft : Copy 1 M (pair M N) where
  lim a b := .mk' (·.prodMap 0) fun _ _ => LinearMap.ext fun _ => Prod.ext rfl (add_zero 0).symm
  comp _ _ _ _ := rfl
  rank {α β _ _ a b} u _ _ := by
    rw [one_mul]
    refine .trans (congrArg dm ?_) (length_map_of_injective (f := .piMap fun j => LinearMap.inl Y.Cᵐᵒᵖ (M.obj (b j)) (N.obj (b j))) (.piMap fun _ => LinearMap.inl_injective) _)
    rw [← LinearMap.range_comp, ← LinearMap.range_comp_of_range_eq_top (f := .piMap fun i => LinearMap.fst Y.Cᵐᵒᵖ (M.obj (a i)) (N.obj (a i))) _
      (LinearMap.range_eq_top.2 (.piMap fun _ => Prod.fst_surjective))]
    exact congrArg _ (LinearMap.ext fun v => funext fun j => by simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum])
  hom u := ⟨fun a b => (u.app a b).prodMap 0, fun _ _ _ _ p q x v => Prod.ext (u.comm p q x v.1) (map_zero (N.act _ _ x).hom).symm⟩
  app _ _ _ _ := rfl

structure Copy.Reaches (g : Copy 1 M M') (a₀ : Deg H) (G : GradedSubmodules (power M κ)) (W : GradedSubmodules (power M' κ)) : Prop where
  eq ⦃a : Deg H⦄ : IsAmple (Y.all.rich H) (a - a₀) → W.1 a = copied g (G.1 a)
  near ⦃h : Deg H⦄ : IsAmple (Y.all.rich H) h → letI N := koszulPassCostBound (d + 1) (d + 1) (d + 1); ∃ 𝔹, Same (Y'.all.axes H) 𝔹 ∧ 𝔹.h = h ∧
    ∀ ⦃c δ⦄, IsConvex (c - a₀ - (N + 1) • h).1 → 0 ≤ δ → IsNear (GradedSubmodules.mod G) h (ray h c N) δ → submoduleKoszulLength 𝔹.cen h W c ≤ 2 ^ N * δ
  cover ⦃a t : Deg H⦄ : IsAmple (Y.all.rich H) t → IsConvex (a - t - a₀).1 → ∀ ε > 0, ∃ s v : Deg H, IsAmple (Y'.all.rich H) v ∧ IsConvex (s - (a - t)).1 ∧ IsConvex (a - (v + s)).1 ∧
    ∃ (k : ℕ) (u : κ → Fin k → Shifted M' s), letI R := (mat fun j i => (u j i).app v (v + s)).range; R ≤ W.1 (v + s) ∧ ex (W.1 (v + s)) R ≤ ε
  next ⦃a t : Deg H⦄ : IsAmple (Y.all.rich H) t → IsConvex (a - a₀ - ((d + 1) * (d + 1)) • t).1 → ∀ T : GradedSubmodules (power M' κ), ex (W.1 (a + t)) (T.1 _) ≤ (d + 1) * ex (W.1 a) (T.1 a)

theorem range_corner {R A B A' B' α : Type} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B']
    [Fintype α] (u : κ → α → B →ₗ[R] A') : (mat fun j i => LinearMap.inl R A' B' ∘ₗ u j i ∘ₗ .snd R A B).range = (mat u).range.map ((LinearMap.inl R A' B').compLeft κ) := by
  rw [← LinearMap.range_comp, ← LinearMap.range_comp_of_range_eq_top (f := (LinearMap.snd R A B).compLeft α) _ (LinearMap.range_eq_top.2 Prod.snd_surjective.comp_left)]
  exact congrArg _ (LinearMap.ext fun v => funext fun j => by simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum])

theorem exists_sends (n₀) (L : Flat fun _ => M) (big : X.IsBig H) (thick : Summit.Model.Over.AreUniformlyThick tripleUltrafilter.toFilter fun _ => M) :
    ∃ U : Ultra n₀ tripleUltrafilter M (spread L.mod), ∀ a b u v, U.lim a b u (limVec L a v) = limVec L b fun q => u q (v q) := by
  obtain ⟨U, e⟩ := Roofs.exists_flat n₀ L big thick 1
  exact ⟨Roofs.ultraSpread U, fun a b u v => (congrArg (U.lim a b u) (Summit.Free.act_one L _).symm).trans ((e a b u v).trans (Summit.Free.act_one L _))⟩

section

variable [∀ a, IsLat Y.C (M.obj a)] [∀ a, IsLat Y.C (N.obj a)] {L : Flat fun _ => N} (U : Limits L) [∀ a, IsLat Y.flat.C ((spread L.mod).obj a)] {f : M ⟶ N}
  (iso : ∀ a : Deg H, IsConvex a.1 → IsIso (f.app a)) {F : Y.flat.Mod H} {C : Products.Copy 0 M N}
  (comm : ∀ (a b : Deg H) u, IsConvex a.1 → f.app a ≫ C.map a b u = u ≫ f.app b)

variable (F C) in
abbrev Limits.copy := ((copyOfRoof C).andThen (copyOfUltra U.U)).andThen (copyLeft _ F)

include iso comm

set_option maxHeartbeats 800000 in
theorem Limits.subspaceCopy_eq_map_inl (p : IsConvex a.1) (V : Submodule Y.Cᵐᵒᵖ (κ → M.obj a)) :
    copied (U.copy F C) V = (U.space (V.map ((f.app a).hom.compLeft κ))).map ((LinearMap.inl _ _ (F.obj a)).compLeft κ) := by
  have bij := (ConcreteCategory.isIso_iff_bijective _).1 (iso a p)
  have closure : (Rk.closure (V.map ((f.app a).hom.compLeft κ))).comap ((f.app a).hom.compLeft κ) = Rk.closure V := by
    rw [← Rk.closure_comap, Submodule.comap_map_eq_of_injective (f := (f.app a).hom.compLeft κ) bij.1.comp_left]
  ext x
  rw [mem_subspaceCopy (U.copy F C) p ((AddMonoidHom.inl _ (F.obj a)).comp ((limVec L a).comp ((f.app a).hom.toAddMonoidHom.compLeft I)))
    (fun u v => Prod.ext ((U.sends a a _ _).trans (congrArg (limVec L a) (funext fun q => congr($(comm a a (ModuleCat.ofHom u) p) (v q))))) rfl)
    fun x => ((limVec_surjective L).comp bij.2.comp_left x.1).imp fun v e u => Prod.ext (congrArg (U.U.lim a a fun _ => C.map a a (ModuleCat.ofHom u)) e.symm) rfl, Submodule.mem_map]
  constructor
  · rintro ⟨v, m, rfl⟩; exact ⟨_, (U.mem p ..).2 ⟨_, fun q => closure.ge (m q), rfl⟩, rfl⟩
  · rintro ⟨_, k, rfl⟩
    obtain ⟨v, m, rfl⟩ := (U.mem p ..).1 k
    obtain ⟨v, rfl⟩ := bij.2.comp_left.comp_left v
    exact ⟨v, fun q => closure.le (m q), rfl⟩

set_option maxHeartbeats 1600000 in
theorem Limits.covers [NeZero d] {r : ℝ} (pos : 0 < r) (steady : ∀ {h : Deg H}, IsConvex h.1 → Summit.Model.Over.IsSteady N h) (p : IsConvex a₀.1) (V : Submodule Y.Cᵐᵒᵖ (κ → M.obj a₀)) :
    ∃ W, (U.copy (Summit.Free.module Y pos H) C).Reaches a₀ (GradedSubmodules.gen (M := power M κ) V) W := by
  obtain ⟨W, eq, near⟩ := U.exists_limit_gradedSubmodule p (V.map ((onPower κ f).app a₀).hom)
  let i := toPair (spread L.mod) (Summit.Free.module Y pos H)
  have _ : HasLengths (Summit.Free.module Y pos H) := (isSheaf_of (Summit.Free.sheaf Y pos H)).lengths
  refine ⟨GradedSubmodules.map (onPower κ i) W, fun a am => ?_, fun h am => ?_, fun a t am first ε ε0 => ?_, fun _ _ => U.ex_next p eq (onPower κ i)⟩
  · rw [U.subspaceCopy_eq_map_inl iso comm (convex_add am.cv p), map_apply, eq a am, ← map_gen]; rfl
  · obtain ⟨𝔹, same, e, k⟩ := near am
    refine ⟨𝔹, same, e, fun c δ first δ0 reg => ?_⟩
    refine (koszulDefect_map_of_injective (z := 𝔹.cen) (e ▸ 𝔹.mem) (onPower κ i) (fun _ => (LinearMap.inl_injective (R := Y.flat.Cᵐᵒᵖ)).comp_left) W c).trans_le
      (k first δ0 (isNear_iff.2 fun 𝔸 _ e a m => ?_))
    subst e
    rw [← map_gen]
    refine (koszulDefect_map_le_of_kerLen_eq_zero 𝔸 (fun n => Rk.real_eq_zero (LinearMap.ker_eq_bot.2 ((ConcreteCategory.isIso_iff_bijective _).1 (iso _ ?_)).1.comp_left).le) _).trans (isNear_iff.1 reg 𝔸 rfl a m)
    exact convex_add (convex_add (convex_add first p rfl) (dom_ray (Y := Y) am.cv m).plus rfl) (convex_nsmul am.cv (n + 1))
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt ε0 (2 + Fintype.card κ : ℝ)
  obtain ⟨s, θ, θ0, lo, hi, thin, grow⟩ := exists_steady (a := a) U.sheaf (GradedSubmodules.gen (V.map ((onPower κ f).app a₀).hom)) am (convex_add first p) η0
  have v : IsAmple (Y.all.rich H) (θ • 𝐡) := IsAmple.polar.smul θ0
  have above : IsAmple (Y.all.rich H) (θ • 𝐡 + s - a₀) := add_sub_assoc _ s a₀ ▸ v.add (show IsConvex (s - a₀).1 from convex_add lo first)
  obtain ⟨k, φ, le, large⟩ := U.exists_cover (h := s) (steady (convex_add (convex_add lo first rfl) p)) p (V.map ((onPower κ f).app a₀).hom) above v.cv (U.big.smul θ0).3 pos
    (thin.anti (U.sheaf.toSheaf.finite _) (convex_of v.cv)) (sub_lt_self _ η0)
  refine ⟨s, θ • 𝐡, v, lo, hi, k, fun j l => ⟨fun a b => .inl .. ∘ₗ (slide (φ j l)).app a b ∘ₗ .snd .., fun _ _ _ _ p q x v =>
    Prod.ext ((slide (φ j l)).comm p q x v.2) (map_zero ((Summit.Free.module Y pos H).act _ _ x).hom).symm⟩, ?_⟩
  simp only [slide_app]
  rw [range_corner, map_apply, eq _ above]
  refine ⟨Submodule.map_mono le, (ex_map_le ((onPower κ i).app _).hom ..).trans ?_⟩
  rw [ex_of_le le, First.length_subspaceCopy _ (convex_add above.cv p)]; linarith only [grow, large, small]

end

set_option maxHeartbeats 800000 in
theorem IsSheaf.exists_covers [NeZero d] (s : IsSheaf M) (big : X.IsBig H) (pos : 0 < ε) : ∃ (M' : Y.flat.Mod H) (g : Copy 1 M M'), IsSheaf M' ∧ (∀ n₀, g.Keeps n₀) ∧
    (∀ ⦃a : Deg H⦄, IsConvex a.1 → Summit.Model.dim M' a = Summit.Model.dim M a + ε * X.vol a ∧
      ∀ ⦃v : Deg H⦄ ⦃r δ : ℝ⦄, IsConvex v.1 → 0 < δ → Kernels M a (v + δ • (convex P).polar H) r → Kernels M' a v r) ∧
    ∀ (κ : Type) [Fintype κ] ⦃a₀ : Deg H⦄, IsConvex a₀.1 → ∀ V, ∃ W, g.Reaches a₀ (GradedSubmodules.gen (M := power M κ) (a := a₀) V) W := by
  obtain ⟨N, f, ext, t⟩ := Products.exists_tidy s.toSheaf
  have plain := (t.steady (h := 𝐡) H.2).plain
  obtain ⟨L⟩ := Summit.Model.Over.nonempty_flat (M := fun _ => N) big (fun a => (ENNReal.exists_nat_gt (plain.isOver a).finite).imp fun _ l _ => l.le) t.thick
  obtain ⟨C, comm⟩ := ext.exists_copy (n₀ := 0) t.iso
  obtain ⟨U, sends⟩ := exists_sends 0 L big t.thick
  let U : Limits L := ⟨U, sends, ⟨plain, s.regular.of_iso f t.iso, fun ε p => (eventually_mem_nhdsWithin.and ((t.steady (h := 𝐡) H.2).kernels _ ε p)).exists⟩, big⟩
  have one : IsSheaf (spread L.mod) := isSheaf_of (t.flat L big).spread
  have two : IsSheaf (Summit.Free.module Y pos H) := isSheaf_of (Summit.Free.sheaf Y pos H)
  have _ := s.plain.space; have _ := plain.space; have _ := one.plain.space; have _ := two.plain.space
  have kernels {a v r} (k : Kernels (spread L.mod) a v r) : Kernels (pair (spread L.mod) (Summit.Free.module Y pos H)) a v r := add_zero r ▸ kernels_pair k fun x m u => by
    rw [add_zero]
    exact ((length_map_of_injective (Summit.Free.injective (a := a) (b := a + v) (s := x) (by rwa [add_sub_cancel_left]) (u.map _)) ⊤).symm.trans (congrArg dm (Submodule.map_top _))).le
  refine ⟨_, U.copy (Summit.Free.module Y pos H) C, ⟨isPlain_pair one.plain two.plain, isRegular_pair one.regular two.regular, fun ε p => (one.thick ε p).imp fun _ => .imp_right kernels⟩,
    fun n₀ a b φ p q l => ?_, fun a p => ⟨(dim_pair a).trans (congrArg₂ _ ((t.isLike L big).size p) (Summit.Free.dim_module p)), fun v r δ q z k =>
      kernels ((t.isLike L big).kernels p q z k)⟩, fun κ _ a₀ => U.covers t.iso comm pos t.steady⟩
  obtain ⟨U', sends'⟩ := exists_sends n₀ L big t.thick
  have _ := t.iso a p
  have same (a b u) : U.U.lim a b u = U'.lim a b u := ModuleCat.hom_ext (LinearMap.ext ((limVec_surjective L).forall.2 fun v => (U.sends a b u v).trans (sends' a b u v).symm))
  have one : (U.U.lim a a fun _ => C.map a a (𝟙 _)) = 𝟙 _ := by rw [(cancel_epi_id _).1 ((comm a a _ p).trans (Category.id_comp _)), U.U.id]
  have two : (U.U.lim a b fun _ => C.map a b (mul M a b (Transport.fixed Y ((X.chart n₀).x φ)))) = mul _ a b (Transport.fixed Y.flat ((X.chart n₀).x φ)) := by
    rw [(cancel_epi _).1 ((comm a b _ p).trans (f.comm ..)), same, U'.scalar l]
  exact LinearMap.ext fun v => Prod.ext (congr($two v.1).trans (congrArg (mul (spread L.mod) a b _) congr($one.symm v.1))) (map_zero (mul (Summit.Free.module Y pos H) a b _).hom).symm

end FormsAsCovers.Summit.Products.Rough
