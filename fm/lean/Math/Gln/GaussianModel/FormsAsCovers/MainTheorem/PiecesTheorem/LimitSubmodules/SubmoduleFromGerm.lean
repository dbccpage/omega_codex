import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.SolutionCovering
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.GenericWideSubmodule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.MacaulayBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.BoundedSubspaces

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Ends
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Model Model.Over
open Grand.Limit (Divisors)
open Yoneda hiding stack blocks along
open Inner.Folding (fresh)
open FormsAsCovers.Summit.Products (GradedSubmodules xs relLength_nonneg relLength_eq_zero_of_le relLength_mono₂ relLength_triangle₂)
open Tuples (img)

local notation "Cv" => Grand.Limit.IsConvex

variable {P F Ω Ω' C ρ α β κ : Type} [Divisors P] [OpField F] [OpField Ω] [OpField Ω'] [OpField C] [Fintype ρ] [DecidableEq ρ] [Fintype α] [Fintype β] [Fintype κ] {d : ℕ} {X : Model P d}
  {Y : X.Over} {H : (convex P).Convex} {V : Wide Y H} [∀ a, IsLat Y.flat.C (V.obj a)] {K : ∀ a, Submodule Y.flat.Cᵐᵒᵖ (V.obj a)} {S : Set Site} {g g' c c' o u : Deg H} {M : Y.Mod H}

theorem relLength_swap {A : Type} [AddCommGroup A] [Module Cᵐᵒᵖ A] [Module.Finite Cᵐᵒᵖ A] (U V : Submodule Cᵐᵒᵖ A) : xs U V = mass U - mass V + xs V U := by
  rw [relLength_eq_mass_sup_sub, relLength_eq_mass_sup_sub, sup_comm]; ring

theorem lies_steady (z : Subring.center Y.Ring) : Lies S (Y.steady z) := .of_fixed fun γ => (seq_smul ..).symm.trans (congrArg Y.seq (funext fun _ => smul_central γ z))

namespace IsSystem
variable {deg : ρ → Deg H} {x : α → α → Matrix ρ ρ Y.flat.Fn} {out : α} (h : IsSystem S K deg u x)
include h

theorem scalar {z : Subring.center Y.Ring} (m : z.1 ∈ Y.all.sec ↑(g' - g)) (e : c' - c = g' - g) : germ S K deg u x out g c ≤ (germ S K deg u x out g' c').comap (nearSectionMul V c c' (Y.steady z)) := by
  have p : Y.steady z ∈ Y.wideSec ↑(c' - c) := by rw [e]; exact steady_mem m
  have comm (t) : t * Y.steady z = Y.steady z * t := Subring.mem_center_iff.1 (seq_central fun _ => z.2) t
  refine sup_le ((h.wide p).trans (Submodule.comap_mono le_sup_left)) (iSup_le fun t => ?_)
  have q : t.1.2 ∈ Y.wideSec ↑(c' - (g' + deg t.1.1)) := by rw [← sub_sub, sub_eq_sub_iff_sub_eq_sub.1 e, sub_sub]; exact t.2.1
  rintro _ ⟨v, k, rfl⟩
  rw [Submodule.mem_comap, wideMul_wideMul_apply V t.2.1 p, ← comm, ← wideMul_wideMul_apply V (by rw [add_sub_add_right_eq_sub]; exact steady_mem m) q]
  exact mem_germ (h.roots_keeps (steady_mem m) (fun _ _ _ _ => comm _) k) q t.2.2

theorem corner_eq (m : g' - g ∈ principal Y H) : germ S K deg u x out g' = germ S K deg u x out g := by
  have le {g g' : Deg H} (m : g' - g ∈ principal Y H) : germ S K deg u x out g ≤ germ S K deg u x out g' := m.elim fun z c v k => by
    rw [← z.back V (add_sub_cancel_left c _) v]
    exact h.keeps (z.inv.mem (sub_add_cancel_left ..)) (lies_steady _) (h.scalar z.2.1 (add_sub_cancel_left c _) k)
  exact (le (neg_sub g' g ▸ neg_mem m)).antisymm (le m)

theorem mass_le (m : c' - c ∈ principal Y H) : mass (germ S K deg u x out g c) ≤ mass (germ S K deg u x out g c') := m.elim fun z => by
  rw [← mass_map (z.equiv V rfl).toLinearMap, LinearEquiv.ker, inf_bot_eq, show mass ⊥ = 0 by simp [mass], add_zero]
  exact mass_mono (Submodule.map_le_iff_le_comap.2 (h.keeps (z.mem rfl) (lies_steady _)))

end IsSystem

def turn {θ : Y.flat.Fnˣ} (p : θ.1 ∈ Y.wideSec 0) (q : θ⁻¹.1 ∈ Y.wideSec 0) (V : Wide Y H) (c : Deg H) : V.obj c ≃ₗ[Y.flat.Cᵐᵒᵖ] V.obj c := .ofLinearMap (nearSectionMul V c c θ) (nearSectionMul V c c θ⁻¹.1)
  (LinearMap.ext fun v => (wideMul_wideMul_apply V (self_mem c q) (self_mem c p) v).trans (by rw [θ.mul_inv, wideMul_self_one]; rfl))
  (LinearMap.ext fun v => (wideMul_wideMul_apply V (self_mem c p) (self_mem c q) v).trans (by rw [θ.inv_mul, wideMul_self_one]; rfl))

omit [∀ a, IsLat Y.flat.C (V.obj a)] in
theorem excess_conj (e : ∀ c, V.obj c ≃ₗ[Y.flat.Cᵐᵒᵖ] V.obj c) {U Z : ∀ c, Submodule Y.flat.Cᵐᵒᵖ (V.obj c)} (p : ∀ c, (K c).comap (e c).toLinearMap = K c) (q : ∀ c, (U c).comap (e c).toLinearMap = Z c)
    {a : β → Deg H} {b : κ → Deg H} {s t : κ → β → _} (h : ∀ j i v, e _ (nearSectionMul V (a i) (b j) (s j i) v) = nearSectionMul V _ _ (t j i) (e _ v)) :
    excess K b ((nearSectionBlockMap V (fun _ => .id) a b s).range ⊔ .pi .univ (Z <| b ·)) = excess K b ((nearSectionBlockMap V (fun _ => .id) a b t).range ⊔ .pi .univ (U <| b ·)) := by
  let f := LinearEquiv.piCongrRight (e <| b ·)
  have pi (U : ∀ c, Submodule Y.flat.Cᵐᵒᵖ (V.obj c)) : (Submodule.pi .univ fun j => (U (b j)).comap (e _).toLinearMap) = (Submodule.pi .univ (U <| b ·)).comap f.toLinearMap := rfl
  have comm : f.toLinearMap ∘ₗ nearSectionBlockMap V (fun _ => .id) a b s = nearSectionBlockMap V (fun _ => .id) a b t ∘ₗ (LinearEquiv.piCongrRight (e <| a ·)).toLinearMap :=
    LinearMap.ext fun v => funext fun j => by simp [f, nearSectionBlockMap_apply, h]
  conv_lhs => rw [← funext p, ← funext q]
  rw [excess, pi, pi, ← Rk.map_left, Submodule.map_sup, Submodule.map_comap_eq_of_surjective f.surjective, ← LinearMap.range_comp, comm, LinearEquiv.range_comp]; rfl

theorem excess_move (wide : IsWide K) {U : ∀ c, Submodule Y.flat.Cᵐᵒᵖ (V.obj c)} (keeps : ∀ ⦃a b : Deg H⦄ ⦃t⦄, t ∈ Y.wideSec ↑(b - a) → Lies Sᶜ t → U a ≤ (U b).comap (nearSectionMul V a b t))
    {J J' : Site ↪ Site} (p : ∀ t, J t ∉ S) (q : ∀ t, J' t ∉ S) {a : β → Deg H} {b : κ → Deg H} {s} (m : IsNear a b s) :
    letI f J := excess K b ((nearSectionBlockMap V (fun _ => .id) a b (QuaternionForms.move J <| s · ·)).range ⊔ .pi .univ (U <| b ·)); f J = f J' := by
  obtain ⟨e⟩ := (J.codRestrict Sᶜ p).antisymm (.subtype _)
  let I := e.toEmbedding.trans (.subtype _)
  suffices ∀ J : Site ↪ Site, (∀ t, J t ∉ S) → excess K b ((nearSectionBlockMap V (fun _ => .id) a b (QuaternionForms.move I <| s · ·)).range ⊔ .pi .univ (U <| b ·)) =
    excess K b ((nearSectionBlockMap V (fun _ => .id) a b (QuaternionForms.move J <| s · ·)).range ⊔ .pi .univ (U <| b ·)) from (this J p).symm.trans (this J' q)
  intro J p
  obtain ⟨θ, x, y, conj⟩ := exists_mover ((J.codRestrict Sᶜ p).trans e.symm.toEmbedding) s
  let f := turn (θ := θ.map (moveHom I).toMonoidHom) (move_mem I x) (move_mem I y) V
  have off (t : Y.flat.Fn) : Lies Sᶜ (QuaternionForms.move I t) := (lies_move I (Nominal.lies t)).mono (Set.image_subset_iff.2 fun t _ => (e t).2)
  have fix {U : ∀ c, Submodule Y.flat.Cᵐᵒᵖ (V.obj c)} (k : ∀ ⦃a b : Deg H⦄ ⦃t⦄, t ∈ Y.wideSec ↑(b - a) → Lies Sᶜ t → U a ≤ (U b).comap (nearSectionMul V a b t)) (c) : (U c).comap (f c).toLinearMap = U c :=
    le_antisymm (fun v m => (f c).symm_apply_apply v ▸ k (self_mem c (move_mem I y)) (off _) m) (k (self_mem c (move_mem I x)) (off _))
  refine excess_conj f (fix fun _ _ _ m _ => wide m) (fix keeps) fun j i v => (wideMul_wideMul_apply V (move_mem I (m j i)) (self_mem _ (move_mem I x)) v).trans
    (.trans (congrArg (nearSectionMul V _ _ · v) ?_) (wideMul_wideMul_apply V (self_mem _ (move_mem I x)) (move_mem J (m j i)) v).symm)
  have k := congrArg (moveHom I) ((Units.eq_mul_inv_iff_mul_eq _).1 (conj j i)).symm
  rw [map_mul, map_mul] at k
  exact k.trans (congrArg (· * _) ((move_move ..).trans (congrArg (QuaternionForms.move · _) (DFunLike.ext _ _ fun t => congrArg Subtype.val (e.apply_symm_apply _)))))

variable [Consts Y.C F] [Serves Y.C F] {Ξ : Exchange Y.C F} {T : NearSectionPair H Ξ} {φ : F →ₒ Ω} {ψ : F →ₒ Ω'} {Γ : Standard Ξ φ T.reserved} {𝓦 : Plane Ξ ψ T.reserved}

theorem nears_of_covers {L : Flat fun _ => M} {Φ : Up 𝓦.E →+* C} {c : α → Deg H} {n : α → ℕ} {𝒪} {E : ∀ r, T.Frame L 𝒪 (c r) (n r)} {𝒩 𝒦 Z} {a ε : ℝ} (h : 𝓦.Covers Φ E 𝒩 Z)
    (clears : T.Clears) (lim : Tendsto (fun t : ℕ => mass (𝒩 (t, t)) / t ^ 2) atTop (𝓝 a)) (le : a ≤ mass Z) (pos : 0 < ε)
    (part : ∀ᶠ t : ℕ in atTop, xs (𝒦 (t, t)) (𝒩 (t, t)) = 0 ∧ xs (𝒩 (t, t)) (𝒦 (t, t)) ≤ ε / 4 * t ^ 2) :
    ∃ (β : Type) (_ : Fintype β) (y : Matrix _ β (Up 𝓦.E)), 𝓦.Nears E 𝒦 (Mx.img y) ε ∧ Yoneda.Close ε Z (Mx.img (y.map Φ)) := by
  obtain ⟨𝒵, β, _, y, same, near, inside⟩ := h (ε / 4) (by positivity)
  have gap := lim.sub (same.diag clears)
  have low : -(ε / 4) ≤ a - mass (Mx.img y) := ge_of_tendsto gap <| (inside.and (eventually_gt_atTop 0)).mono fun t ⟨k, _⟩ => by
    rw [← sub_div, le_div_iff₀ (by positivity)]; linarith only [k, (relLength_nonneg ..).trans_eq (relLength_swap (𝒩 (t, t)) (𝒵 (t, t)))]
  have e := relLength_swap (Mx.img (y.map Φ)) Z
  rw [mass_img, FormsAsCovers.Summit.Weak.Action.rk_map, ← mass_img] at e
  refine ⟨β, _, y, ⟨𝒵, _, same, and_self_iff.2 ((relLength_eq_zero_of_le le_rfl).trans_le pos.le), ?_⟩, by linarith only [near, pos], by linarith only [e, low, le, near, pos]⟩
  filter_upwards [inside, part, gap.eventually_le_const (u := ε / 2) (by linarith only [(relLength_nonneg ..).trans_eq e, near, le, pos]), eventually_gt_atTop 0] with t x y k _
  rw [← sub_div, div_le_iff₀ (by positivity)] at k
  have z : 0 ≤ ε * t ^ 2 := by positivity
  exact ⟨(relLength_triangle₂ _ (𝒩 _) _).trans (by linarith only [x, y.1, k, z, relLength_swap (𝒩 (t, t)) (𝒵 (t, t))]), (relLength_triangle₂ _ (𝒩 _) _).trans (by linarith only [x, y.2, z])⟩

variable {B : Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {R : GradedSubmodules M} {J : Lim M V} {E : Term Y H} {l : ρ → ℕ} {σ : Scaled (Y := Y) (GradedSubmodules.quot R) N o (l · • E.h)} [IsChain Y (l · • E.h)]

variable (σ) in
theorem lies_fresh {s} (m : s ∈ fresh Y (l · • E.h) S) : Lies (N.site '' S)ᶜ (σ.G.fold s) := by
  obtain ⟨U, sub, few, on⟩ := Lies.exists_countable m
  refine ⟨B.rows ∪ N.site '' U, Set.union_subset (Set.subset_compl_comm.1 ((Set.image_subset_range ..).trans (Sites.inner σ.R).range_site.le))
    ((Set.image_mono sub).trans (Set.image_compl_subset N.site.injective)), (B.countable.mono Set.subset_union_left).union (few.image _), fun g k => ?_⟩
  obtain ⟨γ, e⟩ := (Sites.inner σ.R).exists_perm (k · <| .inl ·)
  exact (σ.G.fold_copy (k · <| .inl ·) e s).symm.trans (congrArg _ (Subtype.ext (on.fixed fun t m => N.site.injective ((e t).symm.trans (k _ (.inr ⟨t, m, rfl⟩))))))

variable (σ) in
theorem le_line (r) (p : Op A.L) : rk (img (σ.G.fold (cut fun _ : Unit => r)) p.range) ≤ mass (Sites.line σ.G r p) := by
  have mem : A.ι (σ.G.fold (cut fun _ : Unit => r) * p) ∈ Ideal.span (.range (Sites.point σ.G r p)) := by
    rw [← σ.G.sum_tile (σ.G.fold _), Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_mul, map_sum]
    refine sum_mem fun i _ => ?_
    rw [mul_assoc, map_mul, Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_mul, map_sum]
    refine Ideal.mul_mem_left _ _ (sum_mem fun t _ => ?_)
    have j := Sites.joins_block σ.G (cut fun _ : Unit => r) i.1 t
    simp only [Matrix.of_apply, σ.G.tile_fold]
    obtain rfl | n := eq_or_ne t r
    swap; · rw [(Sites.inner σ.R).null j (by simp [cut, place, alone, n, n.symm])]; simp
    refine Ideal.mem_span_range_iff_exists_fun.2 ⟨_, (congrFun (Matrix.mulVec_mulVec (A.ι ∘ Sites.slice σ.G t p) _ _) i.2).trans <|
      (congrArg (Matrix.mulVec · _ i.2) ((Sites.ι_act σ.R j).trans Matrix.map_mul).symm).trans ?_⟩
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, map_sum, map_mul, mul_assoc, Matrix.map_apply, Function.comp, Sites.slice]; rfl
  obtain ⟨c, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 mem
  have k := Mx.rk_mul_le_right (Matrix.replicateRow Unit fun i : Σ _ : Unit, _ => c i.2) (Matrix.replicateCol Unit fun i : Σ _ : Unit, _ => Sites.point σ.G r p i.2)
  replace k := (FormsAsCovers.Summit.Prime.Yoneda.norm_le_rk _ ()).trans k
  rw [← mass_img (Matrix.replicateCol Unit _), Sites.img_eq_iSup, iSup_unique, Matrix.replicateRow_mul_replicateCol_apply, dotProduct, Fintype.sum_sigma, Fintype.sum_unique] at k
  refine le_trans (le_of_eq ?_) k
  rw [← Tuples.img_top, ← Tuples.img_mul, Tuples.img_top]; exact ((congrArg norm e).trans (norm_hom A.ι.toRingHom _)).symm

namespace Term.Twists.Pinned
variable {m γ : ℝ} {W : E.Twists σ m} {Z : A.L.Sub Unit} {model} (G : W.Pinned K Γ Z γ model)

theorem isSystem {V' : Wide Y H} {K'} (wide : IsWide (V := V') K') : IsSystem (TestsBoundedBy.odd '' G.sites) K' (l · • E.h) (T.deg (whole G.u)) (G.x · · |>.2) :=
  ⟨wide, G.few.1.image _, fun j i r s => wideSec_mono (le_of_eq (congrArg _ (by dsimp only; abel))) ((G.mem j i).2.1 r s), fun _ _ _ _ => lies_move _ ((G.mem ..).2.2 ..)⟩

protected abbrev germ {V' : Wide Y H} (K' : ∀ a, Submodule Y.flat.Cᵐᵒᵖ (V'.obj a)) := germ (TestsBoundedBy.odd '' G.sites) K' (l · • E.h) (T.deg (whole G.u)) (G.x · · |>.2) 0

theorem plain : IsSystem (V := σ.L.wide) (TestsBoundedBy.odd '' G.sites) (fun _ => ⊥) (l · • E.h) (T.deg (whole G.u)) (G.x · · |>.2) := G.isSystem fun _ _ _ _ => bot_le

abbrev back (c) := turn G.mover.choose_spec.1 G.mover.choose_spec.2.1 σ.L.wide c

def shown (g c : Deg H) : Submodule Y.flat.Cᵐᵒᵖ (σ.L.wide.obj c) := (G.germ (V' := σ.L.wide) (fun _ => ⊥) g c).comap (G.back c).toLinearMap

theorem shown_iff {v} : v ∈ G.shown g c ↔ G.back c v ∈ G.germ (V' := σ.L.wide) (fun _ => ⊥) g c := Submodule.mem_comap

theorem back_comm {t} (m : t ∈ Y.wideSec ↑(c' - c)) (off : Lies G.sitesᶜ t) (v) : G.back c' (nearSectionMul σ.L.wide c c' t v) = nearSectionMul σ.L.wide c c' t (G.back c v) :=
  (wideMul_wideMul_apply _ m (self_mem _ G.mover.choose_spec.1) v).trans (.trans (by rw [(Apart.commute ⟨_, G.mover.choose_spec.2.2.1, off⟩).eq]) (wideMul_wideMul_apply _ (self_mem _ G.mover.choose_spec.1) m v).symm)

theorem keeps_shown {t} (m : t ∈ Y.wideSec ↑(c' - c)) (off : Lies (G.sites ∪ TestsBoundedBy.odd '' G.sites)ᶜ t) : G.shown g c ≤ (G.shown g c').comap (nearSectionMul σ.L.wide c c' t) := fun v k => by
  have := σ.taut.space
  rw [Submodule.mem_comap, G.shown_iff, G.back_comm m (off.mono (compl_le_compl le_sup_left)) v]
  exact G.plain.keeps m (off.mono (compl_le_compl le_sup_right)) (G.shown_iff.1 k)

set_option maxHeartbeats 800000 in
theorem mem_shown {v y} (sol : y ∈ solve (fun i j => T.on σ.L (l · • E.h + o) v (v + whole G.u) (G.x i j).2) 0) (t : fresh Y (l · • E.h) G.U) (r) :
    T.on σ.L (l · • E.h + o) v v (T.spread t.1) y r ∈ G.shown (o + T.deg v) _ := by
  have := σ.taut.space
  obtain ⟨⟨y, null, rfl⟩, mem, -, lies, conj⟩ := And.intro (mem_solve.1 sol) G.mover.choose_spec
  have cast {a b : Deg H} (e : a = b) : G.mover.choose.1 ∈ Y.wideSec ↑(b - a) := by rwa [e, sub_self]
  have row (i) := cast (a := l i • E.h + o + T.deg v) (b := o + T.deg v + l i • E.h) (by abel)
  have sol : (fun i => nearSectionMul σ.L.wide _ (o + T.deg v + l i • E.h) G.mover.choose (y 0 i)) ∈
      solved (V := σ.L.wide) (fun _ => ⊥) (o + T.deg v + l · • E.h) (o + T.deg v + l · • E.h + T.deg (whole G.u)) (G.x · · |>.2) 0 := by
    refine (mem_solved ..).2 ⟨fun a i => nearSectionMul σ.L.wide _ _ G.mover.choose (y a i), fun j r => (Submodule.mem_bot _).2 ?_, rfl⟩
    have k := congrArg (nearSectionMul σ.L.wide _ (o + T.deg v + l r • E.h + T.deg (whole G.u)) G.mover.choose) (congrFun (null j) r)
    simp only [Finset.sum_apply, NearSectionPair.on_apply] at k
    refine .trans ?_ (k.trans (map_zero _))
    refine .trans (Finset.sum_congr rfl fun i _ => .trans (Finset.sum_congr rfl fun s _ => ?_) (map_sum ..).symm) (map_sum ..).symm
    exact (wideMul_wideMul_apply σ.L.wide (row s) (G.plain.near (o + T.deg v) j i r s) _).trans (.trans (congrArg (nearSectionMul σ.L.wide _ _ · (y i s)) ((Units.eq_mul_inv_iff_mul_eq _).1 (conj j i r s)))
      (wideMul_wideMul_apply σ.L.wide (NearSectionPair.near_wide (T := T) (a := (l · • E.h + o)) (v := v) (w := v + whole G.u) (x := (G.x j i).2) (by rw [add_sub_cancel_left]; exact (G.mem j i).2.1) r s)
        (cast (b := o + T.deg v + l r • E.h + T.deg (whole G.u)) (by rw [map_add]; abel)) (y i s)).symm)
  rw [NearSectionPair.on_apply]
  refine sum_mem fun i _ => ?_
  have off : Lies (G.sites ∪ TestsBoundedBy.odd '' G.sites)ᶜ (T.spread t.1 r i) := ((lies_move T.free ((Lies.apply (x := fun a b => t.1.1 a b) t.2 r).apply i)).of (y := Y.seq _)
    fun _ e => (seq_smul ..).symm.trans (congrArg Y.seq e)).mono (Set.image_subset_iff.2 fun _ n m => n (G.few.2 m))
  have near {a b : Deg H} (e : b - a = l r • E.h - l i • E.h) : T.spread t.1 r i ∈ Y.wideSec ↑(b - a) :=
    wideSec_mono (le_of_eq (congrArg _ (by simp [e]))) (Sites.spread_near (T := T) (o := 0) t.1 r i)
  have first := near (a := l i • E.h + o + T.deg v) (b := l r • E.h + o + T.deg v) (by abel)
  have next := near (a := o + T.deg v + l i • E.h) (b := l r • E.h + o + T.deg v) (by abel)
  have k := mem_germ (deg := (l · • E.h)) (r := i) (v := nearSectionMul σ.L.wide (l i • E.h + o + T.deg v) _ G.mover.choose (y 0 i)) ⟨_, sol, rfl⟩ next (off.mono (compl_le_compl le_sup_right))
  rw [wideMul_wideMul_apply σ.L.wide (row i) next, ← (Apart.commute ⟨_, lies, off.mono (compl_le_compl le_sup_left)⟩).eq, ← wideMul_wideMul_apply σ.L.wide first (cast rfl)] at k
  exact G.shown_iff.2 k

variable (big : X.IsBig H) (taut : IsTaut M) (fills : ∀ a, J.Fills (R.1 a) (K a))
include big taut fills

theorem excess_shown {a : β → Deg H} {b : κ → Deg H} {s} (m : IsNear a b s) (off : ∀ j i, Lies G.sitesᶜ (s j i)) :
    excess (V := σ.L.wide) (fun _ => ⊥) b ((nearSectionBlockMap σ.L.wide (fun _ => .id) a b s).range ⊔ .pi .univ (G.shown g <| b ·)) =
      σ.w * excess K b ((nearSectionBlockMap V (fun _ => .id) a b s).range ⊔ .pi .univ (G.germ K g <| b ·)) :=
  (excess_conj G.back (fun _ => LinearEquiv.ker _) (fun _ => rfl) fun j i => G.back_comm (m j i) (off j i)).trans (excess_germ big taut fills σ (G.isSystem (isWide big taut fills σ)) m)

variable (cv : Grand.Limit.IsConvex E.h.1) (ample : ∃ δ > (0 : ℝ), Grand.Limit.IsConvex (E.h - δ • Tests.Space.polar H).1) (base : ∀ v ≥ 0, IsBase (d := d) E.h (T.deg v))
include cv ample base

theorem mass_germ (i a) : mass (G.germ (V' := σ.L.wide) (fun _ => ⊥) (E.g i) (E.g i + a • E.h)) ≤ σ.w * length K (along T K G.U (G.Z i)) a := by
  obtain ⟨δ, pos, ample⟩ := ample
  have k := G.isSystem (isWide big taut fills σ)
  have e := excess_germ (g := E.g i) (out := 0) big taut fills σ k (a := fun _ : Empty => 0) (b := fun _ : Unit => E.g i + a • E.h) (s := 0) fun _ => nofun
  simp only [LinearMap.range_eq_bot.2 (Subsingleton.elim _ _), bot_sup_eq, excess, Rk.pi, Fintype.sum_unique] at e
  have null := null_of_le (k.germ_eq (T := T) (out := 0) (g := E.g i) cv (fun a b c => J.isDense taut big pos (sub_add_sub_cancel (b - a) E.h _ ▸ c.add ample)) (base 0 le_rfl) G.countable
    (fun _ m => G.few.2 (.inl m)) a).2
  rw [G.span] at null
  exact e.trans_le (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (Rk_finite _ _) ((Rk.triangle _ (along T K G.U (G.Z i) a) _).trans (by rw [null, zero_add]))) σ.pos.le)

set_option maxHeartbeats 1600000 in
theorem nears [Fact (Sites.Injects σ.R)] {ι : C →+* Up 𝓦.E} {Φ} (agree : Sites.Agree (l · • E.h) σ.R Γ 𝓦 ι Φ) {p : Op A.L} (range : p.range = Z) (r) {ε} (ε0 : 0 < ε) :
    ∀ᶠ j in atTop, ∃ (β : Type) (_ : Fintype β) (y : Matrix _ β (Up 𝓦.E)),
      𝓦.Nears (fun _ : Unit => (σ.R _ (σ.G.isConvex r)).1.1) (Sites.family T σ.L (l r • E.h) o (G.shown (E.g j))) (Mx.img y) ε ∧ Yoneda.Close ε (Sites.line σ.G r p) (Mx.img (y.map Φ)) := by
  have := σ.taut.space
  have k := G.plain
  let U (w v : ℝ × ℝ) := G.germ (V' := σ.L.wide) (fun _ => ⊥) (o + T.deg w) (l r • E.h + o + T.deg v)
  have rate (U : ∀ v, Submodule Y.flat.Cᵐᵒᵖ (σ.L.wide.obj (l r • E.h + o + T.deg v)))
      (kept : ∀ ⦃v w⦄ ⦃z : Subring.center Y.Ring⦄, z.1 ∈ Y.all.sec (T.deg (w - v)) → U v ≤ (U w).comap (nearSectionMul σ.L.wide _ _ (Y.steady z))) :=
    (σ.spans.comp fun _ : Unit => r).exists_rate (N := fun v => .pi .univ fun _ => U v) fun v w z m => by
      rintro _ ⟨x, k, rfl⟩ i _; rw [NearSectionPair.on_scalar]; exact kept m (k i trivial)
  have one {c} (U : Submodule Y.flat.Cᵐᵒᵖ (σ.L.mod.obj c)) : mass (Submodule.pi .univ fun _ : Unit => U) = mass U := by
    rw [mass, ← Submodule.pi_univ_bot, Rk.pi, Fintype.sum_unique]; rfl
  simp only [one] at rate
  obtain ⟨t, total, -⟩ := rate (fun _ => ⊥) fun _ _ _ _ => bot_le
  obtain ⟨s, first, -⟩ := rate (fun v => U v v) fun v w z m => k.scalar (by rwa [add_sub_add_left_eq_sub, ← map_sub]) (by abel)
  have grows : Grows (fun v => mass (U v v)) (t - s) := by simpa only [show mass ⊥ = 0 by simp [mass], sub_zero, sub_sub_cancel] using! total.sub first
  have le : t - s ≤ mass (Sites.line σ.G r p) := by
    refine le_trans (le_of_tendsto_of_tendsto (Tendsto.comp grows W.large) (G.shows.tendsto fills G.kept (f := fun _ : Unit => r) (fun _ _ _ => rfl) _ _ rfl) (W.eq.mono fun i e => ?_))
      (range ▸ le_line σ r p)
    have x := (k.mass_le (c := l r • E.h + o + T.deg (whole (W.v i))) (Set.mem_of_eq_of_mem (by abel) e)).trans (G.mass_germ big taut fills cv ample base i (l r))
    rw [k.corner_eq e] at x
    exact (div_le_div_of_nonneg_right x (by positivity)).trans_eq ((mul_div_right_comm ..).trans (congrArg _ 
      ((rankOn_one K (along T K G.U (G.Z i)) fun _ : Unit => l r).trans (Fintype.sum_unique _)).symm))
  have covers := agree.covers (G := σ.G) σ.spans (G.mem · · |>.1) (G.mem · · |>.2.1) (fun s : fresh Y (l · • E.h) G.U => s.1) (i := 0) (r := r) (y := p)
    (𝒩 := fun v => Sites.family T σ.L (l r • E.h) o (G.shown (o + T.deg (v + 1))) v) (fun s v y m => G.mem_shown m s r) <| by
      have e := G.fills 1
      simp only [one_mul, σ.G.fold.map_one, Tuples.img_one] at e
      refine le_antisymm ((relLength_mono₂ ((Submodule.span_singleton_le_iff_mem p (Yoneda.inside Z)).2 range.le) le_rfl).trans ((mass_sub (iSup_le fun s => ?_)).ge.trans ?_)) (relLength_nonneg ..)
      · exact (Submodule.map_mono G.inside).trans ((inside_img ..).ge.trans fun _ m => le_trans m (G.keeps _ (lies_fresh σ s.2)))
      rw [e, mass, Rk_inside, ENNReal.toReal_ofReal (rk_nonneg _), sub_self]
  have same {c} (X Y : Submodule _ (σ.L.wide.obj c)) := congrArg ENNReal.toReal (Rk.comap_eq (f := ((LinearEquiv.funUnique Unit _ _).trans (G.back c)).toLinearMap) (LinearEquiv.surjective _) X Y)
  have unit : whole 1 = 1 := by ext <;> simp [whole]
  filter_upwards [W.eq, W.large.eventually_ge_atTop 1, (Tendsto.comp first W.large).eventually_lt_const (lt_add_of_pos_right s (div_pos ε0 four_pos))] with j e late small
  obtain ⟨s', second, bound⟩ := rate (U (whole (W.v j))) fun v w z m => k.keeps (steady_mem (by rwa [add_sub_add_left_eq_sub, ← map_sub])) (lies_steady z)
  rw [show G.shown (E.g j) = G.shown (o + T.deg (whole (W.v j))) by unfold shown Pinned.germ; rw [k.corner_eq e]]
  refine nears_of_covers covers agree.clears ((grows.shift 1).diag.congr fun n => congrArg (· / _) ?_) le ε0 ?_
  · rw [unit]; exact (same _ ⊥).symm.trans (congrArg (xs _) (LinearEquiv.ker _))
  filter_upwards [((second.sub first).shift 1).diag.eventually_le_const (u := ε / 4) (sub_lt_iff_lt_add'.2 ((bound _ late).trans_lt small)), eventually_gt_atTop 0,
    tendsto_square.eventually_ge_atTop (whole (W.v j))] with n gap _ above
  have null : Rk (U (whole (W.v j)) (((n : ℝ), (n : ℝ)) + 1)) (U (((n : ℝ), (n : ℝ)) + 1) _) = 0 := by
    obtain ⟨⟨δ, pos, ample⟩, w, w0, e⟩ := And.intro ample (exists_nonneg_add_of_le (above.trans (le_add_of_nonneg_right zero_le_one)))
    dsimp only [U]; rw [← e, map_add, show ∀ x y, l r • E.h + o + (x + y) = o + x + y + l r • E.h from fun _ _ => by abel, ← add_assoc]
    exact null_of_le fun _ => k.grows cv (fun a b c => (plainLim σ.L big σ.taut).isDense σ.taut big pos (sub_add_sub_cancel (b - a) E.h _ ▸ c.add ample)) (base w w0) _
  rw [unit, sub_sub_sub_cancel_left, div_le_iff₀ (by positivity)] at gap
  replace null := congrArg ENNReal.toReal null
  exact ⟨(same ..).trans null, (same ..).trans_le ((relLength_swap ..).trans_le ((add_le_add gap null.le).trans_eq (add_zero _)))⟩

end FormsAsCovers.Summit.Prime.Ends.Term.Twists.Pinned
