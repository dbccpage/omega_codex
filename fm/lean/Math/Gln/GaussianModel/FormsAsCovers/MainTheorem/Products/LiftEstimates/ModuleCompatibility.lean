import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.FamilyLift
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.AlmostRegularBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Rounding.AlmostExactness

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Filter Topology Products.Lat Products.Lat.Stage
open Order.Ideal (principal)
open Rough (subspaceDist subspaceDist_nonneg subspaceDist_comm subspaceDist_triangle)

variable {P ι : Type} [Divisors P] {d m C : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E E₁ E' : Stage F} {g s e : Point}
  {ν : Bool → ι → PolyFun (Deg H) →ₗ[ℝ] ℝ} {K : Rounding F.first} {π : ∀ n, Shifted (E.M n) 0} {Z N : (K.on E).Sub} {R S : (K.on E').Sub}

instance (m : Mult ι) (n a) : Rough.Finite' ((E.pow m).Y n).C (((E.pow m).M n).obj a) := hasLengths (E := E.pow m) n a

theorem null_le {f k u : ι → ℝ} (h : F.Null fun n => k n / u n) (p : ∀ n, 0 < u n) (z : ∀ n, 0 ≤ f n) (l : ∀ n, f n ≤ k n) : F.Null fun n => f n / u n :=
  squeeze_zero (fun n => div_nonneg (z n) (p n).le) (fun n => div_le_div_of_nonneg_right (l n) (p n).le) h

theorem sits_row {A B : E.Sub} (h : ∀ n, (A n).1 (F.deg g n) ≤ (B n).1 _) : Sits g (principal A) (principal B) :=
  le_of_unit (tendsto_excess₂ g A B) (.of_forall fun n => (Rk.real_eq_zero (h n)).trans_le (zero_mul _).ge)

def Shows (c : Lat.Copy E E') (g : Point) (Z : (K.on E).Sub) (R : (K.on E').Sub) : Prop :=
  F.Null fun n => subspaceDist ((R n).1 (F.deg g n)) (copied (c.level n) ((Z n).1 (F.deg g n))) / (K.on E').unit n

section

variable {c : Lat.Copy E E'} {I : (K.on E).Part} {I' : (K.on E').Part}

theorem Shows.sup (h : Shows c g Z R) (k : Shows c g N S) : Shows c g (Z ⊔ N) (R ⊔ S) := by
  have := Tendsto.add h k
  simp only [← add_div, add_zero] at this
  exact null_le this (K.on E').pos (fun _ => subspaceDist_nonneg ..) fun n => (congrArg _ (subspaceCopy_sup (c.level n) (F.convex_deg g n) ..)).trans_le (Rough.subspaceDist_sup_le ..)

theorem eventually_subspaceCopy_eq_push (h : (c.pow K.toMult).Holds g Z R) : ∀ᶠ n in F.𝒰, copied (c.level n) ((Z n).1 (F.deg g n)) = ((c.corner.pow K.toMult).push R n).1 _ := h.first.mono fun n h => by
  have := ((K.on E).isTame.plain n).space
  obtain ⟨p, x, y⟩ := h.exists_proj
  have cv := F.convex_deg g n
  refine (congrArg _ x.symm).trans ((subspaceCopy_range (c.level n) (α := Fin (K.q n)) (κ := Fin (K.q n)) cv cv p).trans (.trans (congrArg _ ?_) (y.trans ((c.isCorner.pow _).push cv R).symm)))
  exact LinearMap.ext fun v => funext fun i => (mat_apply ..).trans
    (Rough.Copy.pow_apply (f := c.level n) (u := entries p) (fun v i => congr($(mat_entries p) v i).symm.trans (mat_apply ..)) v i).symm

theorem shows_iff (t : (c.pow K.toMult).Tracks g I I') (a : Agree g (principal Z) I) : Shows c g Z R ↔ Agree g (principal R) ((c.corner.pow K.toMult).map I') := by
  suffices h : Tendsto (fun n => subspaceDist ((R n).1 (F.deg g n)) (copied (c.level n) ((Z n).1 (F.deg g n))) / (K.on E').unit n) F.𝒰 (𝓝 (gap g (principal R) ((c.corner.pow K.toMult).map I'))) from
    ⟨fun k => .of_gap (tendsto_nhds_unique h k), fun k => by rwa [k.gap] at h⟩
  have lim {W : Stage F} (Z : W.Sub) (I) : Tendsto (fun A => gap g (principal Z) (principal A)) (Union.large I) (𝓝 (gap g (principal Z) I)) :=
    have z : Tendsto (fun _ => Z) (Union.large I) (Union.large (principal Z)) := Union.large_principal Z ▸ tendsto_const_pure
    (tendsto_excess_large z tendsto_id g).add (tendsto_excess_large tendsto_id z g)
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  replace p : 0 < ε / 3 := by positivity
  obtain ⟨⟨N, S⟩, h, x, y⟩ := Frequently.exists <| Frequently.and_eventually t (((lim Z I).eventually_lt_const (a.gap.trans_lt p)).prod_mk
    (Metric.tendsto_nhds.1 ((lim R ((c.corner.pow K.toMult).map I')).comp (Union.tendsto_image (c.corner.pow K.toMult).gc_push.monotone_l I')) _ p))
  filter_upwards [eventually_subspaceCopy_eq_push h, (tendsto_subspaceDist_gap g Z N).eventually_lt_const x, Metric.tendsto_nhds.1 (tendsto_subspaceDist_gap g R ((c.corner.pow K.toMult).push S)) _ p] with n h x z
  refine (dist_triangle4 ..).trans_lt ((add_lt_add (add_lt_add (lt_of_le_of_lt ?_ x) z) y).trans_eq (add_thirds ε))
  have := E.pos n; have := E'.pos n; have := K.pos n
  have e : subspaceDist (copied (c.level n) ((Z n).1 (F.deg g n))) (copied (c.level n) ((N n).1 (F.deg g n))) = subspaceDist ((Z n).1 (F.deg g n)) ((N n).1 _) / (K.on E).unit n * (K.on E').unit n := by
    simp only [subspaceDist, excess_subspaceCopy (c.level n) (F.convex_deg g n)]; field_simp
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos ((K.on E').pos n), div_le_iff₀ ((K.on E').pos n), ← e, ← h]
  exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 ((subspaceDist_triangle ..).trans_eq (congrArg _ (subspaceDist_comm ..))), sub_le_iff_le_add'.2 (subspaceDist_triangle ..)⟩

theorem IsCopy.shows (h : IsCopy K c π g N R) : Shows c g (N ⊓ part K π) R := by
  obtain ⟨I, I', k, a, b⟩ := h.follows.first
  have top := Lat.Copy.Tracks.principal ((Lat.Copy.Holds.top (c := c.pow K.toMult) k.source.has.pos).push ((c.takes_endo (proj π)).pow _))
  rw [add_zero] at top
  have t : (c.pow K.toMult).Tracks g (I ⊓ principal (part K π)) (I' ⊓ principal (part K fun n => c.hom (π n))) := k.tracks.inf top
  have le := Order.Ideal.principal_le_iff.2 (Order.Ideal.mem_principal.2 h.inside)
  refine (shows_iff t (principal_inf N _ ▸ a.inf (.refl _))).2 (.trans (.trans ⟨.of_le (le_inf le_sup_left le), ?_⟩ (b.inf (.refl _))) ⟨?_, t.sits (c.isCorner.pow _)⟩)
  · exact inf_comm (principal (part K _)) _ ▸ sits_inf_sup (.of_le ((principal_inf ..).ge.trans (Order.Ideal.principal_le_iff.2 h.base))) (.of_le le)
  refine .of_frequently ((Union.eventually_mem _).mono fun A m => ?_).frequently
  refine (sits_row (B := (c.corner.pow K.toMult).push A) fun n v i => ?_).mono le_rfl ((Endo.map_principal ..).ge.trans ((Endo.gc _).monotone_l (Order.Ideal.principal_le_iff.2 m)))
  refine ((c.isCorner.pow _).push (F.convex_deg g n) A).ge ⟨v, i, funext fun j => ?_⟩
  exact (Rough.Copy.pow_corner (f := c.level n) v j).trans (corner_part c (F.convex_deg g n) (Order.Ideal.mem_principal.1 m.2 n _ i) j)

theorem IsInner.isCopy (h : IsInner (K.family E) g I N) (l : I ≤ crown K π) (shows : ∀ t, Shows c (g + t) N R) :
    IsCopy K c π g N ((R ⊔ K.rel E') ⊓ part K fun n => c.hom (π n)) := by
  refine ⟨h.isModule, h.tame, fun t => ?_, inf_le_right, le_inf (inf_le_right.trans le_sup_right) inf_le_left⟩
  obtain ⟨J, j, a⟩ := (h.isModule.add (fine K E) t).isDef
  obtain ⟨J', k⟩ := exists_copies c j
  have le := k.isDef.bot_le (fine K E')
  have b := (((shows_iff k.tracks a).1 (shows t)).sup (.refl _)).trans ⟨(k.tracks.sits (c.isCorner.pow _)).sup_le (.of_le le), k.sits⟩
  have inside := k.sits_of (copies_crown c π j.has) (a.2.trans ((h.sits t).mono le_rfl ((span_le _ _).trans l)))
  rw [principal_inf, principal_sup]
  exact ⟨J, J', k, a, ((b.inf (.refl _)).sup (.refl _)).trans ⟨.of_le (sup_le inf_le_left le),
    (((Sits.of_le le_rfl).inf inside).mono (inf_idem _).ge (inf_le_inf_left _ (sup_comm ..).le)).trans (Second.sits_modular le ..)⟩⟩

end

variable (L : Lift s m C ν E₁ E') (σ : Bool) (c : Lat.Copy E E₁) {κ : ι → Type} [∀ n, Fintype (κ n)] {u : ι → ℝ}

def Lift.Gives (u : ι → ℝ) (g : Point) (Z : ∀ n, GradedSubmodules (power (E.M n) (κ n))) (Z' : ∀ n, GradedSubmodules (power (E'.M n) (κ n))) : Prop :=
  F.Null fun n => subspaceDist ((Z' n).1 (F.deg g n)) (L.rows σ c n (Z n).1 (F.deg g n)) / u n

variable {L c}

theorem convex_lift (l : m • s ≤ g) (n) : IsConvex (F.deg g n - m • F.deg s n).1 := F.deg_nsmul m s n ▸ F.convex_le l n

theorem IsCopy.gives (h : IsCopy K (c.trans L.copy) π g N R) : L.Gives σ c (K.on E').unit (g + m • s) (N ⊓ part K π) (L.sub K σ R) := by
  have := tendsto_finsetSum univ fun (k : Fin m) _ => ((h.add (m • s)).add ((k.1 + 1) • s)).shows
  simp only [← sum_div, sum_const_zero] at this
  refine null_le this (K.on E').pos (fun _ => subspaceDist_nonneg ..) fun n => ?_
  refine (congrArg (subspaceDist · _) (L.sub_apply σ (π := fun n => c.hom (π n)) (convex_lift le_add_self n) h.inside)).trans_le
    ((Rough.subspaceDist_iSup_le ..).trans (sum_le_sum fun k _ => (Rough.subspaceDist_map_le ..).trans ?_))
  rw [F.deg_add (g + m • s), F.deg_nsmul]

section

variable {Y : X.Over} (M : Y.Mod H) {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {a b e : Deg H}

def curried (α β : Type) : power M (α × β) ≅ power (power M β) α :=
  ⟨⟨fun a => ModuleCat.ofHom (LinearEquiv.curry Y.Cᵐᵒᵖ (M.obj a) α β).1, fun _ _ _ => rfl⟩, ⟨fun a => ModuleCat.ofHom (LinearEquiv.curry Y.Cᵐᵒᵖ (M.obj a) α β).symm.1, fun _ _ _ => rfl⟩, rfl, rfl⟩

variable {M}

abbrev spread (Z : GradedSubmodules (power (power M β) α)) : GradedSubmodules (power M (α × β)) := Rough.pre (curried M α β).hom Z

theorem spread_sup (U Z : GradedSubmodules (power (power M β) α)) : spread (U ⊔ Z) = spread U ⊔ spread Z := GradedSubmodules.ext fun a =>
  (Submodule.orderIsoMapComap (LinearEquiv.curry Y.Cᵐᵒᵖ (M.obj a) α β)).symm.map_sup (U.1 a) (Z.1 a)

theorem spread_pow (Z : GradedSubmodules (power M β)) : (spread (GradedSubmodules.pow α Z)).1 = fun a => ⨆ r, (Z.1 a).map (mat fun j i => (M.act a a (if j = (r, i) then 1 else 0)).hom) := funext fun a => by
  have e (r : α) (v : β → M.obj a) (j : α × β) : mat (fun j i => (M.act a a (if j = (r, i) then 1 else 0)).hom) v j = if j.1 = r then v j.2 else 0 := by
    rw [mat_apply, Fintype.sum_eq_single j.2 fun i n => by simp [Prod.ext_iff, n.symm]]; by_cases h : j.1 = r <;> simp [Prod.ext_iff, h]
  refine le_antisymm (fun v m => Set.mem_of_eq_of_mem (funext fun j => ?_) (Submodule.sum_mem_iSup fun r => Submodule.mem_map_of_mem (m r trivial))) (iSup_le ?_)
  · simp only [Finset.sum_apply]; exact .symm ((sum_congr rfl fun r _ => e ..).trans (Fintype.sum_ite_eq ..))
  · rintro r _ ⟨v, m, rfl⟩ j -
    change (fun i => mat (fun j i => (M.act a a (if j = (r, i) then 1 else 0)).hom) v (j, i)) ∈ Z.1 a
    simp only [e]; split; exacts [m, zero_mem (Z.1 a)]

theorem spread_matrix (y : α → α → Subring.center (Y.all.Alg H)) (h : a + e = b) (Z : GradedSubmodules (power (power M β) α)) :
    (spread ((Shifted.matrix fun i j => .central (power M β) e (y i j)).map Z)).1 b = ((spread Z).1 a).map (mat fun j i => (M.act a b (if j.2 = i.2 then y j.1 i.1 else 0)).hom) := by
  have same (Z : GradedSubmodules (power (power M β) α)) (a) : (spread Z).1 a = _ := Submodule.comap_equiv_eq_map_symm (LinearEquiv.curry Y.Cᵐᵒᵖ (M.obj a) α β) (Z.1 a)
  rw [same, same, Shifted.map_apply _ h]
  refine (Submodule.map_comp ..).symm.trans (.trans (congrArg (Submodule.map · _) (LinearMap.ext fun v => funext fun j => ?_)) (Submodule.map_comp ..))
  change (Shifted.matrix fun i j => .central (power M β) e (y i j)).app a b v j.1 j.2 = _
  rw [Shifted.matrix_apply, Finset.sum_apply, LinearMap.comp_apply, mat_apply, Fintype.sum_prod_type]
  exact sum_congr rfl fun r _ => by rw [Fintype.sum_eq_single j.2 fun i n => by simp [n.symm], ite_eq_left rfl]; rfl

end

variable {σ} {K' : Rounding F.second} {A B : (K'.on (K.on E)).Sub} {A' B' : (K'.on (K.on E')).Sub}

variable (K') in
def twice (S Z : E.Sub) : (K'.on E).Sub := Z.pow _ ⊔ univ.sup fun l => (K'.endo E l).push (S.pow _)

variable (L σ c) in
def Lift.Gives₂ (g : Point) (A : (K'.on (K.on E)).Sub) (A' : (K'.on (K.on E')).Sub) : Prop :=
  L.Gives σ c (K'.on (K.on E')).unit g (fun n => spread (M := E.M n) (A n)) fun n => spread (M := E'.M n) (A' n)

theorem Lift.Gives.pow (h : L.Gives σ c (K.on E').unit g Z R) (l : m • s ≤ g) : L.Gives₂ σ c g (Z.pow K'.toMult) (R.pow _) := by
  obtain ⟨B, le⟩ := K'.le
  refine squeeze_zero (fun n => div_nonneg (subspaceDist_nonneg ..) (Stage.pos _ n).le) (fun n => ?_) (mul_zero B ▸ Tendsto.const_mul B h)
  have p := convex_lift (F := F) l n; have := K'.pos n; have pos := (K.on E').pos n
  refine (div_le_iff₀ (Stage.pos _ n)).2 (le_trans ?_ ((mul_le_mul_of_nonneg_right (le n) (subspaceDist_nonneg ((R n).1 (F.deg g n)) (L.rows σ c n (Z n).1 _))).trans_eq ?_)); swap
  · change _ = _ * (K'.ν n * (K.on E').unit n); generalize (K.on E').unit n = u at pos; field_simp
  simp only [Sub.pow]
  rw [spread_pow (M := E.M n), spread_pow (M := E'.M n), L.rows_iSup σ c p]
  refine (Rough.subspaceDist_iSup_le ..).trans ((sum_le_card_nsmul _ _ _ fun r _ => ?_).trans_eq (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul]))
  refine (congrArg _ (L.rows_map σ c p p (add_zero _) (V := (Z n).1) (y := fun j i => if j = (r, i) then 1 else 0) (y' := fun j i => if j = (r, i) then 1 else 0)
    (fun j i a b p q e => ?_) fun a b e => ?_)).trans_le (Rough.subspaceDist_map_le ..) <;> obtain rfl := (add_zero a).symm.trans e
  · split
    · simp only [GrMod.act_one]; exact ⟨p, p, rfl, rfl⟩
    · simp only [map_zero]; exact Lat.Copy.takes_zero _ p p
  · rfl

theorem Lift.Gives₂.sup (h : L.Gives₂ σ c g A A') (k : L.Gives₂ σ c g B B') (l : m • s ≤ g) : L.Gives₂ σ c g (A ⊔ B) (A' ⊔ B') := by
  have := Tendsto.add h k
  simp only [← add_div, add_zero] at this
  refine null_le this (K'.on (K.on E')).pos (fun _ => subspaceDist_nonneg ..) fun n => ?_
  have key {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (A B : GradedSubmodules (power (power (E.M n) β) α)) (A' B' : GradedSubmodules (power (power (E'.M n) β) α)) :
      letI f (A : GradedSubmodules (power (power (E.M n) β) α)) (A' : GradedSubmodules (power (power (E'.M n) β) α)) := subspaceDist ((spread A').1 (F.deg g n)) (L.rows σ c n (spread A).1 _)
      f (A ⊔ B) (A' ⊔ B') ≤ f A A' + f B B' := by
    dsimp only; rw [spread_sup, spread_sup]; exact (congrArg _ (L.rows_sup σ c (convex_lift l n) (spread A).1 (spread B).1)).trans_le (Rough.subspaceDist_sup_le ..)
  exact key (α := Fin (K'.q n)) (β := Fin (K.q n)) (A n) (B n) (A' n) (B' n)

theorem Lift.Gives₂.push (h : L.Gives₂ σ c g A A') (l : m • s ≤ g) (i) : L.Gives₂ σ c (g + Dir.two.by K'.e) ((K'.endo _ i).push A) ((K'.endo _ i).push A') := by
  refine null_le h (K'.on (K.on E')).pos (fun _ => subspaceDist_nonneg ..) fun n => ?_
  have key {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {e} (A : GradedSubmodules (power (power (E.M n) β) α)) (A' : GradedSubmodules (power (power (E'.M n) β) α))
      (y : α → α → Subring.center ((E.Y n).all.Alg H)) (y' : α → α → Subring.center ((E'.Y n).all.Alg H))
      (kept : ∀ j i ⦃a b : Deg H⦄, IsConvex a.1 → IsConvex b.1 → b - a = F.deg e n → ((c.trans L.copy).level n).Takes a b ((E.M n).act a b (y j i)).hom ((E'.M n).act a b (y' j i)).hom) :
      subspaceDist ((spread ((Shifted.matrix fun i j => .central (power (E'.M n) β) (F.deg e n) (y' i j)).map A')).1 (F.deg (g + e) n))
        (L.rows σ c n (spread ((Shifted.matrix fun i j => .central (power (E.M n) β) (F.deg e n) (y i j)).map A)).1 _) ≤ subspaceDist ((spread A').1 (F.deg g n)) (L.rows σ c n (spread A).1 _) := by
    rw [spread_matrix y' (F.deg_add ..).symm, L.rows_map σ c (convex_lift l n) (convex_lift (le_add_right l) n) (F.deg_add ..).symm
      (y' := fun j i : α × β => if j.2 = i.2 then y' j.1 i.1 else 0) (fun j k a b p q e => ?_) fun a b e => spread_matrix y e A]
    · exact Rough.subspaceDist_map_le ..
    split
    · exact kept _ _ p q (sub_eq_of_eq_add' e.symm)
    · simp only [ZeroMemClass.coe_zero, map_zero]; exact Lat.Copy.takes_zero _ p q
  refine key (α := Fin (K'.q n)) (β := Fin (K.q n)) (e := Dir.two.by K'.e) (A n) (A' n) (fun j k => (E.Y n).all.cen (F.deg (Dir.two.by K'.e) n) ⟨_, (F.two.forms_mem _ (K'.mem i n j k)).1⟩)
    (fun j k => (E'.Y n).all.cen (F.deg (Dir.two.by K'.e) n) ⟨_, (F.two.forms_mem _ (K'.mem i n j k)).1⟩) fun j k a b p q e => ?_
  rw [← e]; exact (c.trans L.copy).takes_form (K'.mem i n j k) p q e

theorem Lift.Gives.twice (h : L.Gives σ c (K.on E').unit g N S) (k : L.Gives σ c (K.on E').unit (g + Dir.two.by K'.e) Z R) (l : m • s ≤ g) :
    L.Gives₂ σ c (g + Dir.two.by K'.e) (twice K' N Z) (twice K' S R) := by
  unfold First.twice
  induction (univ : Finset (Fin (d + 1))) using Finset.cons_induction with
  | empty => simpa only [sup_empty, sup_bot_eq] using k.pow (le_add_right l)
  | cons i s _ ih => simpa only [sup_cons, sup_left_comm (Sub.pow _ _)] using ((h.pow l).push l i).sup ih (le_add_right l)

end FormsAsCovers.Summit.Products.First
