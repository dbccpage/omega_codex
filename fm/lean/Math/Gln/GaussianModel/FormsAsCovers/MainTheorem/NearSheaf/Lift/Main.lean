import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.RowUltrapowers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.KoszulRegularityIndependence
import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.Uniform
import Gln.GaussianModel.FormsAsCovers.NearClass.Thick.Sheaf

noncomputable section
namespace FormsAsCovers.Summit.Near
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology RamanujanBound RamanujanBound.Axes
open FormsAsCovers.Near (ThickOn)
open FormsAsCovers.Near.Lift (Acyclic Embedded Lifting DeformedStability IsLiftRank standardChargeRe point convolve homes)
open Grand.Lift (home)

variable {P : Type} [Divisors P] {d r : ℕ} {X : Model P d} {Y : X.Over} {H h : (convex P).Convex}

def Nef.incl (le : Deg h ≤ Deg H) : Nef h →+ Nef H := ⟨⟨fun g => ⟨Submodule.inclusion le g, g.2⟩, rfl⟩, fun _ _ => rfl⟩

namespace Room
variable {𝕊 : Room Y}

theorem acyclic_of_scalars {V : Nef H → Submodule 𝕊.Lᵐᵒᵖ (ℕ → 𝕊.L)} (shifts : ∀ {D s}, s ∈ Y.all.sec D → Shifts V D (𝕊.σ s))
    {y : Fin (r + 1) → Y.Ring} (m : ∀ j, y j ∈ Y.all.sec H) (c : ∀ j s, Commute (y j) s) (e : IsExact V (𝕊.σ <| y ·) (frame Y H).h) (le : Deg h ≤ Deg H) (g) :
    Acyclic (Y.all.axes h) (𝕊.σ.comp (frame Y h).val) fun k => (V (Nef.incl le (g + k • (frame Y h).h)) : Set (ℕ → 𝕊.L)) := by
  obtain ⟨x, chart, val⟩ := exists_chart_eq Y h
  have := IsExact.chart (B := ⊤) (u := (frame Y H).h) (h := Nef.incl le (frame Y h).h) (fun _ => Subring.mem_top _) (𝕊.σ.comp (Subring.subtype _)) (fun _ => shifts)
    (y := fun j => ⟨y j, Subring.mem_center_iff.2 fun s => (c j s).symm⟩) m e chart (le ((convex P).polar h).2)
  exact (congrArg (IsExact V · (Nef.incl le (frame Y h).h)) (funext fun i => congrArg 𝕊.σ (val i))).mpr this (Nef.incl le g)

abbrev regrade (le : Deg h ≤ Deg H) (N : 𝕊.Source H) : 𝕊.Source h where
  sec g := N.sec (Nef.incl le g)
  act_mem {g g' _ _} m := smul_mem_sec N (g := Nef.incl le g) (g' := Nef.incl le g') (Tests.Filtration.value_mem m) (add_sub_cancel g.1.1 g'.1.1).le
  exact := acyclic_of_scalars (V := N.sec) (fun m _ _ l _ => smul_mem_sec N m l) (fun j => Tests.Filtration.value_mem ((Y.all.axes H).mem j))
    (frame Y H).central N.exact le
  chi := .comap (Submodule.inclusion le).toAddMonoidHom 0 N.chi
  generators _ := N.generators _
  rank _ := (N.rank _).trans (congrArg _ (add_zero _).symm)
  seen _ := N.seen _

variable (Y H) in
abbrev inTower : Y.tower.space.Convex := ⟨H, X.exists_near H.2⟩

abbrev of (E : Embedded Y.tower H) : Room Y := ⟨E.L, E.j, E.σ, E.S, E.thick⟩

def free [NeZero d] (E : Embedded Y.tower H) (p : 0 ≤ H.1) : (of E).Source H :=
  let N := Embedded.source (H := inTower Y H) E p
  have le : Deg H ≤ Tests.Space.under (inTower Y H) := fun _ ⟨c, a, b⟩ => ⟨c, X.exists_near a, X.exists_near b⟩
  let i (g : Nef H) : (FormsAsCovers.Near.Lift.frame _ (inTower Y H)).nef := ⟨Submodule.inclusion le g, X.exists_near g.2⟩
  have shifts {D s} (m : s ∈ Y.all.sec D) : Shifts (N.sec <| i ·) D (E.σ s) := fun g g' l _ k =>
    (congrArg (E.σ · • _ ∈ _) (FormsAsCovers.Near.Lift.toFun_of (g := (i g').1 - (i g).1) (Y.sec_le (le_sub_iff_add_le'.2 l) m))).mp
      (N.act_mem (g := i g) (g' := i g') (Tests.Filtration.of_mem _ s) k)
  { sec g := E.f.up (Y.tower.Γ id g.1.1)
    act_mem {g g' _ _} m k := shifts (Tests.Filtration.value_mem m) (add_sub_cancel g.1.1 g'.1.1).le k
    exact := acyclic_of_scalars (𝕊 := of E) shifts (y := fun j => FormsAsCovers.Near.Lift.toFun _ _ ((Y.tower.whole.axes (inTower Y H)).x j))
      (fun j => let ⟨_, m, e⟩ := Tests.Filtration.exists_of ((Y.tower.whole.axes (inTower Y H)).mem j); by
        rw [← e, FormsAsCovers.Near.Lift.toFun_of m]; exact m) (FormsAsCovers.Near.Lift.frame _ (inTower Y H)).central (fun g => N.exact (i g)) le_rfl
    chi := .comap (Submodule.inclusion le).toAddMonoidHom 0 N.chi
    generators g := N.generators (i g)
    rank g := (N.rank (i g)).trans (congrArg _ (add_zero _).symm)
    seen g := N.seen (i g) }

theorem chi_free [NeZero d] (E : Embedded Y.tower H) (p : 0 ≤ H.1) {g : Deg H} (c : IsConvex g.1) : (free E p).chi g = X.vol g :=
  let a : (FormsAsCovers.Near.Lift.frame _ (inTower Y H)).nef := ⟨⟨g.1, g.2.imp fun _ => .imp X.exists_near X.exists_near⟩, X.exists_near c⟩
  ((free E p).rank ⟨g, c⟩).symm.trans (((Embedded.source (H := inTower Y H) E p).rank a).trans ((FormsAsCovers.Near.Lift.exists_vol (H := inTower Y H) p).choose_spec a))

variable (Y) in
theorem exists_free [NeZero d] (big : X.IsBig H) : ∃ (𝕊 : Room Y) (N : 𝕊.Source H), ∀ g : Deg H, IsConvex g.1 → N.chi g = X.vol g :=
  let ⟨E⟩ := FormsAsCovers.Near.Lift.nonempty_embedded (T := Y.tower) (X.exists_near H.2).choose_spec big.pos
  ⟨_, _, fun _ => chi_free E big.nonneg⟩

abbrev lifted {β ν ℛ} (Z : Lifting (𝕊.ambient h) β ν ℛ) : Room Y := ⟨Z.K', Z.j.comp 𝕊.j, Z.T.comp (𝕊.ambient h).toOwnSubring, homes, by
  have le : {home} ⊆ homes := singleton_subset_iff.2 (.inl rfl)
  have lies {T} {s : Y.Ring} (o : ∀ n, Lies T (s n)) : Lies ({home} ∪ TestsBoundedBy.even '' T) (Z.T ((𝕊.ambient h).toOwnSubring s)) :=
    Z.like.lies _ ((𝕊.thick.lies o).mono (union_subset_union_left _ 𝕊.thick.subset))
  refine ⟨FormsAsCovers.Near.Lift.countable_odd_index_set, FormsAsCovers.Near.Lift.odd_index_set_subset_range_odd, fun a => ?_, fun {g f} p q s => ?_, fun o => (lies o).mono (union_subset_union_left _ le),
    fun v _ l => ?_⟩
  · have e : (𝕊.ambient h).own.subtype ((𝕊.ambient h).toOwnSubring fun _ => emb _ _ a) = _ := 𝕊.thick.const a
    exact (Z.like.const _ (e ▸ (lies_ev _).mono disjoint_halves.subset_compl_right)).trans ((congrArg _ e).trans (map_ev ..))
  · obtain ⟨f', p', q'⟩ := Grand.Lift.exists_even g
    refine ((lies fun _ => Nominal.lies _).congr ?_).trans (Z.like.smul _ ((𝕊.ambient h).toOwnSubring (g • s)) (forall_mem_range.1 q')
      (𝕊.thick.smul p' (fun _ m => q' _ (𝕊.thick.subset m)) s))
    rintro t (rfl | ⟨t, -, rfl⟩); exacts [(q _ (le rfl)).trans (q' _ ⟨_, rfl⟩).symm, (p t).trans (p' t).symm]
  refine (FormsAsCovers.Near.Lift.Diffuse.like (y := (𝕊.ambient h).toOwnSubring _) (𝕊.thick.diffuse v l) Z.like 𝕊.thick.countable 𝕊.thick.subset (𝕊.thick.lies_even _)
    fun c o => ?_).mono le
  replace o := o.mono disjoint_halves.subset_compl_right
  exact ⟨fun b _ e f _ far => ((lies_move e o).apart (Grand.Lift.lies_range f b)
    (disjoint_left.2 <| by rintro _ ⟨t, m, rfl⟩ ⟨u, q⟩; exact far t m u q.symm)).commute, o.mono subset_union_right⟩⟩

end Room

open Infinity.Thickness Tests.Mods in
theorem keepsLimits [NeZero d] {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {s} {σ : Stability ((Y.all.axes h).Mod R)} (st : Standard s σ) (γ) :
    FormsAsCovers.Near.Lift.KeepsLimits σ (ThickOn (Y.all.cox h) γ) := fun L near => Metric.tendsto_nhds.2 fun ε p => by
  obtain ⟨c, c0, twist⟩ := exists_twist_le (R := R) (Y.all.cox h).toAmple γ
  obtain ⟨η, z, l⟩ := exists_pos_mul_lt (half_pos p) ((c + 1) * s.C)
  obtain ⟨M, C, thick, small, t⟩ := near η z
  filter_upwards [Tendsto.eventually_le_const (half_pos p) thick, Ioo_mem_nhdsGT one_pos] with δ k m
  have a : ‖res ((Y.all.cox h).form (δ • γ)) L‖ ≤ ‖res ((Y.all.cox h).form (δ • γ)) M‖ + ‖res ((Y.all.cox h).form (δ • γ)) C‖ :=
    t.elim (fun t => FinPart.isNorm.le_add (ext_of _ t)) fun t => (FinPart.isNorm.le_add (ext_of _ t)).trans_eq (add_comm ..)
  have b : ‖res ((Y.all.cox h).form (δ • γ)) C‖ ≤ ‖(tw (δ • γ)).obj C‖ + ‖C‖ :=
    (FinPart.isNorm.le₃ (ext_res _ C)).trans_eq (add_comm ..)
  have n : (c + 1) * ‖C‖ ≤ (c + 1) * (s.C * η) := by have := s.one_le_C; grw [st.norm_le C, small]
  rw [Real.dist_0_eq_abs, abs_of_nonneg (FinPart.norm_nonneg _)]
  linarith [twist δ (abs_le.2 ⟨by linarith [m.1], m.2.le⟩) C]

variable (Y) in
def HasNorm [NeZero d] (γ : Deg h) (ℓ : PolyFun (Deg h) →ₗ[ℝ] ℝ) (c : ℝ) : Prop :=
  ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (M : (Y.all.axes h).Mod R), ThickOn (Y.all.cox h) γ M → |ℓ (GradedComplexes.hilbert M)| ≤ c * ‖M‖

variable (d) [NeZero d]

def scale : Scale d := ⟨1 / 10, by simp, le_rfl, 0, (GradedComplexes.exists_standard d 0).choose ⊔ 1⟩

def slack : ℝ := 1 / 8 / (scale d).C

theorem liftMargin_pos : 0 < slack d := by have := (scale d).one_le_C; unfold slack; positivity

variable {d} {γ : Deg h} {ℓ : PolyFun (Deg h) →ₗ[ℝ] ℝ}

variable (h) in
abbrev charge (Y : X.Over) : PolyFun (Deg h) →ₗ[ℝ] ℝ := standardChargeRe (Y.all.axes h) (scale d)

theorem charge_point : charge h Y point = (GradedComplexes.charge (scale d)).eval 1 := by simp [standardChargeRe, GradedComplexes.charge, Polynomial.eval_finsetSum]

namespace HasNorm
variable (small : HasNorm Y γ ℓ (slack d)) (pos : 0 ≤ γ.1)
include small pos

open Infinity.Thickness in
theorem exists_deformedStability (t : ℝ) (l : |t| ≤ 2) (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] :
    ∃ D : DeformedStability (frame Y h) R (scale d) (charge h Y + t • ℓ), D.Q = ThickOn (Y.all.cox h) γ ∧ ∀ E, D.τ.proj 0 E = (charge h Y + t • ℓ) (GradedComplexes.hilbert E.obj) := by
  obtain ⟨σ, st⟩ := (GradedComplexes.exists_standard d 0).choose_spec (scale d) le_sup_left (Y.all.axes h) (Y.all.regular h) R
  have mild : Tests.Mods.IsMild σ := by
    have := (st.turns_twist (n := -1) (by simp [scale])).below.mono (show (scale d).ε ≤ Real.pi / 8 by linarith [Real.two_le_pi, (scale d).le])
    rwa [neg_one_zsmul] at this
  have p := one_pos.trans_le (scale d).one_le_C
  have e E : (σ.Z E).re + t * ℓ (GradedComplexes.hilbert E) = (charge h Y + t • ℓ) (GradedComplexes.hilbert E) := by simp [standardChargeRe, st.Z_eq, GradedComplexes.coe_hilbert]
  refine (FormsAsCovers.Near.Lift.exists_deformedStability (𝔽 := frame Y h) (β := fun E => t * ℓ (GradedComplexes.hilbert E)) st rfl
    ⟨isTriClass_thick, fun θ M => Thick.cuts (Y.all.cox h).toAmple (fun _ => rfl) mild p.le (fun M => ⟨st.mass_le M, st.norm_le M⟩) (σ.cuts θ M),
      fun k _ _ _ => by simp [GradedComplexes.hilbert_additive k, mul_add], fun {E} k => (abs_mul ..).trans_le ?_⟩ (keepsLimits st γ)
    fun E => ⟨FormsAsCovers.Near.thickOn_complex (Y.all.cox h) (Y.all.regular h) (fun _ => id)
      (fun g p => (congrArg IsUnit (Tests.Filtration.value_of (g := g) (Y.all.one p))).mpr isUnit_one) pos E, (e _).trans (congrArg _ E.hilbert_complex)⟩).imp
    fun D h => ⟨h.1.2, fun E => (h.2 E).trans (e E.obj)⟩
  have := liftMargin_pos d
  grw [l, small R E k, st.norm_le E]
  exact le_of_eq (by unfold slack; field_simp; ring)

theorem abs_point_le (𝕊 : Room Y) : |ℓ point| ≤ (GradedComplexes.charge (scale d)).eval 1 / 2 := by
  have key t (l : |t| ≤ 2) : 0 ≤ charge h Y point + t * ℓ point := by
    obtain ⟨W, φ, -⟩ := Grand.Lift.exists_values 𝕊.L
    have := (Hall.Angles.RankFn.dim_nonneg ..).trans_eq ((small.exists_deformedStability pos t l W.R).choose.dim_eq ((𝕊.ambient h).points ⟨W.V, φ, W.fin⟩ .top))
    exact nonneg_of_mul_nonneg_right (this.trans_eq (LinearMap.map_smul ..)) (by simpa using W.pos)
  rw [charge_point] at key
  exact abs_le.2 ⟨by linarith [key 2 (by simp)], by linarith [key (-2) (by simp)]⟩

theorem point_pos (𝕊 : Room Y) : 0 < (charge h Y + ℓ) point := by
  rw [LinearMap.add_apply, charge_point]; linarith [GradedComplexes.charge_pos (s := scale d) rfl, (abs_le.1 (small.abs_point_le pos 𝕊)).1]

theorem exists_lifting (𝕊 : Room Y) : ∃ (D : ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], DeformedStability (frame Y h) R (scale d) (charge h Y + ℓ)) (ρ : _),
    (∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], (D R).Q = ThickOn (Y.all.cox h) γ ∧ ∀ E, (D R).τ.proj 0 E = (charge h Y + ℓ) (GradedComplexes.hilbert E.obj)) ∧
      IsLiftRank (𝕊.ambient h) D ρ ∧ Nonempty (Lifting (𝕊.ambient h) ((scale d).b₁.toNat • (frame Y h).h) (charge h Y + ℓ) {p | p.2 = ρ p.1}) := by
  have deform := small.exists_deformedStability pos 1 (by simp)
  rw [one_smul] at deform
  choose D e using deform
  obtain ⟨ρ, good, k⟩ := FormsAsCovers.Near.Lift.exists_ranks (𝕊.ambient h) @D
  exact ⟨@D, ρ, @e, good, k.lifting (small.point_pos pos 𝕊)⟩

theorem exists_lift (𝕊 : Room Y) (e : Deg h = Deg H) : ∃ (𝕋 : Room Y) (M : 𝕊.Source H → 𝕋.Source H),
    (∀ N g, (M N).chi g = (charge h Y + ℓ) (.comap (Submodule.inclusion e.le).toAddMonoidHom g N.chi) / (charge h Y + ℓ) point) ∧
      ∀ N N' g g', (∀ a, N.sec (a + g) ≤ N'.sec (a + g')) → (M N).sec g ≤ (M N').sec g' := by
  obtain ⟨-, _, -, -, ⟨Z⟩⟩ := small.exists_lifting pos 𝕊
  refine ⟨.lifted Z, fun N => Room.regrade (𝕊 := .lifted Z) e.ge (Z.M (Room.regrade e.le N)), fun N g => ?_, fun N N' g g' l ξ m => ?_⟩
  · refine (DFunLike.congr_fun (Z.chi _) _).trans ((inv_mul_eq_div ..).trans (congrArg ((charge h Y + ℓ) · / _) (PolyFun.ext fun a => ?_)))
    simp only [PolyFun.shift_apply, PolyFun.comap_apply, add_zero]; rfl
  · simpa using Z.maps (N := Room.regrade e.le N) (N' := Room.regrade e.le N') (g := Nef.incl e.ge g) (g' := Nef.incl e.ge g') 1
      (fun a ξ m => (congrArg (· ∈ _) (one_smul 𝕊.L ξ)).mpr (l (Nef.incl e.le a) m)) ξ m

end HasNorm
end FormsAsCovers.Summit.Near
