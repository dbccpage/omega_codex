import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RegularPairs.ThickComplexApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.RelationInLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.SiteRenumbering
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.BaseChange
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.QuotientComparison

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.RegularPairs
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt)
open scoped ENNReal NNReal
open Covers (Power Next)

variable (K : Type) [OpField K]

abbrev power : ModuleCat.{0} Kᵐᵒᵖ ⥤ ModuleCat.{0} (Next K)ᵐᵒᵖ where
  obj V := .of _ (Power K V)
  map f := ModuleCat.ofHom (Covers.Power.map f.hom)
  map_id _ := ModuleCat.hom_ext Covers.Power.map_id
  map_comp _ _ := ModuleCat.hom_ext (Covers.Power.map_comp ..)

instance : (power K).Additive := ⟨ModuleCat.hom_ext (Covers.Power.map_add ..)⟩

theorem exact_power (T : ShortComplex (ModuleCat.{0} Kᵐᵒᵖ)) (h : T.Exact) : (T.map (power K)).Exact := by
  refine (ShortComplex.moduleCat_exact_iff _).2 (Covers.Power.mk_surjective.forall.2 fun v null => ?_)
  replace null := Covers.Power.mk_eq_zero.1 ((Covers.Power.map_mk T.g.hom v).symm.trans null)
  have _ (q) : Nonempty {c : K // T.g (v q - op c • v q) = 0} := ⟨1, by simp⟩
  obtain ⟨c, small⟩ := Summit.Free.exists_tendsto (l := tripleUltrafilter.1) (ℓ := 𝓝 0) (fun q (c : {c : K // T.g (v q - op c • v q) = 0}) => ‖c.1‖) fun V m => by
    obtain ⟨ε, p, k⟩ := Metric.mem_nhds_iff.1 m
    filter_upwards [null.eventually_lt_const (ENNReal.ofReal_pos.2 p)] with q l
    obtain ⟨c, l, e⟩ := exists_of_Rk_lt l
    exact ⟨⟨c, by simpa using e⟩, k (by simpa using l)⟩
  choose w e using fun q => T.moduleCat_exact_iff.1 h _ (c q).2
  have zero := Covers.Power.smul_mk (c · |>.1) v
  rw [norm_eq_zero.1 (tendsto_nhds_unique (tendsto_mk₃ _) small), op_zero, zero_smul] at zero
  exact ⟨Covers.Power.mk K w, (Covers.Power.map_mk T.f.hom w).trans ((congrArg _ (funext e)).trans ((map_sub (Covers.Power.mk K) v _).trans (by rw [← zero, sub_zero])))⟩

instance : (power K).PreservesHomology := Functor.preservesHomology_of_map_exact _ (exact_power K)
instance : Limits.PreservesFiniteLimits (power K) := Functor.preservesFiniteLimits_of_preservesHomology _
instance : Limits.PreservesFiniteColimits (power K) := Functor.preservesFiniteColimits_of_preservesHomology _

theorem elength_power_obj (V) : elen ((power K).obj V) = elen V := by
  let p : Covers.Limit K (Next K) (Power K V) fun _ => V := ⟨.id _, Covers.Power.mk K, Covers.Power.smul_mk⟩
  have le := p.los (A := fun _ => ⊤) (B := fun _ => ⊥) (.of_forall fun _ => le_rfl)
  rw [p.lim_top Covers.Power.mk_surjective, p.Rk_bot] at le
  refine le.antisymm (le_of_forall_lt fun r l => ?_)
  obtain ⟨Z, -, fg, l⟩ := Rk.exists_fg_of_lt l
  exact l.trans_le ((Covers.Power.Rk_lim_bot fg).ge.trans (Rk.mono_left le_top))

variable {P R : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H h : (convex P).Convex} {M : Y.Mod H} {p : Deg H} {w η : ℝ} {χ : Deg H → ℝ}

theorem nonempty_iso_map_power (L : Flat fun _ => M) : Nonempty (M.map (power Y.C) ≅ L.old) := by
  choose g e using fun a => Covers.Power.exists_factor (Covers.Power.mk Y.C) (L.lim a) Covers.Power.mk_surjective (fun _ z => L.lim_eq_zero.2 (Covers.Power.mk_eq_zero.1 z))
    Covers.Power.smul_mk fun _ _ => (L.lim_smul ..).symm
  have iso a : Function.Bijective (g a) := ⟨(injective_iff_map_eq_zero _).2 (Covers.Power.mk_surjective.forall.2 fun v z => Covers.Power.mk_eq_zero.2 (L.lim_eq_zero.1 (e a v ▸ z))),
    L.lim_surjective.forall.2 fun v => ⟨_, e a v⟩⟩
  refine ⟨Axes.Hom.isoMk' (fun a => (LinearEquiv.ofBijective _ (iso a)).toModuleIso) fun a b x m => ?_⟩
  obtain ⟨s, k, rfl⟩ := exists_of m
  refine .trans (ModuleCat.hom_ext (LinearMap.ext (Covers.Power.mk_surjective.forall.2 fun v => ?_))) (_ ≫= (Y.constantSectionMap H).res_act L.wide k).symm
  exact (congrArg (g b) (Covers.Power.map_mk ..)).trans ((e ..).trans ((Summit.Free.act_lim L (fun _ => k) (steady_mem k) v).symm.trans (congrArg _ (e a v).symm)))

theorem IsNearThickComplex₂.old (L : Flat fun _ => M) (k : IsNearThickComplex₂ p w η M χ) : IsNearThickComplex₂ p w η L.old χ := (k.map _ (elength_power_obj _)).of_iso (nonempty_iso_map_power L).some

theorem IsFirm.wide (L : Flat fun _ => M) (pos : 0 ≤ p.1) (k : IsFirm p w M) : IsFirm p w L.wide := fun ε z => by
  filter_upwards [k ε z, self_mem_nhdsWithin] with θ k (z : 0 < θ) c dom
  have m : 0 ≤ (c + θ • p - c).1 := by simpa using smul_nonneg z.le pos
  have e := tendsto_nhds_unique tendsto_const_nhds (L.tendsto_reach (a := c) (b := c + θ • p) (s := fun _ => 1) fun _ => Y.all.one m)
  rw [show Y.seq (fun _ => 1) = 1 from Y.seq.map_one, ← L.limit.of_module.reach (Y.wide.one m), reach, reach, add_sub_cancel_left] at e
  refine (tendsto_nhds_unique (L.tendsto_dim c) tendsto_const_nhds).trans_le ((k c dom).trans_eq (congrArg (· + ε) ?_))
  exact (congrArg _ (Rk.top_bot_subtype _)).trans (e.trans (congrArg _ (Rk.top_bot_subtype _).symm))

variable (Y H) in
theorem isProper_even : (Y.evenMap H).IsProper := by
  obtain ⟨central, n, z, m, k⟩ := Diagonal.PartialClassEmbedding.isProper_ground Y H
  exact ⟨fun x => Set.mem_of_eq_of_mem (toEven_central x) x.2, n, fun i => ⟨_, central (z i)⟩, fun i => Diagonal.PartialClassEmbedding.ground_mem Y (m i), fun s o =>
    (k s o).imp fun b => .imp_right fun e => .trans (Finset.sum_congr rfl fun i _ => congrArg (b i * ·) (toEven_central _)) e⟩

theorem IsNearThickComplex₂.spread (pos : 0 ≤ p.1) (k : IsNearThickComplex₂ p w η M χ) : IsNearThickComplex₂ p w η (Over.spread M) χ :=
  have : (Covers.reindexSites Y).PreservesHomology := Functor.preservesHomology_of_map_exact _ fun T h => (ShortComplex.moduleCat_exact_iff _).2 (T.moduleCat_exact_iff.1 h)
  have := (Covers.reindexSites Y).preservesFiniteLimits_of_preservesHomology; have := (Covers.reindexSites Y).preservesFiniteColimits_of_preservesHomology
  (k.res (isProper_even Y H) (fun _ => rfl) rfl pos).map (Covers.reindexSites Y) fun V => Covers.Rk_site (K := Y.C) (V := V) regroup⁻¹ ⊤ ⊥

variable (dom : h.1 ∈ Deg H)

abbrev down : Deg h →ₗ[ℝ] Deg H := IsPull.deg (pull := id) ⟨fun p => .inl ⟨p, fun _ => rfl⟩, id⟩ dom

variable (Y) in
abbrev downMap : Y.all.Map Y.all h H := ⟨down dom, .id _, id⟩

abbrev toGround [Ring R] (M : GrMod (Y.all.deg H) (ModuleCat.{0} R)) := (Diagonal.PartialClassEmbedding.groundMap Y h).res ((downMap Y dom).res M)

theorem IsNearThickComplex₂.ground [Ring R] [BigLength R] {M : GrMod (Y.all.deg H) (ModuleCat.{0} R)} (e : h.1 = p.1) (pos : 0 ≤ p.1) (k : IsNearThickComplex₂ p w η M χ) :
    IsNearThickComplex₂ ((convex P).polar h) w η (toGround dom M) (χ <| down dom ·) :=
  have same : Y.again.map dom = downMap Y dom := by
    suffices Y.again.ring = .id Y.Ring by unfold Hom.Extends.map downMap; congr 1
    refine RingHom.ext fun s => funext fun n => ?_
    exact ((UltraPower.mk_surjective late).forall (p := fun z : UltraPower Y.F late => UltraPower.map late Y.again.hom z = z)).2 (fun _ => UltraPower.map_mk ..) (s n)
  (k.res (p' := (convex P).polar h) (same ▸ Y.again.isProper dom) (fun _ => rfl) e pos).res (Diagonal.PartialClassEmbedding.isProper_ground Y h) (fun _ => rfl) rfl (pos.trans e.ge)

variable (X h R) in
abbrev stage [Ring R] [Algebra ℚ R] [BigLength R] : Ranks.Stage d := { Diagonal.stage X h ∅ R with κ := ⟨Far.Line.equations X.self.all h, ∅, ∅⟩ }

structure IsSuited (T : Diagonal.PartialClassEmbedding.Test (X.self.all.axes h)) : Prop where
  plain : T.IsPlain
  large : Diagonal.IsLarge h.1
  γ : T.γ = (convex P).polar h
  places : Nonempty P

variable (R) in
theorem IsSuited.suits [Ring R] [Algebra ℚ R] [BigLength R] {T} (s : IsSuited T) : Diagonal.PartialClassEmbedding.Test.Suits (stage R X h) T :=
  have := s.places
  ⟨rfl, rfl, s.γ, s.plain.2, (s.plain.suits s.large s.γ ∅ R).unique⟩

abbrev testOf (T : Diagonal.PartialClassEmbedding.Test (X.self.all.axes h)) (χ : Deg h → ℝ) : ℝ := ∑ a ∈ T.t.support, T.t a * χ a

set_option maxHeartbeats 400000 in
theorem exists_flat (d K : ℕ) [NeZero d] : ∃ (w : ℝ) (C : ℝ≥0), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H h} {M : Y.Mod H} {p χ T} {η : ℝ≥0} (dom : h.1 ∈ Deg H)
    (L : Flat fun _ => M), IsSuited (X := X) T → h.1 = p.1 → IsAmple (Y.all.rich H) p → IsNearThickComplex₂ p w η M χ → (∀ w, IsFirm p w M) →
      ∃ χ', IsNearThickComplex₂ ((convex P).polar h) K ↑(C * η) (toGround dom (Over.spread L.mod)) χ' ∧ |testOf T χ' - testOf T (χ <| down dom ·)| ≤ ↑(C * η) := by
  obtain ⟨J, same, far⟩ := ((Far.Line.exists_same_value d).and (eventually_ge_atTop K)).exists
  obtain ⟨N, C, larger⟩ := exists_larger d J
  refine ⟨max (N + d + 1) J, C + 3 * J * (C + 1), fun {P _ X Y H h M p χ T η} dom L s e am k firm => ?_⟩
  have pos := s.large.nonneg.trans e.le
  obtain ⟨χ', wide⟩ := larger (W := L.wide) Transport.Frame.value_central (Far.Line.wideMoves Y H) (Y.isProper_constantSectionMap H) am ((k.old L).mono am.nef (le_max_left ..) le_rfl) ((firm _).wide L pos)
  refine ⟨_, (((wide.res (Y.isProper_flat H) (fun _ => rfl) rfl pos).spread pos).ground dom e pos).mono h.2 (Nat.cast_le.2 far) (by grw [← le_self_add]; simp), ?_⟩
  obtain ⟨_, E, u, a, x⟩ := ((k.old L).mono am.nef (le_max_right ..) le_rfl).ground dom e pos
  obtain ⟨_, F, v, b, y⟩ := (wide.res (Y.isProper_constantSectionMap H) (fun _ => rfl) rfl pos).ground dom e pos
  have thin (E : (X.self.all.axes h).Mod Y.flat.Cᵐᵒᵖ) := (eventually_mem_nhdsWithin (a := 0)).mono fun θ (z : θ ∈ Set.Ioi (0 : ℝ)) =>
    (Far.Line.thin_equations (E := E) (h := (convex P).polar h) (g := θ • (convex P).polar h) (smul_nonneg z.le s.large.nonneg)).symm
  have suits := s.suits Y.flat.Cᵐᵒᵖ
  have near := same (Transport.Frame.moves X.self h) (t := ∑ a ∈ T.t.support, T.t a • LinearMap.proj a) .polar zero_le_one
    (fun E t => by simpa [Diagonal.PartialClassEmbedding.value] using! (T.bound E (suits.thick suits.mem t)).trans (suits.size_eq E).ge) (a.congr' (thin E)) (b.congr' (thin F)) u v
  rw [x, y] at near
  exact le_trans (by simp [testOf]) (near.trans (by grw [← le_add_self (b := C)]; exact le_of_eq (by push_cast; ring)))

end FormsAsCovers.Summit.Robustness.RegularPairs
