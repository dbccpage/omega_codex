import Gln.GaussianModel.RankTwo.BaseField.Basic
import Gln.GaussianModel.RankTwo.BaseField.OverIntegers
import Gln.GaussianModel.RankTwo.BaseField.RayClass.LargerCovers

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Integers Lin.Sub Filter Topology Galois Set
open Maass.Legs (covers Restricts exists_restricts eventually_le_covers)
variable {L : Lin} [World L] {ι : Type} [Finite ι] {Z Z' : Flow} {X : L.Sub ι} {Θ : Integers.Theta L}

theorem exists_subgroup [HasCopies L] {K F Ω : SubField L} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (E : GalExt K Ω G) (c : constants L ≤ K) (l : K ≤ F) (k : F ≤ Ω) : ∃ (H : Subgroup G) (_ : CompactSpace H) (E' : GalExt F Ω H),
      (∀ g, E' g = E g) ∧ ∀ g, (∀ (ι : Type) [Finite ι] (X : L.Sub ι), F X → E g X = X) → g ∈ H := by
  let H : Subgroup G := ⟨⟨⟨{g | ∀ (ι : Type) [Finite ι] (X : L.Sub ι), F X → E g X = X}, fun a b ι _ X m => by rw [E.mul_apply _ _ (k m), a ι X m, b ι X m]⟩,
    fun _ _ _ m => E.one_apply (k m)⟩, fun {g} a ι _ X m => by simpa [E.one_apply (k m), a ι X m] using (E.mul_apply g g⁻¹ (k m)).symm⟩
  have : IsClosed (H : Set G) := by
    change IsClosed {g | ∀ (ι : Type) [Finite ι] (X : L.Sub ι), F X → E g X = X}
    simp only [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_biInter fun _ m => isClosed_eq (E.continuous (k m)) continuous_const
  exact ⟨H, isCompact_iff_compactSpace.1 this.isCompact, { subExt E H with
    fixed_iff := ⟨fun m => ⟨k m, fun g => g.2 _ _ m⟩, fun h => (facts E c).intermediate l k h.1 fun g m => h.2 ⟨g, m⟩⟩ }, fun _ => rfl, fun _ => id⟩

theorem Cover.eq_of_act_eq (N : Cover Θ Z) {u w : Z} (h : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), N.field X → N.act u X = N.act w X) : u = w := by
  have : N.posn u = N.posn w := Θ.injective (by simpa [N.act_theta] using h _ _ (N.le (Θ.mem 0)))
  exact mul_inv_eq_one.1 (N.faithful _ (by simp [this]) fun ι _ X m => by rw [N.act.mul_apply _ _ m, h ι X m]; simp [m])

namespace Integers.Theta.Over
variable [Sheaves L] [Places L] (O : Θ.Over)

@[simp] theorem toLogPosition_map_mul (u w) : O.posn (u * w) = O.posn u + O.posn w :=
  Θ.injective (by simpa only [← Subgroup.coe_mul, O.act_theta, zero_add] using O.N.act.mul_apply u.1 w.1 (O.le (Θ.mem 0)))

def positionHom : O.part.S →* posFlow := .mk' (fun u => posFlow.of (O.posn u)) O.toLogPosition_map_mul

@[simp] theorem toLogPosition_map_one : O.posn 1 = 0 := O.positionHom.map_one
@[simp] theorem toLogPosition_map_inv (u) : O.posn u⁻¹ = -O.posn u := O.positionHom.map_inv u
theorem position_eq_of_isConj {u w} (h : IsConj u w) : O.posn u = O.posn w := by obtain ⟨g, rfl⟩ := isConj_iff.1 h; simp

theorem act_eq (u : O.part.S) (h : Θ.field X) : O.N.act u X = Θ.tr (O.posn u) X :=
  fieldOf_ext _ _ O.le le_rfl (fun n => (O.N.act.const _ n).trans (Θ.cover.act.const _ n).symm) (fun t => (O.act_theta u t).trans (Θ.cover.act_theta _ t).symm) h

theorem mem_of_translates {u s} (h : ∀ t, O.N.act u (Θ.A t) = Θ.A (t + s)) : u ∈ O.part.S := by
  obtain ⟨w, e⟩ := O.position_surjective (-s)
  exact (O.part.S.mul_mem_cancel_right w.2).1 (O.mem_of_fix fun t => by rw [O.N.act.mul_apply _ _ (O.le (Θ.mem t)), h, O.act_theta, e, add_neg_cancel_right])

theorem exists_pow_mem : ∃ n ≠ 0, ∀ u : O.Z, u ^ (n : ℕ) ∈ O.part.S :=
  ⟨_, O.part.S.index.factorial_ne_zero, fun u => Subgroup.pow_mem_of_index_ne_zero_of_dvd (O.part.index ▸ fldDeg_pos.ne') u fun _ => Nat.dvd_factorial⟩

theorem real_mem (t) : O.Z.real t ∈ O.part.S := by
  obtain ⟨n, z, h⟩ := O.exists_pow_mem
  convert h (O.Z.real (t / n))
  exact .trans (congrArg O.Z.real (by simp [mul_div_cancel₀, z])) (O.Z.realHom.map_pow (.ofAdd (t / n)) n)

variable [HasCopies L] (N : Cover Θ Z)

theorem isClosure {Ω : SubField L} (h : IsClosure O.old.field Ω) : IsClosure Θ.field Ω :=
  h.of_le (rich O.old.constants_le) O.auxiliary_comparison (O.le.trans (h.le O.N.galExt.isGaloisExt))

theorem eventually_mem (m : N.field X) : ∀ᶠ M in covers O.old, M.2.field X :=
  let ⟨_, h⟩ := Maass.Legs.exists_isClosure O.old
  Maass.Legs.eventually_mem_covers h ((O.isClosure h).le N.galExt.isGaloisExt m)

theorem exists_cover : ∃ (Z' : Flow) (M : GaussianFoundations.Integers.Cover O.old Z'), O.N.field ≤ M.field ∧ N.field ≤ M.field := by
  have (g : {g : N.ker // g ≠ 1}) : ∃ (ι : Type) (_ : Finite ι) (X : L.Sub ι), N.field X ∧ N.galExt g X ≠ X := by
    by_contra! h; exact g.2 (N.galExt.faithful g h)
  choose ι _ X m n using this
  obtain ⟨T, c, e⟩ := TopologicalSpace.isOpen_iUnion_countable (fun i => {g | N.galExt g (X i) ≠ X i}) fun i => isOpen_ne_fun (N.galExt.continuous (m i)) continuous_const
  obtain ⟨⟨Z', M⟩, l, h⟩ := ((eventually_le_covers O.N).and ((eventually_countable_ball c).2 fun i _ => O.eventually_mem N (m i))).exists
  refine ⟨Z', M, l, fun _ _ Y y => inf_le_right (a := N.field) (b := M.field) <|
    N.galExt.intermediate (rich Θ.constants_le) (le_inf N.le (O.le.trans l)) inf_le_left y fun g k => ?_⟩
  obtain rfl | z := eq_or_ne g 1
  · exact N.galExt.one_apply y
  obtain ⟨i, t, ne⟩ := mem_iUnion₂.1 (e.ge (mem_iUnion.2 ⟨⟨g, z⟩, n _⟩))
  exact (ne (k _ _ (by simpa using ⟨m i, h i t⟩))).elim

theorem exists_lift (M : GaussianFoundations.Integers.Cover O.old Z') (l : O.N.field ≤ M.field) (k : N.field ≤ M.field) (u : Z) :
    ∃ w, Z'.pos w = Z.pos u ∧ ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N.field X → M.act w X = N.act u X := by
  obtain ⟨f, r⟩ := exists_restricts M O.N l
  obtain ⟨s, hs⟩ := O.position_surjective (N.posn u)
  obtain ⟨w, hw⟩ := r.surjective s
  obtain ⟨H, _, E, e, -⟩ := exists_subgroup M.galExt O.old.constants_le O.auxiliary_comparison (O.le.trans l)
  obtain ⟨q, -, onto, res⟩ := N.galExt.exists_onto E ((SitedFieldEmbedding.id L).toPartialFieldEmb _) (fun _ _ _ _ => .rfl) fun _ _ _ ⟨_, m, e⟩ => e ▸ k m
  obtain ⟨g, h⟩ := N.galExt.conjugate ((M.act w).restrict k) (N.act u) fun _ _ X m => by
    rw [PartialFieldEmb.restrict_apply, ← r.act_eq w (O.le m), hw, O.act_eq s m, hs, N.apply_eq_tr u m]
  obtain ⟨g, rfl⟩ := onto g
  refine ⟨g.1.1 * w, by rw [Z'.pos_mul, Z'.mem_ker.1 g.1.2, ← r.pos_eq, hw, ← O.toLogPosition_fst, hs]; simp, fun m => ?_⟩
  rw [h m, M.act.mul_apply _ _ (k m)]
  exact congrArg (M.act w ·) (by simpa [e] using res g m)

include O in
theorem exists_lie (lie : Z.Lie) : ∃ O' : Θ.Over, N.field ≤ O'.N.field ∧ O'.old = O.old ∧ O'.div = O.div := by
  obtain ⟨Z', M, l, k⟩ := O.exists_cover N
  obtain ⟨f, r⟩ := exists_restricts M O.N l
  obtain ⟨H, _, E, e, all⟩ := exists_subgroup M.galExt O.old.constants_le O.auxiliary_comparison (O.le.trans l)
  obtain ⟨q, c, -, res⟩ := N.galExt.exists_onto E ((SitedFieldEmbedding.id L).toPartialFieldEmb _) (fun _ _ _ _ => .rfl) fun _ _ _ ⟨_, m, e⟩ => e ▸ k m
  obtain ⟨V, v, small⟩ := lie
  obtain ⟨W, w, small'⟩ := O.part.lie
  let i := Z'.ker.subtype.comp H.subtype
  have := (continuous_subtype_val.comp c).tendsto' 1 1 (by simp) v
  rw [(IsInducing.subtypeVal.comp IsInducing.subtypeVal).nhds_eq_comap] at this
  obtain ⟨U, u, sub⟩ := this
  obtain ⟨Z₁, π, lie, ker⟩ := exists_lie_hom (inter_mem u ((map_continuous f).tendsto' 1 1 (map_one f) w))
  obtain ⟨M₁, mem, -⟩ := M.exists_quotient π
  have l₁ : O.N.field ≤ M₁.field := fun _ _ X m => mem.2 ⟨l m, fun g z => by
    have : f g = 1 := (π.toMonoidHom.ker.map_eq_bot_iff (f := f.toMonoidHom)).1 (small' _ (image_subset_iff.2 fun g z => (ker g z).2)) z
    rw [← r.act_eq g m, this, O.N.act.one_apply m]⟩
  obtain ⟨f₁, r₁⟩ := exists_restricts M₁ O.N l₁
  obtain ⟨P, iff, fr⟩ := O.part.exists_lift r₁ lie
  let j (u : P.S) : O.part.S := ⟨f₁ u, (iff _).1 u.2⟩
  refine ⟨{ O with
    Z := Z₁, N := M₁, le := O.le.trans l₁, part := P, posn := O.posn ∘ j, continuous_toLogPosition := O.continuous_toLogPosition.comp (by fun_prop)
    position_surjective := O.position_surjective.comp fun s => ?_
    toLogPosition_fst := fun u => (O.toLogPosition_fst _).trans (r₁.pos_eq _)
    act_theta := fun u t => (r₁.act_eq _ (O.le (Θ.mem t))).symm.trans (O.act_theta (j u) t)
    mem_of_fix := fun h => (iff _).2 (O.mem_of_fix fun t => (r₁.act_eq _ (O.le (Θ.mem t))).trans (h t))
    position_frobenius := O.position_frobenius.mono fun p h => h ▸ congrArg O.posn (Subtype.ext (fr _)) },
    fun _ _ X m => mem.2 ⟨k m, fun g z => ?_⟩, rfl, rfl⟩
  · obtain ⟨u, e⟩ := r₁.surjective s
    exact ⟨⟨u, (iff _).2 (e ▸ s.2)⟩, Subtype.ext e⟩
  let h : H := ⟨⟨g, by simp [← π.pos_map, z]⟩, all _ fun _ _ _ m => (mem.1 (l₁ (O.le m))).2 g z⟩
  have : (q h).1 = 1 := ((π.toMonoidHom.comp i).ker.map_eq_bot_iff (f := N.ker.subtype.comp q)).1 (small _ (image_subset_iff.2 fun g z => sub (ker _ z).1)) (x := h) z
  simpa [e, this, m] using res h m

theorem exists_res (k : N.field ≤ O.N.field) : ∃ ρ : O.part.S →ₜ* Z, Function.Surjective ρ ∧ (∀ u, N.posn (ρ u) = O.posn u) ∧
    ∀ {ι : Type} [Finite ι] (u) {X : L.Sub ι}, N.field X → N.act (ρ u) X = O.N.act u X := by
  have (u : O.part.S) : ∃ z, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N.field X → N.act z X = O.N.act u X := by
    obtain ⟨z, e⟩ := N.position_surjective (O.posn u)
    obtain ⟨g, h⟩ := N.galExt.conjugate (N.act z) ((O.N.act u).restrict k) fun _ _ X m => by
      rw [PartialFieldEmb.restrict_apply, O.act_eq u m, N.apply_eq_tr _ m, e]
    exact ⟨g * _, fun m => (N.act.mul_apply _ _ m).trans (h m).symm⟩
  choose ρ h using this
  have pos u : N.posn (ρ u) = O.posn u := Θ.injective (by simpa [N.act_theta, O.act_theta] using h u (N.le (Θ.mem 0)))
  refine ⟨⟨.mk' ρ fun u w => N.eq_of_act_eq fun _ _ X m => ?_, continuous_iff_continuousAt.2 fun u => ?_⟩, fun z => ?_, pos, fun u _ => h u⟩
  · rw [N.act.mul_apply (ρ u) _ m, h w (N.act.mem _ m), h _ m, h _ m]; exact O.N.act.mul_apply _ _ (k m)
  · refine (Z.isCompact_preimage_pos (isCompact_closedBall (O.posn u).1 1)).tendsto_nhds_of_unique_mapClusterPt ?_ fun z _ cl => N.eq_of_act_eq fun _ _ X m => ?_
    · filter_upwards [O.continuous_toLogPosition.fst.tendsto u (Metric.closedBall_mem_nhds _ one_pos)] with w m
      simpa [← pos w] using m
    · have t := ((O.N.act.continuous (k m)).comp continuous_subtype_val).tendsto u
      exact (eq_of_nhds_neBot ((cl.continuousAt_comp (N.act.continuous m).continuousAt).clusterPt.mono (t.congr fun w => (h w m).symm))).trans (h u m).symm
  · obtain ⟨w, -, e⟩ := O.exists_lift N O.N le_rfl k z
    exact ⟨⟨w, O.mem_of_translates fun t => (e (N.le (Θ.mem t))).trans (N.act_theta z t)⟩, N.eq_of_act_eq fun _ _ _ m => (h _ m).trans (e m)⟩

end Integers.Theta.Over
end RankTwoForms
