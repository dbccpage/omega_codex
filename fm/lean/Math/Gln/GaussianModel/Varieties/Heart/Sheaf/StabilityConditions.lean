import Gln.GaussianModel.Varieties.Heart.Sheaf.Formula
import Gln.GaussianModel.Varieties.Heart.Sheaf.FreeModels

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Heart
open CategoryTheory Limits Real RamanujanBound GaussianCohomology GaussianCohomology.Cx GaussianCohomology.Cut Jets GaussianFoundations.Laurent
open RamanujanBound.Axes (space)
open RamanujanBound.Slicing (upper_obj)
variable {X : Variety Qbar} {S : Blocks} [e : Embedded X S] {R α : Type} [OpField R] [Algebra Qbar R] [Fintype α] {n m : ℕ} [NeZero n] {s : Scale S.width} {θ : ℝ} {a : ℤ}

theorem polar_eq (a : ℕ) : (a : ℤ) • (polar X n).deg = e.unit (a • S.units n) := (natCast_zsmul ..).trans (e.unit_times ..).symm

theorem within_step {k : ℕ} (l : k ≤ n) : Within n 1 (k • e.step) := fun i => by by_cases m : S.moving i <;> simp [Embedded.step, Embedded.unit, Blocks.units, m, l]

variable (X) in
theorem eventually_regularSaturatedFrom : ∀ᶠ m : ℕ in .atTop, ∀ (n) [NeZero n], Ripe X n ((m : ℤ) • (polar X n).deg) := by
  obtain ⟨a, free, -⟩ := e.exists_cover
  obtain ⟨b, good⟩ := exists_good_ball X
  obtain ⟨c, sat⟩ := exists_saturated X
  filter_upwards [Jets.eventually_le (a + b + c) |> (Filter.tendsto_sub_atTop_nat 1).eventually, Filter.eventually_gt_atTop 0] with m le pos n _
  have room (d) (l : d ≤ a + b + c) (t) (k : t ≤ S.units n) : d + t ≤ m • S.units n := by grw [l, k, le _ (S.units_pos (NeZero.pos n)), ← succ_nsmul, Nat.sub_add_cancel pos]
  have low (p) : orders (S.units n) p ≤ S.units n := fun i => Nat.ceil_le.2 (mul_le_of_le_one_left (Nat.cast_nonneg _) (mod_cast (p.2 i).2))
  replace free := free.up (e.sub_mem_cone (room a (le_self_add.trans le_self_add) 0 bot_le)) (add_sub_cancel ..)
  rw [polar_eq]
  refine ⟨free, Option.rec (fun v => (Variety.Mod.good_congr (X.O.toQuot _) (Submodule.quotEquivOfEqBot ⊥ rfl).symm.bijective).1 (free v))
    fun p => (good p.1 (orders (S.units n) p)).up (e.sub_mem_cone (room b (le_add_self.trans le_self_add) _ (low p))), fun p g ⟨v, w⟩ f k => ?_⟩
  have both := mark_mem_Icc (X := X) (p.1 · |>.1) ((p.2 · |>.1) : _ → ℝ) (S.units n)
  exact ⟨fun h => sat _ _ (m • S.units n + v) ((room c le_add_self _ (low p)).trans le_self_add) f (by rwa [e.unit_plus, show e.unit v = _ from w, add_sub_cancel]) (both.2 h), (both.1 ·)⟩

variable (X R n m s) in
structure Setup where
  σ : Stability (FiniteComplexes X R)
  std : (polar X n).Standard s σ
  start : s.b₀ = 0
  small : s.ε ≤ 0.0001
  twist (g : X.G) : Within n 1 g → σ.Turns σ.toSlicing (FinPart.map (Cx.twist X R g)).obj s.ε
  regularSaturatedFrom₂ : Ripe X n ((m : ℤ) • (polar X n).deg)

variable (X R) in
theorem eventually_setup : ∀ᶠ m in .atTop, ∃ v, ∀ s : Scale S.width, v ≤ s.v → s.b₀ = 0 → s.ε ≤ 0.0001 → ∀ (n) [NeZero n], Nonempty (Setup X R n m s) := by
  filter_upwards [eventually_regularSaturatedFrom X] with m ripe
  obtain ⟨v, std⟩ := Cut.exists_standard (r := S.width) m
  obtain ⟨M, ind⟩ := exists_induction X R 1
  refine ⟨v + M, fun s l start small n _ => ?_⟩
  obtain ⟨σ, h⟩ := std (polar X n) (fun t l => ((ripe n).1.at (by simpa only [sub_smul, natCast_zsmul] using polar_mem (X := X) (n := n) (a := t - m) (by omega))).higher) s (by omega) R
  have := s.pos
  have low g (w : Within n 1 g) : σ.Lowers σ.toSlicing (FinPart.map (Cx.twist X R g)).obj s.ε := fun θ E a => upper_obj.1 (h.upper_of_U
    (ind n g w E.obj (-1) (fun X => (s.lines R).Upper (θ - s.ε / 8 - s.ε / 16) ((Axes.up _ R).obj X))
      (fun _ _ _ t => (t.map (Axes.up _ R)).upper₂) (fun _ _ i u => u.retract (i.map _))
      (fun _ u => (u.shift (-1)).of_iso (((Axes.up _ R).commShiftIso (-1 : ℤ)).app _).symm) fun k b =>
        ((s.turns_diagonal R (n := k) (by omega)).above (h.turns_U.above a)).upper.of_iso
          ((((polar X n).axes.twistU R k).app _).symm ≪≫ (Axes.up _ R).mapIso (((polar X n).axes.toSpace.pushTwist R k _ rfl).app _)))).mono
  refine ⟨σ, h, start, small, fun g w => ⟨(Slicing.raises_iff_lowers fun A B => ?_).2 (low (-g) (by simpa [Within] using w)), low g w⟩, ripe n⟩
  have e := (Cx.twistAdd X R (-g) g 0 (by simp) ≪≫ Cx.twistZero X R).app B.obj
  rw [FinPart.perp_iff, FinPart.perp_iff, ← Perp.map_iff (Cx.twist X R g) (A := A.obj)]
  exact ⟨(·.of_iso (.refl _) e.symm), (·.of_iso (.refl _) e)⟩

variable (R s θ) in
structure Rig (L : ℕ) where
  K : Bundle R S.width
  mid : |θ| ≤ π / 3
  short : L ≤ s.v
  le (p : ℕ) : -(S.width + 3) ≤ K.tw p
  same (e : R →ₐ[Qbar] R) : SameRanks (Reg.derived S.width (-(S.width + 5)) e) (K.value _ e) (gauge R s θ fun i : Fin (L + 1) × Fin 2 => i.1.1)

variable {l : ℕ} (G : Rig R s θ l) (z : Place X R n) (L : Layers X) (k : ℕ) {E E' : FiniteComplexes X R}

abbrev Rig.view : View X R n := ⟨z, G.K, _, G.same _, L, k • e.step⟩

abbrev Place.lines (a : ℤ) := FinPart.map ((z.tilt L (k • e.step)).large R) ⋙ Twist R _ a ⋙ Up R _

def finComp {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [Sized D]
    {F G H : D ⥤ D} [KeepsFin F] [KeepsFin G] [KeepsFin H] (e : F ⋙ G ≅ H) : FinPart.map F ⋙ FinPart.map G ≅ FinPart.map H :=
  NatIso.ofComponents (fun A => ObjectProperty.isoMk _ (e.app A.obj)) fun f => ObjectProperty.hom_ext _ (e.hom.naturality f.hom)

def twistAdd (a b : ℤ) : Twist R S.width a ⋙ Twist R _ b ≅ Twist R _ (a + b) := finComp ((space S.width).twistAdd R a b _ rfl)

theorem gauge_r {A B} (f : A ⟶ B) (c : α → ℕ) : (gauge R s θ c).r f = ∑ i, (((s.lines R).rankFn θ).comap (Up R _)).r ((Twist R _ (c i)).map f) := rfl

theorem gauge_twist {A B} (f : A ⟶ B) : (gauge R s θ fun i : Fin (l + 1) × Fin 2 => i.1.1).r ((Twist R _ a).map f) =
    ∑ i : Fin (l + 1), 2 * (((s.lines R).rankFn θ).comap (Up R _)).r ((Twist R _ (a + i.1)).map f) := by
  have iso (F : FormsAsCovers.Hall.Angles.RankFn ((space S.width).Mod R)) {P Q : _ ⥤ _} (u : P ≅ Q) : F.r (P.map f) = F.r (Q.map f) := by
    rw [← F.comp_iso _ (u.hom.app _), u.hom.naturality, F.iso_comp]
  rw [gauge_r, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← iso _ (twistAdd a i.1), Functor.comp_map, Fin.sum_univ_two, two_mul]

theorem Rig.rank_eq (f : E ⟶ E') : ((G.view z L k).rank a).r f = ∑ i : Fin (l + 1), 2 * (((s.lines R).rankFn θ).comap (z.lines L k (a + i.1))).r f := by
  rw [View.rank, FormsAsCovers.Hall.Angles.RankFn.comap_r, Functor.comp_map]
  simp only [gauge_twist]
  simp only [FormsAsCovers.Hall.Angles.RankFn.comap_r, Functor.comp_map]

namespace Setup
variable (Z : Setup X R n m s) {L k}
include Z

theorem good (t : ℤ) (l : m ≤ t) : X.O.Good (t • (polar X n).deg) := Z.regularSaturatedFrom₂.1.at (sub_smul t m (polar X n).deg ▸ polar_mem (by omega))

omit Z in
theorem room {c : ℤ} (l : m + (2 * S.width + 5) ≤ a + c) :
    (a - (2 * S.width + 5)) • (polar X n).deg + k • e.step + c • (polar X n).deg - (m : ℤ) • (polar X n).deg ∈ e.cone := by
  convert add_mem (polar_mem (X := X) (n := n) (sub_nonneg.2 l)) (step_mem k) using 1; module

theorem twist_bound {c : ℤ} (l : m + (2 * S.width + 5) ≤ a + c := by omega) : Fit n (k • e.step) a (Free R α (c • (polar X n).deg)) := good_free' Z.regularSaturatedFrom₂.1 (room l)

theorem narrow {M : X.Rep R} (fin) (h : e.GoodFrom M.toMod 0) : Z.σ.Between (-s.ε) s.ε ⟨(of X R).obj M, fin⟩ :=
  Z.std.between_of_cohomologyLength_eq_zero fun _ l _ n => (cohomologyLength_of_good (h.at (by simpa using polar_mem (Z.start ▸ l))) _).trans (ite_eq_right n)

theorem narrow_free {c : ℤ} (l : m ≤ c) : Z.σ.Between (-s.ε) s.ε (sheaf R α (c • (polar X n).deg)) :=
  Z.narrow _ (good_free' Z.regularSaturatedFrom₂.1 (by rw [zero_add, ← sub_smul]; exact polar_mem (by omega)))

variable (near : ∀ i, k + L.ht i ≤ n)
include near

theorem turns_up : Z.σ.Turns (s.lines R).toSlicing (FinPart.map ((z.tilt L (k • e.step)).large R) ⋙ Up R _).obj (2 * s.ε) := by
  have := s.pos
  have one (i) := ((Z.twist _ (add_smul k _ e.step ▸ within_step (near i))).comp Z.std.turns_U).mono (ε' := 2 * s.ε)
  have all (P : _ → Prop) (E : FiniteComplexes X R) (zero : ∀ A, IsZero A → P A) (ext : ∀ A B C, IsExt A B C → P A → P C → P B)
      (h : ∀ i, P ((FinPart.map ((polar X n).U R)).obj ((FinPart.map (Cx.twist X R (k • e.step + L.ht i • e.step))).obj E))) :=
    ((z.tilt L (k • e.step)).induction E.obj (C := fun _ A => ∃ f, P ((Up R _).obj ⟨A, f⟩))
      (fun _ h => ⟨(isFin _).prop_of_isZero h, zero _ ((Up R _).map_isZero (.of_full_of_faithful_of_isZero (isFin _).ι _ h))⟩) fun i _ _ _ _ t ⟨f, p⟩ =>
        ⟨t.fin₂ f (KeepsFin.fin (KeepsFin.fin E.2)), ext _ _ _ (FinPart.isExt_iff.2 (t.map (Axes.up _ R))) p (h i.2)⟩).snd
  exact ⟨fun _ E h => all _ E (fun _ => Slicing.below.zero) (fun _ _ _ => IsExt.below₂) (one · |>.below h),
    fun _ E h => all _ E (fun _ => Slicing.above.zero) (fun _ _ _ => IsExt.above₂) (one · |>.above h)⟩

theorem turns (l : |a| ≤ s.v) : Z.σ.Turns (s.lines R).toSlicing (z.lines L k a).obj 0.0005 := have := Z.small
  ⟨fun _ _ h => Below.twist ((Z.turns_up z near).below h) l, fun _ _ h => Above.twist ((Z.turns_up z near).above h) l⟩

theorem flat (l : |a| ≤ s.v) : Flat (polar X n) m m ((G.view z L k).rank a) := by
  have c := centred_gauge (R := R) (θ := θ) fun i : Fin (_ + 1) × Fin 2 => i.1.is_le.trans G.short
  have := Z.small; have := pi_gt_three; have ⟨_, _⟩ := abs_le.1 G.mid
  constructor <;> simp only [View.rank, FormsAsCovers.Hall.Angles.RankFn.comap_dim]
  · intro V g j neg
    have : (j : ℝ) ≤ -1 := mod_cast Int.le_sub_one_of_lt neg
    exact c.above (Slicing.above.mono <| (Z.turns z near l).above (θ := 0.9 * π)
      ((upper_obj (E := sheaf R V g) |>.1 (Z.std.upper_of_cohomologyLength_eq_zero (j := 0) (fun _ _ _ => cohomologyDim_of_eq_zero_of_neg _ _) le_rfl)).shift j (by push_cast; nlinarith)))
  intro _ h j pos
  have : (1 : ℝ) ≤ j := mod_cast pos
  exact c.below (Slicing.below.mono <| (Z.turns z near l).below (θ := -0.9 * π)
    ((Z.std.below_of_cohomologyLength_eq_zero (j := 0) (fun t l => h t (by simpa [Z.start] using l)) le_rfl).shift j (by push_cast; nlinarith)))

end Setup
end GaussianVarieties.Heart
