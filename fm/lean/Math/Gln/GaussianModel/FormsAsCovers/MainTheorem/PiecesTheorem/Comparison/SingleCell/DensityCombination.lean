import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.EventualTwistValues

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand Grand.Variety Filter Topology Products Products.Rough Prime.Yoneda Prime.Hulls
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (Flat steady_mem)
open Prime.Strong (Shuts)
open Matrix (replicateCol blockDiagonal')
open scoped Matrix
open Prime.Strong (splits_top)
open Summit.Generic (Scale)
variable {P F Ω' ι : Type} [OpField F] [OpField Ω'] [Divisors P] [Fintype ι] [DecidableEq ι] {d n : ℕ} [NeZero d] [NeZero n] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}
  {a b o : Deg H} [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {φ : F →ₒ Ω'} (Γ : Plane S φ T.reserved) {B : Prime.Ground} {A : B.Tame tripleUltrafilter} (N : Sites T A)
  {𝓢 : Subring (Up Γ.E)} (loc : 𝓢 →+* N.splits.ring) (A' : B.Tame tripleUltrafilter) (cell : Bool → B.Cell tripleUltrafilter)
variable {Γ N loc} {E : Y.Sheaf H} {L : Flat fun _ => E.M} {k : Deg H → ℕ} {R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)} {C₀ : Type} [OpField C₀] {j : C₀ →+* Up Γ.E}
  {W : GrMod (Y.all.deg H) (ModuleCat.{0} C₀ᵐᵒᵖ)} {J : Site ↪ Site}

def combine {α : Type} (w : ι → ℝ) (ν : ι → ℤˣ → α → α → ℝ) (s : ℤˣ) (Y X : α) : ℝ := ∑ j, |w j| * ν j (if 0 ≤ w j then s else -s) Y X

omit [DecidableEq ι] in
theorem isMeasure_combine {𝔹 : Axes (Y.all.deg H) d} {good fine : Summit.Generic.Part W → Prop} {m : ι → ℕ} {n ε c} {w : ι → ℝ} {ν : ι → _ → _ → _ → ℝ}
    (h : ∀ j, Prime.Strong.IsMeasure 𝔹 fine (m j) ε (ν j · · · / c)) (pos : 0 < c) (le : ∀ j, m j ≤ n) (sub : ∀ ⦃Z⦄, good Z → fine Z) (small : (∑ j, |w j|) * c ≤ 1) :
    Prime.Strong.IsMeasure 𝔹 good n ε (combine w ν) := by
  have key {f : ι → ℝ} {η} (p : 0 ≤ η) (l : ∀ j, |f j / c| ≤ η) : |∑ j, |w j| * f j| ≤ η := by
    simp only [abs_div, abs_of_pos pos, div_le_iff₀' pos] at l
    grw [Finset.abs_sum_le_sum_abs, ← mul_le_of_le_one_left p small, mul_assoc, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => by grw [abs_mul, abs_abs, l]
  refine ⟨fun s _ _ _ x y z a b => ?_, fun s _ x => Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ (by simpa [pos.ne'] using (h j).zero _ (sub x)),
    fun s _ _ _ _ η x y x' y' a b u v p gaps => ?_, fun x y l p q slim => ?_⟩ <;> simp only [combine, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← mul_add, ← mul_sub]
  · gcongr with j; exact (div_le_div_iff_of_pos_right pos).1 (((h j).add _ (sub x) (sub y) (sub z) a b).trans (add_div ..).ge)
  · exact key p fun j => sub_div _ _ c ▸ (h j).near _ (sub x) (sub y) (sub x') (sub y') a b u v p fun t m => gaps t (Finset.Icc_subset_Icc_right (le j) m)
  refine key (by positivity) fun j => ?_
  have := (h j).close (sub x) (sub y) l p q fun t m => slim t (Finset.Icc_subset_Icc_right (le j) m)
  split <;> simpa [add_div, add_comm] using this

def Coords.powerCellMeasure (c : Coords Γ R j W) (J) {𝔹 : Axes (Y.all.deg H) d} {z z' e y} (bed : IsAdmissibleSetting 𝔹.h 0 z z' e Γ R j y) (l : ℝ)
    (ν : Fin (d + 1) → ℤˣ → Sites.Sub Γ R j → Sites.Sub Γ R j → ℝ) := combine (-l * Summit.Generic.twistWeights d (d + 2) ·) fun r => c.measure J bed (ν r)

def powerCellConstCost (d n : ℕ) [NeZero d] (c cost cost' : ℝ) : ℝ := letI g := 2 * germCostConst d (powerCellWindow d n)
  (2 * Summit.Generic.twistCostConstant d (d + 2) n + 6 * Summit.Generic.reach d ^ 2 * n) * g + (∑ j, |Summit.Generic.twistWeights d (d + 2) j|) * (c + 2 * (densityValueConstCost d c cost cost' * (n * g)))

set_option maxHeartbeats 3200000 in
theorem TiedOnGerms.round_of [Summit.Generic.HasStandard (Y.all.axes H)] {Θ : Prime.Strong.Ray Y H n} {cell z z' θ cost cost'} (tied : TiedOnGerms o Γ N loc cell Θ.D Θ.𝔹.h z z' θ cost cost')
    (tidy : E.IsTidy (CategoryTheory.CategoryStruct.id E.M))
    {Φ : Up Γ.E →+* UltraPower B.E tripleUltrafilter} {i : C₀ →+* UltraPower B.E tripleUltrafilter} {Q : Prime.Inner Y H A} {𝔸 : Prime.Strong.Acts N.splits.ring Y Q.n} {D : Site ↪ Site}
    (ℓ : Likeness (R := R) (Φ := Φ) (j := j) (e := i) (Q := Q) (Θ := 𝔸) (J₀ := J)) (ring : IsLocalRing (N := N) loc Φ) (holds : Sites.Holds Γ R j) (pencils : Γ.HasPencils) (fits : AllFit o T)
    (start : IsConvex o.1) (eff : ∀ w : ℕ, ∃ k : ℕ, X.Effective (k • T.deg 1 - w • Θ.Φ).1) {y} (div : Lat.Divides Y y Θ.𝔹.h (d • Θ.𝔹.h.1))
    (axes : ∀ i, Θ.𝔹.x i = Y.all.of Θ.𝔹.h (y i)) (tame : ∀ z, i z ∈ Set.range A.ι) (stable : ∀ (γ : 𝔖) z, γ • i z ∈ i.range) (fresh : Prime.Strong.Fresh 𝔸) (move : fresh.e = moveHom D)
    (rows : ∀ t ∈ B.rows, D t = t) (off : .range D ⊆ (N.site '' .range J)ᶜ) {V} (C : Prime.Strong.Chart 𝔸 N.splits.ring.subtype V) (full : C.IsFull) (_ : HasLengths V)
    (inverts : Θ.pole.Inverts V) (base : Prime.Strong.Base 𝔸 W i) [HasLengths W] {e c} (bed : IsAdmissibleSetting Θ.𝔹.h 0 z z' e Γ R j y) (c0 : 0 ≤ c) {κ : Type} {𝒰 : Ultrafilter κ}
    {u p : κ → ℝ} (ray : IsRay 𝒰 u p) {depth storey : κ → ℕ} (follows : ∀ ⦃P⦄, Finally Θ.D.𝒰 P → ∀ᶠ i in 𝒰, P (depth i) (storey i) (u i) (p i))
    {ν : Fin (d + 1) → _} (dense : ∀ r : Fin (d + 1), bed.IsDensityFrom (d + 2 + r) (fun i => (p i * u i) • θ (depth i) (storey i)) ray c (ν r)) (long : Summit.Generic.IsLong d (d + 2) n)
    {good : _ → Prop} (kept : ∀ ⦃Z⦄, good Z → (ℓ.coords base).IsGood J Θ.𝔹.h Z) {w : ℕ} (wide : powerCellWindow d n ≤ w) (ε : ℝ) {l : ℝ}
    (l0 : 0 ≤ l) {K : Bool → ℕ → Type} [∀ e m, OpField (K e m)] [∀ e m, Algebra ℚ (K e m)] {M : ∀ e, Summit.Generic.Weak n Θ.D.𝒰 fun m => Θ.D.stage (K e m)ᵐᵒᵖ m}
    (G : ∀ e, Prime.Strong.Fibre (K := K e) i.range 𝔸 Θ.D.𝒰 (M e).V (cond e 1 1))
    (plain : ∀ m, ((G true).ρ m).bot = ⊥ ∧ ((G true).ρ m).top = ⊤ ∧ ∃ θ : _ →+* _, ((G true).ρ m).ψ = θ.comp (N.splits.loc cell m)) (ρ) (same : ∀ e m, (M e).𝔹 m = Θ.𝔹)
    (poles : ∀ e m, ∀ y ∈ insert ((M e).y m) (Θ.D.κ m).unit, Prime.Strong.IsPole 𝔸 y ∧ Θ.pole.Divides y) :
    Prime.Strong.Round (D := Θ.D) (K := K) (M := M) N.splits.matrices C base G ρ Θ.𝔹 good w ε l (fresh.part N.splits.matrices C) 0 (l * powerCellConstCost d n c cost cost')
      ((ℓ.coords base).powerCellMeasure J bed l ν) := fun X₀ Y₀ η m gx gy le η0 m0 slim reg s => by
  have one : 1 ≤ germCostConst d (powerCellWindow d n) := le_add_of_nonneg_right (by positivity)
  have n1 : (1 : ℝ) ≤ n := mod_cast NeZero.pos n
  have cen : Θ.𝔹.cen = (Y.all.cen Θ.𝔹.h <| y ·) := funext (Subtype.ext <| axes ·)
  have worth {Z} (g : good Z) := tied.exists_eventual_twist_values tidy ℓ ring holds pencils fits start eff div axes tame stable fresh move rows off C full ‹_› inverts base bed c0 ray follows (kept g) η0
  replace slim (t) (m : t ∈ Finset.Icc 1 (powerCellWindow d n)) := (slim t (Finset.Icc_subset_Icc_right wide m)).2
  unfold powerCellConstCost; generalize germCostConst d (powerCellWindow d n) = g at one worth ⊢
  have pos : 0 < 2 * (g * η) := by positivity
  have each {Z₀} (k : good Z₀) (flaws : ∀ t ∈ Finset.Icc 1 (powerCellWindow d n), Summit.Generic.koszul Θ.𝔹 (Z₀.mod ⊥) (t • Θ.𝔹.h) ≤ .ofReal η)
      (steady : (M true).Steady ((G true).parts N.splits.matrices C (fresh.part N.splits.matrices C (base.up C Z₀)))) : ∃ (Z : _) (x : Fin (d + 1) → ℕ → ℝ),
      (M true).Trails (d + 2) ((G true).parts N.splits.matrices C (fresh.part N.splits.matrices C (base.up C Z₀))) Z (2 * (g * η)) ∧
      (∀ r, Θ.D.HasValues (R := fun m => (K true m)ᵐᵒᵖ) (n * (2 * (g * η))) ((M true).polarisationTwist (R := fun m => (K true m)ᵐᵒᵖ) Z (d + 2 + r.1)) (x r)) ∧
      ∀ᶠ i in 𝒰, ∀ r (s : ℤˣ), |ν r s ((kept k).sub bed) ((kept k).bot.sub bed) - (s : ℤ) * x r (depth i)| ≤ densityValueConstCost d c cost cost' * (n * (2 * (g * η))) := by
    obtain ⟨Z, trails, z, near⟩ := worth k flaws
    replace trails := (G true).trails N.splits.matrices C rfl (plain · |>.1) (same true) trails (by positivity) steady
      fun m => (G true).steady _ _ ((M true).weak m) (poles true m · · |>.1) (z _ (poles true m · · |>.2))
    choose x values using trails.exists_values (R := fun m => (K true m)ᵐᵒᵖ) long pos
    exact ⟨_, x, trails, values, eventually_all.2 fun r => near (d + 2 + r) (by have := r.2; simp; omega) _ (by grw [← n1]; linarith only [pos]) (G true).ρ (G true).I
      (fun m => ⟨(G true).full m, plain m⟩) ((congrArg (fun U => Θ.D.HasValues (R := fun m => (K true m)ᵐᵒᵖ) (n * (2 * (g * η))) U (x r)) (funext fun m =>
        congrArg (fun 𝔹 : Axes (Y.all.deg H) d => (((G true).parts N.splits.matrices C Z m).mod ⊥).twist ((d + 2 + r) • 𝔹.h)) (same true m))).mp (values r)) (dense r)⟩
  obtain ⟨⟨Z, x, a, low, first⟩, Z', x', a', high, second⟩ := And.intro (each gx (slim · · |>.2) (reg true).1) (each gy (slim · · |>.1) (reg true).2.1)
  have near := a.bracket_mod (R := fun m => (K true m)ᵐᵒᵖ) long pos a' Θ.on.isPoly (fun _ => C.special_mono N.splits.matrices _ _ (fresh.mono _ _ (base.I.special_mono _ _ _ le)))
    (Eventually.mono (reg true).2.2.2 fun _ l n m => (l n m).trans (ENNReal.ofReal_le_ofReal (by simpa using le_mul_of_one_le_left η0.le one))) low high (ρ true) s
  obtain ⟨i, near, first, second⟩ := ((follows (near.mono fun _ k => .of_forall fun _ _ _ => .of_forall fun _ => k)).and (first.and second)).exists
  have value (r : Fin (d + 1)) (s : ℤˣ) : (ℓ.coords base).measure J bed (ν r) s Y₀ X₀ ≤
      (s : ℤ) * (x' r (depth i) - x r (depth i)) + (c * η + 2 * (densityValueConstCost d c cost cost' * (n * (2 * (g * η))))) := by
    have sub := (kept gx).keeps.sub_mono bed.holds (kept gy).keeps le
    have add := (dense r).add (-s) (X := (kept gx).bot.sub bed) (Y := (kept gx).sub bed) (Z := (kept gy).sub bed) ((kept gx).bot.keeps.sub_mono bed.holds (kept gx).keeps fun _ => bot_le) sub
    have close := le_of_abs_le <| (dense r).close (X := (kept gx).sub bed) (Y := (kept gy).sub bed) sub η0 fun t m =>
      have k := slim t (Finset.Icc_subset_Icc_right (by have := r.2; unfold powerCellWindow measureCount; omega) m); ⟨(kept gx).sub_koszulDefect_le_of_isGood bed cen η0.le k.2, (kept gy).sub_koszulDefect_le_of_isGood bed cen η0.le k.1⟩
    have u := le_of_abs_le (first r (-s)); have v := neg_le_of_abs_le (second r (-s))
    rw [Coords.measure_eq bed (kept gy) (kept gx)]
    obtain rfl | rfl := Int.units_eq_one_or s <;> simp only [neg_neg, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at add u v ⊢ <;> linarith only [add, close, u, v]
  have total : (ℓ.coords base).powerCellMeasure J bed l ν s Y₀ X₀ ≤ l * (-((s : ℤ) * ∑ r, Summit.Generic.twistWeights d (d + 2) r * (x' r (depth i) - x r (depth i))) +
      (∑ r, |Summit.Generic.twistWeights d (d + 2) r|) * (c * η + 2 * (densityValueConstCost d c cost cost' * (n * (2 * (g * η)))))) := by
    rw [Coords.powerCellMeasure, combine, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => (mul_le_mul_of_nonneg_left (value r _) (abs_nonneg _)).trans_eq ?_
    have sign (w : ℝ) : |w| * ((if 0 ≤ w then s else -s : ℤˣ) : ℤ) = w * (s : ℤ) := by obtain k | k := le_or_gt 0 w; exacts [by simp [k], by simp [k.not_ge, abs_of_neg k]]
    rw [mul_add, ← mul_assoc, sign, abs_mul, abs_neg, abs_of_nonneg l0]; ring
  simp only [NNReal.coe_one, one_mul, zero_mul, add_zero]
  linarith only [total, mul_le_mul_of_nonneg_left (le_of_abs_le near) l0, m0]

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
