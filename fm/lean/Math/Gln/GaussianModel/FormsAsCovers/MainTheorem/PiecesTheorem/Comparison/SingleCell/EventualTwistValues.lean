import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.GermHull
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.DensityFromTwist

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

omit [NeZero d] in
theorem Coords.IsGood.bot {c : Coords Γ R j W} {h Z} (x : c.IsGood J h Z) : c.IsGood J h ⊥ :=
  ⟨by rintro a b s m _ _ (rfl : _ = 0); exact ⟨0, rfl, by simp [Function.comp_def, ← Pi.zero_def]⟩, x.2.imp fun _ => .imp_right (.imp_right fun _ _ _ => bot_le)⟩

theorem koszul_none [HasLengths W] {𝔹 : Axes (Y.all.deg H) d} : Summit.Generic.koszul 𝔹 ((⊥ : Summit.Generic.Part W).mod ⊥) a = 0 := by
  have zero (c) : Subsingleton (((⊥ : Summit.Generic.Part W).mod ⊥).obj c) := subsingleton_of_forall_eq 0 fun v =>
    Subtype.ext ((Submodule.map_bot _).le v.2)
  generalize (⊥ : Summit.Generic.Part W).mod ⊥ = V at zero
  refine Finset.sum_eq_zero fun p _ => ?_
  unfold Robustness.Hodge.homol; exact Gauge.eq_zero _ (Subsingleton.elim _ _).le

def powerCellWindow (d n : ℕ) [NeZero d] : ℕ := germWindow d n + measureCount d (d + 2 + d)

def densityValueConstCost (d : ℕ) [NeZero d] (c cost cost' : ℝ) : ℝ := c * (3 + |cost'| * (|cost| + 1)) + (Scale.slack d * (|cost| + 1) + 1)

set_option maxHeartbeats 3200000 in
theorem TiedOnGerms.exists_eventual_twist_values {Θ : Prime.Strong.Ray Y H n} {cell z z' θ cost cost'} (tied : TiedOnGerms o Γ N loc cell Θ.D Θ.𝔹.h z z' θ cost cost')
    (tidy : E.IsTidy (CategoryTheory.CategoryStruct.id E.M))
    {Φ : Up Γ.E →+* UltraPower B.E tripleUltrafilter} {i : C₀ →+* UltraPower B.E tripleUltrafilter} {Q : Prime.Inner Y H A} {𝔸 : Prime.Strong.Acts N.splits.ring Y Q.n} {D : Site ↪ Site}
    (ℓ : Likeness (R := R) (Φ := Φ) (j := j) (e := i) (Q := Q) (Θ := 𝔸) (J₀ := J)) (ring : IsLocalRing (N := N) loc Φ) (holds : Sites.Holds Γ R j) (pencils : Γ.HasPencils) (fits : AllFit o T)
    (start : IsConvex o.1) (eff : ∀ w : ℕ, ∃ k : ℕ, X.Effective (k • T.deg 1 - w • Θ.Φ).1) {y} (div : Lat.Divides Y y Θ.𝔹.h (d • Θ.𝔹.h.1))
    (axes : ∀ i, Θ.𝔹.x i = Y.all.of Θ.𝔹.h (y i)) (tame : ∀ z, i z ∈ Set.range A.ι) (stable : ∀ (γ : 𝔖) z, γ • i z ∈ i.range) (fresh : Prime.Strong.Fresh 𝔸) (move : fresh.e = moveHom D)
    (rows : ∀ t ∈ B.rows, D t = t) (off : .range D ⊆ (N.site '' .range J)ᶜ) {V} (C : Prime.Strong.Chart 𝔸 N.splits.ring.subtype V) (full : C.IsFull) (_ : HasLengths V)
    (inverts : Θ.pole.Inverts V) (base : Prime.Strong.Base 𝔸 W i) [HasLengths W] {e c} (bed : IsAdmissibleSetting Θ.𝔹.h 0 z z' e Γ R j y) (c0 : 0 ≤ c) {κ : Type} {𝒰 : Ultrafilter κ}
    {u p : κ → ℝ} (ray : IsRay 𝒰 u p) {depth storey : κ → ℕ} (follows : ∀ ⦃P⦄, Finally Θ.D.𝒰 P → ∀ᶠ i in 𝒰, P (depth i) (storey i) (u i) (p i)) {Z₀}
    (good : (ℓ.coords base).IsGood J Θ.𝔹.h Z₀) {η} (pos : 0 < η) (flaws : ∀ t ∈ Finset.Icc 1 (powerCellWindow d n), Summit.Generic.koszul Θ.𝔹 (Z₀.mod ⊥) (t • Θ.𝔹.h) ≤ .ofReal η) :
    ∃ Z, Prime.Strong.Trails N.splits.matrices C i.range Θ.𝔹 (d + 2) (d + 2 + d + n) (fresh.part N.splits.matrices C (base.up C Z₀)) Z (germCostConst d (powerCellWindow d n) * η) ∧
      (∀ κ : Robustness.Ranks.Kind (Y.all.deg H), (∀ y ∈ κ.unit, Θ.pole.Divides y) → Z.IsSteady (Y.all.rich H) κ) ∧ ∀ r ∈ Finset.Icc (d + 2) (d + 2 + d), ∀ δ ≥ germCostConst d (powerCellWindow d n) * η,
      ∀ {K : ℕ → Type} [∀ m, OpField (K m)] [∀ m, Algebra ℚ (K m)] (ρ : ∀ m, Prime.Strong.Rep (K m) N.splits.ring) {M : ∀ m, _} (I : ∀ m, Prime.Strong.Chart 𝔸 (ρ m).ψ (M m)),
      (∀ m, (I m).IsFull ∧ (ρ m).bot = ⊥ ∧ (ρ m).top = ⊤ ∧ ∃ θ : _ →+* K m, (ρ m).ψ = θ.comp (N.splits.loc cell m)) → ∀ {v},
      Θ.D.HasValues (R := fun m => (K m)ᵐᵒᵖ) δ (fun m => ((C.special N.splits.matrices (ρ m) (I m) Z).mod ⊥).twist (r • Θ.𝔹.h)) v →
      ∀ {ν}, bed.IsDensityFrom r (fun i => (p i * u i) • θ (depth i) (storey i)) ray c ν →
        ∀ᶠ i in 𝒰, ∀ s : ℤˣ, |ν s (good.sub bed) (good.bot.sub bed) - (s : ℤ) * v (depth i)| ≤ densityValueConstCost d c cost cost' * δ := by
  obtain ⟨fit, ample⟩ := fits E L tidy
  have one : 1 ≤ germCostConst d (powerCellWindow d n) := le_add_of_nonneg_right (by positivity)
  have inside : IsInside Θ.𝔹.h := Θ.ample.1
  obtain ⟨Z, x, g, trails, steady, t, t0, U, few, gives⟩ := ℓ.exists_spreadTrails ring pencils (ample · · |>.2.1) (ample · · |>.1) fit start full inverts eff holds tame stable fresh move rows off base
    good.keeps Θ.central inside pos flaws
  replace trails := trails _ le_rfl
  obtain ⟨⟨U₁, c₁, tied⟩, U₂, c₂, unfolded⟩ := And.intro (tied g tidy) (exists_unfolded (c := bed.round) holds pencils (ample · · |>.1) fit start g)
  have wide : d + 2 + d + n ≤ powerCellWindow d n := le_add_right le_self_add
  refine ⟨Z, ⟨trails.1, fun t m => trails.2 t (Finset.Icc_subset_Icc_right wide m), fun t m => trails.3 t (Finset.Ioc_subset_Ioc (Nat.le_succ _) wide m)⟩, steady, ?_⟩
  intro r m δ large K _ _ ρ M I plain v values ν dense
  rw [Finset.mem_Icc] at m
  have more : η ≤ δ := (le_mul_of_one_le_left pos.le one).trans large; have δ0 := pos.trans_le more
  obtain ⟨U, count, ⟨l₀, l₁⟩, l₂⟩ : ∃ V : Set Site, V.Countable ∧ (U ⊆ V ∧ U₁ ⊆ V) ∧ U₂ ⊆ V := ⟨_, (few.union c₁).union c₂, by simp only [← Set.union_subset_iff, subset_rfl]⟩
  obtain ⟨gives, X, unfolds, spreads⟩ := gives U l₀ count
  have rows : measureCount d r ≤ powerCellWindow d n := by unfold powerCellWindow measureCount; omega
  have cen : Θ.𝔹.cen = (Y.all.cen Θ.𝔹.h <| y ·) := funext (Subtype.ext <| axes ·)
  obtain ⟨γ, defn, three, extra⟩ : ∃ γ, γ = (3 + |cost'| * (|cost| + 1)) * δ ∧ 3 * δ ≤ γ ∧ cost' * ((|cost| + 1) * δ) ≤ γ :=
    ⟨_, rfl, by gcongr; exact le_add_of_nonneg_right (by positivity), by grw [← le_abs_self cost']; linarith only [δ0]⟩
  have γ0 : 0 < γ := by linarith only [three, δ0]
  obtain ⟨J', avoid, worth⟩ := dense.worth (X := good.bot.sub bed) (Y := good.sub bed) (good.bot.keeps.sub_mono bed.holds good.keeps fun _ => bot_le) γ0 (fun t m =>
    ⟨good.bot.sub_koszulDefect_le_of_isGood bed cen γ0.le (koszul_none.trans_le zero_le), good.sub_koszulDefect_le_of_isGood bed cen γ0.le
      ((flaws t (Finset.Icc_subset_Icc_right rows m)).trans (ENNReal.ofReal_le_ofReal (by linarith only [three, δ0, more])))⟩) count
  obtain ⟨_, _, _, Q, span, tors, isTrue, near⟩ := tied U l₁ count gives t0 (η := (|cost| + 1) * δ) (inside.isInside_nsmul_sub_nsmul (s := d + 1) m.1) div δ0.le (fun e le => by
      rw [← add_nsmul]
      exact gives.germ_koszulLength_le div.mem axes inside.isConvex (inside.isInside_nsmul_sub_nsmul (by omega)) δ0.le
        ((trails.3 _ (Finset.mem_Ioc.2 (by unfold powerCellWindow germWindow; omega))).1.trans (ENNReal.ofReal_le_ofReal large)))
    (mul_lt_mul_of_pos_right ((le_abs_self _).trans_lt (lt_add_one _)) δ0) ρ (fun m => (I m).along ℓ.acts) (fun m => (plain m).imp_left (Prime.Strong.Chart.IsFull.along · ℓ.acts)) (v := v)
    ((congrArg (fun Z : ∀ m, Summit.Generic.Part (M m) => Θ.D.HasValues (R := fun m => (K m)ᵐᵒᵖ) ((|cost| + 1) * δ) (fun m => ((Z m).mod ⊥).twist (r • Θ.𝔹.h)) v)
      (funext fun m => C.special_along N.splits.matrices (ρ m) (I m) ℓ.acts Z)).mpr (values.mono (le_mul_of_one_le_left δ0.le (le_add_of_nonneg_left (abs_nonneg _))))) avoid
  obtain ⟨⟨V, low, nears, copies⟩, ω, lim, near⟩ := And.intro (unfolded U l₂ count unfolds avoid span tors isTrue) (near δ δ0)
  have shows : ShowsFrom r γ (measureCount d r) V (good.sub bed).1 bed.round := fun s ⟨early, late⟩ => by
    rw [Finset.mem_Icc] at early
    have cv := Prime.many bed.round s
    obtain ⟨inner, heavy⟩ := spreads _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.2 (show d + 2 ≤ s ∧ s ≤ d + 1 + powerCellWindow d n by omega))) cv
    have equal : Rk ((fresh.part N.splits.matrices C (base.up C Z₀)).row (s • Θ.𝔹.h)) ((fresh.part N.splits.matrices C (base.up C ⊥)).row _) = Rk (Z₀.row (s • Θ.𝔹.h)) ⊥ :=
      by simpa only [Prime.gauge_eq] using! (fresh.gap_eq N.splits.matrices full cv).trans ((base.same full (Y := Z₀) (X := ⊥)).1 cv)
    have size : mass ((good.keeps.sub holds).row cv) = ex (Z₀.row (s • Θ.𝔹.h)) ⊥ :=
      .trans (congrArg (xs _) ((congrArg (widen j) (Submodule.map_bot _)).trans (widen_bot j)).symm) (good.bot.keeps.excess_submodule_row_eq holds cv good.keeps)
    replace heavy := ENNReal.toReal_le_of_le_ofReal (add_nonneg δ0.le (show 0 ≤ mass (hullOf Γ R U g.row cv X) from ENNReal.toReal_nonneg)) ((equal.ge.trans ((Rk.mono le_rfl bot_le).trans ((Rk.triangle _ (Z.row _) _).trans
      (add_le_add ((trails.3 s (Finset.mem_Ioc.2 (by omega))).2.1.trans (ENNReal.ofReal_le_ofReal large)) heavy)))).trans (ENNReal.ofReal_add δ0.le (show 0 ≤ mass (hullOf Γ R U g.row cv X) from ENNReal.toReal_nonneg)).ge)
    exact ((nears s (inside.isInside_nsmul_sub_nsmul (by omega)) δ δ0).close (δ := 2 * δ) ⟨by
      rw [relLength_eq_mass_sup_sub, sup_comm] at inner; rw [relLength_eq_mass_sup_sub]; change ex _ _ ≤ _ at heavy; change mass ((good.keeps.sub holds).row cv ⊔ _) - _ ≤ _; linarith only [inner, heavy, size, more],
        inner.trans (by linarith only [more, δ0])⟩).mono (by linarith only [three])
  filter_upwards [follows near, worth _ V (fun _ _ => .of_forall fun _ => by simpa [ex] using γ0.le) low (fun s _ =>
    (congrArg (Γ.Nears _ _ · γ) ((congrArg (widen j) (Submodule.map_bot ((ℓ.coords base).frame holds (Prime.many bed.round s)))).trans (widen_bot j))).mpr (nears_torsion (c := bed.round) fit start γ0))
    shows (ω := (t * ω ·)) (by simpa using lim.const_mul (t : ℝ))] with i near worth s
  obtain ⟨T₁, mirrors, close⟩ := near (ray.weight i) rfl
  obtain ⟨T₂, chi, mirrors⟩ := copies T₁ (by
    rintro _ ⟨s, -, rfl | ⟨_, ⟨⟩, -⟩⟩
    rw [← add_assoc]; exact isTrue.good (by convert (inside.isInside_nsmul_sub_nsmul (s := d + 1) m.1).add (Prime.many (show IsConvex (FibreRefinement.long Θ.𝔹.h 0 z z' u p i).1 from (bed.isAmple ray i).nef) s) using 1; abel)) mirrors
  replace worth := worth (T₂.weaken ((mul_div_cancel₀ _ (Nat.cast_pos.2 t0).ne').trans_le extra) le_rfl) mirrors s
  change |_ - _ * (p i * u i * θ (depth i) (storey i) T₂.chi)| ≤ _ at worth
  rw [chi, map_smul, smul_eq_mul, mul_left_comm _ (t : ℝ)] at worth
  refine (abs_sub_le ..).trans ((add_le_add worth (le_trans ?_ close)).trans_eq (by rw [defn, densityValueConstCost]; ring))
  rw [← mul_sub, abs_mul]; obtain rfl | rfl := Int.units_eq_one_or s <;> simp

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
