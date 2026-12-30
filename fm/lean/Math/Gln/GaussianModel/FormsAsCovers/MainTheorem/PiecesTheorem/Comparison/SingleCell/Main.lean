import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.DensityCombination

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
variable {Γ N loc A' cell}

theorem hasLengths_sum {M : GrMod (Y.all.deg H) (ModuleCat.{0} Ω'ᵐᵒᵖ)} (fin : ∀ a, elen (M.obj a) ≠ ⊤) (u : ι → Deg H) : HasLengths (Summit.Strong.Defect.twists M u) := fun a =>
  have _all (a) : Finite' Ω' (M.obj a) := ⟨by have := fin a; rwa [Summit.Generic.elen_eq_top_bot, Prime.gauge_eq] at this⟩
  inferInstanceAs (Finite' _ (∀ i, M.obj (a + u i)))

theorem onto_of_shuts {M : GrMod (Y.all.deg H) (ModuleCat.{0} Ω'ᵐᵒᵖ)} {θ : Prime.Strong.Pole Y.all H} {Z : Summit.Generic.Part M} {g : Deg H} (h : θ.Inverts M) (shuts : Prime.Strong.Shuts θ Z)
    (k : θ.Divides ((Y.all.cox H).form g)) (p : 0 ≤ g.1) (m : IsConvex a.1) (e : a + g = b) : Z.row b ≤ (Z.row a).map (M.act a b (Y.all.of g 1)).hom := by
  subst e; rw [← show ((Y.all.cox H).form g).x = Y.all.of g 1 from ite_eq_left p]
  exact (h.steady_lift (κ := ⟨∅, ∅, {(Y.all.cox H).form g}⟩) (forall_eq.2 k) Z shuts rfl m).ge

set_option genSizeOf false in
set_option genInjectivity false in
variable (X) in
structure DensityRay (𝒱 : Ultrafilter ℕ) (h z z' : Deg H) (θ : ℕ → ℕ → Transport.Test H) (a : ℝ) where
  {κ : Type} {𝒰 : Ultrafilter κ} {u p : κ → ℝ}
  ray : IsRay 𝒰 u p
  (depth storey : κ → ℕ)
  follows ⦃Q : ℕ → ℕ → ℝ → ℝ → Prop⦄ : Finally 𝒱 Q → ∀ᶠ i in 𝒰, Q (depth i) (storey i) (u i) (p i)
  pos : 0 < a
  norm : ∃ (𝒯 : _) (U : _) (b : Deg H) (r : ℝ) (n : κ → ℝ), Summit.Strong.HasNorm X 𝒯 U ∅ b a ∧ IsConvex b.1 ∧ 0 < r ∧ Tendsto n 𝒰 atTop ∧ ∀ᶠ i in 𝒰, letI l := long h 0 z z' u p i
    IsConvex (l.1 - U) ∧ IsConvex (l - r • (Tests.Space.polar H + n i • b)).1 ∧ (p i * u i) • θ (depth i) (storey i) ∈ 𝒯 l

abbrev DensityRay.test {𝒱 θ a} {h z z' : Deg H} (w : DensityRay X 𝒱 h z z' θ a) (i : w.κ) : Transport.Test H := (w.p i * w.u i) • θ (w.depth i) (w.storey i)

theorem exists_dyadic (𝒱 : Ultrafilter ℕ) (top : ↑𝒱 ≤ (atTop : Filter ℕ)) (α β : ℕ) : ∃ (𝒰 : Ultrafilter (ℕ × ℕ × ℕ)) (u p : _ → ℝ), IsRay 𝒰 u p ∧
    (∀ i, ∃ a b : ℕ, u i + p i = (β + 1) * 2 ^ a ∧ u i = (α + 1) * 2 ^ b) ∧ ∀ ⦃Q⦄, Finally 𝒱 Q → ∀ᶠ i in 𝒰, Q i.1 i.2.1 (u i) (p i) := by
  obtain ⟨u, defn⟩ : ∃ u : ℕ → ℕ, ∀ m, u m = (α + 1) * 2 ^ Nat.log 2 ((m + 1) / (α + 1)) := ⟨_, fun _ => rfl⟩
  have near : ∀ᶠ m in 𝒱, (u m : ℝ) ∈ Set.Icc ((m + 1 : ℕ) / 2 : ℝ) (m + 1 : ℕ) := top <| (eventually_ge_atTop α).mono fun m l => by
    have a := (Nat.le_div_iff_mul_le α.succ_pos).1 (Nat.pow_log_le_self 2 (Nat.div_pos (Nat.succ_le_succ l) α.succ_pos).ne')
    have b := (Nat.div_lt_iff_lt_mul α.succ_pos).1 (Nat.lt_pow_succ_log_self one_lt_two ((m + 1) / (α + 1)))
    exact ⟨(div_le_iff₀ two_pos).2 (mod_cast b.le.trans_eq (by rw [defn, Nat.pow_succ, Nat.succ_eq_add_one]; ring)), Nat.cast_le.2 (((defn m).trans (mul_comm ..)).trans_le a)⟩
  have big (m a : ℕ) : (a : ℝ) < (β + 1) * 2 ^ (a + u m) - u m := lt_sub_iff_add_lt.2 (mod_cast Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_left _ β.succ_pos))
  let 𝒰 := 𝒱.bind fun m => (hyperfilter ℕ).bind fun n => (hyperfilter ℕ).map (m, n, ·)
  have key ⦃Q⦄ (h : Finally 𝒱 Q) : ∀ᶠ i : ℕ × ℕ × ℕ in 𝒰, Q i.1 i.2.1 (u i.1) ((β + 1) * 2 ^ (i.2.2 + u i.1) - u i.1) := eventually_bind.2 <| (near.and h).mono fun m h =>
    eventually_bind.2 <| Nat.hyperfilter_le_atTop <| h.2.mono fun _ k => Nat.hyperfilter_le_atTop ((tendsto_atTop_mono (big m · |>.le) tendsto_natCast_atTop_atTop).eventually (k _ h.1))
  refine ⟨𝒰, _, _, ⟨fun i => ⟨by rw [defn]; positivity, (big ..).trans_le' (Nat.cast_nonneg _)⟩, fun s h => key (Q := fun _ _ a b => (a, b) ∈ s) ?_⟩,
    fun i => ⟨_, Nat.log 2 ((i.1 + 1) / (α + 1)), add_sub_cancel .., by simp [defn]⟩, key⟩
  exact top <| (((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_div_const two_pos).eventually (eventually_forall_ge_atTop.2 (eventually_curry_iff.1 h))).mono
    fun _ k => .of_forall fun _ u m => k u m.1

set_option maxHeartbeats 2400000 in
theorem TiedOnGerms.round [Summit.Generic.HasStandard (Y.all.axes H)] [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]
    {Θ : Prime.Strong.Ray Y H n} {z z' θ cost cost' c e}
    (agree : TiedOnGerms o Γ N loc (cell true) Θ.D Θ.𝔹.h z z' θ cost cost') (ω : DensityRay X Θ.D.𝒰 Θ.𝔹.h z z' θ c) (legs : AreLegs z z' T) (slant : Slant X 0 z.1 z'.1 e ∧ e ≤ 2)
    (low : ∀ v, ∀ t > 0, Y.all.sec ↑(T.deg v - t • Θ.𝔹.h) = ⊥) (small : ∃ δ > (0 : ℝ), IsConvex (Θ.𝔹.h - T.deg (δ, δ)).1 ∧ Θ.pole.Divides ((Y.all.cox H).form (T.deg (δ, δ))))
    (pencils : Γ.HasPencils) (fits : AllFit o T)
    (start : IsConvex o.1) (long : Summit.Generic.IsLong d (d + 2) n) (eff : ∀ w : ℕ, ∃ k : ℕ, X.Effective (k • T.deg 1 - w • Θ.Φ).1) {y} (div : Lat.Divides Y y Θ.𝔹.h (d • Θ.𝔹.h.1))
    (axes : ∀ i, Θ.𝔹.x i = Y.all.of Θ.𝔹.h (y i)) {Q : Prime.Inner Y H A} {f}
    (ready : Q.IsReady N.splits f Θ) {J E : Site ↪ Site} (fresh : Prime.Strong.Fresh (Q.acts N.splits J))
    (move : fresh.e = moveHom E) (rows : ∀ t ∈ B.rows, E t = t) (off : .range E ⊆ (N.site '' .range J)ᶜ) {i : Op A'.L →+* Op A.L} (same : ∀ z, A.ι (i z) = A'.ι z)
    (δ : Prime.Strong.Descent Q J i) (fine : (δ.base N.splits).IsGood Θ)
    (O : ∀ e, Prime.CellChoice f (cell e)) {u : ι → Deg H} (cv : ∀ j, IsConvex (u j).1) {w : ℕ} (wide : powerCellWindow d n ≤ w)
    (ε : ℝ) {l : ℝ} (l0 : 0 ≤ l) (tiny : l * (∑ j, |Summit.Generic.twistWeights d (d + 2) j|) * (c * densityMeasureCostConstant d) ≤ 1)
    {V : Y.Sheaf H} (tidy : V.IsTidy (CategoryTheory.CategoryStruct.id V.M)) {L : Flat fun _ => V.M} {k : Deg H → ℕ} {R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)} {Φ}
    {j : Op A'.L →+* Up Γ.E} (ℓ : Likeness (R := R) (Φ := Φ) (j := j) (e := A.ι.toRingHom.comp i) (Q := Q.sum N.splits cv) (Θ := (Q.acts N.splits J).sum u) (J₀ := J))
    (ring : IsLocalRing (N := N) loc Φ) (holds : Sites.Holds Γ R j) :
    letI M (e) := (O e).weak ((ready.sum cv).weak (cell e)) rfl
    ∃ (bed : IsAdmissibleSetting Θ.𝔹.h 0 z z' e Γ R j y) (ν : Fin (d + 1) → _),
      (∀ r : Fin (d + 1), bed.IsDensityFrom (d + 2 + r) ω.test ω.ray (c * densityMeasureCostConstant d) (ν r)) ∧
      (∀ ⦃Z⦄, (δ.ρ.twists u).Keeps Θ.pole Z → (ℓ.coords ((δ.base N.splits).sum cv)).IsGood J Θ.𝔹.h Z) ∧ letI μ := (ℓ.coords ((δ.base N.splits).sum cv)).powerCellMeasure J bed l ν
      Prime.Strong.IsMeasure Θ.𝔹 ((δ.ρ.twists u).Keeps Θ.pole) w ε μ ∧
    ∀ G : ∀ e, Prime.Strong.Fibre (K := fun m => ((O e).𝕋 m).base.C) (A.ι.toRingHom.comp i).range ((Q.acts N.splits J).sum u) Θ.D.𝒰 (M e).V (cond e 1 1),
      (∀ m, ((G true).ρ m).bot = ⊥ ∧ ((G true).ρ m).top = ⊤ ∧ ∃ θ : _ →+* _, ((G true).ρ m).ψ = θ.comp (N.splits.loc (cell true) m)) → ∀ ρ,
      Prime.Strong.Round (D := Θ.D) (K := fun e m => ((O e).𝕋 m).base.C) (M := M) N.splits.matrices ((Q.farChart N.splits J).sum cv) ((δ.base N.splits).sum cv) G ρ Θ.𝔹
        ((δ.ρ.twists u).Keeps Θ.pole) w ε l ((fresh.sum cv).part N.splits.matrices ((Q.farChart N.splits J).sum cv)) 0 (l * powerCellConstCost d n (c * densityMeasureCostConstant d) cost cost') μ := by
  obtain ⟨⟨fit, ample⟩, _, suit⟩ := And.intro (fits V L tidy) ready.suit
  have regular : (Q.farCone J).IsRegular := (Prime.Inner.isRegular_near J suit.regular).map A.ι.toRingHom
  have := hasLengths_twists (M := (Q.farCone J).module) regular.finite u
  have lengths := hasLengths_sum (M := δ.C.module) fine.finite u
  have bed : IsAdmissibleSetting Θ.𝔹.h 0 z z' e Γ R j y := ⟨holds, pencils, (ample · · |>.1), start, fit, slant.1, slant.2,
    legs, ⟨0, 1, Y.all.one (by simp [FibreRefinement.twists]), isUnit_one⟩, Θ.ample.1, low, div⟩
  have nonneg (x : ℝ) (p : 0 < x) : 0 ≤ (T.deg (x, x)).1 := T.nonneg ⟨p.le, p.le⟩
  have kept ⦃Z⦄ (good : (δ.ρ.twists u).Keeps Θ.pole Z) : (ℓ.coords ((δ.base N.splits).sum cv)).IsGood J Θ.𝔹.h Z :=
    ⟨ℓ.keeps _ fun a c s m v k => ⟨_, good.step m.mem v k, δ.val_sum N.splits cv m v⟩, small.imp fun x ⟨p, q, k⟩ => ⟨p, q, fun _ m =>
      onto_of_shuts (fine.inverts.twists u) good.shuts k (nonneg x p) m (sub_add_cancel ..)⟩⟩
  obtain ⟨_, _, _, _, _, norm, nb, r0, top, admits⟩ := ω.norm
  choose ν dense using fun r : Fin (d + 1) => bed.exists_measureFrom (q := d + 2 + r) (τ := ω.test) ω.ray (by omega) norm ω.pos nb r0 top admits
  have c0 : 0 < c * densityMeasureCostConstant d := by
    have := ω.pos; have := bareCount_pos (d := d); have := longTwistFlawConstantCost_pos (d := d) (longCount d)
    unfold densityMeasureCostConstant nearCostConst₂ densityValueCostConstant bracketCostConstant; positivity
  refine ⟨bed, ν, dense, kept, isMeasure_combine (fun r => Coords.isMeasure bed (funext (Subtype.ext <| axes ·)) (dense r).isDensity c0 ε) c0
    (fun r => le_trans (by have := r.2; unfold powerCellWindow measureCount; omega) wide) kept (by simpa only [abs_mul, abs_neg, abs_of_nonneg l0, ← Finset.mul_sum] using tiny), fun G plain ρ => ?_⟩
  exact agree.round_of tidy ℓ ring holds pencils fits start eff div axes (fun _ => ⟨_, rfl⟩)
    (fun γ z => ⟨γ • z, (same _).trans ((map_smul A'.ι ..).trans (congrArg _ (same z).symm))⟩) (fresh.sum cv) move rows off ((Q.farChart N.splits J).sum cv)
    (Prime.Strong.Chart.IsFull.sum (Prime.Strong.Acts.Gives.full _) cv) this ((Prime.Inner.Poles.inverts (Φ := Θ.pole) J suit.pole.1 _).twists u) ((δ.base N.splits).sum cv)
    bed c0.le ω.ray ω.follows dense long kept wide ε l0 (K := fun e m => ((O e).𝕋 m).base.C)
    (M := fun e => (O e).weak ((ready.sum cv).weak (cell e)) rfl) G plain ρ (fun _ _ => rfl) fun _ m y k => let ⟨⟨_, a, b⟩, c⟩ := suit.units m y k; ⟨(Prime.Inner.Poles.isPole J a b).1.sum cv, c⟩

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
