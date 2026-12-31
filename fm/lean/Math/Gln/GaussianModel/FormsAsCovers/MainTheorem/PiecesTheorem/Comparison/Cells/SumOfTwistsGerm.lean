import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Cells.AlmostRegularPart
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Twist.Main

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

variable {P F Ω' C₀ α β γ : Type} [OpField F] [OpField Ω'] [OpField C₀] [Divisors P] [Fintype α] [Fintype β] [Fintype γ] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over}
  {H : (convex P).Convex} {J J₀ : Site ↪ Site} {a b o : Deg H} {E : Y.Sheaf H} {L : Flat fun _ => E.M} [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {φ : F →ₒ Ω'}
  {Γ : Plane S φ T.reserved} {B : Prime.Ground} {A A' : B.Tame tripleUltrafilter} {N : Sites T A} {k : Deg H → ℕ} {R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)}
  {Φ : Up Γ.E →+* UltraPower B.E tripleUltrafilter} {j : C₀ →+* Up Γ.E} {e : C₀ →+* UltraPower B.E tripleUltrafilter} {Q : Prime.Inner Y H A} {Θ : Prime.Strong.Acts N.splits.ring Y Q.n}
  {W : GrMod (Y.all.deg H) (ModuleCat.{0} C₀ᵐᵒᵖ)} {M : GrMod (Y.all.deg H) (ModuleCat.{0} (UltraPower B.E tripleUltrafilter)ᵐᵒᵖ)}

omit [NeZero d] in
theorem nonempty_likeness {ι : Type} [Fintype ι] [DecidableEq ι] {V : Y.Mod H} (taut : Model.Over.IsTaut V) (reg : Model.Over.IsRegular V) {L₀ : Flat fun _ => V} {n : Deg H → ℕ}
    (R₀ : ∀ a : Deg H, IsConvex a.1 → N.Row L₀ (a + o) (n a)) {u : ι → Deg H} (cv : ∀ i, IsConvex (u i).1) {D : Deg H → Deg H} (eq : ∀ a, D a = a + b) (cb : IsConvex b.1)
    {L : Flat fun _ => ((Prime.isTaut_twists taut (u · + b)).sheaf (Prime.isRegular_twists reg (cv · |>.add cb))).M} (R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a))
    (within : N.Within A') (le : Set.range A'.ι ⊆ e.range) (comp : ∀ z, Φ (Prime.Yoneda.up Γ.j z) = N.Φ z) (val : ∀ z, Φ (j z) = e z) : letI Q := (Sites.inner R₀).along D eq cb
    Nonempty (Likeness (R := R) (Φ := Φ) (j := j) (e := e) (Q := Q.sum N.splits cv) (Θ := (Q.acts N.splits J₀).sum u) (J₀ := J₀)) :=
  letI Q := (Sites.inner R₀).along D eq cb
  let ⟨f, mem⟩ := Sites.exists_sum taut R₀ N.splits cv eq cb R
  ⟨f, comp, val, fun {a b s} p q m => Matrix.map_injective N.splits.ring.subtype_injective (((Q.sum N.splits cv).gives N.splits J₀ p q m).trans
    ((Prime.diagOf_map _ (map_zero A.ι)).trans ((congrArg Prime.diagOf (funext fun i => Q.gives N.splits J₀ (a := a + u i) (b := b + u i) (p.add (cv i)) (q.add (cv i))
      (by rwa [add_sub_add_right_eq_sub]))).symm.trans (Prime.Strong.Acts.map_sum _ s).symm))), fun p r c => le (mem within _ p c r).2, fun p r c => le (mem within _ p r c).1⟩

omit [NeZero d] in
theorem hasLengths_twists {ι : Type} [Fintype ι] (fin : ∀ a, elen (M.obj a) ≠ ⊤) (u : ι → Deg H) : HasLengths (Summit.Strong.Defect.twists M u) := fun a =>
  have _all (a) : Finite' (UltraPower B.E tripleUltrafilter) (M.obj a) := ⟨by have := fin a; rwa [Summit.Generic.elen_eq_top_bot, Prime.gauge_eq] at this⟩
  inferInstanceAs (Finite' _ (∀ i, M.obj (a + u i)))

namespace Likeness
variable (ℓ : Likeness (R := R) (Φ := Φ) (j := j) (e := e) (Q := Q) (Θ := Θ) (J₀ := J₀)) {C : Prime.Strong.Chart Θ N.splits.ring.subtype M}

set_option maxHeartbeats 800000 in
theorem exists_trails [HasLengths M] {𝓢 : Subring (Up Γ.E)} {loc : 𝓢 →+* N.splits.ring} (ring : IsLocalRing (N := N) loc Φ) (pencils : Γ.HasPencils)
    (full : ∀ b : Deg H, IsConvex b.1 → T.Full L (b + o)) (ample : ∀ b : Deg H, IsConvex b.1 → T.Ample L (b + o)) (fit : IsFit L T) (start : IsConvex o.1) (whole : C.IsFull)
    {θ : Prime.Strong.Pole Y.all H} (inverts : θ.Inverts M) (eff : ∀ w : ℕ, ∃ k : ℕ, X.Effective (k • T.deg 1 - w • θ.g).1)
    (holds : Sites.Holds Γ R j) (tame : ∀ z, e z ∈ Set.range A.ι) (stable : ∀ (γ : 𝔖) z, γ • e z ∈ e.range) (f : Prime.Strong.Fresh Θ) {D : Site ↪ Site} (move : f.e = moveHom D)
    (rows : ∀ t ∈ B.rows, D t = t) (off : .range D ⊆ (N.site '' .range J₀)ᶜ) (base : Prime.Strong.Base Θ W e) {Z₀} (kept : (ℓ.coords base).Keeps J Z₀) {𝔹 : Axes (Y.all.deg H) d}
    (cen : ∀ i, ∃ z : Subring.center Y.Ring, Y.all.value (𝔹.x i) = z) (inside : IsInside 𝔹.h) {w : ℕ} {η : ℝ} (pos : 0 < η)
    (flaws : ∀ t ∈ Finset.Icc 1 w, Summit.Generic.koszul 𝔹 (Z₀.mod ⊥) (t • 𝔹.h) ≤ .ofReal η) : ∃ (Z : _) (x : _) (g : Sites.Germ Γ R (a := (d + 1) • 𝔹.h) x),
      (∀ 𝓣 ≥ e.range, Prime.Strong.Trails N.splits.matrices C 𝓣 𝔹 (d + 1) w (f.part N.splits.matrices C (base.up C Z₀)) Z (germCostConst d w * η)) ∧
      (∀ κ : Robustness.Ranks.Kind (Y.all.deg H), (∀ y ∈ κ.unit, θ.Divides y) → Z.IsSteady (Y.all.rich H) κ) ∧
      ∃ n > 0, ∃ U₀ : Set Site, U₀.Countable ∧ ∀ U ⊇ U₀, U.Countable → Gives (C.along ℓ.acts) loc g U Z n := by
  replace flaws (t) (m : t ∈ Finset.Icc 1 w) := (koszul_odd (N := N) base whole f Z₀ cen inside.isConvex (a := t • 𝔹.h) (by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.1 m).1
    rw [succ_nsmul, add_sub_cancel_right]; exact Prime.many inside.isConvex t)).trans_le (flaws t m)
  obtain ⟨Z, x, g, shuts, low, near, gives⟩ := ℓ.exists_nearby ring pencils full ample fit start whole θ inverts eff holds tame stable (room_of (N := N) off)
    (ℓ.odd base holds kept whole f move rows off) inside pos flaws
  have first := f.isTame N.splits.matrices whole (𝓣 := e.range) (by rintro _ ⟨z, rfl⟩; rw [move]; exact (exists_move_eq D (e z)).elim fun γ k => Set.mem_of_eq_of_mem k (stable γ z))
    (base.isTame N.splits.matrices whole (X := Z₀))
  exact ⟨Z, x, g, fun 𝓣 le => ⟨⟨fun _ p => let ⟨E, k⟩ := first p; ⟨E.map (Subring.inclusion le), k⟩, low 𝓣 le⟩,
    fun t m => (flaws t m).trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left pos.le (le_add_of_nonneg_right (by positivity)))), fun t m =>
      have ⟨a, b⟩ := Finset.mem_Ioc.1 m; have k := near.near t (Finset.mem_Icc.2 ⟨a, le_add_left b⟩)
      ⟨near.koszul t (Finset.mem_Icc.2 ⟨a, b⟩), le_add_self.trans k, le_self_add.trans k⟩⟩, fun _ unit => inverts.steady_lift unit Z shuts, gives⟩

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement.Likeness
