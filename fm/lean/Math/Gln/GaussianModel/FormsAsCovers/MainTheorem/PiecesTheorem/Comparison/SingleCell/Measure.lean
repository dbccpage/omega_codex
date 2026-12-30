import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.SumSurjectsOnQuotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.Main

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
open Model.Over (IsTaut IsRegular)

variable (T) in
structure IsPencilRay (Θ : Prime.Strong.Ray Y H n) (z z' : Deg H) : Prop where
  legs : AreLegs z z' T
  slant : ∃ e, Slant X 0 z.1 z'.1 e ∧ e ≤ 2
  low : ∀ v, ∀ t > 0, Y.all.sec ↑(T.deg v - t • Θ.𝔹.h) = ⊥
  small : ∃ δ > (0 : ℝ), IsConvex (Θ.𝔹.h - T.deg (δ, δ)).1 ∧ Θ.pole.Divides ((Y.all.cox H).form (T.deg (δ, δ)))
  eff (w : ℕ) : ∃ k : ℕ, X.Effective (k • T.deg 1 - w • Θ.Φ).1
  axes : ∃ y, Lat.Divides Y y Θ.𝔹.h (d • Θ.𝔹.h.1) ∧ ∀ i, Θ.𝔹.x i = Y.all.of Θ.𝔹.h (y i)
  big : X.IsBig H

def DensityRay.Values {𝒱 θ c} {h z z' : Deg H} (ω : DensityRay X 𝒱 h z z' θ c) (j : Op A'.L →+* Up Γ.E) {V : Y.Mod H} {L₀ : Flat fun _ => V} {k : Deg H → ℕ}
    (R : ∀ a : Deg H, IsConvex a.1 → N.Row L₀ (a + o) (k a)) (b : Deg H) (zeros : ∀ a, (Fin (k a) → Op A.L) → Prop) (η : ℝ) (x : Fin (d + 1) → ℝ) : Prop :=
  ∀ {M : Y.Mod H} (L : Flat fun _ => M) (g : V ⟶ M), IsTaut M → (∀ b, Function.Surjective (g.app b)) → ∀ γ ≥ η, ∀ r : Fin (d + 1), letI q := d + 2 + r.1
    IsWorthy T L h (b + o) z z' q ω.test ω.ray (fun U => ∀ t ∈ Finset.Icc q (measureCount d q), ∀ a p, a = t • h + b → Solves Γ L j (R a p) g (zeros a) U γ) (x r) (144 * γ)
      (c * densityMeasureCostConstant d * (144 * γ))

omit [DecidableEq ι] in
theorem abs_combine {α : Type} {w x : ι → ℝ} {ν : ι → ℤˣ → α → α → ℝ} {U V δ} (h : ∀ r (s : ℤˣ), |ν r s V U - (s : ℤ) * x r| ≤ δ) (s : ℤˣ) :
    |combine w ν s V U - (s : ℤ) * ∑ r, w r * x r| ≤ (∑ r, |w r|) * δ := by
  have sign (w : ℝ) : |w| * ((if 0 ≤ w then s else -s : ℤˣ) : ℤ) = w * (s : ℤ) := by obtain k | k := le_or_gt 0 w; exacts [by simp [k], by simp [k.not_ge, abs_of_neg k]]
  rw [combine, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [← mul_assoc, mul_comm _ (w r), ← sign, mul_assoc, ← mul_sub, abs_mul, abs_abs]; exact mul_le_mul_of_nonneg_left (h ..) (abs_nonneg _)

set_option maxHeartbeats 2400000 in
theorem TiedOnGerms.exists_measure [Summit.Generic.HasStandard (Y.all.axes H)] [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {Θ : Prime.Strong.Ray Y H n}
    {z z' θ cost cost' c} (agree : TiedOnGerms (b + o) Γ N loc (cell true) Θ.D Θ.𝔹.h z z' θ cost cost') (ω : DensityRay X Θ.D.𝒰 Θ.𝔹.h z z' θ c)
    (whole : ∀ i, ∃ u v : ℕ, ω.u i + ω.p i = u ∧ ω.u i = v) (ray : IsPencilRay T Θ z z') {Φ j} (field : IsEmbeddedBoundedField Γ N loc A' Φ j) (fits : AllFit (b + o) T) (start : IsConvex o.1)
    (long : Summit.Generic.IsLong d (d + 2) n) {V : Y.Mod H} (taut : IsTaut V) (reg : IsRegular V) {L₀ : Flat fun _ => V} {k : Deg H → ℕ}
    (R₀ : ∀ a : Deg H, IsConvex a.1 → N.Row L₀ (a + o) (k a)) (cb : IsConvex b.1) {f} (ready : ((Sites.inner R₀).twist cb).IsReady N.splits f Θ) {J E : Site ↪ Site}
    (fresh : Prime.Strong.Fresh (((Sites.inner R₀).twist cb).acts N.splits J)) (move : fresh.e = moveHom E) (rows : ∀ t ∈ B.rows, E t = t) (off : .range E ⊆ (N.site '' .range J)ᶜ)
    {i : Op A'.L →+* Op A.L} (same : ∀ z, A.ι (i z) = A'.ι z) (δ : Prime.Strong.Descent ((Sites.inner R₀).twist cb) J i) (fine : (δ.base N.splits).IsGood Θ)
    (O : ∀ e, Prime.CellChoice f (cell e)) {u : ι → Deg H} (cv : ∀ j, IsConvex (u j).1) {j₀} (zero : u j₀ = 0) (ε : ℝ) {l : ℝ} (l0 : 0 ≤ l)
    (tiny : l * (∑ j, |Summit.Generic.twistWeights d (d + 2) j|) * (c * densityMeasureCostConstant d) ≤ 1) : letI Q := (Sites.inner R₀).twist cb; letI M (e) := (O e).weak ((ready.sum cv).weak (cell e)) rfl
    ∃ μ, Prime.Strong.IsMeasure Θ.𝔹 ((δ.ρ.twists u).Keeps Θ.pole) (powerCellWindow d n) ε μ ∧
    (∀ G : ∀ e, Prime.Strong.Fibre (K := fun m => ((O e).𝕋 m).base.C) (A.ι.toRingHom.comp i).range ((Q.acts N.splits J).sum u) Θ.D.𝒰 (M e).V (cond e 1 1),
      (∀ m, ((G true).ρ m).bot = ⊥ ∧ ((G true).ρ m).top = ⊤ ∧ ∃ θ : _ →+* _, ((G true).ρ m).ψ = θ.comp (N.splits.loc (cell true) m)) → ∀ ρ,
      Prime.Strong.Round (D := Θ.D) (K := fun e m => ((O e).𝕋 m).base.C) (M := M) N.splits.matrices ((Q.farChart N.splits J).sum cv) ((δ.base N.splits).sum cv) G ρ Θ.𝔹
        ((δ.ρ.twists u).Keeps Θ.pole) (powerCellWindow d n) ε l ((fresh.sum cv).part N.splits.matrices ((Q.farChart N.splits J).sum cv)) 0
          (l * powerCellConstCost d n (c * densityMeasureCostConstant d) cost cost') μ) ∧
    ∀ {Z : Bool → Summit.Generic.Part δ.C.module} {zeros : Bool → ∀ a, (Fin (k a) → Op A.L) → Prop} {η}, Z false ≤ Z true → 0 < η →
      (∀ e, δ.ρ.Keeps Θ.pole (Z e) ∧ (δ.ρ.twists u).Keeps Θ.pole (summandPart u j₀ (Z e))) → (∀ e {a : Deg H} (q : IsConvex a.1) v, v ∈ (Z e).row a ↔ zeros e (a + b) (i ∘ δ.C.val q v)) →
      (∀ e, ∀ t ∈ Finset.Icc 1 (powerCellWindow d n), Summit.Generic.koszul Θ.𝔹 ((Z e).mod ⊥) (t • Θ.𝔹.h) ≤ .ofReal η) → ∃ x : Bool → Fin (d + 1) → ℝ, (∀ e, ω.Values j R₀ b (zeros e) η (x e)) ∧
        ((∀ a v, zeros true a v) → x true = 0) ∧
        ∀ s : ℤˣ, |μ s (summandPart u j₀ (Z true)) (summandPart u j₀ (Z false)) - (s : ℤ) * ∑ r, -l * Summit.Generic.twistWeights d (d + 2) r * (x false r - x true r)| ≤ 4 * η := by
  obtain ⟨⟨e, slant⟩, y, div, axes⟩ := And.intro ray.slant ray.axes
  obtain ⟨𝓔, L, k', R, ℓ, tidy, tight, carry⟩ := field.exists_summed fits ray.big start taut reg R₀ cb cv zero same J
  obtain ⟨bed, ν, dense, kept, measure, round⟩ := agree.round ω ray.legs slant ray.low ray.small field.pencils fits (cb.add start) long ray.eff div axes ready fresh move rows off same δ fine O cv
    le_rfl ε l0 tiny tidy ℓ field.ring (field.holds R)
  refine ⟨_, measure, round, ?_⟩
  clear measure round
  intro Z zeros η le pos keeps eqs flaws
  have lengths := hasLengths_sum (M := δ.C.module) fine.finite u
  have finite : HasLengths δ.C.module := fun a => ⟨by have := fine.finite a; rwa [Summit.Generic.elen_eq_top_bot, Prime.gauge_eq] at this⟩
  have full : (δ.base N.splits).I.IsFull := Prime.Strong.Acts.Gives.full fun _ _ _ => rfl
  have none : (Y.all.axes H).NoZero (.range Θ.𝔹.x) := by simpa only [pow_one] using Θ.zero 1
  have all : δ.ρ.Keeps Θ.pole ⊤ := ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩
  have flaw {V} (k : δ.ρ.Keeps Θ.pole V) (h : ∀ t ∈ Finset.Icc 1 (powerCellWindow d n), Summit.Generic.koszul Θ.𝔹 (V.mod ⊥) (t • Θ.𝔹.h) ≤ .ofReal η) (r : Fin (d + 1)) (t)
      (m : t ∈ Finset.Icc 1 (measureCount d (d + 2 + r))) : ((kept (keeps_slot (j₀ := j₀) k)).sub bed).1.scalarKoszulHomology bed.round y t ≤ η :=
    (kept (keeps_slot k)).sub_koszulDefect_le_of_isGood bed (funext (Subtype.ext <| axes ·)) pos.le ((koszul_slot none bed.round (Prime.many bed.round t) cv fine.good).trans (by
      rw [zero, add_zero]; exact h t (Finset.Icc_subset_Icc_right (by have := r.2; unfold powerCellWindow measureCount; omega) m)))
  have top := flaw all fun t _ => (koszul_whole none bed.round (Prime.many bed.round t) fine.good).trans_le zero_le
  replace flaw (e) := flaw (keeps e).1 (flaws e)
  refine ⟨fun e r => ν r 1 ((kept (keeps_slot (j₀ := j₀) all)).sub bed) ((kept (keeps_slot (j₀ := j₀) (keeps e).1)).sub bed), fun e M L' g t onto γ large r => ?_,
    fun each => funext fun r => ?_, fun s =>
    (abs_combine (fun r => (dense r).home le pos (kept (keeps false).2) (kept (keeps true).2) (kept (keeps_slot (keeps false).1)) (kept (keeps_slot (keeps true).1)) (kept (keeps_slot all))
      (List.forall_mem_cons.2 ⟨flaw false r, List.forall_mem_cons.2 ⟨flaw true r, List.forall_mem_singleton.2 (top r)⟩⟩)) s).trans ?_⟩
  · obtain ⟨f, surjective, comm, near⟩ := carry L' g t onto
    have γ0 := pos.trans_le large; have more : η ≤ 144 * γ := by linarith only [large, γ0]
    exact (dense r).isWorthy whole f surjective comm ((kept (keeps_slot (keeps e).1)).keeps.sub_mono bed.holds (kept (keeps_slot all)).keeps fun _ => Submodule.comap_mono le_top)
      (pos.trans_le more) (fun t m => ⟨(flaw e r t m).trans more, (top r t m).trans more⟩)
      (fun t => (congrArg (Γ.Nears _ _ · _) (ℓ.row_eq ((δ.base N.splits).sum cv) (Prime.many bed.round t) bed.holds (Prime.Strong.Chart.IsFull.sum full cv) (Z := slotPart u j₀ ⊤)
        (σ := Unit) (m := 0)
        (fun _ _ => zero_mem _) fun _ => iff_of_true trivial ((congrArg (Matrix.mulVec · _) (Matrix.map_zero _ Φ.map_zero)).trans (Matrix.zero_mulVec _)))).mpr
          (nears_top tight bed.holds _ (pos.trans_le more)))
      fun U solves t m => near (δ.base N.splits) full (zeros := zeros e) (eqs e) (Prime.many bed.round t) γ0 (solves t m)
  · have x := kept (keeps_slot (j₀ := j₀) (keeps true).1); have w := kept (keeps_slot (j₀ := j₀) all)
    have sub := x.keeps.sub_mono bed.holds w.keeps fun _ => Submodule.comap_mono le_top
    have near := (dense r).near 1 (X := x.sub bed) (Y := w.sub bed) (X' := w.sub bed) (Y' := w.sub bed) sub le_rfl sub le_rfl le_rfl fun t _ => by
      simp only [IsAdmissibleSetting.gap, Coords.IsGood.sub, Coords.Keeps.excess_submodule_row_eq]
      rw [show (slotPart u j₀ (Z true)).row (t • Θ.𝔹.h) = (slotPart u j₀ ⊤).row _ from
        top_unique fun v _ => (eqs true (a := t • Θ.𝔹.h + u j₀) ((Prime.many bed.round t).add (cv j₀)) (v j₀)).2 (each ..)]
      linarith only
    rwa [(dense r).zero, sub_zero, mul_zero, abs_nonpos_iff] at near
  simp only [abs_mul, abs_neg, abs_of_nonneg l0, ← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_right tiny pos.le]

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
