import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Conversion.RowSegments
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Conversion.LengthsAndScalars
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Comparison.SheafQuotients

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Values Set
open Grand.Limit (Divisors IsConvex)
open Summit.Near (EvenSiteBaseChange)
open Weak (ample)
open Transport (fixed ground IsAmple)
open RamanujanBound (GrMod)
open Link (lifts PolarisationComparisonData)
open Covers (Cvx Respects)
open Products.Rough (ex dm HasLengths submoduleKoszulLength twist)
open Robustness.Exact (plan)

variable {P J : Type} [Divisors P] {d L : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} [Fact (X.IsBig H)] {𝕋 : EvenSiteBaseChange Y} {a b k p t o : Deg H} {η m θ x : ℝ}
  {Δ : Set (Deg H)} {M : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {I : Products.GradedSubmodules M} (U : ∀ a, Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a))

structure Bears (p : Deg H) (θ x : ℝ) (a b : Deg H) (f : X.F) : Prop where
  respects_ratio : RespectsRatios p θ (.ofReal x) (ev (ground Y f)) (U a) (U b)
  ratio : ∃ r : ℚ, (r : ℝ) ∈ Ico 0 θ ∧ ∃ e σ q, Covers.IsRatio p r (b - a) e (ground Y f) σ q

section

variable {K : Type} [OpField K] {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}

omit [NeZero d] [Fact (X.IsBig H)]

theorem respects_ratio_twist {δ f U V} : RespectsRatios (M := M.twist t) (a := a) (b := b) p θ δ f U V ↔ RespectsRatios (M := M) (a := a + t) (b := b + t) p θ δ f U V := by
  refine .trans (forall_congr' fun c => ?_) (add_right_surjective t).forall.symm
  simp only [add_sub_add_right_eq_sub]

theorem defect_quot_twist_eq (S : Products.GradedSubmodules M) (𝔸 : RamanujanBound.Axes (Y.all.deg H) d) (e a) :
    submoduleKoszulLength 𝔸.cen k (⊤ : Products.GradedSubmodules (Products.GradedSubmodules.quot (twist S e))) a = submoduleKoszulLength 𝔸.cen k (⊤ : Products.GradedSubmodules (Products.GradedSubmodules.quot S)) (a + e) :=
  Products.Rough.submoduleKoszulLength_twist (M := Products.GradedSubmodules.quot S) (Z := ⊤)

end

namespace Deck

variable (T : Deck (I := I) (Δ := Δ) (p := k) (t := t) L η m) {W : Bool → GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} [∀ j, HasLengths (W j)] (g : ∀ j, M ⟶ W j)

structure IsRow (am : IsAmple (Y.all.rich H) k) (p a : Deg H) : Prop where
  spot (r : ℚ) : (r : ℝ) ∈ Icc 0 (1 / 2) → IsSpot (Δ := Δ) (p := k) (K := L) (a - (r : ℝ) • p)
  flaw (j) : submoduleKoszulLength (Values.axesOf am T.w).cen k (⊤ : Products.GradedSubmodules (W j)) a ≤ η
  onto (j) : ex ⊤ ((I.1 a).map ((g j).app a).hom) ≤ η
  odd (j) : LiesOn (.range TestsBoundedBy.odd) (fwd (T.Z.row a) ((g j).app a).hom.ker)

noncomputable def rel (o a : Deg H) : Submodule 𝕋.base.flat.Cᵐᵒᵖ (((Free.module 𝕋.base T.pos H).twist (o + t)).obj a) :=
  ⨆ _ : ample H (a + o), (borne t T.Z T.ρ (U (a + o))).comap (Free.rows 𝕋.base T.pos ↑(a + (o + t))).subtype

variable {T g U} {am : IsAmple (Y.all.rich H) k}

omit [NeZero d] [∀ j, HasLengths (W j)] in
theorem IsRow.self (h : T.IsRow g am p a) : IsSpot (Δ := Δ) (p := k) (K := L) a := by simpa using h.spot 0 (by simp)

set_option maxHeartbeats 300000 in
theorem respects {f} (h : Bears U p θ x (a + o) (b + o) f) (ra : T.IsRow g am p (a + o)) (rb : IsSpot (Δ := Δ) (p := k) (K := L) (b + o)) (ap : IsAmple (Y.all.rich H) p) (z : 0 ≤ x)
    (half : θ ≤ 1 / 2) (cv : Cvx (k + t) ∧ Cvx (-t)) (low : Cvx (a + o - k - p)) :
    Respects (N := (Free.module 𝕋.base T.pos H).twist (o + t)) p (T.rel U o) θ (x + (d + 3) * θ * (L ^ d * m)) a b f := by
  obtain ⟨r, i, _, _, _, ratio⟩ := h.ratio
  obtain ⟨σ, q, ratio⟩ := widen_ratio ratio
  have under := T.fits (ra.spot r ⟨i.1, i.2.le.trans half⟩)
  have size {a} (s : IsSpot (Δ := Δ) (p := k) (K := L) a) : Cvx (a + t) ∧ T.r * X.vol ↑(a + t) ≤ L ^ d * m := by
    have c : Cvx (a + t) := ((Cvx.of (Weak.isConvex_of_ample s.low)).add cv.1).congr
    have := T.pos
    refine ⟨c, ?_⟩
    grw [Covers.vol_le X c (b := (L : ℝ) • k) ((Cvx.of s.high).add cv.2).congr, Submodule.coe_smul, X.vol_smul (Cvx.of (a := k) am.nef) L.cast_nonneg, mul_left_comm, T.rank]
  have := Link.respects_ratio_lifts h.respects_ratio ap z T.map (T.fits rb).1 under.1 ⟨i.1, by linarith [i.2]⟩ i.2 ratio under.2 (T.fits ra.self).2 (low.add cv.1).congr (size rb).1 ⟨(size ra.self).2, (size rb).2⟩
  have key {a b a' b' : Deg H} {B B' δ f} (x : a = a') (y : b = b') :
      RespectsRatios (M := Free.module 𝕋.base T.pos H) (a := a) (b := b) p θ δ f (.comap (Free.rows 𝕋.base T.pos a).subtype B) (.comap (Free.rows 𝕋.base T.pos b).subtype B') →
      RespectsRatios (M := Free.module 𝕋.base T.pos H) (a := a') (b := b') p θ δ f (.comap (Free.rows 𝕋.base T.pos a').subtype B) (.comap (Free.rows 𝕋.base T.pos b').subtype B') := by
    subst x y; exact id
  refine Link.respects_ratio_iff.1 ?_
  rw [rel, rel, iSup_pos (T.fits ra.self).1, iSup_pos (T.fits rb).1]
  rw [respects_ratio_twist] at this ⊢
  exact key (B := borne t T.Z T.ρ (U (a + o))) (B' := borne t T.Z T.ρ (U (b + o))) (add_assoc a o t) (add_assoc b o t) this

structure IsKernel (T : Deck L k t η m Δ I) (g : ∀ j, M ⟶ W j) (am : IsAmple (Y.all.rich H) k) (p : Deg H) (j : Bool) (S : Products.GradedSubmodules (Free.module 𝕋.base T.pos H)) : Prop where
  near {a : Deg H} : T.IsRow g am p a → letI V := lifts t T.Z T.ρ ((g j).app a).hom.ker; V ≤ S.1 (a + t) ∧ Rk (S.1 (a + t)) V ≤ .ofReal η
  converts {e : Deg H} {N : ℕ} : IsConvex e.1 → (∀ n ∈ Icc 1 (N + margin d), T.IsRow g am p (n • k + e)) → Converts k N (2 * η) ((W j).twist e) (twist S (e + t))

theorem exists_kernel (z : 0 ≤ η) (j) : ∃ S, T.IsKernel g am p j S := (T.converts (g j) am z).imp fun _ h =>
  ⟨fun r => (h.1 (T.fits r.self).1 (r.odd j)).imp_right (·.trans (ENNReal.ofReal_le_ofReal (r.flaw j))), fun c r => h.2 c fun n i => ⟨(r n i).self, (r n i).flaw j, (r n i).onto j⟩⟩

namespace IsKernel

theorem isNearIsoToQuotients_rel {S : Bool → _} (h : ∀ j, T.IsKernel g am p j (S j)) (r : T.IsRow g am p (a + o)) (old : IsNearIsoToQuotients ⊤ (U (a + o)) (fun j => ((g j).app _).hom.ker) (.ofReal η))
    (full : ∀ j, Rk ⊤ (U (a + o) ⊓ I.1 (a + o) ⊔ ((g j).app _).hom.ker) ≤ .ofReal η + .ofReal η) : IsNearIsoToQuotients ⊤ (T.rel U o a) (fun j => (S j).1 (a + (o + t))) (.ofReal (9 * η)) := by
  rw [rel, iSup_pos (T.fits r.self).1]
  suffices ∀ c, a + o + t = c → IsNearIsoToQuotients (V := (Free.module 𝕋.base T.pos H).obj c) ⊤ ((borne t T.Z T.ρ (U (a + o))).comap (Free.rows 𝕋.base T.pos c).subtype) (S · |>.1 c) (.ofReal (9 * η)) from
    this _ (add_assoc a o t)
  rintro _ rfl
  have zero {A B : Submodule 𝕋.base.flat.Cᵐᵒᵖ (Free.rows 𝕋.base T.pos ↑(a + o + t))} (l : A ≤ B) : Rk A B ≤ .ofReal η := (Rk.eq_zero l).trans_le bot_le
  have fits := T.fits r.self
  refine ((Link.ties_top_lifts_of_fits old T.map fits.1 (fun j => (Rk.anti_right (sup_le_sup_right (inf_le_inf_left _ (T.onto fits.1)) _)).trans (full j)) fits.2).near (δ := .ofReal η) ?_ ?_ ?_).mono (by
    rw [ENNReal.ofReal_mul (by simp), ENNReal.ofReal_ofNat]; exact le_of_eq (by ring)) <;> simp only [Transport.Frame.gauge_eq]
  exacts [⟨zero le_rfl, zero le_rfl⟩, ⟨zero inf_le_left, zero le_rfl⟩, fun j => ((h j).near r).imp_left zero]

variable {j : Bool} {S : Products.GradedSubmodules (Free.module 𝕋.base T.pos H)} (h : T.IsKernel g am p j S)
include h

theorem irregularity_twist_quotient_le (eq : b + k = a + o) (cv : Cvx b) (r : ∀ n ∈ Icc 1 (1 + margin d), T.IsRow g am p (n • k + b)) (am' : IsAmple (𝕋.base.flat.all.rich H) k) :
    submoduleKoszulLength am'.axes.cen k (⊤ : Products.GradedSubmodules (Products.GradedSubmodules.quot (twist S (o + t)))) a ≤ conversionConstantCost d * (2 * η) := by
  refine le_of_eq_of_le ?_ ((h.converts cv r).flaw am'.axes rfl 1 (by simp))
  rw [am'.axes_h, defect_quot_twist_eq S _ (o + t), defect_quot_twist_eq S _ (b + t), show 1 • k + (b + t) = a + (o + t) by linear_combination (norm := module) eq]

theorem length (z : 0 ≤ η) (r : T.IsRow g am p (a + o)) : dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((W j).obj (a + o))) - ex ⊤ (S.1 (a + (o + t))) ∈ Icc 0 (3 * η) := by
  rw [← add_assoc a o t]
  obtain ⟨x, y⟩ := length_lifts (V := ((g j).app _).hom.ker) T.map (T.fits r.self).1 (T.fits r.self).2 (T.onto (T.fits r.self).1)
  change _ ≤ Rk _ (.comap _ ⊥) at x; change Rk _ (.comap _ ⊥) ≤ _ at y
  rw [← Rk.map_left ((g j).app _).hom] at x y
  replace y := y.trans (add_le_add le_rfl ((Rk.triangle _ (S.1 (a + o + t)) _).trans (add_le_add (Rk.ofReal_real ..).ge (h.near r).2)))
  have pos := Products.Rough.ex_nonneg ⊤ (S.1 (a + o + t))
  rw [← ENNReal.ofReal_add pos z, ← ENNReal.ofReal_add z (add_nonneg pos z)] at y
  replace y : dm _ ≤ _ := ENNReal.toReal_le_of_le_ofReal (by linarith) y
  exact ⟨sub_nonneg.2 (ENNReal.toReal_mono (Rk.ne_top _ _) ((Rk.anti_right (h.near r).1).trans (x.trans (Rk.mono_left le_top)))),
    by linarith only [y, r.onto j, Products.Rough.ex_triangle ⊤ ((I.1 (a + o)).map ((g j).app _).hom) ⊥]⟩

theorem coker (z : 0 ≤ η) (r : T.IsRow g am p (a + o)) (s : T.IsRow g am p (b + o)) {f} (e : ev f = f) (mem : fixed Y f ∈ Y.all.sec ↑(b - a))
    (old : ex ⊤ ((W j).act (a + o) (b + o) (Y.all.of (b - a) (fixed Y f))).hom.range ≤ η) :
    ex ⊤ (((Free.module 𝕋.base T.pos H).act (a + (o + t)) (b + (o + t)) (𝕋.base.flat.all.of (b - a) (fixed _ f))).hom.range ⊔ S.1 _) ≤ η + η + η := by
  rw [← add_sub_add_right_eq_sub b a o] at mem old ⊢
  rw [← add_assoc a o t, ← add_assoc b o t, ← add_sub_add_right_eq_sub (b + o) (a + o) t]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((Rk.anti_right (sup_le_sup_left (h.near s).1 _)).trans
    ((coker_lifts T.map (T.fits r.self).1 (T.fits s.self).1 (T.fits r.self).2 (T.fits s.self).2 (T.onto (T.fits r.self).1) e mem).trans ?_))
  rw [ENNReal.ofReal_add (by positivity) z, ENNReal.ofReal_add z z]
  refine add_le_add (le_trans (Link.gauge_le Rk ((g j).app (b + o)).hom fun v _ => ?_) ((Rk.triangle ⊤ ..).trans (add_le_add ((Rk.ofReal_real ..).ge.trans (ENNReal.ofReal_le_ofReal old))
    ((Rk.mono_left (Submodule.map_top _).ge).trans ((Rk.map_le ..).trans ((Rk.ofReal_real ..).ge.trans (ENNReal.ofReal_le_ofReal (r.onto j)))))))) le_rfl
  refine ⟨trivial, ?_⟩
  rintro ⟨_, ⟨w, i, rfl⟩, e⟩
  exact Submodule.mem_sup.2 ⟨_, ⟨w, i, rfl⟩, _, LinearMap.sub_mem_ker_iff.2 (congr($((g j).comm _ _ _) w).trans e).symm, add_sub_cancel ..⟩

theorem kills (eq : b + k = a + o) (cv : Cvx b) (r : ∀ n ∈ Icc 1 (1 + margin d), T.IsRow g am p (n • k + b)) {z : Deg H} (pos : 0 ≤ z.1) (small : ample H (1 • k + z))
    (old : (W j).act (a + o) (a + o + z) (Y.all.of z 1) = 0) : ∀ v, (Free.module 𝕋.base T.pos H).act (a + (o + t)) (a + z + (o + t)) (𝕋.base.flat.all.of z 1) v ∈ S.1 _ := by
  have := (h.converts cv r).kills small 1 (by simp) (le_add_of_nonneg_right pos) (show (W j).act (1 • k + b) (1 • k + z + b) (Y.all.of (1 • k + z - 1 • k) 1) = 0 by
    rwa [add_sub_cancel_left, show 1 • k + z + b = a + o + z by linear_combination (norm := module) eq, show 1 • k + b = a + o by linear_combination (norm := module) eq])
  clear h
  generalize Free.module 𝕋.base T.pos H = F at S this ⊢
  change ∀ v, F.act (1 • k + (b + t)) (1 • k + z + (b + t)) _ v ∈ S.1 _ at this
  rwa [add_sub_cancel_left, show 1 • k + z + (b + t) = a + z + (o + t) by
    linear_combination (norm := module) eq, show 1 • k + (b + t) = a + (o + t) by
    linear_combination (norm := module) eq] at this

end IsKernel

end Deck

end FormsAsCovers.Summit.Robustness.Compare
