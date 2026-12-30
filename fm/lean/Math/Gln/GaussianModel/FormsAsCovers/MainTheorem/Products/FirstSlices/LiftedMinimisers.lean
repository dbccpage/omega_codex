import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.SubspaceImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.PowerGrowthSlices

set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Filter Topology Order.Ideal Products.Lat Products.Lat.Stage

variable {P ι : Type} [Divisors P] {d m C k q : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E E₁ E' : Stage F} {K : Rounding F.first}
  {Δ : Deform F} {g t e s : Point} {ν : Bool → ι → PolyFun (Deg H) →ₗ[ℝ] ℝ} {u τ ω γ : ℝ} {κ : Type} {c : Lat.Copy E E'} {I J : (K.on E).Part} {I' J' : (K.on E').Part}

theorem Copies.sup (h : Copies c g I I') (k : Copies c g J J') : Copies c g (I ⊔ J) (I' ⊔ J') := ⟨h.1.sup k.1, h.2.sup k.2, h.3.sup k.3,
  .sup_le (h.4.mono le_rfl (sup_le_sup_right ((c.corner.pow K.toMult).gc.monotone_l le_sup_left) _))
    (k.4.mono le_rfl (sup_le_sup_right ((c.corner.pow K.toMult).gc.monotone_l le_sup_right) _))⟩

theorem copies_bot (p : (K.family E).Has g) : Copies c g (K.family E).bot (K.family E').bot := ⟨.bot p, .bot p, tracks_bot p, .of_le le_sup_right⟩

theorem Copies.gap (h : Copies c g I I') (k : Copies c g J J') : gap g I' J' = gap g I J :=
  congr($(h.exc k.3 (k.2.bot_le (fine ..))) + $(k.exc h.3 (h.2.bot_le (fine ..))))

theorem Copies.agree_of (h : Copies c g I I') (k : Copies c g J J') (a : Agree g I J) : Agree g I' J' := ⟨h.sits_of k a.1, k.sits_of h a.2⟩

def swept [Fintype κ] (c : Lat.Copy E E') (z : κ → E.Scalar e) (I' : (K.on E').Part) : (K.on E').Part :=
  (univ.sup fun i => ((c.endo (z i).endo).pow K.toMult).map I') ⊔ (K.family E').bot

theorem Copies.sweep [Fintype κ] (h : Copies c g I I') (z : κ → (K.on E).Scalar e) (x : e .slow = 0) : Copies c (g + e) (sweep z I ⊔ (K.family E).bot) (swept c z I') := by
  unfold First.sweep swept
  induction (univ : Finset κ) using Finset.cons_induction with
  | empty => rw [sup_empty, sup_empty, bot_sup_eq, bot_sup_eq]; exact copies_bot (h.1.has.add e)
  | cons i _ _ ih =>
    have := (copies_map h.1 h.2 h.3 (f := Scalar.endo (E := E) (z i)) rfl x).sup ih
    rw [← sup_sup_distrib_right, ← sup_sup_distrib_right] at this; rw [sup_cons, sup_cons]; exact this

variable (c) in
def Follows (g : Point) (N : (K.on E).Part) (R : (K.on E').Part) : Prop := ∀ t, ∃ I I', Copies c (g + t) I I' ∧ Agree (g + t) N I ∧ Agree (g + t) R I'

theorem Follows.add (h : Follows c g I I') (e) : Follows c (g + e) I I' := fun t => (add_assoc g e t).symm ▸ h (e + t)

theorem Follows.first (h : Follows c g I I') : ∃ J J', Copies c g J J' ∧ Agree g I J ∧ Agree g I' J' := add_zero g ▸ h 0

theorem Follows.gen (h : Follows c g I I') (mod : IsModule (K.family E) g I) (x : e .slow = 0) (y : e .round = 0) (z : e .rest = 0) :
    Agree (g + e) I' ((K.family E').span e I') := by
  obtain ⟨J, J', j, a, a'⟩ := h.first
  obtain ⟨_, _, l, b, b'⟩ := h e
  obtain ⟨_, n⟩ := exists_copies c (j.1.span (fine ..) x)
  exact b'.trans ((l.agree_of n (b.symm.trans ((mod.span (fine ..) e).trans ((a.span e).sup (.refl _))))).trans (n.agree.symm.trans
    ((Agree.of_gap ((copy K c).span x y z j.1)).trans (((j.agree.trans a'.symm).span e).sup (.refl _)))))

theorem price_discrepancy_congr {W : Stage F} {𝒟 : Family W} {I J I' J' : W.Part} (a : Agree g I I') (b : Agree g J J') : price 𝒟 g I J = price 𝒟 g I' J' :=
  congr($(a.exc b) + $(((b.span _).sup (.refl 𝒟.bot)).exc ((a.span (Dir.one.by 1)).sup (.refl 𝒟.bot))))

theorem IsSlice.price {W : Stage F} {𝒟 : Family W} {e B b₀ b₁ b ξ} {Z : ∀ b, Fin q → W.Scalar ((b - b₀) • ray)} {T I N} (h : IsSlice e 𝒟 g B b₀ Z b₁ T I N ξ)
    (fine : 𝒟.IsFine) (i : b ∈ B) (l : b₀ ≤ b) : Stage.gap (g + b • ray) (principal N) (sweep (Z b) I ⊔ 𝒟.bot) ≤ ξ * b ^ e ∧
      price 𝒟 (g + b • ray) (sweep (Z b) I ⊔ 𝒟.bot) (principal N) ≤ 2 * (ξ * b ^ e) := by
  have x := h.near 0 (by simp) b i
  have y := h.near 1 (by simp) b i
  rw [Dir.by, Pi.single_zero, add_zero, Family.span, span_zero] at x; rw [add_right_comm] at y
  refine ⟨x, ?_⟩
  have mod : IsModule 𝒟 (g + b • ray) (principal N) := add_ray g l ▸ h.isModule.add fine _
  rw [First.price, span_sup_bot, ← (mod.span fine _).exc (.refl _), two_mul]
  exact add_le_add ((le_add_of_nonneg_left (excess_nonneg₃ ..)).trans x) ((le_add_of_nonneg_right (excess_nonneg₃ ..)).trans y)

theorem sits_comap {I J : E.Part} (z : E.Scalar e) (h : Sits (g + e) I J) : Sits g I (z.endo.comap J) := (h.comap z).mono (z.endo.gc.le_u (z.map_le I)) le_rfl

theorem sits_kernel {I J : E.Part} (z : κ → E.Scalar e) (S : Finset κ) (h : Sits (g + e) I J) : Sits g (S.inf fun i => (z i).endo.comap I) (S.inf fun i => (z i).endo.comap J) :=
  (excess_finsetInf_le_sum₂ ..).trans (sum_nonpos fun i n => (h.comap (z i)).mono (Finset.inf_le (f := fun i => (z i).endo.comap I) n) le_rfl)

theorem agree_sweep [Fintype κ] {N J B : E.Part} {z : κ → E.Scalar e} (h : Agree g N J) (gen : Sits (g + e) N (sweep z N)) (l : Sits (g + e) B N) :
    Agree (g + e) N (sweep z J ⊔ B) :=
  have same : Agree (g + e) (sweep z N) (sweep z J) := .sups _ fun _ => ⟨h.1.map _, h.2.map _⟩
  ⟨(gen.trans same.1).mono le_rfl le_sup_left, (same.2.mono le_rfl ((sweep_le z N).trans (span_le e N))).sup_le l⟩

theorem Early.exists_sweep {N : E.Sub} (h : Early g N) (l : g + d • e ≤ t) : ∃ z : Fin (d + 1) → E.Scalar e, Sits (t + e) (principal N) (sweep z (principal N)) := by
  choose z div using fun n => exists_divides (E.Y n) (F.convex_deg e n)
  let y (i) : E.Scalar e := ⟨(z · i), (div · |>.1 i)⟩
  refine ⟨y, ?_⟩
  rw [sweep_principal]
  refine sits_of_rows fun n => ?_
  obtain ⟨r, rfl⟩ := exists_add_of_le l
  rw [sups_apply, sup_univ_eq_iSup]
  refine le_trans ?_ (iSup_mono fun i => (Scalar.push_apply (y i) N (F.deg_add ..).symm).ge)
  induction h with
  | sup _ _ a b => exact sup_le (a.trans (iSup_mono fun _ => Submodule.map_mono le_sup_left)) (b.trans (iSup_mono fun _ => Submodule.map_mono le_sup_right))
  | @gen g₀ δ x N eq _ _ mem gen =>
    have := (div n).gen (V := (N n).1 (x • F.deg g₀ n)) (u := d • F.deg e n) (c := F.deg (g + d • e + r) n)
      (by convert convex_add (F := F) (δ + r) n (D := (1 - x) • F.deg g₀ n) (Divisors.smul_mem (sub_nonneg.2 mem.2.le) (F.convex_deg ..)) using 2
          simp only [← eq, F.deg_add, deg_nsmul]; module) (F.deg_add ..).symm
    rwa [gen n] at this

variable (Δ) in
def AgreesWithFirmAt (g : Point) (u : ℝ) (N : (K.on E).Part) (τ : ℝ) : Prop := ∃ I, Agree g N I ∧ IsLowInEveryCopy K Δ g u I τ

variable (Δ) in
def StaysAt (g : Point) (u : ℝ) (T N : (K.on E).Part) (γ : ℝ) : Prop := ∃ I, Agree g N I ∧ Stays K Δ g u T I γ

theorem IsLowInEveryCopy.isDef (h : IsLowInEveryCopy K Δ g u I τ) : (K.family E).Def g I := let ⟨_, c, p, _⟩ := E.exists_prepared; let ⟨_, a, _⟩ := h c p; a.1

variable [fits : ∀ E, Δ.Fits (K.family E)]

theorem IsLowInEveryCopy.swept (h : IsLowInEveryCopy K Δ g u I' τ) (z : Fin q → E.Scalar e) (x : e .slow = 0) : IsLowInEveryCopy K Δ (g + e) u (swept c z I') (q * τ) := by
  simpa only [card_fin] using! IsLowInEveryCopy.finsetSup (h.isDef.has.add e) (fun i => h.map (c.endo (z i).endo) x) univ

theorem Follows.agreesWithFirmAt_of_follows {N R} (h : Follows c g N R) (a : Copies c g I I') (low : IsLowInEveryCopy K Δ g u I' τ) (m : u ∈ Set.Icc 0 (steep d)) :
    AgreesWithFirmAt Δ g u R (τ + steep d * price (K.family E) g I N) :=
  let ⟨_, _, b, x, y⟩ := h.first
  ⟨_, y, price_discrepancy_congr (.refl I) x ▸ a.price b ▸ low.near b.2 m⟩

theorem Follows.sweep {N R} (h : Follows c g N R) (low : AgreesWithFirmAt Δ g u R τ) (m : u ∈ Set.Icc 0 (steep d)) {z : Fin q → (K.on E).Scalar e} (x : e .slow = 0)
    (gen : Sits (g + e) N (sweep z N)) : AgreesWithFirmAt Δ (g + e) u R (q * τ) := by
  obtain ⟨_, v, low⟩ := low
  obtain ⟨J, _, b, y, y'⟩ := h.first
  obtain ⟨_, _, l, w, -⟩ := h e
  have same := agree_sweep y gen (w.2.mono (l.1.bot_le (fine K E)) le_rfl)
  have := (h.add e).agreesWithFirmAt_of_follows (b.sweep z x) ((low.near b.2 m).swept (c := c) z x) m
  rwa [price_discrepancy_eq_zero (v.2.trans y'.1) (y'.2.trans v.1), price_discrepancy_eq_zero same.2 same.1, mul_zero, add_zero, add_zero] at this

theorem StaysAt.embed {π} (h : StaysAt Δ (g + e) u (crown K π) I γ) (low : AgreesWithFirmAt Δ g u I τ) (l : Sits g I (crown K π)) (x : e .slow = 0) (m : u ∈ Set.Icc 0 (steep d))
    (z : Fin q → (K.on E).Scalar e) : StaysAt Δ g u (crown K π) I (q * γ + steep d * exc g (crown K π ⊓ univ.inf fun i => (z i).endo.comap I) I + τ) := by
  obtain ⟨J, a, h⟩ := h
  obtain ⟨N, b, low⟩ := low
  choose f eq using fun i => (fine K E).scalar (z i)
  have := h.embed low (def_crown π low.isDef.has) (b.2.trans l) x m (f := f)
  simp only [eq] at this
  refine ⟨N, b, (this (fun i => sits_comap _ (.of_le le_rfl)) (fun i => b.2.trans (sits_comap _ a.1)) univ).mono ?_⟩
  rw [card_fin]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (((Sits.of_le le_rfl).inf (sits_kernel z univ a.2)).excess_le_excess₂ b.1) (steep_pos d).le)) le_rfl

namespace Lift

omit fits in
variable (K) in
theorem sits_image (L : Lift s m C ν E₁ E') (σ) {r : Fin m → Point} (row : ∀ i, r i + i.1 • s = t) {U V} (h : ∀ i, Sits (r i + m • s) (U i) (V i)) :
    Sits t (L.image K σ U) (L.image K σ V) := (L.excess_image_le_sum K σ row ..).trans (sum_nonpos fun i _ => h i)

omit fits in
variable (K) in
theorem agree_image (L : Lift s m C ν E₁ E') (σ) {r : Fin m → Point} (row : ∀ i, r i + i.1 • s = t) {U V} (h : ∀ i, Agree (r i + m • s) (U i) (V i)) :
    Agree t (L.image K σ U) (L.image K σ V) := ⟨L.sits_image K σ row (h · |>.1), L.sits_image K σ row (h · |>.2)⟩

variable (L : Lift s m C ν E₁ E') {r : Fin m → Point} {π : ∀ n, Shifted (E₁.M n) 0} (row : ∀ i, r i + i.1 • s = t + m • s) (lin : IsLinear K Δ) (z : s .slow = 0)
  (has : ∀ i, (K.family E').Has (r i)) (p : (K.family E').Has (t + m • s)) {U V : Fin m → (K.on E').Part} {R : (K.on E').Sub}
include row lin z has

theorem price_discrepancy_image_le_sum (σ) (h : ∀ i, ∀ I ∈ [U i, V i], (K.family E').bot ≤ I ∧ Sits (r i + m • s) I (crown K (corner L.copy))) :
    price (K.family E') (t + m • s) (L.image K σ U) (L.image K σ V) ≤ ∑ i, price (K.family E') (r i + m • s) (U i) (V i) := by
  simp only [List.forall_mem_cons] at h
  unfold price
  rw [sum_add_distrib, (L.span_image σ row lin z has (h · |>.2.1.1) (h · |>.2.1.2) _).exc (L.span_image σ row lin z has (h · |>.1.1) (h · |>.1.2) _)]
  exact add_le_add (L.excess_image_le_sum K σ row ..) ((L.excess_image_le_sum K σ (g := (r · + Dir.one.by 1)) (fun i => by rw [add_right_comm, row]) ..).trans_eq
    (sum_congr rfl fun i _ => by rw [add_right_comm]))

theorem image_crown (σ) : Agree (t + m • s) (L.image K σ fun _ => crown K fun n => L.copy.hom (π n)) (crown K fun n => L.hom σ (π n)) :=
  (L.image_sub σ row lin z has fun _ => sits_corner ..).trans ((L.sub_part K σ π t).sup (.refl _))

theorem image_bot (σ) : Sits (t + m • s) (L.image K σ fun _ => (K.family E').bot) (K.family E').bot :=
  .sup_le ((excess_finsetSup_le_sum₂ ..).trans (sum_nonpos fun i _ => row i ▸ Sits.sup_le (Sits.mono ((excess_map_le₂ rfl ..).trans
    ((L.excess_map_up_eq lin z (has i) inf_le_left le_sup_right le_rfl).trans (Sits.of_le (le_sup_of_le_right ((sharp K L.up).gc.l_le inf_le_right))))) le_rfl
      ((fine K E').map_bot (op K ⟨_, F.near_deg _, L.cover σ i⟩))) (.of_le le_rfl))) (.of_le le_rfl)

include p

theorem firmAt (σ) (l : ∀ i, Sits (r i + m • s) (principal R) (principal (part K (corner L.copy)))) (h : ∀ i, AgreesWithFirmAt Δ (r i + m • s) u (principal R ⊔ (K.family E').bot) τ) :
    AgreesWithFirmAt Δ (t + m • s) u (principal (L.sub K σ R) ⊔ (K.family E').bot) (m * τ) := by
  choose U a low using h
  exact ⟨_, (L.image_sub σ row lin z has l).symm.trans (L.agree_image K σ row a), L.firm_image_of_sits σ row lin z has p low fun i => (a i).2.trans ((l i).sup (.of_le le_rfl))⟩

theorem stays (proj : IsProj π) (total : k * ω = steep d - (steep d)⁻¹) {U : ℕ → Fin m → (K.on E').Part} (zero : ∀ i, Sits (r i + m • s) (U 0 i) (K.family E').bot)
    (mono : ∀ ⦃j l⦄, j ≤ l → l < k → ∀ i, Sits (r i + m • s) (U j i) (U l i))
    (h : ∀ j < k, ∀ i, Sits (r i + m • s) (U j i) (crown K fun n => L.copy.hom (π n)) ∧ IsLowInEveryCopy K Δ (r i + m • s) ((steep d)⁻¹ + j * ω) (U j i) τ)
    (small : ω * ∑ j ∈ range k, ∑ σ, exc (t + m • s) (crown K fun n => L.hom σ (π n)) (L.image K σ (U j)) + 2 * ((k + 1) * (m * τ)) ≤
      γ + ∑ σ, whole Δ (K.family E') (t + m • s) (steep d)⁻¹ (crown K fun n => L.hom σ (π n))) (σ) {j} (l : j < k) :
    Stays K Δ (t + m • s) ((steep d)⁻¹ + j * ω) (crown K fun n => L.hom σ (π n)) (L.image K σ (U j)) γ := by
  have each σ := Stays.of_stable_chain (V := fun j => L.image K σ (U j)) lin p (L.isProj_hom proj σ) total ((L.sits_image K σ row zero).trans (L.image_bot row lin z has σ))
    (fun _ _ a b => L.sits_image K σ row (mono a b)) fun j l => ⟨(L.sits_image K σ row (h j l · |>.1)).trans (L.image_crown row lin z has σ).1,
      L.firm_image_of_sits σ row lin z has p (h j l · |>.2) fun i => (h j l i).1.trans ((sits_corner ..).sup (.of_le le_rfl))⟩
  refine ((each σ).2 j l).mono ((single_le_sum (fun σ _ => (each σ).1) (mem_univ σ)).trans ?_)
  simp only [Fintype.sum_bool, sum_add_distrib, slack, whole] at small ⊢; linarith

end Lift

end FormsAsCovers.Summit.Products.First
