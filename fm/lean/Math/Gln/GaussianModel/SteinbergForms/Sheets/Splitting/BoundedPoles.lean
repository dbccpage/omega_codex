import Gln.GaussianModel.SteinbergForms.Sheets.Splitting.DiagonalArgument
import Gln.GaussianModel.SteinbergForms.Sheets.Splitting.Frames

noncomputable section

namespace SteinbergForms.Sheets.Split
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree Lin.Sub
open GaussianFoundations.Fibres (corank)
open Maass.Legs (CoverPoint)

variable {L Ω : Lin} [World L] [Tensor Ω] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z} {ι : Type} [Finite ι] {S : Set Site}
  {w : ℕ} {K₀ : L.Sub (Fin w)} {X C : L.Sub Unit} {θ η δ : ℝ}

namespace Wide
variable {A D : L.Sub Unit} (W : Wide N S K₀ X C A D η) {U V : Ω.Sub Unit}

theorem mem₀ (W : Wide N S K₀ X C A D η) : N.field K₀ := W.comap ▸ Class.comap _ W.mem

theorem on₀ (W : Wide N S K₀ X C A D η) : On S K₀ := W.comap ▸ Class.comap _ W.on

theorem lie (x : PartialFieldEmb N.field Ω) (mX : N.field X) (mD : N.field D) (o : On Sᶜ V) (l : x X ⊔ x D ⊔ U ≤ V) :
    exc ((x (W.Γ₀ ⊔ W.Γ) ⊔ U.pow _).comap (.widen W.le)) (x K₀ ⊔ V.pow _) ≤ 2 * η := by
  have one {G B} (n : Neutral G) (m : N.field B) (l : x B ≤ V) : exc (x G) (x W.K ⊔ V.pow _) ≤ exc G (W.K ⊔ B.pow _) := by
    have := W.mem
    rw [← x.exc_apply_apply (N.act.constants_le n) (by in_class), x.map_sup W.mem (by in_class), x.map_pow m]; gcongr
  simp only [sup_le_iff] at l
  rw [show x K₀ = (x W.K).comap (.widen W.le) by rw [← x.map_comap _ W.mem, W.comap],
    ← comap_sup_pow (show Indep (x W.K) V from On.indep_compl (x.toPPoint.on W.mem W.on) o)]
  grw [excess_comap_le₄, x.map_sup (N.act.constants_le W.neutral₀) (N.act.constants_le W.neutral), excess_sup_le₂, excess_sup_le₂, one W.neutral₀ mX l.1.1,
    one W.neutral mD l.1.2, W.values₀, W.values, excess_eq_zero₂.2 (le_sup_of_le_right (by grw [l.2]))]
  linarith

theorem fill [Complete Ω] (x : CoverPoint N Ω) (mX : N.field X) (oX : On Sᶜ X) (oA : On Sᶜ (x A)) (o : On Sᶜ V) (l : x X ⊔ x C ≤ V) (n : Neutral C) :
    corank K₀ * exc (x A) V - 2 * η ≤ exc ((x (W.Γ₀ ⊔ W.Γ) ⊔ (x C).pow _).comap (.widen W.le)) (x K₀ ⊔ V.pow _) := by
  have n₀ := W.neutral₀; have mK := W.mem
  have sup {ι : Type} [Finite ι] {X Y : L.Sub ι} (a : Neutral X) (b : Neutral Y) : x (X ⊔ Y) = x X ⊔ x Y := x.const.map_sup a b
  have top := congr(x $W.top)
  rw [sup (by in_class) (by in_class), sup n₀ (by in_class), x.map_pow (x.le n), x.map_map _ (Class.top _)] at top
  simp only [GaussianFoundations.PPoint.map_top] at top
  have v := (x.exc_point_le₂ (x.le n₀) (by in_class)).trans W.values₀
  rw [show x (_ ⊔ _) = x _ ⊔ (x _).pow _ from x.toPPoint.map_sup_pow mK mX (On.indep_compl W.on oX)] at v
  have all := excess_pow_sup_pow_eq_corank_mul (x.on mK W.on) oA o
  rw [corank, x.rk_eq mK, ← corank, W.corank_eq] at all
  have f := W.fills x
  have le : (x K₀ ⊔ V.pow _).map (.widen W.le) ≤ x W.K ⊔ V.pow _ := by
    rw [map_le_iff, comap_sup_pow (On.indep_compl (x.on mK W.on) o)]
    exact sup_le_sup_right (x.le_comap W.mem₀ mK W.comap.ge) _
  rw [← all, sup n₀ W.neutral]
  refine le_trans ?_ ((excess_mono₃ le_rfl le).trans (excess_map_le₃ ..))
  have c : (x C).pow (Fin W.k) ≤ x W.K ⊔ V.pow _ := le_sup_of_le_right (by grw [le_sup_right.trans l])
  replace v : exc (x W.Γ₀) (x W.K ⊔ V.pow _) ≤ η := (excess_mono₃ le_rfl (by grw [le_sup_left.trans l])).trans v
  have k : x W.K ≤ x W.K ⊔ V.pow _ := le_sup_left
  rw [map_comap_eq]
  generalize x W.K ⊔ V.pow _ = U, Lin.Sub.map (.widen W.le) (⊤ : Ω.Sub _) = T at *
  have g : x W.Γ ≤ x W.Γ₀ ⊔ (x C).pow _ ⊔ T ⊓ (x W.Γ₀ ⊔ x W.Γ ⊔ (x C).pow _) := by rw [← sup_inf_assoc_of_le _ (by order), top]; order
  replace g := excess_mono₃ g (le_refl U)
  grw [excess_sup_le₂, excess_sup_le₂ (x W.Γ₀), v, excess_eq_zero₂.2 c] at g
  grw [excess_triangle₄ _ (x W.Γ ⊔ x W.K), f, excess_sup_le₂, excess_eq_zero₂.2 k]
  linarith

end Wide

variable [ValuedField Ω]

theorem red_sup_pow {U : Ω.Sub ι} {V : Ω.Sub Unit} (i : Indep U V) : red (U ⊔ V.pow ι) = red U ⊔ (red V).pow ι :=
  ((red (K := Ω)).toPPoint ⊤).map_sup_pow trivial trivial i

theorem excMod_sup_pow {U : Ω.Sub ι} {V : Ω.Sub Unit} (i : Indep U V) (V' : Ω.Sub Unit) (p : 0 < θ) :
    excMod θ (U ⊔ V.pow ι) (U ⊔ V'.pow ι) ≤ Nat.card ι * excMod θ V V' := by
  rw [excMod_eq_excess _ _, excMod_eq_excess _ _, ← fibMod_lat, lat_sup (by rw [red_sup_pow i, Lax.map_pow]), fibMod_sup (lat_le_ball _), fibMod_lat, fibMod_lat]
  grw [excess_sup_le₂, excess_eq_zero₂.2 ((redMod θ).mono le_sup_left), excess_mono₃ le_rfl ((redMod θ).mono (le_sup_right (a := U)))]
  simp

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝒦 : Ultrafilter ℕ} {e : Maass.PPoint Θ.cover.field K}

omit [AdicField σ K] in
theorem exists_norm_le {d : Bop K} (h : ‖d‖ < 1) : ∃ t : ℝ, ‖d‖ ≤ (ℓ : ℝ) ^ (-t) ∧ 0 < t :=
  ((((Real.continuous_const_rpow (one_pos.trans Bop.one_lt).ne').comp continuous_neg).tendsto' 0 1 (by simp)).eventually_const_le h
    |>.filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists

theorem fib_le_range {P : Power K 𝒦} (F : Fibre P) {c d : Bop K} (le) (lt : ‖d‖ < 1) (b : Form K) :
    (P.V.isScalingEmbedding₂ one_pos).res (fib c.lattice) ≤ red (Bop.val (F.value (.const c le + .const d lt.le * b))).range := by
  have h := P.V.isScalingEmbedding₂ one_pos
  have lat {c : Bop K} (l) : h.mod c.lattice = (F.value (.const c l)).lattice := by rw [Bop.lattice, mod_act, h.mod_ball_zero, Bop.lattice, value_const]
  obtain ⟨t, small, p⟩ := exists_norm_le lt
  have k : (F.value (.const _ lt.le * b)).lattice ≤ ball t := by
    grw [map_mul, Bop.lattice_mul_le _ (norm_value ..), ← lat, h.mod_le_iff.2 (show d.lattice ≤ _ from Bop.norm_le_iff.1 small)]; simp
  rw [← h.fib_mod, lat le, ← fib_sub, ← fib_sup_of_le (sub _) k p]
  refine (fib (K := P.V.K)).mono ?_
  conv_lhs => rw [← add_neg_cancel_right (Form.const c le) (.const _ lt.le * b)]
  grw [map_add, map_neg, Bop.lattice_add_le, Bop.lattice_neg]
  exact sup_le_sup_right (span_le_iff.1 (Bop.span_lattice _).le) _

variable (e) in
structure Divisor where
  (X C : L.Sub Unit)
  mem : Θ.field X
  bundleDivisor : Bdl X
  neutral : Neutral C
  top : X ⊔ C = ⊤
  (c d : Bop K)
  le : ‖c‖ ≤ 1
  lt : ‖d‖ < 1
  b : Form K
  red_le : red (e C) ≤ fib c.lattice

namespace Divisor
variable (Δ : Divisor e) {P : Power K 𝒦} (F : Fibre P)

def form : Form K := .const _ Δ.le + .const _ Δ.lt.le * Δ.b

def range : P.V.K.Sub Unit := (Bop.val (F.value Δ.form)).range

theorem red_le_range : red (P.diag (e Δ.C)) ≤ red (Δ.range F) :=
  have h := P.V.isScalingEmbedding₂ one_pos
  (h.res_red _).ge.trans ((h.res.mono Δ.red_le).trans (fib_le_range F _ Δ.lt _))

theorem exists_forms (flat : Flat Θ.cover e) {A D : ℕ → L.Sub Unit} (W : ∀ n, Wide N S K₀ Δ.X Δ.C (A n) (D n) η) (oX : On Sᶜ Δ.X)
    (mA : ∀ n, N.field (A n) ∧ On Sᶜ (A n)) (mD : ∀ n, N.field (D n) ∧ On Sᶜ (D n)) (pos : 0 < η) (nn : 0 ≤ δ) :
    ∃ a : ℕ → Matrix (Fin w) (Fin w) (Form K), ∀ {P : Power K 𝒦} (F : Fibre P) {Ω : Lin} [Tensor Ω] [ValuedField Ω] {j : SitedFieldEmbedding P.V.K Ω} {x : PartialFieldEmb N.field Ω} {K' V Y},
      IsScalingEmbedding j 1 → (∀ {ι : Type} [Finite ι] {C : L.Sub ι}, Neutral C → x C = j (P.diag (e C))) → j K' = x K₀ → On Sᶜ V → On Sᶜ Y →
      x Δ.X ⊔ j (Δ.range F) ≤ j V → j V ≤ Y → On Sᶜ (Δ.range F) →
      (∀ θ > 0, Tendsto (fun n => excMod θ (x Δ.X ⊔ x (D n) ⊔ j (Δ.range F)) Y) atTop (𝓝 0)) → (∀ n, rk Y - rk V - δ ≤ exc (red (x (A n))) (red (j V))) →
      ∀ᶠ n in slowly 𝒦, dist (j ((eval F (diagonal a n)).range ⊔ (K' ⊔ V.pow _))) (x K₀ ⊔ Y.pow _) ≤ 9 * (3 * η + δ * corank K₀) := by
  have mX := N.le Δ.mem
  have nC := Δ.neutral
  have nG (n) : Neutral ((W n).Γ₀ ⊔ (W n).Γ) := Class.sup _ (W n).neutral₀ (W n).neutral
  choose a h using fun n => exists_remainder (𝒦 := 𝒦) (G := e ((W n).Γ₀ ⊔ (W n).Γ)) (f := .widen (W n).le) Δ.le Δ.lt Δ.b <| top_unique <| by
    have n₀ := (W n).neutral₀
    have := congr(flat.reduce.const $((W n).top))
    simp (disch := in_class) only [PHom.map_sup, PHom.map_pow, PHom.map_map, PHom.map_top] at this
    refine this.ge.trans (sup_le_sup_right (sup_le_sup (flat.reduce.const.mono n₀ (nG n) le_sup_left) ?_) _)
    exact pow_mono Δ.red_le
  refine ⟨a, fun {P} F Ω _ _ j x K' V Y sc const eK oV oY lV lY oR conv fill => ?_⟩
  have dg := P.V.isScalingEmbedding₂ one_pos
  have oK : On S (x K₀) := x.toPPoint.on (W 0).mem₀ (W 0).on₀
  have μ := Fibres.corank_nonneg K₀
  refine eventually_near F a sc (by grw [Hom.map_sup, Lax.map_pow, eK, lY]) (fun θ p => ?_) fun n => ?_
  · filter_upwards [((conv θ p).const_mul (Nat.card (Fin w) : ℝ)).eventually_le_const (by simpa using pos)] with n small
    have o : On Sᶜ (x Δ.X ⊔ x (D n) ⊔ j (Δ.range F)) := Class.sup _ (Class.sup _ (x.toPPoint.on mX oX) (x.toPPoint.on (mD n).1 (mD n).2)) (j.on oR)
    have one := (W n).lie x mX (mD n).1 o le_rfl
    rw [const (nG n), ← Lax.map_pow, ← Hom.map_sup, ← Hom.map_comap] at one
    grw [excMod_triangle _ (x K₀ ⊔ (x Δ.X ⊔ x (D n) ⊔ j (Δ.range F)).pow _) _, excMod_sup_pow (On.indep_compl oK o) _ p, small, reducedExcess_le_excess _ _,
      excess_mono₃ (j.mono (h n P F).1) le_rfl]
    linarith [mul_nonneg nn μ, show exc (j ((_ ⊔ (Bop.val (F.value (.const _ Δ.le + .const _ Δ.lt.le * Δ.b))).range.pow _).comap _)) _ ≤ _ from one]
  have fl : Flat N x.toPPoint := fun _ _ _ _ f C n => by simpa only [PartialFieldEmb.toPPoint_apply, const n, sc.rk_map_red, dg.rk_map_red] using flat f n
  have on {B : Ω.Sub Unit} (o : On Sᶜ B) : On Sᶜ (red B) := ((red (K := Ω)).toPPoint ⊤).on trivial o
  have := (W n).fill fl.reduce mX oX (fl.reduce.on (mA n).1 (mA n).2) (on (j.on oV)) (sup_le ((red (K := Ω)).mono (le_sup_left.trans lV)) (by
    refine le_trans ?_ ((red (K := Ω)).mono (le_sup_right.trans lV))
    simpa only [Flat.reduce_apply, PartialFieldEmb.toPPoint_apply, const nC, sc.res_red] using sc.res.mono (Δ.red_le_range F))) nC
  simp only [Flat.reduce_apply, PartialFieldEmb.toPPoint_apply] at this
  rw [← red_sup_pow (On.indep_compl oK (j.on oV)), const nC, const (nG n)] at this
  rw [← sc.res.excess_hom_eq, sc.res_red, ← j.rk_eq (K' ⊔ _), Hom.map_sup, Lax.map_pow, eK, rk_sup_pow (On.indep_compl oK oY), rk_sup_pow (On.indep_compl oK (j.on oV)),
    j.rk_eq, x.rk_eq (W 0).mem₀]
  refine le_trans ?_ (this.trans (excess_mono₃ (le_trans ?_ (sc.res.mono (h n P F).2)) le_rfl))
  · have := mul_le_mul_of_nonneg_left (fill n) μ
    rw [corank] at this ⊢; linarith
  · simp only [← sc.res_red, ← dg.res_red, Hom.map_comap, Hom.map_sup, Lax.map_pow]
    grw [sc.res.mono (dg.res.mono Δ.red_le)]

end Divisor

end SteinbergForms.Sheets.Split
