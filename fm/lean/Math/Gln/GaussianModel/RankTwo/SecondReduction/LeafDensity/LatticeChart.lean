import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Bezout
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Rows.BezoutForProducts
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.JetsAtLongPoints.Main
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.LongPoints.GenericRankBound
import Gln.GaussianModel.RankTwo.Points.Values.Basic

noncomputable section
namespace RankTwoForms.Integers.Dense
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Filter Topology Finset ValuedField
open Lin.Sub (mem_relImage mem_relPreimage)
open Grid (LocalRingAtPrime)

section
variable {K : Lin} (φ : K.Map Unit Unit) (D : K.Sub Unit)

def chartOf : K.Sub (Unit ⊕ Unit) := (φ.comp (.ofMat .snd) - Lin.Map.ofMat .fst : K.Map (Unit ⊕ Unit) Unit).preimage D

@[simp] theorem rel_chartOf {x y} : (chartOf φ D).Rel x y ↔ φ y - x ∈ D := by simp [chartOf, Lin.Sub.Rel]

theorem relImage_chartOf (B) : (chartOf φ D).relImage B = φ.preimage (B ⊔ D) := by ext; simp [Lin.Sub.mem_sup, ← eq_sub_iff_add_eq']

theorem relPreimage_chartOf (B) : (chartOf φ D).relPreimage B = φ.image B ⊔ D := by
  ext x; simp [Lin.Sub.mem_sup, ← eq_sub_iff_add_eq', sub_mem_comm_iff (a := x)]

theorem map_fst_chartOf : (chartOf φ D).map .fst = φ.range ⊔ D := by rw [Lin.Map.range, ← relPreimage_chartOf]; simp [Lin.Sub.relPreimage]

theorem excess_sup_of_le₃ [Ranked K] {C D : K.Sub Unit} (l : D ≤ C) (B) : exc C (B ⊔ D) = exc C B - exc D B := by
  simp only [exc, sup_comm B, ← sup_assoc, sup_of_le_left l]; ring

end

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W}
  {R : S.Realises Y} {f : SitedFieldEmbedding S.const.lin F.K} {α : Type} [Fintype α] {p : α → Equiv.Perm Site} {m : α → Member} (h : (F.sample R f).IsGeneric F.w)
include h

variable (p m) in
theorem hasShare_plain (C : S.const.lin.Sub Unit) : letI γ := exc (S.const.incl C) (univ.sup fun a => perm (p a) (S.member (m a)))
    (F.w fun z => |exc (f C) (plain F Y.toRules p m z) - γ|) = 0 ∧ HasShare (plain F Y.toRules p m) γ (f C) := by
  have a : (F.sample R f).Values F.w (fnOver S f (univ.sup fun a => perm (p a) (S.member (m a)))) (plain F Y.toRules p m) := h.tracks_iff.1 <| by
    unfold plain
    induction (univ : Finset α) using Finset.cons_induction with
    | empty => simpa using Tracks.const (l := F.w.ae) (j := fun _ => f.compPartialFieldEmb S.const.toLin) (B := (F.sample R f).value) (A := S.member) (S.const.bot (ι := Unit))
    | cons a s _ ih => simpa only [sup_cons] using Tracks.sup (Tracks.copy (Tracks.gen (B := (F.sample R f).value) (m a)) (p a)) ih
  have b := (F.sample R f).values_of_const F.w (S.const.incl_mem C)
  rw [show S.const.toLin (S.const.incl C) = C by simp] at b
  have t := h.type.tendsto_excess b a
  simp only [← fnEmb_apply, Emb.excess_hom_eq] at t
  have := bdd_excess_ranked (fun _ => f C) (plain F Y.toRules p m)
  replace t := (tendsto_ae_iff this).1 t
  have bd (θ : ℝ) : Bdd fun z => excMod θ (f C) (plain F Y.toRules p m z) := by
    simpa only [excMod, sup_comm (sub _)] using ((bdd_len_modulo (Θ := θ) (lat_le_ball (f C))).comp (plain F Y.toRules p m)).div_const θ
  refine ⟨t, squeeze_zero' ?_ ?_ (h.tendsto_loss b a)⟩ <;> filter_upwards [eventually_gt_atTop 0] with θ o
  · exact Weight.nonneg _ fun _ => by positivity
  · rw [← add_zero (F.w fun _ => _ - _), ← mul_zero 2, ← t, ← Weight.const_mul, ← Weight.map_add]
    exact Weight.mono _ fun z => by have := reducedExcess_le_excess (X := f C) (Y := plain F Y.toRules p m z) o; grind only [abs, max_def]

theorem lineBezout_piece [Countable F.I] (E : F.Embeds R f) {P : F.Chart} {Λ : Planes.Levels W} (dis : Disjoint P.low.sites Λ.sites)
    (d : Pairwise fun a b => Disjoint (p a '' Y.sites) (p b '' Y.sites)) (o : ∀ a, Disjoint (P.low.sites ∪ Λ.sites) (p a '' Y.sites))
    (mixed : Mixed Λ (plain F Y.toRules p m) (1 / 2 ^ Fintype.card α)) {B} (system : P.System (plain F Y.toRules p m) B)
    {C C' : S.const.lin.Sub Unit} (le : C' ≤ C) (oC : On (P.low.sites ∪ Λ.sites)ᶜ C') {φ : F.K.Map Unit Unit} (basis : φ.act (ball 0) ≋ lat (f C))
    (oφ : On (P.low.sites ∪ Λ.sites)ᶜ φ.graph) {π : ∀ i, LocalRingAtPrime (F.p i)} {e} (ne : e ≠ 0) (prime : ∀ᶠ i in F.𝒰, Associated (π i) (F.p i : ℕ))
    (eq : ∀ᶠ i in F.𝒰, LocalRingAtPrime.toQbar _ (π i) = e * intEmb (F.p i).gen / P.c i) {n : ℕ} (hn : 0 < n) {σ a a' : ℝ} (pos : 0 < σ) (lt : a < a')
    (rank : exc (S.const.incl C) ((univ.sup fun a => perm (p a) (S.member (m a))) ⊔ S.const.incl C') = σ) :
    letI A z := φ.preimage (plain F Y.toRules p m z ⊔ f C')
    RandomBezout P.toPolys dis π A n σ a → LineBezout P.toPolys dis π (longJets P A e n) σ a' := by
  have k := isPlain_plain (F := F) (Y := Y.toRules) d o m
  have range : φ.range = f C := by simpa using basis.1.span_le.antisymm basis.2.span_le
  have top : (chartOf φ (f C')).map .fst = f C := by rw [map_fst_chartOf, range, sup_of_le_left (f.mono le)]
  have bot : (chartOf φ (f C')).relPreimage ⊥ = f C' := by rw [relPreimage_chartOf]; simp
  have oR : On (P.low.sites ∪ Λ.sites)ᶜ (chartOf φ (f C')) := Class.HasMap.preimage (.sub (.comp oφ (.ofMat _)) (.ofMat _)) (f.on oC)
  have off (z) : On (P.low.sites ∪ Λ.sites)ᶜ ((chartOf φ (f C')).relImage (plain F Y.toRules p m z)) := by sites [k.off z]
  have chart : IsChart (chartOf φ (f C')) := by
    have : sub (chartOf φ (f C')) = chartOf (sub.onMap φ) (sub (f C')) := by simp [chartOf]
    constructor
    · rw [this, relImage_chartOf]
      exact (basis.1.submodulePreimage_mono φ).mono (act_le_iff.1 le_rfl) (preact_mono φ (le_sup_of_le_left (lat_le_ball _)))
    · rw [this, relPreimage_chartOf, top]; exact basis.2.trans_le le_sup_left
  have ker := k.1.map (f := (chartOf φ (f C')).relImage) fun _ _ => by grw [dist_relImage]; simp
  obtain ⟨z₁, s₁⟩ := hasShare_plain p m h C
  obtain ⟨z₂, s₂⟩ := hasShare_plain p m h C'
  simp only [← relImage_chartOf]
  refine fun random => lineBezout prime off ker ⟨pos, rank ▸ (excess_le_rk₂ ..).trans (rk_le_one _)⟩ ?_ ?_
    (hasWindows dis ne eq system k.rk_eq (by sites) ker (fun z => On.mono (off z) (by simp)) n) random hn lt <;> rw [← rank, excess_sup_of_le₃ (S.const.incl.mono le)]
  · have (B : F.K.Sub Unit) : 1 - rk (φ.preimage (B ⊔ f C')) = exc (f C) B - exc (f C') B := by
      simp [← excess_sup_of_le₃ (f.mono le), φ.rk_preimage, range]
    have (C : F.K.Sub Unit) := bdd_excess_ranked (fun _ => C) (plain F Y.toRules p m)
    simp only [relImage_chartOf, *]
    refine le_antisymm ((Weight.mono _ fun z => ?_).trans_eq ((F.w.map_add ..).trans ((congrArg₂ (· + ·) z₁ z₂).trans (add_zero 0)))) (Weight.nonneg _ fun _ => abs_nonneg _)
    rw [sub_sub_sub_comm]; exact abs_sub ..
  · refine mixed.piece k.1 (fun z => On.mono (k.off z) (by simp)) k.rk_eq chart (by sites) (top.symm ▸ s₁) (bot.symm ▸ s₂) fun δ o => ?_
    exact (exists_cross m E d o).imp fun e => .imp_right fun h g n => by simpa [top] using h g n _ (S.const.incl_mem C)

end RankTwoForms.Integers.Dense
