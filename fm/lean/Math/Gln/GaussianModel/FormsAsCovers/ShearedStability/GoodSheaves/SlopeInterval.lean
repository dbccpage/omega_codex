import Gln.GaussianModel.FormsAsCovers.ShearedStability.GoodSheaves.PencilLayers
import Gln.GaussianModel.FormsAsCovers.ShearedStability.GoodSheaves.RoofChoice

noncomputable section
namespace FormsAsCovers.Shear.Good
open CategoryTheory Limits Set RamanujanBound

variable {C C' : Type*} [Category C] [Abelian C] [Category C'] [Abelian C'] {δ : C → ℝ} {δ' : C' → ℝ} {E P T : C} {ξ e u z : End E} {n : ℕ}
  {b s m γ ρ τ w : ℝ} (Φ : C ⥤ C') [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
  {f : E ⟶ T} {S : ℕ → C} {p q : ∀ l, kernel (orbit ξ f l) ⟶ S l} {j : ∀ l, S l ⟶ E}

theorem exists_filtered (add : IsAdditive δ') (k : IsBasis ξ u z) (sp : ∀ l, IsSpan (kernel.ι (orbit ξ f l)) u z (p l) (q l) (j l)) (l : ℕ) :
    ∃ (g : kernel (orbit ξ f l) ⟶ kernel f) (v : E ⟶ E), Mono g ∧ g ≫ kernel.ι f = kernel.ι _ ≫ v ∧
      (∀ {ζ : C → ℝ}, IsAdditive ζ → ζ (cokernel g) = ζ (sumTo (cokernel <| q ·) l)) ∧
      ∀ {b}, Floor δ' b (Φ.obj (sumTo (cokernel <| q ·) l)) → Floor δ' b (Φ.obj (cokernel g)) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts Φ
  have := k.right
  induction l with
  | zero =>
    have i := cokernel.ofEpi (𝟙 (kernel f))
    have m : Mono (Φ.map i.hom) := inferInstance
    exact ⟨𝟙 (kernel f), 𝟙 E, (inferInstance : Mono (𝟙 (kernel f))), (Category.id_comp _).trans (Category.comp_id _).symm, fun a => a.congr i,
      fun h => @Floor.sub _ _ _ _ _ _ _ h (Φ.map i.hom) m⟩
  | succ l ih =>
    obtain ⟨g, v, _, e, sum, floor⟩ := ih
    obtain ⟨g', e', ⟨i⟩⟩ := ((sp l).layer k).2
    have := mono_of_mono_fac e'
    refine ⟨g' ≫ g, z ≫ v, inferInstance, by simp [e, reassoc_of% e'], fun a => ?_, fun h => ?_⟩
    · rw [(Short.cokernel_comp g' g).add a, sum a, a.congr i, sumTo, a.biprod, add_comm]
    obtain ⟨a, v₁, v₂⟩ := Floor.of_biprod add (Floor.sub (Y := Φ.obj (_ ⊞ _)) h (Φ.mapBiprod _ _).inv)
    exact ((v₂.sub (Φ.map i.hom)).ext add ((Short.cokernel_comp g' g).map Φ) (floor v₁)).mono

variable [SemiLength C] [SemiLength C']

def Window (δ : C → ℝ) (s γ m : ℝ) (E : C) : Prop :=
  ∀ ⦃X T⦄ (i : X ⟶ E) (f : E ⟶ T), Low δ (2 * s) γ X → High δ (-(2 * s)) γ T → RamanujanBound.rank (i ≫ f) ≤ m

def IsPiece (δ : C → ℝ) (s γ : ℝ) (E P : C) : Prop :=
  ∃ (A Q : C) (a : A ⟶ E) (b : E ⟶ Q) (p : A ⟶ P) (i : P ⟶ Q), Epi p ∧ Mono i ∧ p ≫ i = a ≫ b ∧ Low δ s γ A ∧ High δ (-s) γ Q

namespace IsStart
variable (h : IsStart δ ξ e f n s ρ τ) (add : IsAdditive δ) (hs : 0 < s) (hρ : ρ ≤ m) (hτ : 4 ^ n * τ ≤ s * ρ) (win : Window δ s (s * ρ) m E)
  (k : IsBasis ξ u z) (sp : ∀ l, IsSpan (kernel.ι (orbit ξ f l)) u z (p l) (q l) (j l))
include h add

theorem nonneg : 0 ≤ τ := by
  simpa [(add.tilt _).of_isZero (isZero_zero C)] using h.high ((isZero_zero C).to_ T) ((isZero_zero C).mono _)

include hτ

theorem small : τ ≤ s * ρ ∧ 2 ^ n * τ ≤ s * ρ ∧ n * (2 ^ n * τ) ≤ s * ρ := by
  have := h.nonneg add
  refine ⟨(le_mul_of_one_le_left this (one_le_pow₀ (by norm_num))).trans hτ, .trans (by gcongr; norm_num) hτ, .trans ?_ hτ⟩
  rw [← mul_assoc, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  gcongr; exact mod_cast Nat.lt_two_pow_self.le

include hs hρ win k sp

theorem layers : len (sumTo (cokernel <| q ·) n) ≤ m ∧ Floor δ (3 * s * m) (sumTo (cokernel <| q ·) n) ∧
    Ceil δ (6 * s * m) (sumTo (cokernel <| q ·) n) := by
  obtain ⟨g, -, _, -, sum, -⟩ := exists_filtered (𝟭 C) add k sp n
  obtain ⟨t₁, t₂, t₃⟩ := h.small add hτ
  have := h.nonneg add
  have := mul_le_mul_of_nonneg_left hρ hs.le
  have l : len (cokernel g) ≤ m := by
    have := rank_sylvester (kernel.ι f) (orbit ξ f n)
    rw [rank_of_mono (kernel.ι f)] at this
    rw [len_cokernel, rank_of_mono, len_kernel (orbit ξ f n)]
    linarith [win (kernel.ι f) (orbit ξ f n) h.low.mono (h.high.copies (add.tilt _) n).mono]
  have l' := sum isAdditive_len ▸ l
  have v := High.toFloor (Floor.sumTo (b := 2 ^ n * τ) (add.tilt _) fun i _ =>
    have ⟨a, _⟩ := ((sp i).layer k).1; ((h.high.copies (add.tilt _) i).sub a).mono (by gcongr; simp)) l'
  have := (Low.toCeil (h.low.quot (cokernel.π g)) l (by linarith)) (𝟙 _) inferInstance
  exact ⟨l', v.mono, (v.ceil add).mono (by linarith [sum add])⟩

theorem transfer (add' : IsAdditive δ') (d : ∀ X, δ' (Φ.obj X) = δ X) (r : ∀ X, len (Φ.obj X) = len X) (piece : IsPiece δ s (s * ρ) E P)
    (hw : 0 ≤ w) (high : High δ' (-w) (s * ρ) (Φ.obj P)) (low : Low δ' w (s * ρ) (Φ.obj P)) (v : Floor δ' b (Φ.obj (sumTo (cokernel <| q ·) n))) :
    Floor δ' (2 * b + 40 * w * ρ + 200 * s * m) (Φ.obj P) := by
  obtain ⟨A, Q, a, c, o, i, _, _, eq, lA, hQ⟩ := piece
  obtain ⟨g, y, _, comm, sum, floor⟩ := exists_filtered Φ add' k sp n
  obtain ⟨l, fV, -⟩ := h.layers add hs hρ hτ win k sp
  have t₁ := (h.small add hτ).1
  have t₂ := mul_le_mul_of_nonneg_left hρ hs.le
  replace fV := fV (𝟙 _) inferInstance
  rw [← sum add] at fV
  rw [← sum isAdditive_len] at l
  have cW := Low.toCeil (h.low.quot (cokernel.π g)) l
  have cW' : Ceil δ' (b + 3 * s * m) (Φ.obj (cokernel g)) := ((floor v).ceil add').mono (by linarith [d (cokernel g), cW (𝟙 _) inferInstance])
  have lN : Low δ (2 * s) (6 * s * m) (kernel (orbit ξ f n)) := (((h.low.floor (add.tilt _)).sub g).ceil (add.tilt _)).mono (by
    rw [(add.tilt _).of_mono g, tilt.eq_1 _ _ (cokernel g)]; linarith [mul_le_mul_of_nonneg_left l hs.le])
  obtain ⟨N, hN⟩ : ∃ N, N = biprod.desc (g ≫ kernel.ι f ≫ c) (g ≫ kernel.ι f ≫ e ≫ c) := ⟨_, rfl⟩
  have rN : RamanujanBound.rank N ≤ 18 * ρ := by
    rw [hN, biprod.desc_eq]
    grw [rank_add_le, rank_epi_comp biprod.fst, rank_epi_comp biprod.snd, reassoc_of% comm, reassoc_of% comm, h.tail _ hQ, h.tail _ hQ]; linarith
  have hQ' : High δ (-s) (67 * s * m) (cokernel N) := (((hQ.ceil (add.tilt _)).quot (cokernel.π N)).floor (add.tilt _)).mono (by
    have := Low.le (lN.ext (add.tilt _) (.biprod ..) lN) (factorThruImage N)
    rw [(add.tilt _).cokernel, tilt.eq_1 _ _ (image N)]; rw [len_image] at this ⊢; linarith [mul_le_mul_of_nonneg_left rN hs.le])
  obtain ⟨t, e₁, e₂⟩ : ∃ t : cokernel g ⊞ cokernel g ⟶ cokernel N, cokernel.π g ≫ biprod.inl ≫ t = kernel.ι f ≫ c ≫ cokernel.π N ∧
      cokernel.π g ≫ biprod.inr ≫ t = kernel.ι f ≫ e ≫ c ≫ cokernel.π N :=
    have z := (hN =≫ cokernel.π N).symm.trans (cokernel.condition N)
    ⟨biprod.desc (cokernel.desc g (kernel.ι f ≫ c ≫ cokernel.π N) (by simpa using biprod.inl ≫= z))
      (cokernel.desc g (kernel.ι f ≫ e ≫ c ≫ cokernel.π N) (by simpa using biprod.inr ≫= z)), by simp, by simp⟩
  have dI := cW.ext add (.biprod ..) cW (factorThruImage t) inferInstance
  have dI' := hQ'.le (image.ι t)
  have rI := mul_le_mul_of_nonneg_left (((len_le_of_epi (factorThruImage t)).trans_eq (len_biprod ..)).trans (add_le_add l l)) hs.le
  obtain ⟨x, hx⟩ : ∃ x, x = i ≫ cokernel.π N ≫ cokernel.π (image.ι t) := ⟨_, rfl⟩
  have rJ : len (Abelian.coimage x) ≤ 20 * ρ := by
    have z : t ≫ cokernel.π (image.ι t) = 0 := by rw [← image.fac_assoc t, cokernel.condition, comp_zero]
    rw [len_coimage, hx, ← rank_epi_comp o, reassoc_of% eq]
    exact h.cover a _ lA (by simp [← reassoc_of% e₁, z]) (by simp [← reassoc_of% e₂, z])
  have dJ := High.le (((hQ'.ceil (add.tilt _)).quot (cokernel.π (image.ι t))).floor (add.tilt _)) (Abelian.factorThruCoimage x)
  rw [(add.tilt _).of_mono (image.ι t), tilt.eq_1 _ _ (image t)] at dJ
  obtain ⟨x', hx'⟩ : ∃ x', x' ≫ image.ι t = kernel.ι x ≫ i ≫ cokernel.π N := ⟨_, Abelian.monoLift_comp _ _ (by simp [← hx])⟩
  have rK : len (kernel x') ≤ 18 * ρ := by
    have := rank_add_rank_le (f := kernel.ι x' ≫ kernel.ι x ≫ i) (g := cokernel.π N) (by simp [← hx'])
    rw [rank_of_mono, rank_of_epi, len_cokernel] at this; linarith
  have fI := ((cW'.ext add' ((Short.biprod ..).map Φ) cW').quot (Φ.map (factorThruImage t))).floor add'
  refine (((High.toFloor (high.sub (Φ.map (kernel.ι x' ≫ kernel.ι x))) ((r _).trans_le rK)).ext add' ((Short.of_mono (kernel.ι x')).map Φ)
    (fI.sub (Φ.map (Abelian.factorThruCoimage x')))).ext add' ((Short.of_mono (kernel.ι x)).map Φ)
      ((Low.toCeil (low.quot (Φ.map (Abelian.coimage.π x))) ((r _).trans_le rJ)).floor add')).mono ?_
  rw [d, d]
  linarith [mul_le_mul_of_nonneg_left rJ hs.le, mul_nonneg hs.le (len_nonneg (image t)), mul_nonneg hw ((len_nonneg _).trans rJ),
    mul_nonneg hs.le ((len_nonneg _).trans l)]

end IsStart
end FormsAsCovers.Shear.Good
