import Gln.GaussianModel.RankTwo.Leaf.Jensen.GenericPointsOfDiscs
import Gln.GaussianModel.RankTwo.Leaf.Jensen.RegularFunctions
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.SignedVolume
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests

noncomputable section
namespace RankTwoForms.Leaf
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology ValuedField
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {𝒜 : Line τ F} {𝓕 : Functions 𝒜}
  {L L' M M' : K.Mod ι} {d η : ℝ}

theorem len_sup_sub_le (p : 0 ≤ d) (l : twist d L ≤ L') (A B : K.Sub ι) : len L (L' ⊔ sub B) ≤ len L (L' ⊔ sub A) + d * exc A B := by
  obtain ⟨C, -, -, -, e, r⟩ := rich_top.exists_compl_in (X := B) (N := A) auxiliaryOperator_top (by simp)
  have w : L ≲ L' := ⟨d, l⟩
  have := len_le_add_of_sup (M := L ⊔ (L' ⊔ sub B)) (N := L' ⊔ sub B) C p
    (by rw [Hom.map_sup]; exact sup_le (le_sup_of_le_left l) (twist_le _ p)) le_sup_right
  rw [len_sup, len_sup_of_le le_sup_left, r, sup_assoc, ← Hom.map_sup] at this
  have a : A ≤ B ⊔ C := e.ge.trans (sup_le_sup_right inf_le_left _)
  exact this.trans (by gcongr)

theorem abs_len_sup_sub_le (p : 0 ≤ d) (l : twist d L ≤ L') (A B : K.Sub ι) : |len L (L' ⊔ sub A) - len L (L' ⊔ sub B)| ≤ d * dist A B := by
  rw [abs_le, dist_eq_excess_add_excess]; constructor <;> nlinarith [len_sup_sub_le p l A B, len_sup_sub_le p l B A, exc_nonneg A B, exc_nonneg B A]

theorem vol_sup_sub (M M' : K.Mod ι) (A : K.Sub ι) : vol (M ⊔ sub A) (M' ⊔ sub A) = len M (M' ⊔ sub A) - len M' (M ⊔ sub A) := by
  simp [ValuedField.vol, len_sup_of_le]

theorem abs_vol_sup_sub_le (p : 0 ≤ d) (l : twist d M ≤ M') (l' : twist d M' ≤ M) (A B : K.Sub ι) :
    |vol (M ⊔ sub A) (M' ⊔ sub A) - vol (M ⊔ sub B) (M' ⊔ sub B)| ≤ d * dist A B := by
  rw [abs_le, dist_eq_excess_add_excess, vol_sup_sub, vol_sup_sub]
  constructor <;> linarith [len_sup_sub_le p l A B, len_sup_sub_le p l B A, len_sup_sub_le p l' A B, len_sup_sub_le p l' B A]

theorem regular_of_lipschitz {A : Pt → F.Sub ι} (h : 𝓕.Fn A) {f : F.Sub ι → ℝ} (p : 0 < d) (l : ∀ X Y, |f X - f Y| ≤ d * dist X Y) :
    Regular fun z => f (A z) where
  bdd := have ⟨C, b⟩ := Bdd.dist A fun _ => ⊥; ⟨|f ⊥| + d * C, .of_forall fun z => by
    nlinarith [l (A z) ⊥, (abs_le.1 (b z)).2, abs_sub_abs_le_abs_sub (f (A z)) (f ⊥)]⟩
  continuous η e := h.elim fun _ h => (𝓕.continuous h (η / d) (by positivity)).imp fun _ c =>
    ⟨c.1, c.2.mono fun _ c θ m => (l ..).trans ((le_div_iff₀' p).1 (c θ m))⟩

namespace Place
variable (V : Place 𝓕 K) (A : Pt → F.Sub ι) (P : Ultrafilter Pt)

def lenAt (L L' : K.Mod ι) (z : Pt) : ℝ := len L (L' ⊔ sub (V.emb (A z)))

def expAt (M M' : K.Mod ι) (z : Pt) : ℝ := vol (M' ⊔ sub (V.emb (A z))) (M ⊔ sub (V.emb (A z)))

theorem expAt_eq (M M' : K.Mod ι) : V.expAt A M M' = fun z => V.lenAt A M' M z - V.lenAt A M M' z := funext fun _ => vol_sup_sub ..
theorem length_eq_value (L L' : K.Mod ι) : V.length A P L L' = value P (V.lenAt A L L') := rfl
theorem exponent_eq_value (M M' : K.Mod ι) : V.exponent A P M M' = value P (V.expAt A M M') := by ext; rw [expAt_eq, value_sub]; rfl

@[simp] theorem expAt_self (M : K.Mod ι) (z) : V.expAt A M M z = 0 := vol_self _
theorem expAt_swap (M M' : K.Mod ι) (z) : V.expAt A M' M z = -V.expAt A M M' z := vol_swap ..

theorem expAt_add (L M M' : K.Mod ι) (z) (w : L ≋ M := by within) (w' : M ≋ M' := by within) :
    V.expAt A L M z + V.expAt A M M' z = V.expAt A L M' z := (add_comm ..).trans (vol_add_vol ..)

theorem expAt_mono (l : L ≤ M) (l' : M' ≤ L') (z) (w : M ≲ M' := by within) (w' : L' ≲ L := by within) : V.expAt A M M' z ≤ V.expAt A L L' z :=
  vol_mono (sup_le_sup_right l' _) (sup_le_sup_right l _)

theorem expAt_twist (t : ℝ) (M M' : K.Mod ι) (z) (w : M ≋ M' := by within) (b : M' ≲ ball 0 := by within) :
    V.expAt A (twist t M) M' z = V.expAt A M M' z + t * exc (span M') (V.emb (A z)) := by
  simpa [expAt, freeRk_sup_sub _ _ b] using vol_twist_right t (M' ⊔ sub (V.emb (A z))) (M ⊔ sub (V.emb (A z)))

theorem tendsto_length (L L' : K.Mod ι) (θ) (w : L ≲ L' := by within) :
    Tendsto (fun z => len L (L' ⊔ sub (V.emb (A (z + (θ, 0)))))) P (𝓝 (V.length A P L L' θ)) :=
  tendsto_ultrafilterLimitMean _ _ (.of_mem fun _ => ⟨len_nonneg .., len_mono_right _ le_sup_left w⟩)

theorem tendsto_exponent (M M' : K.Mod ι) (θ) (w : M ≋ M' := by within) :
    Tendsto (fun z => V.expAt A M M' (z + (θ, 0))) P (𝓝 (V.exponent A P M M' θ)) :=
  V.expAt_eq A M M' ▸ (V.tendsto_length A P M' M θ).sub (V.tendsto_length A P M M' θ)

theorem length_nonneg (L L' : K.Mod ι) (θ) (w : L ≲ L' := by within) : 0 ≤ V.length A P L L' θ :=
  ge_of_tendsto' (V.tendsto_length A P L L' θ) fun _ => len_nonneg ..

theorem length_of_le (l : L ≤ L') (θ) : V.length A P L L' θ = 0 := by simp [length, len_of_le (le_sup_of_le_left l)]

theorem length_mono (l : L ≤ M) (l' : M' ≤ L') (θ) (w : M ≲ M' := by within) : V.length A P L L' θ ≤ V.length A P M M' θ :=
  le_of_tendsto_of_tendsto' (V.tendsto_length A P L L' θ) (V.tendsto_length A P M M' θ) fun _ => by gcongr

theorem length_triangle (L M M' : K.Mod ι) (θ) (w : L ≲ M := by within) (w' : M ≲ M' := by within) :
    V.length A P L M' θ ≤ V.length A P L M θ + V.length A P M M' θ :=
  le_of_tendsto_of_tendsto' (V.tendsto_length A P L M' θ) ((V.tendsto_length A P L M θ).add (V.tendsto_length A P M M' θ)) fun z => by
    generalize V.emb (A _) = X; simpa [len_sup_of_le] using len_triangle L (M ⊔ sub X) (M' ⊔ sub X)

theorem length_twist (t : ℝ) (L L' : K.Mod ι) (θ) (w : L ≲ L' := by within) : V.length A P (twist t L) (twist t L') θ = V.length A P L L' θ :=
  Weight.congr _ fun z => by generalize V.emb (A _) = X; simpa using len_twist t L (L' ⊔ sub X)

theorem length_rotate (L L' : K.Mod ι) (φ θ) : V.length (fun z => A (z + (φ, 0))) P L L' θ = V.length A P L L' (θ + φ) := value_rotate (V.lenAt A L L') ..

@[simp] theorem exponent_self (M : K.Mod ι) (θ) : V.exponent A P M M θ = 0 := sub_self _
theorem exponent_swap (M M' : K.Mod ι) (θ) : V.exponent A P M' M θ = -V.exponent A P M M' θ := (neg_sub ..).symm
theorem exponent_of_le (l : M ≤ M') (θ) : V.exponent A P M M' θ = V.length A P M' M θ := by simp [exponent, V.length_of_le A P l]

theorem exponent_add (L M M' : K.Mod ι) (θ) (w : L ≋ M := by within) (w' : M ≋ M' := by within) :
    V.exponent A P L M θ + V.exponent A P M M' θ = V.exponent A P L M' θ := by
  simp only [exponent_eq_value, ← value_add, V.expAt_add A L M M' _ w w']

theorem exponent_mono (l : L ≤ M) (l' : M' ≤ L') (θ) (w : M ≲ M' := by within) (w' : L' ≲ L := by within) :
    V.exponent A P M M' θ ≤ V.exponent A P L L' θ := sub_le_sub (V.length_mono A P l' l θ) (V.length_mono A P l l' θ)

theorem exponent_rotate (M M' : K.Mod ι) (φ θ) : V.exponent (fun z => A (z + (φ, 0))) P M M' θ = V.exponent A P M M' (θ + φ) := by
  simp only [exponent, length_rotate]

variable {A P} {B : Pt → F.Sub ι}

theorem length_le_add (g : (P : Filter Pt) ≤ generic) (p : 0 ≤ d) (l : twist d L ≤ L') (h : ∀ᶠ z in generic, exc (A z) (B z) ≤ η) (θ) :
    V.length B P L L' θ ≤ V.length A P L L' θ + d * η :=
  le_of_tendsto_of_tendsto (V.tendsto_length B P L L' θ ⟨d, l⟩) ((V.tendsto_length A P L L' θ ⟨d, l⟩).add_const _) <| g <|
    ((tendsto_add (θ, 0)).eventually h).mono fun z h => (len_sup_sub_le p l (V.emb (A (z + (θ, 0)))) _).trans (by simp only [Emb.excess_hom_eq]; gcongr)

theorem abs_exponent_sub_le (g : (P : Filter Pt) ≤ generic) (p : 0 ≤ d) (l : twist d M ≤ M') (l' : twist d M' ≤ M)
    (h : ∀ᶠ z in generic, dist (A z) (B z) ≤ η) (θ) : |V.exponent A P M M' θ - V.exponent B P M M' θ| ≤ d * η :=
  le_of_tendsto ((V.tendsto_exponent A P M M' θ ⟨⟨d, l⟩, d, l'⟩).sub (V.tendsto_exponent B P M M' θ ⟨⟨d, l⟩, d, l'⟩)).abs <| g <|
    ((tendsto_add (θ, 0)).eventually h).mono fun z h => (abs_vol_sup_sub_le p l' l _ _).trans (by simp only [Emb.dist_eq]; gcongr)

variable (h : 𝓕.Fn A)
include h

theorem regular_lenAt (L L' : K.Mod ι) (w : L ≲ L' := by within) : Regular (V.lenAt A L L') :=
  have ⟨_, p, l⟩ := w.exists_pos
  regular_of_lipschitz (f := fun X => len L (L' ⊔ sub (V.emb X))) h p fun _ _ => (abs_len_sup_sub_le p.le l _ _).trans (by simp)

theorem regular_expAt (M M' : K.Mod ι) (w : M ≋ M' := by within) : Regular (V.expAt A M M') :=
  V.expAt_eq A M M' ▸ (V.regular_lenAt h M' M).sub (V.regular_lenAt h M M')

theorem tendsto_target : Tendsto (fun z => exc ⊤ (V.emb (A z))) generic (𝓝 (target A)) := by
  simpa [exc, target] using h.tendsto.const_sub (Nat.card ι : ℝ)

section
variable (g : (P : Filter Pt) ≤ generic)
include g

theorem continuous_length (L L' : K.Mod ι) (w : L ≲ L' := by within) : Continuous (V.length A P L L') := (V.regular_lenAt h L L').continuous_value g

theorem continuous_exponent (M M' : K.Mod ι) (w : M ≋ M' := by within) : Continuous (V.exponent A P M M') :=
  (V.continuous_length h g M' M).sub (V.continuous_length h g M M')

theorem length_affine {k : FldInt} (n : k ≠ 0) (x : Pt) (L L' : K.Mod ι) (θ) (w : L ≲ L' := by within) :
    V.length (fun z => A (dilate k z + x)) P L L' θ = V.length A (P.map (dilate k · + x)) L L' (k • θ) := (V.regular_lenAt h L L').value_affine g n x θ

theorem exponent_affine {k : FldInt} (n : k ≠ 0) (x : Pt) (M M' : K.Mod ι) (θ) (w : M ≋ M' := by within) :
    V.exponent (fun z => A (dilate k z + x)) P M M' θ = V.exponent A (P.map (dilate k · + x)) M M' (k • θ) := by
  rw [exponent, V.length_affine h g n x M M' θ, V.length_affine h g n x M' M θ]; rfl

theorem exponent_twist (t : ℝ) (M M' : K.Mod ι) (θ) (w : M ≋ ball 0 := by within) (w' : M' ≋ ball 0 := by within) :
    V.exponent A P (twist t M) M' θ = V.exponent A P M M' θ + t * target A :=
  tendsto_nhds_unique (V.tendsto_exponent A P (twist t M) M' θ) <| ((V.tendsto_exponent A P M M' θ).add
    ((((V.tendsto_target h).comp (tendsto_add (θ, 0))).mono_left g).const_mul t)).congr fun z => by simp [V.expAt_twist A t M M' _, w'.span_eq]

theorem length_le_mul (p : 0 ≤ d) (l : twist d L ≤ L') (θ) : V.length A P L L' θ ≤ d * target A :=
  le_of_tendsto_of_tendsto' (V.tendsto_length A P L L' θ ⟨d, l⟩) ((((V.tendsto_target h).comp (tendsto_add (θ, 0))).mono_left g).const_mul d)
    fun z => by simpa using len_sup_sub_le p l ⊤ (V.emb (A (z + (θ, 0))))

end

theorem tight_test (f : Mat ι κ) (w : Qbar) (t : ℚ) (e : 0 < η) :
    ∀ᶠ s in atTop, ∀ᶠ z : Pt in (V.gauss w t).comap Prod.snd, rk ((A z).map f) ≤ test s f (V.emb (A z)) + η := by
  obtain ⟨s, p, a⟩ := V.tight f t (h.imp fun _ => 𝓕.affine (0, w) one_ne_zero) η e
  have b : Tendsto (· - (0, w)) ((V.gauss w t).comap Prod.snd) ((V.gauss 0 t).comap Prod.snd : Filter Pt) :=
    tendsto_comap_iff.2 (by simpa [Function.comp_def, sub_eq_add_neg] using (V.tendsto_gauss_add (-w) w t).comp (tendsto_comap (f := fun z : Pt => z.2)))
  refine (eventually_ge_atTop s).mono fun s' l => (b.eventually a).mono fun z a => ?_
  simp only [dilate_apply, intEmb.map_one, one_mul, one_smul, Prod.mk.eta, sub_add_cancel] at a; exact a.trans (by gcongr)

theorem eventually_excess_le_excMod_add (k : 𝓕.Fn B) (w : Qbar) (t : ℚ) (e : 0 < η) :
    ∀ᶠ s in atTop, ∀ᶠ z : Pt in (V.gauss w t).comap Prod.snd, exc (A z) (B z) ≤ excMod s (V.emb (A z)) (V.emb (B z)) + η := by
  filter_upwards [V.tight_test (h.prod k) (.fst + .snd) w t e, eventually_gt_atTop 0] with s a p
  refine a.mono fun z a => ?_
  rw [Lax.map_prod, ← Lin.Sub.sup_eq_map] at a; rw [excMod_eq_test _ _ p, exc]; simp; linarith

theorem tight_length {w t} (o : V.Over P w t) (Y : F.Sub ι) (e : 0 < η) :
    ∀ᶠ s in atTop, ∀ θ, s * ((rank fun z => Y ⊔ A z) - rank A - η) ≤ V.length A P (lat (V.emb Y)) (ball s) θ := by
  filter_upwards [V.eventually_excess_le_excMod_add ⟨_, 𝓕.const Y⟩ h w t e, eventually_gt_atTop 0] with s a p θ
  refine le_of_tendsto_of_tendsto ((((((Functions.Fn.const Y).tendsto_excess₂ h).sub_const η).const_mul s).comp (tendsto_add (θ, 0))).mono_left o.generic)
    (V.tendsto_length A P (lat (V.emb Y)) (ball s) θ) ((eventually_map.1 (a.filter_mono (o.rotate θ).le)).mono fun z a => ?_)
  dsimp only [Function.comp]; rw [sup_comm (ball s), ← mul_excMod _ _ p]; gcongr; exact sub_le_iff_le_add.2 a

end Place
end RankTwoForms.Leaf
