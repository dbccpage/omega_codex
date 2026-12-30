import Gln.Reciprocity.FontaineMazur.Ground.Slope.LatticeHarderNarasimhan
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Morphism
import Gln.Reciprocity.FontaineMazur.Ground.Product.LatticesInProducts

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

open Bundle

variable {Λ : DepthSpace} {E F Q : Bundle Λ} {δ δ₁ δ₂ : Λ} {a η C r s k : ℝ}

section

variable {S T T' K : E.Sub} {Y : E.Lat}

theorem mapsInto_of_le_red (hδ : 0 ≤ δ) (le : Y ≤ K.red δ) (S : E.Sub) : MapsInto S Y K (-δ +ᵥ E.o) :=
  (mapsInto_iff le_rfl (le.trans (K.red_le_o hδ)) (Lat.neg_vadd_le hδ _)).2
    ((S.cut_le_sup _ _).trans (sup_le le (K.le_red δ)))

theorem morphism_of_mapsInto_twist (h : MapsInto S Y K (-δ +ᵥ E.o)) : Morphism Y.deg Sub.deg S K (size δ) 0 := by
  simpa using h.morphism.shift (f' := Y.deg) (g' := Sub.deg) (a := 0) (b := size δ) (by simp) (by simp)

theorem mapsInto_of_cut_le {Z Z' : E.Lat} (h : S.cut Y Z' ≤ Z) (K : E.Sub) : MapsInto S Y K Z :=
  (Sub.cut_le_iff.1 h).2.trans (K.le_cut _ _)

theorem morphism_marked (le : S ≤ T) (le' : S ≤ T') (K : E.Sub) :
    Morphism Sub.deg (T.red δ₁ ⊓ T'.red δ₂).deg S K 0 0 := by
  have : S.cut E.o ((-δ₁ +ᵥ E.o) ⊓ (-δ₂ +ᵥ E.o)) ≤ T.red δ₁ ⊓ T'.red δ₂ :=
    le_inf (Sub.cut_mono le le_rfl inf_le_left) (Sub.cut_mono le' le_rfl inf_le_right)
  simpa using (mapsInto_of_cut_le this K).morphism

theorem morphism_marked_left (h₂ : 0 ≤ δ₂) (le : S ≤ T) (K : E.Sub) :
    Morphism Sub.deg (T.red δ₁ ⊓ T'.red δ₂).deg S K (-size δ₂) 0 := by
  have : S.cut (-δ₂ +ᵥ E.o) ((-δ₁ +ᵥ E.o) ⊓ (-δ₂ +ᵥ E.o)) ≤ T.red δ₁ ⊓ T'.red δ₂ :=
    le_inf (Sub.cut_mono le (Lat.neg_vadd_le h₂ _) inf_le_left) ((S.cut_le inf_le_right).trans (T'.le_red δ₂))
  simpa using (mapsInto_of_cut_le this K).morphism.shift (f' := Sub.deg) (g' := (T.red δ₁ ⊓ T'.red δ₂).deg)
    (a := size δ₂) (b := 0) (by simp) (by simp)

theorem red_deg_eq (hδ : 0 ≤ δ) (S T : E.Sub) : (T.red δ).deg S = S.deg - lengthMod δ S T := by
  rw [Lat.deg, Sub.red_vol hδ, sub_eq_add_neg]

variable [E.IsNeutral]

theorem mul_relVal_step_red_le (hδ : 0 ≤ δ) (hS : S.DegGE (-k)) (T : E.Sub) (r : ℝ) :
    r * relVal S ((T.red δ).hn.step (-r)) ≤ lengthMod δ S T + k := by
  have h := ((T.red δ).slopesLE_step_harderNarasimhan (-r)).deg_inf hS.1 le_top
  rw [red_deg_eq hδ, red_deg_eq hδ] at h
  linarith [hS.2, lengthMod_nonneg δ (S ⊓ (T.red δ).hn.step (-r)) T,
    IsNeutral.deg_nonpos (hS.1.inf ((T.red δ).finDeg_step_harderNarasimhan (-r)))]

theorem lengthMod_step_red_le (hδ : 0 ≤ δ) (hr : 0 ≤ r) (T : E.Sub) :
    lengthMod δ ((T.red δ).hn.step (-r)) T ≤ r * E.dim := by
  have h := ((T.red δ).slopesGE_step_harderNarasimhan (-r)).le_deg
  rw [red_deg_eq hδ, Lat.deg_bot, Bundle.val_bot] at h
  have : val ((T.red δ).hn.step (-r)) ≤ E.dim := val_mono le_top
  nlinarith [IsNeutral.deg_nonpos ((T.red δ).finDeg_step_harderNarasimhan (-r))]

end

structure Crossing (δ : Λ) (A B : E.Sub) (a η C : ℝ) : Prop where
  nonneg : 0 ≤ δ
  sup_eq : A ⊔ B = ⊤
  red_le : B.red δ ≤ A.red δ
  jets : SlopesLE Sub.deg A ⊤ (a + η)
  image : SlopesGE Sub.deg (A ⊓ B) B (a - η - size δ)
  sections : SlopesGE Sub.deg ⊥ A (-C)
  both : SlopesGE Sub.deg ⊥ (A ⊓ B) (-C)
  other : SlopesLE Sub.deg B ⊤ C

namespace Crossing

variable [F.IsNeutral] [Q.IsNeutral] {A B : E.Sub} {R Y : F.Sub} {C' : ℝ} (h : Crossing δ A B a η C) (t : Tensor E F Q)
include h

theorem step_le (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂) (apart : δ ⊓ δ₂ = 0) (le : R ≤ Y) (hY : SlopesLE Sub.deg Y ⊤ C')
    (large : C + C' < s + size δ₁) (lt : a + η + r < s + size δ₂) :
    ((t.left B ⊔ t.right R).red δ₁ ⊓ (t.left A).red δ₂).hn.step s ≤ t.left A ⊔ t.right ((Y.red δ).hn.step r) := by
  set W := (t.left B ⊔ t.right R).red δ₁ ⊓ (t.left A).red δ₂
  have inside : W.hn.step s ≤ t.left B ⊔ t.right Y :=
    (morphism_of_mapsInto_twist (mapsInto_of_le_red h₁
      (inf_le_left.trans (Sub.red_mono (sup_le_sup_left (t.right_mono le) _) δ₁)) _)).le_of_lt
      (W.slopesGE_step_harderNarasimhan s) (t.slopesLE_top h.other hY) bot_le le_top large
  have atPrime : MapsInto (t.left B ⊔ t.right Y) Q.o (t.left A) (t.lat E.o (Y.red δ)) := by
    rw [← t.red_right, mapsInto_iff (Sub.le_red δ _) le_rfl (Sub.red_le_o h.nonneg _)]
    refine (t.red_sup h.nonneg B Y).trans_le (sup_le ?_ (Sub.le_cut _ _ _))
    exact (t.red_left_le h.red_le).trans (Sub.cut_mono le_rfl le_rfl (Sub.le_red δ _))
  have distant : MapsInto (W.hn.step s) W (t.left A) (t.lat E.o (-δ₂ +ᵥ F.o)) := by
    simpa using mapsInto_of_le_red h₂ (inf_le_right : W ≤ _) (W.hn.step s)
  have glue : Y.red δ ⊓ (-δ₂ +ᵥ F.o) ≤ -δ₂ +ᵥ Y.red δ := by
    refine Lat.le_of_disjoint apart (inf_le_right.trans ?_) (by simp)
    rw [vadd_comm, Lat.vadd_le_vadd_iff, ← Lat.neg_vadd_le_iff]
    exact Y.le_red δ
  have into : MapsInto (W.hn.step s) W (t.left A ⊔ t.right ((Y.red δ).hn.step r)) (t.lat E.o (-δ₂ +ᵥ Y.red δ)) :=
    (t.mapsInto_lat_inf (h := atPrime.mono inside (inf_le_right.trans (Sub.red_le_o h₂ _)) le_rfl le_rfl)
      (h' := distant)).mono le_rfl le_rfl le_sup_left (by gcongr)
  refine into.morphism.le_of_lt (W.slopesGE_step_harderNarasimhan s)
    (t.slopesLE_top h.jets (((Y.red δ).slopesLE_step_harderNarasimhan r).shift (Lat.vadd_deg (-δ₂) _))) bot_le le_top ?_
  rw [show size (-δ₂) = -size δ₂ by simp]
  linarith

theorem le_step (h₂ : 0 ≤ δ₂) (le : Y ≤ R) (hY : SlopesGE Sub.deg ⊥ Y (-C')) (hC' : 0 ≤ C')
    (large : s < -(C + C')) (lt : s + size δ₂ < a - η + r) :
    t.right ((Y.red δ).hn.step r) ≤ ((t.left B ⊔ t.right R).red δ₁ ⊓ (t.left A).red δ₂).hn.step s ⊔ t.left A := by
  set W := (t.left B ⊔ t.right R).red δ₁ ⊓ (t.left A).red δ₂
  set Z := (Y.red δ).hn.step r
  set K := t.left (A ⊓ B) ⊔ t.left A ⊓ t.right Y
  have slopesK : SlopesGE Sub.deg ⊥ K (-(C + C')) := by
    refine .sup ?_ ((t.slopesGE_bot h.sections hY).mono (by linarith))
    simpa only [BotHomClass.map_bot] using (t.slopesGE_left h.both).mono (by linarith : -(C + C') ≤ -C)
  have inside : K ≤ t.left B ⊔ t.right R := sup_le_sup (t.left_mono inf_le_right) (inf_le_right.trans (t.right_mono le))
  have kernel : K ≤ W.hn.step s :=
    (morphism_marked inside (sup_le (t.left_mono inf_le_left) inf_le_left) _).le_of_lt slopesK
      (W.slopesLE_step_harderNarasimhan s) bot_le le_top (by linarith)
  have into : MapsInto (t.left B) (t.lat E.o (Y.red δ)) (t.left A ⊓ t.right Y) (-δ +ᵥ Q.o) := by
    rw [← t.red_right, mapsInto_iff le_rfl (Sub.red_le_o h.nonneg _) (Lat.neg_vadd_le h.nonneg _)]
    refine le_trans (le_inf ?_ (Sub.cut_le _ (Sub.le_red δ _))) (t.red_inf h.nonneg A Y).ge
    exact (Sub.cut_mono le_rfl (Sub.red_le_o h.nonneg _) le_rfl).trans (t.red_left_le h.red_le)
  have slopes := ((morphism_of_mapsInto_twist into).mono (X := t.left B ⊓ t.right Z) (U := K) inf_le_left le_sup_right
    le_rfl le_rfl).slopesGE (t.slopesGE h.image ((Y.red δ).slopesGE_step_harderNarasimhan r)) slopesK.finDeg_right
    (sup_le (inf_le_left.trans le_sup_left) (by simp))
  have main : t.left B ⊓ t.right Z ⊔ K ≤ W.hn.step s :=
    (morphism_marked_left h₂ (sup_le (inf_le_left.trans le_sup_left) inside) _).le_of_lt slopes
      (W.slopesLE_step_harderNarasimhan s) kernel le_top (by linarith)
  calc t.right Z = t.left (B ⊔ A) ⊓ t.right Z := by rw [sup_comm, h.sup_eq]; simp
    _ ≤ _ := by rw [t.left_sup_inf_right]; exact sup_le_sup (le_sup_left.trans main) inf_le_left

end Crossing

end FontaineMazurTheory.Monodromy
