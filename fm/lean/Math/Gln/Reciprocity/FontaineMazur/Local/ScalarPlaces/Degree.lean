import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.Basic
import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.MissingLengthAdditivity
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Tensor

noncomputable section

open MetricLattice

namespace FontaineMazurTheory.Local.NewPlaces.Slope

open Bundle IndexRelabelling Ideals

variable {Λ : DepthSpace}

section Bundle

variable {E F P : Bundle Λ} {f : E.Sub → ℝ} {R' R S' S : E.Sub} {a h k : ℝ}

def Excess (f : E.Sub → ℝ) (S' S : E.Sub) (a h : ℝ) : Prop :=
  ∀ X : E.Sub, X.FinDeg → S' ≤ X → X ≤ S → f X - f S' - a * (val X - val S') ≤ h

theorem Excess.mono (e : Excess f S' S a h) (le : h ≤ k) : Excess f S' S a k := fun X x y z => (e X x y z).trans le

def Supermodular (f : E.Sub → ℝ) : Prop := ∀ ⦃S T : E.Sub⦄, S.FinDeg → T.FinDeg → f S + f T ≤ f (S ⊔ T) + f (S ⊓ T)

structure Onto (R' R S' S : E.Sub) : Prop where
  finDeg : R.FinDeg
  finDeg' : S'.FinDeg
  inf : R ⊓ S' = R'
  sup : R ⊔ S' = S

namespace Onto

variable (p : Onto R' R S' S)
include p

theorem source : FinLE R' R := p.inf ▸ ⟨inf_le_left, p.1.inf p.2, p.1⟩

theorem target : FinLE S' S := p.sup ▸ ⟨le_sup_right, p.2, p.1.sup p.2⟩

theorem val_sub : val S - val S' = val R - val R' := by
  rw [← p.inf, ← p.sup]; linarith [val_sup_add_val_inf R S']

theorem excess_source (super : Supermodular f) (e : Excess f S' S a h) : Excess f R' R a h := fun X fX lo hi => by
  obtain ⟨fR, fS, rfl, rfl⟩ := p
  have q : Onto (R ⊓ S') X S' (X ⊔ S') := ⟨fX, fS, by order, rfl⟩
  have := e (X ⊔ S') (fX.sup fS) le_sup_right (sup_le_sup_right hi _)
  rw [q.val_sub] at this
  linarith [q.inf ▸ super fX fS]

theorem excess_target (super : Supermodular f) (e : Excess f R' R a h) :
    Excess f S' S a (h + (f S - f S' - (f R - f R'))) := fun X fX lo hi => by
  have q : Onto (R ⊓ X) R X S := ⟨p.1, fX, rfl, by have := p.sup; order⟩
  have := e (R ⊓ X) (p.1.inf fX) (p.inf ▸ inf_le_inf_left _ lo) inf_le_left
  rw [show val (R ⊓ X) - val R' = val X - val S' by linarith [p.val_sub, q.val_sub]] at this
  linarith [q.sup ▸ super p.1 fX]

theorem tensor (t : Tensor E F P) {Q' Q T' T : F.Sub} (q : Onto Q' Q T' T) :
    Onto (t.left R' ⊓ t.right Q ⊔ t.left R ⊓ t.right Q') (t.left R ⊓ t.right Q)
      (t.left S' ⊓ t.right T ⊔ t.left S ⊓ t.right T') (t.left S ⊓ t.right T) := by
  refine ⟨(t.finLE p.source q.source).3, (t.finLE p.target q.target).2, ?_, ?_⟩
  · have := t.inf_inf_sup R S' Q T'
    simp only [← p.inf, ← p.sup, ← q.inf, ← q.sup, map_sup, map_inf] at this ⊢
    order
  · have h₁ := t.left_sup_inf_right R S' (Q ⊔ T')
    have h₂ := t.left_inf_right_sup R Q T'
    simp only [← p.sup, ← q.sup, map_sup] at h₁ h₂ ⊢
    order

end Onto

theorem missing_le_gap (Y : E.Lat) {S T : E.Sub} (hS : S.FinDeg) (hT : T.FinDeg) :
    missing S T ≤ Y.deg (S ⊔ T) + Y.deg (S ⊓ T) - Y.deg S - Y.deg T := by
  obtain ⟨δ, b⟩ := Y.exists_boundedBy
  have nonneg := add_nonneg b.nonneg b.nonneg
  have := vol_add_vol_le_mapLength b.le b.ge nonneg S T
  rw [mapLength_eq_zero_iff.2 (mapsInto_of_lat_le le_rfl S T)] at this
  simp only [Lat.deg]
  linarith [missing_add_contact_le hS hT nonneg]

theorem exists_gap_le (Y : E.Lat) {M K : E.Sub} (hM : M.FinDeg) (hK : K.FinDeg) {ε : ℝ} (pos : 0 < ε) :
    ∃ Y', Y ≤ Y' ∧ Y'.deg (M ⊔ K) - Y'.deg K = Y.deg (M ⊔ K) - Y.deg K ∧
      Y'.deg (M ⊔ K) + Y'.deg (M ⊓ K) - Y'.deg M - Y'.deg K ≤ missing M K + ε := by
  obtain ⟨η, b⟩ := Y.exists_boundedBy
  obtain ⟨δ, nonneg, large⟩ := ((Filter.eventually_ge_atTop 0).and ((tendsto_contact hM hK).eventually_const_lt (sub_lt_self _ pos))).exists
  have le : Y ≤ (η + δ) +ᵥ E.o := b.le.trans (Lat.vadd_le_vadd (le_add_of_nonneg_right nonneg) le_rfl)
  have ge X (h : K ≤ X) := Sub.cut_vol_of_ge h ((η + δ) +ᵥ E.o) Y
  have same : (K.cut ((η + δ) +ᵥ E.o) Y).vol (M ⊔ K) - (K.cut ((η + δ) +ᵥ E.o) Y).vol K = Y.vol (M ⊔ K) - Y.vol K := by
    rw [ge _ le_sup_right, ge _ le_rfl]; ring
  refine ⟨K.cut ((η + δ) +ᵥ E.o) Y, K.le_cut .., by simp only [Lat.deg]; linarith, ?_⟩
  have h₁ := mapLength_sub_le_right b.le M K ((η + δ) +ᵥ E.o)
  have h₂ := mapLength_vadd (η + δ) M E.o K (-δ +ᵥ E.o)
  rw [vadd_vadd, add_neg_cancel_right, mapLength_o nonneg, lengthMod_eq, relVal] at h₂
  rw [h₂, mapLength, sup_of_le_left le] at h₁
  have h₃ := Sub.cut_vol le K M
  have h₄ := Sub.cut_vol_of_le (inf_le_right : M ⊓ K ≤ K) le
  simp only [Lat.vadd_vol, Lat.o_vol, size_add, Lat.deg] at h₁ h₃ h₄ ⊢
  linarith [congrArg (size η * ·) (val_sup_add_val_inf M K)]

end Bundle

variable {G : Ground Λ} {I : Ideals G} {Y Y' Z : G.Lat} {U U' V : I.Lat} {S' S T C : G.Sub} {a h t : ℝ}

theorem supermodular (Y : G.Lat) (U : I.Lat) : Supermodular (I.deg Y U) := fun _ _ hS hT => by
  simp only [Ideals.deg]
  linarith [missing_le_gap Y hS hT, I.liouville hS hT U]

theorem deg_sub_le (hY : Y ≤ Y') (hU : U ≤ U') (h : FinLE S T) : I.deg Y U T - I.deg Y U S ≤ I.deg Y' U' T - I.deg Y' U' S := by
  simp only [Ideals.deg, Lat.deg]
  linarith [Lat.vol_sub_vol_mono hY h.1, loss_sub_loss_mono h.2 h.3 h.1 hU]

theorem deg_of_loss (zero : I.loss U T = 0) (h : FinLE S T) (Y : G.Lat) : I.deg Y U S = Y.deg S := by
  rw [Ideals.deg, ((I.loss_mono h.2 h.3 h.1 U).trans zero.le).antisymm (loss_nonneg h.2 U), sub_zero]

theorem excess_iff_of_loss (zero : I.loss U S = 0) (le : FinLE S' S) : Excess (I.deg Y U) S' S a h ↔ Excess Y.deg S' S a h :=
  forall₄_congr fun X fX _ hi => by rw [deg_of_loss zero le, deg_of_loss zero ⟨hi, fX, le.3⟩]

theorem deg_rename (f) (Y : G.Lat) (U : I.Lat) (hS : S.FinDeg) :
    I.deg ((G.rename f).lat Y) (I.rename f U) ((G.rename f).sub S) = I.deg Y U S := by
  rw [Ideals.deg, I.loss_rename hS, Embedding.lat_deg_sub _ _ hS]; rfl

theorem deg_mul (Y Z : G.Lat) (U V : I.Lat) (hS : S.FinDeg) (hT : T.FinDeg) :
    I.deg (G.tensor.lat Y Z) (I.mul U V) (G.tensor.left S ⊓ G.tensor.right T) = val T * I.deg Y U S + val S * I.deg Z V T := by
  simp only [Ideals.deg, G.tensor.lat_deg_inf Y Z hS hT, I.loss_mul_inf hS hT]; ring

theorem deg_mul_sub_le (Y Z : G.Lat) (U V : I.Lat) {T'} (hS : FinLE S' S) (hT : FinLE T' T) :
    I.deg (G.tensor.lat Y Z) (I.mul U V) (G.tensor.left S ⊓ G.tensor.right T) -
      I.deg (G.tensor.lat Y Z) (I.mul U V) (G.tensor.left S' ⊓ G.tensor.right T ⊔ G.tensor.left S ⊓ G.tensor.right T') ≤
    (val T - val T') * (I.deg Y U S - I.deg Y U S') + (val S - val S') * (I.deg Z V T - I.deg Z V T') := by
  have := supermodular (G.tensor.lat Y Z) (I.mul U V) (S := G.tensor.left S' ⊓ G.tensor.right T)
    (T := G.tensor.left S ⊓ G.tensor.right T') (by fin_deg) (by fin_deg)
  rw [G.tensor.inf_inf_inf, inf_of_le_left hS.1, inf_of_le_right hT.1] at this
  linarith [deg_mul Y Z U V hS.2 hT.2, deg_mul Y Z U V hS.2 hT.3, deg_mul Y Z U V hS.3 hT.2, deg_mul Y Z U V hS.3 hT.3]

abbrev wide (Y : G.Lat) (U : I.Lat) : G.Sub → ℝ := I.deg ((G.rename even).lat Y) (I.rename even U)

theorem wide_left (Y : G.Lat) (U : I.Lat) (hS : S.FinDeg) : wide Y U (G.tensor.left S) = I.deg Y U S := G.left_eq ▸ deg_rename _ Y U hS

theorem wide_inf (Y : G.Lat) (U : I.Lat) (hS : S.FinDeg) (hC : C.DegGE 0) :
    wide Y U (G.tensor.left S ⊓ G.tensor.right C) = val C * I.deg Y U S := by
  rw [wide, ← G.lat_unit, ← I.mul_top, deg_mul _ _ _ _ hS hC.1, deg_of_loss (top_loss hC.1) (.refl hC.1), Lat.o_deg,
    (IsNeutral.deg_nonpos hC.1).antisymm hC.2, mul_zero, add_zero]

theorem wide_sup (Y : G.Lat) (U : I.Lat) (hS : S.FinDeg) (hC : C.DegGE 0) :
    wide Y U (G.tensor.left S ⊔ G.tensor.right C) = (1 - val C) * I.deg Y U S + wide Y U (G.tensor.right C) := by
  have h₁ := G.tensor.lat_deg_sup Y G.o hS hC.1
  have h₂ := I.loss_mul_sup hS hC.1 U ⊤
  have h₃ := wide_inf Y U hS hC
  have h₄ := wide_left Y U hS
  simp only [G.lat_unit, I.mul_top, Ideals.deg] at h₁ h₂ h₃ h₄ ⊢
  linarith

theorem deg_rename_inf {f g : ℕ ↪ ℕ} (ne : ∀ m n, f m ≠ g n) (Y : G.Lat) (U : I.Lat) (hS : S.FinDeg) (hC : C.DegGE 0) :
    I.deg ((G.rename f).lat Y) (I.rename f U) ((G.rename f).sub S ⊓ (G.rename g).sub C) = val C * I.deg Y U S := by
  rw [← wide_inf Y U hS hC, wide, ← deg_rename (join f g ne) ((G.rename even).lat Y) _ (by fin_deg)]
  simp [G.left_eq, G.right_eq, G.rename_rename_sub, G.rename_rename_lat, I.rename_rename]

theorem isDegree (r : I.Ray) (ht : 0 ≤ t) (hU : r t ≤ U) (Y : G.Lat) : IsDegree (I.deg Y U) where
  supermodular hS hT := supermodular Y U hS hT
  exists_le := Y.exists_deg_le.imp fun _ h S hS => (sub_le_self _ (loss_nonneg hS U)).trans (h S hS)
  isClosed c := IsSeqClosed.isClosed fun T S mem lim => by
    have hS := ((Y.isClosed_le_deg c).mem_of_tendsto lim (.of_forall fun n =>
      ⟨(mem n).1, (mem n).2.trans (sub_le_self _ (loss_nonneg (mem n).1 U))⟩)).1
    refine ⟨hS, le_of_forall_pos_le_add fun ε pos => ?_⟩
    have small := ((tendsto_const_nhds (x := S)).relVal lim).const_mul t
    rw [relVal_eq_zero_iff.2 le_rfl, mul_zero] at small
    have := ((Y.isClosed_le_deg (c + I.loss U S - ε)).mem_of_tendsto lim <| (small.eventually_lt_const pos).mono fun n lt => by
      obtain ⟨hT, le⟩ := mem n
      have := loss_sub_loss_mono (hS.inf hT) hS inf_le_left hU
      simp only [r.loss_eq ht hS, r.loss_eq ht (hS.inf hT), relVal, Ideals.deg] at this lt le
      exact ⟨hT, by linarith [I.loss_mono (hS.inf hT) hT inf_le_right U]⟩).2
    rw [Ideals.deg]; linarith

theorem exists_best (r : I.Ray) (desc : Descends G) (ht : 0 ≤ t) (hU : r t ≤ U) (Y : G.Lat) (le : FinLE S' S) (a : ℝ) :
    ∃ H : G.Sub, H.FinDeg ∧ S' ≤ H ∧ H ≤ S ∧ ∀ X : G.Sub, X.FinDeg → G.tensor.left S' ≤ X → X ≤ G.tensor.left S →
      wide Y U X - a * val X ≤ I.deg Y U H - a * val H := by
  have := isDegree r ht (r.rename_eq ht even ▸ OrderHomClass.mono (I.rename even) hU) ((G.rename even).lat Y)
  have ends : FinLE (G.tensor.left S') (G.tensor.left S) := G.left_eq ▸ (G.rename even).finLE le
  set H := harderNarasimhanStep (wide Y U) (G.tensor.left S') (G.tensor.left S) a
  have fH : H.FinDeg := finDeg_harderNarasimhanStep
  have best (X : G.Sub) (fX : X.FinDeg) (lo : G.tensor.left S' ≤ X) (hi : X ≤ G.tensor.left S) :
      wide Y U X - a * val X ≤ wide Y U H - a * val H := by
    linarith [le_slopeExcess (wide Y U) a fX lo hi, slopeExcess_eq_harderNarasimhanStep (wide Y U) ends a]
  obtain ⟨H', eq, fin⟩ := desc (S := H) fun f fix => by
    have same T : (G.rename f).sub (G.tensor.left T) = G.tensor.left T := by rw [G.left_eq, G.rename_rename_sub, fix]
    have hi : (G.rename f).sub H ≤ G.tensor.left S := (OrderHomClass.mono _ harderNarasimhanStep_le).trans (same S).le
    refine eq_of_le_of_val_le (SlopesGE.le_harderNarasimhanStep ⟨(same S').ge.trans (OrderHomClass.mono _ (le_harderNarasimhanStep ends)), ends.2, by fin_deg,
      fun {X} fX lo le => ?_⟩ hi) (by simp)
    have value := deg_rename f ((G.rename even).lat Y) (I.rename even U) fH
    rw [G.rename_rename_lat, I.rename_rename, fix] at value
    rw [Embedding.val_sub]
    linarith [best X fX lo (le.trans hi)]
  refine ⟨H', fin fH, (G.tensor.left_le_left _ _ (by simp)).1 (eq ▸ le_harderNarasimhanStep ends),
    (G.tensor.left_le_left _ _ (by simp)).1 (eq ▸ harderNarasimhanStep_le), ?_⟩
  simpa only [← eq, wide_left Y U (fin fH), Tensor.val_left, G.dim_eq, mul_one] using best

theorem val_of_isCompl {B : G.Sub} (compl : IsCompl B C) : val B = 1 - val C := by
  have := val_sup_add_val_inf B C
  simp only [compl.sup_eq_top, compl.inf_eq_bot, Bundle.val_top, Bundle.val_bot, G.dim_eq] at this
  linarith

theorem Excess.summand (e : Excess (I.deg Y U) S' S a h) (r : I.Ray) (desc : Descends G) (ht : 0 ≤ t) (hU : r t ≤ U) (le : FinLE S' S)
    {B : G.Sub} (compl : IsCompl B C) (hB : B.DegGE 0) (hC : C.DegGE 0) :
    Excess (wide Y U) (G.tensor.left S' ⊓ G.tensor.right C) (G.tensor.left S ⊓ G.tensor.right C) a (val C * h) := fun X fX lo hi => by
  obtain ⟨H, fH, loH, hiH, best⟩ := exists_best r desc ht hU Y le a
  have split T := G.tensor.left_inf_right_sup T C B
  simp only [compl.symm.sup_eq_top, map_top, inf_top_eq] at split
  have zero : X ⊓ (G.tensor.left H ⊓ G.tensor.right B) = ⊥ :=
    ((compl.symm.map G.tensor.right).disjoint.mono (hi.trans inf_le_right) inf_le_right).eq_bot
  have h₁ := best (X ⊔ G.tensor.left H ⊓ G.tensor.right B) (by fin_deg)
    ((split S').trans_le (sup_le_sup lo (inf_le_inf_right _ (G.tensor.left_mono loH))))
    ((split S).ge.trans' (sup_le_sup hi (inf_le_inf_right _ (G.tensor.left_mono hiH))))
  have h₂ : wide Y U X + wide Y U (G.tensor.left H ⊓ G.tensor.right B) ≤ wide Y U _ + wide Y U _ := supermodular _ _ fX (by fin_deg)
  have h₃ := val_sup_add_val_inf X (G.tensor.left H ⊓ G.tensor.right B)
  rw [zero, Bundle.val_bot, add_zero, G.tensor.val_inf, val_of_isCompl compl] at h₃
  rw [zero, wide_inf Y U fH hB, val_of_isCompl compl, show wide Y U ⊥ = 0 by simp [Ideals.deg]] at h₂
  rw [h₃] at h₁
  rw [wide_inf Y U le.2 hC, G.tensor.val_inf]
  linarith [mul_le_mul_of_nonneg_left (e H fH loH hiH) (CompleteMetricLattice.val_nonneg C)]

end FontaineMazurTheory.Local.NewPlaces.Slope
