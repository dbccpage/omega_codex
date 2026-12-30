import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Degree
import Gln.Reciprocity.FontaineMazur.Ground.Slope.LatticeHarderNarasimhan
import Gln.Reciprocity.FontaineMazur.Ground.Product.Subspaces
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.BarycentreSum

noncomputable section

open MetricLattice RealFiltration

namespace FontaineMazurTheory.Fibres

open Bundle

variable {Λ : DepthSpace} {S W Q : Bundle Λ} {ι : Type*} {s : Finset ι} {d : ι → Λ} {δ η : Λ}

section Meet

variable {Y : ι → W.Lat}

def meet (s : Finset ι) (Y : ι → W.Lat) : W.Lat := s.fold (· ⊓ ·) W.o Y

@[simp] theorem meet_empty : meet ∅ Y = W.o := rfl

theorem meet_cons {i : ι} (h : i ∉ s) : meet (s.cons i h) Y = Y i ⊓ meet s Y := Finset.fold_cons h

theorem le_meet_iff {Z : W.Lat} : Z ≤ meet s Y ↔ Z ≤ W.o ∧ ∀ i ∈ s, Z ≤ Y i :=
  Finset.fold_op_rel_iff_and (r := (· ≤ ·)) le_inf_iff

theorem meet_le_o : meet s Y ≤ W.o := (le_meet_iff.1 le_rfl).1

theorem vadd_le_meet (hd : ∀ i ∈ s, 0 ≤ d i) (h : ∀ i ∈ s, -d i +ᵥ W.o ≤ Y i) :
    -(∑ i ∈ s, d i) +ᵥ W.o ≤ meet s Y :=
  le_meet_iff.2 ⟨Lat.neg_vadd_le (Finset.sum_nonneg hd) _, fun i hi =>
    (Lat.vadd_le_vadd (neg_le_neg (Finset.single_le_sum hd hi)) le_rfl).trans (h i hi)⟩

theorem vol_inf_of_disjoint {Y Z : W.Lat} (disj : δ ⊓ η = 0) (geY : -δ +ᵥ W.o ≤ Y) (leY : Y ≤ W.o)
    (geZ : -η +ᵥ W.o ≤ Z) (leZ : Z ≤ W.o) (X : W.Sub) : (Y ⊓ Z).vol X = Y.vol X + Z.vol X := by
  obtain ⟨Δ, h₁, h₂, h₃⟩ := ((Y ⊓ Z).eventually_vol_eq.and (Y.eventually_vol_eq.and Z.eventually_vol_eq)).exists
  have sup : X.window Δ ⊓ Y ⊔ X.window Δ ⊓ Z = X.window Δ ⊓ W.o := by
    refine le_antisymm (sup_le (inf_le_inf_left _ leY) (inf_le_inf_left _ leZ)) ?_
    have := Lat.inf_sup_vadd (X.window Δ) W.o (-δ) (-η)
    rw [← neg_inf, disj, neg_zero, zero_vadd] at this
    rw [this]; gcongr
  have := val_sup_add_val_inf (X.window Δ ⊓ Y) (X.window Δ ⊓ Z)
  rw [sup, ← inf_inf_distrib_left] at this
  rw [h₁, h₂, h₃]; linarith

theorem vol_meet (apart : Depth.Apart s d) (ge : ∀ i ∈ s, -d i +ᵥ W.o ≤ Y i) (le : ∀ i ∈ s, Y i ≤ W.o)
    (X : W.Sub) : (meet s Y).vol X = ∑ i ∈ s, (Y i).vol X := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.forall_mem_cons] at ge le
    have sub := Finset.subset_cons hi
    rw [meet_cons, Finset.sum_cons, ← ih (apart.subset sub) ge.2 le.2]
    exact vol_inf_of_disjoint (apart.inf_sum (Finset.mem_cons_self _ _) sub hi) ge.1 le.1
      (vadd_le_meet (apart.subset sub).nonneg ge.2) meet_le_o X

theorem isBounded_of_le {y : RealFiltration W.Sub} {R : ℝ} (hR : 0 ≤ R) (ge : const (-R) ≤ y)
    (le : y ≤ const 0) : y.IsBounded R := ⟨ge, le.trans (translate_le_translate le_rfl hR)⟩

theorem isBounded_translate {y : RealFiltration W.Sub} {R : ℝ} (h : y.IsBounded R) (c : ℝ) :
    (y.translate c).IsBounded (R + |c|) :=
  IsInterleaved.trans ⟨translate_le_translate le_rfl (neg_abs_le c),
    translate_le_translate le_rfl (le_abs_self c)⟩ h

theorem filtLat_le_o {y : RealFiltration W.Sub} {R : ℝ} (hδ : 0 ≤ δ) (h : y.IsBounded R)
    (le : y ≤ const 0) : filtLat δ y ≤ W.o :=
  (filtLat_mono hδ h (isInterleaved_self 0 le_rfl) (le.trans const_zero.le)).trans (filtLat_zero hδ).le

theorem barycentre_eq_harderNarasimhan_meet [W.IsNeutral] {y : ι → RealFiltration W.Sub} {R : ℝ} (apart : Depth.Apart s d)
    (hR : 0 ≤ R) (bounded : ∀ i ∈ s, (y i).IsBounded R) (le : ∀ i ∈ s, y i ≤ const 0) :
    barycentre s d y = (meet s fun i => filtLat (d i) (y i)).hn := by
  have vol := vol_meet (Y := fun i => filtLat (d i) (y i)) (apart.smul fun _ _ => hR)
    (fun i hi => (boundedBy_filtLat (apart.nonneg i hi) (bounded i hi) hR).ge)
    fun i hi => filtLat_le_o (apart.nonneg i hi) (bounded i hi) (le i hi)
  refine IsBarycentre.barycentre_eq ?_
  convert Lat.isBarycentre_harderNarasimhan (meet s fun i => filtLat (d i) (y i)) using 1
  ext x
  rw [Finset.sum_congr rfl fun i hi => pairing_eq_lovasz_vol (apart.nonneg i hi) (bounded i hi) x]
  unfold lovasz
  rw [← MeasureTheory.integral_finsetSum _ fun i _ =>
    x.integrable_layerCakeIntegrand (Lat.exists_lipschitzWith_vol _).choose_spec]
  simp only [layerCakeIntegrand, vol, Finset.sum_sub_distrib]

end Meet

variable (τ : Tensor S W Q) {M M' : Q.Sub} {A B : S.Sub} {Y Z : W.Lat}

theorem lat_mono (X : S.Lat) : Monotone (τ.lat X) := .of_map_inf (τ.lat_inf X)

theorem lat_sup (Y Z : W.Lat) : τ.lat S.o (Y ⊔ Z) = τ.lat S.o Y ⊔ τ.lat S.o Z := by
  refine (eq_of_le_of_val_le ((lat_mono τ _).le_map_sup Y Z) ?_).symm
  have := val_sup_add_val_inf (τ.lat S.o Y) (τ.lat S.o Z)
  simp only [← τ.lat_inf, τ.val_lat] at this ⊢
  linear_combination S.dim * val_sup_add_val_inf Y Z - this

theorem continuous_lat : Continuous (τ.lat S.o) :=
  (lipschitzWith_of_val_sub_le (lat_mono τ _) (C := S.dim) fun a b _ => by simp [mul_sub]).continuous

theorem vol_left (Y : W.Lat) (B : S.Sub) : (τ.lat S.o Y).vol (τ.left B) = val B * val Y := by
  refine congrFun (Continuous.ext_on S.dense_finDeg (f := fun B => (τ.lat S.o Y).vol (τ.left B))
    (g := fun B => val B * val Y) (by fun_prop) (by fun_prop) fun B hB => ?_) B
  have h₁ := τ.lat_deg_inf S.o Y hB Sub.FinDeg.top
  have h₂ := τ.lat_deg_inf S.o W.o hB Sub.FinDeg.top
  simp only [Lat.deg, map_top, inf_top_eq, τ.lat_o, Lat.o_vol, Lat.vol_top, val_o] at h₁ h₂ ⊢
  linarith

theorem red_right (δ : Λ) (X : W.Sub) : (τ.right X).red δ = τ.lat S.o (X.red δ) := by
  simp [Sub.red, ← τ.cut_right]

def Maps (M : Q.Sub) (B : S.Sub) (Y : W.Lat) : Prop := MapsInto M Q.o (τ.left B) (τ.lat S.o Y)

theorem maps_o : Maps τ M B W.o := mapsInto_of_lat_le τ.lat_o.ge _ _

theorem isClosed_maps (M : Q.Sub) (B : S.Sub) : IsClosed {Y | Maps τ M B Y} := by
  simp only [Maps, ← mapLength_nonpos_iff]
  have := continuous_lat τ
  exact isClosed_le (by fun_prop) continuous_const

variable {τ}

theorem Maps.mono (h : Maps τ M B Y) (le : Y ≤ Z) : Maps τ M B Z :=
  MapsInto.mono h le_rfl le_rfl le_rfl (lat_mono τ _ le)

theorem Maps.mono_vadd (h : Maps τ M B (δ +ᵥ Y)) (le : δ ≤ η) : Maps τ M B (η +ᵥ Y) :=
  h.mono (Lat.vadd_le_vadd le le_rfl)

theorem cut_left_inf {X : W.Lat} (hY : Y ≤ X) (hZ : Z ≤ X) (B : S.Sub) :
    (τ.left B).cut (τ.lat S.o X) (τ.lat S.o (Y ⊓ Z)) =
      (τ.left B).cut (τ.lat S.o X) (τ.lat S.o Y) ⊓ (τ.left B).cut (τ.lat S.o X) (τ.lat S.o Z) := by
  let F (Y : W.Lat) := (τ.left B).cut (τ.lat S.o X) (τ.lat S.o Y)
  have mono : Monotone F := fun _ _ h => Sub.cut_mono le_rfl le_rfl (lat_mono τ _ h)
  have v {Y} (h : Y ≤ X) : val (F Y) = S.dim * val Y + val B * (val X - val Y) := by
    simp only [F, Sub.val_cut, ← τ.lat_inf, inf_of_le_right h, vol_left, τ.val_lat, val_o]; ring
  have sup : F (Y ⊔ Z) ≤ F Y ⊔ F Z := by
    simp only [F, lat_sup, ← Sub.cut_sup]
    exact sup_le_sup_left (Sub.le_cut _ _ _) _
  refine eq_of_le_of_val_le (a := F (Y ⊓ Z)) (b := F Y ⊓ F Z) (mono.map_inf_le Y Z) ?_
  linear_combination val_sup_add_val_inf (F Y) (F Z) + val_mono sup + v hY + v hZ - v (sup_le hY hZ) -
    v (inf_le_of_left_le (b := Z) hY) - (S.dim - val B) * val_sup_add_val_inf Y Z

theorem Maps.inf (hY : Maps τ M B Y) (hZ : Maps τ M B Z) : Maps τ M B (Y ⊓ Z) := by
  have iff {X} (ge : Y ⊓ Z ≤ X) (le : X ≤ Y ⊔ Z) : Maps τ M B X ↔
      M.cut Q.o (τ.lat S.o (Y ⊓ Z)) ≤ (τ.left B).cut (τ.lat S.o (Y ⊔ Z ⊔ W.o)) (τ.lat S.o X) :=
    mapsInto_iff (lat_mono τ _ ge) (τ.lat_o.ge.trans (lat_mono τ _ le_sup_right))
      (lat_mono τ _ (le_sup_of_le_left le))
  rw [iff le_rfl inf_le_sup, cut_left_inf (le_sup_of_le_left le_sup_left) (le_sup_of_le_left le_sup_right)]
  exact le_inf ((iff inf_le_left le_sup_left).1 hY) ((iff inf_le_right le_sup_right).1 hZ)

theorem Maps.vadd_inf (hY : Maps τ M B (δ +ᵥ Y)) (hZ : Maps τ M B (δ +ᵥ Z)) :
    Maps τ M B (δ +ᵥ (Y ⊓ Z)) := Lat.vadd_inf δ Y Z ▸ hY.inf hZ

theorem maps_vadd_meet {Y : ι → W.Lat} (hδ : 0 ≤ δ) (h : ∀ i ∈ s, Maps τ M B (δ +ᵥ Y i)) :
    Maps τ M B (δ +ᵥ meet s Y) := by
  induction s using Finset.cons_induction with
  | empty => exact (maps_o τ).mono (Lat.le_vadd hδ _)
  | cons i s hi ih =>
    rw [Finset.forall_mem_cons] at h
    rw [meet_cons]
    exact h.1.vadd_inf (ih h.2)

theorem maps_sum_meet {Y : ι → W.Lat} {a : ℝ} (ha : 0 ≤ a) (hd : ∀ i ∈ s, 0 ≤ d i)
    (h : ∀ i ∈ s, Maps τ M B (a • d i +ᵥ Y i)) : Maps τ M B (a • (∑ i ∈ s, d i) +ᵥ meet s Y) :=
  maps_vadd_meet (smul_nonneg ha (Finset.sum_nonneg hd)) fun i hi =>
    (h i hi).mono_vadd (smul_le_smul_of_nonneg_left (Finset.single_le_sum hd hi) ha)

theorem maps_red {X : W.Sub} (hδ : 0 ≤ δ) (h : M ≤ τ.left A ⊔ τ.right X) (le : A.red δ ≤ B.red δ) :
    Maps τ M B (X.red δ) := by
  have zero : contact δ (τ.left A) (τ.right X) = 0 := by
    have := Sub.red_vol hδ (τ.left A) (τ.right X)
    rw [red_right, vol_left, Sub.val_red hδ] at this
    rw [contact, relVal, τ.val_inf, τ.val_left]; linarith
  have le' : (τ.left A).red δ ≤ (τ.left B).red δ :=
    (red_right τ.swap δ A).trans_le ((lat_mono τ.swap _ le).trans (red_right τ.swap δ B).ge)
  rw [Maps, ← red_right, mapsInto_iff (Sub.le_red δ _) le_rfl (Sub.red_le_o hδ _)]
  refine (Sub.red_mono h δ).trans ?_
  rw [(contact_eq_zero_iff_sup hδ).1 zero]
  exact sup_le (le'.trans (Sub.cut_mono le_rfl le_rfl (Sub.le_red δ _))) (Sub.le_cut _ _ _)

theorem maps_filtLat {y : RealFiltration W.Sub} {R : ℝ} (hδ : 0 ≤ δ) (hy : y.IsBounded R)
    (h : ∀ a ≥ (0 : ℝ), Maps τ M B ((y.step (-a)).red (a • δ))) : Maps τ M B (filtLat δ y) := by
  have mem : W.o ∈ Set.Ici (filtLat δ y ⊓ W.o) ∩ {Y | Maps τ M B Y} := ⟨inf_le_right, maps_o τ⟩
  obtain ⟨G, hG, least⟩ := Lat.exists_isGLB_mem_closure ⟨_, mem⟩ ⟨_, fun _ h => h.1⟩
    fun Y hY Z hZ => ⟨Y ⊓ Z, ⟨le_inf hY.1 hZ.1, hY.2.inf hZ.2⟩, inf_le_left, inf_le_right⟩
  rw [(isClosed_Ici.inter (isClosed_maps τ M B)).closure_eq] at hG
  refine Maps.mono hG.2 ((le_filtLat_iff hδ hy).2 fun a => ?_)
  rcases le_total 0 a with ha | ha
  · exact ((least.1 mem).trans (Lat.le_vadd (smul_nonneg ha hδ) _)).trans (Sub.le_cut _ _ _)
  have maps := h (-a) (by linarith)
  rw [Sub.red, neg_neg, neg_smul, neg_neg] at maps
  have le_o : a • δ +ᵥ W.o ≤ W.o := by
    simpa using Lat.neg_vadd_le (smul_nonneg (neg_nonneg.2 ha) hδ) W.o
  have : G ≤ (y.step a).cut W.o (a • δ +ᵥ W.o) := least.1 ⟨by
    refine (inf_le_inf_right _ ((le_filtLat_iff hδ hy).1 le_rfl a)).trans ?_
    rw [Sub.cut_inf _ _ le_o]
    exact Sub.cut_mono le_rfl inf_le_right le_rfl, maps⟩
  refine (le_inf this (le_sup_left (b := a • δ +ᵥ W.o))).trans ?_
  rw [Sub.cut_inf _ _ le_sup_right]
  exact Sub.cut_mono le_rfl inf_le_right le_rfl

theorem le_sup_step {y : RealFiltration W.Sub} {a c : ℝ} (h : M ≤ τ.left B ⊔ τ.right (y.step a))
    (le : c ≤ a) : M ≤ τ.left B ⊔ τ.right (y.step c) :=
  h.trans (sup_le_sup_left (τ.right_mono (y.antitone_step le)) _)

theorem Maps.le_left_sup_right_step_harderNarasimhan [W.IsNeutral] {a c : ℝ} (h : Maps τ M B Y) (le : M ≤ τ.left A)
    (hM : SlopesGE Sub.deg ⊥ M a) (hA : SlopesLE Sub.deg B A c) :
    M ≤ τ.left B ⊔ τ.right (Y.hn.step (a - c)) := by
  have m := Morphism.of_relVal_cut_le (relVal_nonpos_iff.2 h)
  rw [Lat.o_deg] at m
  have h₁ := m.le_harderNarasimhanStep hM ⟨τ.left_mono hA.le, by fin_deg, by fin_deg⟩ bot_le le
  have h₂ := τ.harderNarasimhanStep_le_of_slopesLE Y.deg hA .bot_top a
  simp only [map_top, inf_top_eq, map_bot, inf_bot_eq, sup_bot_eq, add_zero] at h₁ h₂
  exact h₁.trans (h₂.trans (sup_le_sup_left inf_le_right _))

end FontaineMazurTheory.Fibres
