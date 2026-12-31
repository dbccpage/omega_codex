import Gln.Reciprocity.FontaineMazur.Ground.Product.WeightLaw.LatticeJointLawsExist
import Gln.Reciprocity.FontaineMazur.Ground.Product.WeightLaw.Staircase
import Gln.Reciprocity.FontaineMazur.Ground.Product.DisjointFactorFiltrations
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Contact

noncomputable section

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice CatZeroCone EuclideanCone
open scoped NNReal ENNReal RealInnerProductSpace

namespace FontaineMazurTheory

variable {Λ : DepthSpace} {E F P : Bundle Λ}

instance (G : Ground Λ) (x : RealFiltration G.Sub) : IsProbabilityMeasure x.law :=
  x.isProbabilityMeasure_law G.dim_eq

theorem _root_.RealFiltration.monotone_step_sub {L : Type*} [CompleteMetricLattice L] (x : RealFiltration L)
    (a : ℝ) : Monotone fun b => x.step (a - b) := fun _ _ h => x.antitone_step (sub_le_sub_left h a)

@[simp] theorem Embedding.law_filt (e : Embedding E F) (x : RealFiltration E.Sub) : (e.filt x).law = x.law :=
  x.law_map _

theorem _root_.Monotone.integrable_lengthMod {μ : Measure ℝ} [IsFiniteMeasure μ] {S T : ℝ → E.Sub} {δ : Λ}
    (hS : Monotone S) (hT : Monotone T) : Integrable (fun b => lengthMod δ (S b) (T b)) μ := by
  have red {S : ℝ → E.Sub} (h : Monotone S) : Monotone fun b => (S b).red δ := fun _ _ le => Bundle.Sub.red_mono (h le) δ
  exact .of_mem_Icc 0 (lengthMod δ (⊤ : E.Sub) ⊥) ((val_mono.comp (red hS)).measurable.sub
    (val_mono.comp ((red hS).inf (red hT))).measurable).aemeasurable
    (.of_forall fun b => ⟨lengthMod_nonneg .., lengthMod_mono le_rfl le_top bot_le⟩)

namespace Tensor

variable (t : Tensor E F P) (x : RealFiltration E.Sub) (y : RealFiltration F.Sub) {S T : ℝ → E.Sub} {δ : Λ}

theorem law_inl : (t.inl x).law = ENNReal.ofReal F.dim • x.law := RealFiltration.law_eq _ fun a => by
  simp [x.law_Ici, mul_comm _ F.dim, ENNReal.ofReal_mul F.dim_nonneg]

theorem law_inr : (t.inr y).law = ENNReal.ofReal E.dim • y.law := t.swap.law_inl y

theorem law_sum : (t.sum x y).law = x.law.conv y.law :=
  RealFiltration.law_coneAdd_of_independent _ _ fun a b => by simp [RealFiltration.law_real_Ici]

theorem val_step_sum (a : ℝ) : val ((t.sum x y).step a) = ∫ b, val (x.step (a - b)) ∂y.law := by
  have meas : MeasurableSet ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Ici a) := measurable_add measurableSet_Ici
  rw [← RealFiltration.law_real_Ici, law_sum, Measure.conv, map_measureReal_apply measurable_add measurableSet_Ici,
    Measure.real, Measure.prod_apply_symm meas,
    ← integral_toReal (measurable_measure_prodMk_right meas).aemeasurable (.of_forall fun _ => measure_lt_top ..)]
  congr 1 with b
  rw [← x.law_real_Ici, ← preimage_add_const_Ici]; rfl

def along (S : ℝ → E.Sub) : P.Sub := ⨆ b, t.left (S b) ⊓ t.right (y.step b)

theorem le_along (S : ℝ → E.Sub) (b : ℝ) : t.left (S b) ⊓ t.right (y.step b) ≤ t.along y S :=
  le_iSup (fun b => t.left (S b) ⊓ t.right (y.step b)) b

theorem along_le (hS : Monotone S) (b : ℝ) : t.along y S ≤ t.left (S b) ⊔ t.right (y.step b) :=
  iSup_le fun c => (le_total c b).elim (fun h => inf_le_of_left_le (le_sup_of_le_left (t.left_mono (hS h))))
    fun h => inf_le_of_right_le (le_sup_of_le_right (t.right_mono (y.antitone_step h)))

theorem along_mono (h : ∀ b, S b ≤ T b) : t.along y S ≤ t.along y T :=
  iSup_mono fun b => inf_le_inf_right _ (t.left_mono (h b))

theorem val_along (hS : Monotone S) : val (t.along y S) = ∫ b, val (S b) ∂y.law :=
  Staircase.val_iSup (t.left_mono.comp hS) (t.right_mono.comp_antitone y.antitone_step) (val_mono.comp hS)
    (fun _ => ⟨val_nonneg _, val_le_mass _⟩) fun b c => by simp [y.law_real_Ici]

theorem along_const (X : E.Sub) : t.along y (fun _ => X) = t.left X :=
  eq_of_le_of_val_le (iSup_le fun _ => inf_le_left) <| by
    simp [t.val_along y monotone_const, y.law_real_univ, mass, mul_comm]

theorem step_sum_eq_along (a : ℝ) : (t.sum x y).step a = t.along y fun b => x.step (a - b) :=
  .symm <| eq_of_le_of_val_le (iSup_le fun b => by simpa using t.inf_le_step_sum x y (a - b) b) <| by
    rw [t.val_along y (x.monotone_step_sub a), val_step_sum]

theorem along_iSup {ι : Sort*} (S : ι → ℝ → E.Sub) :
    t.along y (fun b => ⨆ i, S i b) = ⨆ i, t.along y (S i) := by
  simp only [along, left_iSup_inf_right]; exact iSup_comm

theorem along_sup (S T : ℝ → E.Sub) : t.along y (fun b => S b ⊔ T b) = t.along y S ⊔ t.along y T := by
  simp only [along, left_sup_inf_right, iSup_sup_eq]

theorem along_inf (hS : Monotone S) (hT : Monotone T) :
    t.along y (fun b => S b ⊓ T b) = t.along y S ⊓ t.along y T := by
  refine eq_of_le_of_val_le (le_inf (t.along_mono y fun _ => inf_le_left) (t.along_mono y fun _ => inf_le_right)) ?_
  have sup : Monotone fun b => S b ⊔ T b := hS.sup hT
  have inf : Monotone fun b => S b ⊓ T b := hS.inf hT
  have h := val_sup_add_val_inf (t.along y S) (t.along y T)
  rw [t.val_along y hS, t.val_along y hT, ← integral_add hS.integrable_val hT.integrable_val] at h
  simp only [← val_sup_add_val_inf (S _)] at h
  rw [integral_add sup.integrable_val inf.integrable_val, ← t.val_along y sup, ← t.val_along y inf, along_sup] at h
  linarith

theorem relVal_along (hS : Monotone S) (hT : Monotone T) :
    relVal (t.along y S) (t.along y T) = ∫ b, relVal (S b) (T b) ∂y.law := by
  have inf : Monotone fun b => S b ⊓ T b := hS.inf hT
  rw [relVal, ← t.along_inf y hS hT, t.val_along y hS, t.val_along y inf,
    ← integral_sub hS.integrable_val inf.integrable_val]; rfl

theorem dist_along (hS : Monotone S) (hT : Monotone T) :
    dist (t.along y S) (t.along y T) = ∫ b, dist (S b) (T b) ∂y.law := by
  simp only [dist_eq_relVal_add_relVal, t.relVal_along y, hS, hT]
  exact (integral_add (hS.integrable_relVal hT) (hT.integrable_relVal hS)).symm

private theorem val_lat_inf_red (hδ : 0 ≤ δ) {Y : E.Lat} (h : Y ∈ Icc (-δ +ᵥ E.o) E.o) (T : F.Sub) :
    val (t.lat Y F.o ⊓ (t.right T).red δ) = -(size δ * P.dim) + (val Y + size δ * E.dim) * val T := by
  have mono : Monotone (t.lat · F.o) := .of_map_inf fun _ _ => t.inf_lat ..
  have vol : (t.lat Y F.o).vol (t.right T) = val Y * val T := by
    refine F.dense_finDeg.induction (P := fun T => (t.lat Y F.o).vol (t.right T) = val Y * val T) (fun T hT => ?_)
      (isClosed_eq (by fun_prop) (by fun_prop)) T
    have h₁ := t.lat_deg_inf Y F.o .top hT
    have h₂ := t.lat_deg_inf E.o F.o .top hT
    simp [Bundle.Lat.deg] at h₁ h₂
    linarith
  have := (t.right T).relVal_red_lat (δ := δ) (Y := t.lat Y F.o) (by simpa using mono h.1) (by simpa using mono h.2)
  rw [vol, relVal, Bundle.Sub.val_red hδ, t.val_right, inf_comm] at this
  linarith

theorem lengthMod_along (hδ : 0 ≤ δ) (hS : Monotone S) (hT : Monotone T) :
    lengthMod δ (t.along y S) (t.along y T) = ∫ b, lengthMod δ (S b) (T b) ∂y.law := by
  have mono : Monotone (t.lat · F.o) := .of_map_inf fun _ _ => t.inf_lat ..
  have red {S : ℝ → E.Sub} (h : Monotone S) : Monotone fun b => (S b).red δ := fun _ _ le => Bundle.Sub.red_mono (h le) δ
  have mem (X : E.Sub) : X.red δ ∈ Icc (-δ +ᵥ E.o) E.o := ⟨X.le_red δ, X.red_le_o hδ⟩
  have inf (X X' : E.Sub) : X.red δ ⊓ X'.red δ ∈ Icc (-δ +ᵥ E.o) E.o :=
    ⟨le_inf (mem X).1 (mem X').1, inf_le_of_left_le (mem X).2⟩
  have sup (X X' : E.Sub) : X.red δ ⊔ X'.red δ ∈ Icc (-δ +ᵥ E.o) E.o :=
    ⟨le_sup_of_le_left (mem X).1, sup_le (mem X).2 (mem X').2⟩
  have lower {Y : ℝ → E.Lat} (hY : Monotone Y) (mem : ∀ b, Y b ∈ Icc (-δ +ᵥ E.o) E.o) {W} :=
    Staircase.le_val (μ := y.law) (W := W) (C := size δ * E.dim) (s := fun b => t.lat (Y b) F.o)
      (r := fun c => (t.right (y.step c)).red δ) (f := fun b => val (Y b) + size δ * E.dim) (v := -(size δ * P.dim))
      (mono.comp hY) (fun _ _ h => Bundle.Sub.red_mono (t.right_mono (y.antitone_step h)) δ)
      ((val_mono.comp hY).add_const _)
      (fun b => ⟨by simpa [neg_le_iff_add_nonneg] using val_mono (mem b).1, by simpa using val_mono (mem b).2⟩)
      fun b c => by rw [t.val_lat_inf_red hδ (mem b), y.law_real_Ici]
  have base (S : ℝ → E.Sub) (b) : t.lat ((S b).red δ) F.o ⊓ (t.right (y.step b)).red δ ≤ (t.along y S).red δ := by
    refine le_trans (eq_of_le_of_val_le (le_inf ?_ (Bundle.Sub.red_mono inf_le_right δ)) ?_).ge
      (Bundle.Sub.red_mono (t.le_along y S b) δ)
    · exact (Bundle.Sub.red_mono inf_le_left δ).trans_eq (by simp [Bundle.Sub.red, ← t.cut_left])
    · simp only [t.val_lat_inf_red hδ (mem _), Bundle.Sub.val_red hδ, t.val_inf]; linarith
  have h₁ := lower (Y := fun b => (S b).red δ ⊓ (T b).red δ) ((red hS).inf (red hT)) (fun _ => inf ..) fun b =>
    le_trans (by rw [t.inf_lat, inf_inf_distrib_right]) (inf_le_inf (base S b) (base T b))
  have h₂ := lower (Y := fun b => (S b).red δ ⊔ (T b).red δ) ((red hS).sup (red hT)) (fun _ => sup ..) fun b =>
    le_trans (eq_of_le_of_val_le (sup_le (inf_le_inf_right _ (mono le_sup_left)) (inf_le_inf_right _ (mono le_sup_right))) (by
      rw [eq_sub_of_add_eq (val_sup_add_val_inf (_ ⊓ _) _), ← inf_inf_distrib_right, ← t.inf_lat]
      simp only [t.val_lat_inf_red hδ, mem, inf, sup, eq_sub_of_add_eq (val_sup_add_val_inf ((S b).red δ) _)]
      linarith)).ge (sup_le_sup (base S b) (base T b))
  have e₁ {B : Bundle Λ} (X X' : B.Sub) :
      val (X.red δ ⊓ X'.red δ) + size δ * B.dim = size δ * val X - lengthMod δ X X' := by
    rw [lengthMod, relVal, X.val_red hδ]; ring
  have e₂ {B : Bundle Λ} (X X' : B.Sub) :
      val (X.red δ ⊔ X'.red δ) + size δ * B.dim = size δ * val X' + lengthMod δ X X' := by
    rw [lengthMod, relVal_eq_val_sup_sub, X'.val_red hδ]; ring
  simp only [neg_add_le_iff_le_add', e₁, e₂] at h₁ h₂
  rw [integral_sub (hS.integrable_val.const_mul _) (hS.integrable_lengthMod hT), integral_const_mul,
    t.val_along y hS] at h₁
  rw [integral_add (hT.integrable_val.const_mul _) (hS.integrable_lengthMod hT), integral_const_mul,
    t.val_along y hT] at h₂
  linarith

theorem contact_along (hδ : 0 ≤ δ) (hS : Monotone S) (hT : Monotone T) :
    contact δ (t.along y S) (t.along y T) = ∫ b, contact δ (S b) (T b) ∂y.law := by
  rw [contact, t.relVal_along y hS hT, t.lengthMod_along y hδ hS hT, ← integral_const_mul,
    ← integral_sub ((hS.integrable_relVal hT).const_mul _) (hS.integrable_lengthMod hT)]; rfl

end Tensor

namespace Ground

variable {ι : Type*} [Countable ι] {G : Ground Λ}

theorem FiltOn.law_coneAdd {s : Set ι} {x y : RealFiltration G.Sub} (hx : G.FiltOn s x) (hy : G.FiltOn sᶜ y) :
    (x ∔ y).law = x.law.conv y.law :=
  x.law_coneAdd_of_independent y fun a b => by simp only [(hx a).val_inf (hy b), RealFiltration.law_real_Ici]

theorem charFun_law_copySum (s : Finset ι) (x : ι → RealFiltration G.Sub) (θ : ℝ) :
    charFun (G.copySum s x).law θ = ∏ i ∈ s, charFun (x i).law θ := by
  refine (coneSum_induction_on (u := fun i => (G.copy i).filt (x i))
    (P := fun u z => G.FiltOn (u : Set ι) z ∧ charFun z.law θ = ∏ i ∈ u, charFun (x i).law θ) s
    ⟨filtOn_zero, by simp [← RealFiltration.const_zero, RealFiltration.law_const, mass]⟩ fun i _ u hi z h => ?_).2
  have on {s : Set ι} (h : i ∈ s) : G.FiltOn s ((G.copy i).filt (x i)) := fun _ => G.on_copy h _
  refine ⟨(on (by simp)).coneAdd (h.1.mono (by simp)), ?_⟩
  rw [coneAdd_comm, h.1.law_coneAdd (on hi), charFun_conv, h.2, Embedding.law_filt, Finset.prod_cons, mul_comm]

end Ground

end FontaineMazurTheory
