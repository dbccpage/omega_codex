import Gln.Reciprocity.FontaineMazur.Ground.Product.Defs

noncomputable section

open Filter hiding map_sup map_inf
open Topology Set MetricLattice CompleteMetricLattice

namespace FontaineMazurTheory

section Distributes

variable {L : Type*} [Lattice L] [ValuedLattice L] {a a' b c : L}

def Distributes (a b c : L) : Prop :=
  val (a ⊔ b ⊔ c) = val a + val b + val c - val (a ⊓ b) - val (a ⊓ c) - val (b ⊓ c) + val (a ⊓ b ⊓ c)

theorem distributes_iff_val :
    Distributes a b c ↔ val (a ⊓ (b ⊔ c)) + val (a ⊓ (b ⊓ c)) = val (a ⊓ b) + val (a ⊓ c) := by
  rw [Distributes, sup_assoc, inf_assoc]
  constructor <;> intro h <;> linarith [val_sup_add_val_inf a (b ⊔ c), val_sup_add_val_inf b c]

theorem distributes_iff : Distributes a b c ↔ a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c := by
  have := val_sup_add_val_inf (a ⊓ b) (a ⊓ c)
  rw [← inf_inf_distrib_left] at this
  rw [distributes_iff_val]
  exact ⟨fun h => (eq_of_le_of_val_le le_inf_sup (by linarith)).symm, fun h => h ▸ this⟩

namespace Distributes

variable (h : Distributes a b c)
include h

theorem swap : Distributes b a c := by
  unfold Distributes at *; rw [sup_comm b, inf_comm b a]; linarith

theorem swap_right : Distributes a c b := by
  unfold Distributes at *; rw [sup_right_comm, inf_right_comm, inf_comm c b]; linarith

theorem rotate : Distributes b c a := h.swap.swap_right

theorem inf_sup : a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c := distributes_iff.1 h

theorem sup_inf : a ⊔ b ⊓ c = (a ⊔ b) ⊓ (a ⊔ c) := by
  have := val_sup_add_val_inf (a ⊔ b) (a ⊔ c)
  rw [← sup_sup_distrib_left] at this
  rw [Distributes, sup_assoc, inf_assoc] at h
  exact eq_of_le_of_val_le sup_inf_le (by
    linarith [val_sup_add_val_inf a b, val_sup_add_val_inf a c, val_sup_add_val_inf a (b ⊓ c)])

theorem inf_inf_sup (le : a ≤ a') : a' ⊓ b ⊓ (a ⊔ c) = a ⊓ b ⊔ a' ⊓ (b ⊓ c) := by
  rw [inf_assoc, h.swap.inf_sup, inf_comm a', sup_inf_assoc_of_le _ (inf_le_right.trans le)]
  ac_rfl

theorem relVal_inf_sup (le : a ≤ a') : relVal (a' ⊓ b) (a ⊔ c) =
    val (a' ⊓ b) - val (a ⊓ b) - val (a' ⊓ (b ⊓ c)) + val (a ⊓ (b ⊓ c)) := by
  have := val_sup_add_val_inf (a ⊓ b) (a' ⊓ (b ⊓ c))
  rw [inf_inf_inf_comm, inf_of_le_left le, inf_left_idem] at this
  rw [relVal, h.inf_inf_sup le]; linarith

end Distributes

end Distributes

section Closed

variable {L : Type*} [CompleteMetricLattice L] {K : Set L} {ι : Sort*} {a : ι → L}

theorem _root_.SupClosed.iSup_mem_of_isClosed (sup : SupClosed K) (closed : IsClosed K) (bot : ⊥ ∈ K)
    (h : ∀ i, a i ∈ K) : ⨆ i, a i ∈ K := by
  have mono : Monotone fun s : Finset (PLift ι) => s.sup fun i => a i.down := fun _ _ h => Finset.sup_mono h
  have e : ⨆ s : Finset (PLift ι), s.sup (fun i => a i.down) = ⨆ i, a i := by
    simp only [Finset.sup_eq_iSup]; exact (iSup_eq_iSup_finset' a).symm
  exact closed.mem_of_tendsto (e ▸ tendsto_atTop_iSup mono) (.of_forall fun s =>
    Finset.sup_induction (p := (· ∈ K)) bot (fun _ h _ => fun h' => sup h h') fun i _ => h _)

theorem _root_.InfClosed.iInf_mem_of_isClosed (inf : InfClosed K) (closed : IsClosed K) (top : ⊤ ∈ K)
    (h : ∀ i, a i ∈ K) : ⨅ i, a i ∈ K := by
  have anti : Antitone fun s : Finset (PLift ι) => s.inf fun i => a i.down := fun _ _ h => Finset.inf_mono h
  have e : ⨅ s : Finset (PLift ι), s.inf (fun i => a i.down) = ⨅ i, a i := by
    simp only [Finset.inf_eq_iInf]; exact (iInf_eq_iInf_finset' a).symm
  exact closed.mem_of_tendsto (e ▸ tendsto_atTop_iInf anti) (.of_forall fun s =>
    Finset.inf_induction (p := (· ∈ K)) top (fun _ h _ => fun h' => inf h h') fun i _ => h _)

end Closed

variable {Λ : DepthSpace} {E F P : Bundle Λ} {ι : Sort*}

namespace Embedding

variable (e : Embedding E F) (S T : E.Sub)

@[simp] theorem dist_sub : dist (e.sub S) (e.sub T) = dist S T := by simp [dist_eq_relVal_add_relVal]

@[simp] theorem dist_lat (Y Z : E.Lat) : dist (e.lat Y) (e.lat Z) = dist Y Z := by
  simp [dist_eq_relVal_add_relVal]

theorem isometry_sub : Isometry e.sub := .of_dist_eq e.dist_sub

theorem isometry_lat : Isometry e.lat := .of_dist_eq e.dist_lat

@[fun_prop] theorem continuous_sub : Continuous e.sub := e.isometry_sub.continuous

@[fun_prop] theorem continuous_lat : Continuous e.lat := e.isometry_lat.continuous

@[simp] theorem sub_le_sub {S T : E.Sub} : e.sub S ≤ e.sub T ↔ S ≤ T := by
  rw [← relVal_eq_zero_iff, relVal_sub, relVal_eq_zero_iff]

@[simp] theorem lat_le_lat {Y Z : E.Lat} : e.lat Y ≤ e.lat Z ↔ Y ≤ Z := by
  rw [← relVal_eq_zero_iff, relVal_lat, relVal_eq_zero_iff]

theorem sub_iSup (S : ι → E.Sub) : e.sub (⨆ i, S i) = ⨆ i, e.sub (S i) := IsDimensionScalingReading.map_iSup e.sub S

theorem sub_iInf (S : ι → E.Sub) : e.sub (⨅ i, S i) = ⨅ i, e.sub (S i) := IsDimensionScalingReading.map_iInf e.sub S

end Embedding

namespace Tensor

variable (t : Tensor E F P) (S S' : E.Sub) (T T' : F.Sub)

@[simp] theorem relVal_left : relVal (t.left S) (t.left S') = relVal S S' * F.dim :=
  (IsDimensionScalingReading.relVal_map t.left S S').trans (mul_comm ..)

@[simp] theorem relVal_right : relVal (t.right T) (t.right T') = E.dim * relVal T T' :=
  IsDimensionScalingReading.relVal_map t.right T T'

@[simp] theorem dist_left : dist (t.left S) (t.left S') = dist S S' * F.dim :=
  (IsDimensionScalingReading.dist_map t.left S S').trans (mul_comm ..)

@[simp] theorem dist_right : dist (t.right T) (t.right T') = E.dim * dist T T' :=
  IsDimensionScalingReading.dist_map t.right T T'

@[fun_prop] theorem continuous_left : Continuous t.left := IsDimensionScalingReading.continuous t.left

@[fun_prop] theorem continuous_right : Continuous t.right := IsDimensionScalingReading.continuous t.right

theorem left_mono : Monotone t.left := OrderHomClass.mono t.left

theorem right_mono : Monotone t.right := OrderHomClass.mono t.right

theorem left_iSup (S : ι → E.Sub) : t.left (⨆ i, S i) = ⨆ i, t.left (S i) := IsDimensionScalingReading.map_iSup t.left S

theorem left_iInf (S : ι → E.Sub) : t.left (⨅ i, S i) = ⨅ i, t.left (S i) := IsDimensionScalingReading.map_iInf t.left S

theorem right_iSup (T : ι → F.Sub) : t.right (⨆ i, T i) = ⨆ i, t.right (T i) := t.swap.left_iSup T

theorem right_iInf (T : ι → F.Sub) : t.right (⨅ i, T i) = ⨅ i, t.right (T i) := t.swap.left_iInf T

@[simp] theorem val_right_inf_left : val (t.right T ⊓ t.left S) = val S * val T := by rw [inf_comm, val_inf]

theorem val_sup : val (t.left S ⊔ t.right T) = val S * F.dim + E.dim * val T - val S * val T := by
  have := val_sup_add_val_inf (t.left S) (t.right T)
  simp at this; linarith

theorem dim_sub_val_sup : P.dim - val (t.left S ⊔ t.right T) = (E.dim - val S) * (F.dim - val T) := by
  rw [val_sup, t.dim_eq]; ring

theorem distributes_left : Distributes (t.left S) (t.right T) (t.right T') := by
  rw [distributes_iff_val, ← map_sup, ← map_inf]
  simp only [val_inf, ← mul_add, val_sup_add_val_inf]

theorem distributes_right : Distributes (t.right T) (t.left S) (t.left S') := t.swap.distributes_left T S S'

theorem left_inf_right_sup : t.left S ⊓ t.right (T ⊔ T') = t.left S ⊓ t.right T ⊔ t.left S ⊓ t.right T' := by
  rw [map_sup, (t.distributes_left ..).inf_sup]

theorem left_sup_inf_right : t.left (S ⊔ S') ⊓ t.right T = t.left S ⊓ t.right T ⊔ t.left S' ⊓ t.right T := by
  simpa only [swap_left, swap_right, inf_comm] using t.swap.left_inf_right_sup T S S'

theorem left_sup_right_inf :
    t.left S ⊔ t.right (T ⊓ T') = (t.left S ⊔ t.right T) ⊓ (t.left S ⊔ t.right T') := by
  rw [map_inf, (t.distributes_left ..).sup_inf]

theorem left_inf_sup_right :
    t.left (S ⊓ S') ⊔ t.right T = (t.left S ⊔ t.right T) ⊓ (t.left S' ⊔ t.right T) := by
  simpa only [swap_left, swap_right, sup_comm] using t.swap.left_sup_right_inf T S S'

theorem left_inf_sup : t.left S ⊓ (t.left S' ⊔ t.right T) = t.left (S ⊓ S') ⊔ t.left S ⊓ t.right T := by
  rw [map_inf, (t.distributes_right ..).rotate.inf_sup]

theorem right_inf_sup : t.right T ⊓ (t.left S ⊔ t.right T') = t.left S ⊓ t.right T ⊔ t.right (T ⊓ T') := by
  rw [map_inf, (t.distributes_left ..).swap.inf_sup, inf_comm]

theorem left_sup_inf : t.left S' ⊔ t.left S ⊓ t.right T = t.left (S' ⊔ S) ⊓ (t.left S' ⊔ t.right T) := by
  rw [map_sup, (t.distributes_right ..).rotate.sup_inf]

theorem left_inf_sup_eq : t.left S ⊓ (t.left S' ⊔ t.right T) = t.left S ⊓ (t.left (S ⊓ S') ⊔ t.right T) := by
  rw [left_inf_sup, left_inf_sup, inf_left_idem]

theorem inf_inf_sup : t.left S ⊓ t.right T ⊓ (t.left S' ⊔ t.right T') =
    t.left (S ⊓ S') ⊓ t.right T ⊔ t.left S ⊓ t.right (T ⊓ T') := by
  rw [inf_right_comm, left_inf_sup_eq, inf_right_comm,
    (t.distributes_left ..).inf_inf_sup (t.left_mono inf_le_left), map_inf t.right]

theorem inf_inf_inf : t.left S ⊓ t.right T ⊓ (t.left S' ⊓ t.right T') = t.left (S ⊓ S') ⊓ t.right (T ⊓ T') := by
  rw [map_inf, map_inf, inf_inf_inf_comm]

theorem sup_sup_sup : t.left S ⊔ t.right T ⊔ (t.left S' ⊔ t.right T') = t.left (S ⊔ S') ⊔ t.right (T ⊔ T') := by
  rw [map_sup, map_sup, sup_sup_sup_comm]

theorem val_inf_sup_inf : val (t.left S ⊓ t.right T ⊔ t.left S' ⊓ t.right T') =
    val S * val T + val S' * val T' - val (S ⊓ S') * val (T ⊓ T') := by
  have := val_sup_add_val_inf (t.left S ⊓ t.right T) (t.left S' ⊓ t.right T')
  simp only [inf_inf_inf, val_inf] at this; linarith

theorem relVal_inf_sup : relVal (t.left S ⊓ t.right T) (t.left S' ⊔ t.right T') = relVal S S' * relVal T T' := by
  rw [relVal, inf_inf_sup, val_inf_sup_inf, val_inf, inf_left_idem, inf_of_le_left (inf_le_left (b := S')),
    relVal, relVal]
  ring

theorem inf_le_sup_iff : t.left S ⊓ t.right T ≤ t.left S' ⊔ t.right T' ↔ S ≤ S' ∨ T ≤ T' := by
  rw [← relVal_eq_zero_iff, relVal_inf_sup, mul_eq_zero, relVal_eq_zero_iff, relVal_eq_zero_iff]

theorem left_le_left (h : 0 < F.dim) : t.left S ≤ t.left S' ↔ S ≤ S' := by
  rw [← relVal_eq_zero_iff, relVal_left, mul_eq_zero, or_iff_left h.ne', relVal_eq_zero_iff]

theorem right_le_right (h : 0 < E.dim) : t.right T ≤ t.right T' ↔ T ≤ T' := t.swap.left_le_left T T' h

theorem relVal_inf_left : relVal (t.left S ⊓ t.right T) (t.left S') = relVal S S' * val T := by
  simpa [relVal] using t.relVal_inf_sup S S' T ⊥

theorem relVal_inf_right : relVal (t.left S ⊓ t.right T) (t.right T') = val S * relVal T T' := by
  simpa [relVal] using t.relVal_inf_sup S ⊥ T T'

theorem relVal_left_sup : relVal (t.left S) (t.left S' ⊔ t.right T) = relVal S S' * (F.dim - val T) := by
  simpa [relVal] using t.relVal_inf_sup S S' ⊤ T

theorem relVal_right_sup : relVal (t.right T) (t.left S ⊔ t.right T') = (E.dim - val S) * relVal T T' := by
  simpa [relVal] using t.relVal_inf_sup ⊤ S T T'

theorem relVal_inf_inf_le : relVal (t.left S ⊓ t.right T) (t.left S' ⊓ t.right T') ≤
    relVal S S' * val T + val S * relVal T T' :=
  (relVal_inf_le ..).trans_eq (by rw [relVal_inf_left, relVal_inf_right])

theorem relVal_sup_sup_le : relVal (t.left S ⊔ t.right T) (t.left S' ⊔ t.right T') ≤
    relVal S S' * (F.dim - val T') + (E.dim - val S') * relVal T T' := by
  have := relVal_inf_add_relVal_sup_le (t.left S) (t.left S' ⊔ t.right T') (t.right T) (t.left S' ⊔ t.right T')
  rw [relVal_left_sup, relVal_right_sup, sup_idem] at this
  linarith [relVal_nonneg (t.left S ⊓ t.right T) ((t.left S' ⊔ t.right T') ⊓ (t.left S' ⊔ t.right T'))]

theorem val_subquotientTensor : val (t.left S' ⊔ t.left S ⊓ t.right T) = val S' * F.dim + relVal S S' * val T := by
  rw [← t.relVal_inf_left, relVal_eq_val_sup_sub, sup_comm]; simp

theorem left_sup_left_inf_right_sup : t.left S' ⊔ t.left S ⊓ t.right (T ⊔ T') =
    (t.left S' ⊔ t.left S ⊓ t.right T) ⊔ (t.left S' ⊔ t.left S ⊓ t.right T') := by
  rw [left_inf_right_sup, ← sup_sup_distrib_left]

theorem left_sup_left_inf_right_inf : t.left S' ⊔ t.left S ⊓ t.right (T ⊓ T') =
    (t.left S' ⊔ t.left S ⊓ t.right T) ⊓ (t.left S' ⊔ t.left S ⊓ t.right T') := by
  rw [left_sup_inf, left_sup_inf, left_sup_inf, left_sup_right_inf, ← inf_inf_distrib_left]

theorem relVal_subquotientTensor : relVal (t.left S' ⊔ t.left S ⊓ t.right T) (t.left S' ⊔ t.left S ⊓ t.right T') =
    relVal S S' * relVal T T' := by
  rw [relVal, ← left_sup_left_inf_right_inf, val_subquotientTensor, val_subquotientTensor, relVal.eq_1 T]; ring

theorem dist_subquotientTensor : dist (t.left S' ⊔ t.left S ⊓ t.right T) (t.left S' ⊔ t.left S ⊓ t.right T') =
    relVal S S' * dist T T' := by
  simp only [dist_eq_relVal_add_relVal, relVal_subquotientTensor, mul_add]

theorem dist_inf_right : dist (t.left S ⊓ t.right T) (t.left S ⊓ t.right T') = val S * dist T T' := by
  simpa [relVal] using t.dist_subquotientTensor S ⊥ T T'

theorem dist_inf_left : dist (t.left S ⊓ t.right T) (t.left S' ⊓ t.right T) = dist S S' * val T := by
  simpa only [swap_left, swap_right, inf_comm, mul_comm] using t.swap.dist_inf_right T S S'

theorem dist_sup_right : dist (t.left S ⊔ t.right T) (t.left S ⊔ t.right T') = (E.dim - val S) * dist T T' := by
  simpa [relVal] using t.dist_subquotientTensor ⊤ S T T'

theorem dist_sup_left : dist (t.left S ⊔ t.right T) (t.left S' ⊔ t.right T) = dist S S' * (F.dim - val T) := by
  simpa only [swap_left, swap_right, sup_comm, mul_comm] using t.swap.dist_sup_right T S S'

theorem dist_inf_inf_le : dist (t.left S ⊓ t.right T) (t.left S' ⊓ t.right T') ≤
    dist S S' * val T + val S' * dist T T' :=
  (dist_triangle _ (t.left S' ⊓ t.right T) _).trans_eq (by rw [dist_inf_left, dist_inf_right])

theorem dist_sup_sup_le : dist (t.left S ⊔ t.right T) (t.left S' ⊔ t.right T') ≤
    dist S S' * (F.dim - val T) + (E.dim - val S') * dist T T' :=
  (dist_triangle _ (t.left S' ⊔ t.right T) _).trans_eq (by rw [dist_sup_left, dist_sup_right])

theorem left_inf_right_iSup (T : ι → F.Sub) : t.left S ⊓ t.right (⨆ i, T i) = ⨆ i, t.left S ⊓ t.right (T i) := by
  refine le_antisymm ?_ (iSup_le fun i => inf_le_inf_left _ (t.right_mono (le_iSup T i)))
  exact SupClosed.iSup_mem_of_isClosed (K := {X | t.left S ⊓ t.right X ≤ ⨆ i, t.left S ⊓ t.right (T i)})
    (fun _ h _ h' => (t.left_inf_right_sup ..).trans_le (sup_le h h'))
    (isClosed_le (by fun_prop) continuous_const) (by simp) (le_iSup fun i => t.left S ⊓ t.right (T i))

theorem left_sup_right_iInf (T : ι → F.Sub) : t.left S ⊔ t.right (⨅ i, T i) = ⨅ i, t.left S ⊔ t.right (T i) := by
  refine le_antisymm (le_iInf fun i => sup_le_sup_left (t.right_mono (iInf_le T i)) _) ?_
  exact InfClosed.iInf_mem_of_isClosed (K := {X | ⨅ i, t.left S ⊔ t.right (T i) ≤ t.left S ⊔ t.right X})
    (fun _ h _ h' => (le_inf h h').trans (t.left_sup_right_inf ..).ge)
    (isClosed_le continuous_const (by fun_prop)) (by simp) (iInf_le fun i => t.left S ⊔ t.right (T i))

theorem left_iSup_inf_right (S : ι → E.Sub) : t.left (⨆ i, S i) ⊓ t.right T = ⨆ i, t.left (S i) ⊓ t.right T := by
  simpa only [swap_left, swap_right, inf_comm] using t.swap.left_inf_right_iSup T S

theorem left_iInf_sup_right (S : ι → E.Sub) : t.left (⨅ i, S i) ⊔ t.right T = ⨅ i, t.left (S i) ⊔ t.right T := by
  simpa only [swap_left, swap_right, sup_comm] using t.swap.left_sup_right_iInf T S

theorem left_inf_right_finsetSup {κ : Type*} (s : Finset κ) (T : κ → F.Sub) :
    t.left S ⊓ t.right (s.sup T) = s.sup fun i => t.left S ⊓ t.right (T i) := by
  simp only [Finset.sup_eq_iSup, left_inf_right_iSup]

theorem left_finsetSup_inf_right {κ : Type*} (s : Finset κ) (S : κ → E.Sub) :
    t.left (s.sup S) ⊓ t.right T = s.sup fun i => t.left (S i) ⊓ t.right T := by
  simp only [Finset.sup_eq_iSup, left_iSup_inf_right]

theorem left_sup_right_finsetInf {κ : Type*} (s : Finset κ) (T : κ → F.Sub) :
    t.left S ⊔ t.right (s.inf T) = s.inf fun i => t.left S ⊔ t.right (T i) := by
  simp only [Finset.inf_eq_iInf, left_sup_right_iInf]

theorem left_finsetInf_sup_right {κ : Type*} (s : Finset κ) (S : κ → E.Sub) :
    t.left (s.inf S) ⊔ t.right T = s.inf fun i => t.left (S i) ⊔ t.right T := by
  simp only [Finset.inf_eq_iInf, left_iInf_sup_right]

def coeff (V : P.Sub) : F.Sub := ⨅ (T) (_ : V ≤ t.left S ⊔ t.right T), T

theorem le_sup_coeff (V : P.Sub) : V ≤ t.left S ⊔ t.right (t.coeff S V) := by
  simp only [coeff, left_sup_right_iInf]; exact le_iInf₂ fun _ h => h

theorem coeff_le_iff {S : E.Sub} {V : P.Sub} {T : F.Sub} : t.coeff S V ≤ T ↔ V ≤ t.left S ⊔ t.right T :=
  ⟨fun h => (t.le_sup_coeff S V).trans (sup_le_sup_left (t.right_mono h) _), fun h => iInf₂_le T h⟩

theorem relVal_le_of_le_sup {S S' : E.Sub} {T : F.Sub} {V : P.Sub} (h : V ≤ t.left S)
    (h' : V ≤ t.left S' ⊔ t.right T) : relVal V (t.left S') ≤ relVal S S' * val T := by
  refine (relVal_mono ((le_inf h h').trans (t.left_inf_sup ..).le) le_rfl).trans ?_
  rw [sup_comm, relVal_sup_eq_of_le (t.left_mono inf_le_right), relVal_inf_left]

end Tensor

end FontaineMazurTheory
