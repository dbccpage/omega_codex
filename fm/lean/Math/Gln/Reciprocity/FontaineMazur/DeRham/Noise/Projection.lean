import Gln.Reciprocity.FontaineMazur.DeRham.Noise.Lift
import Gln.Reciprocity.FontaineMazur.Boxes.Ground.TamePoints

noncomputable section

open Filter Topology Real Discrete CatZeroCone EuclideanCone RealFiltration FontaineMazurTheory.Registers FontaineMazurTheory.Registers.Point FontaineMazurTheory.Boxes
open FontaineMazurTheory.Placement (std)
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.DeRham.TruncatedTateFiltrationsNoise

variable {Λ : DepthSpace} {G : Ground Λ} {δ : Λ} {a b e e' t θ κ κ' h : ℝ}

section Filtrations

variable {x y x' y' z : RealFiltration G.Sub}

def Within (x y : RealFiltration G.Sub) (a e : ℝ) : Prop := ∃ z : RealFiltration G.Sub, z.IsInterleaved y a ∧ dist x z ≤ e

theorem Within.refl (x : RealFiltration G.Sub) : Within x x 0 0 := ⟨x, isInterleaved_self x le_rfl, by simp⟩

theorem Within.mono (h : Within x y a e) (le : a ≤ b) (le' : e ≤ e') : Within x y b e' :=
  h.imp fun _ h => ⟨h.1.mono le, h.2.trans le'⟩

theorem Within.coneAdd (h : Within x y a e) (h' : Within x' y' b e') : Within (x ∔ x') (y ∔ y') (a + b) (e + e') := by
  obtain ⟨z, i, d⟩ := h
  obtain ⟨z', i', d'⟩ := h'
  have eq (a b : ℝ) := (translate_coneAdd_translate y y' a b).symm
  exact ⟨z ∔ z', ⟨by rw [neg_add, eq]; exact coneAdd_mono i.1 i'.1, by rw [eq]; exact coneAdd_mono i.2 i'.2⟩,
    by grw [dist_coneAdd_coneAdd_le, d, d']⟩

theorem Within.smul (h : Within x y a e) (s : ℝ≥0) : Within (s • x) (s • y) (s * a) (s * e) := by
  obtain ⟨z, i, d⟩ := h
  refine ⟨s • z, ⟨?_, ?_⟩, by grw [dist_smul_smul, d]⟩
  · rw [← mul_neg, ← smul_translate]; exact smul_le_smul_of_le s i.1
  · rw [← smul_translate]; exact smul_le_smul_of_le s i.2

theorem Within.dist_truncate_le {R : ℝ≥0} (h : Within x 0 R e) : dist x (x.truncate R) ≤ 2 * e := by
  obtain ⟨z, i, d⟩ := h
  grw [dist_truncate_le_add _ z, Pairing.truncate_eq_self i, dist_self, d, zero_add]

def Agrees (δ : Λ) (κ : ℝ) (x x' : RealFiltration G.Sub) : Prop :=
  ∀ y, |pairing δ y x - pairing δ y x'| ≤ ‖y‖ * (size δ * κ)

theorem Agrees.symm (h : Agrees δ κ x x') : Agrees δ κ x' x := fun y => abs_sub_comm (α := ℝ) .. ▸ h y

theorem Agrees.trans (h : Agrees δ κ x y) (h' : Agrees δ κ' y z) : Agrees δ (κ + κ') x z := fun u => by
  linarith [h u, h' u, abs_sub_le (pairing δ u x) (pairing δ u y) (pairing δ u z)]

theorem Agrees.of_defect (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (h : 2 * defect δ x x' ≤ size δ * κ ^ 2) : Agrees δ κ x x' := by
  intro y
  have s := size_nonneg hδ
  have := pairing_four_points hδ y 0 x x'
  grw [h, show size δ * (size δ * κ ^ 2) = (size δ * κ) ^ 2 by ring, sqrt_sq (by positivity)] at this
  simpa [pairing_zero_left hδ, EuclideanCone.norm_def] using this

theorem Agrees.of_dist (hδ : 0 ≤ δ) (h : dist x x' ≤ κ) : Agrees δ κ x x' :=
  have := size_nonneg hδ
  .of_defect hδ (dist_nonneg.trans h) (by grw [defect_le_dist_sq hδ, h])

theorem Agrees.defect_le (h : Agrees δ κ x x') (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (hθ : 0 ≤ θ) (hx : ‖x‖ ≤ t) (hy : ‖y‖ ≤ t) :
    defect (θ • δ) x y ≤ θ * size δ * (dist x' y ^ 2 / 2 + (θ * t ^ 2 / 2 + 2 * t * κ)) := by
  have s := size_nonneg hδ
  have h₁ := pairing_swap hδ x y hθ
  have h₂ := (le_abs_self _).trans (h.symm y)
  have h₃ := (le_abs_self _).trans (h x)
  have h₄ := defect_nonneg hδ x x'
  have := EuclideanCone.norm_nonneg y
  grw [hy] at h₁ h₂
  grw [hx, pairing_self hδ] at h₃
  rw [defect] at h₄ ⊢
  rw [size_smul, dist_comm, dist_sq_eq]
  linear_combination h₁ + θ * (h₂ + h₃ + h₄ + inner_le_pairing hδ y x')

end Filtrations

variable [Registers G] {A D K ι : Type} [Finite A] [Nonempty A] [Finite D] [Nonempty D]

abbrev project (z : Point G (A × D)) : Point G A := G.points.proj z

theorem Within.perm {x : RealFiltration G.Sub} (h : Within x 0 a e) (g : LocalPerm) : Within (g • x) 0 a e :=
  let ⟨w, i, d⟩ := h
  ⟨(G.perm g).filt w, IsBounded.map _ i, (dist_smul g x w).le.trans d⟩

theorem zero_sum_read (z : Point G D) (R : Placement (A × D)) : (Point.sum (0 : Point G A) z).read R = z.read R.snd := by
  simp [sum_read]

theorem dist_truncate_project_le {z : Point G (A × D)} (hz : Within (z ∔ block G _ (-1)).filt 0 a e)
    (hD : Within (block G D 1).filt 0 b e') {R : ℝ≥0} (le : a + b ≤ R) :
    dist (project z ∔ block G A (-1)).filt ((project z ∔ block G A (-1)).filt.truncate R) ≤ 2 * (e + e') := by
  have mem : (project z).filt ∈ closure {u | Within u (block G A 1).filt (a + b) (e + e')} := by
    refine filt_proj_mem z isClosed_closure (fun u hu v hv s t sum => ?_) (.of_forall fun n => subset_closure ?_)
    · refine map_mem_closure₂ (f := fun u v : RealFiltration G.Sub => s • u ∔ t • v) (by fun_prop) hu hv ?_
      intro u hu v hv
      have one : (s + t : ℝ) = 1 := mod_cast sum
      simpa [← add_mul, one, smul_coneAdd_smul, sum] using (Within.smul hu s).coneAdd (Within.smul hv t)
    · have eq : z ∔ block G _ (-1) ∔ Point.sum (block G A 1) (block G D 1) = z :=
        (congrArg _ (G.points.sum_whole A D)).trans (G.points.coneAdd_neg_whole z)
      rw [← eq, (isConeEmbedding_read _).map_coneAdd, sum_read, farPlacement_fst, read_std]
      simpa only [coneAdd_zero, zero_coneAdd, zero_add, Set.mem_setOf_eq, Point.read] using
        (hz.perm _).coneAdd ((Within.refl (block G A 1).filt).coneAdd (hD.perm _))
  refine le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨u, hu, du⟩ := Metric.mem_closure_iff.1 mem _ (half_pos pos)
  have near := Within.coneAdd hu (.refl (block G A (-1)).filt)
  rw [show (block G A 1).filt ∔ (block G A (-1)).filt = 0 from isOpposite_placement _, add_zero, add_zero] at near
  grw [dist_truncate_le_add _ (u ∔ (block G A (-1)).filt), (near.mono le le_rfl).dist_truncate_le, filt_coneAdd,
    dist_coneAdd_coneAdd_le, dist_self]
  linarith

theorem defect_coneAdd_neg (hδ : 0 ≤ δ) (x y : Point G A) :
    defect δ (x ∔ block G A (-1)).filt (y ∔ block G A (-1)).filt = defect δ x.filt y.filt :=
  defect_coneAdd_of_splits hδ (isOpposite_placement (std A 0)).symm (htLE_point _) (htLE_point _)
    y.isPoint.splits.symm x.isPoint.splits.symm

theorem pairing_read (hδ : 0 ≤ δ) (x y : Point G A) (R : Placement A) :
    pairing δ (x.read R) (y.read R) = pairing δ x.filt y.filt := (G.perm _).pairing_filt hδ _ _

variable {s : Finset ι} {d : ι → Λ}

theorem sum_pairing_le_project (apart : Depth.Apart s d) (x : ι → Point G A) {z : Point G (A × D)} (ht : HtLE z.filt h) :
    ∑ i ∈ s, pairing (d i) z.filt (Point.sum (x i) (0 : Point G D)).filt - h ≤
      ∑ i ∈ s, pairing (d i) (project z).filt (x i).filt := by
  set c := ∑ i ∈ s, pairing (d i) z.filt (Point.sum (x i) (0 : Point G D)).filt - h with hc
  have smul (a : ℝ≥0) (u) : ∑ i ∈ s, pairing (d i) (a • u) (x i).filt = a * ∑ i ∈ s, pairing (d i) u (x i).filt := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi => pairing_smul_left (apart.nonneg i hi) ..
  refine sub_nonneg.1 <| HtLE.nonneg <|
    filt_proj_mem z (K := {u | HtLE u (∑ i ∈ s, pairing (d i) u (x i).filt - c)}) ?_ ?_ (.of_forall fun n => ?_)
  · exact IsSeqClosed.isClosed fun u v hu lim => HtLE.of_tendsto lim
      ((tendsto_finsetSum _ fun i hi => lim.pairing tendsto_const_nhds (apart.nonneg i hi)).sub_const c) (.of_forall hu)
  · intro u hu v hv a b sum
    have one : (a + b : ℝ) = 1 := mod_cast sum
    refine (HtLE.coneAdd_sum_pairing apart (fun i => (x i).filt) (HtLE.smul hu a) (HtLE.smul hv b)).mono (le_of_eq ?_)
    rw [smul, smul]; linear_combination -c * one
  · refine (ht.filt (G.perm _)).mono ?_
    rw [le_sub_comm, hc]
    gcongr with i hi
    rw [← pairing_read (apart.nonneg i hi) _ _ (farPlacement A D n), sum_zero_read, farPlacement_fst, read_std]

theorem dist_project_sq (z : Point G (A × D)) : dist z (Point.sum (project z) 0) ^ 2 = ‖z‖ ^ 2 - ‖project z‖ ^ 2 := by
  have : ‖Point.sum (project z) (0 : Point G D)‖ = ‖project z‖ := G.points.norm_sum_zero _
  rw [dist_sq_eq, this, Boxes.inner_sum_proj]; ring

theorem sum_defect_project_le_sub (apart : Depth.Apart s d) {z : Point G (A × D)} {z' : ι → Point G (A × D)}
    (hκ : 0 ≤ κ) (hθ : 0 ≤ θ) (hD : ‖block G D 1‖ ≤ t) (hz : dist z (block G _ 1) ≤ t)
    (hz' : ∀ i ∈ s, dist (z' i) (block G _ 1) ≤ t) (ht : HtLE z.filt h)
    (agree : ∀ i ∈ s, Agrees (d i) κ (z ∔ block G _ (-1)).filt (z' i ∔ block G _ (-1)).filt) :
    ∑ i ∈ s, defect (θ • d i) (project z).filt (project (z' i)).filt ≤
      ∑ i ∈ s, θ * size (d i) * ((‖z' i‖ ^ 2 - ‖project (z' i)‖ ^ 2) / 2 - (‖z‖ ^ 2 - ‖project z‖ ^ 2) / 2 +
        (2 * θ * t ^ 2 + 4 * t * κ)) + h := by
  have key := sum_pairing_le_project (apart.smul fun _ _ => hθ) (fun i => project (z' i)) ht
  rw [sub_le_comm, ← Finset.sum_sub_distrib] at key
  grw [← key, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have far : dist (G.points.sum (project (z' i)) 0) (G.points.whole (A × D)) ≤ 2 * t := by
    rw [← G.points.sum_whole, two_mul]
    exact (G.points.dist_sum_le ..).trans (add_le_add ((dist_proj_whole_le G.points _).trans (hz' i hi))
      ((dist_comm _ _).le.trans hD))
  have := (agree i hi).defect_le (y := (Point.sum (project (z' i)) (0 : Point G D) ∔ block G _ (-1)).filt) (t := 2 * t)
    (apart.nonneg i hi) hκ hθ ((norm_coneAdd_neg G.points z).le.trans (hz.trans (by linarith [dist_nonneg.trans hz])))
    ((norm_coneAdd_neg G.points _).le.trans far)
  have e₁ (x y : Point G (A × D)) : dist (x ∔ block G _ (-1)) (y ∔ block G _ (-1)) = dist x y :=
    G.points.dist_coneAdd_neg x y
  have e₂ : ‖Point.sum (project (z' i)) (0 : Point G D)‖ = ‖project (z' i)‖ := G.points.norm_sum_zero _
  rw [defect_coneAdd_neg (smul_nonneg hθ (apart.nonneg i hi)), Point.dist_filt, e₁, dist_project_sq] at this
  simp only [defect, Point.norm_filt, e₂, size_smul] at this ⊢
  linarith

theorem sum_defect_project_le (apart : Depth.Apart s d) {z : Point G (A × D)} {z' : ι → Point G (A × D)} {h' : ι → ℝ}
    (hκ : 0 ≤ κ) (hθ : 0 ≤ θ) (hD : ‖block G D 1‖ ≤ t) (hz : dist z (block G _ 1) ≤ t)
    (hz' : ∀ i ∈ s, dist (z' i) (block G _ 1) ≤ t) (ht : HtLE z.filt h) (ht' : ∀ i ∈ s, HtLE (z' i).filt (h' i))
    (agree : ∀ i ∈ s, Agrees (d i) κ (z ∔ block G _ (-1)).filt (z' i ∔ block G _ (-1)).filt) :
    ∑ i ∈ s, defect (θ • d i) (project z).filt (project (z' i)).filt ≤
      ∑ i ∈ s, (θ * size (d i) * (4 * θ * t ^ 2 + 8 * t * κ) + h' i) + h := by
  refine (sum_defect_project_le_sub apart hκ hθ hD hz hz' ht agree).trans
    (add_le_add (Finset.sum_le_sum fun i hi => ?_) le_rfl)
  have := sum_defect_project_le_sub (s := {()}) (d := fun _ => d i) (z' := fun _ => z)
    ⟨fun _ _ => apart.nonneg i hi, by simp⟩ hκ hθ hD (hz' i hi) (fun _ _ => hz) (ht' i hi) fun _ _ => (agree i hi).symm
  simp only [Finset.sum_singleton] at this
  linarith [defect_nonneg (smul_nonneg hθ (apart.nonneg i hi)) (project (z' i)).filt (project z).filt]

namespace HasSublevelCostSetClosureRules

variable {S : Set (K → RealFiltration G.Sub)} (hS : HasSublevelCostSetClosureRules S) {σ : K → Equiv.Perm A} {x : Point G A}

include hS

theorem read (h : sheetMarks σ x ∈ S) (R : Placement A) : (fun κ => (Point.relabel (σ κ)⁻¹ x).read R) ∈ S :=
  hS.perm _ h _

theorem relabel (h : sheetMarks σ x ∈ S) {τ : K → Equiv.Perm D} (e : A ≃ D)
    (comm : ∀ κ a, (τ κ)⁻¹ (e a) = e ((σ κ)⁻¹ a)) : sheetMarks τ (Point.relabel e x) ∈ S := by
  convert hS.read h ((std D 0).map e.symm) using 2 with κ
  rw [← relabel_read, read_std]
  exact congrArg Point.filt <| (G.points.relabel_relabel ..).trans <|
    (congrArg (G.points.relabel · x) (Equiv.ext (comm κ))).trans (G.points.relabel_relabel (σ κ)⁻¹ e x).symm

omit hS in
theorem relabel_sum (σ : Equiv.Perm A) (x : Point G A) (y : Point G D) :
    Point.relabel (σ.prodCongr (.refl D))⁻¹ (Point.sum x y) = Point.sum (Point.relabel σ⁻¹ x) y :=
  (G.points.relabel_prodCongr σ⁻¹ (.refl D) x y).trans (congrArg _ (G.points.relabel_refl y))

variable (D) in
theorem sum_zero (h : sheetMarks σ x ∈ S) : sheetMarks (fun κ => (σ κ).prodCongr (.refl D)) (Point.sum x 0) ∈ S := by
  convert hS.read h (std (A × D) 0).fst using 2 with κ
  rw [← sum_zero_read, read_std, sheetMarks, relabel_sum]

theorem add (h : sheetMarks σ x ∈ S) {u : Point G A} (ht : HtLE u.filt 0) (fixed : ∀ κ, Point.relabel (σ κ)⁻¹ u = u) :
    sheetMarks σ (x ∔ u) ∈ S := by
  convert hS.coneAdd _ h _ ht using 2 with κ
  exact congrArg Point.filt ((G.points.relabel_coneAdd _ x u).trans (congrArg _ (fixed κ)))

theorem add_right {z : Point G (A × D)} (h : sheetMarks (fun κ => (σ κ).prodCongr (.refl D)) z ∈ S) {u : Point G D}
    (ht : HtLE u.filt 0) : sheetMarks (fun κ => (σ κ).prodCongr (.refl D)) (z ∔ Point.sum 0 u) ∈ S :=
  hS.add h (by rw [← read_std, zero_sum_read]; exact ht.filt (G.perm _)) fun _ =>
    (relabel_sum ..).trans (congrArg (Point.sum · u) (G.points.relabel_zero _))

theorem project {z : Point G (A × D)} (h : sheetMarks (fun κ => (σ κ).prodCongr (.refl D)) z ∈ S) :
    sheetMarks σ (project z) ∈ S := by
  unfold sheetMarks
  simp only [filt_relabel_perm]
  refine filt_proj_mem z (K := {u | (fun κ => (std A 0).perm (σ κ)⁻¹ • u) ∈ S})
    (hS.isClosed.preimage (by fun_prop)) (fun u hu v hv a b sum => ?_) (.of_forall fun n => ?_)
  · change _ ∈ S
    convert hS.convex _ hu _ hv a b sum using 2 with κ
    rw [← smul_comm _ a, ← smul_comm _ b]
    exact (G.perm _).isConeEmbedding_filt.map_coneAdd _ _
  · change _ ∈ S
    convert hS.read h (farPlacement A D n) using 2 with κ
    rw [smul_read, relabel_read, ← Placement.perm_smul, ← farPlacement_fst (D := D) n]
    rfl

end HasSublevelCostSetClosureRules

theorem OnVar.read {y : Point G A} (h : OnVar y) (R : Placement A) : ModP.DependsOnVar (y.read R) R.get := by
  have := ModP.DependsOnVar.smul h (Placement.mover (std A 0) R)
  rwa [← Placement.get_smul, Placement.mover_smul] at this

theorem OnVar.smul {y : Point G A} (h : OnVar y) (a : ℝ≥0) : OnVar (a • y) := ModP.DependsOnVar.nnreal_smul h a

theorem OnVar.relabel {y : Point G A} (h : OnVar y) (e : A ≃ D) : OnVar (relabel e y) :=
  (h.read _).mono fun _ _ h => congrArg e.symm h

theorem OnVar.sum {x : Point G A} {y : Point G D} (h : OnVar x) (h' : OnVar y) : OnVar (Point.sum x y) :=
  ((h.read _).mono fun _ _ h => congrArg Prod.fst h).coneAdd ((h'.read _).mono fun _ _ h => congrArg Prod.snd h)

theorem onVar_zero : OnVar (0 : Point G A) := ModP.DependsOnVar.zero _

theorem onVar_pointInfo {α : Type} (Z : A → α) : OnVar (Point.info G Z) :=
  (ModP.dependsOnVar_info ((std A 0).uniform.isLocal.comp Z)).mono fun _ _ h => congrArg Z h

theorem onVar_whole : OnVar (block G A 1) := Point.info_id (G := G) (Ω := A) ▸ onVar_pointInfo id

theorem onVar_info {α : Type} (Z : A → α) : OnVar (G := G) (G.points.info Z) := by
  by_cases h : Traces.IsUniform Z
  · obtain ⟨n, e, -, -, eq⟩ := G.points.exists_info_eq h
    rw [eq]; exact (onVar_whole.sum onVar_zero).relabel e
  · rw [G.points.info_of_not_isUniform h]; exact onVar_zero

theorem OnVar.controls {y : Point G A} (h : OnVar y) : Controls G.points y := fun {B} _ _ e keep => Point.ext <| by
  change (Point.relabel e (Point.sum 0 y)).filt = (Point.sum 0 y).filt
  rw [filt_relabel_perm, ← read_std, zero_sum_read]
  refine h.read _ _ ?_
  rw [← Placement.get_smul, Placement.smul_snd, Placement.perm_smul]
  funext ω
  simpa using (keep (e.symm ((std (B × A) 0).get ω))).symm

end FontaineMazurTheory.DeRham.TruncatedTateFiltrationsNoise
