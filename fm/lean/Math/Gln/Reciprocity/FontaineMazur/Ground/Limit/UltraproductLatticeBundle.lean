import Gln.Reciprocity.FontaineMazur.Ground.Limit.UltraproductSubspaces
import Gln.Reciprocity.FontaineMazur.Ground.Limit.Depth

noncomputable section

open Filter Topology MetricLattice

namespace FontaineMazurTheory.Scales

variable {ι : Type} {Λ : ι → DepthSpace} {Λ' : DepthSpace}

abbrev UltraLat (c : Scales ι) (E : ∀ i, Bundle (Λ i)) : Type := c.Ultra fun i => (E i).o

namespace UltraLat

open Ultra UltraSub

section One

variable {E : Bundle Λ'} (S T : E.Sub)

private theorem twist_lipschitz (δ η : Λ') (Y Z : E.Lat) :
    dist (δ +ᵥ Y) (η +ᵥ Z) ≤ ‖δ - η‖ * E.dim + dist Y Z := by
  refine (dist_triangle _ (η +ᵥ Y) _).trans_eq ?_
  simp only [dist_eq_val_add_sub, ← Bundle.Lat.inf_vadd, ← Bundle.Lat.vadd_inf, Bundle.Lat.val_vadd]
  rw [norm_sub_rev, norm_eq_size_abs, ← sup_sub_inf_eq_abs_sub, size_sub]
  linear_combination -E.dim * size_sup_add_size_inf δ η

private theorem cut_lipschitz (Y Y' Z Z' : E.Lat) :
    dist (S.cut Y Z) (S.cut Y' Z') ≤ dist Y Y' + dist Z Z' := by
  rw [S.cut_eq (Y := Y) (Y₀ := Y ⊔ Y') (Z₀ := Y ⊓ Y' ⊓ (Z ⊓ Z')) (by order) (by order) (by order),
    S.cut_eq (Y := Y') (Y₀ := Y ⊔ Y') (Z₀ := Y ⊓ Y' ⊓ (Z ⊓ Z')) (by order) (by order) (by order)]
  grw [dist_sup_sup_le_add, dist_inf_inf_le_add, dist_self, zero_add]

private theorem cut_lipschitz_left {δ : Λ'} {Y Z : E.Lat} (hY : Y.BoundedBy δ) (hZ : Z.BoundedBy δ) :
    dist (S.cut Y Z) (T.cut Y Z) ≤ 2 * size δ * dist S T := by
  rw [S.cut_eq hY.ge hY.le hZ.ge, T.cut_eq hY.ge hY.le hZ.ge]
  grw [dist_sup_sup_le_add, dist_inf_inf_le_add, dist_self, dist_self, add_zero, add_zero]
  have eq (S : E.Sub) : val (S.cut (δ +ᵥ E.o) (-δ +ᵥ E.o)) + size δ * E.dim = 2 * size δ * val S := by
    rw [← Bundle.Lat.val_vadd, Bundle.Sub.vadd_cut, vadd_neg_vadd, vadd_vadd,
      S.val_cut_o (add_nonneg hY.nonneg hY.nonneg), size_add, two_mul]
  have le := relVal_map_le_mul (f := fun S : E.Sub => S.cut (δ +ᵥ E.o) (-δ +ᵥ E.o)) (C := 2 * size δ)
    (fun _ _ h => Bundle.Sub.cut_mono_left h _ _) fun a b _ => by linarith [eq a, eq b]
  rw [dist_eq_relVal_add_relVal, dist_eq_relVal_add_relVal, mul_add]
  exact add_le_add (le S T) (le T S)

private theorem cut_between (Y Z : E.Lat) : Z ≤ S.cut Y Z ∧ S.cut Y Z ≤ Y ⊔ Z := by
  rw [S.cut_eq inf_le_left le_rfl inf_le_right]
  exact ⟨le_sup_right, sup_le_sup_right inf_le_right _⟩

end One

variable {c : Scales ι} {E : ∀ i, Bundle (Λ i)} (D : c.DepthLimit Λ Λ')

def twist (δ : Λ') (ξ : c.UltraLat E) : c.UltraLat E :=
  of _ _ fun i => (D.exists_family δ).choose i +ᵥ ξ.out i

def cut (σ : c.UltraSub E) (ξ ζ : c.UltraLat E) : c.UltraLat E :=
  of _ _ fun i => (σ.out i).cut (ξ.out i) (ζ.out i)

def BoundedBy (ξ : c.UltraLat E) (δ : Λ') : Prop :=
  0 ≤ δ ∧ twist D (-δ) (base _ _) ≤ ξ ∧ ξ ≤ twist D δ (base _ _)

variable {D} {Y Z : ∀ i, (E i).Lat} {ξ ζ : c.UltraLat E} {δ : ∀ i, Λ i} {δ' η' : Λ'}
  {S : ∀ i, (E i).Sub} {σ τ : c.UltraSub E}

theorem rep_o : Rep (fun i => (E i).o) (base _ _ : c.UltraLat E) := rep_base _ _

theorem tendsto_length (h : Rep Y ξ) : Tendsto (fun i => val (Y i) / c.factor i) c.filter (𝓝 (val ξ)) :=
  h.tendsto_val fun i => (E i).val_o

theorem rep_cut_out (σ : c.UltraSub E) (hY : Rep Y ξ) (hZ : Rep Z ζ) :
    Rep (fun i => (σ.out i).cut (Y i) (Z i)) (cut σ ξ ζ) :=
  hY.map₂ hZ (fun i => (σ.out i).cut) (fun _ => UltraSub.cut_self _ _) fun _ => cut_lipschitz _

theorem cut_eq {ξ₀ ζ₀ : c.UltraLat E} (h₁ : ζ₀ ≤ ξ) (h₂ : ξ ≤ ξ₀) (h₃ : ζ₀ ≤ ζ) :
    cut σ ξ ζ = cut σ ξ₀ ζ₀ ⊓ ξ ⊔ ζ :=
  (rep_cut_out σ ξ.rep ζ.rep).eq (((rep_cut_out σ (ξ₀.rep.sup_of_le ξ.rep h₂)
    ((ζ₀.rep.inf_of_le ξ.rep h₁).inf_of_le ζ.rep h₃)).inf ξ.rep).sup ζ.rep) fun _ =>
      Bundle.Sub.cut_eq _ (inf_le_left.trans inf_le_right) le_sup_right inf_le_right

variable [c.IsTame E]

variable (c E) in
theorem tendsto_dim :
    Tendsto (fun i => (E i).dim) c.filter (𝓝 (val (UltraSub.mk c fun i => (⊤ : (E i).Sub)))) :=
  UltraSub.tendsto_val (rep_mk c _)

theorem rep_twist (k : D.Lim δ δ') (h : Rep Y ξ) : Rep (fun i => δ i +ᵥ Y i) (twist D δ' ξ) := by
  have k₀ := (D.exists_family δ').choose_spec
  refine (ξ.rep.bounded (k₀.tendsto_norm.mul (tendsto_dim c E)) (.of_forall fun i => ?_)).near
    (((k.sub k₀).tendsto_norm.mul (tendsto_dim c E)).add (h.tendsto_zero ξ.rep)) (by simp)
    (.of_forall fun i => ?_) <;> rw [div_mul_eq_mul_div]
  · exact div_le_div_of_nonneg_right
      (by simpa using twist_lipschitz ((D.exists_family δ').choose i) 0 (ξ.out i) (ξ.out i))
      (c.factor_pos i).le
  · exact c.div_le_div_add_div i (twist_lipschitz _ _ _ _)

theorem twist_zero : twist D 0 ξ = ξ := (rep_twist .zero ξ.rep).eq ξ.rep fun _ => zero_vadd _ _

theorem twist_add : twist D (δ' + η') ξ = twist D δ' (twist D η' ξ) := by
  obtain ⟨δ, h⟩ := D.exists_family δ'
  obtain ⟨η, k⟩ := D.exists_family η'
  exact (rep_twist (h.add k) ξ.rep).eq (rep_twist h (rep_twist k ξ.rep)) fun _ => add_vadd _ _ _

theorem twist_inf : twist D δ' (ξ ⊓ ζ) = twist D δ' ξ ⊓ twist D δ' ζ := by
  obtain ⟨δ, h⟩ := D.exists_family δ'
  exact (rep_twist h (ξ.rep.inf ζ.rep)).eq ((rep_twist h ξ.rep).inf (rep_twist h ζ.rep)) fun _ =>
    Bundle.Lat.vadd_inf _ _ _

theorem inf_twist : twist D (δ' ⊓ η') ξ = twist D δ' ξ ⊓ twist D η' ξ := by
  obtain ⟨δ, h⟩ := D.exists_family δ'
  obtain ⟨η, k⟩ := D.exists_family η'
  exact (rep_twist (h.inf k) ξ.rep).eq ((rep_twist h ξ.rep).inf (rep_twist k ξ.rep)) fun _ =>
    Bundle.Lat.inf_vadd _ _ _

theorem val_twist :
    val (twist D δ' ξ) = val ξ + size δ' * val (UltraSub.mk c fun i => (⊤ : (E i).Sub)) := by
  obtain ⟨δ, h⟩ := D.exists_family δ'
  exact tendsto_nhds_unique (tendsto_length (rep_twist h ξ.rep)) <|
    ((tendsto_length ξ.rep).add (h.tendsto_size.mul (tendsto_dim c E))).congr fun i => by
      rw [Bundle.Lat.val_vadd]; ring

theorem twist_mono (h : δ' ≤ η') (k : ξ ≤ ζ) : twist D δ' ξ ≤ twist D η' ζ :=
  (Monotone.of_map_inf (f := (twist D · ξ)) (fun _ _ => inf_twist) h).trans
    (Monotone.of_map_inf (f := twist D η') (fun _ _ => twist_inf) k)

theorem twist_cut : twist D δ' (cut σ ξ ζ) = cut σ (twist D δ' ξ) (twist D δ' ζ) := by
  obtain ⟨δ, h⟩ := D.exists_family δ'
  exact (rep_twist h (rep_cut_out σ ξ.rep ζ.rep)).eq
    (rep_cut_out σ (rep_twist h ξ.rep) (rep_twist h ζ.rep)) fun _ => Bundle.Sub.vadd_cut _ _ _ _

theorem val_cut (nonneg : 0 ≤ δ') : val (cut σ (twist D δ' (base _ _)) (base _ _)) = size δ' * val σ := by
  obtain ⟨δ, h, pos⟩ := D.exists_family_nonneg nonneg
  exact tendsto_nhds_unique (tendsto_length (rep_cut_out σ (rep_twist h rep_o) rep_o)) <|
    (h.tendsto_size.mul (UltraSub.tendsto_val σ.rep)).congr fun i => by
      rw [Bundle.Sub.val_cut_o _ (pos i)]; ring

theorem BoundedBy.mono (h : BoundedBy D ξ δ') (le : δ' ≤ η') : BoundedBy D ξ η' :=
  ⟨h.1.trans le, (twist_mono (neg_le_neg le) le_rfl).trans h.2.1, h.2.2.trans (twist_mono le le_rfl)⟩

theorem exists_common (h : ∃ δ, BoundedBy D ξ δ) (k : ∃ δ, BoundedBy D ζ δ) :
    ∃ δ, BoundedBy D ξ δ ∧ BoundedBy D ζ δ :=
  have ⟨δ, h⟩ := h; have ⟨η, k⟩ := k; ⟨δ ⊔ η, h.mono le_sup_left, k.mono le_sup_right⟩

theorem BoundedBy.exists_rep (h : BoundedBy D ξ δ') (k : D.Lim δ δ') (pos : ∀ i, 0 ≤ δ i) :
    ∃ Y : ∀ i, (E i).Lat, Rep Y ξ ∧ ∀ i, (Y i).BoundedBy (δ i) :=
  ⟨_, (ξ.rep.sup_of_le (rep_twist k.neg rep_o) h.2.1).inf_of_le (rep_twist k rep_o) h.2.2, fun i =>
    ⟨pos i, le_inf le_sup_right (inf_eq_left.1 <| by
      rw [← Bundle.Lat.inf_vadd, inf_eq_left.2 ((neg_nonpos.2 (pos i)).trans (pos i))]), inf_le_right⟩⟩

variable (D E) in
def bounded : Sublattice (c.UltraLat E) where
  carrier := {ξ | ∃ δ, BoundedBy D ξ δ}
  supClosed' _ h _ k := (exists_common h k).imp fun _ ⟨h, k⟩ =>
    ⟨h.1, h.2.1.trans le_sup_left, sup_le h.2.2 k.2.2⟩
  infClosed' _ h _ k := (exists_common h k).imp fun _ ⟨h, k⟩ =>
    ⟨h.1, le_inf h.2.1 k.2.1, inf_le_left.trans h.2.2⟩

theorem mem_of_between {χ : c.UltraLat E} (h : ξ ∈ bounded E D) (k : ζ ∈ bounded E D) (h₁ : ξ ≤ χ)
    (h₂ : χ ≤ ζ) : χ ∈ bounded E D :=
  (exists_common h k).imp fun _ ⟨h, k⟩ => ⟨h.1, h.2.1.trans h₁, h₂.trans k.2.2⟩

theorem base_mem : base _ _ ∈ bounded E D := ⟨0, le_rfl, by rw [neg_zero, twist_zero], twist_zero.ge⟩

theorem twist_mem (h : ξ ∈ bounded E D) : twist D δ' ξ ∈ bounded E D := by
  obtain ⟨η, h⟩ := h
  refine ⟨|δ'| + η, add_nonneg (abs_nonneg _) h.1, ?_, ?_⟩
  · rw [neg_add, twist_add]; exact twist_mono (neg_le.1 (neg_le_abs _)) h.2.1
  · rw [twist_add]; exact twist_mono (le_abs_self _) h.2.2

theorem cut_mem (h : ξ ∈ bounded E D) (k : ζ ∈ bounded E D) : cut σ ξ ζ ∈ bounded E D :=
  have r := rep_cut_out σ ξ.rep ζ.rep
  mem_of_between k ((bounded E D).sup_mem h k) (ζ.rep.le r fun _ => (cut_between _ _ _).1)
    (r.le (ξ.rep.sup ζ.rep) fun _ => (cut_between _ _ _).2)

theorem exists_mem (k : D.Lim δ δ') (h : ∀ᶠ i in c.filter, (Y i).BoundedBy (δ i)) :
    ∃ ξ ∈ bounded E D, Rep Y ξ := by
  have low := rep_twist (E := E) k.neg rep_o
  have high := rep_twist (E := E) k rep_o
  have r : Rep Y _ := high.bounded (low.tendsto_dist high) <| h.mono fun i h => by
    rw [dist_of_le h.le, dist_of_le (h.ge.trans h.le)]
    exact div_le_div_of_nonneg_right (sub_le_sub_left (val_mono h.ge) _) (c.factor_pos i).le
  exact ⟨_, ⟨δ', k.nonneg (h.mono fun _ h => h.nonneg), low.le_of_eventually r (h.mono fun _ h => h.ge),
    r.le_of_eventually high (h.mono fun _ h => h.le)⟩, r⟩

theorem rep_cut (h : ξ ∈ bounded E D) (k : ζ ∈ bounded E D) (hS : Rep S σ) (hY : Rep Y ξ) (hZ : Rep Z ζ) :
    Rep (fun i => (S i).cut (Y i) (Z i)) (cut σ ξ ζ) := by
  obtain ⟨δ', h, k⟩ := exists_common h k
  obtain ⟨δ, lim, pos⟩ := D.exists_family_nonneg h.1
  obtain ⟨Y₁, hY₁, bY⟩ := h.exists_rep lim pos
  obtain ⟨Z₁, hZ₁, bZ⟩ := k.exists_rep lim pos
  have r : Rep (fun i => (S i).cut (Y₁ i) (Z₁ i)) (cut σ ξ ζ) := (rep_cut_out σ hY₁ hZ₁).near
    ((lim.tendsto_size.const_mul 2).mul (UltraSub.tendsto_dist hS σ.rep)) (by simp) <| .of_forall fun i =>
      (div_le_div_of_nonneg_right (cut_lipschitz_left _ _ (bY i) (bZ i)) (c.factor_pos i).le).trans_eq
        (by ring)
  exact r.near ((hY.tendsto_zero hY₁).add (hZ.tendsto_zero hZ₁)) (add_zero 0)
    (.of_forall fun i => c.div_le_div_add_div i (cut_lipschitz _ _ _ _ _))

theorem deg_add_deg_le (hσ : FinDeg σ) (hτ : FinDeg τ) (nonneg : 0 ≤ δ') :
    σ.deg + τ.deg + (size δ' * relVal σ τ - relVal (cut σ (base _ _) (twist D (-δ') (base _ _)))
      (cut τ (base _ _) (twist D (-δ') (base _ _)))) ≤ UltraSub.deg (σ ⊔ τ) + UltraSub.deg (σ ⊓ τ) := by
  obtain ⟨S, hS, fS, bS⟩ := hσ.exists_best
  obtain ⟨T, hT, fT, bT⟩ := hτ.exists_best
  obtain ⟨δ, lim, pos⟩ := D.exists_family_nonneg nonneg
  have red {S σ} (h : Rep S (σ : c.UltraSub E)) :=
    rep_cut base_mem (twist_mem base_mem) h rep_o (rep_twist lim.neg rep_o)
  refine le_of_forall_pos_le_add fun ε hε => le_of_tendsto ((bS.add bT).add
    ((lim.tendsto_size.mul (UltraSub.tendsto_relVal hS hT)).sub ((red hS).tendsto_relVal (red hT)))) ?_
  filter_upwards [
    eventually_deg_lt (hS.sup hT) (fun i => (fS i).sup (fT i)) (lt_add_of_pos_right _ (half_pos hε)),
    eventually_deg_lt (hS.inf hT) (fun i => (fS i).inf (fT i)) (lt_add_of_pos_right _ (half_pos hε))]
    with i h₁ h₂
  have := c.div_le_div_add_div i (liouville (fS i) (fT i) (pos i))
  simp only [contact, lengthMod, Bundle.Sub.red] at this
  linear_combination this + h₁.le + h₂.le

variable (D E)

theorem isComplete_Icc (Y Z : bounded E D) : IsComplete (Set.Icc Y Z) := by
  have : Subtype.val '' Set.Icc Y Z = Set.Icc Y.1 Z.1 :=
    subset_antisymm (Set.image_subset_iff.2 fun _ h => h) fun χ h =>
      ⟨⟨χ, mem_of_between Y.2 Z.2 h.1 h.2⟩, h, rfl⟩
  exact Subtype.isComplete_iff.2 (this ▸ isClosed_Icc.isComplete)

variable (c) in
theorem dense_finDeg : Dense {S : approximable c E | UltraSub.FinDeg S.1} := fun S =>
  Metric.mem_closure_iff.2 fun ε pos =>
    have ⟨σ, fin, near⟩ := Metric.mem_closure_iff.1 (show S.1 ∈ closure {σ | FinDeg σ} from S.2) ε pos
    ⟨⟨σ, FinDeg.mem fin⟩, fin, near⟩

def bundle : Bundle Λ' where
  Sub := approximable c E
  subLattice := completeMetricLattice c E
  Lat := bounded E D
  latMetric :=
    { val a := val a.1
      val_sup_add_val_inf a b := val_sup_add_val_inf a.1 b.1
      dist_eq a b := dist_eq a.1 b.1 }
  twist :=
    { vadd δ Y := ⟨twist D δ Y.1, twist_mem Y.2⟩
      zero_vadd _ := Subtype.ext twist_zero
      add_vadd _ _ _ := Subtype.ext twist_add }
  o := ⟨_, base_mem⟩
  val_o := val_base
  vadd_inf' _ _ _ := Subtype.ext twist_inf
  inf_vadd' _ _ _ := Subtype.ext inf_twist
  val_vadd' _ _ := val_twist
  bounded' Y := Y.2
  isComplete_Icc' := isComplete_Icc E D
  cut' S Y Z := ⟨cut S.1 Y.1 Z.1, cut_mem Y.2 Z.2⟩
  cut_eq' _ _ _ _ _ h₁ h₂ h₃ := Subtype.ext (cut_eq h₁ h₂ h₃)
  vadd_cut' _ _ _ _ := Subtype.ext twist_cut
  cut_mono' Y Z S T le := (rep_cut_out S.1 Y.1.rep Z.1.rep).le
    (rep_cut Y.2 Z.2 (T.1.rep.sup_of_le S.1.rep le) Y.1.rep Z.1.rep) fun _ =>
      Bundle.Sub.cut_mono_left le_sup_right _ _
  val_cut' _ _ h := val_cut h
  FinDeg' S := UltraSub.FinDeg S.1
  deg' S := UltraSub.deg S.1
  finDeg_bot' := ⟨_, degGE_base⟩
  finDeg_top' := finDeg_top
  finDeg_sup' h k := (h.sup_inf k).1
  finDeg_inf' h k := (h.sup_inf k).2
  deg_bot' := deg_base
  dense' := dense_finDeg c E
  isClosed' a := by
    simp only [← UltraSub.degGE_iff]
    exact (UltraSub.isClosed_degGE a).preimage continuous_subtype_val
  bddAbove' := (exists_forall_le c E).imp fun _ h _ fin => h _ _ fin.degGE
  liouville' h k nonneg := deg_add_deg_le h k nonneg

def limit : c.BundleLimit D E (bundle E D) where
  SubLim S (σ : approximable c E) := Rep S σ.1
  LatLim Y (ξ : bounded E D) := Rep Y ξ.1
  bot := rep_base _ _
  top := rep_mk c _
  sup h k := Rep.sup h k
  inf h k := Rep.inf h k
  tendsto_val h := UltraSub.tendsto_val h
  exists_family _ := exists_rep _
  exists_of_approx {S} h := by
    refine ⟨⟨UltraSub.mk c S, ?_⟩, rep_mk c S⟩
    refine (isClosed_closure (s := {σ | FinDeg σ})).closure_subset (Metric.mem_closure_iff.2 fun ε pos => ?_)
    obtain ⟨T, ⟨τ, mem⟩, hT, near⟩ := h _ (half_pos pos)
    exact ⟨τ, mem, (le_of_tendsto (UltraSub.tendsto_dist (rep_mk c S) hT) near).trans_lt (half_lt_self pos)⟩
  exists_of_degGE {S a} h :=
    have k := degGE_of_rep (rep_mk c S) h
    ⟨⟨_, FinDeg.mem ⟨_, k⟩⟩, rep_mk c S, ⟨_, k⟩, k.le⟩
  exists_best h := FinDeg.exists_best h
  lat_o := rep_o
  lat_sup h k := Rep.sup h k
  lat_inf h k := Rep.inf h k
  lat_vadd k h := rep_twist k h
  lat_cut {_ _ _ Y _ Z} hS hY hZ := rep_cut Y.2 Z.2 hS hY hZ
  lat_tendsto_val h := tendsto_length h
  lat_congr h near := Rep.near h near rfl (.of_forall fun _ => by rw [dist_comm])
  lat_exists_family _ := exists_rep _
  lat_exists_lim k h := have ⟨ξ, mem, r⟩ := exists_mem k h; ⟨⟨ξ, mem⟩, r⟩

end UltraLat

end FontaineMazurTheory.Scales
