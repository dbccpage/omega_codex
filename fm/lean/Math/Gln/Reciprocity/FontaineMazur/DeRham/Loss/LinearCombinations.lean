import Gln.Reciprocity.FontaineMazur.DeRham.Loss.Submodularity
import Gln.Reciprocity.FontaineMazur.Registers.PointAxioms
import Gln.Reciprocity.FontaineMazur.Traces.Points
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Product

noncomputable section

open RealFiltration Discrete CatZeroCone EuclideanCone ModP FontaineMazurTheory.Registers FontaineMazurTheory.Registers.Point
open FontaineMazurTheory.Placement (std)
open scoped BigOperators NNReal

namespace FontaineMazurTheory.DeRham.Loss

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {V V' Z Ω : Type} [AddCommGroup V] [Finite V] [AddCommGroup V'] [Finite V']
  [Finite Z] [Nonempty Z] [Finite Ω] [Nonempty Ω] {α α' : Point G Z}

def OnSample (α : Point G Z) : Prop := DependsOnVar α.filt (std Z 0).get

theorem OnSample.read (h : OnSample α) (P : Placement Z) : DependsOnVar (α.read P) P.get := by
  have := DependsOnVar.smul h (Placement.mover (std Z 0) P)
  rwa [← Placement.get_smul, Placement.mover_smul] at this

theorem OnSample.relabel (h : OnSample α) (e : Z ≃ Ω) : OnSample (relabel e α) :=
  (h.read ((std Ω 0).map e.symm)).mono fun _ _ eq => congrArg e.symm eq

theorem OnSample.sum {x : Point G Ω} (h : OnSample x) (h' : OnSample α) : OnSample (Point.sum x α) :=
  ((h.read (std (Ω × Z) 0).fst).mono fun _ _ => congrArg Prod.fst).coneAdd ((h'.read (std (Ω × Z) 0).snd).mono fun _ _ => congrArg Prod.snd)

theorem onSample_whole : OnSample (block G Z 1) := by
  rw [← info_id]; exact dependsOnVar_info (std Z 0).uniform.isLocal

theorem OnSample.lift (h : OnSample α) (f : Z → V) : OnSample (lift f α) := (onSample_whole.sum h).relabel _

theorem OnSample.onSample_nnreal_smul (h : OnSample α) (t : ℝ≥0) : OnSample (t • α) := DependsOnVar.nnreal_smul h t

theorem OnSample.add (h : OnSample α) (h' : OnSample α') : OnSample (α ∔ α') := DependsOnVar.coneAdd h h'

theorem filt_zero_sum (α : Point G Z) : (Point.sum (0 : Point G Ω) α).filt = α.read (std (Ω × Z) 0).snd := by
  rw [← read_std, sum_read, zero_read, zero_coneAdd]

def along (f : Z → V) (x : Point G V) (α : Point G Z) : Point G (V × Z) := relabel (shear f) (.sum x α)

theorem lift_eq (f : Z → V) (α : Point G Z) : lift f α = along f (block G V 1) α := rfl

theorem relabel_twice {A : Type} [Finite A] [Nonempty A] (e : Z ≃ Ω) (e' : Ω ≃ A) (α : Point G Z) :
    relabel e' (relabel e α) = relabel (e.trans e') α := G.points.relabel_relabel e e' α

theorem along_add (f : Z → V) (x x' : Point G V) (α α' : Point G Z) : along f x α ∔ along f x' α' = along f (x ∔ x') (α ∔ α') :=
  (G.points.relabel_coneAdd _ _ _).symm.trans (congrArg _ (G.points.sum_coneAdd_sum ..))

theorem along_neg_neg (f : Z → V) : along f (block G V (-1)) (block G Z (-1)) = block G _ (-1) :=
  (congrArg (relabel (shear f)) (G.points.sum_neg V Z)).trans (G.points.relabel_neg _)

theorem along_zero (x : Point G V) (α : Point G Z) : along 0 x α = .sum x α := by
  rw [along, show shear (0 : Z → V) = .refl _ by ext <;> simp]; exact G.points.relabel_refl _

theorem OnSample.along (h : OnSample α) (f : Z → V) : along f 0 α = .sum 0 α := by
  ext1
  rw [Loss.along, filt_relabel_perm, filt_zero_sum]
  exact h.read _ _ (by rw [← Placement.get_smul, Placement.smul_snd, Placement.perm_smul]; rfl)

theorem whole_add_neg : block G Z 1 ∔ block G Z (-1) = 0 := G.points.whole_coneAdd_neg

theorem along_neg (f : Z → V) : along f (block G V (-1)) 0 = .sum (block G V (-1)) 0 := by
  have (f : Z → V) : along f (block G V (-1)) 0 = .sum 0 (block G Z 1) ∔ block G _ (-1) := by
    rw [← onSample_whole.along f, ← along_neg_neg f, along_add, zero_coneAdd, whole_add_neg]
  rw [this, ← this 0, along_zero]

theorem OnSample.forget (h : OnSample α) (f : Z → V) : Loss.lift f α ∔ .sum (block G V (-1)) 0 = .sum 0 α := by
  rw [← along_neg f, lift_eq, along_add, whole_add_neg, coneAdd_zero, h.along]

theorem relabel_along {f : Z → V} {f' : Z → V'} (e : V ≃ V') (h : ∀ v z, e (v + f z) = e v + f' z) (x : Point G V) (α : Point G Z) :
    relabel (e.prodCongr (.refl Z)) (along f x α) = along f' (relabel e x) α := by
  have : Point.sum (relabel e x) α = relabel (e.prodCongr (.refl Z)) (.sum x α) :=
    ((G.points.relabel_prodCongr ..).trans (congrArg _ (G.points.relabel_refl α))).symm
  rw [along, along, this]
  simp only [relabel_twice]
  congr 1; ext v <;> simp [eq_sub_iff_add_eq, ← h]

theorem relabel_lift {f : Z → V} {f' : Z → V'} (e : V ≃ V') (h : ∀ v z, e (v + f z) = e v + f' z) (α : Point G Z) :
    relabel (e.prodCongr (.refl Z)) (lift f α) = lift f' α :=
  (relabel_along e h _ α).trans (congrArg (along f' · α) (G.points.relabel_whole e))

theorem along_pair (f : Z → V) (f' : Z → V') (x : Point G V) (x' : Point G V') (α : Point G Z) :
    relabel (.prodAssoc ..) (along (fun z => (f z, f' z)) (.sum x x') α) = along (fun z => f z.2) x (along f' x' α) := by
  have : Point.sum x (along f' x' α) = relabel ((Equiv.refl V).prodCongr (shear f')) (relabel (.prodAssoc ..) (.sum (.sum x x') α)) :=
    ((congrArg _ (G.points.relabel_prodAssoc x x' α)).trans <| (G.points.relabel_prodCongr ..).trans
      (congrArg (Point.sum · _) (G.points.relabel_refl x))).symm
  rw [along, along, this]
  simp only [relabel_twice]
  congr 1

theorem sum_whole : Point.sum (block G Ω 1) (block G Z 1) = block G _ 1 := G.points.sum_whole ..

theorem norm_lift_neg (f : Z → V) (α : Point G Z) : ‖lift f α ∔ block G _ (-1)‖ ^ 2 ≤ 2 * (‖α‖ ^ 2 + Real.log (Nat.card Z)) := by
  rw [← along_neg_neg f, lift_eq, along_add, whole_add_neg,
    show ‖along f 0 (α ∔ block G Z (-1))‖ = ‖α ∔ block G Z (-1)‖ from (G.points.norm_relabel ..).trans (G.points.norm_zero_sum _),
    norm_coneAdd_sq, ← show ‖block G Z (-1)‖ ^ 2 = _ from G.points.norm_neg_sq]
  linarith [EuclideanCone.dist_sq_eq α (block G Z (-1)), sq_nonneg (dist α (block G Z (-1)))]

theorem htLE_block (c : ℝ) : HtLE (block G Z c).filt 0 := htLE_zero_iff_step.2 (Registers.degGE_step _)

theorem height_read (α : Point G Z) (P : Placement Z) : height (α.read P) = height α.filt := (G.perm _).height_filt _

theorem height_block_sum (c : ℝ) (α : Point G Z) : height (Point.sum (block G Ω c) α).filt ≤ height α.filt := by
  rw [← read_std, sum_read]
  simpa only [height_read, htLE_zero_iff.1 (htLE_block c), zero_add] using
    height_coneAdd_le ((block G Ω c).read (std (Ω × Z) 0).fst) (α.read (std (Ω × Z) 0).snd)

theorem htLE_block_sum (c : ℝ) : HtLE (Point.sum (block G Ω c) (0 : Point G Z)).filt 0 :=
  htLE_zero_iff.2 (by simpa using height_block_sum (Ω := Ω) c (0 : Point G Z))

theorem OnSample.height_lift (h : OnSample α) (f : Z → V) : height (Loss.lift f α).filt = height α.filt := by
  refine le_antisymm ((height_read _ _).trans_le (height_block_sum 1 α)) ?_
  have := height_coneAdd_le (Loss.lift f α).filt (Point.sum (block G V (-1)) (0 : Point G Z)).filt
  rwa [← filt_coneAdd, h.forget, filt_zero_sum, height_read, htLE_zero_iff.1 (htLE_block_sum _), add_zero] at this

variable {β : Type} [Fintype β] [Nonempty β] {ϖ : Λ} {Δ μ c c' : ℝ} {L : Energy G β ϖ Δ}

variable (L) in
def PointFunctionalLE (μ : ℝ) (x : β → Point G Ω) (c : ℝ) : Prop := L.FiltrationFunctionalLECost μ (fun b => (x b).filt) c

variable {x x' : β → Point G Ω}

theorem pointFunctionalLE_read (P : Placement Ω) : L.FiltrationFunctionalLECost μ (fun b => (x b).read P) c ↔ PointFunctionalLE L μ x c :=
  ⟨fun h => by simpa only [Pi.smul_def, smul_read, Placement.mover_smul, read_std, PointFunctionalLE] using h.perm (Placement.mover P (std Ω 0)),
    fun h => Energy.FiltrationFunctionalLECost.perm h _⟩

theorem pointFunctionalLE_relabel (e : Ω ≃ Z) : PointFunctionalLE L μ (fun b => relabel e (x b)) c ↔ PointFunctionalLE L μ x c := pointFunctionalLE_read _

theorem pointFunctionalLE_zero_sum : PointFunctionalLE L μ (fun b => Point.sum (0 : Point G Z) (x b)) c ↔ PointFunctionalLE L μ x c := by
  simp only [PointFunctionalLE, filt_zero_sum]; exact pointFunctionalLE_read _

theorem PointFunctionalLE.fixed (h : PointFunctionalLE L μ x c) (pos : 0 < μ) {u : Point G Ω} (hu : HtLE u.filt 0) : PointFunctionalLE L μ (fun b => x b ∔ u) c :=
  (Energy.FiltrationFunctionalLECost.coneAdd h pos hu).le (add_zero c).le

theorem PointFunctionalLE.add {p q : ℝ≥0} (h : PointFunctionalLE L (μ / p) x c) (h' : PointFunctionalLE L (μ / q) x' c') (pos : 0 < μ) (hp : 0 < p) (hq : 0 < q) :
    PointFunctionalLE L (μ / (p + q)) (fun b => x b ∔ x' b) (c + c') := by
  have e {r : ℝ≥0} (hr : 0 < r) : μ / r = ((p / (p + q) * (r / p))⁻¹ : ℝ≥0) * (μ / (p + q)) := by push_cast; field_simp
  rw [e hp] at h
  rw [e hq] at h'
  have := (Energy.FiltrationFunctionalLECost.smul h (by positivity) (by positivity)).convex (Energy.FiltrationFunctionalLECost.smul h' (by positivity) (by positivity))
    (by positivity) (s := p / (p + q) * (p / p)) (t := p / (p + q) * (q / p)) (by field_simp)
  have ne {r : ℝ≥0} (hr : 0 < r) : p / (p + q) * (r / p) ≠ 0 := by positivity
  simp only [Pi.smul_apply, smul_inv_smul₀ (ne hp), smul_inv_smul₀ (ne hq)] at this
  exact this.le (le_of_eq (by push_cast; field_simp))

variable {f : β → Z → V} {f' : β → Z → V'}

theorem PointFunctionalLE.push (h : PointFunctionalLE L μ (fun b => lift (f b) α) c) (on : OnSample α) (pos : 0 < μ) (φ : V → V')
    (hφ : ∀ v b z, φ (v + f b z) = φ v + f' b z) : PointFunctionalLE L μ (fun b => lift (f' b) α) c := by
  have one : PointFunctionalLE L μ (fun b => lift (fun z => ((0 : V'), f b z)) α) c := by
    rw [← pointFunctionalLE_relabel (.prodAssoc ..)]
    convert ((pointFunctionalLE_zero_sum (Z := V')).2 h).fixed pos (htLE_block_sum 1) using 2 with b
    rw [lift_eq, ← sum_whole, along_pair, ← along_zero, ← along_zero, along_add, zero_coneAdd, coneAdd_zero]; rfl
  have two : PointFunctionalLE L μ (fun b => lift (fun z => (f b z, f' b z)) α) c := by
    convert (pointFunctionalLE_relabel (((shear φ).symm.trans (.prodComm ..)).prodCongr (.refl Z))).2 one using 2 with b
    exact (relabel_lift _ (fun v z => by simp [hφ, add_assoc]) α).symm
  rw [← pointFunctionalLE_zero_sum (Z := V)]
  convert ((pointFunctionalLE_relabel (.prodAssoc ..)).2 two).fixed pos (htLE_block_sum (-1)) using 2 with b
  rw [lift_eq (V := V × V'), ← sum_whole, along_pair]
  exact ((on.lift _).forget _).symm

theorem PointFunctionalLE.second (h : PointFunctionalLE L μ (fun b => lift (f' b) α) c) (on : OnSample α) (f : β → Z → V) :
    PointFunctionalLE L μ (fun b => along (fun z => (f b z, f' b z)) (.sum 0 (block G V' 1)) α) c := by
  rw [← pointFunctionalLE_relabel (.prodAssoc ..)]
  simpa only [along_pair, ← lift_eq, (on.lift _).along, pointFunctionalLE_zero_sum] using h

theorem PointFunctionalLE.pair {p q : ℝ≥0} (h : PointFunctionalLE L (μ / p) (fun b => lift (f b) α) c) (h' : PointFunctionalLE L (μ / q) (fun b => lift (f' b) α') c')
    (on : OnSample α) (on' : OnSample α') (pos : 0 < μ) (hp : 0 < p) (hq : 0 < q) :
    PointFunctionalLE L (μ / (p + q)) (fun b => lift (fun z => (f b z, f' b z)) (α ∔ α')) (c + c') := by
  convert ((pointFunctionalLE_relabel ((Equiv.prodComm ..).prodCongr (.refl Z))).2 (h.second on f')).add (h'.second on' f) pos hp hq using 2 with b
  rw [relabel_along (f' := fun z => (f b z, f' b z)) _ fun _ _ => rfl, along_add, lift_eq, ← sum_whole]
  congr 1
  exact ((congrArg (· ∔ _) (G.points.relabel_prodComm ..)).trans ((G.points.sum_coneAdd_sum ..).trans (by simp))).symm

theorem pointFunctionalLE_sum {ι : Type} {s : Finset ι} (ne : s.Nonempty) {f : ι → β → Z → V} (h : ∀ i, PointFunctionalLE L μ (fun b => lift (f i b) α) c)
    (on : OnSample α) (pos : 0 < μ) : PointFunctionalLE L (μ / s.card) (fun b => lift (fun z => ∑ i ∈ s, f i b z) ((s.card : ℝ≥0) • α)) (s.card * c) := by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton i => simpa using h i
  | cons i s _ ne ih =>
    have := PointFunctionalLE.pair (p := s.card) (q := 1) (α' := (1 : ℝ≥0) • α) (f' := f i) (c' := c) ih (by simpa using h i) (on.onSample_nnreal_smul _) (on.onSample_nnreal_smul _) pos
      (mod_cast ne.card_pos) one_pos
    rw [smul_coneAdd_smul] at this
    simp only [Finset.card_cons, Nat.cast_succ, add_one_mul]
    exact this.push (on.onSample_nnreal_smul _) (by positivity) (fun v => v.1 + v.2) fun v b z => by simp only [Finset.sum_cons, Prod.fst_add, Prod.snd_add]; abel

omit [Finite V] [Finite V'] in
theorem exists_top {A : Type} [AddCommGroup A] (i : A →+ V) (q : A →+ V') (ker : ∀ a, i a = 0 → q a = 0) :
    ∃ φ : V → V', ∀ v a, φ (v + i a) = φ v + q a := by
  have (v : V) : ∃ a, i a = v - (v : V ⧸ i.range).out :=
    (QuotientAddGroup.eq_iff_sub_mem (N := i.range)).1 (QuotientAddGroup.out_eq' _).symm
  choose s hs using this
  refine ⟨fun v => q (s v), fun v a => ?_⟩
  rw [← map_add, ← sub_eq_zero, ← map_sub]
  refine ker _ ?_
  rw [map_sub, map_add, hs, hs, QuotientAddGroup.mk_add_of_mem v (show i a ∈ i.range from ⟨a, rfl⟩)]; abel

theorem loss_lift_le {m : Type} [Fintype m] {N k : ℕ} [NeZero N] (hk : 0 < k) {κ : Fin k → β → ZMod N} {t : β → m → V}
    (relations : ∀ n : β → ℤ, (∀ i, ∑ b, n b * κ i b = 0) → ∀ j, ∑ b, n b • t b j = 0) (e : Z → m → ℤ) (on : OnSample α)
    (fin : height α.filt ≠ ⊤) {μ : ℝ≥0} (pos : 0 < μ) (le : ∀ i, L ((k * μ) • fun b => (lift (fun z j => κ i b * e z j) α).filt) ≤ c) :
    L (μ • fun b => (lift (fun z => ∑ j, e z j • t b j) ((k : ℝ≥0) • α)).filt) ≤ c := by
  classical
  have hϖ := size_pos L.isEnergy.pos
  have each (i) : PointFunctionalLE L (k * μ : ℝ≥0) (fun b => lift (fun z j => κ i b * e z j) α) ((height α.filt).toReal + size ϖ / (k * μ : ℝ≥0) * c) :=
    (L.filtrationFunctionalLECost_of_htLE _ fun b => htLE_iff.2 (by rw [on.height_lift]; exact ⟨fin, le_rfl⟩)).le (by rw [Real.toNNReal_coe]; gcongr; exact le i)
  have all := pointFunctionalLE_sum (s := .univ) ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun i => (each i).push (V' := Fin k → m → ZMod N) on (by positivity)
    (f' := fun b z => Pi.single i fun j => κ i b * e z j) (fun v => Pi.single i v) fun _ _ _ => by rw [Pi.single_add]) on (by positivity)
  simp only [Finset.card_univ, Fintype.card_fin, NNReal.coe_mul, NNReal.coe_natCast, mul_div_cancel_left₀ _ (show (k : ℝ) ≠ 0 by positivity)] at all
  obtain ⟨φ, hφ⟩ := exists_top (A := β → m → ℤ) (.mk' (fun n i j => ∑ b, n b j * κ i b) fun _ _ => by ext; simp [add_mul, Finset.sum_add_distrib])
    (.mk' (fun n => ∑ j, ∑ b, n b j • t b j) fun _ _ => by simp [add_smul, Finset.sum_add_distrib])
    fun n h => Finset.sum_eq_zero fun j _ => relations (n · j) (fun i => congr($h i j)) j
  have := Energy.FiltrationFunctionalLECost.height_add_le <| all.push (f' := fun b z => ∑ j, e z j • t b j) (on.onSample_nnreal_smul _) pos φ fun v b z => by
    rw [Finset.univ_sum_single fun i j => κ i b * e z j]
    simpa [mul_comm] using hφ v fun b' j => if b' = b then e z j else 0
  simp only [(on.onSample_nnreal_smul _).height_lift, filt_smul, height_smul, Fintype.expect_const, ENNReal.toReal_mul, ENNReal.coe_toReal,
    NNReal.coe_natCast, Real.toNNReal_coe, mul_add, add_le_add_iff_left] at this
  exact le_of_mul_le_mul_left (this.trans_eq (by field_simp)) (by positivity)

end FontaineMazurTheory.DeRham.Loss
