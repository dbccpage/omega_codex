import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.Jets
import Gln.GaussianModel.SteinbergForms.Canonical.Rigidity
import Gln.GaussianModel.SteinbergForms.FilledFibre.Discs.MatrixCounts
import Gln.GaussianModel.RankTwo.SecondReduction.Series.ValuedEmbeddings.ReducedTests

noncomputable section

namespace SteinbergForms.Cover.Lengths
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub HodgeMetricFramesVote
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (toMap)
open Filling.FilledFibreForms (Rep Packing columns columns_within diag_within)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {ι κ μ m : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Finite m]
  {U : Set Site} {ε θ : ℝ} {A : Y.Pt → K.Sub κ} {X X' : K.Sub κ} {D F : Filling.Divisor n}
set_option linter.unusedSectionVars false

variable (Y) in
abbrev valueHom : Y.ringOff Y.sites →+* Bop K := (Rep.jets Y.gauss 0).φ

abbrev pointHom (y : Y.Pt) : Y.ringOff Y.sites →+* Bop K := (Rep.point y).φ

theorem reads_range (g : Matrix κ ι (Y.ringOff Y.sites)) : Reads Y (fun y => (toMap (g.map (pointHom y))).range) (toMap (g.map (valueHom Y))).range := by
  have := Reads.top.image (Y := Y) (g := g.map Subtype.val) fun k i => (g k i).2
  simp only [gaussValueMap, ← toMap_eq] at this; exact this

abbrev matrixLattice (g : Matrix κ ι (Bop K)) : K.Mod κ := (toMap g).act (ball 0)

@[simp] theorem matrixLattice_within_ball (g : Matrix κ ι (Bop K)) (t) : matrixLattice g ≲ ball t := Bop.act_toMap_within _ |>.trans (ball_within_ball ..)

theorem matrixLattice_within_ball_sup (g : Matrix κ ι (Bop K)) {t Z} : matrixLattice g ≲ ball t ⊔ Z := (matrixLattice_within_ball g t).trans_le le_sup_left

theorem act_diag_pow (a : K.Map Unit Unit) (N : K.Mod Unit) : (diag m a).act (N.pow m) ≤ (a.act N).pow m :=
  act_le_iff.2 fun x h => (mem_preact _).2 (mem_pow.2 fun j => (mem_act _).2 ⟨_, mem_pow.1 h j, by simp [diag_apply]⟩)

theorem columns_top (g : Matrix κ ι (Bop K)) : columns (⊤ : K.Sub m) g = (matrixLattice g).left m := by rw [columns, lat_top, ball_right, ← ball_left, act_left]

theorem left_inj {M N : K.Mod κ} (h : M.left Unit = N.left Unit) : M = N := by ext x; simpa using SetLike.ext_iff.1 h (x ·.1)

theorem matrixLattice_row_eq_sup (f : ι → Bop K) : matrixLattice (.of fun _ : Unit => f) = Finset.univ.sup (f · |>.lattice) := left_inj <| by
  rw [← columns_top, Canonical.columns_row]; ext; simp [Bop.lattice]

theorem columns_fromCols (V : K.Sub m) (f : Matrix κ ι (Bop K)) (g : Matrix κ μ (Bop K)) : columns V (f.fromCols g) = columns V f ⊔ columns V g := by
  ext z; simp only [columns, Lin.Sub.mem_sup, mem_act, exists_exists_and_eq_and, mem_right]
  exact ⟨fun ⟨x, h, e⟩ => ⟨fun p => x (.inl p.1, p.2), (h <| .inl ·), fun p => x (.inr p.1, p.2), (h <| .inr ·), e ▸ by ext; simp [Bop.onMap_toMap_apply]⟩,
    fun ⟨x, h, y, k, e⟩ => ⟨fun p => p.1.elim (fun i => x (i, p.2)) fun i => y (i, p.2), Sum.forall.2 ⟨h, k⟩, e ▸ by ext; simp [Bop.onMap_toMap_apply]⟩⟩

theorem matrixLattice_fromCols (f : Matrix κ ι (Bop K)) (g : Matrix κ μ (Bop K)) : matrixLattice (f.fromCols g) = matrixLattice f ⊔ matrixLattice g :=
  left_inj (by simp only [left_sup, ← columns_top, columns_fromCols])

theorem len_ball_sup {M N : K.Mod m} (a : M ≲ ball θ) (b : N ≲ ball θ) : len M (ball θ ⊔ N) = len (M ⊔ N) (ball θ) - len N (ball θ) := by
  rw [len_sup_eq _ _ _ (sup_within_iff.2 ⟨a, b⟩), sup_comm, add_sub_cancel_right]

variable (Y) in
def Even (a : (Y.ringOff Y.sites →+* Bop K) → ℝ) : Prop := ∃ g, Bdd g ∧ (∀ᶠ y in Y.gauss.mean.ae, a (pointHom y) = g y) ∧ a (valueHom Y) = Y.gauss.mean g

theorem Even.comb {a b c} (r s : ℝ) (e : ∀ φ, c φ = r * a φ + s * b φ) : Even Y a → Even Y b → Even Y c := fun ⟨f, _, h, p⟩ ⟨g, _, k, q⟩ =>
  ⟨fun y => r * f y + s * g y, by fun_prop, by filter_upwards [h, k] with y h k; rw [e, h, k], by rw [e, p, q]; simp⟩

theorem Even.eq {a f} (h : Even Y a) (e : ∀ᶠ y in Y.gauss.mean.ae, a (pointHom y) = f y) (b : Bdd f) : a (valueHom Y) = Y.gauss.mean f :=
  have ⟨_, c, h, p⟩ := h; p.trans (Y.gauss.mean.congr_ae ((h.and e).mono fun _ h => h.1.symm.trans h.2) c b)

theorem len_columns_jets_eq_rk_mul_len_matrixLattice (f : Matrix κ ι (Y.ringOff Y.sites)) (t) : Even Y (fun φ => len (matrixLattice (f.map φ)) (ball t)) ∧
    ∀ E, len (columns (Y.gauss.jets E) (f.map (valueHom Y))) (ball t) = rk (Y.frame E) * len (matrixLattice (f.map (valueHom Y))) (ball t) := by
  obtain ⟨S, c, o⟩ := Y.exists_sites fun p : κ × ι => (f p.1 p.2).2.1
  obtain ⟨r, u, w, a, b, h⟩ := FilledFibreForms.exists_pack K ι κ (Y.countable.union c)
  obtain ⟨p, e⟩ : ∃ p, ∀ ρ : Rep Y.toFrames, ∑ i, u i * ∑ j, f.map ρ.φ i j * w j = ρ.φ p :=
    ⟨∑ i, Y.constOff (u i) ((a i).mono (by simp)) * ∑ j, f i j * Y.constOff (w j) ((b j).mono (by simp)), fun ρ => by simp [ρ.const]⟩
  have k (ρ : Rep Y.toFrames) : len (matrixLattice (f.map ρ.φ)) (ball t) = r * len (ρ.φ p).lattice (ball t) := by
    have := (h (m := Unit) (f := f.map ρ.φ) (Class.top _) fun i j => ρ.on (o (i, j))).1 t
    rw [e, columns_top, ← ball_left, len_left _ _ (matrixLattice_within_ball ..)] at this
    simpa [Bop.lattice] using this
  obtain ⟨D, mem⟩ := p.2.1
  obtain ⟨s, z⟩ := Y.gauss.exists_vanishes mem
  refine ⟨⟨fun y => r * lenIn (s - Y.gauss.height D) t (p.1 y), by fun_prop, z.ae.mono fun y l => (k _).trans (congrArg _ (FilledFibreForms.lenIn_eq l t).symm), (k _).trans ?_⟩, fun E => ?_⟩
  · rw [Weight.const_mul]
    exact congrArg _ ((FilledFibreForms.lenIn_eq ((Y.gauss.vanishes_iff_value mem p.2.2).1 z) t).symm.trans (Y.gauss.lenIn_value _ _ mem p.2.2))
  rw [(h (f := f.map (valueHom Y)) (V := Y.gauss.jets E) (On.inl (Rep.jets Y.gauss E).on_space) fun i j => (Rep.jets Y.gauss 0).on (o (i, j))).1, e, k, mul_left_comm]
  exact congrArg _ (Y.gauss.len_onJets mem p.2.2 E t)

theorem even_len (f : Matrix κ ι (Y.ringOff Y.sites)) (g : Matrix κ μ (Y.ringOff Y.sites)) (t) : Even Y (fun φ => len (matrixLattice (f.map φ)) (ball t ⊔ matrixLattice (g.map φ))) ∧
    ∀ E, len (columns (Y.gauss.jets E) (f.map (valueHom Y))) (ball t ⊔ columns (Y.gauss.jets E) (g.map (valueHom Y))) =
      rk (Y.frame E) * len (matrixLattice (f.map (valueHom Y))) (ball t ⊔ matrixLattice (g.map (valueHom Y))) := by
  simp only [len_ball_sup (matrixLattice_within_ball ..) (matrixLattice_within_ball ..), len_ball_sup (columns_within _) (columns_within _), ← matrixLattice_fromCols, ← columns_fromCols,
    ← Matrix.fromCols_map, (len_columns_jets_eq_rk_mul_len_matrixLattice ..).2, mul_sub, implies_true, and_true]
  exact .comb 1 (-1) (fun _ => by ring) (len_columns_jets_eq_rk_mul_len_matrixLattice (f.fromCols g) t).1 (len_columns_jets_eq_rk_mul_len_matrixLattice g t).1

theorem even_gap (g : Matrix κ μ (Y.ringOff Y.sites)) (p : 0 ≤ θ) : Even Y fun φ => len (lat (toMap (g.map φ)).range) (ball θ ⊔ matrixLattice (g.map φ)) := by
  have r : Even Y fun φ => rk (toMap (g.map φ)).range :=
    ⟨_, by fun_prop, .of_forall fun _ => rfl, (reads_range g).rk_eq⟩
  refine .comb θ 1 (fun φ => ?_) r (.comb 1 (-1) (fun _ => rfl) (len_columns_jets_eq_rk_mul_len_matrixLattice g 0).1 (len_columns_jets_eq_rk_mul_len_matrixLattice g θ).1)
  have e : span (matrixLattice (g.map φ)) = (toMap (g.map φ)).range := by simp
  rw [← len_lat_ball _ p, len_eq_of_le_right _ (le_sup_left (b := matrixLattice (g.map φ))) (lat_within_ball ..), len_eq_of_le_right _ (ball_le_ball p) (matrixLattice_within_ball ..), ← e,
    len_congr_left (Y := matrixLattice (g.map φ) ⊓ ball 0) (X := lat _ ⊓ _)]
  · ring
  generalize matrixLattice (g.map φ) = M
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le_sup_right (le_inf (inf_le_inf_right _ (span_le_iff.1 le_rfl)) (inf_le_of_left_le le_sup_right)) _)
  grw [lat_le_ball, inf_comm, sup_inf_assoc_of_le _ (ball_le_ball p), sup_comm]

variable (Y) in
theorem exists_wide (F) {a b : ℝ} (l : a < b) : ∃ E : Filling.Divisor n, E.Ample ∧ Y.gauss.height E = 0 ∧ rk (Y.frame (F + E)) * a < rk (Y.frame E) * b := by
  have one : (Divisor.std n 1).Ample := by simp [Divisor.Ample]
  obtain ⟨t, p, k⟩ := ((((Divisor.continuous_volume F (.std n 1)).tendsto 0).mul_const a).eventually_lt_const (u := (Divisor.std n 1).volume * b)
    (by simpa using mul_lt_mul_of_pos_left l one.volume_pos)).exists_gt
  have q := inv_pos.2 p; have := Y.unit_pos
  refine ⟨t⁻¹ • .std n 1, fun _ => by simpa, by simp, ?_⟩
  rw [← inv_smul_smul₀ p.ne' F, ← smul_add]
  simp only [Y.rk_frame, Divisor.volume_smul q.le, mul_assoc]; gcongr

variable (m) in
def rowAct (f : ι → Bop K) : K.Map (ι × m) m := ∑ j, (diag m (Bop.val (f j))).comp (.ofMat (.pull (j, ·)))

theorem rowAct_apply (f : ι → Bop K) (x) : sub.onMap (rowAct m f) x = ∑ j, sub.onMap (diag m (Bop.val (f j))) fun k => x (j, k) := by simp [rowAct]

theorem rowAct_right (f : ι → Bop K) (M : K.Mod (ι × m)) : ((rowAct m f).act M).right Unit = ((toMap (.of fun _ => f)).left m).act M := by
  ext z; simp [mem_act, funext_iff, rowAct_apply, Bop.onMap_toMap_apply, diag_apply, Unique.forall_iff]

theorem exists_sources {S : K.Mod (ι × _)} (l : S ≤ (lat (Y.frame D)).right ι) : ∃ X : ι → K.Map (ι × Fin (Y.dim D)) _, (∀ j, (X j).act (ball 0) ≤ Y.gauss.lattice D) ∧
    ∀ {F} {c : ι → Y.ringOff Y.sites}, (∀ j, Y.gauss.Integral (F - D) (c j)) → letI B := (∑ j, (Y.act D F (c j)).comp (X j)).act (ball 0)
      B ≤ Y.gauss.lattice F ∧ ∀ E, (Y.gauss.jet F E).act B = (rowAct _ (valueHom Y <| c ·)).act (((Y.gauss.jet D E).right ι).act S) := by
  obtain ⟨X, rfl⟩ := FilledFibreForms.exists_act_ball (M := S) (l.trans_within (lat_right (κ := ι) (Y.frame D) ▸ lat_within_ball ..))
  have le j : ((Lin.Map.ofMat (.pull (j, ·))).comp X).act (ball 0) ≤ Y.gauss.lattice D := by
    grw [act_comp, l, act_ofMat, Y.gauss_lattice, map_le_iff]; exact fun x h => by simpa using mem_right.1 h j
  refine ⟨_, le, fun {F c} h => ⟨Finset.sum_induction _ (Lin.Map.act · _ ≤ _) (fun _ _ a b => (act_add_le ..).trans (sup_le a b)) (by simp) fun j _ => ?_, fun E => ?_⟩⟩
  · grw [act_comp, le, Y.gauss.act_le_lattice (h j) (c j).2.2]
  have k j w := congr($(Y.gauss.jet_act E (h j).1 (c j).2.2) w)
  simp only [← act_comp, Lin.Map.comp_apply] at k ⊢
  congr 1; ext : 1; simp [k, rowAct, valueHom]

theorem exists_integral {α : Type} [Finite α] (c : α → Y.ringOff Y.sites) (θ) : ∃ (H : _) (t : ℝ) (p : Y.ringOff Y.sites), valueHom Y p = Bop.power K t ∧
    0 < t + θ + Y.gauss.height H ∧ ∀ a, Y.gauss.Integral H (p * c a :) := by
  obtain ⟨H, -, m⟩ := Y.exists_divisor (c · |>.2.1)
  obtain ⟨t, l, i⟩ := ((eventually_gt_atTop (-θ - Y.gauss.height H)).and (eventually_all.2 fun a => Y.gauss.eventually_integral (m a))).exists
  exact ⟨H, t, Y.constOff _ (Bop.on_power _ t), Rep.const .., by linarith, i⟩

theorem rowAct_power (t) (f : ι → Bop K) (M) : (rowAct m ((Bop.power K t).1 * f ·)).act M = twist t ((rowAct m f).act M) := by
  rw [← act_scalarMap, ← act_comp]; congr 1; ext : 1; simp [rowAct, FilledFibreForms.diag_scalarMap]

theorem len_twist_ball {M : K.Mod m} (w : M ≲ ball 0) (t) : len (twist t M) (ball (t + θ)) = len M (ball θ) := by rw [← twist_ball, len_twist _ _ _ (w.trans (ball_within_ball ..))]

theorem rowAct_within (f : ι → Bop K) {M} (w : M ≲ ball 0) : (rowAct m f).act M ≲ ball θ := by
  refine (w.act _).trans (LE.le.trans_within (Y := Finset.univ.sup fun j => (diag m (Bop.val (f j))).act (ball 0)) ?_ (finsetSup_within_iff.2 fun _ _ => diag_within _))
  refine act_le_iff.2 fun x h => (mem_preact _).2 (rowAct_apply f x ▸ sum_mem fun j m => SetLike.le_def.1 (Finset.le_sup m) ((mem_act _).2 ⟨_, ?_, rfl⟩))
  rw [← ball_right] at h; exact mem_right.1 h j

theorem jet_lat (z : Y.gauss.height D = 0) : (Y.gauss.jet D D).act (lat (Y.frame D)) = lat (Y.gauss.jets D) := by
  simpa [z, Y.gauss_lattice] using Y.gauss.onto (le_refl (Divisor.deg D))

theorem depth_sum {c s : ι → Y.ringOff Y.sites} (h : ∀ j, Y.gauss.Integral (F - D) (c j)) (k : ∀ j, Y.gauss.Integral D (s j)) (θ) :
    Y.gauss.depth F (θ + Y.gauss.height F) (∑ j, c j * s j) = len (∑ j, valueHom Y (c j) * valueHom Y (s j)).lattice (ball θ) := by
  have := Y.gauss.depth_eq_value (D := F) (a := (∑ j, c j * s j :)) (by push_cast; exact .sum fun j _ => (h j).mul (k j)) (∑ j, c j * s j).2.2 (θ + Y.gauss.height F)
  rw [add_sub_cancel_right] at this
  simp only [← map_mul, ← map_sum]
  exact .trans (by push_cast; rfl) this

theorem norm_value_le {s : Y.ringOff Y.sites} (h : Y.gauss.Integral D s) (z : Y.gauss.height D = 0) : ‖valueHom Y s‖ ≤ 1 :=
  Bop.norm_le_one_iff.2 (by simpa [z, valueHom] using (Y.gauss.vanishes_iff_value h.1 s.2.2).1 h.vanishes)

theorem exists_generator (h : ι → Y.ringOff Y.sites) (θ) (e : 0 < ε) : ∃ x : ι → Y.ringOff Y.sites, (∀ j, ‖valueHom Y (x j)‖ ≤ 1) ∧
    len (Finset.univ.sup fun j => (valueHom Y (h j)).lattice) (ball θ) - ε ≤ len (∑ j, valueHom Y (h j) * valueHom Y (x j)).lattice (ball θ) := by
  obtain ⟨H, t, p, eq, -, i⟩ := exists_integral h θ
  obtain ⟨D, -, z, wide⟩ := exists_wide Y H (sub_lt_self (len (Finset.univ.sup fun j => (valueHom Y (h j)).lattice) (ball θ)) e)
  rw [← add_sub_cancel_right H D] at i
  obtain ⟨X, x, k⟩ := exists_sources (le_refl ((lat (Y.frame D)).right ι))
  obtain ⟨s, m, big⟩ := Y.gauss.exists_forms (A := Unit) (D := fun _ => D) (F := fun _ => H + D) X x fun _ j => ⟨(i j).1, (p * h j).2.2⟩
  replace big := (big ()).2.2 (t + θ + Y.gauss.height (H + D)) (k i).1
  have all := (len_columns_jets_eq_rk_mul_len_matrixLattice (.of fun _ : Unit => h) θ).2 D
  rw [show (Matrix.of fun _ : Unit => h).map (valueHom Y) = .of fun _ j => valueHom Y (h j) from rfl, matrixLattice_row_eq_sup, columns, ← rowAct_right, ← ball_right,
    len_right _ _ (rowAct_within _ (by simp [← lat_right])), Nat.card_unique, Nat.cast_one, one_mul] at all
  grw [← Y.gauss.len_jet_le D _ (k i).1.within, (k i).2, act_right, jet_lat z, depth_sum (s := fun j => ⟨s j, ⟨_, (m j).1.1⟩, (m j).2⟩) i (m · |>.1)] at big
  simp only [map_mul, eq, mul_assoc, ← Finset.mul_sum, add_sub_cancel_right] at big
  rw [rowAct_power, FilledFibreForms.lattice_power_mul, len_twist_ball (Bop.lattice_within _), len_twist_ball (rowAct_within _ (by simp [← lat_right])), all] at big
  exact ⟨_, fun j => norm_value_le (s := ⟨s j, ⟨_, (m j).1.1⟩, (m j).2⟩) (m j).1 z,
    (lt_of_mul_lt_mul_left (wide.trans_le big) (rk_nonneg _)).le⟩

theorem act_jets_le {a : Y.ringOff Y.sites} (l : ‖valueHom Y a‖ ≤ 1) (E) : (diag _ (Bop.val (valueHom Y a))).act (lat (Y.gauss.jets E)) ≤ lat (Y.gauss.jets E) :=
  le_inf ((act_mono _ inf_le_left).trans (by rw [act_sub, sub_le_sub_iff_le]; exact (Rep.jets Y.gauss E).stable a))
    (by simpa using FilledFibreForms.diag_le_ball (Bop.norm_le_one_iff.1 l) (lat_le_ball (Y.gauss.jets E)))

theorem inf_pow_le {h : ι → Y.ringOff Y.sites} {i} (full : valueHom Y (h i) = Bop.power K θ) (E) :
    sub (Y.gauss.jets E) ⊓ (Finset.univ.sup fun j => (valueHom Y (h j)).lattice).pow _ ≤
      Finset.univ.sup fun j => (diag _ (Bop.val (valueHom Y (h j)))).act (lat (Y.gauss.jets E)) := by
  set N := Finset.univ.sup fun j => (valueHom Y (h j)).lattice
  set Z := Finset.univ.sup fun j => (diag _ (Bop.val (valueHom Y (h j)))).act (lat (Y.gauss.jets E))
  have lo : ball θ ≤ N := Finset.le_sup_of_le (Finset.mem_univ i) (by rw [full]; simp [Bop.lattice])
  have w t : N ≲ ball t := finsetSup_within_iff.2 fun _ _ => Bop.lattice_within_ball ..
  obtain ⟨t, p, hi⟩ : ∃ t ≥ 0, twist t (sub (Y.gauss.jets E) ⊓ N.pow _) ≤ Z := by
    obtain ⟨s, l⟩ := within_ball_iff.1 (w 0)
    refine ⟨|θ - s|, abs_nonneg _, Finset.le_sup_of_le (Finset.mem_univ i) ?_⟩
    grw [full, l, ball_pow, Bop.val_power, FilledFibreForms.diag_scalarMap, act_scalarMap, twist_lat, Hom.map_inf, twist_sub, twist_ball]
    exact inf_le_inf_left _ (ball_le_ball (by linarith [le_abs_self (θ - s)]))
  refine (len_eq_zero ⟨t, hi⟩).1 (le_antisymm (le_of_forall_pos_le_add fun ε e => ?_) (len_nonneg ..))
  obtain ⟨δ, e, small⟩ := exists_pos_mul_lt e ((1 + t) * Y.dim E)
  obtain ⟨x, int, big⟩ := exists_generator h (θ + 1) e
  have le : (∑ j, valueHom Y (h j) * valueHom Y (x j)).lattice ≤ N := Bop.lattice_le_sup_iff.2 ⟨_, int, rfl⟩
  have stable : (diag _ (Bop.val (∑ j, valueHom Y (h j) * valueHom Y (x j)))).image (Y.gauss.jets E) ≤ Y.gauss.jets E := by
    simp only [← map_mul, ← map_sum (valueHom Y)]; exact (Rep.jets Y.gauss E).stable _
  have inside : (diag _ (Bop.val (∑ j, valueHom Y (h j) * valueHom Y (x j)))).act (lat (Y.gauss.jets E)) ≤ Z := by
    simp only [map_sum, map_mul]
    exact Finset.sum_induction _ (Lin.Map.act · _ ≤ _) (fun _ _ a b => (act_add_le ..).trans (sup_le a b)) (by simp) fun j m =>
      Finset.le_sup_of_le m (by grw [act_mul, act_jets_le (int j)])
  generalize ∑ j, valueHom Y (h j) * valueHom Y (x j) = s at big le stable inside
  change len N _ - _ ≤ _ at big
  clear_value N Z; generalize Y.gauss.jets E = J at *
  have one := le_add_of_nonneg_right (a := θ) zero_le_one
  have count : 1 - s.count (θ + 1) ≤ δ := by
    rw [len_eq_of_le_right _ (ball_le_ball one) (w _), inf_eq_right.2 lo, len_ball_ball one] at big
    have : len s.lattice _ - len s.lattice _ ≤ _ := (s.len_sub_len_mem one).2
    simp at big this; linarith [len_mono_left le _ (w θ)]
  obtain ⟨b, deep, rank⟩ := Discs.exists_left_inverse .one (mul_one s) (θ + 1)
  obtain ⟨e, proj, r, fix⟩ := Bop.exists_left_proj (1 - b * s)
  replace fix : (1 - e) * b * s = 1 - e := .symm (sub_eq_zero.1 (by rw [mul_assoc, ← mul_one_sub, one_sub_mul, fix, sub_self]))
  replace deep := proj.compl.deep.mul deep (θ := -(θ + 1))
  generalize (1 - e) * b = c at fix deep
  have l := inf_le_inf_left (sub J) (show (s.lattice ⊔ ball (θ + 1)).pow _ ≤ N.pow _ by grw [le, ball_le_ball one, lo, sup_idem])
  have near : N.pow (Fin (Y.dim E)) ≲ (s.lattice ⊔ ball (θ + 1)).pow _ := by gcongr; exact (w _).trans_le le_sup_right
  have a := len_inf_inf _ _ _ _ (le_refl (sub J)).within near
  rw [len_self, len_pow _ _ ((w _).trans_le le_sup_right), Nat.card_fin] at a
  have k := FilledFibreForms.length_le_excess (A := (diag _ (Bop.val s)).image (J ⊓ (diag _ (Bop.val e)).ker)) p ((twist_le_twist le_rfl l).trans hi) (by
    grw [← inside, inf_le_right (a := sub J), inf_comm, ← act_sub, ← act_inf_preact]
    refine act_mono _ fun z ⟨a, b⟩ => ?_
    rw [Hom.map_inf, Hom.map_preimage, Lax.map_bot] at a
    have le : (diag (Fin (Y.dim E)) (Bop.val c)).act ((s.lattice ⊔ ball (θ + 1)).pow _) ≤ ball 0 := by
      grw [act_diag_pow, act_sup, ← Bop.lattice_mul, fix, Bop.deep_iff.1 proj.compl.deep, act_ball, ← Bop.lattice, Bop.deep_iff.1 deep]; simp [-neg_add_rev]
    have := le ((mem_act _).2 ⟨_, (mem_preact _).1 b, rfl⟩)
    rw [← Lin.Map.mul_apply, ← Hom.onMap_mul, ← map_mul, ← map_mul, fix, map_sub, map_sub, Hom.onMap_sub, Lin.Map.sub_apply,
      Lin.Sub.mem_bot.1 (Lin.Map.mem_preimage.1 a.2)] at this
    exact ⟨a.1, by simpa using this⟩)
  have ker : (diag (Fin (Y.dim E)) (Bop.val c)).image ((diag _ (Bop.val s)).image (J ⊓ (diag _ (Bop.val e)).ker)) ≥ J ⊓ (diag _ (Bop.val e)).ker := fun z m => by
    rw [← Lin.Map.image_comp, ← Lin.Map.mul_eq_comp, ← map_mul, ← map_mul, fix]
    exact Lin.Map.mem_image.2 ⟨z, m, by simpa using m.2⟩
  grw [excess_mono₃ (span_le_iff.2 inf_le_left) le_rfl, excess_of_ge₂ ((Lin.Map.image_mono _ inf_le_left).trans stable), ← (rk_mono ker).trans (Lin.Map.rk_image_le ..), ← excess_eq_rank_sub_rank_inf₂,
    excess_mono₃ le_top (show (Bop.val e).ker.pow _ ≤ _ from fun z m => by simpa [funext_iff, diag_apply, Unique.forall_iff] using m), ← pow_top, excess_pow,
    ← Lin.Map.rk_image, ← Bop.rank, r, rank, Bop.rank_one, count, Nat.card_fin] at k
  rw [len_eq_of_le_left le _ (w _)] at big
  linear_combination len_triangle (sub J ⊓ N.pow _) _ _ (inf_le_left.within.inf (inf_le_right.trans_within near)) (l.trans_within ⟨t, hi⟩) + a + k + (Y.dim E : ℝ) * big + small.le

section
variable (P : Packing K κ U) (l : κ)

def fold : Matrix Unit κ (Bop K) := .of fun _ j => P.u j * P.w l
def unfold : Matrix κ Unit (Bop K) := .of fun j _ => P.u l * P.w j

theorem norm_u_mul_w_le_one (i j) : ‖P.u i * P.w j‖ ≤ 1 := by grw [norm_mul_le, P.norm_u, P.norm_w, mul_one]

theorem unfold_fold : (toMap (unfold P l)).comp (toMap (fold P l)) = diag κ (Bop.val (P.u l * P.w l)) := by
  ext x j
  rw [← Bop.toMap_mul, Bop.toMap_apply, Fintype.sum_eq_single j fun i n => ?_] <;>
    simp only [Matrix.mul_apply, Fintype.sum_unique, unfold, fold, Matrix.of_apply] <;> rw [mul_assoc, ← mul_assoc (P.w j)]
  · rw [P.w_u, P.q_w, diag_apply]
  simp [P.w_u_ne n.symm]

theorem le_sup_unfold {f : K.Map κ κ →+ K.Map m m} (one : f 1 = 1) (M : K.Mod m) : M ≤ Finset.univ.sup fun l => (f (diag κ (Bop.val (P.u l * P.w l)))).act M := by
  refine le_of_eq_of_le (b := (∑ l, f (diag κ (Bop.val (P.u l * P.w l)))).act M) (by simp only [← map_sum, P.sum, _root_.map_one, one, act_one]) ?_
  exact Finset.sum_induction _ (Lin.Map.act · _ ≤ _) (fun _ _ a b => (act_add_le ..).trans (sup_le a b)) (by simp) fun j m => Finset.le_sup_of_le m le_rfl

end

theorem toMap_ball {f : Matrix κ ι (Bop K)} (h : ∀ i j, ‖f i j‖ ≤ 1) (θ) : (toMap f).act (ball θ) ≤ ball θ := by
  grw [act_ball, Bop.act_toMap_le (t := 0) (a := f) (by simpa)]; simp

theorem fold_ball (P : Packing K κ U) (l θ) : (toMap (fold P l)).act (ball θ) ≤ ball θ := toMap_ball (fun _ _ => norm_u_mul_w_le_one ..) θ
theorem unfold_ball (P : Packing K κ U) (l θ) : (toMap (unfold P l)).act (ball θ) ≤ ball θ := toMap_ball (fun _ _ => norm_u_mul_w_le_one ..) θ

theorem diag_comp (c : Bop K) (g : Matrix κ ι (Bop K)) : (diag κ (Bop.val c)).comp (toMap g) = toMap (g.map (c * ·)) := by
  ext x i
  simp only [Lin.Map.comp_apply, diag_apply, Bop.toMap_apply, Matrix.map_apply, map_mul, Lin.Map.mul_apply]
  exact .trans (congrArg (Bop.val c · ()) (funext fun _ => (Finset.sum_apply ..).symm)) ((congrFun (map_sum (Bop.val c) (fun j => Bop.val (g i j) fun _ => x j) _) ()).trans
    (Finset.sum_apply ..))

theorem diag_toMap {c : Bop K} {g : Matrix κ ι (Bop K)} (h : ∀ i j, Commute c (g i j)) : (diag κ (Bop.val c)).comp (toMap g) = (toMap g).comp (diag ι (Bop.val c)) := by
  rw [diag_comp]; ext; simp [Bop.toMap_apply, (h _ _).eq, diag_apply]

theorem exists_packing [Nonempty μ] (g : Matrix κ ι (Y.ringOff Y.sites)) : ∃ (U : _) (P : Packing K μ U) (f : μ → Matrix Unit μ (Y.ringOff Y.sites)), Y.sites ⊆ U ∧
    (∀ l, (f l).map (valueHom Y) = fold P l) ∧ ∀ l i j, Commute (P.u l * P.w l) (g.map (valueHom Y) i j) := by
  obtain ⟨S, c, o⟩ := Y.exists_sites fun p : κ × ι => (g p.1 p.2).2.1
  obtain ⟨P⟩ := FilledFibreForms.nonempty_packing (K := K) (ι := μ) (Y.countable.union c)
  exact ⟨_, P, fun l => .of fun _ j => Y.constOff _ (((P.on_u j).mul (P.on_w l)).mono (by simp)), by simp, fun _ => Matrix.ext fun _ _ => by simp only [Matrix.map_apply, Matrix.of_apply, Rep.const, fold],
    fun l i j => ((P.on_u l).mul (P.on_w l)).commute ((Rep.jets Y.gauss 0).on (o (i, j))) disjoint_compl_left⟩

theorem inf_left_le (g : Matrix κ ι (Y.ringOff Y.sites)) (θ E) :
    (sub (Y.gauss.jets E)).right κ ⊓ (ball θ ⊔ matrixLattice (g.map (valueHom Y))).left _ ≤ ball θ ⊔ columns (Y.gauss.jets E) (g.map (valueHom Y)) := by
  have row (g : Matrix Unit ι (Y.ringOff Y.sites)) :
      (sub (Y.gauss.jets E)).right Unit ⊓ (ball θ ⊔ matrixLattice (g.map (valueHom Y))).left _ ≤ ball θ ⊔ columns (Y.gauss.jets E) (g.map (valueHom Y)) := by
    have := inf_pow_le (h := (Option.elim · (Y.constOff _ (Bop.on_power _ θ)) (g ()))) (i := none) (Rep.const _ _ (Bop.on_power _ θ)) E
    simp only [univ_option, Finset.insertNone, OrderEmbedding.coe_ofMapLEIff, Finset.sup_cons, Finset.sup_map, Option.elim_none, Rep.const] at this
    grw [Bop.lattice, Bop.val_power, FilledFibreForms.diag_scalarMap, act_scalarMap, act_scalarMap, twist_lat, twist_ball, add_zero, inf_le_right (b := ball θ)] at this
    rw [show g.map (valueHom Y) = .of fun _ j => valueHom Y (g () j) from rfl, matrixLattice_row_eq_sup, Canonical.columns_row, ← ball_right (ι := Fin _), ← right_sup]
    exact fun x ⟨a, b⟩ => mem_right.2 fun _ => this ⟨mem_right.1 a _, mem_pow.2 (mem_left.1 b)⟩
  cases isEmpty_or_nonempty κ
  · exact fun x _ => Subsingleton.elim 0 x ▸ zero_mem _
  obtain ⟨U, P, f, sub, eq, comm⟩ := exists_packing (μ := κ) g
  have on := On.mono (Rep.jets Y.gauss E).on_space sub
  refine (le_sup_unfold P (f := .mk' (·.left _) fun _ _ => by ext; simp) (by ext; simp) _).trans (Finset.sup_le fun l _ => ?_)
  replace row := row (f l * g)
  rw [Matrix.map_mul, eq, FilledFibreForms.columns_mul, matrixLattice, Bop.toMap_mul, act_comp] at row
  have e : (diag κ (Bop.val (P.u l * P.w l))).left (Fin (Y.dim E)) = ((toMap (unfold P l)).left _).comp ((toMap (fold P l)).left _) := by
    rw [← unfold_fold]; ext; simp
  rw [AddMonoidHom.mk'_apply, e, act_comp]
  refine (act_mono _ (row.trans' (le_inf ((act_mono _ inf_le_left).trans (FilledFibreForms.left_toMap_le (f := fold P l) fun _ j =>
    FilledFibreForms.diag_le_self ((P.on_u j).mul (P.on_w l)) (norm_u_mul_w_le_one ..) (by sites))) ?_))).trans ?_
  · grw [inf_le_right, act_left, act_sup, fold_ball]
  rw [act_sup, ← act_comp, ← e]
  refine sup_le_sup (by grw [← ball_left, act_left, unfold_ball, ball_left]) ?_
  rw [columns, ← act_comp, show ((diag κ _).left _).comp _ = ((toMap (g.map (valueHom Y))).left _).comp ((diag (Fin (Y.dim E)) (Bop.val (P.u l * P.w l))).right ι) by
    generalize P.u l * P.w l = c, diag_toMap (comm l) = k
    ext x p; simpa [diag_apply] using congr($k (fun i => x (i, p.2)) p.1), act_comp, act_right]
  grw [FilledFibreForms.diag_le_self ((P.on_u l).mul (P.on_w l)) (norm_u_mul_w_le_one ..) (by sites)]

theorem len_le_add_lat {M Z : K.Mod m} (p : 0 ≤ θ) (l : M ≤ ball 0) (X) : len M (ball θ ⊔ Z) ≤ len M (ball θ ⊔ sub X) + len (lat X) (ball θ ⊔ Z) := by
  rw [len_congr_right (Y := ball θ ⊔ sub X) (Z := ball θ ⊔ lat X) (by rw [lat, ← sup_inf_assoc_of_le _ (ball_le_ball p)]; order),
    ← len_sup_of_le (Y := lat X) le_sup_left, sup_comm (lat X)]
  exact len_triangle ..

theorem len_le_add_excess₂ {M Z : K.Mod m} (p : 0 ≤ θ) (l : M ≤ ball 0) (X) : len M (ball θ ⊔ sub X) ≤ len M (ball θ ⊔ Z) + θ * exc (span Z) X :=
  (len_le_add_lat p l (span Z)).trans (add_le_add (len_mono_right _ (sup_le_sup_left (span_le_iff.1 le_rfl) _))
    ((FilledFibreForms.length_le_excess (A := X) p (le_sup_of_le_left (by simp [twist_lat])) (inf_le_of_right_le le_sup_right)).trans (by rw [span_lat])))

def gap (θ : ℝ) (Z : K.Mod m) (X : K.Sub m) : ℝ := len (lat (span Z)) (ball θ ⊔ Z) + θ * dist (span Z) X

theorem abs_len_le {M : K.Mod m} (p : 0 ≤ θ) (l : M ≤ ball 0) (Z X) : |len M (ball θ ⊔ sub X) - len M (ball θ ⊔ Z)| ≤ gap θ Z X := by
  have := len_le_add_excess₂ (Z := sub X) p l (span Z)
  rw [span_sub] at this
  rw [abs_le, gap, dist_eq_excess_add_excess]
  constructor <;> linarith [len_le_add_excess₂ (Z := Z) p l X, len_le_add_lat (Z := Z) p l (span Z), len_nonneg (lat (span Z)) (ball θ ⊔ Z),
    mul_nonneg p (exc_nonneg X (span Z)), mul_nonneg p (exc_nonneg (span Z) X)]

theorem gap_left (Z : K.Mod κ) (X) : gap θ (Z.left m) (X.left m) = Nat.card m * gap θ Z X := by
  rw [gap, Lax.map_left, lat_left, ← ball_left, ← left_sup, len_left _ _ ((lat_within_ball ..).trans_le le_sup_left), dist_left, gap]; ring

@[fun_prop] theorem bdd_len {P : Type} (p : 0 ≤ θ) (M Z : P → K.Mod m) : Bdd fun y => len (M y ⊓ ball 0) (ball θ ⊔ Z y) :=
  .of_mem fun _ => ⟨len_nonneg .., len_le_mul_card p (le_sup_of_le_left (by grw [inf_le_right]; simp))⟩

theorem Reads.exists_gap_matrixLattice_le (a : Reads Y A X) (p : 0 < θ) (e : 0 < ε) : ∃ (μ : Type) (_ : Fintype μ) (g : Matrix κ μ (Y.ringOff Y.sites)),
    gap θ (matrixLattice (g.map (valueHom Y))) X ≤ ε := by
  obtain ⟨μ, _, g, m, near⟩ := a.exists_range (div_pos (half_pos e) p)
  let := Fintype.ofFinite μ
  obtain ⟨t, l⟩ := ((tendsto_len_saturate p le_rfl ((gaussValueMap Y g).act (ball 0))).eventually_const_le (sub_lt_self _ (half_pos e))).exists
  refine ⟨μ, ‹_›, .of fun k i => Y.constOff _ (Bop.on_power _ (-t)) * ⟨_, m k i⟩, ?_⟩
  rw [show matrixLattice _ = twist (-t) ((gaussValueMap Y g).act (ball 0)) by
    rw [← act_scalarMap, ← act_comp, ← FilledFibreForms.diag_scalarMap, ← Bop.val_power, gaussValueMap, ← toMap_eq, diag_comp]
    exact congrArg matrixLattice (Matrix.ext fun _ _ => by simp only [Matrix.map_apply, Matrix.of_apply, map_mul, Rep.const]; rfl), gap, span_twist]
  rw [← show span ((gaussValueMap Y g).act (ball 0)) = (gaussValueMap Y g).range by simp, le_div_iff₀' p] at near
  generalize (gaussValueMap Y g).act (ball 0) = M at *
  rw [len_eq_of_le_left (X := lat _) (inf_le_inf_right _ (twist_le_sub (t := -t).2 (span_le_iff.1 le_rfl))) _ (lat_within_ball ..)] at l
  linarith [len_mono_right (lat (span M)) (show twist (-t) M ⊓ ball 0 ⊔ ball θ ≤ ball θ ⊔ twist (-t) M by order)]

theorem Reads.len_eq (a : Reads Y A X) {f : Matrix κ ι (Y.ringOff Y.sites)} (i : ∀ᶠ y in Y.gauss.mean.ae, matrixLattice (f.map (pointHom y)) ≤ ball 0) (p : 0 < θ) :
    matrixLattice (f.map (valueHom Y)) ≤ ball 0 ∧
      len (matrixLattice (f.map (valueHom Y))) (ball θ ⊔ sub X) = Y.gauss.mean fun y => len (matrixLattice (f.map (pointHom y)) ⊓ ball 0) (ball θ ⊔ sub (A y)) := by
  have l := (len_eq_zero (matrixLattice_within_ball ..)).1 (((len_columns_jets_eq_rk_mul_len_matrixLattice f 0).1.eq (i.mono fun _ => len_of_le) (by fun_prop)).trans (by simp))
  refine ⟨l, eq_of_forall_dist_le fun ε e => ?_⟩
  obtain ⟨μ, _, g, small⟩ := a.exists_gap_matrixLattice_le p (half_pos e)
  have b := bdd_len (m := κ) (K := K) (P := Y.Pt) p.le
  have x := (even_len f g θ).1.eq (i.mono fun y i => by rw [inf_eq_left.2 i]) (b (fun y => matrixLattice (f.map (pointHom y))) fun y => matrixLattice (g.map (pointHom y)))
  have d := (reads_range g).dist_eq a
  have c : Bdd fun y => len (lat (toMap (g.map (pointHom y))).range) (ball θ ⊔ matrixLattice (g.map (pointHom y))) := b ..
  have mean : (Y.gauss.mean fun y => gap θ (matrixLattice (g.map (pointHom y))) (A y)) = gap θ (matrixLattice (g.map (valueHom Y))) X := by
    simp only [gap, span_act, span_ball]
    rw [Y.gauss.mean.map_add _ _, Weight.const_mul]
    exact .symm congr($((even_gap g p.le).eq (.of_forall fun _ => rfl) c) + θ * $d)
  have k := (Y.gauss.mean.abs_le ((b ..).sub (b ..))).trans (Y.gauss.mean.mono (fun y => abs_len_le p.le (inf_le_right (a := matrixLattice (f.map (pointHom y)))) (matrixLattice (g.map (pointHom y))) (A y))
    ((b ..).sub (b ..)).abs (.add (b ..) (by fun_prop)))
  rw [Y.gauss.mean.map_sub _ _, ← x, mean, abs_sub_comm] at k
  exact (abs_sub_le ..).trans ((add_le_add (abs_len_le p.le l (matrixLattice (g.map (valueHom Y))) X) k).trans (by linarith))

theorem columns_le_ball {f : Matrix κ ι (Bop K)} (l : matrixLattice f ≤ ball 0) (V : K.Sub m) : columns V f ≤ ball 0 := by
  grw [columns, lat_le_ball, ball_right, ← ball_left, act_left, ← matrixLattice, l, ball_left]

theorem len_left_eq (g : Matrix κ ι (Y.ringOff Y.sites)) {E M} (l : M ≤ (sub (Y.gauss.jets E)).right κ) :
    len M (ball θ ⊔ (matrixLattice (g.map (valueHom Y))).left _) = len M (ball θ ⊔ columns (Y.gauss.jets E) (g.map (valueHom Y))) :=
  len_congr_right (le_antisymm (le_inf inf_le_left ((inf_left_le g θ E).trans' (inf_le_inf l (by rw [left_sup, ball_left]))))
    (by grw [← columns_top, columns, columns, le_top (a := Y.gauss.jets E)]))

theorem columns_le_sub (f : Matrix κ ι (Y.ringOff Y.sites)) (E) : columns (Y.gauss.jets E) (f.map (valueHom Y)) ≤ (sub (Y.gauss.jets E)).right κ := by
  grw [columns, lat_le_sub]
  exact FilledFibreForms.left_toMap_le fun i j => by rw [act_sub, sub_le_sub_iff_le]; exact (Rep.jets Y.gauss E).stable (f i j)

theorem Reads.len_columns (a : Reads Y A X) {f : Matrix κ ι (Y.ringOff Y.sites)} (l : matrixLattice (f.map (valueHom Y)) ≤ ball 0) (p : 0 < θ) (E) :
    len (columns (Y.gauss.jets E) (f.map (valueHom Y))) (ball θ ⊔ sub (X.left _)) = rk (Y.frame E) * len (matrixLattice (f.map (valueHom Y))) (ball θ ⊔ sub X) :=
  eq_of_forall_dist_le fun ε e => by
    obtain ⟨δ, e, lt⟩ := exists_pos_mul_lt e (Y.dim E + rk (Y.frame E))
    obtain ⟨μ, _, g, small⟩ := a.exists_gap_matrixLattice_le p e
    have x := abs_len_le p.le (columns_le_ball l (Y.gauss.jets E)) ((matrixLattice (g.map (valueHom Y))).left _) (X.left _)
    have z := rk_nonneg (Y.frame E)
    grw [gap_left, small, len_left_eq g (columns_le_sub f E), (even_len f g θ).2, Nat.card_fin] at x
    refine (abs_sub_le ..).trans ((add_le_add x ?_).trans ((add_mul ..).ge.trans lt.le))
    grw [← mul_sub, abs_mul, abs_of_nonneg z, abs_sub_comm, abs_len_le p.le l, small]

end SteinbergForms.Cover.Lengths
