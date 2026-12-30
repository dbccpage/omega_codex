import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.Place.RayTwist

noncomputable section

open MetricLattice FontaineMazurTheory.Scalars Filter Topology

namespace FontaineMazurTheory.Local.NewPlaces.Place

open Frac

variable {Λ : DepthSpace} {G : Ground Λ} {D : Place G} {S T : G.Sub}

variable (D) in
abbrev New := Frac Drop D.Bounded

variable (D) in
def one : D.New := .mk 0 D.whole

@[simp] theorem val_one : val D.one = 0 := by simp [one, val_bounded]

def vol (x : D.New) (S : G.Sub) : ℝ := weigh (fun Y => -length Y S) (val S) x

theorem vol_mk (a : Drop) (Y : D.Bounded) (S : G.Sub) : vol (.mk a Y) S = a.amount * val S - length Y S := by
  rw [vol, weigh_mk, Drop.val_eq]
  · ring
  · intro a Y; rw [length_vadd, Drop.val_eq]; ring
  · intro Y Z; rw [neg_sub_neg, abs_sub_comm]; exact abs_length_sub_le ..

theorem vol_eq_loss (h : S.FinDeg) (a : Drop) (Y : D.Bounded) : vol (.mk a Y) S = a.amount * val S - D.I.loss Y S := by
  rw [vol_mk, length_eq _ h]

theorem abs_vol_sub_le (S : G.Sub) : ∀ x y : D.New, |vol x S - vol y S| ≤ dist x y :=
  induction₂ (fun a Y Z => by simpa [vol_mk, abs_sub_comm] using abs_length_sub_le Y Z S)
    (isClosed_le (by unfold vol; fun_prop) (by fun_prop))

@[fun_prop] theorem continuous_vol {α : Type*} [TopologicalSpace α] {x : α → D.New} {S : α → G.Sub} (hx : Continuous x)
    (hS : Continuous S) : Continuous fun a => vol (x a) (S a) := by
  refine (continuous_prod_of_dense_continuous_lipschitzWith (fun p : D.New × G.Sub => vol p.1 p.2) 1 denseRange_mk ?_
    fun S => .mk_one (abs_vol_sub_le S)).comp₂ hx hS
  rintro _ ⟨p, rfl⟩
  simp only [vol_mk]
  fun_prop

attribute [irreducible] vol

@[simp] theorem vol_bot : ∀ x : D.New, vol x ⊥ = 0 := induction₁ fun _ _ => by simp [vol_eq_loss]

@[simp] theorem vol_one : ∀ S, vol D.one S = 0 := of_finDeg fun _ h => by simp [one, vol_eq_loss h, Ideals.top_loss h]

@[simp] theorem vol_twist (S : G.Sub) : ∀ (δ : Frac Drop Drop) (x : D.New), vol (twist δ x) S = vol x S + val δ * val S :=
  induction₂ fun _ _ _ => by simp only [twist_mk, vol_mk, length_vadd, val_mk, Drop.val_eq, Drop.amount_add]; ring

theorem vol_supermodular (x y : D.New) : ∀ S, vol x S + vol y S ≤ vol (x ⊔ y) S + vol (x ⊓ y) S := of_finDeg fun _ h => by
  revert x y
  refine induction₂ fun _ Y Z => ?_
  simp only [mk_sup, mk_inf, vol_eq_loss h, Sublattice.coe_sup, Sublattice.coe_inf]
  linarith [Ideals.loss_submodular h Y.1 Z.1]

theorem vol_liouville (hS : S.FinDeg) (hT : T.FinDeg) : ∀ x : D.New, vol x S + vol x T ≤ vol x (S ⊔ T) + vol x (S ⊓ T) + missing S T :=
  induction₁ fun a Y => by
    rw [vol_eq_loss hS, vol_eq_loss hT, vol_eq_loss (hS.sup hT), vol_eq_loss (hS.inf hT)]
    linear_combination D.I.liouville hS hT Y - a.amount * val_sup_add_val_inf S T

def outside (S : G.Sub) (y x : D.New) : ℝ := vol y S - vol (y ⊓ x) S

variable {x y z x' y' z' : D.New}

theorem outside_mono (le : S ≤ T) (y x : D.New) : outside S y x ≤ outside T y x := by
  suffices ∀ S T, outside (S ⊓ T) y x ≤ outside T y x by simpa [le] using this S T
  unfold outside
  refine fun S => of_finDeg fun T hT => ?_
  revert S
  refine of_finDeg fun S hS => ?_
  revert y x
  refine induction₂ fun _ Y Z => ?_
  simp only [mk_inf, vol_eq_loss hT, vol_eq_loss (hS.inf hT), Sublattice.coe_inf]
  linarith [Ideals.loss_sub_loss_mono (hS.inf hT) hT inf_le_right (inf_le_left : Y.1 ⊓ Z.1 ≤ _)]

theorem outside_nonneg (S : G.Sub) (y x : D.New) : 0 ≤ outside S y x := by
  simpa [outside] using outside_mono (bot_le (a := S)) y x

theorem vol_mono (le : x ≤ y) (S : G.Sub) : vol x S ≤ vol y S := by simpa [outside, le] using outside_nonneg S y x

theorem outside_mono_left (le : y ≤ y') (S : G.Sub) (x : D.New) : outside S y x ≤ outside S y' x := by
  have := vol_supermodular y (y' ⊓ x) S
  rw [← inf_assoc, inf_of_le_left le] at this
  unfold outside
  linarith [vol_mono (sup_le le (inf_le_left (b := x))) S]

theorem outside_inf_le (S : G.Sub) (y x x' : D.New) : outside S y (x ⊓ x') ≤ outside S y x + outside S y x' := by
  have := outside_mono_left (inf_le_left : y ⊓ x ≤ y) S x'
  simp only [outside, inf_assoc] at this ⊢
  linarith

theorem outside_le_add (S : G.Sub) (y x z : D.New) : outside S y z ≤ outside S y x + relVal x z := by
  have := outside_mono_left (inf_le_right : y ⊓ x ≤ x) S z
  unfold outside at this ⊢
  linarith [(abs_le.1 (abs_vol_sub_le S (x ⊓ z) x)).1, relVal_eq_dist x z, vol_mono (inf_le_inf_right z (inf_le_left : y ⊓ x ≤ y)) S]

def cutError (S : G.Sub) (y z x : D.New) : ℝ := 2 * (relVal z x + outside S y x) + val x - val z - outside S y z

theorem relVal_le_cutError (S : G.Sub) (y z x x' : D.New) :
    relVal x x' + (relVal z x + outside S y x) ≤ cutError S y z x + (relVal z x' + outside S y x') := by
  rw [relVal, cutError]
  linarith [outside_le_add S y (x ⊓ x') z, outside_inf_le S y x x', relVal_inf_le z x x', val_sub_val (x ⊓ x') z]

theorem cutError_le (S : G.Sub) (y z y' z' x : D.New) : cutError S y z x ≤ cutError S y' z' x + 6 * (dist y y' + dist z z') := by
  have lip (a b : D.New) := abs_le.1 (abs_vol_sub_le S a b)
  unfold cutError outside
  linarith [lip y y', lip (y ⊓ x) (y' ⊓ x), lip (y ⊓ z) (y' ⊓ z'), dist_inf_inf_le_add y y' z z', dist_inf_inf_le_add y y' x x,
    dist_self x, relVal_triangle z z' x, val_sub_val z z', dist_eq_relVal_add_relVal z z', relVal_nonneg z z', relVal_nonneg z' z,
    dist_nonneg (x := y) (y := y')]

theorem exists_cutError_mk_le (S : G.Sub) (a : Drop) (Y Z : D.Bounded) {ε : ℝ} (pos : 0 < ε) :
    ∃ x, cutError S (.mk a Y) (.mk a Z) x ≤ ε := by
  obtain ⟨b, hb⟩ := (Y ⊓ Z).2
  obtain ⟨T, hT, near⟩ := G.dense_finDeg.exists_mem_open (U := {T | 4 * (b.amount * dist S T) < ε})
    (isOpen_lt (by fun_prop) continuous_const) ⟨S, by simpa⟩
  let W : D.Bounded := ⟨D.I.add T (Y ⊓ Z).1, b, hb.trans (Ideals.le_add hT _)⟩
  have le : Y ⊓ Z ≤ W := Ideals.le_add hT _
  have lip (X : D.Bounded) (h : Y ⊓ Z ≤ X) := abs_le.1 (abs_length_sub_loss_le (hb.trans h) hT S)
  have eq : Y ⊓ (W ⊓ Y ⊔ Z) = W ⊓ Y := by rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right]; order
  have modular := val_sup_add_val_inf (W ⊓ Y) Z
  rw [inf_assoc, inf_of_le_right le] at modular
  have gain : D.I.loss (Y ⊓ Z).1 T - D.I.loss Y T = val (W ⊓ Y) - val (Y ⊓ Z) := Ideals.loss_sub_loss hT inf_le_left
  have same : D.I.loss (W ⊓ Y).1 T ≤ D.I.loss Y T := by
    have : D.I.loss W T = 0 := Ideals.loss_add_self hT _
    rw [Sublattice.coe_inf]
    linarith [Ideals.loss_submodular hT W.1 Y.1, Ideals.loss_nonneg hT (W.1 ⊔ Y.1)]
  refine ⟨.mk a (W ⊓ Y ⊔ Z), ?_⟩
  simp only [cutError, outside, mk_inf, vol_mk, val_mk, relVal_mk, eq, relVal_eq_zero_iff.2 le_sup_right]
  linarith [lip Y inf_le_left, lip _ le_rfl, lip _ (le_inf le inf_le_left), near.out]

theorem exists_cut (S : G.Sub) (y z : D.New) : ∃ x, cutError S y z x ≤ 0 := by
  have approx (n : ℕ) : ∃ x, cutError S y z x ≤ (1 / 2) ^ n := by
    by_contra! not
    have pos : (0 : ℝ) < (1 / 2) ^ n / 2 := by positivity
    have far : ∀ y' z' : D.New, (1 / 2) ^ n / 2 ≤ 6 * (dist y y' + dist z z') := induction₂ fun a Y Z => by
      obtain ⟨x, h⟩ := exists_cutError_mk_le S a Y Z pos
      linarith [not x, cutError_le S y z (.mk a Y) (.mk a Z) x]
    linarith [far y z, dist_self y, dist_self z]
  choose u hu using approx
  obtain ⟨x, lim⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_le_geometric (f := u) (1 / 2) (3 / 2) (by norm_num) fun n => by
    rw [dist_eq_relVal_add_relVal]
    linarith [relVal_le_cutError S y z (u n) (u (n + 1)), relVal_le_cutError S y z (u (n + 1)) (u n), hu n, hu (n + 1),
      pow_succ (1 / 2 : ℝ) n]
  have cont : Continuous (cutError S y z) := by unfold cutError outside relVal; fun_prop
  exact ⟨x, le_of_tendsto_of_tendsto' ((cont.tendsto x).comp lim) (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) hu⟩

def cut (S : G.Sub) (y z : D.New) : D.New := (exists_cut S y z).choose

theorem cut_spec (S : G.Sub) (y z : D.New) :
    z ≤ cut S y z ∧ outside S y (cut S y z) ≤ 0 ∧ val (cut S y z) = val z + outside S y z := by
  have h : cutError S y z (cut S y z) ≤ 0 := (exists_cut S y z).choose_spec
  generalize cut S y z = x at *
  unfold cutError at h
  refine ⟨relVal_nonpos_iff.1 ?_, ?_, ?_⟩ <;>
    linarith [outside_le_add S y x z, val_sub_val x z, relVal_nonneg z x, outside_nonneg S y x]

theorem val_cut (S : G.Sub) (y z : D.New) : val (cut S y z) = val z + outside S y z := (cut_spec S y z).2.2

theorem cut_le_iff : cut S y z ≤ x ↔ z ≤ x ∧ outside S y x ≤ 0 := by
  obtain ⟨le, zero, eq⟩ := cut_spec S y z
  refine ⟨fun h => ⟨le.trans h, ?_⟩, fun h => relVal_nonpos_iff.1 ?_⟩
  · linarith [outside_le_add S y (cut S y z) x, relVal_nonpos_iff.2 h]
  · have := relVal_le_cutError S y z (cut S y z) x
    unfold cutError at this
    linarith [relVal_nonpos_iff.2 h.1, relVal_nonpos_iff.2 le, h.2]

attribute [irreducible] cut

theorem cut_le_sup (S : G.Sub) (y z : D.New) : cut S y z ≤ y ⊔ z := cut_le_iff.2 ⟨le_sup_right, by simp [outside]⟩

@[simp] theorem cut_self (S : G.Sub) (y : D.New) : cut S y y = y := le_antisymm (by simpa using cut_le_sup S y y) (cut_spec ..).1

theorem cut_sup (S : G.Sub) (y : D.New) (le : z ≤ x) : cut S y z ⊔ x = cut S y x :=
  eq_of_forall_ge_iff fun w => by simp only [sup_le_iff, cut_le_iff]; have := le.trans (c := w); tauto

theorem cut_mono (le : S ≤ T) (h : y ≤ y') (z : D.New) : cut S y z ≤ cut T y' z :=
  cut_le_iff.2 ⟨(cut_spec ..).1, (outside_mono le ..).trans ((outside_mono_left h ..).trans (cut_spec ..).2.1)⟩

theorem cut_eq (S : G.Sub) (h₁ : z' ≤ y) (h₂ : y ≤ y') (h₃ : z' ≤ z) : cut S y z = cut S y' z' ⊓ y ⊔ z := by
  rw [← cut_sup S y h₃]
  congr 1
  refine eq_of_le_of_val_le (le_inf (cut_mono le_rfl h₂ _) ((cut_le_sup ..).trans (sup_le le_rfl h₁))) ?_
  have := (outside_le_add S y' (cut S y' z') y).trans (add_le_of_nonpos_left (cut_spec ..).2.1)
  simp only [relVal, val_cut, outside, inf_of_le_right h₂, inf_of_le_right h₁, inf_of_le_right (h₁.trans h₂)] at this ⊢
  linarith

theorem map_cut {f : D.New → D.New} (hf : IsShift f) {c : ℝ} (h : ∀ x, vol (f x) T = vol x S + c) (y z : D.New) :
    cut T (f y) (f z) = f (cut S y z) := by
  have out x : outside T (f y) (f x) = outside S y x := by simp [outside, ← hf.inf, h]
  refine eq_of_le_of_val_le (cut_le_iff.2 ⟨hf.mono (cut_spec ..).1, (out _).trans_le (cut_spec ..).2.1⟩) ?_
  rw [val_cut, out]
  linarith [hf.val_sub (cut S y z) z, val_cut S y z]

theorem relVal_cut (S : G.Sub) (y : D.New) (le : z ≤ x) : relVal (cut S y z) x = outside S y x := by
  rw [relVal_eq_val_sup_sub, cut_sup S y le, val_cut]; ring

abbrev shift (t : ℝ) (x : D.New) : D.New := twist (Drop.real t) x

theorem shift_le_shift {s t : ℝ} (h : s ≤ t) (le : x ≤ y) : shift s x ≤ shift t y := twist_mono (Drop.real_mono h) le

theorem shift_shift (s t : ℝ) (x : D.New) : shift s (shift t x) = shift (s + t) x := by simp only [shift, map_add, add_twist]

theorem contact_le_missing (hS : S.FinDeg) (hT : T.FinDeg) {t : ℝ} (ht : 0 ≤ t) :
    t * relVal S T - relVal (cut S D.one (shift (-t) D.one)) (cut T D.one (shift (-t) D.one)) ≤ missing S T := by
  have low : shift (-t) D.one ≤ D.one := by simpa [shift] using shift_le_shift (neg_nonpos.2 ht) (le_refl D.one)
  have le := (cut_le_sup T _ _).trans (sup_le le_rfl low)
  have rel X : relVal (cut X D.one (shift (-t) D.one)) (cut T D.one (shift (-t) D.one)) = -vol (cut T D.one (shift (-t) D.one)) X := by
    rw [relVal_cut X _ (cut_spec ..).1, outside, inf_of_le_right le, vol_one, zero_sub]
  have above {X} (h : T ≤ X) := (relVal_of_ge (cut_mono h le_rfl _)).symm.trans (rel X)
  simp only [val_cut, outside, inf_of_le_right low, vol_twist, vol_one, Drop.val_real] at above
  rw [rel, relVal_eq_val_sup_sub]
  linarith [vol_liouville hS hT (cut T D.one (shift (-t) D.one)), above le_rfl, above (le_sup_right (a := S)),
    vol_mono le (S ⊓ T), vol_one (D := D) (S ⊓ T)]

theorem relVal_cut_cut (hS : S.FinDeg) (hT : T.FinDeg) (a : Drop) :
    relVal (cut S D.one (shift (-a.amount) D.one)) (cut T D.one (shift (-a.amount) D.one)) = D.I.loss (D.I.add T (D.ray a.amount)) S := by
  have out {X} (h : X.FinDeg) (Y : D.Bounded) : outside X D.one (.mk 0 Y) = D.I.loss Y X := by
    simp [outside, one, vol_eq_loss h, Ideals.top_loss h]
  let W : D.Bounded := ⟨D.I.add T (D.ray a.amount), a, Ideals.le_add hT _⟩
  have low : shift (-a.amount) D.one = .mk 0 ⟨D.ray a.amount, a, le_rfl⟩ := by
    rw [shift, Drop.real_neg_amount, one, twist_mk, add_zero]
    exact congrArg _ (Subtype.ext (D.scale_top a))
  have : cut T D.one (shift (-a.amount) D.one) = .mk 0 W := by
    rw [low]
    refine eq_of_le_of_val_le (cut_le_iff.2 ⟨Frac.mk_le_mk.2 (Ideals.le_add hT _), ((out hT W).trans (Ideals.loss_add_self hT _)).le⟩) ?_
    simp [val_cut, out hT, val_bounded, W, D.I.val_add hT]
  rw [relVal_cut S _ (cut_spec ..).1, this, out hS]

end FontaineMazurTheory.Local.NewPlaces.Place
