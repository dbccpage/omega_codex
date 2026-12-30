import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.EndStructure

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Filling ValuedField
open SteinbergRankThree (Bop)
open Filling.Divisor (deg std hodge)
open Sections (Mapping)

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {G : DimGroup} {μ : Mapping G Y} {Θ η : ℝ} {Z : Bool → Y.Pt → Bool}
set_option linter.unusedSectionVars false

section
variable {a b : Bop K} (h : a.lattice ≤ ball 0) (k : b.lattice ≤ ball 0)

theorem lattice_mul (a b : Bop K) : (a * b).lattice = (Bop.val a).act b.lattice := by rw [Bop.lattice, map_mul, act_mul]; rfl

include h in
theorem lenIn_add_len (p : 0 ≤ Θ) : Θ = len (ball 0) (a.lattice ⊔ ball Θ) + lenIn 0 Θ a := by
  have := size_eq (θ := Θ) h
  rw [size_eq_mul p] at this; simpa [FilledFibreForms.lenIn_eq h, out] using this

include h k

theorem lenIn_mul : lenIn 0 Θ (a * b) ≤ lenIn 0 Θ a ∧ lenIn 0 Θ (a * b) ≤ lenIn 0 Θ b := by
  have l : (a * b).lattice ≤ a.lattice := (lattice_mul a b).trans_le (act_mono _ k)
  have w {M : K.Mod Unit} (l : M ≤ ball 0) : M ≲ ball Θ := ⟨Θ, by grw [l]; simp⟩
  rw [FilledFibreForms.lenIn_eq h, FilledFibreForms.lenIn_eq k, FilledFibreForms.lenIn_eq (l.trans h)]
  refine ⟨len_mono_left l _ (w h), lattice_mul a b ▸ (len_mono_right _ ?_ ((w k).act _)).trans (len_act_le _ _ _ (w k))⟩
  simpa only [Bop.lattice, ← act_twist, twist_ball, add_zero] using twist_le_twist (le_refl Θ) h

theorem lenIn_le_add : lenIn 0 Θ a ≤ lenIn 0 Θ (a + b) + lenIn 0 Θ b := by
  have l : (a + b).lattice ≤ ball 0 := (act_add_le ..).trans (sup_le h k)
  have w : (a + b).lattice ⊔ b.lattice ≲ ball Θ := ⟨Θ, by grw [l, k]; simp⟩
  rw [FilledFibreForms.lenIn_eq h, FilledFibreForms.lenIn_eq k, FilledFibreForms.lenIn_eq l]
  exact (len_mono_left (le_of_eq_of_le (congrArg Bop.lattice (add_sub_cancel_right a b).symm) (act_sub_le ..)) _ w).trans (len_sup_le _ _ _ w)

end

structure Marks (μ : Mapping G Y) (Z : Bool → Y.Pt → Bool) (u : Y.Pt → Y.Pt) (U : Set Site) (w : ℕ) (Θ η : ℝ) where
  (g p q : Bool → Bool → Y.Pt → Bop K)
  O : Bool → Set Site
  apart : Disjoint (O true) (O false) ∧ ∀ c, (O c).Countable ∧ Disjoint U (O c)
  own (c i : Bool) : Y.Integral (hodge n (w • 1)) (g c i) ∧ ∀ y, (g c i y).On (O c)
  mem (c i : Bool) : ∀ a ∈ [p c i, q c i], Y.Integral (hodge n (w • 1)) a ∧ Off U a
  deep (c i : Bool) : ∀ᶠ y in Y.gauss.mean.ae, Z c y ≠ i → (g c i y).lattice ≤ ball Θ
  units (c : Bool) (a : Y.Pt → Bop K) : a = g c true + g c false ∨ a = q c true + q c false ∨ a ∈ Set.range (p c) → Θ - η ≤ Y.gauss.length 0 Θ a
  left (i j : Bool) : Y.gauss.length 0 Θ (g true i * q true j) ≤ Θ * Y.gauss.mean.prob {y | Z true y = i ∧ Z false (u y) = j} + η
  right (j : Bool) : Y.gauss.length 0 Θ (g false j * q false !j) ≤ η
  ratio (i : Bool) : Ratio μ η (p false i) (q false i) ∧ ∃ v ∈ Y.ringOff U, p true i = p false i ∘ u * v ∧ q true i = q false i ∘ u * v

set_option maxHeartbeats 600000 in
theorem exists_marks {g u} (turn : Turns μ (Z false) g u) (deep : 0 < Θ) (pos : 0 < η) (labels : ∀ i, HasLabel Y μ.V μ.φ.pt {y | Z false y = i} Θ) (sides : ∀ c, Labelled Y (Z c) Θ) :
    ∃ w, ∀ U : Set Site, U.Countable → Nonempty (Marks μ Z (μ.T.move u) U w Θ η) := by
  choose a p q ip iq ratio small using fun i => labels i _ (half_pos pos)
  choose b e ie values using sides
  obtain ⟨w, le⟩ := (eventually_all.2 fun i => eventually_all.2 fun k => (tendsto_natCast_atTop_atTop.eventually_ge_atTop (a i k)).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (b i k))).exists
  have up {v f} (h : Y.Integral (std n v) f) (l : ∀ k, v k ≤ w) : Y.Integral (hodge n (w • 1)) f := integral_mono h (std_mono fun k => by simpa using l k) (by simp [hodge])
  refine ⟨w, fun U count => ?_⟩
  have int {f} (h : Y.Integral (hodge n (w • 1)) f) : ∀ᶠ y in Y.gauss.mean.ae, (f y).lattice ≤ ball 0 := by simpa [hodge] using (Y.integral_iff.2 h).vanishes.ae
  have own (c) {U : Set Site} (count : U.Countable) : ∃ (O : Set Site) (g : Bool → _), (O.Countable ∧ Disjoint U O) ∧ (∀ i, Y.Integral (hodge n (w • 1)) (g i) ∧ ∀ y, (g i y).On O) ∧
      (∀ i, ∀ᶠ y in Y.gauss.mean.ae, Z c y ≠ i → (g i y).lattice ≤ ball Θ) ∧ Θ - η ≤ Y.gauss.length 0 Θ (g true + g false) := by
    obtain ⟨π, off⟩ := Y.exists_off_family (b := e c) count fun i => ⟨_, (ie c i).1⟩
    obtain ⟨O, o, lies⟩ := Y.exists_sites (a := (π • e c ·)) fun i => ⟨_, ((ie c i).perm π).1⟩
    refine ⟨O \ U, (π • e c ·), ⟨o.mono Set.sdiff_subset, Set.disjoint_sdiff_right⟩, fun i => ⟨(up (ie c i) (le c · |>.2)).perm π, fun y => On.inter (lies i y) (off i y)⟩,
      fun i => (values c).mono fun y h ne => by simpa [Bool.eq_not_of_ne ne.symm] using h.1, ?_⟩
    rw [← smul_add, Y.gauss.length_perm]
    refine le_trans (by simpa using pos.le) (Y.gauss.mean.mono_ae (f := fun _ => Θ) ((values c).mono fun y h => (lenIn_add_len h.2.le deep.le).trans_le ?_))
    simp [h.2, deep.le]
  have far (i) : ∃ p q, (∀ a ∈ [p, q], Y.Integral (hodge n (w • 1)) a ∧ Off U a) ∧ Ratio μ η p q ∧ Θ - η ≤ Y.gauss.length 0 Θ p ∧
      (Y.gauss.mean fun y => if Z false y = i then Θ - lenIn 0 Θ (q y) else lenIn 0 Θ (q y)) ≤ η / 2 := by
    obtain ⟨π, off⟩ := Y.exists_off_family (b := (cond · (p i) (q i))) count (Bool.forall_bool.2 ⟨⟨_, (iq i).1⟩, _, (ip i).1⟩)
    obtain ⟨_, _, _, R, f, r⟩ := ratio i
    have x := up (ip i) (le i · |>.1); have y := up (iq i) (le i · |>.1)
    have b : Bdd fun y => len (ball 0) ((p i y).lattice ⊔ ball Θ) + if Z false y = i then len (ball 0) ((q i y).lattice ⊔ ball Θ) else lenIn 0 Θ (q i y) := by
      have k (f : Y.Pt → Bop K) : Bdd fun y => len (ball 0) ((f y).lattice ⊔ ball Θ) := .of_mem fun _ => ⟨len_nonneg .., len_le_mul_rk deep.le (by simp)⟩
      exact (k _).add (.ite _ (k _) (by fun_prop))
    refine ⟨π • p i, π • q i, List.forall_mem_cons.2 ⟨⟨x.perm π, off true⟩, List.forall_mem_singleton.2 ⟨y.perm π, off false⟩⟩, Ratio.perm ⟨_, Canonical.Labels.mem_exprs f R, r.trans (half_le_self pos.le)⟩ π, ?_, ?_⟩
    · have := (Y.gauss.mean.mono_ae (f := fun y => Θ - lenIn 0 Θ (p i y)) (b' := b) ((int x).mono fun y h =>
        le_add_of_le_of_nonneg (by linarith [lenIn_add_len h deep.le]) (ite_nonneg (len_nonneg ..) (len_nonneg ..)))).trans (by convert! small i)
      rw [Weight.map_sub] at this; simp [Frames.List.length] at this ⊢; linarith
    simp only [Pi.smul_apply, FilledFibreForms.lenIn_smul]
    exact (Y.gauss.mean.mono_ae (b' := b) ((int y).mono fun y h => le_add_of_nonneg_of_le (len_nonneg ..) (by split <;> linarith [lenIn_add_len h deep.le]))).trans (by convert! small i)
  clear! p q
  choose p q mem ratio unit small using far
  obtain ⟨O, e, o, ie, low, full⟩ := own true count
  obtain ⟨O', e', o', ie', low', full'⟩ := own false (count.union o.1)
  obtain ⟨v, _, inv, off, -⟩ := Y.exists_unit (D := hodge n (w • 1) - turn.div (hodge n (w • 1))) (by rw [map_sub, turn.deg_div, sub_self]) count
  have iq (i) := (mem i (q i) (by simp)).1
  have same : ∀ᶠ y in Y.gauss.mean.ae, ∀ a, lenIn 0 Θ (a * v y) = lenIn 0 Θ a := by
    filter_upwards [inv.lattice.filter_mono Y.gauss.ae_le, Y.gauss.ae_weight (hodge n (w • 1) - turn.div (hodge n (w • 1)))] with y h k a
    rw [lenIn, lattice_mul, h, ← Y.gauss_weight, k, map_sub, hodge, turn.height_div (Cover.Points.std_toric _)]; simp; rfl
  have move {a} (h : Y.Integral (hodge n (w • 1)) a) := And.intro ((turn.integral (Cover.Points.std_toric _) h).mul inv.1 (add_sub_cancel ..))
    ((Y.gauss.mean.congr_ae (same.mono fun y k => k (a (μ.T.move u y)))).trans (turn.length_eq h.1 0 Θ))
  have top {a : Bop K} (h : a.lattice ≤ ball 0) : lenIn 0 Θ a ≤ Θ := (le_add_of_nonneg_left (len_nonneg ..)).trans (lenIn_add_len h deep.le).ge
  have sum : Θ - η ≤ Y.gauss.length 0 Θ (q true + q false) := by
    have := add_le_add (small true) (small false)
    rw [← Weight.map_add] at this
    replace := this.trans' (Y.gauss.mean.mono_ae (f := fun y => Θ - lenIn 0 Θ (q true y + q false y)) (((int (iq true)).and (int (iq false))).mono fun y h => by
      have a := lenIn_le_add (Θ := Θ) h.1 h.2; have b := add_comm (q false y) _ ▸ lenIn_le_add (Θ := Θ) h.2 h.1
      cases Z false y <;> simp <;> linarith))
    rw [Weight.map_sub] at this; simp [Frames.List.length] at this ⊢; linarith
  have stray (j) : (Y.gauss.mean fun y => if Z false y = !j then lenIn 0 Θ (q j y) else 0) ≤ η :=
    ((Y.gauss.mean.mono_ae ((int (iq j)).mono fun y h => by by_cases x : Z false y = j <;> simp [Bool.eq_not, x, top h])).trans (small j)).trans (half_le_self pos.le)
  refine ⟨fun c => cond c e e', fun c i => cond c (p i ∘ μ.T.move u * v) (p i), fun c i => cond c (q i ∘ μ.T.move u * v) (q i), (cond · O O'),
    ⟨o'.2.mono_left le_sup_right, Bool.rec ⟨o'.1, o'.2.mono_left le_sup_left⟩ o⟩, Bool.rec ie' ie, Bool.forall_bool.2 ⟨mem, fun i => ?_⟩, Bool.rec low' low, ?_, fun i j => ?_, fun j => ?_,
    fun i => ⟨ratio i, v, ⟨⟨_, inv.1.1⟩, off⟩, rfl, rfl⟩⟩
  · exact (List.forall_mem_map (l := [p i, q i]) (f := (· ∘ μ.T.move u * v))).2 fun a m => ⟨(move (mem i a m).1).1, .mul (fun _ => (mem i a m).2 _) off⟩
  · rintro (_ | _) _ (rfl | rfl | ⟨i, rfl⟩)
    exacts [full', sum, unit i, full, (sum.trans (move ((iq true).add (iq false))).2.ge).trans_eq (by simp [Frames.List.length, add_mul]), (unit i).trans (move (mem i _ (by simp)).1).2.ge]
  · grw [← stray j, ← turn.length _ _ _ (iq j).1, Weight.prob, ← Weight.const_mul, ← Weight.map_add]
    refine Y.gauss.mean.mono_ae ?_
    filter_upwards [int (ie i).1, int (move (iq j)).1, low i, same] with y a b low same
    obtain ⟨l, r⟩ := lenIn_mul (Θ := Θ) a b
    by_cases x : Z false (μ.T.move u y) = j; swap; simpa [x, Bool.eq_not, same] using r
    by_cases z : Z true y = i; simpa [x, z] using l.trans (top a)
    simpa [x, z] using l.trans_eq (len_of_le (inf_le_of_left_le (low z)))
  refine (Y.gauss.mean.mono_ae ?_).trans (stray !j)
  filter_upwards [int (ie' j).1, int (iq !j), low' j] with y a b low
  obtain ⟨l, r⟩ := lenIn_mul (Θ := Θ) a b
  rw [Bool.not_not]; split; exacts [r, l.trans_eq (len_of_le (inf_le_of_left_le (low ‹_›)))]

end SteinbergForms.Crossing.Diagonal
