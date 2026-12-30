import Gln.GaussianModel.SteinbergForms.Canonical.Forms.LatticeSumImage

noncomputable section
namespace SteinbergForms.Canonical.Forms.Frames
open GaussianFoundations RankTwoForms ValuedField Lin.Sub Filling Filling.FilledFibreForms Finset Filter
open SteinbergRankThree (Bop)
open Divisor (std)

set_option linter.unusedSectionVars false

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] (Y : Fibre n K) {a b ι : Type} [Fintype a] [Fintype b] [Finite ι] {θ : ℝ}
  {v w T E : Fin 2 → ℝ} {u : b → Fin 2 → ℝ}

@[simp] theorem height_coord (k i r) : Y.gauss.height (.single (.coord k i) r) = 0 := by rw [← Finsupp.smul_single_one, map_smul, Y.gauss_height, smul_zero]
@[simp] theorem height_std (w) : Y.gauss.height (std n w) = 0 := by simp only [Divisor.std_apply, map_sum, height_coord, sum_const_zero]

theorem std_mono (l : v ≤ w) : std n v ≤ std n w := sub_nonneg.1 (map_sub (std n) .. ▸ Divisor.std_nonneg (sub_nonneg.2 l))

theorem len_congr {M X Z : K.Mod ι} (h : ∀ x ∈ M, x ∈ X → x ∈ Z) (w : M ≲ X) : len M Z ≤ len M X :=
  (len_mono le_rfl (Z := M ⊓ X) fun x k => h x k.1 k.2).trans ((len_inf_le M M X).trans (by simp))

theorem mem_univ_sup {M : b → K.Mod ι} {z} : z ∈ univ.sup M ↔ ∃ x : b → _, (∀ j, x j ∈ M j) ∧ ∑ j, x j = z :=
  ⟨exists_sum_eq, fun ⟨_, h, e⟩ => e ▸ sum_mem fun j k => le_sup (f := M) k (h j)⟩

abbrev sections (v) := Y.gauss.lattice (std n v)
abbrev jets (E v) := (Y.gauss.jet (std n v) (std n E)).act (sections Y v)

theorem sections_le (v) : sections Y v ≤ ball 0 := (Y.gauss_lattice _).trans_le inf_le_right
theorem jets_le (E v) : jets Y E v ≤ lat (Y.gauss.jets (std n E)) := by simpa using Y.gauss.jet_le (std n v) _

def columns (u : b → Fin 2 → ℝ) (T) (f : Matrix a b (Y.Pt → Bop K)) : K.Mod (a × Fin (Y.dim (std n T))) :=
  univ.sup fun j => (Lin.Map.tuple fun i => Y.act (std n (u j)) (std n T) (f i j)).act (sections Y (u j))

def ideal (u : b → Fin 2 → ℝ) (T) (f : b → Y.Pt → Bop K) := univ.sup fun j => (Y.act (std n (u j)) (std n T) (f j)).act (sections Y (u j))

def Takes (v T : Fin 2 → ℝ) (f : Y.Pt → Bop K) : Prop := Y.gauss.Integral (std n T - std n v) f ∧ Off Y.sites f

variable {Y} {f : Matrix a b (Y.Pt → Bop K)} {x : Y.Pt → Bop K} {y : b → Y.Pt → Bop K}

theorem integral_mono {D D'} (h : Y.Integral D x) (l : D ≤ D') (z : Y.gauss.height D = Y.gauss.height D' := by simp) : Y.Integral D' x :=
  Fibre.integral_iff.1 ((Fibre.integral_iff.2 h).vanishes.change (Y.forms_mono l h.1) (by rw [z])).integral

theorem Takes.of (h : Y.Integral (std n w) x) (o : Off Y.sites x) (l : v + w ≤ T) : Takes Y v T x :=
  ⟨Fibre.integral_iff.2 (integral_mono h (le_sub_iff_add_le'.2 (by simpa using std_mono l))), o⟩

theorem Takes.acts (h : Takes Y v T x) : Y.Acts (std n v) (std n T) x := ⟨h.1.1, h.2⟩
theorem Takes.le (h : Takes Y v T x) : (Y.act _ _ x).act (sections Y v) ≤ sections Y T := Y.gauss.act_le_lattice h.1 h.2
theorem Takes.mem (h : Takes Y v T x) {z} (k : z ∈ sections Y v) : Y.app _ _ x z ∈ sections Y T := h.le ((mem_act _).2 ⟨z, k, rfl⟩)

theorem Takes.op (h : Takes Y v T x) (E z) : op _ (Y.gauss.value x) (sub.onMap (Y.gauss.jet (std n v) E) z) = sub.onMap (Y.gauss.jet (std n T) E) (Y.app _ _ x z) := by
  simpa [Forms.op] using congr(sub.onMap $(Y.gauss.jet_act E h.1.1 h.2) z).symm

theorem mem_columns {z} : z ∈ columns Y u T f ↔ ∃ x : ∀ j, _, (∀ j, x j ∈ sections Y (u j)) ∧ (fun i => ∑ j, Y.app _ _ (f i j) (x j)).uncurry = z := by
  simp only [columns, mem_univ_sup, mem_act]
  refine ⟨fun ⟨_, h, e⟩ => ?_, fun ⟨x, h, e⟩ => ⟨_, fun j => ⟨_, h j, rfl⟩, by ext ⟨⟩; simp [← e]⟩⟩
  choose x h k using h; exact ⟨x, h, by ext ⟨⟩; simp [← e, ← k]⟩

theorem columns_le (h : ∀ i j, Takes Y (u j) T (f i j)) : columns Y u T f ≤ (sections Y T).right a := fun _ k => by
  obtain ⟨x, p, rfl⟩ := mem_columns.1 k; exact mem_right.2 fun i => sum_mem (t := univ) fun j _ => (h i j).mem (p j)

theorem columns_ball (h : ∀ i j, Takes Y (u j) T (f i j)) : columns Y u T f ≤ ball 0 := fun _ k =>
  (ball_right 0).le (mem_right.2 fun i => sections_le Y T (mem_right.1 (columns_le h k) i))

theorem ideal_le (h : ∀ j, Takes Y (u j) T (y j)) : ideal Y u T y ≤ sections Y T := Finset.sup_le fun j _ => (h j).le

theorem len_row (h : ∀ j, Takes Y (u j) T (y j)) : len (columns Y u T (.of fun _ : Unit => y)) (ball θ) = len (ideal Y u T y) (ball θ) := by
  have := (ideal_le h).trans (sections_le Y T)
  suffices columns Y u T (.of fun _ : Unit => y) = (ideal Y u T y).right Unit by rw [this, ← ball_right, len_right (ideal Y u T y) (ball θ)]; simp
  ext z; simp only [mem_columns, mem_right, ideal, mem_univ_sup, mem_act]
  refine ⟨fun ⟨x, h, e⟩ _ => ⟨_, fun j => ⟨_, h j, rfl⟩, by rw [← e]; rfl⟩, fun h => ?_⟩
  obtain ⟨_, h, e⟩ := h (); choose x h k using h; exact ⟨x, h, by simp only [Matrix.of_apply, k, e]; rfl⟩

theorem len_targets {ν : Type} [Finite ν] {T : a → Fin 2 → ℝ} {M : K.Mod ν} (π : (Σ i, Fin (Y.dim (std n (T i)))) ≃ ν) (h : ∀ i j, Takes Y (u j) (T i) (f i j)) (l : ∀ i, T i ≤ E)
    (mem : ∀ z, z ∈ M ↔ ∃ x : ∀ _, _, (∀ j, x j ∈ sections Y (u j)) ∧ ∀ i, (fun k => z (π ⟨i, k⟩)) = ∑ j, Y.app _ _ (f i j) (x j)) :
    len (image (jets Y E <| u ·) (f.map Y.gauss.value)) (ball θ) = len M (ball θ) := by
  obtain ⟨J, app⟩ : ∃ J : K.Map ν (a × _), ∀ z i, (fun k => sub.onMap J z (i, k)) = sub.onMap (Y.gauss.jet (std n (T i)) (std n E)) fun k => z (π ⟨i, k⟩) := by
    classical
    exact ⟨∑ i, (Lin.Map.ofMat (.ofEntries fun p k => if p = (i, k) then 1 else 0)).comp ((Y.gauss.jet _ (std n E)).comp (.ofMat (.pull fun k => π ⟨i, k⟩))),
      fun z i => by ext; simp [ite_and, Function.comp_def]⟩
  have e : image (jets Y E <| u ·) (f.map Y.gauss.value) = J.act M := by
    ext z; rw [Forms.mem_image]; simp only [mem_act, mem]
    refine ⟨fun ⟨_, k, e⟩ => ?_, fun ⟨_, ⟨x, k, p⟩, e⟩ => ⟨_, fun j => ⟨_, k j, rfl⟩, fun i => by simp only [← e, app, p, Matrix.map_apply, (h i _).op, ← map_sum]⟩⟩
    choose x k p using k
    obtain ⟨y, q⟩ := π.injective.surjective_comp_right (Sigma.uncurry fun i => ∑ j, Y.app _ (std n (T i)) (f i j) (x j))
    replace q i : (fun k => y (π ⟨i, k⟩)) = ∑ j, Y.app _ _ (f i j) (x j) := funext fun k => congrFun q ⟨i, k⟩
    exact ⟨y, ⟨x, k, q⟩, funext fun i => congrFun ((app _ i.1).trans (.trans (by simp only [q, ← p, Matrix.map_apply, (h i.1 _).op, ← map_sum]) (e i.1).symm)) i.2⟩
  have frame {z} (k : z ∈ M) i : (fun k => z (π ⟨i, k⟩)) ∈ sections Y (T i) := have ⟨_, k, e⟩ := (mem z).1 k; e i ▸ sum_mem fun j _ => (h i j).mem (k j)
  have balls z t : z ∈ (ball t : K.Mod ν) ↔ ∀ i, (fun k => z (π ⟨i, k⟩)) ∈ ball (K := K) t := by
    simp +singlePass only [mem_ball_iff]; exact π.surjective.forall.trans Sigma.forall
  have iff z (k : z ∈ M) : z ∈ J.submodulePreimage (ball θ) ↔ z ∈ ball θ := by
    rw [mem_preact, balls, ← ball_right, mem_right]
    refine forall_congr' fun i => ?_
    have := congr((fun k => z (π ⟨i, k⟩)) ∈ twist θ $(Y.gauss.into (D := std n (T i)) (E := std n E) (by simpa using l i)))
    rw [app]; simp [Y.gauss_lattice, lat, mem_preact, ← preact_twist] at this
    exact this _ (Y.app_self (frame k i).1)
  have w : M ≲ ball θ := by have : M ≤ ball 0 := fun _ k => (balls ..).2 fun i => ((Y.gauss_lattice _).le (frame k i)).2
                            within
  have w' := e ▸ image_within (fun j => (jets_le Y E (u j)).trans inf_le_right) (f.map Y.gauss.value) θ
  have le : M ⊓ ball θ ≤ _ := fun z k => (iff z k.1).2 k.2
  rw [e, len_act_eq _ _ _ w']; exact (len_congr (iff · · |>.2) w).antisymm (len_congr (iff · · |>.1) (.trans (by within) (.of_le le)))

theorem len_jets (h : ∀ i j, Takes Y (u j) T (f i j)) (l : T ≤ E) : len (image (jets Y E <| u ·) (f.map Y.gauss.value)) (ball θ) = len (columns Y u T f) (ball θ) :=
  len_targets (.sigmaEquivProd ..) h (fun _ => l) fun z => mem_columns.trans <| exists_congr fun _ => and_congr_right' ⟨fun e _ => e ▸ rfl, fun e => funext fun p => (congrFun (e p.1) p.2).symm⟩

theorem len_perm (h : ∀ i j, Takes Y (u j) T (f i j)) {g : Equiv.Perm Site} (o : ∀ s ∈ Y.sites, g s = s) :
    len (columns Y u T (g • f)) (ball θ) = len (columns Y u T f) (ball θ) := by
  have := columns_ball h
  rw [← len_move g (columns Y u T f) (ball θ), move_ball]; congr 1
  rw [columns, columns, apply_sup_eq_sup_comp (move g ·) (by simp) (by simp)]
  refine Finset.sup_congr rfl fun j _ => ?_
  obtain ⟨U, s, -, fix⟩ := Y.gauss.lies_lattice (std n (u j))
  simp [move_act, Y.act_perm (h _ _).1.1 (h _ _).2 o, fix g fun _ k => o _ (s k)]

theorem columns_eq (h : ∀ i j, Takes Y v T (f i j)) : columns Y (fun _ => v) T f = (Lin.Map.matrix fun i j => Y.act (std n v) (std n T) (f i j)).act (ball 0) := by
  ext z; rw [mem_columns, mem_act]
  refine ⟨fun ⟨x, k, e⟩ => ⟨Function.uncurry x, (ball_right 0).le (mem_right.2 (sections_le Y v <| k ·)), by ext ⟨⟩; simp [← e]⟩,
    fun ⟨x, k, e⟩ => ⟨fun j => Y.app _ _ 1 (fun k => x (j, k)), fun j => ?_, ?_⟩⟩
  · have := (mem_act (Y.act (std n v) (std n v) 1)).2 ⟨_, pull_ball k (j, ·), rfl⟩
    exact (Y.gauss_lattice _).ge ⟨(Frames.Acts.one le_rfl).act_le_sub _ this, Y.act_le (by simpa using Forms.Integral.one) .one this⟩
  · have this i j z := congr(sub.onMap $((h i j).acts.comp_one) z)
    ext ⟨⟩; simp at this; simp [← e, this]

theorem len_sections (p : 0 ≤ θ) (v) : len (sections Y v) (ball θ) = θ * rk (Y.frame (std n v)) := by rw [sections, Y.gauss_lattice, len_lat_ball _ p]

theorem twist_sections (θ v) : twist θ (sections Y v) = sub (Y.frame _) ⊓ ball θ := by simp [sections, Y.gauss_lattice, lat]

theorem len_twist_sections {M} (l : M ≤ sections Y v) : len M (twist θ (sections Y v)) = len M (ball θ) :=
  have := l.trans (sections_le Y v)
  (len_congr (fun _ h k => (twist_sections θ v).ge ⟨(l h).1, k⟩) (by within)).antisymm (len_mono le_rfl ((twist_sections θ v).trans_le inf_le_right))

theorem solve (h : Takes Y w T x) (k : ∀ j, Takes Y v T (y j)) (p : 0 ≤ θ) : ∃ (c : _) (u : b → _), Y.Integral (std n w) c ∧ (∀ j, Y.Integral (std n v) (u j)) ∧
    Y.gauss.Vanishes (std n T) θ (x * c - y ⬝ᵥ u) ∧ θ * rk (Y.frame (std n w)) + len (ideal Y (fun _ => v) T y) (ball θ) ≤
      len (ideal Y (Option.elim · w fun _ => v) T (Option.elim · x y)) (ball θ) + rk (Y.frame (std n w)) * Y.gauss.length (-1) θ c := by
  set N := ideal Y (fun _ => v) T y
  let P := (Y.act (std n w) _ x).submodulePreimage (N ⊔ ball θ)
  have key z (p : z ∈ sections Y w) (q : z ∈ P) : ∃ t : b → _, (∀ j, t j ∈ sections Y v) ∧ Y.app _ _ x z + ∑ j, Y.app _ _ (y j) (t j) ∈ twist θ (sections Y T) := by
    obtain ⟨r, o, s, q, e⟩ := Lin.Sub.mem_sup.1 ((mem_preact _).1 q)
    have := sub_mem (h.mem p) (ideal_le k o)
    rw [Frames.app, ← e, add_sub_cancel_left] at this
    obtain ⟨_, n, rfl⟩ := mem_univ_sup.1 o
    choose t n eq using fun j => (mem_act _).1 (n j)
    exact ⟨(-t ·), (neg_mem <| n ·), by simpa only [Frames.app, map_neg, sum_neg_distrib, eq, ← e, add_neg_cancel_comm] using (twist_sections θ T).ge ⟨this.1, q⟩⟩
  obtain ⟨s, i, z, l⟩ := Y.gauss.exists_solution (A := Unit) (D := fun j : Option b => std n (j.elim w fun _ => v)) (F := fun _ => std n T) (t := fun _ => θ)
    (c := fun _ j => j.elim x y) (fun _ => Option.rec h.acts (k · |>.acts)) none (Z := sections Y w ⊓ P) fun z h =>
      have ⟨t, n, l⟩ := key z h.1 h.2
      ⟨Option.rec z t, rfl, Option.rec h.1 n, fun _ => by rw [Fintype.sum_option]; exact l⟩
  refine ⟨s none, (-s <| some ·), (Fibre.integral_iff.1 (i none).1 :), fun j => ((Fibre.integral_iff.1 (i (some j)).1).neg :),
    by simpa [dotProduct] using z (), ?_⟩
  have e := Frames.List.Integral.length_eq (D := std n w) (i none).1 (s := -1) (by simp) θ
  rw [height_std, sub_zero] at e
  replace l : len (sections Y w ⊓ P) (twist θ (sections Y w)) ≤ rk (Y.frame (std n w)) * Y.gauss.depth (std n w) θ (s none) := l θ
  rw [len_twist_sections inf_le_left] at l
  have := sections_le Y w; have := (ideal_le k).trans (sections_le Y T); have := h.le.trans (sections_le Y T)
  have split : ideal Y (Option.elim · w fun _ => v) T (Option.elim · x y) = (Y.act _ _ x).act (sections Y w) ⊔ N :=
    eq_of_forall_ge_iff fun _ => by simp [ideal, N, Option.forall]
  have near : sections Y w ≲ P ⊓ ball θ := .inf ⟨θ, act_le_iff.1 (le_sup_of_le_right (by simpa using (twist θ).mono this))⟩ (by within)
  have t := (len_mono le_rfl inf_le_right near).trans (len_inf_eq _ _ _ near).le
  rw [len_sections p, ← len_act_eq (Y.act _ _ x) (sections Y w) (N ⊔ ball θ) (by within)] at t
  rw [e, split, len_sup_eq ((Y.act _ _ x).act (sections Y w)) N (ball θ)]; linarith

open scoped NNReal

theorem height_mono (e) : Y.gauss.height (.mono Wall.coord e) = 0 := by simp only [Divisor.mono, map_sum, height_coord, sum_const_zero]

theorem mono_nonneg (e) : 0 ≤ Divisor.mono (n := n) Wall.coord e := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by simp

theorem ideal_monomials {e : b → _} (h : ∀ j, ∃ z, Y.Inverse (std n T - .mono Wall.coord (e j) - std n (u j)) (y j) z) (o : ∀ j, Off Y.sites (y j))
    (d : ∀ j, (std n (u j)).deg = (std n T - .mono Wall.coord (e j)).deg) : ideal Y u T y = lat (univ.sup fun j => Y.part (std n T) (.mono Wall.coord (e j))) := by
  classical
  have s := Y.graded.saturated (std n T) (univ.image e)
  simp only [sup_image, Function.comp_def] at s
  refine .trans (Finset.sup_congr rfl fun j _ => ?_) (s.symm.trans ?_)
  · obtain ⟨z, i⟩ := h j
    obtain ⟨g, fix, off⟩ := Y.exists_perm_off Y.countable (fun _ : Unit => ⟨_, i.1.1⟩) (fun _ => o j) fun _ : Unit => ⟨_, i.symm.1.1⟩
    have k := i.perm g
    rw [fix ()] at k
    rw [Y.gauss.lattice_inf_part (mono_nonneg _) (sub_add_cancel ..), height_mono, ← k.act_lattice Y.gauss (d j) (o j) (off ()), ← act_comp,
      ← (Frames.Acts.one (sub_le_self _ (mono_nonneg _))).act_mul ⟨i.1.1, o j⟩]
    simp
  rw [Y.gauss_lattice, lat, inf_right_comm, inf_of_le_right (sub.mono (Finset.sup_le fun _ _ => Y.part_le _ (mono_nonneg _))), lat]

theorem rk_parts (s : Finset b) (e : b → _) {c} (h : ∀ j ∈ s, e j ⊔ c = e j + c) (D) :
    rk (Y.part D (.mono Wall.coord c) ⊔ s.sup fun j => Y.part D (.mono Wall.coord (e j))) + rk (s.sup fun j => Y.part (D - .mono Wall.coord c) (.mono Wall.coord (e j))) =
      rk (Y.frame (D - .mono Wall.coord c)) + rk (s.sup fun j => Y.part D (.mono Wall.coord (e j))) := by
  classical
  have d := Y.graded.distrib D (s.image e) c
  simp only [sup_image, Function.comp_def] at d
  have l := sub_le_self D (mono_nonneg c)
  rw [← Y.gauss.rk_image_one l le_rfl, (Frames.Acts.one l).image_frame, ← Y.gauss.rk_image_one l (Finset.sup_le fun _ _ => Y.part_le _ (mono_nonneg _)),
    apply_sup_eq_sup_comp (Y.act _ D 1).image (Lin.Map.image_sup _) (by simp), ← Frames.part, ← rk_sup_add_inf (Y.part D _), inf_comm, d]
  congr 2; exact Finset.sup_congr rfl fun j k => by rw [h j k, Divisor.mono_add]; exact Y.image_part (mono_nonneg _) (mono_nonneg _)

end SteinbergForms.Canonical.Forms.Frames
