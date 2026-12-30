import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Metric

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {J : Type*} {M N X Z : K.Mod ι} {Y : J → K.Mod ι} {P : Set (K.Mod ι)}
  {S : Set Site} {ε : ℝ}

structure TorsionPair (K : Lin) [Tensor K] [ValuedField K] (ι : Type) [Finite ι] where
  top : K.Mod ι
  bot : K.Mod ι
  le : bot ≤ top
  torsion : top ≲ bot := by within

namespace TorsionPair
variable {Q : TorsionPair K ι}

def Sub (Q : TorsionPair K ι) : Type := {Y : K.Mod ι // Q.bot ≤ Y ∧ Y ≤ Q.top}

instance : Lattice Q.Sub := Subtype.lattice (fun _ _ a b => ⟨le_sup_of_le_left a.1, sup_le a.2 b.2⟩) fun _ _ a b => ⟨le_inf a.1 b.1, inf_le_of_left_le a.2⟩

instance : BoundedOrder Q.Sub where
  top := ⟨_, Q.le, le_rfl⟩
  bot := ⟨_, le_rfl, Q.le⟩
  le_top a := a.2.2
  bot_le a := a.2.1

def Sub.val (a : Q.Sub) : K.Mod ι := a.1
def elt (Q : TorsionPair K ι) (Y : K.Mod ι) (h : Y ∈ Set.Icc Q.bot Q.top) : Q.Sub := ⟨Y, h⟩

variable (a b : Q.Sub)

theorem Sub.mem : a.val ∈ Set.Icc Q.bot Q.top := a.2
@[ext] theorem Sub.ext {a b : Q.Sub} (h : a.val = b.val) : a = b := Subtype.ext h
@[simp] theorem val_element (Y h) : (Q.elt Y h).val = Y := rfl
@[simp] theorem val_sup : (a ⊔ b).val = a.val ⊔ b.val := rfl
@[simp] theorem val_inf : (a ⊓ b).val = a.val ⊓ b.val := rfl
@[simp] theorem val_top : (⊤ : Q.Sub).val = Q.top := rfl
@[simp] theorem val_bot : (⊥ : Q.Sub).val = Q.bot := rfl
@[simp] theorem val_le_val {a b : Q.Sub} : a.val ≤ b.val ↔ a ≤ b := .rfl
@[simp] theorem val_within : a.val ≲ b.val := Q.torsion.mono a.mem.2 b.mem.1

instance : RankLattice Q.Sub where
  rk a := len a.val Q.bot
  rk_bot := by simp
  rk_sup_add_inf a b := len_modular_left a.mem.1 _ (val_within (a ⊔ b) ⊥)
  rk_strictMono a b h := by
    by_contra! n
    exact h.not_ge (le_of_len (Y := b.val) (Z := a.val) (val_within b a) (by linarith [len_add (X := b.val) (Y := a.val) (Z := Q.bot) a.mem.1 (val_le_val.2 h.le) (val_within b ⊥)]))

theorem rk_eq : rk a = len a.val Q.bot := rfl

theorem exc_eq_len_val : exc a b = len a.val b.val := by
  rw [exc, rk_eq, rk_eq, val_sup, ← len_add (X := a.val ⊔ b.val) b.mem.1 le_sup_right (val_within (a ⊔ b) ⊥)]; simp

theorem dist_eq : dist a b = len a.val b.val + len b.val a.val := by rw [dist_eq_excess_add_excess, exc_eq_len_val, exc_eq_len_val]
theorem isometry_val : Isometry (Sub.val (Q := Q)) := fun a b => by rw [edist_dist a, dist_eq, edist_eq_len] <;> simp
@[fun_prop] theorem continuous_val : Continuous (Sub.val (Q := Q)) := isometry_val.continuous

instance : CompleteSpace Q.Sub := Metric.complete_of_cauchySeq_tendsto fun u c => by
  obtain ⟨M, m, h⟩ := exists_limit Q.torsion (fun n => (u n).mem) <|
    squeeze_zero (by simp) (fun n => by simp [dist_eq]) (cauchySeq_iff_tendsto_dist_atTop_0.1 c)
  exact ⟨Q.elt M m, tendsto_iff_dist_tendsto_zero.2 (by simpa only [dist_eq, val_element] using h)⟩

theorem exists_tendsto [SemilatticeSup J] (Q : TorsionPair K ι) (m : Monotone Y ∨ Antitone Y) (i : J) (h : ∀ j, i ≤ j → Y j ∈ Set.Icc Q.bot Q.top) :
    ∃ M, Tendsto Y atTop (𝓝 M) := by
  have : Nonempty J := ⟨i⟩
  obtain ⟨a, t⟩ := GaussianFoundations.Flag.exists_tendsto (Y := fun j => Q.elt (Y (i ⊔ j)) (h _ le_sup_left))
    (m.imp (fun m _ _ l => m (sup_le_sup_left l i)) fun m _ _ l => m (sup_le_sup_left l i))
  exact ⟨a.val, ((continuous_val.tendsto a).comp t).congr' ((eventually_ge_atTop i).mono fun j l => by simp [l])⟩

end TorsionPair

theorem isComplete_Icc (w : X ≲ Z) : IsComplete (Set.Icc Z X) := by
  by_cases l : Z ≤ X
  · convert (TorsionPair.isometry_val (Q := ⟨X, Z, l, w⟩)).isUniformInducing.isComplete_range
    exact Subtype.range_coe.symm
  · simpa [Set.Icc_eq_empty l] using isCompact_empty.isComplete

theorem exists_tendsto_of_monotone [SemilatticeSup J] (m : Monotone Y) (h : ∀ j, Y j ≤ X) (i : J) (w : X ≲ Y i := by within) :
    ∃ M, Tendsto Y atTop (𝓝 M) := TorsionPair.exists_tendsto ⟨X, Y i, h i, w⟩ (.inl m) i fun j l => ⟨m l, h j⟩

theorem exists_tendsto_of_antitone [SemilatticeSup J] (m : Antitone Y) (h : ∀ j, Z ≤ Y j) (i : J) (w : Y i ≲ Z := by within) :
    ∃ M, Tendsto Y atTop (𝓝 M) := TorsionPair.exists_tendsto ⟨Y i, Z, h i, w⟩ (.inr m) i fun j l => ⟨h j, m l⟩

def modSup (Y : J → K.Mod ι) : K.Mod ι := limUnder atTop fun F : Finset J => F.sup Y

def HasSup (Y : J → K.Mod ι) : Prop := ∃ M, Tendsto (fun F : Finset J => F.sup Y) atTop (𝓝 M)

theorem hasSup_of_le (h : ∀ j, Y j ≤ X) (i : J) (w : X ≲ Y i := by within) : HasSup Y := by
  classical exact exists_tendsto_of_monotone (fun _ _ => Finset.sup_mono) (fun _ => Finset.sup_le fun j _ => h j) {i} (by simpa)

namespace HasSup
variable (y : HasSup Y)
include y

theorem tendsto : Tendsto (fun F : Finset J => F.sup Y) atTop (𝓝 (modSup Y)) := tendsto_nhds_limUnder y

theorem le (j : J) : Y j ≤ modSup Y := ge_of_tendsto y.tendsto ((GaussianFoundations.Flag.eventually_mem_finset j).mono fun _ => Finset.le_sup)

theorem le_iff : modSup Y ≤ X ↔ ∀ j, Y j ≤ X :=
  ⟨fun h j => (y.le j).trans h, fun h => le_of_tendsto' y.tendsto fun _ => Finset.sup_le fun j _ => h j⟩

theorem of_closed [Nonempty J] (c : IsClosed P) (s : ∀ M ∈ P, ∀ N ∈ P, M ⊔ N ∈ P) (h : ∀ j, Y j ∈ P) : modSup Y ∈ P :=
  c.mem_of_tendsto y.tendsto <| (GaussianFoundations.Flag.eventually_mem_finset (Classical.arbitrary J)).mono fun F m =>
    Finset.sup'_eq_sup ⟨_, m⟩ Y ▸ Finset.sup'_mem P s F _ Y fun j _ => h j

theorem mem_closure [Nonempty J] (d : Directed (· ≤ ·) Y) : modSup Y ∈ closure (Set.range Y) := by
  choose u h using d.finset_le
  have l F : F.sup Y ≤ Y (u F) := Finset.sup_le (h F)
  have w := y.tendsto.eventually (eventually_within _)
  have k F := y.le (u F)
  refine mem_closure_of_tendsto (f := fun F => Y (u F)) ((tendsto_iff_len (w.mono fun F w => ⟨(k F).within, w.2.trans_le (l F)⟩)).2 ?_) (by simp)
  refine squeeze_zero' (by simp [add_nonneg]) (w.mono fun F w => ?_) ((tendsto_iff_len w).1 y.tendsto)
  rw [len_of_le (k F)]; exact add_le_add (by simp) (len_mono_right _ (l F) w.2)

theorem of_directed [Nonempty J] (d : Directed (· ≤ ·) Y) (c : IsClosed P) (h : ∀ j, Y j ∈ P) : modSup Y ∈ P :=
  closure_minimal (Set.range_subset_iff.2 h) c (y.mem_closure d)

theorem exists_near [Nonempty J] (d : Directed (· ≤ ·) Y) (e : 0 < ε) : ∃ j, modSup Y ≲ Y j ∧ len (modSup Y) (Y j) < ε := by
  obtain ⟨_, ⟨a, b⟩, j, rfl⟩ := mem_closure_iff_nhds.1 (y.mem_closure d) _ ((eventually_within _).and (eventually_len_lt _ e))
  exact ⟨j, a.2, b.2⟩

theorem exists_finset (e : 0 < ε) : ∃ F : Finset J, modSup Y ≲ F.sup Y ∧ len (modSup Y) (F.sup Y) < ε :=
  (y.tendsto.eventually ((eventually_within _).and (eventually_len_lt _ e))).exists.imp fun _ h => ⟨h.1.2, h.2.2⟩

theorem lies (h : ∀ j, Lies S (Y j)) : Lies S (modSup Y) := Lies.of_tendsto y.tendsto (.of_forall fun _ => (Lies S).finsetSup fun j _ => h j)

theorem apply (f : K.Mod ι → K.Mod κ) (s : ∀ M N, f (M ⊔ N) = f M ⊔ f N) (b : f ⊥ = ⊥ := by simp) (c : Continuous f := by fun_prop) :
    HasSup (fun j => f (Y j)) ∧ modSup (fun j => f (Y j)) = f (modSup Y) := by
  have t : Tendsto (fun F : Finset J => F.sup fun j => f (Y j)) _ _ := ((c.tendsto _).comp y.tendsto).congr fun F => by
    induction F using Finset.cons_induction <;> simp_all
  exact ⟨⟨_, t⟩, t.limUnder_eq⟩

end HasSup

theorem tendsto_modSup [SemilatticeSup J] (m : Monotone Y) (h : ∀ j, Y j ≤ X) (i : J) (w : X ≲ Y i := by within) :
    Tendsto Y atTop (𝓝 (modSup Y)) := by
  have : Nonempty J := ⟨i⟩
  have y := hasSup_of_le h i w
  obtain ⟨M, t⟩ := exists_tendsto_of_monotone m h i w
  rwa [(y.le_iff.2 (m.ge_of_tendsto t)).antisymm (le_of_tendsto' t y.le)]

theorem exists_isGreatest (c : IsClosed P) (s : ∀ M ∈ P, ∀ N ∈ P, M ⊔ N ∈ P) (z : Z ∈ P) (h : ∀ M ∈ P, M ≤ X) (w : X ≲ Z := by within) :
    ∃ M, IsGreatest P M :=
  have y := hasSup_of_le (fun M : P => h M.1 M.2) ⟨Z, z⟩ w
  have : Nonempty P := ⟨⟨Z, z⟩⟩
  ⟨_, y.of_closed c s Subtype.prop, fun M m => y.le ⟨M, m⟩⟩

theorem lies_of_isGreatest (m : IsGreatest P M) (c : S.Countable) (h : ∀ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) → move g M ∈ P) : Lies S M :=
  lies_of_move_le c fun g f => m.2 (h g f)

def modInf (Y : J → K.Mod ι) : K.Mod ι := limUnder atTop fun F : Finset J => F.inf Y

def HasInf (Y : J → K.Mod ι) : Prop := ∃ M, Tendsto (fun F : Finset J => F.inf Y) atTop (𝓝 M)

theorem hasInf_of_le (h : ∀ j, X ≤ Y j) (i : J) (w : Y i ≲ X := by within) : HasInf Y := by
  classical exact exists_tendsto_of_antitone (fun _ _ => Finset.inf_mono) (fun _ => Finset.le_inf fun j _ => h j) {i} (by simpa)

namespace HasInf
variable (y : HasInf Y)
include y

theorem tendsto : Tendsto (fun F : Finset J => F.inf Y) atTop (𝓝 (modInf Y)) := tendsto_nhds_limUnder y

theorem le (j : J) : modInf Y ≤ Y j := le_of_tendsto y.tendsto ((GaussianFoundations.Flag.eventually_mem_finset j).mono fun _ => Finset.inf_le)

theorem le_iff : X ≤ modInf Y ↔ ∀ j, X ≤ Y j :=
  ⟨fun h j => (y.le j).trans' h, fun h => ge_of_tendsto' y.tendsto fun _ => Finset.le_inf fun j _ => h j⟩

theorem of_closed [Nonempty J] (c : IsClosed P) (s : ∀ M ∈ P, ∀ N ∈ P, M ⊓ N ∈ P) (h : ∀ j, Y j ∈ P) : modInf Y ∈ P :=
  c.mem_of_tendsto y.tendsto <| (GaussianFoundations.Flag.eventually_mem_finset (Classical.arbitrary J)).mono fun F m =>
    Finset.inf'_eq_inf ⟨_, m⟩ Y ▸ Finset.inf'_mem P s F _ Y fun j _ => h j

theorem mem_closure [Nonempty J] (d : Directed (· ≥ ·) Y) : modInf Y ∈ closure (Set.range Y) := by
  choose u h using d.finset_le
  have l F : Y (u F) ≤ F.inf Y := Finset.le_inf (h F)
  have w := y.tendsto.eventually (eventually_within _)
  have k F := y.le (u F)
  refine mem_closure_of_tendsto (f := fun F => Y (u F)) ((tendsto_iff_len (w.mono fun F w => ⟨(l F).trans_within w.1, (k F).within⟩)).2 ?_) (by simp)
  refine squeeze_zero' (by simp [add_nonneg]) (w.mono fun F w => ?_) ((tendsto_iff_len w).1 y.tendsto)
  rw [len_of_le (k F)]; exact add_le_add (len_mono_left (l F) _ w.1) (by simp)

theorem of_directed [Nonempty J] (d : Directed (· ≥ ·) Y) (c : IsClosed P) (h : ∀ j, Y j ∈ P) : modInf Y ∈ P :=
  closure_minimal (Set.range_subset_iff.2 h) c (y.mem_closure d)

theorem exists_near [Nonempty J] (d : Directed (· ≥ ·) Y) (e : 0 < ε) : ∃ j, Y j ≲ modInf Y ∧ len (Y j) (modInf Y) < ε := by
  obtain ⟨_, ⟨a, b⟩, j, rfl⟩ := mem_closure_iff_nhds.1 (y.mem_closure d) _ ((eventually_within _).and (eventually_len_lt _ e))
  exact ⟨j, a.1, b.1⟩

theorem exists_finset (e : 0 < ε) : ∃ F : Finset J, F.inf Y ≲ modInf Y ∧ len (F.inf Y) (modInf Y) < ε :=
  (y.tendsto.eventually ((eventually_within _).and (eventually_len_lt _ e))).exists.imp fun _ h => ⟨h.1.1, h.2.1⟩

theorem lies (h : ∀ j, Lies S (Y j)) : Lies S (modInf Y) := Lies.of_tendsto y.tendsto (.of_forall fun _ => (Lies S).finsetInf fun j _ => h j)

theorem apply (f : K.Mod ι → K.Mod κ) (s : ∀ M N, f (M ⊓ N) = f M ⊓ f N) (b : f ⊤ = ⊤ := by simp) (c : Continuous f := by fun_prop) :
    HasInf (fun j => f (Y j)) ∧ modInf (fun j => f (Y j)) = f (modInf Y) := by
  have t : Tendsto (fun F : Finset J => F.inf fun j => f (Y j)) _ _ := ((c.tendsto _).comp y.tendsto).congr fun F => by
    induction F using Finset.cons_induction <;> simp_all
  exact ⟨⟨_, t⟩, t.limUnder_eq⟩

end HasInf

theorem tendsto_modInf [SemilatticeSup J] (m : Antitone Y) (h : ∀ j, X ≤ Y j) (i : J) (w : Y i ≲ X := by within) :
    Tendsto Y atTop (𝓝 (modInf Y)) := by
  have : Nonempty J := ⟨i⟩
  have y := hasInf_of_le h i w
  obtain ⟨M, t⟩ := exists_tendsto_of_antitone m h i w
  rwa [(y.le_iff.2 (m.le_of_tendsto t)).antisymm' (ge_of_tendsto' t y.le)]

theorem exists_isLeast (c : IsClosed P) (s : ∀ M ∈ P, ∀ N ∈ P, M ⊓ N ∈ P) (z : Z ∈ P) (h : ∀ M ∈ P, X ≤ M) (w : Z ≲ X := by within) :
    ∃ M, IsLeast P M :=
  have y := hasInf_of_le (fun M : P => h M.1 M.2) ⟨Z, z⟩ w
  have : Nonempty P := ⟨⟨Z, z⟩⟩
  ⟨_, y.of_closed c s Subtype.prop, fun M m => y.le ⟨M, m⟩⟩

theorem lies_of_isLeast (m : IsLeast P M) (c : S.Countable) (h : ∀ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) → move g M ∈ P) : Lies S M :=
  lies_of_le_move c fun g f => m.2 (h g f)

theorem exists_isGreatest_zero {f : K.Mod ι → ℝ} (l : Z ≤ X) (z : f Z ≤ 0) (c : ContinuousOn f (Set.Icc Z X))
    (s : ∀ M ≤ X, ∀ N ≤ X, f (M ⊔ N) ≤ f M + f N) (w : X ≲ Z := by within) : ∃ M, IsGreatest {M | M ≤ X ∧ f M ≤ 0} M := by
  obtain ⟨M, m, g⟩ := exists_isGreatest (c.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := 0)))
    (fun M m N n => ⟨⟨le_sup_of_le_left m.1.1, sup_le m.1.2 n.1.2⟩, (s M m.1.2 N n.1.2).trans (add_nonpos m.2 n.2)⟩) ⟨⟨le_rfl, l⟩, z⟩ (fun _ m => m.1.2) w
  exact ⟨M, ⟨m.1.2, m.2⟩, fun N n => le_sup_right.trans (g ⟨⟨le_sup_left, sup_le l n.1⟩, (s Z l N n.1).trans (add_nonpos z n.2)⟩)⟩

theorem exists_limit_twist {Y : ℕ → K.Mod ι} {e : ℕ → ℝ} (z : Tendsto e atTop (𝓝 0))
    (h : ∀ m n, m ≤ n → twist (e m) (Y m) ≤ Y n ∧ twist (e m) (Y n) ≤ Y m) :
    ∃ M, Tendsto Y atTop (𝓝 M) ∧ ∀ n, twist (e n) (Y n) ≤ M ∧ twist (e n) M ≤ Y n := by
  have k m n : twist (e m) (Y m) ≤ twist (-e n) (Y n) := (h m _ (le_max_left m n)).1.trans (twist_le_iff.1 (h n _ (le_max_right m n)).2)
  have y := hasSup_of_le (k · 0) 0 (by simp)
  have b n := And.intro (y.le n) (twist_le_iff.2 (y.le_iff.2 (k · n)))
  exact ⟨_, tendsto_of_twist_le z (.of_forall b), b⟩

end RankTwoForms.ValuedField
