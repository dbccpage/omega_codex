import Gln.GaussianModel.Foundations.Lines.Correspondences.Defs
import Gln.GaussianModel.Foundations.Lines.Calculus.Main

noncomputable section
namespace GaussianFoundations.Lines.Corr
variable {Λ L : Type} [CompleteLattice L] [Legs Λ L] {i j k : Λ} {P S : Set Λ} {ι : Sort*}
  {X X' X'' Y Y' E E' V K C C' K' : L} {u u' v : ℝ → L} (g : Corr L i j P) (f : Corr L j k P)

def symm : Corr L j i P where
  Rel X' X := g X X'
  ratio := g.ratio⁻¹
  ratio_pos := inv_pos.2 g.ratio_pos
  left_notMem := g.right_notMem
  right_notMem := g.left_notMem
  lies_left := g.lies_right
  lies_right := g.lies_left
  iSup' := g.iSup'
  iInf' := g.iInf'
  rel_inf_of_lies := g.rel_inf_of_lies
  span' := g.span'
  excess' a b := by
    rw [g.excess' a b, ← mul_assoc, ← ENNReal.ofReal_mul' g.ratio_pos.le, inv_mul_cancel₀ g.ratio_pos.ne']; simp

@[simp] theorem symm_iff : g.symm X' X ↔ g X X' := Iff.rfl
@[simp] theorem symm_ratio : g.symm.ratio = g.ratio⁻¹ := rfl

protected theorem iSup {X X' : ι → L} (h : ∀ n, g (X n) (X' n)) : g (⨆ n, X n) (⨆ n, X' n) := by
  have := g.iSup' (X := fun p : Set.range (fun n => (X n, X' n)) => p.1.1) (X' := fun p => p.1.2) (by rintro ⟨_, n, rfl⟩; exact h n)
  rwa [iSup_range' Prod.fst, iSup_range' Prod.snd] at this
protected theorem iInf [Nonempty ι] {X X' : ι → L} (h : ∀ n, g (X n) (X' n)) : g (⨅ n, X n) (⨅ n, X' n) := by
  have := g.iInf' (X := fun p : Set.range (fun n => (X n, X' n)) => p.1.1) (X' := fun p => p.1.2) (by rintro ⟨_, n, rfl⟩; exact h n)
  rwa [iInf_range' Prod.fst, iInf_range' Prod.snd] at this
protected theorem bot : g ⊥ ⊥ := by simpa using g.iSup (ι := False) (X := fun _ => ⊥) (X' := fun _ => ⊥) nofun
protected theorem sup (a : g X X') (b : g Y Y') : g (X ⊔ Y) (X' ⊔ Y') := by
  rw [sup_eq_iSup, sup_eq_iSup]; exact g.iSup (Bool.rec b a)
protected theorem inf (a : g X X') (b : g Y Y') : g (X ⊓ Y) (X' ⊓ Y') := by
  rw [inf_eq_iInf, inf_eq_iInf]; exact g.iInf (Bool.rec b a)
theorem inf_iInf {X X' : ι → L} (e : g E E') (h : ∀ n, g (E ⊓ X n) (E' ⊓ X' n)) : g (E ⊓ ⨅ n, X n) (E' ⊓ ⨅ n, X' n) := by
  cases isEmpty_or_nonempty ι
  · simpa [iInf_of_empty]
  · rw [_root_.inf_iInf, _root_.inf_iInf]; exact g.iInf h
protected theorem proj (a : g C C') (b : g K K') (c : g X X') : g (proj C K X) (proj C' K' X') := g.inf (g.sup c b) a
theorem inf_passive (a : g X X') (V : L) (hV : Lies P V := by legs) : g (X ⊓ V) (X' ⊓ V) := g.rel_inf_of_lies a hV
theorem passive (a : g ⊤ ⊤) (V : L) (hV : Lies P V := by legs) : g V V := by simpa using g.rel_inf_of_lies a hV
protected theorem span (a : g X X') (S : Set Λ) (K : L) (hS : S ⊆ P := by legs) (hK : Lies S K := by legs) :
    g (span S K X) (span S K X') := g.span' a hS hK

theorem le_iff (a : g X X') (b : g Y Y') : X' ≤ Y' ↔ X ≤ Y := by
  rw [← Legs.excess_eq_zero (g.lies_left a) (g.lies_left b), ← Legs.excess_eq_zero (g.lies_right a) (g.lies_right b), g.excess' a b]
  simp [g.ratio_pos.not_ge]
theorem eq_iff (a : g X X') (b : g Y Y') : X' = Y' ↔ X = Y := by simp only [le_antisymm_iff, g.le_iff a b, g.le_iff b a]
theorem eq_bot_iff (a : g X X') : X' = ⊥ ↔ X = ⊥ := g.eq_iff a g.bot
theorem unique (a : g X X') (b : g X Y') : X' = Y' := (g.eq_iff a b).2 rfl

theorem lies_of (a : g X X') (h : Lies (insert i S) X) : Lies (insert j S) X' := by
  have := g.left_notMem
  have e : span (P \ S) ⊥ X' = X' := (g.eq_iff (g.span a _ _) a).2 ((span_le le_sup_left).antisymm (le_span _ _))
  exact (g.lies_right a).inter (T := (P \ S)ᶜ) (e ▸ lies_span_compl)
theorem lies_iff (a : g X X') (S : Set Λ) (_hS : S ⊆ P := by legs) : Lies (insert j S) X' ↔ Lies (insert i S) X :=
  ⟨g.symm.lies_of a, g.lies_of a⟩
theorem lies_one (a : g X X') (hX : Lies {i} X := by legs) : Lies {j} X' := by simpa using g.lies_of (S := ∅) a (by simpa)

theorem exists_rank_ne_zero (S : Set Λ) : ∃ V : L, FinRank S V ∧ rank S V ≠ 0 := by
  by_contra! h
  have : (⊤ : L) ≤ ⊥ := le_of_finRank S fun F _ f => ((rank_eq_zero S).1 (h F f)).le
  simpa [Legs.excess_empty] using excess_of_le (∅ : Set Λ) this

theorem excess_eq (a : g X X') (b : g Y Y') (S : Set Λ) (hS : S ⊆ P := by legs) (hX : Lies (insert i S) X := by legs)
    (hY : Lies (insert i S) Y := by legs) : excess (insert j S) X' Y' = .ofReal g.ratio * excess (insert i S) X Y := by
  obtain ⟨V, f, n⟩ := exists_rank_ne_zero (L := L) (P \ S)
  have := g.left_notMem; have := g.right_notMem; have := g.lies_of a hX; have := g.lies_of b hY
  have e := g.excess' (g.inf_passive a V) b
  rw [excess_mul_rank (insert j S) (P \ S) (e := by grind), excess_mul_rank (insert i S) (P \ S) (e := by grind), ← mul_assoc] at e
  exact (ENNReal.mul_left_inj n f.ne_top).1 e
theorem excess_one (a : g X X') (b : g Y Y') (hX : Lies {i} X := by legs) (hY : Lies {i} Y := by legs) :
    excess {j} X' Y' = .ofReal g.ratio * excess {i} X Y := by simpa using g.excess_eq a b ∅
theorem excess_self (g : Corr L i i P) (r : g.ratio = 1) (a : g X X') (b : g Y Y') (S : Set Λ) (hi : i ∈ S := by legs)
    (hS : S ⊆ insert i P := by legs) (hX : Lies S X := by legs) (hY : Lies S Y := by legs) : excess S X' Y' = excess S X Y := by
  simpa [r, hi] using g.excess_eq a b (S \ {i})

theorem sup_passive (e : g E E') (a : g (E ⊓ X) (E' ⊓ X')) (V : L) (hE : Lies {i} E := by legs) (hX : Lies {i} X := by legs)
    (hX' : Lies {j} X' := by legs) (hV : Lies P V := by legs) : g (E ⊓ (X ⊔ V)) (E' ⊓ (X' ⊔ V)) := by
  have := g.left_notMem; have := g.right_notMem; have := g.lies_one e
  rw [Exact.inf_mixed {i}, Exact.inf_mixed {j}]
  exact g.sup a (g.inf_passive e V)

theorem inf_total_eq (S : Set Λ) (fu : Antitone u) (fv : Antitone v) (t : ℝ) (hE : Lies S E := by legs)
    (hu : ∀ c, Lies S (u c) := by legs) (hv : ∀ c, Lies Sᶜ (v c) := by legs) : E ⊓ total u v t = total (E ⊓ u ·) v t := by
  refine le_antisymm ?_ (iSup_le fun s => by rw [inf_assoc]; exact inf_le_inf_left _ (le_iSup (fun s => u s ⊓ v (t - s)) s))
  rw [total, iSup_eq_iSup_finset, inf_iSup_directed _ (Monotone.directed_le fun _ _ l => biSup_mono l)]
  refine iSup_le fun F => ?_
  induction F using Finset.induction_on_max with
  | empty => simp
  | insert a F lt ih =>
    rw [Finset.iSup_insert]
    have h₁ : ⨆ s ∈ F, u s ⊓ v (t - s) ≤ ⨆ s ∈ F, v (t - s) := iSup₂_mono fun _ _ => inf_le_right
    have h₂ : ⨆ s ∈ F, v (t - s) ≤ v (t - a) := iSup₂_le fun s m => fv (by linarith [lt s m])
    have h₃ : u a ⊓ ⨆ s ∈ F, v (t - s) ≤ ⨆ s ∈ F, u s ⊓ v (t - s) := by
      rw [iSup_subtype', iSup_subtype', Exact.inf_iSup Sᶜ]
      exact iSup_mono fun s => inf_le_inf_right _ (fu (lt s s.2).le)
    have h₄ := Exact.prod_inf_sup S (X := E) (Y := u a) (V := v (t - a)) (W := ⨆ s ∈ F, v (t - s))
    refine le_of_mem fun x m => ?_
    obtain ⟨e, m⟩ := mem_inf.1 m
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.1 m
    rw [mem_inf] at hy
    obtain ⟨p, hp, hq⟩ := mem_sup_iff_sub.1 (mem_of_le h₄.le (mem_inf.2
      ⟨mem_inf.2 ⟨e, add_mem hy.2 (mem_of_le (h₁.trans h₂) hz)⟩, add_mem_sup hy.1 (mem_of_le h₁ hz)⟩))
    rw [← sub_add_cancel (y + z) p]
    refine add_mem (mem_of_le ih ?_) (mem_of_le (le_iSup (fun s => E ⊓ u s ⊓ v (t - s)) a) hp)
    simp only [mem_inf, add_sub_right_comm] at hp hq ⊢
    exact ⟨hq.1, add_mem (mem_of_le h₃ (mem_inf.2 ⟨sub_mem hy.1 hp.1.2, (add_mem_cancel_right (mem_of_le h₁ hz)).1 hq.2.2⟩)) hz⟩

theorem inf_total (a : ∀ c, g (E ⊓ u c) (E' ⊓ u' c)) (fu : IsFlag u) (fu' : IsFlag u') (fv : IsFlag v) (t : ℝ)
    (hE : Lies {i} E := by legs) (hu : ∀ c, Lies {i} (u c) := by legs) (hu' : ∀ c, Lies {j} (u' c) := by legs)
    (hv : ∀ c, Lies P (v c) := by legs) : g (E ⊓ total u v t) (E' ⊓ total u' v t) := by
  have := g.left_notMem; have := g.right_notMem
  have : Lies {j} E' := g.lies_one (X := E) (by simpa [fu.top, fu'.top] using a 0)
  rw [inf_total_eq {i} fu.anti fv.anti t, inf_total_eq {j} fu'.anti fv.anti t]
  exact g.iSup fun s => g.inf_passive (a s) _ (hv _)

theorem lies_image (Y : L) : Lies (insert j P) (g.image Y) := lies_sInf fun _ ⟨_, _, h⟩ => g.lies_right h
macro_rules | `(tactic| lies_atom) => `(tactic| apply Corr.lies_image)
theorem image_le (a : g X X') (h : Y ≤ X) : g.image Y ≤ X' := sInf_le ⟨X, h, a⟩
theorem image_eq (a : g X X') : g.image X = X' := (g.image_le a le_rfl).antisymm (le_sInf fun _ ⟨_, l, b⟩ => (g.le_iff a b).2 l)
theorem image_mono : Monotone g.image := fun _ _ l => sInf_le_sInf fun _ ⟨X, m, a⟩ => ⟨X, l.trans m, a⟩
theorem exists_image (e : g E E') (h : Y ≤ E) : ∃ X, Y ≤ X ∧ g X (g.image Y) := by
  have : Nonempty {X' | ∃ X, Y ≤ X ∧ g X X'} := ⟨E', E, h, e⟩
  choose X l a using fun X' : {X' | ∃ X, Y ≤ X ∧ g X X'} => X'.2
  rw [image, sInf_eq_iInf']
  exact ⟨_, le_iInf l, g.iInf a⟩
theorem image_le_iff (e : g E E') (h : Y ≤ E) (a : g X X') : g.image Y ≤ X' ↔ Y ≤ X :=
  have ⟨_, l, b⟩ := g.exists_image e h
  ⟨fun m => l.trans ((g.le_iff b a).1 m), g.image_le a⟩
theorem image_le_iff_of_inf (e : g E E') (h : Y ≤ E) (a : g (E ⊓ X) (E' ⊓ X')) : g.image Y ≤ X' ↔ Y ≤ X := by
  simpa [h, g.image_le e h] using g.image_le_iff e h a
theorem image_eq_bot_iff (e : g E E') (h : Y ≤ E) : g.image Y = ⊥ ↔ Y = ⊥ := by simpa using g.image_le_iff e h g.bot

def trans : Corr L i k P where
  Rel X X'' := ∃ X', g X X' ∧ f X' X''
  ratio := g.ratio * f.ratio
  ratio_pos := mul_pos g.ratio_pos f.ratio_pos
  left_notMem := g.left_notMem
  right_notMem := f.right_notMem
  lies_left := fun ⟨_, a, _⟩ => g.lies_left a
  lies_right := fun ⟨_, _, b⟩ => f.lies_right b
  iSup' h := by choose X a b using h; exact ⟨_, g.iSup a, f.iSup b⟩
  iInf' h := by choose X a b using h; exact ⟨_, g.iInf a, f.iInf b⟩
  rel_inf_of_lies := fun ⟨_, a, b⟩ h => ⟨_, g.rel_inf_of_lies a h, f.rel_inf_of_lies b h⟩
  span' := fun ⟨_, a, b⟩ l h => ⟨_, g.span' a l h, f.span' b l h⟩
  excess' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => by rw [f.excess' b d, g.excess' a c, ENNReal.ofReal_mul g.ratio_pos.le]; ring

def restrict (S : Set Λ) (hS : S ⊆ P := by legs) : Corr L i j S where
  Rel X X' := g X X' ∧ Lies (insert i S) X
  ratio := g.ratio
  ratio_pos := g.ratio_pos
  left_notMem h := g.left_notMem (hS h)
  right_notMem h := g.right_notMem (hS h)
  lies_left a := a.2
  lies_right a := g.lies_of a.1 a.2
  iSup' h := ⟨g.iSup fun n => (h n).1, lies_iSup fun n => (h n).2⟩
  iInf' h := ⟨g.iInf fun n => (h n).1, lies_iInf fun n => (h n).2⟩
  rel_inf_of_lies := fun ⟨a, _⟩ _ => ⟨g.inf_passive a _, by legs⟩
  span' := fun ⟨a, _⟩ l h => ⟨g.span' a (l.trans hS) h, by legs⟩
  excess' a b := g.excess_eq a.1 b.1 S hS a.2 b.2

theorem trans_iff : g.trans f X X'' ↔ ∃ X', g X X' ∧ f X' X'' := Iff.rfl
theorem restrict_iff {hS} : g.restrict S hS X X' ↔ g X X' ∧ Lies (insert i S) X := Iff.rfl
@[simp] theorem trans_ratio : (g.trans f).ratio = g.ratio * f.ratio := rfl
@[simp] theorem restrict_ratio {hS} : (g.restrict S hS).ratio = g.ratio := rfl

theorem exists_relabel (e : Relabel Λ L) (h : e.leg i = j) (hP : ∀ l ∈ P, e.leg l = l) (hi : i ∉ P := by legs) :
    ∃ g : Corr L i j P, g.ratio = 1 ∧ ∀ X X', g X X' ↔ Lies (insert i P) X ∧ e.map X = X' := by
  have img {S} (l : S ⊆ P) : e.leg '' S = S := (Set.image_congr fun a m => hP a (l m)).trans (Set.image_id' S)
  have all : e.leg '' insert i P = insert j P := by rw [Set.image_insert_eq, img le_rfl, h]
  have fix {V} (l : Lies P V) : e.map V = V := e.fixed (l.mono' hP)
  exact ⟨{
    Rel X X' := Lies (insert i P) X ∧ e.map X = X'
    ratio := 1
    ratio_pos := one_pos
    left_notMem := hi
    right_notMem m := hi (e.leg.injective ((hP j m).trans h.symm) ▸ m)
    lies_left a := a.1
    lies_right a := a.2 ▸ e.lies a.1 all.le
    iSup' a := ⟨lies_iSup fun n => (a n).1, by simp only [e.map.map_iSup, fun n => (a n).2]⟩
    iInf' a := ⟨lies_iInf fun n => (a n).1, by simp only [e.map.map_iInf, fun n => (a n).2]⟩
    rel_inf_of_lies a l := ⟨a.1.inf l.mono, by rw [e.map.map_inf, a.2, fix l]⟩
    span' a l k := ⟨lies_span k a.1.mono, by rw [e.map_span, img l, a.2, fix (k.mono' l)]⟩
    excess' a b := by rw [← a.2, ← b.2, e.excess_map all a.1 b.1]; simp }, rfl, fun _ _ => .rfl⟩

end GaussianFoundations.Lines.Corr
