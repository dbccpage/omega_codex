import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Limits

namespace SteinbergRankThree.Hodge.Form
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {α : Type} {l : Filter ℕ} {g : ℕ → Filter α} {p : ℕ → α → Prop} {u : Ultrafilter α} {r : ℕ}

def lists (u : Ultrafilter α) : ℕ → Ultrafilter (List α)
  | 0 => pure []
  | r + 1 => (lists u r).bind fun E => u.map (· :: E)

@[simp] theorem eventually_lists_zero {q : List α → Prop} : (∀ᶠ E in lists u 0, q E) ↔ q [] := .rfl

theorem eventually_lists_succ {q : List α → Prop} : (∀ᶠ E in lists u (r + 1), q E) ↔ ∀ᶠ E in lists u r, ∀ᶠ y in u, q (y :: E) := .rfl

def seqs (l : Filter ℕ) (g : ℕ → Filter α) : Filter (ℕ → α) where
  sets := {T | ∃ S : ℕ → Set α, (∀ n, S n ∈ g n) ∧ ∀ E : ℕ → α, (∀ᶠ n in l, E n ∈ S n) → E ∈ T}
  univ_sets := ⟨fun _ => .univ, by simp⟩
  sets_of_superset := fun ⟨S, m, h⟩ s => ⟨S, m, fun E e => s (h E e)⟩
  inter_sets := fun ⟨S, m, h⟩ ⟨T, m', h'⟩ => ⟨S ⊓ T, fun n => inter_mem (m n) (m' n), fun E e =>
    ⟨h E (e.mono fun _ => And.left), h' E (e.mono fun _ => And.right)⟩⟩

instance seqs_neBot [∀ n, (g n).NeBot] : (seqs l g).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨_, m, h⟩ => by
  choose E e using fun n => nonempty_of_mem (m n)
  exact ⟨E, h E (.of_forall e)⟩

instance [b : Unbounded l] : CountableInterFilter (seqs l g) := ⟨fun T c h => by
  obtain rfl | ne := T.eq_empty_or_nonempty
  · simp
  obtain ⟨s, rfl⟩ := c.exists_eq_range ne
  obtain ⟨f, t⟩ := b.out
  choose S m e using fun j => h (s j) ⟨j, rfl⟩
  refine ⟨fun n => ⋂ j ∈ Finset.Iic (f n), S j n, fun n => (biInter_finset_mem _).2 fun j _ => m j n, ?_⟩
  rintro E h _ ⟨j, rfl⟩
  exact e j E (by filter_upwards [h, t.eventually_ge_atTop j] with n h o using Set.mem_iInter₂.1 h j (by simpa))⟩

theorem seqs_of_eventually (h : ∀ᶠ n in l, ∀ᶠ e in g n, p n e) : ∀ᶠ E in seqs l g, ∀ᶠ n in l, p n (E n) :=
  ⟨fun n => {e | (∀ᶠ e in g n, p n e) → p n e}, fun _ => eventually_imp_distrib_left.2 id, fun _ e => h.mp e⟩

theorem eventually_of_seqs {𝒰 : Ultrafilter ℕ} {u : ℕ → Ultrafilter α} (h : ∃ᶠ E in seqs 𝒰 (u ·), ∀ᶠ n in 𝒰, p n (E n)) :
    ∀ᶠ n in 𝒰, ∀ᶠ e in u n, p n e := by
  by_contra n
  simp only [← Ultrafilter.eventually_not] at n
  exact h ((seqs_of_eventually n).mono fun _ => Ultrafilter.eventually_not.1)

theorem slow_of_seqs {𝒰 : Ultrafilter ℕ} {u : ℕ → Ultrafilter α} [Unbounded (𝒰 : Filter ℕ)] {p : ℕ → ℕ → α → Prop}
    (h : ∃ᶠ E in seqs 𝒰 (u ·), ∀ᶠ k in slow (𝒰 : Filter ℕ), ∀ᶠ n in 𝒰, p (k n) n (E n)) :
    ∀ᶠ k in slow (𝒰 : Filter ℕ), ∀ᶠ E in seqs 𝒰 (u ·), ∀ᶠ n in 𝒰, p (k n) n (E n) := by
  have all (j) : ∀ᶠ E in seqs 𝒰 (u ·), (∀ᶠ n in 𝒰, p j n (E n)) → ∀ᶠ n in 𝒰, ∀ᶠ e in u n, p j n e :=
    eventually_imp_distrib_right.2 eventually_of_seqs
  obtain ⟨E, h, all⟩ := (h.and_eventually (eventually_countable_forall.2 all)).exists
  exact (slow_of_eventually ((eventually_of_slow (p := fun j n => p j n (E n)) h).mono all)).mono fun _ => seqs_of_eventually

variable {Ω : Lin} [Tensor Ω] {N N' C : Ω.Sub Unit} {Y Y' : α → Ω.Sub Unit} {E : List α}

noncomputable def meet (N : Ω.Sub Unit) (Y : α → Ω.Sub Unit) (E : List α) : Ω.Sub Unit := E.foldr (Y · ⊓ ·) N

section
omit [Tensor Ω]

@[simp] theorem meet_nil : meet N Y [] = N := rfl
@[simp] theorem meet_cons (y) : meet N Y (y :: E) = Y y ⊓ meet N Y E := rfl

theorem meet_le : meet N Y E ≤ N := by
  induction E with
  | nil => rfl
  | cons _ _ h => exact inf_le_right.trans h

theorem meet_mono (n : N ≤ N') (y : ∀ y, Y y ≤ Y' y) : meet N Y E ≤ meet N' Y' E := by
  induction E with
  | nil => exact n
  | cons _ _ h => exact inf_le_inf (y _) h

theorem meet_mem {P : Class Ω} (n : P N) (y : ∀ y, P (Y y)) (E) : P (meet N Y E) := by
  induction E with
  | nil => exact n
  | cons _ _ h => exact P.inf (y _) h

@[simp] theorem meet_const : meet N (fun _ => N) E = N := by induction E <;> simp [*]

theorem meet_inf : meet (N ⊓ N') (fun y => Y y ⊓ Y' y) E = meet N Y E ⊓ meet N' Y' E := by
  induction E <;> simp [*, inf_inf_inf_comm]

theorem le_meet_iff : C ≤ meet N Y E ↔ C ≤ N ∧ ∀ y ∈ E, C ≤ Y y := by induction E <;> simp [*, and_left_comm]

theorem meet_le_of_mem {y} (h : y ∈ E) : meet N Y E ≤ Y y := (le_meet_iff.1 le_rfl).2 y h

end

theorem eventually_excess_meet_le {c : ℝ} (h : ∀ᶠ y in u, exc N (Y y) ≤ c) (r : ℕ) : ∀ᶠ E in lists u r, exc N (meet N Y E) ≤ r * c := by
  induction r with
  | zero => simp
  | succ r i =>
    refine eventually_lists_succ.2 (i.mono fun E i => h.mono fun y h => ?_)
    grw [meet_cons, excess_inf_le₂, h, i]; push_cast; linarith

theorem perm_meet (g) : perm g (meet N Y E) = meet (perm g N) (fun y => perm g (Y y)) E := by induction E <;> simp [*]

end SteinbergRankThree.Hodge.Form
