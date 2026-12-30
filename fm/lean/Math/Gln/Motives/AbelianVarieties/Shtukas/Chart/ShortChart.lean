import Gln.Motives.AbelianVarieties.Shtukas.Chart.ReadingPartitions

noncomputable section
namespace ShtukaTheory.Short
open QuotientAddGroup Function

theorem exists_extend {Ω κ : Type} [Finite Ω] [Nonempty Ω] {r : κ → Setoid Ω} (h : IsEquipartitionReading₂ (joint r .univ))
    (ind : ∀ a : κ → Ω, ∃ x, ∀ k, r k x (a k)) : ∃ c : Setoid Ω, IsChart fun k : Option κ => k.elim c r := by
  obtain ⟨inj, sur⟩ := isChart_iff.1 h.isChart
  refine ⟨complete (joint r .univ) 1, isChart_iff.2 ⟨fun x y e => inj x y ?_, fun a => ?_⟩⟩
  · exact Fin.forall_fin_two.2 ⟨fun k _ => e (some k), e none⟩
  · obtain ⟨x, hx⟩ := ind fun k => a (some k)
    obtain ⟨y, hy⟩ := sur ![x, a none]
    refine ⟨y, ?_⟩
    rintro (_ | k)
    · exact hy 1
    · exact (r k).trans (hy 0 k trivial) (hx k)

variable {X X' J : Type} [AddCommGroup X] [AddCommGroup X'] [Fintype J] (g : J → X →+ X')

def span (A : AddSubgroup X) : AddSubgroup X' :=
  (AddSubgroup.pi .univ fun _ : J => A).map (∑ j, (g j).comp (Pi.evalAddMonoidHom _ j))

variable {g} in
theorem mem_span {A : AddSubgroup X} {y : X'} : y ∈ span g A ↔ ∃ x : J → X, (∀ j, x j ∈ A) ∧ ∑ j, g j (x j) = y := by
  simp [span, AddSubgroup.mem_pi]

theorem span_mono : Monotone (span g) := fun _ _ h => AddSubgroup.map_mono fun _ k j m => h (k j m)

theorem apply_mem_span {A : AddSubgroup X} {x : X} (h : x ∈ A) (j : J) : g j x ∈ span g A := by
  classical
  refine mem_span.2 ⟨Pi.single j x, fun k => ?_, ?_⟩
  · by_cases e : k = j <;> simp [e, h]
  · rw [Finset.sum_eq_single j] <;> simp +contextual

def Free (A : AddSubgroup X) : Prop := ∀ x : J → X, ∑ j, g j (x j) = 0 → ∀ j, x j ∈ A

variable {g}

theorem Free.mono {A B : AddSubgroup X} (h : Free g A) (le : A ≤ B) : Free g B := fun x e j => le (h x e j)

theorem Free.mem_iff {A : AddSubgroup X} (h : Free g A) {x : J → X} : ∑ j, g j (x j) ∈ span g A ↔ ∀ j, x j ∈ A := by
  refine ⟨fun k j => ?_, fun k => mem_span.2 ⟨x, k, rfl⟩⟩
  obtain ⟨y, hy, e⟩ := mem_span.1 k
  simpa using add_mem (h (x - y) (by simp [e]) j) (hy j)

theorem Free.mem_sup_iff {A : AddSubgroup X} (h : Free g A) {x : J → X} {k : J} :
    ∑ j, g j (x j) ∈ (g k).range ⊔ span g A ↔ ∀ j ≠ k, x j ∈ A := by
  classical
  have key (u : X) : ∑ j, g j ((x - Pi.single k u : J → X) j) = ∑ j, g j (x j) - g k u := by
    simp only [Pi.sub_apply, map_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single (f := fun j => g j ((Pi.single k u : J → X) j)) k] <;> simp +contextual
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, y, hy, e⟩ j ne
    rw [eq_sub_of_add_eq' e, ← key] at hy
    simpa [ne] using h.mem_iff.1 hy j
  · refine fun m => ⟨_, ⟨x k, rfl⟩, _, ?_, add_sub_cancel _ _⟩
    rw [← key, h.mem_iff]
    intro j
    by_cases e : j = k <;> simp [e, m]

theorem exists_chart [Finite X] [Finite X'] {A : ℕ → AddSubgroup X} (anti : Antitone A) {m : ℕ} (free : Free g (A m)) :
    ∃ (ι : Type) (_ : Fintype ι) (q : ι → Setoid X'), IsChart q ∧ (∀ i ≤ m, ∃ s, leftRel (span g (A i)) = joint q s) ∧
      ∃ (s : Set ι) (u : J → Set ι), leftRel (span g (A m)) = joint q s ∧ (∀ j, u j ⊆ s) ∧
        (∀ j j' k, k ∈ u j → k ∈ u j' → j = j') ∧ ∀ j, leftRel ((g j).range ⊔ span g (A m)) = joint q (s \ u j) := by
  classical
  obtain ⟨ι, _, q, hq, has⟩ := exists_chart_of_chains anti.isChain_range (B := ∅) .empty
  choose σ hσ using fun i => has (A i) (.inl ⟨i, rfl⟩)
  have rel {i} (le : i ≤ m) (x y : X) : -x + y ∈ A i ↔ ∀ k : σ m, k.1 ∈ σ i → q k x y := by
    have := hq.leftRel_sup (hσ i) (hσ m)
    rw [sup_of_le_left (anti le)] at this
    rw [← leftRel_apply, this]
    exact ⟨fun h k a => h k ⟨a, k.2⟩, fun h k a => h ⟨k, a.2⟩ a.1⟩
  have ex (x : X') : ∃ p : J → X, ∑ j, g j (p j) = -(x : X' ⧸ span g ⊤).out + x :=
    (mem_span.1 (QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' (x : X' ⧸ span g ⊤)))).imp fun _ h => h.2
  choose π hπ using ex
  have diff {x y : X'} (h : -x + y ∈ span g ⊤) : ∑ j, g j (-π x j + π y j) = -x + y := by
    simp only [map_add, map_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, hπ, QuotientAddGroup.eq.2 h]
    abel
  let r (k : Option (J × σ m)) : Setoid X' := k.elim (leftRel (span g ⊤)) fun k => (q k.2).comap (π · k.1)
  have read (B : AddSubgroup X') (le : B ≤ span g ⊤) (s : Set (J × σ m))
      (h : ∀ x y : J → X, ∑ j, g j (-x j + y j) ∈ B ↔ ∀ k ∈ s, q k.2 (x k.1) (y k.1)) (x y : X') :
      -x + y ∈ B ↔ r none x y ∧ ∀ k ∈ s, r (some k) x y := by
    constructor
    · exact fun e => ⟨leftRel_apply.2 (le e), (h _ _).1 (by rwa [diff (le e)])⟩
    · exact fun ⟨e, k⟩ => diff (leftRel_apply.1 e) ▸ (h _ _).2 k
  have readD {i} (le : i ≤ m) := read (span g (A i)) (span_mono g le_top) {k | k.2.1 ∈ σ i} fun x y => by
    simp only [(free.mono (anti le)).mem_iff, rel le, Prod.forall]; rfl
  have readB (j : J) := read ((g j).range ⊔ span g (A m))
      (sup_le (by rintro _ ⟨x, rfl⟩; exact apply_mem_span g (AddSubgroup.mem_top x) j) (span_mono g le_top)) {k | k.1 ≠ j} fun x y => by
    simp only [free.mem_sup_iff, rel le_rfl, Prod.forall]
    exact ⟨fun h a b ne => h a ne b b.2, fun h a ne b _ => h a b ne⟩
  have all : joint r .univ = leftRel (span g (A m)) := by
    ext x y
    rw [leftRel_apply, readD le_rfl]
    simp [Option.forall]
  obtain ⟨c, hc⟩ := exists_extend (r := r) (all ▸ isReading_leftRel _) fun a => by
    have (j : J) := (isChart_iff.1 hq).2 fun k => if h : k ∈ σ m then π (a (some (j, ⟨k, h⟩))) j else 0
    choose p hp using this
    set x := (a none : X' ⧸ span g ⊤).out + ∑ j, g j (p j) with hx
    have e : (x : X' ⧸ span g ⊤) = a none := by
      rw [hx, QuotientAddGroup.mk_add_of_mem _ (mem_span.2 ⟨p, fun _ => AddSubgroup.mem_top _, rfl⟩), QuotientAddGroup.out_eq']
    refine ⟨x, ?_⟩
    rintro (_ | ⟨j, k⟩)
    · exact leftRel_apply.2 (QuotientAddGroup.eq.1 e)
    · have h := free (fun j => -π x j + p j) (by
        simp only [map_add, map_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, hπ, e]
        rw [hx]; abel) j
      have h' := hp j k
      rw [dite_eq_left k.2] at h'
      exact (q k).trans ((rel le_rfl _ _).1 h k k.2) h'
  refine ⟨_, inferInstance, _, hc, fun i le => ⟨{k | k.elim False fun k => k.elim True fun k => k.2.1 ∈ σ i}, ?_⟩,
    {k | k ≠ none}, fun j => {k | ∃ a, k = some (some (j, a))}, ?_, ?_, ?_, fun j => ?_⟩
  · ext x y
    rw [leftRel_apply, readD le]
    simp [Option.forall]
    rfl
  · rw [← all]; ext x y; simp [Option.forall]; rfl
  · rintro j _ ⟨a, rfl⟩; simp
  · rintro j j' _ ⟨a, rfl⟩ ⟨b, e⟩; cases e; rfl
  · ext x y
    rw [leftRel_apply, readB j]
    refine ⟨fun h => ?_, fun h => ⟨h (some none) (by simp), fun k ne => h (some (some k)) ⟨by simp, ?_⟩⟩⟩
    · rintro (_ | _ | ⟨i, k⟩) ⟨a, b⟩
      exacts [(a rfl).elim, h.1, h.2 _ fun e => b ⟨k, by rw [← e]⟩]
    · rintro ⟨a, e⟩; cases e; exact ne rfl

def Near (g : J → X →+ X') (A : ℕ → AddSubgroup X) (f : X →+ X') (j : J) : Prop :=
  ∀ i, ∀ x ∈ A i, f x - g j x ∈ span g (A (i + 1))

theorem near_self (A : ℕ → AddSubgroup X) (j : J) : Near g A (g j) j := fun _ _ _ => by simp

variable {A : ℕ → AddSubgroup X} {f : X →+ X'} {j : J} {m : ℕ}

theorem Near.mem (h : Near g A f j) (anti : Antitone A) {i : ℕ} {x : X} (hx : x ∈ A i) : f x ∈ span g (A i) := by
  simpa using add_mem (span_mono g (anti i.le_succ) (h i x hx)) (apply_mem_span g hx j)

theorem Near.mem_of_mem (h : Near g A f j) (anti : Antitone A) (top : A 0 = ⊤) (free : Free g (A m)) {i : ℕ} (le : i ≤ m)
    {x : X} (hx : f x ∈ span g (A i)) : x ∈ A i := by
  classical
  induction i with
  | zero => simp [top]
  | succ i ih =>
    have a := sub_mem hx (h i x (ih (by omega) (span_mono g (anti i.le_succ) hx)))
    have b : ∑ k, g k ((Pi.single j x : J → X) k) = g j x := by rw [Finset.sum_eq_single j] <;> simp +contextual
    rw [sub_sub_cancel, ← b, (free.mono (anti le)).mem_iff] at a
    simpa using a j

theorem Near.graded (h : Near g A f j) (anti : Antitone A) (top : A 0 = ⊤) (free : Free g (A m)) {i : ℕ} (lt : i < m) :
    span g (A (i + 1)) ⊔ span g (A i) ⊓ (f.range ⊔ span g (A m)) = span g (A (i + 1)) ⊔ (A i).map (g j) := by
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
  · rintro y ⟨a, b⟩
    obtain ⟨_, ⟨x, rfl⟩, d, hd, rfl⟩ := AddSubgroup.mem_sup.1 b
    have hx : x ∈ A i := h.mem_of_mem anti top free lt.le (by simpa using (span g (A i)).sub_mem a (span_mono g (anti lt.le) hd))
    exact AddSubgroup.mem_sup.2 ⟨_, add_mem (h i x hx) (span_mono g (anti lt) hd), _, ⟨x, hx, rfl⟩, by abel⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact AddSubgroup.mem_sup.2 ⟨_, neg_mem (h i x hx), f x, ⟨h.mem anti hx, AddSubgroup.mem_sup_left ⟨x, rfl⟩⟩, by abel⟩

end ShtukaTheory.Short
