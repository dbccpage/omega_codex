import Gln.Reciprocity.FontaineMazur.Zeros.Koszul.Excess
import Gln.Reciprocity.FontaineMazur.Zeros.PowersOfCurve.RiemannRoch
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.TestFunctions

noncomputable section

open MetricLattice Finset

namespace FontaineMazurTheory.Zeros.Koszul

open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {G : Ground Λ} {Q : Form K} {ι : Type} [DecidableEq ι]
  {A B e : ℝ} {s J : Finset ι} {j : ι} {P D D' : ι → Pt K → ℝ} {Ψ : Pt K → ℝ} {L L' T : Finset (ι × Bool)} {a : ι × Bool}
  {w : ℤ → ℝ} {m : ℤ}

theorem test_add_single (hP : ∀ l, IsTestDivisor (P l)) (hΨ : IsTestDivisor Ψ) (j l : ι) :
    IsTestDivisor ((P + Pi.single j Ψ : ι → Pt K → ℝ) l) := by
  by_cases h : l = j <;> simp [h, hP, (hP _).add hΨ]

theorem deg_add_single (hP : ∀ l, IsTestDivisor (P l)) (hΨ : IsTestDivisor Ψ) (j l : ι) :
    deg ((P + Pi.single j Ψ : ι → Pt K → ℝ) l) = deg (P l) + if l = j then deg Ψ else 0 := by
  by_cases h : l = j <;> simp [h, (hP _).deg_add hΨ]

variable [Fintype ι]

theorem Coords.leads {κ : Type} [Fintype κ] [DecidableEq κ] {o : ι} (c : Coords κ G o) {F : Flag K G j} {x : Pt K}
    {V Y : κ → G.Sub} {t : Finset κ} {N} (ne : j ≠ o) (h : Off o V) (le : N ≤ supp t) (leads : ∀ σ ∈ t, F.Leads x (V σ) (Y σ)) :
    F.Leads x (c.total V ⊓ c.sub N) (c.total Y ⊓ c.sub N) := by
  rw [← c.total_congr le fun _ h => piecewise_eq_of_mem t V ⊤ h, ← c.total_congr le fun _ h => piecewise_eq_of_mem t Y ⊤ h]
  refine (Flag.leads_finsetInf fun σ _ => ?_).inf (Flag.leads_self ((c.on_sub N).mono (by simpa)) (c.degGE N).1)
  by_cases mem : σ ∈ t
  · simpa [mem] using (leads σ mem).sup ne (h.1 σ) (c.on_sub _) (c.degGE _).1
  · simpa [mem] using Flag.leads_self (F := F) (x := x) Ground.on_top .top

variable (G Q ι) in
structure Setting extends Curves G Q ι where
  E : ι → ι → Pt K → ℝ
  β : ℝ
  edges : Edges Q β E
  χ : Euler Q E
  spare : ι
  coords : Coords (Finset (ι × Bool)) G spare
  div : ι × Bool → Pt K → ℝ
  half : ι → ℝ
  test : ∀ a, IsTestDivisor (div a)
  deg_div : ∀ a, deg (div a) = half a.1
  apart : ∀ j, div (j, true) ⊓ div (j, false) = 0

namespace Setting

variable (S : Setting G Q ι)

def shift (P : ι → Pt K → ℝ) (T : Finset (ι × Bool)) : ι → Pt K → ℝ := P + ∑ a ∈ T, Pi.single a.1 (S.div a)

@[simp] theorem shift_empty : S.shift P ∅ = P := by simp [shift]

theorem shift_add (P D : ι → Pt K → ℝ) (T) : S.shift (P + D) T = S.shift P T + D := add_right_comm ..

theorem shift_insert (h : a ∉ T) : S.shift P (insert a T) = S.shift P T + Pi.single a.1 (S.div a) := by
  rw [shift, shift, sum_insert h]; abel

theorem shift_of_free (free : ∀ a ∈ L, a.1 ≠ j) (h : T ∈ faces L) : S.shift P T j = P j := by
  rw [shift, Pi.add_apply, Finset.sum_apply, sum_eq_zero fun a mem => Pi.single_eq_of_ne' (free a ((mem_faces.1 h).1 mem)) _,
    add_zero]

theorem test_shift (hP : ∀ l, IsTestDivisor (P l)) (T) : ∀ l, IsTestDivisor (S.shift P T l) := by
  induction T using Finset.induction with
  | empty => simpa
  | insert a T out ih => rw [S.shift_insert out]; exact test_add_single ih (S.test a) _

theorem half_nonneg (j : ι) : 0 ≤ S.half j := S.deg_div (j, true) ▸ deg_nonneg (S.test _).nonneg

def both (j : ι) : Pt K → ℝ := S.div (j, true) + S.div (j, false)

theorem test_both (j : ι) : IsTestDivisor (S.both j) := (S.test _).add (S.test _)

theorem deg_both (j : ι) : deg (S.both j) = 2 * S.half j := by rw [both, (S.test _).deg_add (S.test _), deg_div, deg_div, two_mul]

def rank (s : Finset ι) (P : ι → Pt K → ℝ) : ℝ := S.χ.rank s fun l => 1 - deg (P l)

theorem rank_add (hj : j ∈ s) (hP : ∀ l, IsTestDivisor (P l)) (hΨ : IsTestDivisor Ψ) :
    S.rank s (P + Pi.single j Ψ) = S.rank s P - deg Ψ * S.χ.rank (s.erase j) fun l => 1 - deg (P l) - deg (S.E j l) := by
  rw [rank, rank, ← S.χ.rank_sub_single hj]
  simp only [deg_add_single hP hΨ, Pi.sub_def, Pi.single_apply, sub_sub]

theorem rank_both (hj : j ∈ s) (hP : ∀ l, IsTestDivisor (P l)) (letters : ∀ b, (j, b) ∈ L) (hT : T ∈ faces (away L j)) :
    S.rank s (S.shift P (insert (j, true) T)) + S.rank s (S.shift P (insert (j, false) T)) =
      S.rank s (S.shift P T) + S.rank s (S.shift (P + Pi.single j (S.both j)) T) := by
  simp only [S.shift_insert (insert_mem_faces (letters _) hT).2, shift_add, S.rank_add hj (S.test_shift hP T) (S.test _),
    S.rank_add hj (S.test_shift hP T) (S.test_both _), deg_both, deg_div]
  ring

structure Fit (A B : ℝ) (L : Finset (ι × Bool)) (s : Finset ι) (P D : ι → Pt K → ℝ) : Prop where
  spare : S.spare ∉ s
  ample : ∀ T ∈ faces L, Ample Q S.β A B s (S.shift P T) D

def terms (s : Finset ι) (P D D' : ι → Pt K → ℝ) (T : Finset (ι × Bool)) : G.Sub :=
  S.space S.E s (S.shift P T) (if (S.spare, true) ∈ T then D' else D)

theorem terms_self : S.terms s P D D T = S.space S.E s (S.shift P T) D := by rw [terms, ite_self]

def excess (w : ℤ → ℝ) (e : ℝ) (m : ℤ) (L : Finset (ι × Bool)) (s : Finset ι) (P D D' : ι → Pt K → ℝ) : ℝ :=
  S.coords.excess w e m L (S.terms s P D D')

theorem neutral_terms (T) : (S.terms s P 0 0 T).DegGE 0 := S.terms_self ▸ S.degGE_space

theorem off_terms (spare : S.spare ∉ s) (hD : ∀ j ∈ s, IsSlight (D j)) (hD' : ∀ j ∈ s, IsSlight (D' j)) (P) :
    Off S.spare (S.terms s P D D') := by
  have fin : ∀ {f : ι → G.Sub}, (∀ j ∈ s, (f j).FinDeg) → (s.inf f).FinDeg := inf_induction .top fun _ a _ b => a.inf b
  exact ⟨fun T => S.on_space.mono (by simpa), fun T => (fin fun _ _ => fin fun _ _ => (S.degGE_link ..).1).inf
    (fin fun j hj => (S.degGE_zero_copy ..).1.inf (S.finDeg_far j (by split_ifs <;> simp [hD, hD', hj])))⟩

theorem excess_letter (h : Off S.spare (S.terms s P D D')) (ha : a ∈ L) (ne : a.1 ≠ S.spare) : S.excess w e m L s P D D' ≤
    S.excess w e m (L.erase a) s P D D' + S.excess w e (m - 1) (away L a.1) s (P + Pi.single a.1 (S.div a)) D D' := by
  refine (S.coords.excess_le_add h ha).trans (add_le_add le_rfl (S.coords.excess_congr fun T mem => ?_).le)
  simp [terms, S.shift_insert (insert_mem_faces ha mem).2, shift_add, Prod.ext_iff, ne.symm]

theorem excess_vertex (h : Off S.spare (S.terms s P D D')) (hj : ∀ b, (j, b) ∈ L) (ne : j ≠ S.spare) (eq : away L j = L')
    (top : S.excess w e m L' s P D D' ≤ 0) (side : ∀ b, S.excess w e (m - 1) L' s (P + Pi.single j (S.div (j, b))) D D' ≤ 0) :
    S.excess w e m L s P D D' ≤ 0 := by
  subst eq
  refine (S.excess_letter h (hj true) ne).trans (add_nonpos ((S.excess_letter (a := (j, false)) h (by simp [hj]) ne).trans ?_) (side _))
  rw [erase_both, away_erase]
  exact add_nonpos top (side _)

theorem terms_cone (spare : S.spare ∉ s) (free : ∀ a ∈ L, a.1 ≠ S.spare) (hT : T ∈ faces L) :
    S.terms s P D D' T = S.terms s P D D T ∧ S.terms s P D D' (insert (S.spare, true) T) = S.terms s P D' D' T := by
  have out : (S.spare, true) ∉ T := fun h => free _ ((mem_faces.1 hT).1 h) rfl
  exact ⟨by simp [terms, out], S.space_congr fun l hl => by simp [S.shift_insert out, ne_of_mem_of_not_mem hl spare]⟩

theorem fit_of_deg_add_lt_one (spare : S.spare ∉ s) (hP : ∀ l, IsTestDivisor (P l))
    (lt : ∀ l ∈ s, deg (P l) + (if l ∈ J then S.half l else 0) + #s * S.β < 1) : S.Fit 0 0 (J ×ˢ univ) s P 0 := by
  refine ⟨spare, fun T hT => ⟨S.test_shift hP T, fun _ => .zero le_rfl le_rfl, fun l hl => lt_of_le_of_lt ?_ (lt l hl)⟩⟩
  rw [add_zero, add_le_add_iff_right]
  by_cases! has : ∃ a ∈ T, a.1 = l
  · obtain ⟨a, ha, rfl⟩ := has
    have mem := (mem_faces.1 hT).1 ha
    have rest : T.erase a ∈ faces (away (J ×ˢ univ) a.1) := by
      rw [← member_faces mem, mem_memberSubfamily, insert_erase ha]; exact ⟨hT, by simp⟩
    rw [← insert_erase ha, S.shift_insert (by simp), deg_add_single (S.test_shift hP _) (S.test a),
      S.shift_of_free (fun _ h => (mem_away.1 h).2) rest, deg_div, if_pos rfl, if_pos (mem_product.1 mem).1]
  · rw [S.shift_of_free has (mem_faces.2 ⟨subset_rfl, (mem_faces.1 hT).2⟩)]
    split_ifs <;> simp [S.half_nonneg]

variable {S}

namespace Fit

variable (h : S.Fit A B L s P D)
include h

theorem top : Ample Q S.β A B s P D := by simpa using h.ample ∅ empty_mem_faces

theorem ne (hj : j ∈ s) : j ≠ S.spare := ne_of_mem_of_not_mem hj h.spare

theorem slight (j) (hj : j ∈ s) : IsSlight (D j) := h.top.isSlight_base S.edges hj

theorem off (P') : Off S.spare (S.terms s P' D D) := S.off_terms h.spare h.slight h.slight _

theorem mono (le : L' ⊆ L) : S.Fit A B L' s P D := ⟨h.spare, fun T mem => h.ample T (faces_mono le mem)⟩

theorem link (ha : a ∈ L) : S.Fit A B (away L a.1) s (P + Pi.single a.1 (S.div a)) D := ⟨h.spare, fun T mem => by
  rw [shift_add, ← S.shift_insert (insert_mem_faces ha mem).2]; exact h.ample _ (insert_mem_faces ha mem).1⟩

theorem change (hD : ∀ l, Bounded Q A B (D' l)) : S.Fit A B L s P D' :=
  ⟨h.spare, fun T mem => ⟨(h.ample T mem).1, hD, (h.ample T mem).3⟩⟩

theorem old : S.Fit 0 0 L s P 0 := ⟨h.spare, fun T mem => (h.ample T mem).old⟩

theorem fibre (hj : j ∈ s) (x : Pt K) : S.Fit (A + S.β) (B + x.freq * S.β) L (s.erase j) P fun l => D l + left x (S.E j l) :=
  ⟨mt mem_of_mem_erase h.spare, fun T mem => (h.ample T mem).fibre S.edges hj x⟩

theorem specialise : S.Fit 0 0 L s (P + D) 0 := ⟨h.spare, fun T mem => S.shift_add P D T ▸ (h.ample T mem).specialise⟩

theorem sections_eq (he : #s * B < e) (T) (mem : T ∈ faces L) :
    sections ⊥ (S.terms s P D D T) e = S.χ.chi s (S.shift P T) D e :=
  S.terms_self ▸ S.sections_space S.edges S.χ (h.ample T mem) he

theorem sections_terms_eq_mul_rank (he : 0 ≤ e) (T) (mem : T ∈ faces L) : sections ⊥ (S.terms s P 0 0 T) e = e * S.rank s (S.shift P T) := by
  rw [sections_eq_val (S.neutral_terms T) he, terms_self, S.val_space S.edges S.χ (h.ample T mem).old, rank]

theorem excess_iff (he : #s * B < e) : S.excess w e m L s P D D ≤ 0 ↔
    sections ⊥ (S.coords.total (S.terms s P D D) ⊓ S.coords.sub (cycles (faces L) m)) e ≤
      S.coords.unit * weighted w m L fun T => S.χ.chi s (S.shift P T) D e := by
  rw [excess, Coords.excess, weighted_congr (h.sections_eq he), sub_nonpos, Coords.count, div_le_iff₀' S.coords.unit_pos]

theorem excess_nonpos_iff_val_cycles_le (he : 0 < e) : S.excess w e m L s P 0 0 ≤ 0 ↔
    val (S.coords.total (S.terms s P 0 0) ⊓ S.coords.sub (cycles (faces L) m)) ≤
      S.coords.unit * weighted w m L fun T => S.rank s (S.shift P T) := by
  rw [excess, Coords.excess, weighted_congr (h.sections_terms_eq_mul_rank he.le), sub_nonpos, Coords.count, div_le_iff₀' S.coords.unit_pos,
    sections_eq_val (S.coords.neutral S.neutral_terms _) he.le, weighted_mul, mul_left_comm, mul_le_mul_iff_right₀ he]

theorem antitone (hD : ∀ l, Bounded Q A B (D' l)) (le : D ≤ D') : Antitone (S.terms s P D D') := by
  refine fun T T' sub => inf_le_inf_left _ (inf_mono_fun fun l hl => inf_le_inf ?_ ?_)
  · refine S.divisor_subspace_anti l (S.test_shift h.top.test _ _) (S.test_shift h.top.test _ _) ?_
    exact (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg sub fun a _ _ => Pi.single_nonneg.2 (S.test a).nonneg) :
      S.shift P T ≤ S.shift P T') l
  · split_ifs with h₁ h₂ h₂
    exacts [le_rfl, S.far_anti l (h.slight l hl).1 ((h.change hD).slight l hl) (le l), (h₁ (sub h₂)).elim, le_rfl]

theorem total_le (hj : j ∈ s) (free : ∀ a ∈ L, a.1 ≠ j) :
    S.coords.total (S.terms s P D D) ⊓ S.coords.sub (supp (cells (faces L) m)) ≤ S.old j (P j) ⊓ S.far j (D j) :=
  S.coords.total_le (h.off P) fun T mem => by
    rw [terms_self, ← S.shift_of_free (P := P) free (mem_cells.1 mem).1]; exact S.space_le hj

end Fit

end Setting

end FontaineMazurTheory.Zeros.Koszul
