import BookedPhase.Choi

/-!
# Target D, Rounds 19–20: map equivalence up to a scalar

Core Lean only. `cs_equality` (Cauchy–Schwarz equality case over Z[i]), `projEquiv_correct`
(three evaluator runs decide a⟨y|C1|x⟩ = b⟨y|C2|x⟩ for nonzero a, b, all x, y).
-/

namespace BookedPhase.ProjEquiv
open BookedPhase.Kernel BookedPhase.AQEval BookedPhase.Clifford BookedPhase.AffineBook BookedPhase.Equiv BookedPhase.CircEquiv BookedPhase.Choi

def gscale (N : Int) (a : GI) : GI := (N * a.1, N * a.2)
def gn (a : GI) : Int := a.1 * a.1 + a.2 * a.2

theorem gn_eq (a : GI) : (gmul (gconj a) a).1 = gn a := by
  simp only [gmul, gconj, gn, Int.neg_mul]; omega

theorem gn_nonneg (a : GI) : 0 ≤ gn a := Int.add_nonneg (sq_nonneg_int _) (sq_nonneg_int _)

theorem gn_zero (a : GI) (h : gn a = 0) : a = gzero := by
  have := dist_zero a gzero (by simpa [dist2, gzero, gn] using h)
  exact this

theorem gn_mul (a b : GI) : gn (gmul a b) = gn a * gn b := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp only [gn, gmul]
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm]
  omega

theorem gn_pos (a : GI) (h : a ≠ gzero) : 0 < gn a := by
  have := gn_nonneg a
  rcases Int.lt_or_eq_of_le this with h' | h'
  · exact h'
  · exact absurd (gn_zero a h'.symm) h

theorem gmul_ne_zero (a b : GI) (ha : a ≠ gzero) (hb : b ≠ gzero) : gmul a b ≠ gzero := by
  intro h
  have h1 := gn_pos a ha
  have h2 := gn_pos b hb
  have : gn (gmul a b) = 0 := by rw [h]; rfl
  rw [gn_mul] at this
  have := Int.mul_pos h1 h2
  omega

theorem gmul_assoc (a b c : GI) : gmul (gmul a b) c = gmul a (gmul b c) := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨c1, c2⟩ := c
  simp only [gmul, Prod.mk.injEq]
  constructor <;>
  · simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm,
      Int.mul_left_comm]
    omega

theorem point_cs (N : Int) (c f g : GI) :
    dist2 (gscale N g) (gmul c f) =
      N * N * gn g + gn c * gn f -
        (N * (gmul (gconj c) (gmul (gconj f) g)).1 + N * (gmul (gconj c) (gmul (gconj f) g)).1) := by
  obtain ⟨c1, c2⟩ := c; obtain ⟨f1, f2⟩ := f; obtain ⟨g1, g2⟩ := g
  simp only [dist2, gscale, gmul, gconj, gn, Int.neg_mul, Int.mul_neg, Int.sub_neg]
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm, Int.neg_mul, Int.mul_neg]
  omega

def nrm {α : Type} (L : List α) (f : α → GI) : Int := isum L (fun z => gn (f z))
def ip {α : Type} (L : List α) (f g : α → GI) : GI := gsum L (fun z => gmul (gconj (f z)) (g z))

theorem isum_smul {α : Type} (L : List α) (k : Int) (F : α → Int) :
    isum L (fun z => k * F z) = k * isum L F := by
  induction L with
  | nil => simp [isum]
  | cons a as ih => simp only [isum, ih, Int.mul_add]

theorem isum_comb {α : Type} (L : List α) (k1 k2 k3 : Int) (A B C : α → Int) :
    isum L (fun z => k1 * A z + k2 * B z - (k3 * C z + k3 * C z)) =
      k1 * isum L A + k2 * isum L B - (k3 * isum L C + k3 * isum L C) := by
  induction L with
  | nil => simp [isum]
  | cons a as ih => simp only [isum, ih, Int.mul_add]; omega

theorem isum_re_smul {α : Type} (L : List α) (w : GI) (h : α → GI) :
    isum L (fun z => (gmul w (h z)).1) = (gmul w (gsum L h)).1 := by
  rw [← gsum_fst, gsum_smul]

theorem isum_nonneg {α : Type} (L : List α) (F : α → Int) (h : ∀ z, z ∈ L → 0 ≤ F z) :
    0 ≤ isum L F := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons a as ih =>
    simp only [isum]
    have := h a List.mem_cons_self
    have := ih (fun z hz => h z (List.mem_cons_of_mem a hz))
    omega

theorem isum_ge {α : Type} (L : List α) (F : α → Int) (h : ∀ z, z ∈ L → 0 ≤ F z) (z0 : α)
    (hz : z0 ∈ L) : F z0 ≤ isum L F := by
  induction L with
  | nil => cases hz
  | cons a as ih =>
    simp only [isum]
    have ha := h a List.mem_cons_self
    have hr := isum_nonneg as F (fun z hz => h z (List.mem_cons_of_mem a hz))
    rcases List.mem_cons.mp hz with e | e
    · subst e; omega
    · have := ih (fun z hz => h z (List.mem_cons_of_mem a hz)) e; omega

theorem gswap (x y w : GI) : gmul x (gmul y w) = gmul y (gmul x w) := by
  rw [← gmul_assoc, gmul_comm x y, gmul_assoc]

theorem gsum_snd {α : Type} (l : List α) (F : α → GI) : (gsum l F).2 = isum l (fun a => (F a).2) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [gsum, isum, gadd, ih]

theorem conj_self_im (w : GI) : (gmul (gconj w) w).2 = 0 := by
  obtain ⟨w1, w2⟩ := w
  simp only [gmul, gconj, Int.neg_mul]
  rw [Int.mul_comm w2 w1]; omega

theorem isum_zero {α : Type} (l : List α) : isum l (fun _ => (0 : Int)) = 0 := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [isum, ih]

theorem cs_forward {α : Type} (L : List α) (f g : α → GI) (hN : 0 < nrm L f)
    (hcs : gn (ip L f g) = nrm L f * nrm L g) :
    ∀ z, z ∈ L → gscale (nrm L f) (g z) = gmul (ip L f g) (f z) := by
  have hsum : isum L (fun z => dist2 (gscale (nrm L f) (g z)) (gmul (ip L f g) (f z))) =
      nrm L f * nrm L f * nrm L g + gn (ip L f g) * nrm L f -
        (nrm L f * gn (ip L f g) + nrm L f * gn (ip L f g)) := by
    rw [isum_congr _ _ _ (fun z _ => point_cs _ _ _ _), isum_comb, isum_re_smul]
    have : gsum L (fun z => gmul (gconj (f z)) (g z)) = ip L f g := rfl
    rw [this, gn_eq]
    rfl
  rw [hcs] at hsum
  have hz : isum L (fun z => dist2 (gscale (nrm L f) (g z)) (gmul (ip L f g) (f z))) = 0 := by
    rw [hsum]
    generalize nrm L f = N at *
    generalize nrm L g = M at *
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm,
      Int.mul_left_comm]
    omega
  intro z hzL
  exact dist_zero _ _ (isum_nonneg_zero L _ (fun z _ => dist_nonneg _ _) hz z hzL)

theorem cs_backward {α : Type} (L : List α) (f g : α → GI) (a b : GI) (ha : a ≠ gzero)
    (hb : b ≠ gzero) (h : ∀ z, z ∈ L → gmul a (f z) = gmul b (g z)) :
    gn (ip L f g) = nrm L f * nrm L g := by
  have e1 : gmul b (ip L f g) = gmul a (gsum L (fun z => gmul (gconj (f z)) (f z))) := by
    unfold ip
    rw [← gsum_smul, ← gsum_smul]
    apply gsum_congr; intro z hz
    rw [gswap b (gconj (f z)) (g z), ← h z hz, gswap (gconj (f z)) a (f z)]
  have e2 : gn b * nrm L g = gn a * nrm L f := by
    unfold nrm
    rw [← isum_smul, ← isum_smul]
    apply isum_congr; intro z hz
    rw [← gn_mul, ← gn_mul, h z hz]
  have hf : gsum L (fun z => gmul (gconj (f z)) (f z)) = ((nrm L f), 0) := by
    apply Prod.ext
    · rw [gsum_fst]; unfold nrm; exact isum_congr _ _ _ (fun z _ => gn_eq _)
    · show (gsum L (fun z => gmul (gconj (f z)) (f z))).2 = 0
      rw [gsum_snd, isum_congr _ _ (fun _ => 0) (fun z _ => conj_self_im (f z)), isum_zero]
  rw [hf] at e1
  have e3 := congrArg gn e1
  rw [gn_mul, gn_mul] at e3
  have hgnf : gn ((nrm L f), (0 : Int)) = nrm L f * nrm L f := by simp [gn]
  rw [hgnf] at e3
  have hbpos := gn_pos b hb
  have : gn b * gn (ip L f g) = gn b * (nrm L f * nrm L g) := by
    rw [e3]
    generalize gn a = A at *; generalize gn b = B at *
    generalize nrm L f = N at *; generalize nrm L g = M at *
    have : B * (N * M) = (B * M) * N := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [this, e2]
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  exact Int.eq_of_mul_eq_mul_left (by omega) this

theorem gmul_real (N : Int) (w : GI) : gmul (N, 0) w = gscale N w := by
  simp [gmul, gscale]

/-- ROUND 19: Cauchy–Schwarz equality case over Gaussian integers (both vectors nonzero). -/
theorem cs_equality {α : Type} (L : List α) (f g : α → GI) (hN : 0 < nrm L f) (hM : 0 < nrm L g) :
    gn (ip L f g) = nrm L f * nrm L g ↔
      ∃ a b : GI, a ≠ gzero ∧ b ≠ gzero ∧ ∀ z, z ∈ L → gmul a (f z) = gmul b (g z) := by
  constructor
  · intro hcs
    have hfw := cs_forward L f g hN hcs
    refine ⟨ip L f g, (nrm L f, 0), ?_, ?_, ?_⟩
    · intro h0
      have : gn (ip L f g) = 0 := by rw [h0]; rfl
      rw [hcs] at this
      have := Int.mul_pos hN hM
      omega
    · intro h0
      have : (nrm L f, (0 : Int)).1 = gzero.1 := by rw [h0]
      simp [gzero] at this; omega
    · intro z hz
      rw [gmul_real, hfw z hz]
  · rintro ⟨a, b, ha, hb, h⟩
    exact cs_backward L f g a b ha hb h

theorem nrm_pos_iff {α : Type} (L : List α) (f : α → GI) :
    0 < nrm L f ↔ ∃ z, z ∈ L ∧ f z ≠ gzero := by
  constructor
  · intro h
    induction L with
    | nil => simp [nrm, isum] at h
    | cons a as ih =>
      simp only [nrm, isum] at h ih
      by_cases ha : f a = gzero
      · rw [ha] at h
        have : gn gzero = 0 := rfl
        rw [this, Int.zero_add] at h
        obtain ⟨z, hz, hne⟩ := ih h
        exact ⟨z, List.mem_cons_of_mem a hz, hne⟩
      · exact ⟨a, List.mem_cons_self, ha⟩
  · rintro ⟨z, hz, hne⟩
    have h1 := gn_pos _ hne
    have h2 := isum_ge L (fun z => gn (f z)) (fun z _ => gn_nonneg _) z hz
    unfold nrm; omega

def pairs (q : Nat) : List (List Bool × List Bool) :=
  (allVecs q).flatMap (fun x => (allVecs q).map (fun y => (x, y)))

theorem gsum_flat (l1 l2 : List (List Bool)) (F : List Bool × List Bool → GI) :
    gsum (l1.flatMap (fun x => l2.map (fun y => (x, y)))) F =
      gsum l1 (fun x => gsum l2 (fun y => F (x, y))) := by
  induction l1 with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, gsum_append, gsum_map, ih, gsum]

theorem gsum_pairs (q : Nat) (F : List Bool × List Bool → GI) :
    gsum (pairs q) F = gsum (allVecs q) (fun x => gsum (allVecs q) (fun y => F (x, y))) := by
  unfold pairs
  exact gsum_flat (allVecs q) (allVecs q) F

theorem mem_pairs (q : Nat) (p : List Bool × List Bool) :
    p ∈ pairs q ↔ p.1 ∈ allVecs q ∧ p.2 ∈ allVecs q := by
  obtain ⟨x, y⟩ := p
  simp [pairs, List.mem_flatMap, List.mem_map]

def entry (C : List Gate) (p : List Bool × List Bool) : GI := run C (basisState p.1) p.2

theorem ip_choi (q : Nat) (C1 C2 : List Gate) (h1 : C1.all (gateOK q) = true)
    (h2 : C2.all (gateOK q) = true) : ip (pairs q) (entry C1) (entry C2) = choiEval q C1 C2 := by
  rw [choiInner_correct q C1 C2 h1 h2, ip, gsum_pairs]; rfl

theorem nrm_choi (q : Nat) (C : List Gate) (h : C.all (gateOK q) = true) :
    nrm (pairs q) (entry C) = (choiEval q C C).1 := by
  rw [← ip_choi q C C h h, ip, gsum_fst]
  exact isum_congr _ _ _ (fun z _ => (gn_eq _).symm)

def projEquiv (q : Nat) (C1 C2 : List Gate) : Bool :=
  decide (0 < (choiEval q C1 C1).1) && decide (0 < (choiEval q C2 C2).1) &&
    (gn (choiEval q C1 C2) == (choiEval q C1 C1).1 * (choiEval q C2 C2).1)

/-- MAP EQUIVALENCE UP TO A SCALAR, certified. -/
theorem projEquiv_correct (q : Nat) (C1 C2 : List Gate) (h1 : C1.all (gateOK q) = true)
    (h2 : C2.all (gateOK q) = true) :
    projEquiv q C1 C2 = true ↔
      (∃ x y, x ∈ allVecs q ∧ y ∈ allVecs q ∧ run C1 (basisState x) y ≠ gzero) ∧
      ∃ a b : GI, a ≠ gzero ∧ b ≠ gzero ∧ ∀ x y, x ∈ allVecs q → y ∈ allVecs q →
        gmul a (run C1 (basisState x) y) = gmul b (run C2 (basisState x) y) := by
  simp only [projEquiv, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  rw [← nrm_choi q C1 h1, ← nrm_choi q C2 h2, ← ip_choi q C1 C2 h1 h2]
  have key : (∃ x y, x ∈ allVecs q ∧ y ∈ allVecs q ∧ run C1 (basisState x) y ≠ gzero) ↔
      0 < nrm (pairs q) (entry C1) := by
    rw [nrm_pos_iff]
    constructor
    · rintro ⟨x, y, hx, hy, hne⟩; exact ⟨(x, y), (mem_pairs q _).mpr ⟨hx, hy⟩, hne⟩
    · rintro ⟨⟨x, y⟩, hp, hne⟩; exact ⟨x, y, ((mem_pairs q _).mp hp).1, ((mem_pairs q _).mp hp).2, hne⟩
  have conv : (∃ a b : GI, a ≠ gzero ∧ b ≠ gzero ∧ ∀ x y, x ∈ allVecs q → y ∈ allVecs q →
        gmul a (run C1 (basisState x) y) = gmul b (run C2 (basisState x) y)) ↔
      ∃ a b : GI, a ≠ gzero ∧ b ≠ gzero ∧ ∀ p, p ∈ pairs q →
        gmul a (entry C1 p) = gmul b (entry C2 p) := by
    constructor
    · rintro ⟨a, b, ha, hb, h⟩
      exact ⟨a, b, ha, hb, fun ⟨x, y⟩ hp => h x y ((mem_pairs q _).mp hp).1 ((mem_pairs q _).mp hp).2⟩
    · rintro ⟨a, b, ha, hb, h⟩
      exact ⟨a, b, ha, hb, fun x y hx hy => h (x, y) ((mem_pairs q _).mpr ⟨hx, hy⟩)⟩
  rw [key, conv]
  constructor
  · rintro ⟨⟨hN1, hN2⟩, hcs⟩
    exact ⟨hN1, (cs_equality _ _ _ hN1 hN2).mp hcs⟩
  · rintro ⟨hN1, a, b, ha, hb, h⟩
    have hN2 : 0 < nrm (pairs q) (entry C2) := by
      obtain ⟨z, hz, hne⟩ := (nrm_pos_iff _ _).mp hN1
      apply (nrm_pos_iff _ _).mpr
      refine ⟨z, hz, fun hg => ?_⟩
      have h0 := h z hz
      rw [hg] at h0
      exact gmul_ne_zero a _ ha hne (by rw [h0]; simp [gmul, gzero])
    exact ⟨⟨hN1, hN2⟩, (cs_equality _ _ _ hN1 hN2).mpr ⟨a, b, ha, hb, h⟩⟩

theorem s_vs_id : projEquiv 1 [.S 0] [] = false := by decide
theorem s4_id : projEquiv 1 [.S 0, .S 0, .S 0, .S 0] [] = true := by decide
theorem hh_id : projEquiv 1 [.H 0, .H 0] [] = true := by decide
theorem sh3_id : projEquiv 1 [.H 0, .S 0, .H 0, .S 0, .H 0, .S 0] [] = true := by decide
theorem hsh_not_id : projEquiv 1 [.H 0, .S 0, .H 0] [] = false := by decide
theorem swap_not_id : projEquiv 2 [.CX 0 1, .CX 1 0, .CX 0 1] [] = false := by decide
theorem cx_flip : projEquiv 2 [.H 0, .H 1, .CX 0 1, .H 0, .H 1] [.CX 1 0] = true := by decide

end BookedPhase.ProjEquiv
