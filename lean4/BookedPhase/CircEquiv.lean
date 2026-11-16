import BookedPhase.Equiv

/-!
# Target C, Round 16: certified equivalence of Clifford output states on |0^q⟩ (unnormalised)

Core Lean only. `ipPS_correct` (inner product of compiled path sums is one AQ amplitude),
`equivCirc_correct`. Scope (referees): compares output STATES on |0^q⟩, not maps; unnormalised;
exact global phase. Target D (Choi, ProjEquiv, Normalised) removes these limits.
-/

namespace BookedPhase.CircEquiv
open BookedPhase.Kernel BookedPhase.AQEval BookedPhase.Clifford BookedPhase.AffineBook BookedPhase.Equiv

def leftF (h : Nat) (f : Form) : Form := ⟨f.const, f.coef.take h⟩
def rightF (h : Nat) (f : Form) : Form := ⟨f.const, List.replicate h false ++ f.coef⟩

theorem dot_take_append : ∀ (c v1 v2 : List Bool), dot (c.take v1.length) (v1 ++ v2) = dot c v1
  | c, [], v2 => by cases c <;> simp [dot]
  | [], b :: bs, v2 => by simp [dot]
  | x :: cs, b :: bs, v2 => by
    simp only [List.length_cons, List.take_succ_cons, List.cons_append, dot]
    rw [dot_take_append cs bs v2]

theorem dot_replicate_append : ∀ (c v1 v2 : List Bool),
    dot (List.replicate v1.length false ++ c) (v1 ++ v2) = dot c v2
  | c, [], v2 => by simp
  | c, b :: bs, v2 => by
    simp only [List.length_cons, List.replicate_succ, List.cons_append, dot, Bool.false_and,
      Bool.false_xor]
    exact dot_replicate_append c bs v2

theorem fval_leftF (f : Form) (v1 v2 : List Bool) :
    fval (leftF v1.length f) (v1 ++ v2) = fval f v1 := by
  simp only [fval, leftF, dot_take_append]

theorem fval_rightF (f : Form) (v1 v2 : List Bool) :
    fval (rightF v1.length f) (v1 ++ v2) = fval f v2 := by
  simp only [fval, rightF, dot_replicate_append]

theorem linVal_map (g : Form → Form) (l : List (Nat × Form)) (y z : List Bool)
    (hg : ∀ f, fval (g f) y = fval f z) :
    linVal (l.map (fun t => (t.1, g t.2))) y = linVal l z := by
  induction l with
  | nil => rfl
  | cons t rest ih => simp only [List.map_cons, linVal_cons, hg, ih]

theorem quadVal_map (g : Form → Form) (l : List (Form × Form)) (y z : List Bool)
    (hg : ∀ f, fval (g f) y = fval f z) :
    quadVal (l.map (fun t => (g t.1, g t.2))) y = quadVal l z := by
  induction l with
  | nil => rfl
  | cons t rest ih => simp only [List.map_cons, quadVal_cons, hg, ih]

def matchRows : List Form → List Form → List Form
  | f :: fs, g :: gs => fxor f g :: matchRows fs gs
  | _, _ => []

theorem rowsOK_match : ∀ (W1 W2 : List Form) (y : List Bool) (h1 h2 : Nat) (v1 v2 : List Bool),
    W1.length = W2.length → v1.length = h1 →
    rowsOK (matchRows (W1.map (leftF h1)) (W2.map (rightF h1))) (v1 ++ v2) =
      weq W2 v2 (W1.map (fun f => fval f v1))
  | [], [], _, _, _, _, _, _, _ => rfl
  | f :: fs, g :: gs, y, h1, h2, v1, v2, hl, hv => by
    simp only [List.map_cons, matchRows, rowsOK, List.all_cons, weq] at *
    have ih := rowsOK_match fs gs y h1 h2 v1 v2 (by simpa using hl) hv
    simp only [rowsOK] at ih
    rw [ih, fval_fxor, ← hv, fval_leftF, fval_rightF]
    cases fval f v1 <;> cases fval g v2 <;> rfl
  | [], _ :: _, _, _, _, _, _, hl, _ => by simp only [List.length_nil, List.length_cons] at hl; omega
  | _ :: _, [], _, _, _, _, _, hl, _ => by simp only [List.length_nil, List.length_cons] at hl; omega

def ipPS (P1 P2 : PS) : AQ :=
  ⟨0, P2.lin.map (fun t => (t.1, rightF P1.h t.2)) ++
      P1.lin.map (fun t => (3 * t.1, leftF P1.h t.2)),
   P2.quad.map (fun t => (rightF P1.h t.1, rightF P1.h t.2)) ++
      P1.quad.map (fun t => (leftF P1.h t.1, leftF P1.h t.2)),
   matchRows (P1.wires.map (leftF P1.h)) (P2.wires.map (rightF P1.h))⟩

theorem linVal_map3 (g : Form → Form) (l : List (Nat × Form)) (y z : List Bool)
    (hg : ∀ f, fval (g f) y = fval f z) :
    linVal (l.map (fun t => (3 * t.1, g t.2))) y = 3 * linVal l z := by
  induction l with
  | nil => rfl
  | cons t rest ih => simp only [List.map_cons, linVal_cons, hg, ih]; rw [Nat.mul_assoc]; omega

theorem pval_ipPS (P1 P2 : PS) (v1 v2 : List Bool) (hv : v1.length = P1.h) :
    pval (ipPS P1 P2) (v1 ++ v2) % 4 = (psPhase P2 v2 + 3 * psPhase P1 v1) % 4 := by
  have hl : ∀ f, fval (leftF P1.h f) (v1 ++ v2) = fval f v1 := fun f => hv ▸ fval_leftF f v1 v2
  have hr : ∀ f, fval (rightF P1.h f) (v1 ++ v2) = fval f v2 := fun f => hv ▸ fval_rightF f v1 v2
  have he := Equiv.quadVal_even P1.quad v1
  simp only [pval, ipPS, psPhase, linVal_append, quadVal_append, linVal_map _ _ _ _ hr,
    linVal_map3 _ _ _ _ hl, quadVal_map _ _ _ _ hr, quadVal_map _ _ _ _ hl]
  omega

def inner (P1 P2 : PS) (q : Nat) : GI :=
  gsum (allVecs q) (fun x => gmul (gconj (psVal P1 x)) (psVal P2 x))

theorem gconj_gsum {α : Type} (l : List α) (f : α → GI) :
    gconj (gsum l f) = gsum l (fun a => gconj (f a)) := by
  induction l with
  | nil => simp [gsum, gconj, gzero]
  | cons a as ih => simp only [gsum, ← ih]; simp [gconj, gadd]; omega

theorem gmul_comm (a b : GI) : gmul a b = gmul b a := by
  simp only [gmul, Int.mul_comm]; apply Prod.ext <;> simp <;> omega

theorem gsum_smul_right {α : Type} (l : List α) (z : GI) (f : α → GI) :
    gsum l (fun a => gmul (f a) z) = gmul (gsum l f) z := by
  rw [gmul_comm, ← gsum_smul]; apply gsum_congr; intro a _; rw [gmul_comm]

theorem ipPS_correct (q : Nat) (P1 P2 : PS) (h1 : P1.wires.length = q) (h2 : P2.wires.length = q) :
    inner P1 P2 q = eval (P1.h + P2.h) (ipPS P1 P2) := by
  rw [eval_correct, aqAmp, gsum_allVecs_add]
  unfold inner psVal
  have step : ∀ x, gmul (gconj (gsum (allVecs P1.h) (psTerm P1 x))) (gsum (allVecs P2.h) (psTerm P2 x)) =
      gsum (allVecs P1.h) (fun v1 => gsum (allVecs P2.h) (fun v2 =>
        gmul (gconj (psTerm P1 x v1)) (psTerm P2 x v2))) := by
    intro x
    rw [gconj_gsum, ← gsum_smul_right]
    apply gsum_congr; intro v1 _
    rw [← gsum_smul]
  rw [gsum_congr _ _ _ (fun x _ => step x), gsum_comm]
  apply gsum_congr; intro v1 hv1
  rw [gsum_comm]
  apply gsum_congr; intro v2 _
  have hv := length_of_mem_allVecs _ v1 hv1
  have hx : gsum (allVecs q) (fun x => gmul (gconj (psTerm P1 x v1)) (psTerm P2 x v2)) =
      (if weq P2.wires v2 (P1.wires.map (fun f => fval f v1)) then
        ipow (psPhase P2 v2 + 3 * psPhase P1 v1) else gzero) := by
    have hd := gsum_delta P1.wires v1 (fun x => gmul (gconj (ipow (psPhase P1 v1))) (psTerm P2 x v2))
    rw [h1] at hd
    have e : gsum (allVecs q) (fun x => gmul (gconj (psTerm P1 x v1)) (psTerm P2 x v2)) =
        gsum (allVecs q) (fun s => if weq P1.wires v1 s = true then
          gmul (gconj (ipow (psPhase P1 v1))) (psTerm P2 s v2) else gzero) := by
      apply gsum_congr; intro x _
      unfold psTerm
      cases weq P1.wires v1 x
      · simp [gmul, gconj, gzero]
      · rfl
    rw [e, hd]
    unfold psTerm
    cases weq P2.wires v2 (P1.wires.map (fun f => fval f v1))
    · simp [gmul, gconj, gzero]
    · simp only [if_true]; rw [conj_ipow]
  rw [hx]
  unfold aterm
  have hr : rowsOK (ipPS P1 P2).rows (v1 ++ v2) = weq P2.wires v2 (P1.wires.map (fun f => fval f v1)) :=
    rowsOK_match P1.wires P2.wires v1 P1.h P2.h v1 v2 (by rw [h1, h2]) hv
  rw [hr, ipow_congr (pval_ipPS P1 P2 v1 v2 hv)]

theorem sq_nonneg_int (z : Int) : 0 ≤ z * z := by
  rcases Int.le_total 0 z with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    simpa [Int.neg_mul_neg] using this

theorem dist_identity (a b : GI) :
    dist2 a b = (gmul (gconj a) a).1 + (gmul (gconj b) b).1 - 2 * (gmul (gconj a) b).1 := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp only [dist2, gmul, gconj, Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg,
    Int.mul_comm b1 a1, Int.mul_comm b2 a2]
  omega

theorem dist_nonneg (a b : GI) : 0 ≤ dist2 a b :=
  Int.add_nonneg (sq_nonneg_int _) (sq_nonneg_int _)

theorem dist_zero (a b : GI) (h : dist2 a b = 0) : a = b := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp only [dist2] at h
  have n1 := sq_nonneg_int (a1 - b1)
  have n2 := sq_nonneg_int (a2 - b2)
  have z1 : (a1 - b1) * (a1 - b1) = 0 := by omega
  have z2 : (a2 - b2) * (a2 - b2) = 0 := by omega
  have e1 : a1 - b1 = 0 := by rcases Int.mul_eq_zero.mp z1 with h | h <;> exact h
  have e2 : a2 - b2 = 0 := by rcases Int.mul_eq_zero.mp z2 with h | h <;> exact h
  simp only [Prod.mk.injEq]; exact ⟨by omega, by omega⟩

def equivCirc (q : Nat) (C1 C2 : List Gate) : Bool :=
  let P1 := compile q C1
  let P2 := compile q C2
  2 * (eval (P1.h + P2.h) (ipPS P1 P2)).1 ==
    (eval (P1.h + P1.h) (ipPS P1 P1)).1 + (eval (P2.h + P2.h) (ipPS P2 P2)).1

theorem equivCirc_correct (q : Nat) (C1 C2 : List Gate) (hC1 : C1.all (gateOK q) = true)
    (hC2 : C2.all (gateOK q) = true) :
    equivCirc q C1 C2 = true ↔
      ∀ x, x ∈ allVecs q → run C1 (zeroState q) x = run C2 (zeroState q) x := by
  have l1 := compile_len q C1
  have l2 := compile_len q C2
  have r : ∀ x, x ∈ allVecs q → ∀ C, C.all (gateOK q) = true →
      run C (zeroState q) x = psVal (compile q C) x :=
    fun x hx C hC => run_eq_psVal q C hC x (length_of_mem_allVecs q x hx)
  simp only [equivCirc, beq_iff_eq]
  rw [← ipPS_correct q _ _ l1 l2, ← ipPS_correct q _ _ l1 l1, ← ipPS_correct q _ _ l2 l2]
  simp only [inner, gsum_fst]
  have hlin := isum_lin (allVecs q)
    (fun x => (gmul (gconj (psVal (compile q C1) x)) (psVal (compile q C1) x)).1)
    (fun x => (gmul (gconj (psVal (compile q C2) x)) (psVal (compile q C2) x)).1)
    (fun x => (gmul (gconj (psVal (compile q C1) x)) (psVal (compile q C2) x)).1)
    (fun x => dist2 (psVal (compile q C1) x) (psVal (compile q C2) x))
    (fun x => dist_identity _ _)
  constructor
  · intro h x hx
    rw [r x hx C1 hC1, r x hx C2 hC2]
    exact dist_zero _ _ (isum_nonneg_zero (allVecs q) _ (fun x _ => dist_nonneg _ _) (by omega) x hx)
  · intro h
    have h' : ∀ x, x ∈ allVecs q → psVal (compile q C1) x = psVal (compile q C2) x := by
      intro x hx; rw [← r x hx C1 hC1, ← r x hx C2 hC2]; exact h x hx
    have e1 := isum_congr (allVecs q)
      (fun x => (gmul (gconj (psVal (compile q C1) x)) (psVal (compile q C2) x)).1)
      (fun x => (gmul (gconj (psVal (compile q C1) x)) (psVal (compile q C1) x)).1)
      (fun x hx => by rw [h' x hx])
    have e2 := isum_congr (allVecs q)
      (fun x => (gmul (gconj (psVal (compile q C1) x)) (psVal (compile q C2) x)).1)
      (fun x => (gmul (gconj (psVal (compile q C2) x)) (psVal (compile q C2) x)).1)
      (fun x hx => by rw [h' x hx])
    omega

theorem swap_equiv : equivCirc 2 [.H 0, .CX 0 1, .CX 1 0, .CX 0 1] [.H 1] = true := by decide
theorem ss_vs_z : equivCirc 1 [.H 0, .S 0, .S 0, .H 0] [.H 0, .H 0] = false := by decide
theorem bell_equiv : equivCirc 2 [.H 0, .CX 0 1] [.H 1, .CX 1 0] = true := by decide

end BookedPhase.CircEquiv
