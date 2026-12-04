import WitnessedDifference.MixingClassification

namespace WitnessedDifference.SignMatrixClassification

open MixingClassification
set_option autoImplicit false

def total : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _+1, f => f 0 + total (fun i => f i.succ)

private theorem extSum {n} {f g : Fin n → Int} (h : ∀ i, f i = g i) : total f = total g :=
  congrArg total (funext h)

private theorem addSum {n} (f g : Fin n → Int) :
    total (fun i => f i + g i) = total f + total g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [total,ih]; omega

private theorem subSum {n} (f g : Fin n → Int) :
    total (fun i => f i - g i) = total f - total g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [total,ih]; omega

private theorem mulSum {n} (c : Int) (f : Fin n → Int) :
    total (fun i => c * f i) = c * total f := by
  induction n with
  | zero => simp [total]
  | succ m ih => simp only [total,ih,Int.mul_add]

private theorem constSum (n : Nat) (c : Int) : total (fun _ : Fin n => c) = (n:Int)*c := by
  induction n with
  | zero => simp [total]
  | succ m ih => simp only [total,ih,Int.natCast_succ,Int.add_mul,Int.one_mul]; omega

private theorem swapSum {m n} (f : Fin m → Fin n → Int) :
    total (fun i => total (f i)) = total (fun j => total (fun i => f i j)) := by
  induction m with
  | zero => simp [total,constSum]
  | succ m ih => simp only [total,ih,addSum]

private theorem atomSum {n} (j : Fin n) (a : Int) :
    total (fun i => if i=j then a else 0) = a := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [total,Fin.succ_ne_zero,constSum]
    · simpa [total,Ne.symm (Fin.succ_ne_zero k)] using ih k

private theorem nonnegSum {n} (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) : 0 ≤ total f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih => exact Int.add_nonneg (h 0) (ih _ (fun i => h i.succ))

private theorem leSum {n} (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) (j : Fin n) :
    f j ≤ total f := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · have := nonnegSum (fun i : Fin n => f i.succ) (fun i => h i.succ)
      simp only [total]; omega
    · have := ih _ (fun i => h i.succ) k
      have := h 0; simp only [total]; omega

abbrev Matrix (n : Nat) := Fin n → Fin n → Int
def mv {n} (t : Matrix n) (v : Fin n → Int) (i : Fin n) := total (fun j => t i j * v j)
def dot {n} (u v : Fin n → Int) := total (fun i => u i * v i)
def transpose {n} (t : Matrix n) : Matrix n := fun i j => t j i
def Orthogonal {n} (t : Matrix n) := ∀ j k, dot (transpose t j) (transpose t k) =
  if j=k then (n:Int) else 0

private theorem adjoint {n} (t : Matrix n) (u v : Fin n → Int) :
    dot (mv t u) v = dot u (mv (transpose t) v) := by
  unfold dot mv transpose
  calc
    _ = total (fun i => total (fun j => u j * (t i j * v i))) := by
      apply extSum; intro i
      rw [Int.mul_comm,← mulSum]; apply extSum; intro j; ac_rfl
    _ = _ := by rw [swapSum]; apply extSum; intro j; rw [mulSum]

theorem orthogonal_dot {n} {t : Matrix n} (orth : Orthogonal t) (u v : Fin n → Int) :
    dot (mv t u) (mv t v) = (n:Int) * dot u v := by
  rw [adjoint]
  unfold dot
  rw [← mulSum]
  apply extSum; intro j
  have inner : mv (transpose t) (mv t v) j = (n:Int) * v j := by
    unfold mv transpose
    calc
      _ = total (fun i => total (fun k => v k * (t i j * t i k))) := by
        apply extSum; intro i; rw [←mulSum]; apply extSum; intro k; ac_rfl
      _ = total (fun k => v k * dot (transpose t j) (transpose t k)) := by
        rw [swapSum]; apply extSum; intro k; rw [mulSum]; rfl
      _ = total (fun k => if k=j then (n:Int) * v j else 0) := by
        apply extSum; intro k; rw [orth]; by_cases h : k=j
        · subst k; simp [Int.mul_comm]
        · simp [h,Ne.symm h]
      _ = _ := atomSum _ _
  rw [inner]; ac_rfl

private theorem squareNonneg (a : Int) : 0 ≤ a*a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- The N-eigenspace of the transpose of a sign-orthogonal matrix is zero at N ≥ 2. -/
theorem odd_parts_vanish {n} (hn : 2 ≤ n) {t : Matrix n} (orth : Orthogonal t)
    (v : Fin n → Int) (ev : ∀ j, mv (transpose t) v j = (n:Int)*v j) : ∀ j, v j=0 := by
  have pairing : dot (mv t v) v = (n:Int)*dot v v := by
    rw [adjoint]; unfold dot; rw [←mulSum]; apply extSum
    intro j; rw [ev]; ac_rfl
  let w := mv t v
  have hnn := nonnegSum (fun j => (w j-(n:Int)*v j)*(w j-(n:Int)*v j))
    (fun j => squareNonneg _)
  have expand : total (fun j => (w j-(n:Int)*v j)*(w j-(n:Int)*v j)) =
      dot w w - (2*(n:Int))*dot w v + ((n:Int)*n)*dot v v := by
    unfold dot; rw [←mulSum,←mulSum,←subSum,←addSum]
    apply extSum; intro j
    simp only [Int.sub_eq_add_neg,Int.add_mul,Int.mul_add,Int.neg_mul,Int.mul_neg,Int.neg_neg,Int.neg_add,two_mul_add] <;> ac_nf <;> omega
  rw [expand,show dot w w = _ from orthogonal_dot orth v v,
    show dot w v = _ from pairing] at hnn
  have norm := nonnegSum (fun j => v j*v j) (fun j => squareNonneg _)
  change 0 ≤ dot v v at norm
  have norm0 : dot v v = 0 := by
    have hn' : (2:Int) ≤ (n:Int) := by omega
    have coeff := Int.mul_pos (show (0:Int)<n by omega) (show (0:Int)<(n:Int)-1 by omega)
    by_cases h0 : dot v v = 0
    · exact h0
    · have := Int.mul_pos coeff (show 0 < dot v v by omega)
      simp only [Int.sub_eq_add_neg,Int.add_mul,Int.mul_add,Int.neg_mul,Int.mul_neg,Int.neg_add,Int.mul_one,two_mul_add] at hnn this
      ac_nf at hnn this; omega
  intro j
  have hj := leSum (fun i => v i*v i) (fun i => squareNonneg _) j
  change v j*v j ≤ dot v v at hj
  rw [norm0] at hj
  rcases Int.mul_eq_zero.mp (Int.le_antisymm hj (squareNonneg _)) with h | h <;> exact h


abbrev State (n : Nat) := Fin n → P
def transform {n} (t : Matrix n) (x : State n) (i : Fin n) : P :=
  (mv t (fun j => (x j).1) i, mv t (fun j => (x j).2) i)
def KeepsWeight {n} (t : Matrix n) (u : Fin n → P → Int) (p q : Int) :=
  ∀ x, q*total (fun i => u i (transform t x i)) = p*total (fun i => u i (x i))
def Signs {n} (t : Matrix n) := ∀ i j, t i j=1 ∨ t i j= -1
def scaled (a : Int) (z : P) : P := (a*z.1,a*z.2)
def spike {n} (j : Fin n) (z : P) : State n := fun i => if i=j then z else (0,0)
def plus {n} (x y : State n) : State n := fun i => padd (x i) (y i)

private theorem mvSpike {n} (t : Matrix n) (j i : Fin n) (z : Int) :
    mv t (fun k => if k=j then z else 0) i = t i j*z := by
  unfold mv
  refine (extSum (g := fun k => if k=j then t i j*z else 0) ?_).trans (atomSum j _)
  intro k; by_cases h : k=j <;> simp [h]

private theorem atSpike {n} (t : Matrix n) (j i : Fin n) (z : P) :
    transform t (spike j z) i = scaled (t i j) z := by
  unfold transform spike scaled
  simp only [apply_ite Prod.fst,apply_ite Prod.snd,mvSpike]

private theorem atPlus {n} (t : Matrix n) (x y : State n) (i : Fin n) :
    transform t (plus x y) i = padd (transform t x i) (transform t y i) := by
  simp [transform,plus,padd,mv,Int.mul_add,addSum]

private theorem singleton {n} {u : Fin n → P → Int} (h0 : ∀ i, u i (0,0)=0)
    (j : Fin n) (z : P) : total (fun i => u i (spike j z i)) = u j z := by
  refine (extSum (g := fun i => if i=j then u j z else 0) ?_).trans (atomSum j _)
  intro i; by_cases h : i=j <;> simp [spike,h,h0]

private theorem pairSum {n} {u : Fin n → P → Int} (h0 : ∀ i, u i (0,0)=0)
    {j k : Fin n} (hj : j≠k) (x y : P) :
    total (fun i => u i (plus (spike j x) (spike k y) i)) = u j x + u k y := by
  calc
    _ = total (fun i => u i (spike j x i) + u i (spike k y i)) := by
      apply extSum; intro i
      by_cases h : i=j
      · subst i; simp [plus,spike,hj,padd_zero,h0]
      · simp [plus,spike,h,zero_padd,h0]
    _ = _ := by rw [addSum,singleton h0,singleton h0]

def evenPart {n} (u : Fin n → P → Int) (i : Fin n) (z : P) := u i z + u i (pneg z)

private theorem evenReflect {n} (u : Fin n → P → Int) (i : Fin n) (z : P) :
    evenPart u i (pneg z) = evenPart u i z := by simp [evenPart,pneg_pneg,Int.add_comm]

private theorem atNeg {n} (t : Matrix n) (x : State n) (i : Fin n) :
    transform t (fun j => pneg (x j)) i = pneg (transform t x i) := by
  have negSum {m} (v : Fin m → Int) : total (fun j => -v j) = -total v := by
    simpa only [Int.neg_one_mul] using mulSum (-1) v
  simp [transform,mv,pneg,Int.mul_neg,negSum]

private theorem evenKeeps {n} {t : Matrix n} {u : Fin n → P → Int} {p q}
    (hk : KeepsWeight t u p q) : KeepsWeight t (evenPart u) p q := by
  intro x; have pos := hk x; have neg := hk (fun j => pneg (x j))
  simp only [atNeg] at neg
  simp only [evenPart,addSum,Int.mul_add]; omega

private theorem singleEven {n} {t : Matrix n} (hs : Signs t) {u : Fin n → P → Int}
    (h0 : ∀ i, u i (0,0)=0) {p q} (hk : KeepsWeight t u p q) (j : Fin n) (z : P) :
    q*total (fun i => evenPart u i z) = p*evenPart u j z := by
  have h := evenKeeps hk (spike j z)
  rw [singleton (by intro i; simp [evenPart,pneg,h0])] at h
  have he : ∀ i, evenPart u i (transform t (spike j z) i) = evenPart u i z := by
    intro i; rw [atSpike]; rcases hs i j with e|e
    · simp [e,scaled]
    · simpa [e,scaled,pneg] using evenReflect u i z
  simpa only [he] using h

theorem forced_scale {n} {t : Matrix n} (hs : Signs t) {u : Fin n → P → Int}
    (h0 : ∀ i, u i (0,0)=0) (hn : ∀ i z, 0 ≤ u i z)
    (hw : ∃ j z, 0 < u j z) {p q} (hq : 0<q) (hk : KeepsWeight t u p q) :
    p = (n:Int)*q ∧ ∀ i j z, evenPart u i z = evenPart u j z := by
  obtain ⟨j,z,hz⟩ := hw
  have pos : 0 < total (fun i => evenPart u i z) := by
    have l := leSum (fun i => evenPart u i z)
      (fun i => Int.add_nonneg (hn i z) (hn i (pneg z))) j
    have := hn j (pneg z); unfold evenPart at l ⊢; omega
  have hp : p ≠ 0 := by
    intro e; have h := singleEven hs h0 hk j z
    rw [e,Int.zero_mul] at h
    exact (Int.ne_of_gt (Int.mul_pos hq pos)) h
  have allEq : ∀ i j z, evenPart u i z = evenPart u j z := by
    intro i j z
    exact Int.eq_of_mul_eq_mul_left hp ((singleEven hs h0 hk i z).symm.trans (singleEven hs h0 hk j z))
  refine ⟨?_,allEq⟩
  have h := singleEven hs h0 hk j z
  simp only [fun i => allEq i j z,constSum] at h
  have a : 0<evenPart u j z := Int.add_pos_of_pos_of_nonneg hz (hn j _)
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt a)
  rw [←h]; ac_rfl


private def agreeCount {n} (t : Matrix n) (j k : Fin n) :=
  total (fun i => if t i j=t i k then (1:Int) else 0)

private theorem splitSum {n} (flag : Fin n → Bool) (a b : Int) :
    total (fun i => if flag i then a else b) =
      (total (fun i => if flag i then 1 else 0)) * a +
      ((n:Int)-total (fun i => if flag i then 1 else 0)) * b := by
  induction n with
  | zero => simp [total]
  | succ m ih =>
    simp only [total,ih,Int.natCast_succ]
    cases flag 0 <;> simp <;> simp only [Int.sub_eq_add_neg,Int.add_mul,Int.neg_mul,Int.neg_add,Int.one_mul] <;> ac_nf <;> omega

private theorem signPair (a b : Int) (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1)
    (e : P → Int) (he : ∀ z, e (pneg z)=e z) (x y : P) :
    e (padd (scaled a x) (scaled b y)) = if a=b then e (padd x y) else e (psub x y) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · simp [scaled,padd]
  · simp [scaled,padd,psub,Int.sub_eq_add_neg]
  · simpa [scaled,padd,psub,pneg,Int.sub_eq_add_neg,Int.neg_add] using he (psub x y)
  · simpa [scaled,padd,pneg,Int.neg_add] using he (padd x y)

private theorem pairProbe {n} {t : Matrix n} (hs : Signs t) (e : P → Int)
    (he0 : e (0,0)=0) (he : ∀ z, e (pneg z)=e z)
    (hk : KeepsWeight t (fun _ => e) n 1) {j k : Fin n} (hj : j≠k) (x y : P) :
    agreeCount t j k*e (padd x y) + ((n:Int)-agreeCount t j k)*e (psub x y) =
    (n:Int)*(e x+e y) := by
  have h := hk (plus (spike j x) (spike k y))
  rw [pairSum (fun _ => he0) hj,Int.one_mul] at h
  apply Eq.trans _ h
  symm
  calc
    _ = total (fun i => if t i j=t i k then e (padd x y) else e (psub x y)) := by
      apply extSum; intro i; rw [atPlus,atSpike,atSpike]; exact signPair _ _ (hs i j) (hs i k) e he x y
    _ = _ := by simpa only [decide_eq_true_eq,agreeCount] using splitSum (fun i => decide (t i j=t i k)) (e (padd x y)) (e (psub x y))

private theorem balance {n} {t : Matrix n} (hs : Signs t) (e : P → Int)
    (he0 : e (0,0)=0) (he : ∀ z, e (pneg z)=e z) (hp : ∃ z, 0<e z)
    (hk : KeepsWeight t (fun _ => e) n 1) {j k : Fin n} (hj : j≠k) :
    2*agreeCount t j k = (n:Int) := by
  obtain ⟨z,hz⟩ := hp
  have a := pairProbe hs e he0 he hk hj z z
  have b := pairProbe hs e he0 he hk hj z (pneg z)
  have hsub : psub z z = (0,0) := by simp [psub]
  have hplus : padd z (pneg z) = (0,0) := by simp [padd,pneg,Int.add_right_neg]
  have hdouble : psub z (pneg z) = padd z z := by simp [psub,pneg,Int.sub_eq_add_neg,padd]
  rw [hsub,he0,Int.mul_zero,Int.add_zero] at a
  rw [hplus,he0,Int.mul_zero,Int.zero_add,hdouble,he] at b
  have hn : (0:Int)<n := by have := j.isLt; omega
  have d : e (padd z z) ≠ 0 := by
    intro hd; rw [hd,Int.mul_zero] at a
    exact (Int.ne_of_gt (Int.mul_pos hn (show 0<e z + e z by omega))) a.symm
  have hab := Int.eq_of_mul_eq_mul_right d (a.trans b.symm)
  omega

private theorem gram_of_balance {n} {t : Matrix n} (hs : Signs t)
    (bal : ∀ j k, j≠k → 2*agreeCount t j k=(n:Int)) : Orthogonal t := by
  intro j k
  by_cases hj : j=k
  · subst k; rw [if_pos rfl]; unfold dot transpose
    calc
      _ = total (fun _ : Fin n => (1:Int)) := by
        apply extSum; intro i; rcases hs i j with h|h <;> simp [h]
      _ = _ := by simp [constSum]
  · rw [if_neg hj]; unfold dot transpose
    calc
      _ = total (fun i => if t i j=t i k then 1 else -1) := by
        apply extSum; intro i; rcases hs i j with h|h <;> rcases hs i k with g|g <;> simp [h,g]
      _ = _ := by
        have s := splitSum (fun i => decide (t i j=t i k)) 1 (-1)
        simpa [agreeCount,Int.sub_eq_add_neg] using s.trans (by
          have b := bal j k hj; unfold agreeCount at b
          simp only [decide_eq_true_eq,Int.mul_one,Int.mul_neg,Int.neg_sub]; omega)

private theorem evenClass {n} {t : Matrix n} (hs : Signs t) (e : P → Int)
    (he0 : e (0,0)=0) (he : ∀ z, e (pneg z)=e z) (hp : ∃ z, 0<e z)
    (hk : KeepsWeight t (fun _ => e) n 1) (hn : 2≤n) : Orthogonal t ∧ Parallelogram e := by
  obtain ⟨w,hw⟩ := hp
  have bal := fun j k (h : j≠k) => balance hs e he0 he ⟨w,hw⟩ hk h
  refine ⟨gram_of_balance hs bal,?_⟩
  let j : Fin n := ⟨0,by omega⟩
  let k : Fin n := ⟨1,by omega⟩
  have hj : j≠k := by intro h; have hh := congrArg Fin.val h; change (0:Nat)=1 at hh; omega
  intro x y
  have b := bal j k hj
  have h := pairProbe hs e he0 he hk hj x y
  let m := agreeCount t j k
  change 2*m=(n:Int) at b
  change m*_+((n:Int)-m)*_ = _ at h
  have hm : m ≠ 0 := by omega
  apply Int.eq_of_mul_eq_mul_left hm
  have nn : (n:Int)-m=m := by omega
  rw [nn,←Int.mul_add,←b] at h
  exact h.trans (by ac_rfl)


private theorem naturalKeeps {n} {t : Matrix n} {u : Fin n → P → Int} {p q : Int}
    (hq : 0<q) (scale : p=(n:Int)*q) (hk : KeepsWeight t u p q) :
    KeepsWeight t u n 1 := by
  intro x
  rw [Int.one_mul]
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hq)
  exact (hk x).trans (by rw [scale]; ac_rfl)

private theorem oddEigen {n} {t : Matrix n} (hs : Signs t) {u : Fin n → P → Int}
    (h0 : ∀ i, u i (0,0)=0) (hk : KeepsWeight t u n 1) (z : P) :
    ∀ j, mv (transpose t) (fun i => u i z-u i (pneg z)) j =
      (n:Int)*(u j z-u j (pneg z)) := by
  intro j
  have plusZ := hk (spike j z)
  have minusZ := hk (spike j (pneg z))
  simp only [Int.one_mul,singleton h0,atSpike] at plusZ minusZ
  rw [Int.mul_sub,←plusZ,←minusZ,←subSum]
  unfold mv transpose; apply extSum; intro i
  rcases hs i j with h | h
  · simp [h,scaled,pneg]
  · simp [h,scaled,pneg,Int.neg_sub]

private theorem keepQuadratic {n} {t : Matrix n} (orth : Orthogonal t) (a d c : Int) :
    KeepsWeight t (fun _ => qf a d c) n 1 := by
  intro z; rw [Int.one_mul]
  simp only [qf,transform,addSum,mulSum]
  have xx := orthogonal_dot orth (fun i => (z i).1) (fun i => (z i).1)
  have xy := orthogonal_dot orth (fun i => (z i).1) (fun i => (z i).2)
  have yy := orthogonal_dot orth (fun i => (z i).2) (fun i => (z i).2)
  unfold dot at xx xy yy
  rw [xx,xy,yy]; simp only [Int.mul_add] <;> ac_nf

/-- Positive semidefiniteness of the symmetric matrix with off-diagonal entry d/2. -/
def PSD (a d c : Int) := 0≤a ∧ 0≤c ∧ d*d≤4*a*c

private theorem psd_of_nonneg (a d c : Int) (h : ∀ z, 0≤qf a d c z) : PSD a d c := by
  have ha := h (1,0)
  have hc := h (0,1)
  simp [qf] at ha hc
  refine ⟨ha,hc,?_⟩
  by_cases hzero : a=0
  · subst a
    have test := h (-(c+1)*d,1)
    simp only [qf,Int.zero_mul,Int.zero_add,Int.mul_one] at test
    by_cases hd : d=0
    · simp [hd]
    · have hsq := squareNonneg d
      have hn : d*d≠0 := fun h => (Int.mul_eq_zero.mp h).elim hd hd
      have hcomp := Int.mul_nonneg (show 0≤c+1 by omega) (show 0≤d*d-1 by omega)
      simp only [Int.sub_eq_add_neg,Int.add_mul,Int.mul_add,Int.neg_mul,Int.mul_neg,Int.neg_add,Int.mul_one,Int.one_mul] at test hcomp
      ac_nf at test hcomp; omega
  · have test := h (d,-2*a)
    unfold qf at test
    dsimp only at test
    by_cases he : d*d≤4*a*c
    · exact he
    · have bad := Int.mul_pos (show 0<a by omega) (show 0<d*d-4*a*c by omega)
      simp only [Int.sub_eq_add_neg,Int.add_mul,Int.mul_add,Int.neg_mul,Int.mul_neg,Int.neg_neg,Int.neg_add,two_mul_add,four_mul_add] at test bad
      ac_nf at test bad; omega

/-- Full classification on Fin n for integer-valued sectors with rational multiplier p/q.
The PSD form may be anisotropic. No symmetry of the individual sectors is assumed. -/
theorem classification {n} (hn : 2≤n) {t : Matrix n} (hs : Signs t)
    {u : Fin n → P → Int} (h0 : ∀ i, u i (0,0)=0) (nonneg : ∀ i z, 0≤u i z)
    (nonzero : ∃ i z, 0<u i z) {p q : Int} (hq : 0<q) :
    KeepsWeight t u p q ↔ Orthogonal t ∧ p=(n:Int)*q ∧
      ∃ a d c, PSD a d c ∧ ∀ i z, u i z=qf a d c z := by
  constructor
  · intro hk
    obtain ⟨i0,x,hx⟩ := nonzero
    obtain ⟨scale,common⟩ := forced_scale hs h0 nonneg ⟨i0,x,hx⟩ hq hk
    have natK := naturalKeeps hq scale hk
    let j : Fin n := ⟨0,by omega⟩
    let e := evenPart u j
    have he0 : e (0,0)=0 := by simp [e,evenPart,pneg,h0]
    have eh := evenKeeps natK
    have ee : KeepsWeight t (fun _ => e) n 1 := by
      intro x; simpa only [fun i w => common i j w,e] using (eh x)
    have ep : ∃ x, 0<e x := ⟨x,by
      change 0<evenPart u j x; rw [←common i0 j x]
      exact Int.add_pos_of_pos_of_nonneg hx (nonneg i0 _)⟩
    obtain ⟨orth,par⟩ := evenClass hs e he0 (evenReflect u j) ep ee hn
    clear ep
    have even : ∀ i z, u i (pneg z)=u i z := by
      intro i z; have v := odd_parts_vanish hn orth _ (oddEigen hs h0 natK z) i
      omega
    have twice (i : Fin n) (z : P) : e z=2*u i z := by
      change evenPart u j z=_
      rw [common j i z,evenPart,even]; omega
    have sectors (i : Fin n) (z : P) : u i z = u j z := by
      have := twice i z; have := twice j z; omega
    have hp : Parallelogram (u j) := by
      intro x y; have h := par x y
      simp only [twice j] at h; omega
    have quad := parallelogram_quadratic (u j) (h0 j) hp
    refine ⟨orth,scale,_,_,_,psd_of_nonneg _ _ _ (fun z => (quad z) ▸ nonneg j z),?_⟩
    intro i z; exact (sectors i z).trans (quad z)
  · rintro ⟨orth,scale,a,d,c,_,form⟩ x
    have h := keepQuadratic orth a d c x
    simp only [form,scale,Int.one_mul] at h ⊢
    rw [h]; ac_rfl

/-- A nontrivial nonnegative normalized separable invariant exists exactly at sign-orthogonal
matrices. The converse witness is the real coordinate squared in each sector. -/
theorem exists_iff_orthogonal {n} (hn : 2≤n) {t : Matrix n} (hs : Signs t) :
    (∃ u : Fin n → P → Int, (∀ i, u i (0,0)=0) ∧ (∀ i z, 0≤u i z) ∧
      (∃ i z, 0<u i z) ∧ ∃ p q : Int, 0<q ∧ KeepsWeight t u p q) ↔ Orthogonal t := by
  constructor
  · rintro ⟨u,h0,hp,hw,p,q,hq,hk⟩
    exact ((classification hn hs h0 hp hw hq).mp hk).1
  · intro orth
    let i : Fin n := ⟨0,by omega⟩
    refine ⟨fun _ => qf 1 0 0,fun _ => rfl,?_,⟨i,(1,0),by change (0:Int)<1; decide⟩,
      n,1,by decide,keepQuadratic orth 1 0 0⟩
    intro _ z; simpa [qf] using squareNonneg z.1


/-- Sylvester signs on the three low bits, giving the order-four and order-eight examples. -/
def lowThreeSigns (n : Nat) : Matrix n := fun i j =>
  let v := i.val &&& j.val
  if (v%2 + v/2%2 + v/4%2)%2=0 then 1 else -1

theorem sylvester_examples : Orthogonal (lowThreeSigns 4) ∧ Orthogonal (lowThreeSigns 8) := by
  unfold Orthogonal
  decide +kernel

end WitnessedDifference.SignMatrixClassification
