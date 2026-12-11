import Aleph.«1.2.0.0.32.LocalStrategyCapacity»
import Aleph.«1.1.0.0.134.PairExcessCost»

/-! Construct de Bruijn words by reserving the zero-symbol exit at every vertex.
The proof of the walk algorithm applies to any finite edge list with specified last exits. -/
namespace WitnessedDifference.DeBruijnWindows

open WitnessedDifference.PairExcessCost

variable {V : Type} {E : Type} [DecidableEq V] [DecidableEq E]

def pick (src : E → V) (last : V → E) (R : List E) (x : V) : Option E :=
  match R.find? (fun e => decide (src e = x ∧ e ≠ last x)) with
  | some e => some e
  | none => R.find? (fun e => decide (src e = x))

theorem pick_none {src : E → V} {last : V → E} {R : List E} {x : V}
    (h : pick src last R x = none) : ∀ e ∈ R, src e ≠ x := by
  unfold pick at h
  split at h
  · contradiction
  · intro e he het
    exact (List.find?_eq_none.mp h e he) (decide_eq_true het)

theorem pick_some {src : E → V} {last : V → E} {R : List E} {x : V} {e : E}
    (h : pick src last R x = some e) :
    e ∈ R ∧ src e = x ∧ (e = last x → ∀ f ∈ R, src f = x → f = e) := by
  unfold pick at h
  split at h
  · rename_i a ha
    cases h
    have spec := of_decide_eq_true (List.find?_some (p := fun e => decide (src e=x ∧ e≠last x)) ha)
    exact ⟨List.mem_of_find?_eq_some ha, spec.1, fun eq => False.elim (spec.2 eq)⟩
  · rename_i ha
    have spec := of_decide_eq_true (List.find?_some (p := fun e => decide (src e=x)) h)
    refine ⟨List.mem_of_find?_eq_some h, spec, ?_⟩
    rintro rfl f hf es
    by_cases same : f = last x
    · exact same
    · exact False.elim ((List.find?_eq_none.mp ha f hf) (decide_eq_true ⟨es,same⟩))

def Reserved (src : E → V) (last : V → E) (R : List E) := ∀ e ∈ R, last (src e) ∈ R

theorem erase_reserved {src : E → V} {last : V → E} (valid : ∀ x, src (last x) = x)
    {R : List E} (nd : R.Nodup) (hr : Reserved src last R) {x : V} {e : E}
    (pickE : pick src last R x = some e) : Reserved src last (del e R) := by
  obtain ⟨he,ex,priority⟩ := pick_some pickE
  have perm := perm_cons_del he
  have absent := (List.nodup_cons.mp (perm.nodup_iff.mp nd)).1
  intro f hf
  have old := mem_of_mem_del hf
  rcases List.mem_cons.mp (perm.mem_iff.mp (hr f old)) with lost | kept
  · have fx : src f = x := (valid (src f)).symm.trans ((congrArg src lost).trans ex)
    rw [fx] at lost
    exact False.elim (absent (priority lost.symm f old fx ▸ hf))
  · exact kept

structure Journey (V : Type) (E : Type) where
  seen : List E
  rest : List E
  stop : V

def follow (src dst : E → V) (last : V → E) : Nat → List E → V → Journey V E
  | 0, R, x => ⟨[],R,x⟩
  | fuel+1, R, x => match pick src last R x with
    | none => ⟨[],R,x⟩
    | some e => let j := follow src dst last fuel (del e R) (dst e)
                ⟨e::j.seen,j.rest,j.stop⟩

inductive Walk (src dst : E → V) : V → List E → V → Prop
  | nil (x) : Walk src dst x [] x
  | cons (e) {x y r} : src e = x → Walk src dst (dst e) r y → Walk src dst x (e::r) y

theorem follow_spec (src dst : E → V) (last : V → E) (valid : ∀ x, src (last x) = x)
    (fuel : Nat) (R : List E) (x : V) (hf : R.length ≤ fuel) (nd : R.Nodup)
    (reserve : Reserved src last R) :
    let j := follow src dst last fuel R x
    Walk src dst x j.seen j.stop ∧ R.Perm (j.seen ++ j.rest) ∧
      Reserved src last j.rest ∧ ∀ e ∈ j.rest, src e ≠ j.stop := by
  induction fuel generalizing R x with
  | zero =>
    have eq : R = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hf)
    subst R
    exact ⟨.nil _, List.Perm.refl _,reserve,fun _ h => nomatch h⟩
  | succ fuel ih =>
    cases hp : pick src last R x with
    | none =>
      simp only [follow,hp]
      exact ⟨.nil _, List.Perm.refl _, reserve, pick_none hp⟩
    | some e =>
      obtain ⟨he,ex,_⟩ := pick_some hp
      have size : (del e R).length ≤ fuel := by have h := length_del he; omega
      have short := (List.nodup_cons.mp ((perm_cons_del he).nodup_iff.mp nd)).2
      obtain ⟨w,p,r,s⟩ := ih (del e R) (dst e) size short (erase_reserved valid nd reserve hp)
      simp only [follow,hp]
      exact ⟨.cons _ ex w, (perm_cons_del he).trans (List.Perm.cons e p),r,s⟩

def degree (f : E → V) (l : List E) (v : V) := l.countP (fun e => decide (f e = v))
def vote (x v : V) : Nat := if x=v then 1 else 0

omit [DecidableEq E] in
theorem flow {src dst : E → V} {x y : V} {l : List E} (w : Walk src dst x l y) (v : V) :
    degree src l v + vote y v = degree dst l v + vote x v := by
  induction w with
  | nil => rfl
  | cons e h _ ih =>
    simp only [degree, List.countP_cons, decide_eq_true_eq] at ih ⊢
    unfold vote at ih ⊢
    rw [h]
    omega

def iterate (f : V → V) : Nat → V → V
  | 0,x => x
  | k+1,x => iterate f k (f x)

/-- The executable walk exhausts a balanced edge list when its reserved exits lead to the root. -/
theorem tour (src dst : E → V) (last : V → E) (root : V) (R : List E) (nd : R.Nodup)
    (balanced : ∀ v, degree src R v = degree dst R v)
    (valid : ∀ x, src (last x) = x) (reserve : Reserved src last R)
    (drains : ∀ e ∈ R, ∃ k, iterate (dst ∘ last) k (src e) = root) :
    let j := follow src dst last R.length R root
    Walk src dst root j.seen root ∧ j.seen.Perm R := by
  let j := follow src dst last R.length R root
  obtain ⟨w,perm,keep,halt⟩ := follow_spec src dst last valid R.length R root (Nat.le_refl _) nd reserve
  change Walk src dst root j.seen j.stop at w
  change R.Perm (j.seen ++ j.rest) at perm
  change Reserved src last j.rest at keep
  change ∀ e ∈ j.rest, src e ≠ j.stop at halt
  have account (f : E → V) (v : V) : degree f R v = degree f j.seen v + degree f j.rest v := by
    exact (perm.countP_eq _).trans List.countP_append
  have bal (v : V) : degree src j.rest v + vote root v = degree dst j.rest v + vote j.stop v := by
    have total := balanced v
    rw [account src, account dst] at total
    have walked := flow w v
    change degree src j.seen v + vote j.stop v = _ at walked
    omega
  have stopped : degree src j.rest j.stop = 0 := by
    by_cases zero : degree src j.rest j.stop = 0
    · exact zero
    · obtain ⟨e,he,eq⟩ := List.countP_pos_iff.mp (Nat.pos_of_ne_zero zero)
      exact False.elim (halt e he (of_decide_eq_true eq))
  have back : j.stop = root := by
    by_cases h : j.stop = root
    · exact h
    · have a := bal j.stop
      rw [stopped] at a
      have impossible : 0 = degree dst j.rest j.stop + 1 := by
        simpa only [vote, if_neg (Ne.symm h), if_pos rfl, if_true, Nat.zero_add] using a
      exact False.elim (Nat.succ_ne_zero _ impossible.symm)
  have equal (v : V) : degree src j.rest v = degree dst j.rest v := by
    have a := bal v
    rw [back] at a
    exact Nat.add_right_cancel a
  let exits (v : V) := ∃ e ∈ j.rest, src e = v
  have next (v : V) (h : exits v) : exits (dst (last v)) := by
    obtain ⟨e,he,ex⟩ := h
    have special := keep e he
    rw [ex] at special
    have incoming : 0 < degree dst j.rest (dst (last v)) :=
      List.countP_pos_iff.mpr ⟨last v,special,decide_eq_true rfl⟩
    rw [← equal] at incoming
    obtain ⟨a,ha,hv⟩ := List.countP_pos_iff.mp incoming
    exact ⟨a,ha,of_decide_eq_true hv⟩
  have travel (k : Nat) (v : V) (h : exits v) : exits (iterate (dst ∘ last) k v) := by
    induction k generalizing v with
    | zero => exact h
    | succ k ih => exact ih _ (next v h)
  have empty : j.rest = [] := by
    cases hs : j.rest with
    | nil => rfl
    | cons e r =>
      have he : e ∈ j.rest := hs ▸ List.mem_cons_self
      have old := perm.mem_iff.mpr (List.mem_append_right j.seen he)
      obtain ⟨k,hk⟩ := drains e old
      have atRoot := travel k (src e) ⟨e,he,rfl⟩
      rw [hk,← back] at atRoot
      obtain ⟨a,ha,ea⟩ := atRoot
      exact False.elim (halt a ha ea)
  change Walk src dst root j.seen root ∧ j.seen.Perm R
  rw [back] at w
  exact ⟨w, by simpa [empty] using perm.symm⟩

abbrev Word := List Nat

def words (k : Nat) : Nat → List Word
  | 0 => [[]]
  | m+1 => (List.range k).flatMap fun a => (words k m).map (a :: ·)

def Legal (k : Nat) (w : Word) := ∀ a ∈ w, a < k

theorem mem_words (k m : Nat) (w : Word) : w ∈ words k m ↔ w.length = m ∧ Legal k w := by
  induction m generalizing w with
  | zero =>
    constructor
    · intro hw
      have eq : w = [] := List.mem_singleton.mp hw
      subst w
      exact ⟨rfl,fun _ ha => nomatch ha⟩
    · intro hw
      have eq := List.length_eq_zero_iff.mp hw.1
      subst w
      exact List.mem_cons_self
  | succ m ih =>
    constructor
    · intro hw
      obtain ⟨a,ha,hw⟩ := List.mem_flatMap.mp hw
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
      obtain ⟨len,good⟩ := (ih _).mp ht
      exact ⟨congrArg Nat.succ len, fun b hb => (List.mem_cons.mp hb).elim
        (fun eq => eq ▸ List.mem_range.mp ha) (good b)⟩
    · rintro ⟨len,good⟩
      cases w with
      | nil => exact False.elim (Nat.succ_ne_zero _ len.symm)
      | cons b w =>
        exact List.mem_flatMap.mpr ⟨b,List.mem_range.mpr (good b List.mem_cons_self),
          List.mem_map.mpr ⟨w,(ih w).mpr ⟨Nat.succ.inj len,fun a ha =>
            good a (List.mem_cons_of_mem b ha)⟩,rfl⟩⟩

/-- Products of duplicate-free lists stay duplicate-free under an injective pairing. -/
theorem product_nodup {α β γ : Type} {A : List α} {B : List β} (a : A.Nodup) (b : B.Nodup)
    (pair : α → β → γ) (inj : ∀ x y v w, pair x v = pair y w → x = y ∧ v = w) :
    (A.flatMap (fun x => B.map (pair x))).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x hx
    exact List.pairwise_map.mpr (b.imp (fun {v w} ne eq => ne (inj x x v w eq).2))
  · apply a.imp
    intro x y ne u hu v hv eq
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hv
    exact ne (inj x y w z eq).1

theorem range_nodup (k : Nat) : (List.range k).Nodup := by
  induction k with
  | zero => exact List.Pairwise.nil
  | succ k ih =>
    rw [List.range_succ, List.nodup_append]
    refine ⟨ih,List.pairwise_singleton _ _,?_⟩
    intro x hx y hy
    rw [List.mem_singleton.mp hy]
    exact Nat.ne_of_lt (List.mem_range.mp hx)

theorem words_nodup (k : Nat) (m : Nat) : (words k m).Nodup := by
  induction m with
  | zero => exact List.pairwise_singleton _ _
  | succ m ih => exact product_nodup (range_nodup k) ih List.cons fun _ _ _ _ => List.cons.inj

theorem words_length (k m : Nat) : (words k m).length = k^m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [words, List.length_flatMap, ih, List.map_const', List.sum_replicate_nat,
      Nat.pow_succ, Nat.mul_comm]

def snoc (a : Nat) (w : Word) := w ++ [a]
def byLast (k m : Nat) := (List.range k).flatMap fun a => (words k m).map (snoc a)
def lastExit (w : Word) := w ++ [0]

theorem snoc_inj (a b : Nat) (w t : Word) (e : snoc a w = snoc b t) : a=b ∧ w=t := by
  have h := congrArg List.reverse e
  simp only [snoc,List.reverse_append,List.reverse_singleton,List.singleton_append] at h
  obtain ⟨ab,wt⟩ := List.cons.inj h
  exact ⟨ab, List.reverse_inj.mp wt⟩

theorem snoc_mem_words {k m a : Nat} {w : Word} (hw : w ∈ words k m) (ha : a < k) :
    snoc a w ∈ words k (m+1) := by
  obtain ⟨h,legal⟩ := (mem_words ..).mp hw
  apply (mem_words ..).mpr
  refine ⟨by simp [snoc,h],?_⟩
  intro b hb
  rcases List.mem_append.mp hb with hw | eq
  · exact legal b hw
  · exact (List.mem_singleton.mp eq) ▸ ha

theorem forms_snoc {k m : Nat} {w : Word} (hw : w ∈ words k (m+1)) :
    ∃ a t, a < k ∧ t ∈ words k m ∧ w = snoc a t := by
  obtain ⟨len,legal⟩ := (mem_words ..).mp hw
  have ne : w ≠ [] := fun h => by rw [h] at len; contradiction
  refine ⟨w.getLast ne,w.dropLast,legal _ (List.getLast_mem ne), (mem_words ..).mpr ⟨?_,?_⟩,
    (List.dropLast_concat_getLast ne).symm⟩
  · simp [len]
  · intro a ha
    exact legal _ ((List.dropLast_sublist w).subset ha)

theorem perm_nodup_ext {A : Type} [DecidableEq A] {U V : List A} (hu : U.Nodup) (hv : V.Nodup)
    (same : ∀ x, x ∈ U ↔ x ∈ V) : U.Perm V := by
  apply perm_of_count
  intro x
  rw [hu.count, hv.count]
  by_cases hit : x ∈ U
  · rw [if_pos hit, if_pos ((same x).mp hit)]
  · rw [if_neg hit, if_neg (fun y => hit ((same x).mpr y))]

theorem by_last_perm (k m : Nat) : (byLast k m).Perm (words k (m+1)) := by
  have nd : (byLast k m).Nodup := product_nodup (range_nodup k) (words_nodup ..) snoc snoc_inj
  apply perm_nodup_ext nd (words_nodup ..)
  intro w
  constructor
  · intro h
    obtain ⟨a,ha,ht⟩ := List.mem_flatMap.mp h
    obtain ⟨t,hin,et⟩ := List.mem_map.mp ht
    rw [← et]
    exact snoc_mem_words hin (List.mem_range.mp ha)
  · intro h
    obtain ⟨a,t,ha,ht,rfl⟩ := forms_snoc h
    exact List.mem_flatMap.mpr ⟨a,List.mem_range.mpr ha,List.mem_map.mpr ⟨t,ht,rfl⟩⟩

theorem degree_groups (f : Word → Word) (join : Nat → Word → Word) (h : ∀ a w, f (join a w) = w)
    (digits : List Nat) (W : List Word) (v : Word) :
    degree f (digits.flatMap (fun a => W.map (join a))) v =
      digits.length * degree id W v := by
  induction digits with
  | nil => simp [degree]
  | cons a t ih =>
    unfold degree at ih ⊢
    simp only [List.flatMap_cons, List.countP_append, List.countP_map, Function.comp_def,
      h, ih, List.length_cons, Nat.succ_mul, id_eq]
    omega

theorem word_balance (k m : Nat) (v : Word) :
    degree List.dropLast (words k (m+1)) v = degree List.tail (words k (m+1)) v := by
  have e := (by_last_perm k m).countP_eq (fun w => decide (w.dropLast=v))
  change degree List.dropLast (byLast k m) v = degree List.dropLast (words k (m+1)) v at e
  rw [← e]
  exact (degree_groups _ snoc (fun a w => List.dropLast_concat) _ _ _).trans
    (degree_groups _ List.cons (fun _ _ => rfl) _ _ _).symm

theorem shifts (w tail : Word) :
    iterate (List.tail ∘ lastExit) w.length (w++tail) = tail ++ List.replicate w.length 0 := by
  induction w generalizing tail with
  | nil => simp [iterate]
  | cons a w ih =>
    change iterate _ w.length ((w++tail)++[0]) = _
    rw [List.append_assoc, ih (tail++[0]), List.append_assoc]
    rfl

def wordTrip (k m : Nat) := follow List.dropLast List.tail lastExit (words k (m+1)).length
  (words k (m+1)) (List.replicate m 0)

theorem word_tour (k m : Nat) (hk : 0 < k) :
    Walk List.dropLast List.tail (List.replicate m 0) (wordTrip k m).seen (List.replicate m 0) ∧
    (wordTrip k m).seen.Perm (words k (m+1)) := by
  apply tour _ _ _ _ _ (words_nodup ..) (word_balance k m) (fun x => List.dropLast_concat)
  · intro e he
    obtain ⟨a,t,_,ht,rfl⟩ := forms_snoc he
    simpa [snoc, lastExit] using snoc_mem_words ht hk
  · intro e he
    obtain ⟨a,t,_,ht,rfl⟩ := forms_snoc he
    have len := ((mem_words ..).mp ht).1
    refine ⟨m,?_⟩
    change iterate (List.tail ∘ lastExit) m (snoc a t).dropLast = List.replicate m 0
    rw [show (snoc a t).dropLast = t from List.dropLast_concat]
    have h := shifts t ([] : Word)
    rw [List.append_nil, List.nil_append, len] at h
    exact h

def symbols (v : Word) (path : List Word) : Word := v ++ path.map (fun w => w.getLastD 0)

theorem letters_of_walk {x y : Word} {path : List Word} (w : Walk List.dropLast List.tail x path y)
    (k m : Nat) (ok : ∀ e ∈ path, e ∈ words k (m+1)) (i : Nat) (hi : i < path.length) :
    ((symbols x path).drop i).take (m+1) = path[i] := by
  induction w generalizing i with
  | nil => simp at hi
  | @cons e x' y' path' ex walk ih =>
    obtain ⟨a,t,_,ht,et⟩ := forms_snoc (ok _ List.mem_cons_self)
    subst e
    have tx : t=x' := by simpa [snoc] using ex
    subst t
    have len := ((mem_words ..).mp ht).1
    have joined : symbols x' (snoc a x'::path') = snoc a x' ++ path'.map (fun w => w.getLastD 0) := by
      simp [symbols, snoc, List.append_assoc]
    cases i with
    | zero =>
      rw [joined]
      simp only [List.drop_zero, List.getElem_cons_zero]
      exact List.take_left' (by simp [snoc,len])
    | succ i =>
      have next : (symbols x' (snoc a x'::path')).tail = symbols (snoc a x').tail path' := by
        rw [joined]
        cases x' <;> simp [symbols, snoc, List.append_assoc]
      rw [← List.drop_tail, next]
      exact ih (fun f hf => ok f (List.mem_cons_of_mem _ hf)) i (Nat.lt_of_succ_lt_succ hi)

open OmegaCodex.LocalStrategyCapacity OmegaCodex.ProfilePreorderAndGenerator

def linearWord (k m : Nat) := symbols (List.replicate m 0) (wordTrip k m).seen
def colouring (k d x : Nat) := (linearWord k (2*d)).getD (x-1) 0

theorem word_legal (k m : Nat) (hk : 0 < k) : Legal k (linearWord k m) := by
  obtain ⟨_,perm⟩ := word_tour k m hk
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · have eq : a = 0 := (List.mem_replicate.mp h).2
    exact eq ▸ hk
  · obtain ⟨e,he,eq⟩ := List.mem_map.mp h
    obtain ⟨b,t,hb,_,et⟩ := forms_snoc (perm.mem_iff.mp he)
    rw [← eq,et]
    simpa [snoc] using hb

theorem word_size (k m : Nat) (hk : 0 < k) : (linearWord k m).length = m+k^(m+1) := by
  obtain ⟨_,p⟩ := word_tour k m hk
  simp [linearWord,symbols,p.length_eq,words_length]

theorem reads_window (s : Word) (i d : Nat) (h : d < i) (size : i-d-1+(2*d+1) ≤ s.length) :
    colourBall (fun x => s.getD (x-1) 0) i d = (s.drop (i-d-1)).take (2*d+1) := by
  apply List.ext_getElem
  · rw [colourBall_length, List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  · intro j hj hj'
    have hjn : j < 2*d+1 := by rwa [colourBall_length] at hj
    simp only [colourBall, ball, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    have eq : i-d+j-1 = i-d-1+j := by omega
    rw [eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (l := s) (i := i-d-1+j) (by omega)]
    rfl

/-- For all alphabet sizes and radii, these executable colours distinguish all deep centres
one below the bound from DER-100, including unary alphabets and zero radius. -/
theorem separates_below_threshold (k d : Nat) (hk : 0 < k) :
    (∀ x, colouring k d x < k) ∧
    ∀ i j, i < j → d < i → j+d < k^(2*d+1)+2*d+1 →
      colourBall (colouring k d) i d ≠ colourBall (colouring k d) j d := by
  have ⟨walk,perm⟩ := word_tour k (2*d) hk
  let path := (wordTrip k (2*d)).seen
  have plen : path.length = k^(2*d+1) := perm.length_eq.trans (words_length ..)
  have ok : ∀ e ∈ path, e ∈ words k (2*d+1) := fun _ he => perm.mem_iff.mp he
  constructor
  · intro x
    unfold colouring
    rw [List.getD_eq_getElem?_getD]
    by_cases hit : x-1 < (linearWord k (2*d)).length
    · rw [List.getElem?_eq_getElem hit]
      exact word_legal k _ hk _ (List.getElem_mem ..)
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hit)]
      exact hk
  · intro i j hij hi hj eq
    have atIndex (v : Nat) (hv : d<v) (endBound : v+d < k^(2*d+1)+2*d+1) :
        colourBall (colouring k d) v d = path[v-d-1]'(by omega) := by
      rw [show colourBall (colouring k d) v d = _ from
        reads_window (linearWord k (2*d)) v d hv (by rw [word_size _ _ hk]; omega)]
      exact letters_of_walk walk k (2*d) ok _ (by change v-d-1 < path.length; omega)
    have he := (atIndex i hi (by omega)).symm.trans (eq.trans (atIndex j (by omega) hj))
    have nd : path.Nodup := perm.nodup_iff.mpr (words_nodup ..)
    have hpos := (List.getElem_inj nd).mp he
    omega

end WitnessedDifference.DeBruijnWindows
