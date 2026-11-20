import Computation.UnaryWitnessBudget

namespace OmegaCodex.Computation.TapeWitnessGuard

open TMSequencing PolyTimeClasses BinaryStackTape StackRoutines StackTransfers StackCounting
open StackSubroutine UnaryWitnessBudget

private def compareOp : Table (Fin 4) 7 := fun q =>
  match q.val with
  | 0 => .pop 5 2 1 1
  | 1 => .pop 2 3 0 0
  | _ => .stop

private def compareR := table (Names.fin 4) 0 compareOp

private theorem compare_trace (x n y : Word) (c r : Nat) :
    ∃ a b t, a≤c ∧ b≤r ∧ t≤2*r+1 ∧
      Trace compareOp 0 (layout x [] (tokens c) n y (tokens r) []) t
        (if r≤c then 2 else 3) (layout x [] (tokens a) n y (tokens b) []) := by
  induction r generalizing c with
  | zero =>
    exact ⟨c,0,1,Nat.le_refl _,Nat.le_refl _,by decide,
      by simp only [Nat.zero_le,if_true]; exact .next (.empty (op:=compareOp) (q:=0) (pre:=[x,[],tokens c,n,y]) rfl rfl) (.refl _ _)⟩
  | succ r ih =>
    cases c with
    | zero =>
      refine ⟨0,r,2,by decide,by omega,by omega,?_⟩
      exact .next (.pop (op:=compareOp) (q:=0) (pre:=[x,[],[],n,y]) (b:=true) rfl rfl)
        (.next (.empty (pre:=[x,[]]) rfl rfl) (.refl _ _))
    | succ c =>
      obtain ⟨a,b,t,ca,rb,tb,tail⟩ := ih c
      refine ⟨a,b,t+2,by omega,by omega,by omega,?_⟩
      simp only [Nat.succ_le_succ_iff]
      exact .next (.pop (op:=compareOp) (q:=0) (pre:=[x,[],tokens (c+1),n,y]) (b:=true) rfl rfl)
        (.next (.pop (pre:=[x,[]]) (b:=true) rfl rfl) tail)

private def clean := seq (clear (2:Fin 7)) (seq (clear 3) (clear 5))
private theorem clean_done (x c n y r : Word) :
    clean.Done (layout x [] c n y r []) (layout x [] [] [] y [] []) (c.length+n.length+r.length+5) := by
  have h := seq_done (clear_done (2:Fin 7) [x,[]] c [n,y,r,[]] rfl)
    (seq_done (clear_done (3:Fin 7) [x,[],[]] n [y,r,[]] rfl)
      (clear_done (5:Fin 7) [x,[],[],[],y] r [[]] rfl))
  simpa only [clean,layout,List.cons_append,List.nil_append,show c.length+1+1+(n.length+1+1+(r.length+1))=c.length+n.length+r.length+5 by omega] using h

private def pass (p : CleanProgram) := seq clean (seq (TapePairMap.joinPair 1) (call p 3))
private def fail := seq clean (seq (clear (0:Fin 7)) (clear 4))

private theorem pass_done (p : CleanProgram) (x y : Word) (a n r : Nat) :
    ∃ t, t≤a+n+r+64*((p.result (tpair x y)).2+(tpair x y).length+x.length+y.length+1) ∧
      (pass p).Done (layout x [] (tokens a) (tokens n) y.reverse (tokens r) [])
        (cells 6 (p.result (tpair x y)).1) t := by
  obtain ⟨j,hj,join⟩ := TapePairMap.join_done 1 x y [[]]
  obtain ⟨s,hs,run⟩ := call_done p (tpair x y) 3 [[],[],[]]
  have all := seq_done (clean_done x (tokens a) (tokens n) y.reverse (tokens r)) (seq_done join run)
  refine ⟨_,?_,all⟩
  simp only [tokens,List.length_replicate]; omega

private theorem fail_done (x y : Word) (a n r : Nat) :
    fail.Done (layout x [] (tokens a) (tokens n) y.reverse (tokens r) []) (cells 6 [])
      (a+n+r+x.length+y.length+9) := by
  have empty := seq_done (clear_done (0:Fin 7) [] x [[],[],[],y.reverse,[],[]] rfl)
    (clear_done (4:Fin 7) [[],[],[],[]] y.reverse [[],[]] rfl)
  have all := seq_done (clean_done x (tokens a) (tokens n) y.reverse (tokens r)) empty
  simpa only [fail,cells,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,tokens,List.length_replicate,List.length_reverse,show
    a+n+r+5+1+(x.length+1+1+(y.length+1))=a+n+r+x.length+y.length+9 by omega] using all

private def branch (yes no : Routine k) (test : Routine k) (ok : test.State → Bool) : Routine k :=
  table (test.names.sum (yes.names.sum no.names)) (.inl test.entry) (fun q => match q with
  | .inl t => match test.code t with
    | .stop => .jump (if ok t then .inr (.inl yes.entry) else .inr (.inr no.entry))
    | cmd => Instr.map Sum.inl cmd
  | .inr (.inl y) => Instr.map (fun v => .inr (.inl v)) (yes.code y)
  | .inr (.inr n) => Instr.map (fun v => .inr (.inr v)) (no.code n))

private theorem branch_done (yes no test : Routine k) (ok : test.State → Bool) {x y z j t q}
    (r : Trace test.code test.entry x j q y) (endT : test.code q=.stop)
    (cont : if ok q then yes.Done y z t else no.Done y z t) :
    (branch yes no test ok).Done x z (j+1+t) := by
  let p := branch yes no test ok
  have pre := relabel (dst:=p.code) Sum.inl (fun q active => by
    cases h : test.code q <;> simp_all [p,branch,Instr.map]) r
  cases b : ok q with
  | true =>
    rw [b] at cont
    obtain ⟨v,s,endV⟩ := cont
    have lift := relabel (dst:=p.code) (fun v => Sum.inr (Sum.inl v)) (by intro _ _; rfl) s
    have next : Action p.code (.inl q) y (.inr (.inl yes.entry)) y := .jump (by simp [p,branch,endT,b])
    exact ⟨Sum.inr (Sum.inl v),(pre.append (.next next (.refl _ _))).append lift,by simp [branch,endV,Instr.map]⟩
  | false =>
    rw [b] at cont
    obtain ⟨v,s,endV⟩ := cont
    have lift := relabel (dst:=p.code) (fun v => Sum.inr (Sum.inr v)) (by intro _ _; rfl) s
    have next : Action p.code (.inl q) y (.inr (.inr no.entry)) y := .jump (by simp [p,branch,endT,b])
    exact ⟨Sum.inr (Sum.inr v),(pre.append (.next next (.refl _ _))).append lift,by simp [branch,endV,Instr.map]⟩

private def choose (p : CleanProgram) := branch (pass p) fail compareR (fun q : Fin 4 => q=2)
private def checked (p : CleanProgram) (c d : Nat) := seq (TapePairMap.parse 1)
  (seq (prepare c d) (seq (countInto (4:Fin 7) 1 5) (choose p)))

private def guarded (p : CleanProgram) (c d : Nat) (w : Word) : Word :=
  let (x,y) := dec w
  if y.length≤c*(x.length+1)^d then (p.result (tpair x y)).1 else []

private def limit (p : CleanProgram) (c d : Nat) (w : Word) :=
  let (x,y) := dec w
  prepareTicks c d x.length + 650*(w.length+c*(x.length+1)^d+(p.result (tpair x y)).2+1)

private theorem choose_done (p : CleanProgram) (x y : Word) (c n : Nat) :
    ∃ t, t≤c+n+72*((p.result (tpair x y)).2+(tpair x y).length+x.length+y.length+1) ∧
      (choose p).Done (layout x [] (tokens c) (tokens n) y.reverse (tokens y.length) [])
        (cells 6 (if y.length≤c then (p.result (tpair x y)).1 else [])) t := by
  obtain ⟨a,b,j,ha,hb,hj,r⟩ := compare_trace x (tokens n) y.reverse c y.length
  by_cases h : y.length≤c
  · simp only [h,if_true] at r ⊢
    obtain ⟨t,ht,go⟩ := pass_done p x y a n b
    exact ⟨j+1+t,by omega,branch_done (pass p) fail compareR (fun q : Fin 4 => q=2) r rfl go⟩
  · simp only [h,if_false] at r ⊢
    have go := fail_done x y a n b
    exact ⟨_,by omega,branch_done (pass p) fail compareR (fun q : Fin 4 => q=2) r rfl go⟩

private def spec (p : CleanProgram) (c d : Nat) : Contract (k:=6) (checked p c d) where
  output := guarded p c d
  limit := limit p c d
  terminates w := by
    let x := (dec w).1
    let y := (dec w).2
    obtain ⟨a,ha,parser⟩ := TapePairMap.parse_done 1 w [[]]
    have prep := prepare_done c d x y.reverse
    let credit := c*(x.length+1)^d
    let n := x.length+1
    have count := count_into (4:Fin 7) 1 5 (fun src tmp dest => layout x tmp (tokens credit) (tokens n) src dest [])
      (fun t a => s4 x t _ _ a []) (fun y a => s1 x _ _ y a []) (fun y t => s5 x t _ _ y []) y.reverse []
    simp only [List.length_reverse,List.append_nil] at count
    obtain ⟨b,hb,choice⟩ := choose_done p x y credit n
    have all := seq_done parser (seq_done prep (seq_done count choice))
    refine ⟨_,?_,all⟩
    change _≤prepareTicks c d x.length+650*(w.length+credit+(p.result (tpair x y)).2+1)
    have le := dec_length w
    have pairlen : (tpair x y).length=2*x.length+2+y.length := by simp [tpair,dbl_length]; omega
    have hx : x.length≤w.length := le.1
    have hy : y.length≤w.length := le.2
    rw [pairlen] at hb; dsimp only [n] at hb; omega

def guard (c d : Nat) (p : CleanProgram) := program (checked p c d) (spec p c d)

theorem guard_out (c d : Nat) (p : CleanProgram) (x y : Word) :
    model.out (guard c d p) (tpair x y) =
      if y.length≤c*(x.length+1)^d then model.out p (tpair x y) else [] := by
  rw [guard,program_output]; simp [spec,guarded,dec_tpair]; rfl

theorem guard_poly (c d : Nat) (p : CleanProgram) (hp : PolyProg model p) :
    PolyProg model (guard c d p) := by
  obtain ⟨cp,dp,prepareB⟩ := prepare_poly c d
  obtain ⟨ce,de,execB⟩ := hp
  let arg := fun m => 3*m+2
  let total := fun m => cp*(m+1)^dp+650*(m+c*(m+1)^d+ce*(arg m+1)^de+1)
  have args : PolyBounded arg := polyBounded_add (polyBounded_mul (polyBounded_const 3) polyBounded_id) (polyBounded_const 2)
  have eb := polyBounded_comp (polyBounded_powBound ce de) args
  have poly : PolyBounded total := polyBounded_add (polyBounded_powBound cp dp)
    (polyBounded_mul (polyBounded_const 650) (polyBounded_add (polyBounded_add
      (polyBounded_add polyBounded_id (polyBounded_powBound c d)) eb) (polyBounded_const 1)))
  apply program_poly _ (spec p c d) total poly
  intro w
  obtain ⟨hx,hy⟩ := dec_length w
  let x := (dec w).1
  let y := (dec w).2
  have pairSize : (tpair x y).length≤arg w.length := by simp [tpair,dbl_length,arg,x,y]; omega
  have pe := Nat.le_trans (execB (tpair x y)) (powBound_mono ce de pairSize)
  change (p.result (tpair x y)).2≤_ at pe
  have pc := Nat.le_trans (prepareB x.length) (powBound_mono cp dp hx)
  have cc := powBound_mono c d hx
  change prepareTicks c d x.length+650*(w.length+c*(x.length+1)^d+(p.result (tpair x y)).2+1)≤total w.length
  dsimp [total,x] at *; omega

/-- All cost-model pairing and verifier transport fields use actual binary
TM0 programs. The length formula is the bit-doubling theorem of DER-191. -/
def transport : PairTransport model tpair :=
  ⟨TapePairMap.pmap,TapePairMap.pmap_out,TapePairMap.pmap_poly,guard,guard_out,guard_poly⟩

theorem machine_laws : Nonempty (PairLen tpair) ∧ Nonempty (Projection model tpair) ∧
    Nonempty (PairTransport model tpair) :=
  ⟨⟨fnPairLen⟩,⟨CleanProjection.projection⟩,⟨transport⟩⟩

end OmegaCodex.Computation.TapeWitnessGuard
