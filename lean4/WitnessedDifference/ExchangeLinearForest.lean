import Init

/-! A two-particle exchange sign fixes an orientation of each unordered pair. An edge
makes its endpoints indistinguishable to every third site in that orientation. The
number of incoming orientations supplies a decreasing rank for finding path endpoints. -/
namespace WitnessedDifference.ExchangeLinearForest

structure Graph (n : Nat) where
  edge : Fin n → Fin n → Bool
  symm : ∀ x y, edge x y = edge y x
  loopless : ∀ x, edge x x = false

variable {n : Nat}
abbrev Site (n : Nat) := Fin n
abbrev Config (n : Nat) := Site n × Site n

def basis (x z : Site n) : Config n := if x < z then (x,z) else (z,x)

def sign (b : Bool) : Int := if b then -1 else 1

/-- Each shared site specifies the spectator. Exchanging sorted positions reverses the
off-diagonal sign. The graph is simple, so no distinct hopping terms coincide. -/
def entry (G : Graph n) (p q : Config n) : Int :=
  if p.1 = q.1 then (if G.edge p.2 q.2 then -1 else 0)
  else if p.2 = q.2 then (if G.edge p.1 q.1 then -1 else 0)
  else if p.1 = q.2 then (if G.edge p.2 q.1 then 1 else 0)
  else if p.2 = q.1 then (if G.edge p.1 q.2 then 1 else 0) else 0

def Rephasable (G : Graph n) := ∃ g : Config n → Bool, ∀ p q,
  p.1 < p.2 → q.1 < q.2 → entry G p q ≠ 0 → sign (g p) * entry G p q * sign (g q) = -1

/-- Each component has a coordinate starting at zero, without gaps; adjacency is
exactly consecutive position in the same component. Singletons have position zero. -/
def LinearForest (G : Graph n) := ∃ (root : Site n → Site n) (pos : Site n → Nat),
  (∀ x y, root x = root y → pos x = pos y → x = y) ∧
  (∀ x y, G.edge x y = true ↔ root x = root y ∧ (pos x+1 = pos y ∨ pos y+1 = pos x)) ∧
  ∀ v, 0 < pos v → ∃ u, root u = root v ∧ pos u+1 = pos v

structure Stable (G : Graph n) (o : Site n → Site n → Bool) : Prop where
  self : ∀ x, o x x = false
  flip : ∀ x y, x ≠ y → o x y = !(o y x)
  move : ∀ x y z, G.edge x y = true → x ≠ z → y ≠ z → o x z = o y z

theorem edge_ne (G : Graph n) {x y} (e : G.edge x y = true) : x ≠ y := by
  rintro rfl
  rw [G.loopless] at e
  contradiction

def orient (g : Config n → Bool) (x z : Site n) : Bool :=
  if x=z then false else if x<z then g (x,z) else !(g (z,x))

theorem ordered_basis (x z : Site n) (ne : x ≠ z) : (basis x z).1 < (basis x z).2 := by
  unfold basis
  split
  · assumption
  · rename_i hx
    have vne : x.val ≠ z.val := fun eq => ne (Fin.ext eq)
    change ¬ x.val < z.val at hx
    change z.val < x.val
    omega

theorem hop_entry (G : Graph n) (x y z : Site n) (e : G.edge x y = true)
    (hx : x ≠ z) (hy : y ≠ z) :
    entry G (basis x z) (basis y z) = if decide (x < z) = decide (y < z) then -1 else 1 := by
  have ne := edge_ne G e
  by_cases a : x < z <;> by_cases b : y < z <;>
    simp [basis, entry, a, b, ne, hx, Ne.symm hy, e]

theorem sign_transport (g : Config n → Bool) (x y z : Site n) (hx : x ≠ z) (hy : y ≠ z) :
    (sign (g (basis x z)) * (if decide (x<z) = decide (y<z) then -1 else 1) *
      sign (g (basis y z)) = -1) ↔ orient g x z = orient g y z := by
  have bits (a b u v : Bool) :
      (sign u * (if a = b then -1 else 1) * sign v = -1) ↔
        (if a then u else !u) = (if b then v else !v) := by
    cases a <;> cases b <;> cases u <;> cases v <;> decide
  rw [bits]
  by_cases a : x < z <;> by_cases b : y < z <;>
    simp [basis, orient, hx, hy, a, b]

theorem stable_of_rephasable (G : Graph n) (h : Rephasable G) :
    ∃ o, Stable G o := by
  obtain ⟨g, hg⟩ := h
  refine ⟨orient g, ⟨fun x => by simp [orient], ?_, ?_⟩⟩
  · intro x y ne
    by_cases hxy : x < y
    · have hyx := Fin.lt_asymm hxy
      simp [orient, ne, Ne.symm ne, hxy, hyx]
    · have vne : x.val ≠ y.val := fun eq => ne (Fin.ext eq)
      change ¬ x.val < y.val at hxy
      have hyx : y.val < x.val := by omega
      change y < x at hyx
      change ¬ x < y at hxy
      simp [orient, ne, Ne.symm ne, hxy, hyx]
  · intro x y z e hx hy
    apply (sign_transport g x y z hx hy).mp
    have he := hop_entry G x y z e hx hy
    have nz : entry G (basis x z) (basis y z) ≠ 0 := by rw [he]; split <;> decide
    have hc := hg _ _ (ordered_basis _ _ hx) (ordered_basis _ _ hy) nz
    rwa [he] at hc

theorem rephasable_of_stable (G : Graph n) (o) (h : Stable G o) : Rephasable G := by
  let g (p : Config n) := o p.1 p.2
  have eq (x z : Site n) (ne : x ≠ z) : orient g x z = o x z := by
    by_cases a : x < z
    · simp [orient, g, ne, a]
    · simpa [orient, g, ne, a] using (h.flip x z ne).symm
  have hop (x y z : Site n) (e : G.edge x y = true) (hx : x ≠ z) (hy : y ≠ z) :
      sign (g (basis x z)) * entry G (basis x z) (basis y z) * sign (g (basis y z)) = -1 := by
    rw [hop_entry G x y z e hx hy]
    exact (sign_transport g x y z hx hy).mpr ((eq x z hx).trans ((h.move x y z e hx hy).trans (eq y z hy).symm))
  refine ⟨g, ?_⟩
  rintro ⟨a,b⟩ ⟨c,d⟩ hab hcd nz
  change a < b at hab
  change c < d at hcd
  have ab := Fin.ne_of_lt hab
  have cd := Fin.ne_of_lt hcd
  have ba := Fin.lt_asymm hab
  have dc := Fin.lt_asymm hcd
  by_cases ac : a=c
  · subst c
    have e : G.edge b d = true := by
      cases he : G.edge b d <;> simp_all [entry]
    simpa [basis, ba, dc] using hop b d a e ab.symm cd.symm
  · by_cases bd : b=d
    · subst d
      have e : G.edge a c = true := by
        cases he : G.edge a c <;> simp_all [entry]
      simpa [basis, hab, hcd] using hop a c b e ab cd
    · by_cases ad : a=d
      · subst d
        have e : G.edge b c = true := by
          cases he : G.edge b c <;> simp_all [entry]
        simpa [basis, ba, hcd] using hop b c a e ab.symm cd
      · by_cases bc : b=c
        · subst c
          have e : G.edge a d = true := by
            cases he : G.edge a d <;> simp_all [entry]
          simpa [basis, hab, dc] using hop a d b e ab cd.symm
        · exact False.elim (nz (by simp [entry, ac, bd, ad, bc]))

def predOf (G : Graph n) (o : Site n → Site n → Bool) (v : Site n) : Option (Site n) :=
  (List.finRange n).find? (fun u => G.edge u v && o u v)

def rank (o : Site n → Site n → Bool) (v : Site n) : Nat :=
  (List.finRange n).countP (fun w => o w v)

theorem unique_in {G : Graph n} {o} (s : Stable G o) {u w v}
    (eu : G.edge u v = true) (ew : G.edge w v = true) (hu : o u v = true)
    (hw : o w v = true) : u = w := by
  by_cases h : u = w
  · exact h
  · have uv := edge_ne G eu
    have wv := edge_ne G ew
    have h1 := s.move u v w eu h wv.symm
    have h2 := s.move w v u ew (Ne.symm h) uv.symm
    rw [s.flip v w wv.symm, hw] at h1
    rw [s.flip v u uv.symm, hu] at h2
    rw [s.flip u w h, h2] at h1
    contradiction

theorem unique_out {G : Graph n} {o} (s : Stable G o) {u v w}
    (ev : G.edge u v = true) (ew : G.edge u w = true) (hv : o u v = true)
    (hw : o u w = true) : v = w := by
  let rev (a b : Site n) := o b a
  have sr : Stable G rev := by
    refine ⟨s.self, fun a b h => s.flip b a h.symm, ?_⟩
    intro a b c e ha hb
    exact (s.flip c a ha.symm).trans ((congrArg Bool.not (s.move a b c e ha hb)).trans (s.flip c b hb.symm).symm)
  exact unique_in sr (by rwa [G.symm]) (by rwa [G.symm]) hv hw

theorem pred_spec {G : Graph n} {o} (s : Stable G o) {u v} :
    predOf G o v = some u ↔ G.edge u v = true ∧ o u v = true := by
  constructor
  · intro h
    exact Bool.and_eq_true_iff.mp (List.find?_some (p := fun a => G.edge a v && o a v) h)
  · rintro ⟨e,h⟩
    cases hp : predOf G o v with
    | none =>
      have hf := List.find?_eq_none.mp hp u (List.mem_finRange u)
      simp [e,h] at hf
    | some w =>
      have hw := Bool.and_eq_true_iff.mp (List.find?_some (p := fun a => G.edge a v && o a v) hp)
      rw [unique_in s hw.1 e hw.2 h]

theorem add_vote {α : Type} [DecidableEq α] (u : α) (p q : α → Bool)
    (hp : p u = false) (hq : q u = true) (same : ∀ w, w ≠ u → q w = p w) (l : List α) :
    l.countP q = l.countP p + l.countP (· == u) := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    by_cases e : w = u
    · subst w
      simp [hp, hq, ih, Nat.add_assoc]
    · simp [List.countP_cons, same w e, e, ih]
      split <;> omega

theorem advances {G : Graph n} {o} (s : Stable G o) {u v}
    (e : G.edge u v = true) (hu : o u v = true) : rank o v = rank o u + 1 := by
  have ne := edge_ne G e
  have same (w : Site n) (hw : w ≠ u) : o w v = o w u := by
    by_cases wv : w = v
    · subst w
      rw [s.self, s.flip v u ne.symm, hu]
      rfl
    · rw [s.flip w v wv, s.flip w u hw, s.move u v w e (Ne.symm hw) (Ne.symm wv)]
  have one : (List.finRange n).countP (· == u) = 1 := by
    rw [← List.count_eq_countP]
    rw [(List.nodup_finRange n).count, if_pos (List.mem_finRange u)]
  unfold rank
  rw [add_vote u (fun w => o w u) (fun w => o w v) (s.self u) hu same, one]

def chartFuel (G : Graph n) (o : Site n → Site n → Bool) : Nat → Site n → Site n × Nat
  | 0, v => (v,0)
  | k+1, v => match predOf G o v with
    | none => (v,0)
    | some u => let p := chartFuel G o k u; (p.1,p.2+1)

def chart (G : Graph n) (o : Site n → Site n → Bool) (v : Site n) :=
  chartFuel G o (rank o v) v

theorem chart_step {G : Graph n} {o} (s : Stable G o) {u v}
    (e : G.edge u v = true) (hu : o u v = true) :
    chart G o v = ((chart G o u).1,(chart G o u).2+1) := by
  have p := (pred_spec s).mpr ⟨e,hu⟩
  unfold chart
  rw [advances s e hu, chartFuel, p]

theorem chart_cases {G : Graph n} {o} (s : Stable G o) (v : Site n) :
    chart G o v = (v,0) ∨ ∃ u, G.edge u v = true ∧ o u v = true ∧
      chart G o v = ((chart G o u).1,(chart G o u).2+1) := by
  cases hp : predOf G o v with
  | none =>
    left
    unfold chart
    cases rank o v <;> simp [chartFuel, hp]
  | some u =>
    obtain ⟨e,h⟩ := (pred_spec s).mp hp
    exact Or.inr ⟨u,e,h,chart_step s e h⟩

theorem chart_injective {G : Graph n} {o} (s : Stable G o) (k : Nat) (u v : Site n)
    (hu : (chart G o u).2 = k) (same : chart G o u = chart G o v) : u = v := by
  induction k generalizing u v with
  | zero =>
    rcases chart_cases s u with a | ⟨p,_,_,a⟩
    · rcases chart_cases s v with b | ⟨q,_,_,b⟩
      · exact congrArg Prod.fst ((a.symm.trans same).trans b)
      · have hh := congrArg Prod.snd (same.trans b)
        exact False.elim (Nat.succ_ne_zero _ (hh.symm.trans hu))
    · exact False.elim (Nat.succ_ne_zero _ ((congrArg Prod.snd a).symm.trans hu))
  | succ k ih =>
    rcases chart_cases s u with a | ⟨p,ep,hp,a⟩
    · exact False.elim (Nat.succ_ne_zero _ (hu.symm.trans (congrArg Prod.snd a)))
    · rcases chart_cases s v with b | ⟨q,eq,hq,b⟩
      · have hh := congrArg Prod.snd (same.trans b)
        exact False.elim (Nat.succ_ne_zero _ (hu.symm.trans hh))
      · have roots := congrArg Prod.fst ((a.symm.trans same).trans b)
        have depths := congrArg Prod.snd ((a.symm.trans same).trans b)
        have dk := congrArg Prod.snd a
        change (chart G o u).2 = (chart G o p).2+1 at dk
        have pq := ih p q (Nat.succ.inj (dk.symm.trans hu)) (Prod.ext roots (Nat.succ.inj depths))
        subst q
        exact unique_out s ep eq hp hq

theorem forest_of_stable (G : Graph n) (o) (s : Stable G o) : LinearForest G := by
  let r (v : Site n) := (chart G o v).1
  let d (v : Site n) := (chart G o v).2
  have inject (u v : Site n) (hr : r u = r v) (hd : d u = d v) : u=v :=
    chart_injective s _ _ _ rfl (Prod.ext hr hd)
  have predecessor (v : Site n) (hv : 0 < d v) :
      ∃ u, G.edge u v = true ∧ r u = r v ∧ d u+1 = d v := by
    rcases chart_cases s v with h | ⟨u,e,_,h⟩
    · change 0 < (chart G o v).2 at hv
      rw [h] at hv; contradiction
    · exact ⟨u,e,(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩
  have prev_edge (u v : Site n) (hr : r u=r v) (hd : d u+1=d v) : G.edge u v = true := by
    obtain ⟨w,e,rw',dw⟩ := predecessor v (by omega)
    exact (inject u w (hr.trans rw'.symm) (by omega)) ▸ e
  refine ⟨r,d,inject,?_,?_⟩
  · intro u v
    constructor
    · intro e
      by_cases h : o u v = true
      · have ch := chart_step s e h
        exact ⟨(congrArg Prod.fst ch).symm, Or.inl (congrArg Prod.snd ch).symm⟩
      · have hv : o v u = true := by rw [s.flip v u (edge_ne G e).symm]; cases he : o u v <;> simp_all
        have ch := chart_step s (u := v) (v := u) (by rwa [G.symm]) hv
        have er := congrArg Prod.fst ch
        exact ⟨er, Or.inr (congrArg Prod.snd ch).symm⟩
    · rintro ⟨hr,hd | hd⟩
      · exact prev_edge _ _ hr hd
      · rw [G.symm]; exact prev_edge _ _ hr.symm hd
  · intro v hv
    obtain ⟨u,_,hu⟩ := predecessor v hv
    exact ⟨u,hu⟩

theorem stable_of_forest (G : Graph n) (h : LinearForest G) : ∃ o, Stable G o := by
  obtain ⟨r,d,inj,edges,_⟩ := h
  let o (x y : Site n) := decide ((r x).val < (r y).val ∨ ((r x).val = (r y).val ∧ d x < d y))
  have diff (x y : Site n) (ne : x ≠ y) (eq : (r x).val = (r y).val) : d x ≠ d y :=
    fun e => ne (inj x y (Fin.ext eq) e)
  refine ⟨o, ⟨fun x => by simp [o], ?_, ?_⟩⟩
  · intro x y ne
    by_cases less : (r x).val < (r y).val
    · have gt := Nat.lt_asymm less
      simp [o, less, gt, Nat.ne_of_lt less, Nat.ne_of_gt less]
    · by_cases more : (r y).val < (r x).val
      · simp [o, less, more, Nat.ne_of_lt more, Nat.ne_of_gt more]
      · have eq : (r x).val = (r y).val := by omega
        have hd := diff x y ne eq
        by_cases dx : d x < d y
        · simp [o, eq, dx, Nat.lt_asymm dx]
        · have dy : d y < d x := by omega
          simp [o, eq, dx, dy]
  · intro x y z e hx hy
    obtain ⟨hr,hd⟩ := (edges x y).mp e
    have he := congrArg Fin.val hr
    by_cases eq : (r y).val = (r z).val
    · have dx := diff x z hx (he.trans eq)
      have dy := diff y z hy eq
      simp only [o, he, eq, Nat.lt_irrefl, true_and, false_or, decide_eq_decide]
      constructor <;> intro hlt <;> omega
    · simp [o, he, eq]

/-- Finite simple graphs of any size, with diagonal signs on the sorted two-site basis. -/
theorem exchange_iff_linear_forest (G : Graph n) : Rephasable G ↔ LinearForest G := by
  constructor
  · intro h
    obtain ⟨o,s⟩ := stable_of_rephasable G h
    exact forest_of_stable G o s
  · intro h
    obtain ⟨o,s⟩ := stable_of_forest G h
    exact rephasable_of_stable G o s

end WitnessedDifference.ExchangeLinearForest
