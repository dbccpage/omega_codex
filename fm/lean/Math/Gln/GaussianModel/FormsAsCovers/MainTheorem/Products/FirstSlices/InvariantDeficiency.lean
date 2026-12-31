import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.SummandTotals
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Semistability.ConvexMinimiser
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.RankMonotonicity

set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Filter Topology Order.Ideal Products.Lat Products.Lat.Stage

variable {P ι : Type} [Divisors P] {d k : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E₀ E E' : Stage F} (K : Rounding F.first) {Δ : Deform F}
  {g e : Point} {π π' : ∀ n, Shifted (E.M n) 0} (c : Lat.Copy E E') {I J T : (K.on E).Part} {I' J' : (K.on E').Part} {u ω τ γ : ℝ} {V : ℕ → (K.on E).Part}

theorem fine (E) : (K.family E).IsFine := K.isFine (by simp) E

theorem op (f : E.Endo e) : (K.family E).Op (f.pow K.toMult) := ⟨f, rfl⟩

theorem maps : (c.pow K.toMult).Maps (c.corner.pow K.toMult) (K.family E) (K.family E') := c.maps_family K (by simp)

abbrev copy : Transfer (K.family E) (K.family E') := (maps K c).transfer

theorem sits_of_rows {N A : E.Sub} (h : ∀ n, (N n).1 (F.deg g n) ≤ (A n).1 _) : Sits g (principal N) (principal A) :=
  le_of_tendsto' (tendsto_excess₂ ..) fun n => by rw [term_eq, relLength_eq_zero_of_le (h n), zero_div]

theorem sits_map_of_rows {e'} {u : E.Endo e} {v : E.Endo e'} (h : ∀ N n, (u.push N n).1 (F.deg g n) ≤ (v.push N n).1 _) (I) : Sits g (u.map I) (v.map I) :=
  .of_frequently (frequently_image _ ((Union.eventually_mem I).mono fun N m => (sits_of_rows (h N)).mono le_rfl (principal_le_iff.2 (Union.mem_image _ m))).frequently)

theorem hom_app {n s} (u : Shifted (E.M n) s) {a b : Deg H} (p : IsConvex a.1) (q : IsConvex b.1) (e : a + s = b) : (c.hom u).app a b = c.lim n a b (u.app a b) := by
  subst e; exact c.app u p q

theorem IsProj.copy (h : IsProj π) : IsProj fun n => c.hom (π n) := fun n a p v => by
  rw [hom_app c _ p p (add_zero a), ← LinearMap.comp_apply, ← c.comp p p]; exact congr(c.lim n a a $(LinearMap.ext (h n a p)) v)

theorem breadth_copy (π : ∀ n, Shifted (E.M n) 0) (n) {a : Deg H} (p : IsConvex a.1) : breadth (fun n => c.hom (π n)) n a = breadth π n a := by
  have := c.rank (n := n) (a := fun _ : Unit => a) (b := fun _ : Unit => a) (fun _ _ => ModuleCat.ofHom ((π n).app a a)) (fun _ => p) fun _ => p
  rw [breadth, hom_app c _ p p (add_zero a)]
  exact congr($(mapRank_single _) / _).symm.trans (this.trans congr($(mapRank_single _) / _))

theorem IsLike.copy (h : IsLike E₀ π) : IsLike E₀ fun n => c.hom (π n) := ⟨h.1.copy c, fun n _ p => (breadth_copy c π n p).trans (h.2 n p)⟩

variable {K}

structure Copies (g : Point) (I : (K.on E).Part) (I' : (K.on E').Part) : Prop where
  source : (K.family E).Def g I
  isDef : (K.family E').Def g I'
  tracks : (c.pow K.toMult).Tracks g I I'
  sits : Sits g I' ((c.corner.pow K.toMult).map I' ⊔ (K.family E').bot)

variable {c}

theorem tracks_bot (p : (K.family E).Has g) : (c.pow K.toMult).Tracks g (K.family E).bot (K.family E').bot := .principal ((maps K c).base p)

theorem tracks_top (p : g.Pos) : c.Tracks g ⊤ ⊤ := by simpa only [principal_top] using Lat.Copy.Tracks.principal (c := c) (.top p)

variable (K) in
theorem IsLinear.eq (lin : IsLinear K Δ) {π' : ∀ n, Shifted (E'.M n) 0} {g'} (p : IsProj π) (p' : IsProj π') (h : (K.family E).Has g) (h' : (K.family E').Has g')
    (eq : ∀ n (D : Deg H), IsConvex D.1 → breadth π n (F.deg g n + D) = breadth π' n (F.deg g' n + D)) (u) (slow : g .slow = g' .slow) :
    whole Δ (K.family E) g u (crown K π) = whole Δ (K.family E') g' u (crown K π') := by
  have := lin (κ := Bool) (E := (cond · E E')) (π := (·.casesOn π' π)) (g := (cond · g g')) (s := (cond · 1 (-1))) (·.casesOn p' p) (·.casesOn h' h) (by simp [slow])
    (fun n D k => (Fintype.sum_bool _).trans (show 1 * breadth π n _ + -1 * breadth π' n _ = 0 by rw [one_mul, neg_one_mul]; exact add_neg_eq_zero.2 (eq n D k))) u
  exact add_neg_eq_zero.1 (congr($(one_mul _) + $(neg_one_mul _)).symm.trans ((Fintype.sum_bool _).symm.trans this))

theorem copies_map (h : (K.family E).Def g I) (h' : (K.family E').Def g I') (t : (c.pow K.toMult).Tracks g I I') {f : E.Endo e} (s : f.shift = F.deg e) (z : e .slow = 0) :
    Copies c (g + e) ((f.pow K.toMult).map I ⊔ (K.family E).bot) (((c.endo f).pow K.toMult).map I' ⊔ (K.family E').bot) := by
  refine ⟨h.map z (op K _), h'.map z (op K _), (t.map ((c.takes_endo f).pow K.toMult)).sup (tracks_bot (h.has.add e)), .sup ?_ (.of_le le_rfl)⟩
  refine (sits_map_of_rows (v := ((c.endo f).pow K.toMult).comp (c.corner.pow K.toMult)) (fun N n => ?_) I').mono le_rfl ((Endo.map_comp ..).trans_le ((Endo.gc _).monotone_l le_sup_left))
  have p := F.convex_deg g n
  have q := F.convex_deg (g + e) n
  have eq : F.deg g n + f.shift n = F.deg (g + e) n := by rw [s, F.deg_add]
  rw [Endo.push_comp, (c.isCorner.pow K.toMult).push q]
  refine fun v m => ⟨v, m, funext fun i => ?_⟩
  obtain ⟨w, -, rfl⟩ := (Shifted.map_apply (((c.endo f).pow K.toMult).u n) eq _).le m
  refine ((c.level n).pow_corner _ i).trans (show c.lim n _ _ .id ((c.hom (f.u n)).app _ _ (w i)) = (c.hom (f.u n)).app _ _ (w i) from ?_)
  rw [hom_app c _ p q eq, ← LinearMap.comp_apply, ← c.comp p q]; rfl

theorem def_crown (π) (p : (K.family E).Has g) : (K.family E).Def g (crown K π) := by
  simpa only [add_zero, crown_eq] using (Family.Def.top p).map (u := (proj π).pow K.toMult) rfl (op K _)

variable (c) in
theorem copies_crown (π) (p : (K.family E).Has g) : Copies c g (crown K π) (crown K fun n => c.hom (π n)) := by
  simpa only [add_zero, crown_eq] using! copies_map (c := c) (.top p) (.top p) (tracks_top p.pos)
    (f := proj π) (funext fun n => (F.deg_zero n).symm) rfl

namespace Copies

theorem agree (h : Copies c g I I') : Agree g ((copy K c).map g I) I' := (Agree.of_gap ((maps K c).gap_map h.1 h.3)).trans
  ⟨(h.3.sits (maps K c).corner).sup_le (.of_le (h.2.bot_le (fine ..))), h.4⟩

theorem exc (h : Copies c g I I') (t : (c.pow K.toMult).Tracks g J J') (l : (K.family E').bot ≤ J') : exc g I' J' = exc g I J := by
  rw [(h.agree.symm.trans (.of_gap ((maps K c).gap_map h.1 h.3))).exc (.refl _), excess_sup_bot (.of_le l), h.3.excess_map_corner_eq t (maps K c).corner]

theorem sits_of (h : Copies c g I I') (k : Copies c g J J') (s : Sits g I J) : Sits g I' J' := (h.exc k.3 (k.2.bot_le (fine ..))).trans_le s

theorem of_tracks (h : (K.family E).Def g I) (h' : (K.family E').Def g I') (t : (c.pow K.toMult).Tracks g I I') :
    Copies c g I ((c.corner.pow K.toMult).map I' ⊔ (K.family E').bot) :=
  have k := add_zero g ▸ copies_map h h' t (f := (Scalar.one E).endo) rfl rfl
  ⟨h, k.2, sup_of_le_left (h.bot_le (fine ..)) ▸ (t.corner (maps K c).corner).sup (tracks_bot h.has), k.4⟩

theorem comap (h : Copies c (g + e) J J') (z : e .slow = 0) (p : (K.family E).Has g) (f : E.Endo e) :
    (c.pow K.toMult).Tracks g ((f.pow K.toMult).comap J) (((c.endo f).pow K.toMult).comap J') ∧ (K.family E').bot ≤ ((c.endo f).pow K.toMult).comap J' :=
  ⟨h.3.comap ((c.takes_endo f).pow K.toMult) p.pos, (h.2.comap z (op K (c.endo f)) p).bot_le (fine ..)⟩

theorem kernel {κ : Type} (h : Copies c (g + e) J J') (z : e .slow = 0) (p : (K.family E).Has g) (f : κ → E.Endo e) (s : Finset κ) :
    letI Q := s.inf fun i => ((c.endo (f i)).pow K.toMult).comap J'
    (c.pow K.toMult).Tracks g (s.inf fun i => ((f i).pow K.toMult).comap J) Q ∧ (K.family E').bot ≤ Q := by
  refine ⟨?_, Finset.le_inf fun i _ => (h.comap z p (f i)).2⟩
  induction s using Finset.cons_induction with
  | empty => exact tracks_top p.pos
  | cons i s _ ih => rw [inf_cons, inf_cons]; exact (h.comap z p (f i)).1.inf ih

theorem excess_inf_eq_of_copies {T'} (h : Copies c g T T') (k : Copies c g I I') (t : (c.pow K.toMult).Tracks g J J') (l : (K.family E').bot ≤ J') :
    Stage.exc g (T' ⊓ J') I' = Stage.exc g (T ⊓ J) I := by
  have := h.exc (t.inf k.3) (le_inf l (k.2.bot_le (fine ..)))
  rwa [Stage.excess_inf_right₂, Stage.excess_inf_right₂, h.exc t l, add_right_inj] at this

end Copies

variable (c) in
theorem exists_copies (h : (K.family E).Def g I) : ∃ I', Copies c g I I' := let ⟨_, k, t⟩ := (maps K c).exists_tracks h; ⟨_, .of_tracks h k t⟩

theorem Copies.price (h : Copies c g I I') (k : Copies c g J J') : price (K.family E') g I' J' = price (K.family E) g I J := by
  have span {I I'} (h : Copies c g I I') := (Agree.of_gap ((copy K c).span (e := Dir.one.by 1) rfl rfl rfl h.1)).trans ((h.agree.span _).sup (.refl _))
  exact congr($(h.exc k.3 (k.2.bot_le (fine ..))) + $(((span k).exc (span h)).symm.trans ((copy K c).exc (k.1.span (fine ..) rfl) (h.1.span (fine ..) rfl))))

variable (K Δ) in
def IsLowInEveryCopy (g : Point) (u : ℝ) (I : (K.on E).Part) (τ : ℝ) : Prop := ∀ ⦃E'⦄ (c : Lat.Copy E E'), c.IsPrepared → ∃ I', Copies c g I I' ∧ IsLowSubspace Δ (K.family E') g u I' τ

variable (K Δ) in
def Stays (g : Point) (u : ℝ) (T I : (K.on E).Part) (γ : ℝ) : Prop :=
  ∀ ⦃E'⦄ (c : Lat.Copy E E'), c.IsPrepared → ∃ T' I', Copies c g T T' ∧ Copies c g I I' ∧ Best Δ (K.family E') g u T' I' γ

theorem IsLowInEveryCopy.mono (h : IsLowInEveryCopy K Δ g u I τ) (l : τ ≤ γ) : IsLowInEveryCopy K Δ g u I γ := fun _ c prep => (h c prep).imp fun _ k => ⟨k.1, k.2.mono l⟩

theorem Stays.mono (h : Stays K Δ g u T I τ) (l : τ ≤ γ) : Stays K Δ g u T I γ := fun _ c prep => let ⟨_, _, a, b, k⟩ := h c prep; ⟨_, _, a, b, k.mono l⟩

variable [fits : ∀ E, Δ.Fits (K.family E)]

namespace IsLowInEveryCopy

theorem of_tracks (h : (K.family E).Def g I) (t : (c.pow K.toMult).Tracks g I I') (l : IsLowSubspace Δ (K.family E') g u I' τ) : ∃ I', Copies c g I I' ∧ IsLowSubspace Δ (K.family E') g u I' τ :=
  ⟨_, .of_tracks h l.1 t, add_zero g ▸ l.map (f := c.corner.pow K.toMult) (op K _) rfl⟩

theorem map (h : IsLowInEveryCopy K Δ g u I τ) (f : E.Endo e) (z : e .slow = 0) : IsLowInEveryCopy K Δ (g + e) u ((f.pow K.toMult).map I ⊔ (K.family E).bot) τ := fun _ c prep =>
  let ⟨_, a, l⟩ := h c prep
  of_tracks (a.1.map z (op K _)) ((a.3.map ((c.takes_endo f).pow K.toMult)).sup (tracks_bot (a.1.has.add e))) (l.map (op K _) z)

theorem finsetSup {κ : Type} {I : κ → (K.on E).Part} (p : (K.family E).Has g) (h : ∀ k, IsLowInEveryCopy K Δ g u (I k ⊔ (K.family E).bot) τ) (s : Finset κ) :
    IsLowInEveryCopy K Δ g u (s.sup I ⊔ (K.family E).bot) (#s * τ) := fun _ c prep => by
  induction s using Finset.cons_induction with
  | empty => rw [sup_empty, bot_sup_eq, card_empty, Nat.cast_zero, zero_mul]; exact of_tracks (.bot p) (tracks_bot p) (.bot p)
  | cons k s _ ih =>
    obtain ⟨_, a, x⟩ := h k c prep
    obtain ⟨_, b, y⟩ := ih
    rw [sup_cons, sup_sup_distrib_right, card_cons, Nat.cast_succ, add_one_mul, add_comm]; exact of_tracks (a.1.sup b.1) (a.3.sup b.3) (x.sup y)

theorem near (h : IsLowInEveryCopy K Δ g u I τ) (j : (K.family E).Def g J) (m : u ∈ Set.Icc 0 (steep d)) : IsLowInEveryCopy K Δ g u J (τ + steep d * price (K.family E) g I J) := fun _ c prep =>
  let ⟨_, a, l⟩ := h c prep
  (exists_copies c j).imp fun _ b => ⟨b, a.price b ▸ l.near b.2 m⟩

theorem back (h : IsLowInEveryCopy K Δ (g + e) u I τ) (lin : IsLinear K Δ) (has : (K.family E).Has g) (p : IsProj π) (p' : IsProj π') {f : E.Endo e} (s : f.shift = F.deg e)
    (z : e .slow = 0) (inside : Sits (g + e) I (crown K π')) (onto : Agree (g + e) ((f.pow K.toMult).map (crown K π) ⊔ (K.family E).bot) (crown K π'))
    (eq : ∀ n (a : Deg H), IsConvex a.1 → breadth π n a = breadth π' n (a + F.deg e n)) : IsLowInEveryCopy K Δ g u (crown K π ⊓ (f.pow K.toMult).comap I) τ := fun E' c prep => by
  obtain ⟨I', a, l⟩ := h c prep
  have t := copies_crown c π has
  have t' := copies_crown c π' (has.add e)
  have m := copies_map t.1 t.2 t.3 s z
  refine of_tracks (t.1.inf (.comap z (op K _) has a.1)) (t.3.inf (a.3.comap ((c.takes_endo f).pow K.toMult) has.pos))
    (l.back (op K _) z t.2 (a.sits_of m (inside.trans onto.2)) fun u => ?_)
  rw [value_congr₂ Δ m.2 t'.2 (m.sits_of t' onto.1) (t'.sits_of m onto.2)]
  exact lin.eq K (p.copy c) (p'.copy c) has (has.add e) (fun n D k => by
    rw [breadth_copy c _ _ (convex_add _ n k), breadth_copy c _ _ (convex_add _ n k),
      eq _ _ (convex_add _ n k), F.deg_add, add_right_comm]) u (by simp [z])

end IsLowInEveryCopy

namespace Stays

theorem isLowInEveryCopy_of_stays (h : Stays K Δ g u T I γ) : IsLowInEveryCopy K Δ g u I γ := fun _ c prep => let ⟨_, _, _, a, b⟩ := h c prep; ⟨_, a, b.lows⟩

theorem best (h : Stays K Δ g u T I γ) (prep : c.IsPrepared) : Best Δ (K.family E') g u ((copy K c).map g T) ((copy K c).map g I) γ := by
  obtain ⟨_, _, t, a, b⟩ := h c prep
  exact ⟨(copy K c).isDef a.1, a.agree.1.trans (b.2.trans t.agree.2), fun N n s =>
    (value_congr₂ Δ ((copy K c).isDef a.1) a.2 a.agree.1 a.agree.2 u).trans_le (b.3 n (s.trans t.agree.1))⟩

theorem near (h : Stays K Δ g u T I γ) (j : (K.family E).Def g J) (s : Sits g J T) (m : u ∈ Set.Icc 0 (steep d)) :
    Stays K Δ g u T J (γ + steep d * price (K.family E) g I J) := fun _ c prep =>
  let ⟨_, _, t, a, l⟩ := h c prep
  let ⟨_, b⟩ := exists_copies c j
  ⟨_, _, t, b, a.price b ▸ l.near b.2 (b.sits_of t s) m⟩

theorem embed {κ : Type} {T'} (h : Stays K Δ (g + e) u T' J γ) (low : IsLowInEveryCopy K Δ g u I τ) (t : (K.family E).Def g T) (l : Sits g I T) (z : e .slow = 0)
    (m : u ∈ Set.Icc 0 (steep d)) {f : κ → E.Endo e} (top : ∀ i, Sits g T (((f i).pow K.toMult).comap T')) (keeps : ∀ i, Sits g I (((f i).pow K.toMult).comap J)) (s : Finset κ) :
    Stays K Δ g u T I (#s * γ + steep d * exc g (T ⊓ s.inf fun i => ((f i).pow K.toMult).comap J) I + τ) := fun E' c prep => by
  obtain ⟨U', J', u', j, best⟩ := h c prep
  obtain ⟨I', a, low⟩ := low c prep
  obtain ⟨U, u⟩ := exists_copies c t
  have one {T I U I'} (x : Copies c g T U) (y : Copies c (g + e) I I') i := x.exc (y.comap z t.has (f i)).1 (y.comap z t.has (f i)).2
  refine ⟨U, I', u, a, ?_⟩
  rw [← u.excess_inf_eq_of_copies a (j.kernel z t.has f s).1 (j.kernel z t.has f s).2]
  exact best.embed low u.2 u'.2 (a.sits_of u l) z m (fun i => op K (c.endo (f i))) (fun i => (one u u' i).trans_le (top i)) (fun i => (one a j i).trans_le (keeps i)) s

theorem of_stable_chain (lin : IsLinear K Δ) (has : (K.family E).Has g) (p : IsProj π) (total : k * ω = steep d - (steep d)⁻¹) (zero : Sits g (V 0) (K.family E).bot)
    (mono : ∀ ⦃i j⦄, i ≤ j → j < k → Sits g (V i) (V j)) (h : ∀ j < k, Sits g (V j) (crown K π) ∧ IsLowInEveryCopy K Δ g ((steep d)⁻¹ + j * ω) (V j) τ) :
    0 ≤ slack Δ (K.family E) g ω k (crown K π) V + (k + 1) * τ ∧
      ∀ j < k, Stays K Δ g ((steep d)⁻¹ + j * ω) (crown K π) (V j) (slack Δ (K.family E) g ω k (crown K π) V + (k + 1) * τ) := by
  refine (and_iff_right_of_imp fun h => ?_).2 fun j l E' c prep => ?_
  · obtain ⟨_, c, prep, -⟩ := E.exists_prepared
    obtain ⟨_, _, -, -, b⟩ := h 0 (step_pos total).2 c prep; exact b.lows.nonneg
  choose! U a low using fun j l => (h j l).2 c prep
  have t := copies_crown c π has
  refine ⟨_, _, t, a j l, (IsLowChain.best (V := U) ⟨lows_crown_steep K _ has, ((a 0 l.pos).exc (tracks_bot has) le_rfl).trans_le zero,
    fun i j x y => (a i (x.trans_lt y)).sits_of (a j y) (mono x y), fun j l => (a j l).sits_of t (h j l).1, low⟩ total l).mono ?_⟩
  have := lin.eq K (p.copy c) p has has (fun n D k => breadth_copy c _ _ (convex_add _ n k)) (steep d)⁻¹ rfl
  rw [slack, slack, sum_congr rfl fun j m => t.exc (a j (mem_range.1 m)).3 ((a j (mem_range.1 m)).2.bot_le (fine ..))]
  unfold whole at this; linarith

end Stays

end FormsAsCovers.Summit.Products.First
