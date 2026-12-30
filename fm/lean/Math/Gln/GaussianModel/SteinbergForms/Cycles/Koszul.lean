import Gln.GaussianModel.SteinbergForms.Cycles.BundleApproximation.PathResolution

noncomputable section
namespace SteinbergForms.Cycle
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι κ n : Type} [MulAction G P] [Fintype ι] [Fintype κ] [Finite n]
  {S : Variety Ω G P} {F : S.Ground} {U : Set Site} {T : Stop Ω G P ι} {l l' : List (Stop Ω G P ι)} {v v' : ℝ} {a : ℕ} {E ξ : Ω.Sub Unit}
  {M : Tuple Ω G P κ} {π : ι → κ} {g : ι → G} {Y : Term Ω G P ι n}
set_option linter.unusedSectionVars false

@[simp] def meets (X : Ω.Sub n) : List (Ω.Sub Unit) → Ω.Sub n
  | [] => ⊥
  | D :: l => X ⊓ D.pow n ⊔ meets X l

theorem meets_mono {X X' : Ω.Sub n} (h : X ≤ X') : ∀ l, meets X l ≤ meets X' l
  | [] => le_rfl
  | _ :: l => sup_le_sup (inf_le_inf_right _ h) (meets_mono h l)

namespace Term

def free (Y : Term Ω G P ι n) : Term Ω G P ι n := ⟨Y.toStop, Y.source, ⊥⟩
def next (Y : Term Ω G P ι n) (T : Stop Ω G P ι) : Term Ω G P ι n := ⟨T, Y.rel, Y.rel ⊓ (Y.edgeDiagonal T.toTuple id 1).pow n⟩

def after (f : Term Ω G P ι n → Term Ω G P ι n) : Term Ω G P ι n → List (Stop Ω G P ι) → ℕ → Term Ω G P ι n
  | Y, l, 0 => (f Y).along l
  | Y, [], _ + 1 => ⟨Y.toStop, ⊥, ⊥⟩
  | Y, T :: l, a + 1 => after f (Y.next T) l a

abbrev syzygy := after (id : Term Ω G P ι n → _)
abbrev piece := after (free : Term Ω G P ι n → _)

def koszul (Y : Term Ω G P ι n) (l : List (Stop Ω G P ι)) : Complex Ω G P ι n :=
  ⟨(Y.along l).toStop, fun a => (Y.piece l a).source, fun a => (Y.piece l a).rel, fun _ => 1⟩

def ends (Y : Term Ω G P ι n) (E ξ : Ω.Sub Unit) : Ω.Sub n := Y.rel ⊓ E.pow n ⊔ Y.top ⊓ ξ.pow n

theorem after_toStop {f} (e : ∀ Y : Term Ω G P ι n, (f Y).toStop = Y.toStop) : (Y.after f l a).toStop = (Y.along l).toStop := by
  fun_induction after with
  | case1 => rw [along_toStop, along_toStop, e]
  | case2 => rfl
  | case3 _ _ _ _ h => rw [h, along_cons, along_toStop, along_toStop]; rfl

theorem after_append {f} (k : a ≤ l.length) : Y.after f (l ++ l') a = (Y.after f l a).along l' := by
  fun_induction after f Y l a <;> simp_all [after]

@[simp] theorem koszul_term : (Y.koszul l).term a = Y.piece l a := by
  simp only [koszul, Complex.term, ← after_toStop (f := free) (a := a) fun _ => rfl]

theorem free_source : (Y.free.along l).source = (Y.along l).source := by
  induction l using List.reverseRec; rfl; simp [along_top]; rfl

theorem piece_source : (Y.piece l a).source = (Y.syzygy l a).source := by
  unfold piece syzygy; fun_induction after free Y l a <;> simp [after, free_source, *]

theorem piece_toStop : (Y.piece l a).toStop = (Y.along l).toStop := after_toStop fun _ => rfl
theorem syzygy_toStop : (Y.syzygy l a).toStop = (Y.along l).toStop := after_toStop fun _ => rfl
theorem piece_top : (Y.piece l a).top = (Y.syzygy l a).top := by rw [top, top, piece_source, piece_toStop, syzygy_toStop]

namespace Valid
variable (h : Y.Valid F U)
include h

theorem free : Y.free.Valid F U := { h with const := ⟨h.const.1, F.const.bot⟩, on_rel := Class.bot _, rel_le := bot_le }

theorem next (s : Y.IsSlim F v') (t : T.IsSlim F v) (d : Disjoint U T.sites) : (Y.next T).Valid F (U ∪ T.sites) :=
  ⟨t.mem, t.fits t, ⟨h.const.2, F.const.inf h.const.2 (F.const.pow (Y.const_starRelations _ _ _ h.mem t.mem (d.mono_left h.sites) h.fits (s.fits t)))⟩,
    Set.subset_union_right, On.mono h.on_rel (Set.subset_sdiff.2 ⟨Set.subset_union_left, d⟩),
    Class.inf _ (On.inl h.on_rel) (Class.pow _ (On.mono (Y.on_path_relations ..) (Set.union_subset_union_left _ h.sites))),
    inf_le_inf_left _ (pow_mono' ((Y.diagonalSum_le_inf ..).trans inf_le_right))⟩

theorem ends_along (s : Y.IsSlim F v) (p : IsPath F v U l) (o : On (U ∪ sitesOf l)ᶜ E) (x : ξ ≤ E) :
    (Y.along l).ends E ξ = Y.rel ⊓ (spaces l ⊓ E).pow n ⊔ meets (Y.top ⊓ (spaces l ⊓ E).pow n) (edges Y.toStop l ++ [ξ]) := by
  induction l generalizing Y U with
  | nil => simp [ends, inf_assoc, ← pow_inf', x]
  | cons T l i =>
    rw [sitesOf_cons, ← Set.union_assoc] at o
    rw [along_cons, i (h.hang s p.1 p.2.1) p.1 p.2.2 o, h.hang_rel_inf (by sites [on_spaces l, p.2.2.disjoint])]
    simp [pow_inf', inf_assoc, sup_assoc]

theorem flat_next (f : Y.Flat (T :: l) E ξ) : (Y.next T).Flat l E ξ := by
  obtain ⟨L, s, d⟩ := f
  refine ⟨L, ?_, d⟩
  rw [Set.insert_subset_iff, Set.image_subset_iff] at s ⊢
  have k {D} (m : D ∈ ξ :: edges Y.toStop (T :: l)) : Y.rel ⊓ (spaces (T :: l) ⊓ E).pow n ⊓ D.pow n ∈ L := by
    simpa only [← inf_assoc (Y.rel ⊓ _) _ (D.pow n), inf_eq_left.2 (inf_le_inf_right _ h.rel_le)] using L.inf_mem s.1 (s.2 m)
  refine ⟨?_, fun D m => ?_⟩
  · refine Set.mem_of_eq_of_mem ?_ (k (D := Y.edgeDiagonal T.toTuple id 1) (by simp))
    have := pow_mono' (n := n) ((Y.diagonalSum_le_inf T.toTuple id 1).trans inf_le_right)
    ext x; simp only [Term.next, spaces_cons, pow_inf', mem_inf]; have := @this x; tauto
  · simpa [pow_inf', inf_assoc, Term.next, top] using k (D := D) (by simp [Term.next] at m ⊢; tauto)

theorem sequence (s : Y.IsSlim F v) (p : IsPath F v U l) (o : On (U ∪ sitesOf l)ᶜ E) (x : ξ ≤ E) (k : a < l.length) :
    (Y.syzygy l a).ends E ξ = (Y.piece l a).ends E ξ ⊔ (Y.piece l (a + 1)).top ⊓ E.pow n ∧ (Y.syzygy l (a + 1)).ends E ξ ≤ (Y.piece l a).ends E ξ ∧
      (Y.Flat l E ξ → (Y.syzygy l (a + 1)).ends E ξ = (Y.piece l (a + 1)).top ⊓ E.pow n ⊓ (Y.piece l a).ends E ξ) := by
  induction l generalizing Y U a with
  | nil => simp at k
  | cons T l i =>
  have o' := o; rw [sitesOf_cons, ← Set.union_assoc] at o'
  have h' := h.next s p.1 p.2.1
  obtain _ | a := a; swap
  · exact (i h' p.1 p.2.2 o' (by simpa using k)).imp_right (.imp_right (· ∘ h.flat_next))
  have t : ((Y.next T).free.along l).top ⊓ E.pow n = Y.rel ⊓ (spaces (T :: l) ⊓ E).pow n := by
    rw [along_top]; simp [top, Term.next, Term.free, pow_inf', inf_assoc]
  have e : ((Y.next T).along l).ends E ξ = meets (Y.rel ⊓ (spaces (T :: l) ⊓ E).pow n) (edges Y.toStop (T :: l) ++ [ξ]) := by
    rw [h'.ends_along p.1 p.2.2 o' x]; simp only [top, Term.next, spaces_cons, pow_inf', inf_assoc, edges, List.cons_append, meets]; congr 1
    have := pow_mono' (n := n) ((Y.diagonalSum_le_inf T.toTuple id 1).trans inf_le_right)
    ext x; simp only [mem_inf]; have := @this x; tauto
  simp only [after, id, t, e, h.ends_along s p o x, h.free.ends_along s p o x]
  rw [show Y.free.rel = ⊥ from rfl, bot_inf_eq, bot_sup_eq]
  refine ⟨sup_comm .., meets_mono (inf_le_inf_right _ h.rel_le) _, fun ⟨L, m, d⟩ => ?_⟩
  rw [Set.insert_subset_iff, Set.image_subset_iff] at m
  have r := inf_eq_left.2 (inf_le_inf_right ((spaces (T :: l) ⊓ E).pow n) h.rel_le)
  suffices ∀ es ⊆ edges Y.toStop (T :: l), meets (Y.top ⊓ (spaces (T :: l) ⊓ E).pow n) (es ++ [ξ]) ∈ L ∧
    meets (Y.rel ⊓ (spaces (T :: l) ⊓ E).pow n) (es ++ [ξ]) = Y.rel ⊓ (spaces (T :: l) ⊓ E).pow n ⊓ meets (Y.top ⊓ (spaces (T :: l) ⊓ E).pow n) (es ++ [ξ]) from
      (this _ (List.Subset.refl _)).2
  intro es q
  induction es with
  | nil => simp only [List.nil_append, meets, sup_bot_eq, ← inf_assoc _ _ (ξ.pow n), r]; exact ⟨m.2 List.mem_cons_self, trivial⟩
  | cons D es j =>
    rw [List.cons_subset] at q
    have c := m.2 (List.mem_cons_of_mem _ q.1)
    exact ⟨L.sup_mem c (j q.2).1, by simp only [List.cons_append, meets, d _ m.1 _ c _ (j q.2).1, (j q.2).2, ← inf_assoc _ _ (D.pow n), r]⟩

theorem after {f} (e : ∀ {Y : Term Ω G P ι n} {U}, Y.Valid F U → (f Y).Valid F U ∧ (f Y).toStop = Y.toStop) (s : Y.IsSlim F v) (p : IsPath F v U l) :
    (Y.after f l a).Valid F (U ∪ sitesOf l) := by
  fun_induction Term.after generalizing U with
  | case1 => exact ((e h).1.along ((e h).2 ▸ s) p).1
  | case2 => exact .mono { h.free with const := ⟨F.const.bot, F.const.bot⟩, on_source := Class.bot _, rel_le := bot_le } Set.subset_union_left
  | case3 _ _ _ _ i => simpa [Set.union_assoc] using i (h.next s p.1 p.2.1) p.1 p.2.2

variable (s : Y.IsSlim F v) (p : IsPath F v U l)
include s p

theorem syzygy : (Y.syzygy l a).Valid F (U ∪ sitesOf l) := h.after (⟨·, rfl⟩) s p
theorem piece : (Y.piece l a).Valid F (U ∪ sitesOf l) := h.after (⟨·.free, rfl⟩) s p

theorem piece_onPath : (Y.piece l a).OnPath F (U ∪ sitesOf l) (Y.toStop :: l) := by
  unfold Term.piece
  fun_induction Term.after generalizing U with
  | case1 Y l => exact ⟨_, _, List.suffix_refl _, Y.source, h.const.1, by rw [sitesOf_cons]; sites [h.on_source, p.disjoint], rfl⟩
  | case2 => exact ⟨_, _, List.suffix_refl _, ⊥, F.const.bot, Class.bot _, rfl⟩
  | case3 _ _ _ _ i =>
    obtain ⟨_, _, k, X, c, o, e⟩ := i (h.next s p.1 p.2.1) p.1 p.2.2
    exact ⟨_, _, k.trans (List.suffix_cons ..), X, c, by simpa only [sitesOf_cons, Set.union_assoc] using o, e⟩

theorem koszul : (Y.koszul l).Valid F (U ∪ sitesOf l) := by
  have q {a} := h.sequence (a := a) s p (Class.top _) bot_le
  simp only [ends, pow_top, pow_bot, inf_top_eq, inf_bot_eq, sup_bot_eq] at q
  have z {a} (k : l.length < a) : (Y.piece l a).top = ⊥ := by
    clear h s p q; unfold Term.piece; fun_induction Term.after <;> simp_all [top]
  have r (a) : (Y.piece l a).rel ⊔ (Y.piece l (a + 1)).top ≤ (Y.syzygy l a).rel := by
    obtain k | k := lt_or_ge a l.length
    · exact (q k).1.ge
    rw [z (by omega)]; clear h s p q z; unfold Term.piece Term.syzygy; fun_induction Term.after Term.free Y l a <;> simp_all [Term.after, Term.free]
  have k (a) : (Y.syzygy l (a + 1)).rel ≤ (Y.piece l a).rel := (lt_or_ge a l.length).elim (q · |>.2.1) fun k =>
    (h.syzygy s p).rel_le.trans (by rw [← piece_top, z (by omega)]; exact bot_le)
  refine ⟨fun a => by simpa using h.piece s p, fun _ => Class.HasMap.one, fun _ => Class.HasMap.one, fun a => ?_, fun a => ?_, fun a => ?_⟩
  · simp only [Term.koszul, Lin.Map.image_one]; clear q z r k
    induction l generalizing Y U a with
    | nil => exact bot_le
    | cons T l i =>
      obtain _ | a := a; swap; exact i (h.next s p.1 p.2.1) p.1 p.2.2 a
      induction l using List.reverseRec; exact h.rel_le
      simp only [Term.after, along_cons, along_append, along_nil, hang_source, along_top]
      exact inf_le_inf_right _ (inf_le_inf_right _ h.rel_le)
  · simpa [Term.koszul] using le_sup_left.trans ((r _).trans (k a))
  · have := le_sup_right.trans ((r _).trans (k a))
    rw [← koszul_term] at this; simpa only [show ∀ a, (Y.koszul l).d a = 1 from fun _ => rfl, Lin.Map.image_one]

theorem koszul_coker (k : a < l.length) : (Y.koszul l).coker a = Y.syzygy l a := by
  have q := (h.sequence s p (Class.top _) bot_le k).1
  simp only [ends, pow_top, pow_bot, inf_top_eq, inf_bot_eq, sup_bot_eq, ← koszul_term] at q
  have : (Y.koszul l).bounds a = (Y.syzygy l a).rel := by rw [q, Complex.bounds, show (Y.koszul l).d a = 1 from rfl, Lin.Map.image_one]; rfl
  rw [Complex.coker, this]; simp only [Term.koszul, piece_source, ← syzygy_toStop (a := a)]

theorem gap_koszul {M : Tuple Ω G P ι} (d : Disjoint (U ∪ sitesOf l) M.sites) (f : Y.Flat l M.space ((Y.along l).edgeDiagonal M id 1)) (k : a + 1 < l.length) :
    (Y.koszul l).gap M (a + 1) = 0 := by
  have q {a} := h.sequence (a := a) s p (On.mono M.on_space d.subset_compl_left) (((Y.along l).diagonalSum_le_inf M id 1).trans inf_le_right)
  have e := ((q (a := a) (by omega)).2.2 f).symm.trans (q k).1
  simp only [← koszul_term] at e
  refine div_eq_zero_iff.2 (.inl (excess_eq_zero₂.2 ?_))
  simp only [Complex.cycles, Complex.bounds, show ∀ a, ((Y.koszul l).hang ⟨M, 0⟩).d a = 1 from fun _ => rfl, Lin.Map.image_one, Lin.Map.preimage_one]
  exact e.le

theorem number_syzygy (d : Disjoint (U ∪ sitesOf l) M.sites) (f : Y.Flat l M.space ((Y.along l).edgeDiagonal M π g)) (k : a < l.length) :
    (Y.syzygy l a).number M π g + (Y.syzygy l (a + 1)).number M π g = (Y.piece l a).number M π g := by
  obtain ⟨e, -, e'⟩ := h.sequence s p (On.mono M.on_space d.subset_compl_left) (((Y.along l).diagonalSum_le_inf M π g).trans inf_le_right) k
  have u (Z : Term Ω G P ι n) : Z.null M π g = Z.ends M.space (Z.edgeDiagonal M π g) := rfl
  have w : (Y.syzygy l a).ends M.space ((Y.along l).edgeDiagonal M π g) ≤ (Y.piece l a).top ⊓ M.space.pow n := by
    rw [piece_top]; unfold ends
    exact sup_le (inf_le_inf_right _ (h.syzygy s p).rel_le) (inf_le_inf_left _ (pow_mono' (((Y.along l).diagonalSum_le_inf M π g).trans inf_le_right)))
  simp only [number, ← add_div, u, syzygy_toStop, piece_toStop, ← piece_top, e' f]; congr 1
  rw [excess_of_ge₂ w, excess_of_ge₂ inf_le_left, excess_of_ge₂ ((le_sup_left.trans e.ge).trans w), e, sup_comm]
  linarith [rk_sup_add_inf ((Y.piece l (a + 1)).top ⊓ M.space.pow n) ((Y.piece l a).ends M.space ((Y.along l).edgeDiagonal M π g))]

theorem number_along (d : Disjoint (U ∪ sitesOf l) M.sites) (f : Y.Flat l M.space ((Y.along l).edgeDiagonal M π g)) (k : a ≤ l.length) : (Y.along l).number M π g =
    ∑ b ∈ .range a, (-1) ^ b * (Y.piece l b).number M π g + (-1) ^ a * (Y.syzygy l a).number M π g := by
  induction a with
  | zero => simp [Term.after]
  | succ a i => rw [i (by omega), Finset.sum_range_succ, ← h.number_syzygy s p d f k]; ring

end Valid
end Term
end SteinbergForms.Cycle
