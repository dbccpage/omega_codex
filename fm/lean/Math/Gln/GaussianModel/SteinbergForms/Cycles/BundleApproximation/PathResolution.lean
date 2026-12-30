import Gln.GaussianModel.SteinbergForms.Cycles.BundleApproximation.ExactnessAlongPaths

noncomputable section
namespace SteinbergForms.Cycle
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Function SteinbergForms.Cycle.Complex
open Lin.Map (mem_image mem_preimage image_le_iff)
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι n : Type} [MulAction G P] [Fintype ι] [Finite n]
  {S : Variety Ω G P} {F : S.Ground} {U V : Set Site} {T : Stop Ω G P ι} {l p : List (Stop Ω G P ι)} {v β δ : ℝ} {j : ℕ}
  {A : Complex Ω G P ι n} {B : Complex Ω G P ι Unit} {g : ℕ → Ω.Map Unit n}
set_option linter.unusedSectionVars false

def Term.OnPath (Y : Term Ω G P ι n) (F : S.Ground) (U : Set Site) (p : List (Stop Ω G P ι)) : Prop :=
  ∃ T l, T :: l <:+ p ∧ ∃ X, F.const X ∧ On (U \ sitesOf (T :: l)) X ∧ Y = (Term.mk T X ⊥).along l

theorem Term.OnPath.mono {Y : Term Ω G P ι n} (h : Y.OnPath F U p) (s : U ⊆ V) : Y.OnPath F V p :=
  have ⟨T, l, k, X, c, o, e⟩ := h; ⟨T, l, k, X, c, On.mono o (Set.sdiff_subset_sdiff_left s), e⟩

theorem Term.OnPath.hang {Y : Term Ω G P ι n} (h : Y.OnPath F U p) (d : Disjoint U T.sites) : (Y.hang T).OnPath F (U ∪ T.sites) (p ++ [T]) := by
  obtain ⟨M, l, ⟨k, rfl⟩, X, c, o, rfl⟩ := h
  exact ⟨M, l ++ [T], ⟨k, by simp⟩, X, c, by simp only [sitesOf_cons, sitesOf_append, sitesOf_nil, Set.union_empty] at o ⊢; sites, by simp⟩

variable (F ι) in
def PathsAreFlat : Prop := ∀ (Y : Term Ω G P ι Unit) U v, Y.Valid F U → Y.IsSlim F v → Y.rel = ⊥ → Y.AllFlat F U

variable (F A B g U j) in
structure Stage : Prop where
  target : A.Valid F U
  source : B.Valid F U
  map : A.IsMap B g F U
  zero : B.source 0 = ⊥
  above (a) : j + 1 < a → B.source a = ⊥
  flat (a) : (A.term a).AllFlat F U
  flat' (a) : (B.term a).AllFlat F U
  exact : ∀ {v l}, IsPath F v U l → ∀ a < j + 2, (A.cone B g).ExactOn a (test A.toStop l)

namespace Stage
variable (s : Stage F U j A B g)
include s

theorem mono (l : U ⊆ V) : Stage F V j A B g :=
  ⟨s.target.mono l, s.source.mono l, s.map.mono l, s.zero, s.above, fun a => (s.flat a).mono l, fun a => (s.flat' a).mono l, fun p => s.exact (p.anti l)⟩

theorem hang (p : IsPath F v U (T :: l)) {a} (k : a < j + 2) : ((A.cone B g).hang T).ExactOn a (test T l) := by
  have e := s.exact (v := 0) (l := []) trivial a k
  rw [test_nil, exactOn_top] at e
  have := (s.map.cone s.target s.source s.zero).step p (Class.bot _) (le_sup_of_le_left e) (fun b i => s.exact p b (i.trans k))
    (cone_passes s.map.stop s.target s.source s.flat s.flat' p)
  rw [bot_inf_eq, sup_bot_eq] at this; exact this

theorem next (free : PathsAreFlat ι F) (w : A.IsSlim F v) (t : T.IsSlim F v) (d : Disjoint U T.sites) {Q} {e : Ω.Map Unit (n ⊕ Unit)} (cq : F.const Q)
    (ce : F.const e.graph) (oq : On U Q) (oe : On U e.graph) (z : e.image Q ≤ (A.cone B g).cycles (j + 2))
    (o : (A.cone B g).cycles (j + 2) ≤ (A.cone B g).bounds (j + 2) ⊔ e.image Q) :
    ∃ B' g', Stage F (U ∪ T.sites) (j + 1) (A.hang T) B' g' ∧ ∀ a, B'.term a = (B.term a).hang T ∨ B'.term a = ⟨T, Q, ⊥⟩ := by
  let e₁ := (Lin.Map.ofMat .fst).comp e; let e₂ := -(Lin.Map.ofMat .snd).comp e
  have he (x) : e x = Sum.elim (e₁ x) (-e₂ x) := by ext (i | i) <;> simp [e₁, e₂]
  let B' : Complex Ω G P ι Unit := ⟨T, update B.top (j + 2) Q, (B.hang T).rel, update B.d (j + 1) e₂⟩
  have a' := s.target.hang w t d; have b' := s.source.hang (s.map.stop ▸ w) t d; have g' := s.map.hang s.target s.source d
  have top {a} (l : j + 1 < a) : B.top a = ⊥ := by simp [Complex.top, s.above a l]
  have rel {a} (l : j + 1 < a) : (B.hang T).rel a = ⊥ := bot_unique ((b'.term a).rel_le.trans (inf_le_left.trans (top l).le))
  have new : B'.term (j + 2) = ⟨T, Q, ⊥⟩ := by simp [B', Complex.term, rel]
  have old {a} (l : a ≠ j + 2) : B'.term a = (B.term a).hang T := by simp only [B', Complex.term, update_of_ne l]; rfl
  have tops {a} (l : a ≠ j + 2) : B'.top a = (B.hang T).top a := congr(Term.top $(old l))
  have tq : B'.top (j + 2) = Q ⊓ T.space.pow _ := congr(Term.top $new)
  have terms (a) : B'.term a = (B.term a).hang T ∨ B'.term a = ⟨T, Q, ⊥⟩ := (ne_or_eq a (j + 2)).imp old fun (h : a = j + 2) => h ▸ new
  have su : U ⊆ (U ∪ T.sites) \ T.sites := Set.subset_sdiff.2 ⟨Set.subset_union_left, d⟩
  have vq : (Term.mk T Q ⊥).Valid F (U ∪ T.sites) := ⟨t.mem, t.fits t, ⟨cq, F.const.bot⟩, Set.subset_union_right, On.mono oq su, Class.bot _, bot_le⟩
  have c₁ {C : Class Ω} (h : C.HasMap e) : C e₁.graph := Class.HasMap.comp (.ofMat _) h
  have c₂ {C : Class Ω} (h : C.HasMap e) : C e₂.graph := Class.HasMap.neg (.comp (.ofMat _) h)
  have cyc {x} (m : x ∈ Q) := (mem_cone_cycles s.map.stop).1 (he x ▸ apply_mem z m)
  have C := s.map.cone s.target s.source s.zero
  have cyc' {x} (m : x ∈ Q ⊓ T.space.pow _) := (mem_cone_cycles (f := g) (a := j) (y := e₁ x) (x := -e₂ x) g'.stop).1 <| by
    have k := mem_cycles.1 (apply_mem z m.1); have r := apply_mem_pow (On.indep oe T.on_space d) m.2
    rw [← he, ← cone_hang s.map.stop]
    exact mem_cycles.2 ⟨⟨k.1, r⟩, le_sup_left (a := (A.cone B g).rel _ ⊓ _) ⟨k.2, apply_mem_pow (On.indep (C.on_d _) T.on_space (d.mono_left Set.sdiff_subset)) r⟩⟩
  refine ⟨B', update g (j + 2) e₁, ⟨a', ⟨fun a => (terms a).elim (· ▸ b'.term a) (· ▸ vq), ?_, ?_, fun a => ?_, fun a => ?_, fun a => ?_⟩,
    ⟨rfl, ?_, ?_, fun a => ?_, fun a => ?_, fun a x m => ?_⟩, by simp [B', Complex.top, s.zero], fun a l => (update_of_ne l.ne' ..).trans (top (by omega)),
    fun a => (s.flat a).hang (s.target.term a) t d, fun a => (terms a).elim (· ▸ (s.flat' a).hang (s.source.term a) t d) (· ▸ free _ _ _ vq t rfl),
    fun {_ l} p a k => ?_⟩, terms⟩
  · exact (forall_update_iff _ fun _ (f : Ω.Map _ _) => F.const f.graph).2 ⟨c₂ ce, fun a _ => b'.const a⟩
  · exact (forall_update_iff _ fun _ (f : Ω.Map _ _) => On _ f.graph).2 ⟨On.mono (c₂ oe) su, fun a _ => b'.on_d a⟩
  · obtain l | rfl | l := lt_trichotomy a (j + 1)
    · simpa (disch := omega) only [B', update_of_ne] using s.source.top a
    · simpa [B'] using image_le_iff.2 fun x m => mem_preimage.2 (neg_mem_iff.1 (cycles_le _ (cyc m).2.1))
    · simp (disch := omega) [B', update_of_ne, top]
  · obtain l | rfl := ne_or_eq a (j + 1)
    · simp only [B', update_of_ne l]; exact b'.rel a
    · simp [B', rel]
  · obtain l | rfl | l := lt_trichotomy a j
    · simp (disch := omega) only [tops]; simp (disch := omega) only [B', update_of_ne]; exact b'.square a
    · rw [tq]; simp (disch := omega) only [B', update_of_ne, update_self, image_le_iff]
      exact fun x m => by simpa [Complex.hang] using (mem_cycles.1 (cyc' m).2.1).2
    · rw [tops (by omega), hang_top, top (by omega)]; simp
  · exact (forall_update_iff _ fun _ (f : Ω.Map _ _) => F.const f.graph).2 ⟨c₁ ce, fun a _ => g'.const a⟩
  · exact (forall_update_iff _ fun _ (f : Ω.Map _ _) => On _ f.graph).2 ⟨On.mono (c₁ oe) su, fun a _ => g'.on_f a⟩
  · obtain l | rfl := ne_or_eq a (j + 2)
    · simp only [B', update_of_ne l]; exact g'.source a
    · simp only [B', update_self]; exact image_le_iff.2 fun x m => mem_preimage.2 (cyc m).1
  · obtain l | rfl := ne_or_eq a (j + 2)
    · rw [update_of_ne l]; exact g'.rel a
    · simp [B', rel]
  · obtain l | rfl | l := lt_trichotomy a (j + 1)
    · simp (disch := omega) only [B', update_of_ne]; exact g'.comm a x (tops (a := a + 1) (by omega) ▸ m)
    · simpa [B', sub_eq_add_neg] using (cyc' (tq ▸ m)).2.2
    · simp [show x = 0 by rw [tops (by omega), hang_top, top (by omega)] at m; simpa using m.1]
  have p := p.cons t d
  set C' := (A.hang T).cone B' (update g (j + 2) e₁)
  have ct {a} (l : a < j + 3) : C'.top a = ((A.cone B g).hang T).top a := by rw [cone_hang s.map.stop, cone_top g'.stop, cone_top (by rfl), tops (by omega)]
  have cr : C'.rel = ((A.cone B g).hang T).rel := by rw [cone_hang s.map.stop]; rfl
  have cd {a} (l : a < j + 2) : C'.d a = ((A.cone B g).hang T).d a := by simp (disch := omega) only [C', B', cone, Complex.hang, update_of_ne]
  have cc : C'.cycles a = ((A.cone B g).hang T).cycles a := by cases a <;> simp (disch := omega) only [cycles, ct, cr, cd]
  obtain k | rfl := Nat.lt_succ_iff_lt_or_eq.1 k
  · rw [ExactOn, cc, cr, cd k, ct (by omega)]; exact s.hang p k
  rw [ExactOn, cc, cr]
  refine (C.step p (Class.HasMap.image oe oq) o (s.exact p) (cone_passes s.map.stop s.target s.source s.flat s.flat' p)).trans ?_
  have i {k} [Finite k] {Z : Ω.Sub k} (z : On U Z) := On.indep z (Class.inf _ (On.inl T.on_space) (on_test T l)) p.disjoint
  rw [sup_assoc, ← image_inf_pow (i oe) (i oq), cone_hang s.map.stop, cone_top g'.stop, cone_top (by rfl), prod_inf_pow, prod_inf_pow]
  refine sup_le_sup_left (sup_le ?_ ?_) _ <;> refine image_le_iff.2 fun w m => mem_preimage.2 (mem_image.2 ?_)
  · obtain ⟨y, x, rfl⟩ := exists_elim w
    obtain rfl : x = 0 := mem_bot.1 ((top (a := j + 2) (by omega)).le (elim_mem.1 m).2.1.1)
    exact ⟨Sum.elim y 0, elim_mem.2 ⟨(elim_mem.1 m).1, zero_mem _⟩, by simp [C', Complex.hang]⟩
  · exact ⟨Sum.elim 0 w, elim_mem.2 ⟨zero_mem _, by erw [tq]; rwa [inf_assoc, ← pow_inf']⟩, by simp [C', B', he]⟩

theorem along (free : PathsAreFlat ι F) (w : A.IsSlim F v) (q : IsPath F v U l) {R : Set Site} (u : U.Countable) (r : R.Countable)
    (d : Disjoint (U ∪ sitesOf l) R) (b : ∀ a, rk (B.top a) ≤ β ∧ (B.term a).OnPath F U p)
    (h : ∀ l', l' <+: l → ∀ a ≤ j + l.length + 1, (A.along l').homology a ≤ δ * rk (spaces l')) (small : β + l.length * δ ≤ 1) :
    ∃ B' g' V, V.Countable ∧ U ∪ sitesOf l ⊆ V ∧ Disjoint V R ∧ Stage F V (j + l.length) (A.along l) B' g' ∧
      ∀ a, rk (B'.top a) ≤ (β + l.length * δ) * rk (spaces l) ∧ (B'.term a).OnPath F V (p ++ l) := by
  induction l generalizing A B g U j p β δ with
  | nil => exact ⟨B, g, U, by simp_all⟩
  | cons T l i =>
  simp only [List.length_cons, Nat.cast_succ, sitesOf_cons, ← Set.union_assoc] at *
  have h₀ : A.homology (j + 2) ≤ δ := by simpa using h [] (by simp) (j + 2) (by omega)
  have pδ : 0 ≤ δ := (exc_nonneg ..).trans h₀
  have pβ : 0 ≤ β := (rk_nonneg _).trans (b 0).1
  have pl : 0 ≤ l.length * δ := by positivity
  have k : (A.cone B g).homology (j + 2) ≤ β + δ := (homology_cone_le s.map.stop).trans (by linarith [(b (j + 1)).1])
  have C := s.map.cone s.target s.source s.zero
  have od (a) : (On U).HasMap ((A.cone B g).d a) := On.mono (C.on_d a) Set.sdiff_subset
  obtain ⟨Q, e, V, c, m, n, cq, ce, oq, oe, rq, z, o⟩ := exists_generators (F := F) (Z := (A.cone B g).cycles (j + 2)) (B := (A.cone B g).bounds (j + 2))
    (F.const.inf (C.term _).const_top (Class.HasMap.preimage (C.const _) (C.term _).const.2))
    (F.const.sup (C.term _).const.2 (Class.HasMap.image (C.const _) (C.term _).const_top)) (Class.inf _ (C.term _).on_top ((od _).preimage (C.term _).on_rel))
    (Class.sup _ (C.term _).on_rel ((od _).image (C.term _).on_top)) (k.trans (by linarith)) u ((countable_sitesOf (T :: l)).union r)
    (q.disjoint.union_right (by sites))
  simp only [sitesOf_cons, Set.disjoint_union_right] at n
  obtain ⟨B', g', s', t⟩ := (s.mono m).next free w q.1 n.1.1 cq ce oq oe z o
  have rs {l'} (h : l' <+: l) : rk (spaces (T :: l')) = rk T.space * rk (spaces l') := by
    obtain ⟨_, rfl⟩ := h
    exact (On.indep (On.inr T.on_space) (on_spaces l') (isPath_append.1 q.2.2).1.disjoint).rk_inf
  have pT := rk_nonneg T.space
  obtain ⟨B'', g'', W, c', m', n', s'', t'⟩ := i (p := p ++ [T]) (β := (β + δ) * rk T.space) (δ := δ * rk T.space) s' q.1
    (q.2.2.off (n.1.2.union_left (q.2.2.disjoint.mono_left Set.subset_union_right))) (c.union T.countable) (by sites [n.2])
    (fun a => by
      change rk (B'.term a).top ≤ _ ∧ _
      obtain e | e := t a <;> rw [e]
      · refine ⟨?_, ((b a).2.mono m).hang n.1.1⟩
        rw [Term.hang_top, rk_inf_pow (On.indep (s.source.term a).on_top T.on_space q.2.1)]; gcongr; exact (b a).1.trans (by linarith)
      · refine ⟨(rk_inf_pow (On.indep oq T.on_space n.1.1)).trans_le (by gcongr; exact rq.trans_le k), T, [], by simp, Q, cq, ?_, rfl⟩
        simp only [sitesOf_cons, sitesOf_nil, Set.union_empty]; sites [n.1.1])
    (fun l' x a y => (h (T :: l') (by simpa) a (by omega)).trans_eq (by rw [rs x, mul_assoc]))
    (by nlinarith [rk_le_one T.space])
  exact ⟨B'', g'', W, c', by grw [m]; exact m', n', by rwa [add_comm _ 1, ← add_assoc], fun a =>
    ⟨(t' a).1.trans_eq (by rw [rs (List.prefix_refl l)]; ring), by simpa using (t' a).2⟩⟩

end Stage
end SteinbergForms.Cycle
