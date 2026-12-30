import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Local.LinearAlgebraLimits

namespace SteinbergRankThree.Picard.Local
open GaussianFoundations Lin.Sub Finset

structure Pieces (L : Lin) (G : Type) where
  (top bot : G → L.Sub Unit)
  le (a) : bot a ≤ top a

namespace Pieces

variable {L : Lin} {G : Type} (P : Pieces L G)

def GradedSubquotient (a : G) := (P.top a).group ⧸ (P.bot a).group.addSubgroupOf (P.top a).group

instance (a) : AddCommGroup (P.GradedSubquotient a) := inferInstanceAs (AddCommGroup (_ ⧸ _))

abbrev All := ∀ a, P.GradedSubquotient a

variable {P} {a b d e : G} {m m' : P.GradedSubquotient a} {x x' : Unit → L.M}

def Rep (m : P.GradedSubquotient a) (x : Unit → L.M) : Prop := ∃ h : x ∈ (P.top a).group, QuotientAddGroup.mk ⟨x, h⟩ = m

theorem exists_rep (m : P.GradedSubquotient a) : ∃ x, Rep m x := let ⟨x, h⟩ := QuotientAddGroup.mk_surjective m; ⟨x, x.2, h⟩

theorem exists_of_mem (h : x ∈ P.top a) : ∃ m : P.GradedSubquotient a, Rep m x := ⟨_, h, rfl⟩

theorem Rep.mem (h : Rep m x) : x ∈ P.top a := h.1

theorem Rep.unique (h : Rep m x) (k : Rep m' x) : m = m' := h.2.symm.trans k.2

theorem Rep.zero : Rep (0 : P.GradedSubquotient a) 0 := ⟨zero_mem _, rfl⟩

theorem Rep.add (h : Rep m x) (k : Rep m' x') : Rep (m + m') (x + x') := by
  obtain ⟨h, rfl⟩ := h; obtain ⟨k, rfl⟩ := k; exact ⟨add_mem h k, rfl⟩

theorem Rep.sub (h : Rep m x) (k : Rep m' x') : Rep (m - m') (x - x') := by
  obtain ⟨h, rfl⟩ := h; obtain ⟨k, rfl⟩ := k; exact ⟨sub_mem h k, rfl⟩

theorem Rep.zsmul (h : Rep m x) (k : ℤ) : Rep (k • m) (k • x) := by obtain ⟨h, rfl⟩ := h; exact ⟨zsmul_mem h k, rfl⟩

theorem Rep.sum {ι : Type} {I : Finset ι} {m : ι → P.GradedSubquotient a} {x : ι → Unit → L.M} (h : ∀ i ∈ I, Rep (m i) (x i)) :
    Rep (∑ i ∈ I, m i) (∑ i ∈ I, x i) := by
  induction I using Finset.cons_induction with
  | empty => exact .zero
  | cons i I _ k => rw [sum_cons, sum_cons]; rw [forall_mem_cons] at h; exact h.1.add (k h.2)

theorem rep_zero : Rep (0 : P.GradedSubquotient a) x ↔ x ∈ P.bot a :=
  ⟨fun ⟨h, e⟩ => (QuotientAddGroup.eq_zero_iff (⟨x, h⟩ : (P.top a).group)).1 e,
    fun h => ⟨P.le a h, (QuotientAddGroup.eq_zero_iff _).2 h⟩⟩

theorem Rep.eq_zero (h : Rep m x) : m = 0 ↔ x ∈ P.bot a := ⟨fun e => rep_zero.1 (e ▸ h), fun k => h.unique (rep_zero.2 k)⟩

variable [AddCommGroup G] {φ : AddMonoid.End P.All} {f : G → G → L.Map Unit Unit} {v w : P.All}

def Induces (f : G → G → L.Map Unit Unit) (d : G) (φ : AddMonoid.End P.All) : Prop :=
  ∀ ⦃v : P.All⦄ ⦃a b x⦄, a + d = b → Rep (v a) x → Rep (φ v b) (f a b x)

theorem exists_induces (top : ∀ a b, a + d = b → ∀ x ∈ P.top a, f a b x ∈ P.top b) (bot : ∀ a b, a + d = b → ∀ x ∈ P.bot a, f a b x ∈ P.bot b) :
    ∃ φ, P.Induces f d φ := by
  have h b (m : P.GradedSubquotient (b - d)) : ∃ k : P.GradedSubquotient b, ∀ x, Rep m x → Rep k (f (b - d) b x) := by
    obtain ⟨y, h⟩ := exists_rep m
    obtain ⟨k, r⟩ := exists_of_mem (top _ b (by simp) _ h.mem)
    exact ⟨k, fun x s => by simpa using r.add (rep_zero.2 (bot _ b (by simp) _ ((s.sub h).eq_zero.1 (sub_self _))))⟩
  choose g h using h
  refine ⟨.mk' (fun v b => g b (v (b - d))) fun v w => funext fun b => ?_, fun v a b x e r => ?_⟩
  · obtain ⟨x, r⟩ := exists_rep (v (b - d)); obtain ⟨y, s⟩ := exists_rep (w (b - d))
    exact (h b _ _ (r.add s)).unique (by rw [map_add]; exact (h b _ _ r).add (h b _ _ s))
  · obtain rfl := eq_sub_of_add_eq e; exact h b _ _ r

def HasDeg (φ : AddMonoid.End P.All) (d : G) : Prop :=
  ∀ a b, a + d = b → ∃ R : L.Sub (Unit ⊕ Unit), ∀ (v : P.All) x z, Rep (v a) x → (R.Rel x z ↔ Rep (φ v b) z)

theorem Induces.hasDeg (h : Induces f d φ) : HasDeg φ d := fun a b e => by
  refine ⟨((-f a b).copair 1).preimage (P.bot b), fun v x z r => ?_⟩
  have k : (((-f a b).copair 1).preimage (P.bot b)).Rel x z ↔ z - f a b x ∈ P.bot b := by simp [Lin.Sub.Rel, neg_add_eq_sub]
  exact k.trans ⟨fun m => by simpa using (h e r).add (rep_zero.2 m), fun s => (s.sub (h e r)).eq_zero.1 (sub_self _)⟩

theorem HasDeg.congr (h : HasDeg φ d) (e : a + d = b) (k : v a = w a) : φ v b = φ w b := by
  obtain ⟨R, h⟩ := h a b e; obtain ⟨x, r⟩ := exists_rep (v a); obtain ⟨z, s⟩ := exists_rep (φ v b)
  exact s.unique ((h w x z (k ▸ r)).1 ((h v x z r).2 s))

theorem HasDeg.eq_zero (h : HasDeg φ d) (e : a + d = b) (k : v a = 0) : φ v b = 0 := by rw [h.congr (w := 0) e k, map_zero]; rfl

theorem HasDeg.of_mul {n} {s t : Fin n → AddMonoid.End P.All} (hs : ∀ c, HasDeg (s c) e) (ht : ∀ c, HasDeg (t c) d)
    (inj : ∀ v, (∀ c, s c v = 0) → v = 0) (eq : ∀ c v, s c (φ v) = t c v) : HasDeg φ (d - e) := fun a b k => by
  classical
  choose S hS using fun c => hs c b _ rfl
  choose T hT using fun c => ht c a (b + e) (by rw [← k]; abel)
  refine ⟨(P.top b).comap .snd ⊓ inter fun c => (S c).relSymm.relComp (T c), fun v x z r => ?_⟩
  have i (R : Fin n → L.Sub (Unit ⊕ Unit)) : (inter R).Rel x z ↔ ∀ c, (R c).Rel x z := Lin.Sub.mem_inter
  simp only [rel_inf, rel_comap_snd, i, rel_relComp, rel_relSymm, hT _ v x _ r, ← eq]
  refine ⟨fun ⟨m, h⟩ => ?_, fun h => ⟨h.mem, fun c => (exists_rep _).imp fun u q => ⟨q, (hS c _ _ _ h).2 q⟩⟩⟩
  obtain ⟨m, q⟩ := exists_of_mem m
  suffices (Pi.single b (m - φ v b) : P.All) = 0 by rwa [← sub_eq_zero.1 (Pi.single_eq_zero_iff.1 this)]
  refine inj _ fun c => funext fun g => ?_
  obtain rfl | ne := eq_or_ne g (b + e)
  · obtain ⟨u, h, l⟩ := h c
    rw [(hs c).congr rfl (w := Pi.single b m - φ v) (by simp), map_sub]
    exact sub_eq_zero.2 (((hS c _ _ _ (by simpa using q)).1 l).unique h)
  · exact (hs c).eq_zero (sub_add_cancel g e) (Pi.single_eq_of_ne (mt sub_eq_iff_eq_add.1 ne) _)

end Pieces

end SteinbergRankThree.Picard.Local
