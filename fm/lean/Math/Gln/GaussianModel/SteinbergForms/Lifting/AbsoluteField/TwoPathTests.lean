import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.Helly
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps
import Gln.GaussianModel.SteinbergForms.Cycles.SheafComplexes

noncomputable section

namespace SteinbergForms.Lifting.Field
open Topology Finset Function GaussianFoundations Maass
open Filter hiding curry
open RankTwoForms (ValuedField)
open SteinbergForms.Cycle (Distributes)
open GaussianFoundations.Galois (SitedFieldEmbedding)

variable {n : ℕ} [NeZero n] {K k : Lin} [Tensor K] [ValuedField K] {ι κ I : Type} {S T U V M : Set Site} {𝒰 : Ultrafilter I} {x y z : ℝ} {R : Factors n K κ} {w : κ → ℝ}
  {P Q Z Z' : I → Family K κ} {l : Filter I}

namespace Factors

theorem Test.exists_has (h : R.Test l w S P x) (r : R.Regular l w) [Fintype ι] [DecidableEq ι] {u : ι → κ} (inj : Injective u)
    (all : ∀ c ∉ Set.range u, Disjoint S (R.get c).sites) : ∃ Q : I → Family K ι, (R.comap u inj).Has l Q (x * ∏ i, w (u i)) ∧ (∀ i a, On S (Q i a)) ∧
      (fun i d => Q i (d ∘ Prod.map u id)) = P := by
  obtain @⟨_, _, _, v, k, P, x, has, c, sub, off, o⟩ := h
  obtain ⟨f, rfl⟩ : ∃ f, v = u ∘ f := Set.range_subset_range_iff_exists_comp.1 (Set.range_subset_iff.2 fun i => by_contra fun z =>
    (r.nonempty _).ne_empty ((all _ z).eq_bot_of_ge (sub i)))
  exact ⟨_, Has.idle (R := R.comap u inj) (f := f) (inj := k.of_comp) (w <| u ·) has c sub (fun c z => off _ fun ⟨i, e⟩ => z ⟨i, inj e⟩) o
    (r.top (u ∘ Subtype.val) (inj.comp Subtype.val_injective)), fun _ _ => o .., rfl⟩

variable (R 𝒰 w) in
def Reg (S : Set Site) (P : I → Family K κ) : Prop := ∃ x, R.Test (𝒰 : Filter I) w S P x

variable (R) in
def Plain (S : Set Site) : Prop := ∀ c, Disjoint S (R.get c).sites

theorem Reg.lies (h : R.Reg 𝒰 w S P) (i d) : On S (P i d) := h.elim fun _ h => h.lies i d

theorem reg_const {X : I → K.Sub Unit} (c : S.Countable) (p : R.Plain S) (o : ∀ i, On S (X i)) : R.Reg 𝒰 w S fun i _ => X i :=
  ⟨_, test_const ((ultra 𝒰 fun _ => K).tendsto_rk X) c p o⟩

variable (r : R.Regular (𝒰 : Filter I) w)
include r

theorem Reg.mono (h : R.Reg 𝒰 w S P) (k : R.Reg 𝒰 w T Q) (l : S ⊆ T) : R.Reg 𝒰 w T P := by
  obtain ⟨_, u, inj, -, c, sub, off, -⟩ := k
  refine h.imp fun x h => ?_
  obtain ⟨P, has, o, rfl⟩ := h.exists_has r inj fun c z => (off c z).mono_left l
  exact ⟨u, inj, has, c, sub, off, fun _ _ => On.mono (o ..) l⟩

theorem Reg.sup (h : R.Reg 𝒰 w S P) (k : R.Reg 𝒰 w S Q) (m : R.Reg 𝒰 w S (P ⊓ Q)) : R.Reg 𝒰 w S (P ⊔ Q) := by
  obtain ⟨⟨y, k⟩, z, m⟩ := And.intro k m
  obtain ⟨x, @⟨_, _, _, u, inj, P, _, a, c, sub, off, o⟩⟩ := h
  obtain ⟨Q, b, p, rfl⟩ := k.exists_has r inj off
  obtain ⟨Z, h, -, e⟩ := m.exists_has r inj off
  obtain rfl : Z = P ⊓ Q := funext fun i => funext ((inj.prodMap injective_id).surjective_comp_right.forall.2 (congrFun₂ e i))
  exact ⟨x + y - z, .mk (P := P ⊔ Q) u inj (by rw [sub_mul, add_mul]; exact (a.inf_iff_sup b).1 h) c sub off fun _ _ => Class.sup _ (o ..) (p ..)⟩

theorem Reg.apart : R.Reg 𝒰 w S P → R.Reg 𝒰 w T Q → Disjoint S T → R.Reg 𝒰 w (S ∪ T) (P ⊓ Q) := fun ⟨_, h⟩ ⟨_, k⟩ d => ⟨_, (h.apart k r d).1⟩

omit r in
theorem sup_inf_indep {α : Type} (s : Finset α) {X : α → K.Sub Unit} {E} (o : ∀ a ∈ s, On S (X a)) (p : On T E) (d : Disjoint S T) : s.sup X ⊓ E = s.sup (X · ⊓ E) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ h =>
    rw [forall_mem_cons] at o
    rw [sup_cons, sup_cons, ← h o.2]
    exact Indep.sup_inf (On.indep o.1 p d) (On.indep (sup_induction (Class.bot _) (fun _ a _ => Class.sup _ a) o.2) p d)

omit r in
variable (R 𝒰 w) in
structure Quot (S : Set Site) (Z : I → Family K κ) (s : Finset (I → Family K κ)) : Prop where
  top : R.Reg 𝒰 w S Z
  rel : R.Reg 𝒰 w S (s.sup (Z ⊓ ·))
  lies : ∀ P ∈ s, ∀ i d, On S (P i d)

open Classical in
theorem Quot.apart {s t} (h : R.Quot 𝒰 w S Z s) (k : R.Quot 𝒰 w T Z' t) (d : Disjoint S T) : R.Quot 𝒰 w (S ∪ T) (Z ⊓ Z') (s ∪ t) := by
  have e {S T Z Z' s} (h : R.Quot 𝒰 w S Z s) (k : R.Reg 𝒰 w T Z') (d : Disjoint S T) : s.sup (Z ⊓ Z' ⊓ ·) = s.sup (Z ⊓ ·) ⊓ Z' := funext₂ fun i a => by
    simp only [Finset.sup_apply, Pi.inf_apply, inf_right_comm _ (Z' i a)]
    exact (sup_inf_indep s (fun _ m => Class.inf _ (h.top.lies ..) (h.lies _ m ..)) (k.lies ..) d).symm
  refine ⟨h.top.apart r k.top d, ?_, forall_mem_union.2 ⟨fun _ m _ _ => On.inl (h.lies _ m ..), fun _ m _ _ => On.inr (k.lies _ m ..)⟩⟩
  rw [sup_union, e h k.top d, inf_comm Z, e k h.top d.symm, inf_comm _ Z]
  refine (h.rel.apart r k.top d).sup r (h.top.apart r k.rel d) ?_
  rw [inf_inf_inf_comm, inf_eq_left.2 (Finset.sup_le fun _ _ => inf_le_left : s.sup (Z ⊓ ·) ≤ Z), inf_eq_right.2 (Finset.sup_le fun _ _ => inf_le_left : t.sup (Z' ⊓ ·) ≤ Z')]
  exact h.rel.apart r k.rel d

variable [Countable I]

omit r in
variable (𝒰) in
def limit {α : Type} : LatticeHom (I → α → K.Sub Unit) (α → (FieldUltrapower 𝒰 K).Sub Unit) :=
  ⟨⟨fun P d => ulim 𝒰 (P · d), fun _ _ => funext fun _ => ultralimit_sup ..⟩, fun _ _ => funext fun _ => ultralimit_inf ..⟩

theorem reg_closure (s : Finset (I → Family K κ)) (d : Distributes (limit 𝒰 '' (s : Set (I → Family K κ))))
    (base : ∀ t ⊆ s, #t ≤ n + 1 → R.Reg 𝒰 w S (t.sup id)) :
    ∀ P ∈ latticeClosure (s : Set _), R.Reg 𝒰 w S P := by
  classical
  obtain ⟨_, _, @⟨ι, _, _, u, inj, -, -, -, c, sub, off, -⟩⟩ : ∃ P, R.Reg 𝒰 w S P := ⟨_, base ∅ (by simp) (by simp)⟩
  let up : LatticeHom ((R.comap u inj).submoduleSequences I) (I → Family K κ) := ⟨⟨fun P i d => P.1 i (d ∘ Prod.map u id), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have onto := (inj.prodMap (injective_id (α := Fin 2))).surjective_comp_right (γ := ℕ)
  have one : Injective up := fun _ _ e => Subtype.ext (funext fun i => funext (onto.forall.2 (congrFun₂ e i)))
  have down {P} : R.Reg 𝒰 w S P → ∃ Q, up Q = P ∧ (R.comap u inj).Beyond 𝒰 0 Q.1 := fun ⟨_, h⟩ =>
    let ⟨Q, h, _, e⟩ := h.exists_has r inj off; ⟨⟨Q, h.stable⟩, e, beyond_zero.2 h.out.defect⟩
  have gen P (m : P ∈ s) : R.Reg 𝒰 w S P := by simpa using base {P} (by simpa)
  intro P m
  have o : ∀ i d, On S (P i d) := latticeClosure_min (t := {P : I → Family K κ | ∀ i d, On S (P i d)}) (fun P m => (gen P m).lies)
    ⟨fun _ a _ b _ _ => Class.sup _ (a ..) (b ..), fun _ a _ b _ _ => Class.inf _ (a ..) (b ..)⟩ m
  obtain ⟨s, rfl⟩ : ∃ t : Finset _, t.image up = s := subset_set_image_iff (s := .univ).1 (fun P m => (down (gen P m)).imp (by simp +contextual)) |>.imp fun _ => And.right
  rw [coe_image, ← image_latticeClosure _ _ (map_sup up) (map_inf up)] at m
  obtain ⟨P, m, rfl⟩ := m
  obtain ⟨L, le, d⟩ := d
  obtain ⟨x, h⟩ := exists_has P.2 <| (graded (𝒰 := 𝒰)).helly_hom ((limit 𝒰).comp up) (fun {p P Q} e h => by
    replace e : ∀ a, ulim 𝒰 (P.1 · a) = ulim 𝒰 (Q.1 · a) := onto.forall.2 (congrFun e)
    exact (beyond_congr (P ⊓ Q).2 Q.2 inf_le_right fun a => ultralimit_le_iff.1 (by simp [e])).1
      ((beyond_congr (P ⊓ Q).2 P.2 inf_le_left fun a => ultralimit_le_iff.1 (by simp [e])).2 h)) s L (fun _ m => le ⟨_, mem_image_of_mem _ m, rfl⟩) d (fun t l z c => by
    obtain ⟨Q, e, h⟩ := down (base _ (image_subset_image l) (card_image_le.trans c))
    rwa [← one (e.trans (by rw [map_finset_sup', sup'_eq_sup, sup_image]; rfl) : up Q = up (t.sup' z id))]) P m
  exact ⟨x / ∏ i, w (u i), u, inj, by rwa [div_mul_cancel_of_imp fun z => h.eq_zero (z ▸ r.top u inj)], c, sub, off, fun i => onto.forall.2 (o i)⟩

omit r [Countable I] in
def Const (S : Set Site) (P : I → Family K κ) : Prop := ∀ i, On S (P i 0) ∧ ∀ d, P i d = P i 0

omit r [Countable I] in
open Classical in
variable (R 𝒰 w) in
def Side (S M : Set Site) (Z : I → Family K κ) (s : Finset (I → Family K κ)) : Prop := S.Countable ∧ ∀ t ⊆ s, #t ≤ n + 1 →
  ∃ U ⊆ S, R.Plain (S \ U) ∧ ∃ Z₁ Z₂, Z = Z₁ ⊓ Z₂ ∧ Const (S \ U) Z₂ ∧ ∃ u ⊆ t, R.Quot 𝒰 w U Z₁ u ∧ ∀ P ∈ t, P ∉ u → Const (S \ U ∪ M) P

open Classical in
theorem Side.quot {s t A} (h : R.Side 𝒰 w S M Z s) (k : R.Side 𝒰 w T M Z' t) (d : Disjoint S T) (e : Disjoint (S ∪ T) M) (c : M.Countable) (p : R.Plain M) (a : Const M A)
    {u} (l : u ⊆ s ∪ t) (few : #u ≤ n + 1) : R.Quot 𝒰 w (S ∪ T ∪ M) (Z ⊓ A ⊓ Z') u := by
  obtain ⟨U, sub, pl, Z₁, Z₂, rfl, z, u₁, le, q, rest⟩ := h.2 (u ∩ s) inter_subset_right ((card_le_card inter_subset_left).trans few)
  obtain ⟨V, sub', pl', Z₃, Z₄, rfl, z', u₂, le', q', rest'⟩ := k.2 (u ∩ t) inter_subset_right ((card_le_card inter_subset_left).trans few)
  have reg {P} (o : Const (S \ U ∪ T \ V ∪ M) P) : R.Reg 𝒰 w (S \ U ∪ T \ V ∪ M) P := by
    rw [funext₂ fun i => (o i).2]
    exact reg_const (((h.1.mono Set.sdiff_subset).union (k.1.mono Set.sdiff_subset)).union c) (fun c => ((pl c).union_left (pl' c)).union_left (p c)) fun i => (o i).1
  have up {W} {P : I → Family K κ} (o : Const W P) (l : W ⊆ S \ U ∪ T \ V ∪ M) : Const (S \ U ∪ T \ V ∪ M) P := fun i => ⟨On.mono (o i).1 l, (o i).2⟩
  have inf {W} {P Q : I → Family K κ} (a : Const W P) (b : Const W Q) : Const W (P ⊓ Q) := fun i => ⟨Class.inf _ (a i).1 (b i).1, fun d => congr($((a i).2 d) ⊓ $((b i).2 d))⟩
  have top := inf (inf (up z (by grind)) (up z' (by grind))) (up a le_sup_right)
  have all P (m : P ∈ u \ (u₁ ∪ u₂)) : Const (S \ U ∪ T \ V ∪ M) P := by
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at m
    exact (mem_union.1 (l m.1)).elim (fun n => up (rest P (mem_inter.2 ⟨m.1, n⟩) m.2.1) (by grind)) fun n => up (rest' P (mem_inter.2 ⟨m.1, n⟩) m.2.2) (by grind)
  have := (q.apart r q' (d.mono sub sub')).apart r (t := u \ (u₁ ∪ u₂)) ⟨reg top, reg (sup_induction (fun _ => ⟨Class.bot _, fun _ => rfl⟩)
    (fun _ a _ b i => ⟨Class.sup _ (a i).1 (b i).1, fun d => congr($((a i).2 d) ⊔ $((b i).2 d))⟩) fun P m => inf top (all P m)),
      fun P m i d => (all P m i).2 d ▸ (all P m i).1⟩ (by clear * - d e sub sub'; simp only [Set.disjoint_left] at *; grind)
  rw [union_sdiff_of_subset (union_subset (le.trans inter_subset_left) (le'.trans inter_subset_left))] at this
  convert this using 1
  exacts [by clear * - sub sub'; grind, by ac_rfl]

end Factors

variable (𝒰 R w) in
structure Values (F : Lin) [Ranked F] where
  Φ : (I → Family K κ) → F.Sub Unit
  rk_eq {S : Set Site} {P : I → Family K κ} {x : ℝ} : R.Test (𝒰 : Filter I) w S P x → rk (Φ P) = x
  pair {S : Set Site} {P Q : I → Family K κ} : R.Reg 𝒰 w S P → R.Reg 𝒰 w S Q → R.Reg 𝒰 w S (P ⊓ Q) → R.Reg 𝒰 w S (P ⊔ Q) →
    Φ (P ⊓ Q) = Φ P ⊓ Φ Q ∧ Φ (P ⊔ Q) = Φ P ⊔ Φ Q

namespace Values
open Factors
variable [Countable I] {F : Lin} [Ranked F] (L : Values 𝒰 R w F) (r : R.Regular (𝒰 : Filter I) w)
include r

theorem map_pair (h : R.Reg 𝒰 w S P) (k : R.Reg 𝒰 w S Q) (m : R.Reg 𝒰 w S (P ⊓ Q)) : L.Φ (P ⊓ Q) = L.Φ P ⊓ L.Φ Q ∧ L.Φ (P ⊔ Q) = L.Φ P ⊔ L.Φ Q :=
  L.pair h k m (h.sup r k m)

theorem mono (h : R.Reg 𝒰 w S P) (k : R.Reg 𝒰 w S Q) (l : limit 𝒰 P ≤ limit 𝒰 Q) : L.Φ P ≤ L.Φ Q := by
  obtain ⟨x, p⟩ := id h
  have m : R.Test (𝒰 : Filter I) w S (P ⊓ Q) x := by
    obtain @⟨_, _, _, u, inj, P, _, a, c, sub, off, o⟩ := p
    obtain ⟨Q, b, p, rfl⟩ := k.elim fun _ k => (k.exists_has r inj off).imp fun _ h => And.intro h.1.stable h.2
    refine .mk (P := P ⊓ Q) u inj ((has_congr (fun i => (a.stable i).inf (b i)) a.stable inf_le_left ?_).2 a) c sub off fun _ _ => Class.inf _ (o ..) (p ..)
    exact (inj.prodMap injective_id).surjective_comp_right.forall.2 fun d => ultralimit_le_iff.1 (by simpa using! l d)
  have e := (L.map_pair r h k ⟨x, m⟩).1
  exact inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left (by rw [← e, L.rk_eq m, L.rk_eq p]))

theorem distributes {s : Set (I → Family K κ)} (h : ∀ P ∈ latticeClosure s, R.Reg 𝒰 w S P) : Distributes (limit 𝒰 '' s) → Distributes (L.Φ '' s) := by
  rintro ⟨D, le, d⟩
  have c := isSublattice_latticeClosure (s := s)
  have e {P Q} a b := L.map_pair r (h P a) (h Q b) (h _ (c.2 a b))
  have m : latticeClosure s ⊆ limit 𝒰 ⁻¹' D := latticeClosure_min (Set.image_subset_iff.1 le) (D.isSublattice.preimage _)
  refine ⟨⟨L.Φ '' latticeClosure s, ?_, ?_⟩, Set.image_mono subset_latticeClosure, ?_⟩ <;> rintro _ ⟨P, p, rfl⟩ _ ⟨Q, q, rfl⟩
  exacts [⟨_, c.1 p q, (e p q).2⟩, ⟨_, c.2 p q, (e p q).1⟩, by
    rintro _ ⟨Z, z, rfl⟩
    rw [← (e q z).2, ← (e p (c.1 q z)).1, ← (e p q).1, ← (e p z).1, ← (e (c.2 p q) (c.2 p z)).2]
    have a := h _ (c.2 p (c.1 q z)); have b := h _ (c.1 (c.2 p q) (c.2 p z))
    exact (L.mono r a b (by simp only [InfHomClass.map_inf, SupHomClass.map_sup, d _ (m p) _ (m q) _ (m z), le_rfl])).antisymm (L.mono r b a (OrderHomClass.mono _ le_inf_sup))]

theorem map_sup {s : Finset (I → Family K κ)} (h : ∀ P ∈ latticeClosure (s : Set _), R.Reg 𝒰 w S P) (z : s.Nonempty) : L.Φ (s.sup id) = s.sup L.Φ := by
  have c := isSublattice_latticeClosure (s := (s : Set (I → Family K κ)))
  suffices ∀ t : Finset _, t.Nonempty → t ⊆ s → t.sup id ∈ latticeClosure (s : Set _) ∧ L.Φ (t.sup id) = t.sup L.Φ from (this s z le_rfl).2
  intro t z
  induction z using Finset.Nonempty.cons_induction with
  | singleton P => simpa using fun m : P ∈ s => subset_latticeClosure (mem_coe.2 m)
  | cons P t _ _ k =>
    simp only [cons_subset, sup_cons]
    exact fun ⟨m, l⟩ => have m := subset_latticeClosure (mem_coe.2 m)
      ⟨c.1 m (k l).1, (k l).2 ▸ (L.map_pair r (h _ m) (h _ (k l).1) (h _ (c.2 m (k l).1))).2⟩

end Values
end SteinbergForms.Lifting.Field
