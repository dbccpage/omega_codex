import Gln.GaussianModel.RationalPoints.Elliptic.GroupLaw.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Variety Function
variable {k : Type} [Field k] [Ground k] {X X' : Type} [Variety k X] [Variety k X'] {β : Type*} {d : Idx X →₀ ℕ} {f g : X → k} {p : X}

variable (X) in
def general : Filter X := countableGenerate {s | ∃ d f, IsForm d f ∧ (∃ p, f p ≠ 0) ∧ s = {q : X | f q ≠ 0}}

def near (p : X) : Filter X := countableGenerate {s | ∃ d f, IsForm d f ∧ f p ≠ 0 ∧ s = {q : X | f q ≠ 0}}

def ZDense (D : Set X) : Prop := ∀ ⦃d f⦄, IsForm d f → (∀ q ∈ D, f q = 0) → ∀ q : X, f q = 0

instance : CountableInterFilter (general X) := inferInstanceAs (CountableInterFilter (countableGenerate _))
instance : CountableInterFilter (near p) := inferInstanceAs (CountableInterFilter (countableGenerate _))

omit [Ground k] in
theorem _root_.GaussianFoundations.Points.IsForm.general (h : IsForm d f) (n : f p ≠ 0) : ∀ᶠ q in general X, f q ≠ 0 :=
  CountableGenerateSets.basic ⟨d, f, h, ⟨p, n⟩, rfl⟩

omit [Ground k] in
theorem _root_.GaussianFoundations.Points.IsForm.near (h : IsForm d f) (n : f p ≠ 0) : ∀ᶠ q in near p, f q ≠ 0 := CountableGenerateSets.basic ⟨d, f, h, n, rfl⟩

omit [Ground k] in
theorem le_general {l : Filter X} [CountableInterFilter l] (h : ∀ {d f p}, IsForm d f → f p ≠ 0 → ∀ᶠ q in l, f q ≠ 0) : l ≤ general X :=
  le_countableGenerate_iff_of_countableInterFilter.2 fun _ ⟨_, _, a, ⟨_, n⟩, e⟩ => e ▸ h a n

omit [Ground k] in
theorem le_near {l : Filter X} [CountableInterFilter l] (h : ∀ {d f}, IsForm d f → f p ≠ 0 → ∀ᶠ q in l, f q ≠ 0) : l ≤ near p :=
  le_countableGenerate_iff_of_countableInterFilter.2 fun _ ⟨_, _, a, n, e⟩ => e ▸ h a n

theorem general_le_near (p : X) : general X ≤ near p := le_near IsForm.general
theorem pure_le_near (p : X) : pure p ≤ near p := by rw [← principal_singleton]; exact le_near fun _ n => by simpa using n
theorem _root_.Filter.Eventually.self_of_near {P : X → Prop} (h : ∀ᶠ q in near p, P q) : P p := pure_le_near p h
theorem _root_.Filter.Eventually.general_of_near {P : X → Prop} (h : ∀ᶠ q in near p, P q) : ∀ᶠ q in general X, P q := general_le_near p h

theorem _root_.Filter.Eventually.near {P : X → Prop} (h : ∀ᶠ q in general X, P q) : ∀ᶠ p in general X, ∀ᶠ q in near p, P q := by
  obtain ⟨S, g, c, l⟩ := mem_countableGenerate_iff.1 h
  filter_upwards [show ⋂₀ S ∈ general X from mem_countableGenerate_iff.2 ⟨S, g, c, le_rfl⟩] with p m
  exact mem_countableGenerate_iff.2 ⟨S, fun s hs => let ⟨d, f, a, _, e⟩ := g hs; ⟨d, f, a, by simpa [e] using m s hs, e⟩, c, l⟩

instance [Uncountable k] : Uncountable (M k) := Surjective.uncountable (f := (pen · 1)) fun x : k =>
  let ⟨y, h⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 - x) two_pos; ⟨.mk x y h, rfl⟩

instance [Uncountable k] : (general X).NeBot := forall_mem_nonempty_iff_neBot.1 fun s h => by
  classical
  have := Fintype.ofFinite (Idx X)
  obtain ⟨S, g, c, l⟩ := mem_countableGenerate_iff.1 h
  have := c.to_subtype
  choose d f a n e using fun t : S => g t.2
  have (T : Finset (Idx X)) : ∃ p : Idx X → M k, ∀ t, ∃ q, f t (proj.symm q) ≠ 0 ∧ ∀ j ∈ T, q j = p j := by
    induction T using Finset.induction with
    | empty => exact ⟨0, fun t => let ⟨q, h⟩ := n t; ⟨proj q, by simpa⟩⟩
    | insert j T _ ih =>
      choose p q h e using ih
      obtain ⟨u, hu⟩ : (⋃ t, {u | ¬f t (proj.symm (update (q t) j u)) ≠ 0})ᶜ.Nonempty := Set.nonempty_compl.2 fun z =>
        Set.not_countable_univ (z ▸ Set.countable_iUnion fun t => (eventually_cofinite.1 ((a t).eventually_update_ne_zero (h t) j)).countable)
      exact ⟨update p j u, fun t => ⟨update (q t) j u, fun z => hu (Set.mem_iUnion.2 ⟨t, not_not.2 z⟩), fun i m => by have := e t i; grind⟩⟩
  obtain ⟨p, h⟩ := this .univ
  refine ⟨proj.symm p, l fun t m => ?_⟩
  obtain ⟨q, n, h⟩ := h ⟨t, m⟩
  obtain rfl : q = p := funext fun j => h j (by simp)
  exact (e ⟨t, m⟩).ge n

theorem general_ne (u : M k) : ∀ᶠ s in general (M k), s ≠ u := by
  have h : IsForm (X := M k) (.single () 1) fun s => pen u 1 * pen s 0 - pen u 0 * pen s 1 :=
    ((IsForm.pen (X := M k) () 0).const_mul _).sub ((IsForm.pen (X := M k) () 1).const_mul _)
  obtain ⟨p, n⟩ : ∃ s : M k, pen u 1 * pen s 0 - pen u 0 * pen s 1 ≠ 0 := by
    rcases u with _ | _
    exacts [⟨.mk 0 0 (by simp), show (1 : k) * 1 - 0 * 0 ≠ 0 by simp⟩, ⟨0, show _ * 0 - (1 : k) * 1 ≠ 0 by simp⟩]
  exact (h.general n).mono fun s n e => n (by rw [e]; ring)

theorem general_notMem {S : Set (M k)} (h : S.Countable) : ∀ᶠ s in general (M k), s ∉ S :=
  ((eventually_countable_ball h).2 fun u _ => general_ne u).mono fun s h m => h s m rfl

theorem general_le_cofinite : general (M k) ≤ cofinite := le_cofinite_iff_eventually_ne.2 general_ne

instance instCountableInterFilterCocountable_gaussianModel_3 : CountableInterFilter (cocountable : Filter β) := ⟨fun S c h => by
  rw [mem_cocountable, Set.sInter_eq_biInter, Set.compl_iInter₂]; exact c.biUnion fun s m => mem_cocountable.1 (h s m)⟩

theorem general_curve : general (M k) = cocountable :=
  le_antisymm (fun _ h => by simpa using general_notMem (mem_cocountable.1 h)) <|
    le_general fun h n => mem_cocountable.2 (Set.Finite.countable (h.eventually_ne_zero n))

theorem zDense_of_frequently {P : X → Prop} (h : ∃ᶠ q in general X, P q) : ZDense {q | P q} := fun _ _ a z _ =>
  by_contra fun n => (h.and_eventually (a.general n)).exists.elim fun q h => h.2 (z q h.1)

theorem zDense_of_infinite {D : Set (M k)} (h : D.Infinite) : ZDense D := fun _ _ a z _ =>
  by_contra fun n => (h.frequently_cofinite.and_eventually (a.eventually_ne_zero n)).exists.elim fun q h => h.2 (z q h.1)

theorem ZDense.mono {D D' : Set X} (h : ZDense D) (l : D ⊆ D') : ZDense D' := fun _ _ a z => h a fun q m => z q (l m)

theorem ZDense.nonempty {D : Set X} (h : ZDense D) : D.Nonempty :=
  by_contra fun n => one_ne_zero (h (.const (1 : k)) (fun q m => (n ⟨q, m⟩).elim) (Variety.nonempty X).some)

theorem ZDense.inter {D : Set X} (h : ZDense D) (a : IsForm d f) (n : f p ≠ 0) : ZDense {q ∈ D | f q ≠ 0} := fun _ _ b z =>
  b.eq_zero_of_open a n fun q m => (mul_eq_zero.1 (h (a.mul b) (fun q m => by by_cases f q = 0 <;> simp_all) q)).resolve_left m

variable {φ : X' → X} {z : X'}

theorem _root_.GaussianFoundations.Points.Morphism.exists_forms (h : Morphism φ) (z : X') (a : IsForm d f) (b : IsForm d g) :
    ∃ (m : X' → k) (e : _), m z ≠ 0 ∧ (IsForm e fun q => m q * f (φ q)) ∧ IsForm e fun q => m q * g (φ q) := by
  have := Fintype.ofFinite (Idx X)
  let u (q : X) : (Idx X → Fin 2) ⊕ Bool → k := Sum.elim (fun c => ∏ j, pen (proj q j) (c j) ^ d j) (bif · then f q else g q)
  have n (q : X) : u q ≠ 0 := by
    choose c e using fun j => exists_pencil_eq_one (proj q j)
    exact fun z => by simpa [u, e] using congrFun z (.inl c)
  have hu : Homog u := ⟨d, by
    rintro (c | _ | _)
    exacts [(IsForm.prod fun j _ => (IsForm.pen j (c j)).pow (d j)).cast (by simp), b, a]⟩
  obtain ⟨N, m, v, hv, e⟩ := (h.pull (.span hu n)).exists_span.exists
  choose c hc using fun i q => Submodule.mem_span_singleton.1 ((e q).ge (Submodule.subset_span ⟨i, rfl⟩))
  beta_reduce at hc
  obtain ⟨i, hi⟩ : ∃ i, c i z ≠ 0 := by
    by_contra! o
    exact n (φ z) (Submodule.span_singleton_eq_bot.1 ((e z).trans (Submodule.span_eq_bot.2 (by simp [← hc, o]))))
  exact ⟨c i, _, hi, (hv i (.inr true)).congr (by simp [← hc, u]), (hv i (.inr false)).congr (by simp [← hc, u])⟩

theorem _root_.GaussianFoundations.Points.Morphism.near (h : Morphism φ) (z : X') : Tendsto φ (near z) (near (φ z)) := le_near fun a n =>
  let ⟨_, _, m, b, _⟩ := h.exists_forms z a a; (b.near (mul_ne_zero m n)).mono fun _ => right_ne_zero_of_mul

theorem _root_.Filter.Eventually.slide {P : X → Prop} (h : ∀ᶠ q in general X, P q) :
    ∀ᶠ p in general X, ∀ {X' : Type} [Variety k X'] {φ : X' → X}, Morphism φ → ∀ z, φ z = p → ∀ᶠ q in general X', P (φ q) :=
  h.near.mono fun _ h _ _ _ m z e => ((m.near z).eventually (e ▸ h)).general_of_near

theorem _root_.GaussianFoundations.Points.Morphism.general [Uncountable k] (h : Morphism φ) (s : Surjective φ) : Tendsto φ (general X') (general X) :=
  fun _ m => let ⟨p, a⟩ := (Eventually.slide m).exists; (s p).elim (a h)

theorem general_fst [Uncountable k] : Tendsto Prod.fst (general (X × X')) (general X) :=
  have := Variety.nonempty X'; Morphism.general (by fun_prop) Prod.fst_surjective

theorem general_snd [Uncountable k] : Tendsto Prod.snd (general (X × X')) (general X') :=
  have := Variety.nonempty X; Morphism.general (by fun_prop) Prod.snd_surjective

theorem _root_.Filter.Eventually.fubini [Uncountable k] {P : X × X' → Prop} (h : ∀ᶠ q in general (X × X'), P q) :
    ∀ᶠ p in general X, ∀ᶠ q in general X', P (p, q) := by
  obtain ⟨⟨p, q⟩, h⟩ := h.slide.slide.exists
  filter_upwards [h (φ := fun p : X => (p, q)) (by fun_prop) p rfl] with p h using h (φ := fun q : X' => (p, q)) (by fun_prop) q rfl

@[fun_prop] def RegularAt (f : X → k) (p : X) : Prop := ∃ d b, IsForm d b ∧ b p ≠ 0 ∧ IsForm d fun q => b q * f q

namespace RegularAt

@[fun_prop] protected theorem const (c : k) : RegularAt (fun _ => c) p := ⟨0, _, .const 1, one_ne_zero, .const _⟩

@[fun_prop] protected theorem add (h : RegularAt f p) (h' : RegularAt g p) : RegularAt (fun q => f q + g q) p :=
  let ⟨_, _, a, n, b⟩ := h; let ⟨_, _, a', n', b'⟩ := h'
  ⟨_, _, a.mul a', mul_ne_zero n n', ((b.mul a').add (a.mul b')).congr fun _ => by ring⟩

@[fun_prop] protected theorem mul (h : RegularAt f p) (h' : RegularAt g p) : RegularAt (fun q => f q * g q) p :=
  let ⟨_, _, a, n, b⟩ := h; let ⟨_, _, a', n', b'⟩ := h'; ⟨_, _, a.mul a', mul_ne_zero n n', (b.mul b').congr fun _ => by ring⟩

@[fun_prop] protected theorem neg (h : RegularAt f p) : RegularAt (fun q => -f q) p := by simpa using (RegularAt.const (-1)).mul h

@[fun_prop] protected theorem sub (h : RegularAt f p) (h' : RegularAt g p) : RegularAt (fun q => f q - g q) p := by
  simpa [sub_eq_add_neg] using h.add h'.neg

@[fun_prop] protected theorem sum (s : Finset β) {f : β → X → k} (h : ∀ b ∈ s, RegularAt (f b) p) : RegularAt (fun q => ∑ b ∈ s, f b q) p := by
  simpa [← Finset.sum_apply] using Finset.sum_induction f (RegularAt · p) (fun _ _ => .add) (.const 0) h

@[fun_prop] protected theorem prod (s : Finset β) {f : β → X → k} (h : ∀ b ∈ s, RegularAt (f b) p) : RegularAt (fun q => ∏ b ∈ s, f b q) p := by
  simpa [← Finset.prod_apply] using Finset.prod_induction f (RegularAt · p) (fun _ _ => .mul) (.const 1) h

@[fun_prop] protected theorem pow (h : RegularAt f p) (n : ℕ) : RegularAt (fun q => f q ^ n) p := by
  simpa using RegularAt.prod (.range n) fun _ _ => h

@[fun_prop] protected theorem ite (c : Prop) [Decidable c] (h : RegularAt f p) (h' : RegularAt g p) : RegularAt (fun q => if c then f q else g q) p := by
  by_cases e : c <;> simpa [e]

theorem of_forms (a : IsForm d f) (b : IsForm d g) (n : g p ≠ 0) : RegularAt (fun q => f q / g q) p :=
  ⟨_, _, b.mul b, mul_ne_zero n n, (a.mul b).congr fun q => by by_cases g q = 0 <;> [simp [*]; field_simp]⟩

@[fun_prop] protected theorem inv (h : RegularAt f p) (z : f p ≠ 0) : RegularAt (fun q => (f q)⁻¹) p :=
  let ⟨_, _, a, n, b⟩ := h; ⟨_, _, b.mul b, by simp [*], (a.mul b).congr fun q => by by_cases f q = 0 <;> [simp [*]; field_simp]⟩

@[fun_prop] protected theorem div (h : RegularAt f p) (h' : RegularAt g p) (z : g p ≠ 0) : RegularAt (fun q => f q / g q) p := by
  simpa [div_eq_mul_inv] using h.mul (h'.inv z)

protected theorem comp (h : RegularAt f (φ z)) (m : Morphism φ) : RegularAt (fun q => f (φ q)) z :=
  let ⟨_, _, a, n, b⟩ := h; let ⟨_, _, n', a, b⟩ := m.exists_forms z a b; ⟨_, _, a, mul_ne_zero n' n, b.congr fun _ => by ring⟩

protected theorem near (h : RegularAt f p) : ∀ᶠ q in near p, RegularAt f q := let ⟨_, _, a, n, b⟩ := h; (a.near n).mono fun _ n => ⟨_, _, a, n, b⟩

protected theorem general (h : RegularAt f p) : ∀ᶠ q in general X, RegularAt f q := h.near.general_of_near

theorem ne_zero (h : RegularAt f p) (z : f p ≠ 0) : ∀ᶠ q in near p, f q ≠ 0 :=
  let ⟨_, _, _, n, b⟩ := h; (b.near (mul_ne_zero n z)).mono fun _ => right_ne_zero_of_mul

theorem exists_common [Finite β] {f : β → X → k} (h : ∀ i, RegularAt (f i) p) : ∃ d b, IsForm d b ∧ b p ≠ 0 ∧ ∀ i, IsForm d fun q => b q * f i q := by
  classical
  have := Fintype.ofFinite β
  choose d b a n c using h
  refine ⟨_, _, IsForm.prod (s := .univ) fun i _ => a i, Finset.prod_ne_zero_iff.2 fun i _ => n i, fun i => ?_⟩
  refine (IsForm.prod (f := fun j q => b j q * if j = i then f j q else 1) fun j _ => ?_).congr fun q => by rw [Finset.prod_mul_distrib]; simp
  by_cases e : j = i <;> simp [e, a, c]

end RegularAt

theorem regularAt_x {u : M k} (n : u ≠ 0) : RegularAt (fun s : M k => pen s 1 / pen s 0) u :=
  .of_forms (IsForm.pen (X := M k) () 1) (IsForm.pen (X := M k) () 0) (by rcases u with _ | _; exacts [(n rfl).elim, by simp [pen]])

end GaussianFoundations.Points.Construction
