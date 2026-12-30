import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.SmallNumbers
import Gln.Reciprocity.FontaineMazur.Traces.Uniform

noncomputable section

open Function Set Real FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Fine.Scale

variable {I J : Type*} (S : Scale I) {Ω Ω' α β γ A B C D : I → Type}

structure HasSmallRange (f : ∀ i, Ω i → α i) : Prop where
  finite : ∀ i, (range (f i)).Finite
  small : S.Small fun i => logRange (f i)

def Determines (Z : ∀ i, Ω i → α i) (W : ∀ i, Ω i → β i) : Prop :=
  ∃ (γ : I → Type) (c : ∀ i, Ω i → γ i), S.HasSmallRange c ∧ ∀ i x y, c i x = c i y → Z i x = Z i y → W i x = W i y

variable [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] [∀ i, AddCommGroup (C i)] [∀ i, AddCommGroup (D i)]

structure Close (f g : ∀ i, Ω i → A i) : Prop where
  few : S.HasSmallRange fun i x => f i x - g i x

structure IsAlmostHom (θ : ∀ i, A i → B i) : Prop where
  close_add : S.Close (fun i (x : A i × A i) => θ i (x.1 + x.2)) fun i x => θ i x.1 + θ i x.2

variable {S}

section Few

variable {f : ∀ i, Ω i → α i} {g : ∀ i, Ω i → β i} {k : ∀ i, Ω i → γ i}

theorem fewValues_of_mem_finite {F : ∀ i, Set (α i)} (finite : ∀ i, (F i).Finite) (small : S.Small fun i => log (F i).ncard)
    (mem : ∀ i x, f i x ∈ F i) : S.HasSmallRange f :=
  ⟨fun i => (finite i).subset (range_subset_iff.2 (mem i)),
    small.mono fun i => log_natCast_mono (ncard_le_ncard (range_subset_iff.2 (mem i)) (finite i))⟩

theorem hasSmallRange_of_finite {α : Type} [Finite α] (f : ∀ i, Ω i → α) : S.HasSmallRange f :=
  fewValues_of_mem_finite (F := fun _ => univ) (fun _ => toFinite _) (S.small_const _) fun _ _ => trivial

theorem hasSmallRange_const (a : ∀ i, α i) : S.HasSmallRange fun i (_ : Ω i) => a i :=
  fewValues_of_mem_finite (F := fun i => {a i}) (fun _ => finite_singleton _) (small_of_nonpos (by simp)) fun _ _ => rfl

theorem fewValues_of_lt {f : ∀ i, Ω i → ℕ} {n : I → ℕ} (small : S.Small fun i => log (n i)) (lt : ∀ i x, f i x < n i) :
    S.HasSmallRange f := fewValues_of_mem_finite (F := fun i => Iio (n i)) (fun _ => finite_Iio _) (by simpa using small) lt

theorem HasSmallRange.of_exists (h : S.HasSmallRange f) {g : ∀ i, Ω' i → α i} (mem : ∀ i x, ∃ y, f i y = g i x) : S.HasSmallRange g :=
  fewValues_of_mem_finite h.finite h.small mem

theorem HasSmallRange.of_eq (h : S.HasSmallRange f) {g : ∀ i, Ω i → α i} (eq : ∀ i x, f i x = g i x) : S.HasSmallRange g :=
  h.of_exists fun i x => ⟨x, eq i x⟩

theorem HasSmallRange.comp (h : S.HasSmallRange f) (u : ∀ i, Ω' i → Ω i) : S.HasSmallRange fun i x => f i (u i x) :=
  h.of_exists fun _ _ => ⟨_, rfl⟩

theorem HasSmallRange.of_factors (h : S.HasSmallRange f) (eq : ∀ i x y, f i x = f i y → g i x = g i y) : S.HasSmallRange g := by
  have := fun i => (h.finite i).to_subtype
  exact fewValues_of_mem_finite (F := fun i => range fun a => g i (rangeSplitting (f i) a)) (fun _ => finite_range _)
    (h.small.mono fun i => log_natCast_mono (Finite.card_range_le _))
    fun i x => ⟨⟨_, x, rfl⟩, eq _ _ _ (apply_rangeSplitting ..)⟩

theorem HasSmallRange.map (h : S.HasSmallRange f) (u : ∀ i, α i → β i) : S.HasSmallRange fun i x => u i (f i x) :=
  h.of_factors fun _ _ _ e => by rw [e]

theorem HasSmallRange.prod (hf : S.HasSmallRange f) (hg : S.HasSmallRange g) : S.HasSmallRange fun i x => (f i x, g i x) :=
  fewValues_of_mem_finite (fun i => (hf.finite i).prod (hg.finite i))
    ((hf.small.add hg.small).mono fun i => by rw [ncard_prod]; exact log_natCast_mul_le ..)
    fun _ x => ⟨⟨x, rfl⟩, x, rfl⟩

theorem fewValues_pi {ι : Type} [Finite ι] {f : ∀ i, Ω i → ι → α i} (h : ∀ j, S.HasSmallRange fun i x => f i x j) : S.HasSmallRange f := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, S.HasSmallRange fun i x (j : s) => f i x j from
    (this .univ).of_factors fun i x y e => funext fun j => congr_fun e ⟨j, Finset.mem_univ _⟩
  intro s
  induction s using Finset.induction with
  | empty => exact (hasSmallRange_const fun _ => ()).of_factors fun _ _ _ _ => funext fun j => isEmptyElim j
  | insert a s _ ih => exact ((h a).prod ih).of_factors fun i x y e => by simpa [funext_iff] using e

theorem HasSmallRange.pull {T : Scale J} (h : S.HasSmallRange f) {p : J → I} (hp : ∀ {f}, S.Small f → T.Small fun j => f (p j)) :
    T.HasSmallRange fun j => f (p j) := ⟨fun _ => h.finite _, hp h.small⟩

theorem HasSmallRange.comap (h : S.HasSmallRange f) (p : J → I) : (S.comap p).HasSmallRange fun j => f (p j) := h.pull (·.comap p)

theorem determines_of_factors (h : ∀ i x y, f i x = f i y → g i x = g i y) : S.Determines f g :=
  ⟨_, _, hasSmallRange_const fun _ => (), fun i x y _ => h i x y⟩

theorem Determines.refl : S.Determines f f := determines_of_factors fun _ _ _ => id

theorem HasSmallRange.determines (h : S.HasSmallRange g) : S.Determines f g := ⟨_, g, h, fun _ _ _ e _ => e⟩

theorem Determines.trans : S.Determines f g → S.Determines g k → S.Determines f k
  | ⟨_, _, hc, h⟩, ⟨_, _, hd, h'⟩ => ⟨_, _, hc.prod hd, fun i x y e e' =>
    h' i x y (congrArg Prod.snd e) (h i x y (congrArg Prod.fst e) e')⟩

theorem Determines.prod : S.Determines f g → S.Determines f k → S.Determines f fun i x => (g i x, k i x)
  | ⟨_, _, hc, h⟩, ⟨_, _, hd, h'⟩ => ⟨_, _, hc.prod hd, fun i x y e e' =>
    Prod.ext (h i x y (congrArg Prod.fst e) e') (h' i x y (congrArg Prod.snd e) e')⟩

theorem Determines.map (h : S.Determines f g) (u : ∀ i, β i → γ i) : S.Determines f fun i x => u i (g i x) :=
  h.trans (determines_of_factors fun _ _ _ e => by rw [e])

theorem Determines.of_eq (h : S.Determines f g) {k : ∀ i, Ω i → β i} (eq : ∀ i x, g i x = k i x) :
    S.Determines f k := (funext₂ eq : g = k) ▸ h

theorem Determines.comp (h : S.Determines f g) (u : ∀ i, Ω' i → Ω i) :
    S.Determines (fun i x => f i (u i x)) fun i x => g i (u i x) :=
  let ⟨_, _, hc, h⟩ := h
  ⟨_, _, hc.comp u, fun i _ _ => h i _ _⟩

theorem Determines.fst (h : S.Determines f fun i x => (g i x, k i x)) : S.Determines f g := h.map fun _ => Prod.fst

theorem Determines.snd (h : S.Determines f fun i x => (g i x, k i x)) : S.Determines f k := h.map fun _ => Prod.snd

theorem Determines.smallRange_of_determines (h : S.Determines f g) (hf : S.HasSmallRange f) : S.HasSmallRange g :=
  let ⟨_, _, hc, h⟩ := h
  (hc.prod hf).of_factors fun i x y e => h i x y (congrArg Prod.fst e) (congrArg Prod.snd e)

theorem Determines.pull {T : Scale J} (h : S.Determines f g) {p : J → I}
    (hp : ∀ {f}, S.Small f → T.Small fun j => f (p j)) : T.Determines (fun j => f (p j)) fun j => g (p j) :=
  let ⟨_, _, hc, h⟩ := h
  ⟨_, _, hc.pull hp, fun _ => h _⟩

theorem _root_.FontaineMazurTheory.Fine.logRange_prod_le {Ω α β : Type} [Finite Ω] (f : Ω → α) (g : Ω → β) :
    logRange (fun x => (f x, g x)) ≤ logRange f + logRange g :=
  (log_natCast_mono ((ncard_le_ncard (range_pair_subset f g)).trans_eq ncard_prod)).trans (log_natCast_mul_le ..)

theorem Determines.logRange_le [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] (h : S.Determines f g) :
    S.Small fun i => logRange (g i) - logRange (f i) := by
  obtain ⟨_, c, hc, h⟩ := h
  refine hc.small.mono fun i => sub_le_iff_le_add.2 (le_trans (logRange_mono fun x y e => ?_) (logRange_prod_le ..))
  exact h i x y (congrArg Prod.fst e) (congrArg Prod.snd e)

end Few

variable {f g k f' g' : ∀ i, Ω i → A i}

theorem HasSmallRange.add (hf : S.HasSmallRange f) (hg : S.HasSmallRange g) : S.HasSmallRange fun i x => f i x + g i x :=
  (hf.prod hg).map fun _ x => x.1 + x.2

theorem HasSmallRange.neg (hf : S.HasSmallRange f) : S.HasSmallRange fun i x => -f i x := hf.map fun _ x => -x

theorem HasSmallRange.sub (hf : S.HasSmallRange f) (hg : S.HasSmallRange g) : S.HasSmallRange fun i x => f i x - g i x :=
  (hf.prod hg).map fun _ x => x.1 - x.2

theorem fewValues_of_eq_zero (h : ∀ i x, f i x = 0) : S.HasSmallRange f := (hasSmallRange_const fun _ => 0).of_eq fun i x => (h i x).symm

theorem close_of_eq (h : ∀ i x, f i x = g i x) : S.Close f g := ⟨fewValues_of_eq_zero fun i x => sub_eq_zero.2 (h i x)⟩

theorem HasSmallRange.close (hf : S.HasSmallRange f) (hg : S.HasSmallRange g) : S.Close f g := ⟨hf.sub hg⟩

theorem HasSmallRange.close_zero (hf : S.HasSmallRange f) : S.Close f fun _ _ => 0 := hf.close (hasSmallRange_const _)

namespace Close

@[refl] theorem refl (f : ∀ i, Ω i → A i) : S.Close f f := close_of_eq fun _ _ => rfl

protected theorem rfl : S.Close f f := .refl _

theorem of_sub (h : S.Close f g) (eq : ∀ i x, f i x - g i x = f' i x - g' i x) : S.Close f' g' := ⟨h.few.of_eq eq⟩

theorem neg (h : S.Close f g) : S.Close (fun i x => -f i x) fun i x => -g i x :=
  ⟨h.few.neg.of_eq fun _ _ => by abel⟩

theorem add (h : S.Close f g) (h' : S.Close f' g') : S.Close (fun i x => f i x + f' i x) fun i x => g i x + g' i x :=
  ⟨(h.few.add h'.few).of_eq fun _ _ => by abel⟩

theorem sub (h : S.Close f g) (h' : S.Close f' g') : S.Close (fun i x => f i x - f' i x) fun i x => g i x - g' i x :=
  (h.add h'.neg).of_sub fun _ _ => by abel

@[symm] theorem symm (h : S.Close f g) : S.Close g f := h.neg.of_sub fun _ _ => by abel

@[trans] theorem trans (h : S.Close f g) (h' : S.Close g k) : S.Close f k := (h.add h').of_sub fun _ _ => by abel

instance : Trans (S.Close (Ω := Ω) (A := A)) S.Close S.Close := ⟨trans⟩

theorem comp (h : S.Close f g) (u : ∀ i, Ω' i → Ω i) : S.Close (fun i x => f i (u i x)) fun i x => g i (u i x) :=
  ⟨h.few.comp u⟩

theorem prod {f' g' : ∀ i, Ω i → B i} (h : S.Close f g) (h' : S.Close f' g') :
    S.Close (fun i x => (f i x, f' i x)) fun i x => (g i x, g' i x) := ⟨h.few.prod h'.few⟩

theorem fewValues_of_close (h : S.Close f g) (hg : S.HasSmallRange g) : S.HasSmallRange f := (h.few.add hg).of_eq (by simp)

theorem fewValues_of_close_zero (h : S.Close f fun _ _ => 0) : S.HasSmallRange f := h.fewValues_of_close (hasSmallRange_const _)

theorem determines (h : S.Close f g) : S.Determines f g := ⟨_, _, h.few, fun i x y e e' => by simpa [e'] using e⟩

theorem pull {T : Scale J} (h : S.Close f g) {p : J → I} (hp : ∀ {f}, S.Small f → T.Small fun j => f (p j)) :
    T.Close (fun j => f (p j)) fun j => g (p j) := ⟨h.few.pull hp⟩

theorem comap (h : S.Close f g) (p : J → I) : (S.comap p).Close (fun j => f (p j)) fun j => g (p j) :=
  h.pull (·.comap p)

end Close

theorem close_pi {ι : Type} [Finite ι] {f g : ∀ i, Ω i → ι → A i}
    (h : ∀ j, S.Close (fun i x => f i x j) fun i x => g i x j) : S.Close f g := ⟨fewValues_pi fun j => (h j).few⟩

theorem close_sum {ι : Type} (s : Finset ι) {f g : ι → ∀ i, Ω i → A i} (h : ∀ j ∈ s, S.Close (f j) (g j)) :
    S.Close (fun i x => ∑ j ∈ s, f j i x) fun i x => ∑ j ∈ s, g j i x := by
  induction s using Finset.cons_induction with
  | empty => exact close_of_eq (by simp)
  | cons a s _ ih => simpa only [Finset.sum_cons] using (h a (by simp)).add (ih fun j hj => h j (by simp [hj]))

variable {θ θ' : ∀ i, A i → B i}

theorem isAlmostHom_of_add (h : ∀ i x y, θ i (x + y) = θ i x + θ i y) : S.IsAlmostHom θ :=
  ⟨close_of_eq fun i _ => h i _ _⟩

theorem isAlmostHom (θ : ∀ i, A i →+ B i) : S.IsAlmostHom fun i => θ i := isAlmostHom_of_add fun _ => map_add _

theorem isAlmostHom_id : S.IsAlmostHom fun i (x : A i) => x := isAlmostHom_of_add fun _ _ _ => rfl

theorem isAlmostHom_zero : S.IsAlmostHom fun i (_ : A i) => (0 : B i) := isAlmostHom_of_add (by simp)

theorem isAlmostHom_fst : S.IsAlmostHom fun i (x : A i × B i) => x.1 := isAlmostHom_of_add fun _ _ _ => rfl

theorem isAlmostHom_snd : S.IsAlmostHom fun i (x : A i × B i) => x.2 := isAlmostHom_of_add fun _ _ _ => rfl

theorem isAlmostHom_pi {ι : Type} [Finite ι] {θ : ∀ i, A i → ι → B i} (h : ∀ j, S.IsAlmostHom fun i x => θ i x j) :
    S.IsAlmostHom θ := ⟨close_pi fun j => (h j).close_add⟩

theorem isAlmostHom_sum {ι : Type} (s : Finset ι) {θ : ι → ∀ i, A i → B i} (h : ∀ j ∈ s, S.IsAlmostHom (θ j)) :
    S.IsAlmostHom fun i x => ∑ j ∈ s, θ j i x :=
  ⟨by simpa only [Finset.sum_add_distrib] using close_sum s fun j hj => (h j hj).close_add⟩

namespace IsAlmostHom

variable (h : S.IsAlmostHom θ)
include h

theorem map_add (f g : ∀ i, Ω i → A i) :
    S.Close (fun i x => θ i (f i x + g i x)) fun i x => θ i (f i x) + θ i (g i x) :=
  h.close_add.comp fun i x => (f i x, g i x)

theorem map_sub (f g : ∀ i, Ω i → A i) :
    S.Close (fun i x => θ i (f i x - g i x)) fun i x => θ i (f i x) - θ i (g i x) :=
  (h.map_add (fun i x => f i x - g i x) g).symm.of_sub fun _ _ => by rw [sub_add_cancel]; abel

theorem map_neg (f : ∀ i, Ω i → A i) : S.Close (fun i x => θ i (-f i x)) fun i x => -θ i (f i x) :=
  ((h.map_sub (fun _ _ => 0) f).add (hasSmallRange_const fun i => θ i 0).close_zero).of_sub fun _ _ => by rw [zero_sub]; abel

theorem close (c : S.Close f g) : S.Close (fun i x => θ i (f i x)) fun i x => θ i (g i x) :=
  ⟨(h.map_sub f g).symm.fewValues_of_close (c.few.map θ)⟩

theorem comp {φ : ∀ i, C i → A i} (k : S.IsAlmostHom φ) : S.IsAlmostHom fun i x => θ i (φ i x) :=
  ⟨(h.close k.close_add).trans (h.map_add _ _)⟩

theorem add (k : S.IsAlmostHom θ') : S.IsAlmostHom fun i x => θ i x + θ' i x :=
  ⟨(h.close_add.add k.close_add).of_sub fun _ _ => by abel⟩

theorem neg : S.IsAlmostHom fun i x => -θ i x := ⟨h.close_add.neg.of_sub fun _ _ => by abel⟩

theorem sub (k : S.IsAlmostHom θ') : S.IsAlmostHom fun i x => θ i x - θ' i x := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem prod {φ : ∀ i, A i → C i} (k : S.IsAlmostHom φ) : S.IsAlmostHom fun i x => (θ i x, φ i x) :=
  ⟨h.close_add.prod k.close_add⟩

theorem prodMap {φ : ∀ i, C i → D i} (k : S.IsAlmostHom φ) :
    S.IsAlmostHom fun i (x : A i × C i) => (θ i x.1, φ i x.2) := (h.comp isAlmostHom_fst).prod (k.comp isAlmostHom_snd)

theorem congr (c : S.Close θ θ') : S.IsAlmostHom θ' :=
  ⟨((c.symm.comp _).trans h.close_add).trans ((c.comp _).add (c.comp _))⟩

theorem pull {T : Scale J} {p : J → I} (hp : ∀ {f}, S.Small f → T.Small fun j => f (p j)) :
    T.IsAlmostHom fun j => θ (p j) := ⟨h.close_add.pull hp⟩

theorem comap (p : J → I) : (S.comap p).IsAlmostHom fun j => θ (p j) := h.pull (·.comap p)

end IsAlmostHom

end FontaineMazurTheory.Fine.Scale
