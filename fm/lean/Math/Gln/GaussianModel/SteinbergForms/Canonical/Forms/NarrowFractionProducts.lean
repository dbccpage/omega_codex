import Gln.GaussianModel.SteinbergForms.Canonical.Forms.FormAxioms

noncomputable section
namespace SteinbergForms.Canonical.Forms
open Matrix Finset Filter GaussianFoundations GaussianFoundations.Laurent
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {m : ℕ} {T A R a b : Type} [Ring T] [Ring A] [Ring R] [Filtered T] [Filtered A] [Fintype a] [Fintype b] {w w' : Width}

namespace Len
variable (L : Len m T)

theorem row_sum (v) (x : a → T) (y : b → T) : L.row v (Sum.elim x y) ≤ L.row v x + L.row v y := le_trans (by
  rw [Sum.elim_lam_const_lam_const]; exact L.le_left (.of fun _ _ => 1) (by ext _ (_ | _) <;> simp [Matrix.mul_apply])) (L.blocks _ _ _ _ 0).1

theorem le_entries (v : b → Width) (f : Matrix a b T) : L.len v f ≤ ∑ i, ∑ j, L.row (v j) fun _ : Unit => f i j := by
  classical
  conv_lhs => rw [matrix_eq_sum_single f]
  refine (L.sum ..).trans (sum_le_sum fun i _ => (L.sum ..).trans (sum_le_sum fun j _ => L.le (single i () 1) (single () j 1) (fun _ k => ?_) ?_))
  · rw [single_apply]; split <;> simp [*, Filtered.one_mem]
  · ext; simp [mul_apply, single_apply]; grind

theorem scalar_le {c : T} (h : c ∈ form 0) (u : ∀ v, vol m v ≤ L.row v fun _ : Unit => c) (v) (f : Matrix a b T) :
    L.len v f ≤ L.len v (f.map (· * c)) ∧ L.len v f ≤ L.len v (f.map (c * ·)) := by
  classical
  have full {b : Type} [Fintype b] (v : b → Width) : size m v ≤ L.len v (Matrix.diagonal fun _ => c) :=
    (sum_le_sum fun _ _ => u _).trans (L.triangle (fun j _ => j) (fun j _ => j) fun _ _ _ _ => rfl)
  obtain ⟨t, -, k⟩ := exists_width f
  obtain ⟨w, l⟩ := Finite.exists_le v
  have i := L.sylvester (u := v) (v := v) f (C := .diagonal fun _ => c) fun _ _ => by rw [diagonal_apply]; split <;> simp [*]
  have j := L.sylvester (u := v) (v := fun _ => dg t + w) (.diagonal fun _ => c) (C := f) fun i j => widen (k i j) (by simpa [add_sub_assoc] using l j)
  rw [show f * Matrix.diagonal (fun _ : b => c) = f.map (· * c) by ext; simp] at i
  rw [show Matrix.diagonal (fun _ : a => c) * f = f.map (c * ·) by ext; simp] at j
  constructor <;> linarith [full v, full fun _ : a => dg t + w]

theorem exists_extend (φ : T →+* A) (D : Set T) (mem : ∀ {w x}, x ∈ form w → φ x ∈ form w) (null : ∀ x, φ x = 0 → ∀ v, (L.row v fun _ : Unit => x) ≤ 0)
    (unit : ∀ c ∈ D, c ∈ form 0 ∧ (∀ v, vol m v ≤ L.row v fun _ : Unit => c) ∧ ∃ d ∈ form 0, φ c * d = 1)
    (clear : ∀ {I : Type} [Fintype I] (x : I → A) (w : I → Width), (∀ i, x i ∈ form (w i)) → ∃ c ∈ D, ∀ i, ∃ s ∈ form (w i), x i * φ c = φ s) :
    ∃ M : Len m A, ∀ {a b : Type} [Fintype a] [Fintype b] (v) {f : Matrix a b A} {s : Matrix a b T}, ∀ c ∈ D, (∀ i j, f i j * φ c = φ (s i j)) → M.len v f = L.len v s := by
  classical
  have rep {a b : Type} [Fintype a] [Fintype b] (f : Matrix a b A) : ∃ s : Matrix a b T, ∃ c ∈ D, ∀ i j, f i j * φ c = φ (s i j) := by
    obtain ⟨_, -, h⟩ := exists_width f
    obtain ⟨c, d, k⟩ := clear _ _ fun p : a × b => h p.1 p.2
    choose s _ e using k; exact ⟨fun i j => s (i, j), c, d, fun i j => e (i, j)⟩
  have congr {a b : Type} [Fintype a] [Fintype b] {v} {s t : Matrix a b T} (e : ∀ i j, φ (s i j) = φ (t i j)) : L.len v s ≤ L.len v t := by
    grw [← sub_add_cancel s t, L.add, L.le_entries]
    exact add_le_of_nonpos_left (sum_nonpos fun i _ => sum_nonpos fun j _ => null _ (by simp [e]) _)
  have right {a b k : Type} [Fintype a] [Fintype b] [Fintype k] {v u} {f : Matrix a b A} {C : Matrix b k A} {s : Matrix a b T} {t : Matrix a k T} {c d} (p : Maps v u C)
      (hc : c ∈ D) (hd : d ∈ D) (e : ∀ i j, f i j * φ c = φ (s i j)) (e' : ∀ i j, (f * C) i j * φ d = φ (t i j)) : L.len v t ≤ L.len u s := by
    obtain ⟨z, hz, inv⟩ := (unit c hc).2.2
    obtain ⟨n, hn, h⟩ := clear (fun p : b × k => z * C p.1 p.2 * φ d) (fun p => u p.1 - v p.2) fun _ => mul_form (Filtered.mul_mem hz (p ..)) (mem (unit d hd).1)
    choose x hx h using h
    refine (L.scalar_le (unit n hn).1 (unit n hn).2.1 v t).1.trans ((congr fun i j => ?_).trans (L.right s (f := of fun i j => x (i, j)) fun i j => hx (i, j)))
    simp [mul_apply, ← h, ← e, ← e', Finset.sum_mul, mul_assoc]; simp [← mul_assoc (φ c), inv]
  choose s c d e using @rep
  have eq {a b : Type} [Fintype a] [Fintype b] (v) {f : Matrix a b A} {t : Matrix a b T} (n) (h : n ∈ D) (k : ∀ i j, f i j * φ n = φ (t i j)) : L.len v (s f) = L.len v t :=
    (right .one h (d f) k (by simp [e])).antisymm (right .one (d f) h (e f) (by simpa))
  refine ⟨⟨fun v f => L.len v (s f), fun v g f => ?_, fun g _ p => right p (d _) (d _) (e g) (e _), fun v u f g h => ?_, fun v => ?_⟩, eq⟩
  · obtain ⟨p, q, z, -, inv⟩ := unit _ (d g)
    let F := f.map (z * ·)
    rw [eq v (f := g * f) (t := s g * s F) _ (d F), eq v (f := f) (t := (s F).map (c g * ·)) _ (d F)]
    · exact (L.left ..).trans (L.scalar_le p q ..).2
    all_goals simp [mul_apply, ← e, F, Finset.sum_mul, mul_assoc]; simp [← mul_assoc (φ _), inv]
  · let F := fromBlocks f h 0 g
    rw [eq v (f := f) (t := (s F).toBlocks₁₁) _ (d F) fun i j => e F (.inl i) (.inl j), eq u (f := g) (t := (s F).toBlocks₂₂) _ (d F) fun i j => e F (.inr i) (.inr j)]
    convert L.blocks v u (s F).toBlocks₁₁ (s F).toBlocks₂₂ (s F).toBlocks₁₂ using 2 <;> refine eq _ _ (d F) ?_ <;> rintro (i | i) (j | j) <;>
      simp [toBlocks₁₁, toBlocks₁₂, toBlocks₂₂, ← e, F]
  · have h := d (1 : Matrix Unit Unit A)
    rw [eq _ (t := of fun _ _ => c (1 : Matrix Unit Unit A)) _ h (by simp)]
    exact ((L.le_source ..).trans (by simp)).antisymm ((unit _ h).2.1 v)

variable {L} in
theorem Toric.map [Sited T] [Sited A] {M : Len m A} (h : L.Toric) (φ : T →+* A) (mem : ∀ {w x}, x ∈ form w → φ x ∈ form w) (smul : ∀ (g : Laurent.Sym) x, φ (g • x) = g • φ x)
    (eq : ∀ {b : Type} [Fintype b] (v) (x : b → T), M.len v (of fun (_ : Unit) j => φ (x j)) = L.len v (of fun _ : Unit => x)) : M.Toric where
  onto p z := (h.onto p z).mono fun _ ⟨x, k, l⟩ => ⟨_, (mem <| k ·), l.trans (eq _ x).ge⟩
  pair z := have ⟨x, k, l⟩ := h.pair z; ⟨_, mem k, fun v => by simpa [row, ← eq, apply_ite φ] using l v⟩
  chain := by
    obtain ⟨P, z, k⟩ := h.chain
    refine ⟨fun w x => ∃ y, P w y ∧ φ ∘ y = x, ⟨_, z, Subsingleton.elim ..⟩, ?_⟩
    rintro _ _ _ ⟨x, p, rfl⟩
    exact ⟨fun v l => by simpa [rest, ← eq] using! (k p).1 v l, fun s t z =>
      have ⟨y, f, n⟩ := (k p).2 s t z; ⟨_, mem f, fun g => ⟨_, n g, by simp [funext_iff, Fin.forall_fin_succ, smul]⟩⟩⟩

end Len

instance instMulSemiringActionSymSubtypeMemSubringOfIsInvariantSubring [MulSemiringAction Laurent.Sym R] (B : Subring R) [IsInvariantSubring Laurent.Sym B] : MulSemiringAction Laurent.Sym B := IsInvariantSubring.toMulSemiringAction ..

@[simp] theorem val_smul [MulSemiringAction Laurent.Sym R] {B : Subring R} [IsInvariantSubring Laurent.Sym B] (g : Laurent.Sym) (x : B) : (g • x).1 = g • x.1 := rfl

theorem lies_sub [MulSemiringAction Laurent.Sym R] {B : Subring R} [IsInvariantSubring Laurent.Sym B] {S} {x : B} : Lies S x.1 ↔ Lies S x := by simp [Lies, Subtype.ext_iff]

abbrev Sited.sub [MulSemiringAction Laurent.Sym R] (B : Subring R) [IsInvariantSubring Laurent.Sym B] (l : ∀ x ∈ B, Lies .univ x) (c : ∀ {x y : R}, x ⫫ y → Commute x y) :
    Sited B where
  lies x := (l x x.2).of fun _ e => Subtype.ext e
  commute h := Subtype.ext (c ((h.of fun _ => congrArg Subtype.val).symm.of fun _ => congrArg Subtype.val).symm)

variable (T R) in
structure Ore where
  φ : T →+* R
  ore {c s w} : c ∈ form 0 → IsUnit (φ c) → s ∈ form w → ∃ d ∈ form 0, IsUnit (φ d) ∧ ∃ u ∈ form w, φ s * φ d = φ c * φ u

namespace Ore
variable (O : Ore T R) {x y : R}

def den : Submonoid T where
  carrier := {c | c ∈ form 0 ∧ IsUnit (O.φ c)}
  one_mem' := ⟨one_form, by simp⟩
  mul_mem' h k := ⟨mul_form h.1 k.1, by simpa using h.2.mul k.2⟩

def Frac (w : Width) (x : R) : Prop := ∃ c ∈ O.den, ∃ s ∈ form w, x * O.φ c = O.φ s

variable {O}

theorem Frac.of {s} (h : s ∈ form w) : O.Frac w (O.φ s) := ⟨1, one_mem _, s, h, by simp⟩
theorem Frac.mono (l : w ≤ w') : O.Frac w x → O.Frac w' x := fun ⟨c, d, s, h, e⟩ => ⟨c, d, s, widen h l, e⟩

theorem Frac.mul : O.Frac w x → O.Frac w' y → O.Frac (w + w') (x * y) := fun ⟨c, d, s, h, e⟩ ⟨c', d', s', h', e'⟩ =>
  have ⟨n, p, q, u, k, o⟩ := O.ore d.1 d.2 h'
  ⟨c' * n, mul_mem d' ⟨p, q⟩, _, mul_form h k, by rw [map_mul, mul_assoc, ← mul_assoc y, e', o, ← mul_assoc, e, map_mul]⟩

theorem clear {I : Type} [Fintype I] {x : I → R} {w : I → Width} (h : ∀ i, O.Frac (w i) (x i)) : ∃ c ∈ O.den, ∀ i, ∃ s ∈ form (w i), x i * O.φ c = O.φ s := by
  suffices ∀ S : Finset I, ∃ c ∈ O.den, ∀ i ∈ S, ∃ s ∈ form (w i), x i * O.φ c = O.φ s by simpa using this univ
  refine Finset.cons_induction ⟨1, one_mem _, by simp⟩ fun i S _ ⟨c, d, k⟩ => ?_
  obtain ⟨n, p, e⟩ := (h i).mul (.of d.1)
  refine ⟨_, mul_mem d p, (forall_mem_cons ..).2 ⟨by simpa [mul_assoc] using e, fun j l => ?_⟩⟩
  obtain ⟨s, f, e⟩ := k j l; exact ⟨_, mul_form f p.1, by simp [← mul_assoc, e]⟩

variable (O)

def frac (w : Width) : AddSubgroup R where
  carrier := {x | O.Frac w x}
  zero_mem' := by simpa using Frac.of (O := O) (zero_mem (form w))
  neg_mem' h := by simpa using Frac.mul h (.of (neg_mem Filtered.one_mem))
  add_mem' {x y} h k := by
    obtain ⟨c, d, l⟩ := O.clear (x := (cond · x y)) (w := fun _ => w) (Bool.rec k h)
    choose s p e using l; exact ⟨c, d, _, add_mem (p true) (p false), by simp [← e, add_mul]⟩

def ring : Subring R where
  carrier := {x | ∃ w, x ∈ O.frac w}
  zero_mem' := ⟨0, zero_mem _⟩
  one_mem' := ⟨0, O.φ.map_one ▸ Frac.of one_form⟩
  neg_mem' h := h.imp fun _ => neg_mem
  add_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, add_mem (h.mono le_sup_left) (k.mono le_sup_right)⟩
  mul_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.mul k⟩

instance : Filtered O.ring where
  form w := (O.frac w).comap O.ring.subtype.toAddMonoidHom
  form_mono _ _ l _ := Frac.mono l
  one_mem := ⟨1, one_mem _, 1, one_form, one_mul _⟩
  mul_mem := Frac.mul
  exists_form x := x.2

def map : T →+* O.ring := O.φ.codRestrict _ fun x => (Filtered.exists_form x).imp fun _ => Frac.of

@[simp] theorem val_map (s : T) : (O.map s).1 = O.φ s := rfl

theorem inverse {x : O.ring} (h : x ∈ form 0) (u : IsUnit x.1) : ∃ y ∈ form 0, x * y = 1 ∧ y * x = 1 :=
  have ⟨c, d, s, k, e⟩ := h
  have : O.Frac 0 ↑u.unit⁻¹ := ⟨s, ⟨k, e ▸ u.mul d.2⟩, c, d.1, by simp [← e, ← mul_assoc]⟩
  ⟨⟨_, 0, this⟩, this, by simp [Subtype.ext_iff]⟩

end Ore

variable {ι : Type} [Fintype ι] {B : ι → Type} [∀ p, Ring (B p)]

instance instMulSemiringActionSymForall_gaussianModel_2 [∀ p, MulSemiringAction Laurent.Sym (B p)] : MulSemiringAction Laurent.Sym (∀ p, B p) := { Pi.distribMulAction _, Pi.mulDistribMulAction _ with }

theorem lies_all [∀ p, Sited (B p)] {S} {x : ∀ p, B p} (h : ∀ p, Lies S (x p)) : Lies S x := by
  choose T l c e using h
  exact ⟨_, Set.iUnion_subset l, Set.countable_iUnion c, fun g h => funext fun p => e p g fun s k => h s (Set.mem_iUnion_of_mem p k)⟩

instance [∀ p, Sited (B p)] : Sited (∀ p, B p) where
  lies _ := lies_all fun _ => Nominal.lies _
  commute h := funext fun p => Sited.commute ((h.of fun _ e => congrFun e p).symm.of fun _ e => congrFun e p).symm

variable [∀ p, Filtered (B p)]

instance : Filtered (∀ p, B p) where
  form w := { carrier := {x | ∀ p, x p ∈ form w}, zero_mem' _ := zero_mem _, add_mem' h k p := add_mem (h p) (k p), neg_mem' h p := neg_mem (h p) }
  form_mono _ _ l _ h p := widen (h p) l
  one_mem _ := one_form
  mul_mem h k p := mul_form (h p) (k p)
  exists_form x := ⟨_, (eventually_all.2 fun p => eventually_form (x p)).exists.choose_spec⟩

@[simps] def Len.comap (L : Len m A) (φ : T →+* A) (mem : ∀ {w x}, x ∈ form w → φ x ∈ form w) : Len m T where
  len v f := L.len v (f.map φ)
  left _ _ _ := by rw [Matrix.map_mul]; exact L.left ..
  right _ _ h := by rw [Matrix.map_mul]; exact L.right _ fun i j => mem (h i j)
  blocks v u f g h := by simpa [fromBlocks_map] using L.blocks v u (f.map φ) (g.map φ) (h.map φ)
  unit := by simp

variable [Nonempty ι]

@[simps] def Len.mean (L : ι → Len m A) : Len m A where
  len v f := 𝔼 p, (L p).len v f
  left _ _ _ := expect_le_expect fun p _ => (L p).left ..
  right _ _ h := expect_le_expect fun p _ => (L p).right _ h
  blocks v u f g h := by
    rw [← expect_add_distrib]; exact ⟨expect_le_expect fun p _ => ((L p).blocks v u f g h).1, expect_le_expect fun p _ => ((L p).blocks ..).2⟩
  unit := by simp

variable [∀ p, Sited (B p)] [∀ p, Space (B p) m]

variable (B) in
abbrev lenAt (p : ι) : Len m (∀ p, B p) := ℓ.comap (Pi.evalRingHom B p) (· p)

instance : Space (∀ p, B p) m where
  ℓ := .mean (lenAt B)
  γ x := 𝔼 p, γ (x p)
  smul_form g _ _ h p := smul_form g (h p)
  len_smul g v f := expect_congr rfl fun p _ => len_smul g v (f.map (· p))
  le_row v x := (mul_expect ..).trans_le (expect_le_expect fun p _ => Space.le_row v (x p))
  row_le v _ _ h := (expect_le_expect fun p _ => Space.row_le v (h p)).trans (mul_expect ..).ge
  solve w x v y := by
    choose c hc u hu e l using fun p => Space.solve w (x p) v (y · p)
    refine ⟨c, hc, (fun j p => u p j), (fun j p => hu p j), funext fun p => by simpa [dotProduct] using e p, ?_⟩
    conv_lhs => rw [← Fintype.expect_const (ι := ι) (vol m w)]
    simp only [Len.row, Len.mean_len, mul_expect, ← expect_add_distrib]
    exact expect_le_expect fun p _ => (l p).trans (add_le_add_left (ℓ.sub id id (by rintro _ (_ | _) <;> rfl)) _)
  toric := by
    have t p := Space.toric (A := B p)
    refine ⟨fun v w => (eventually_all.2 fun p => (t p).onto v w).mono fun _ h => ?_, fun z => ?_, ?_⟩
    · choose x h l using h; exact ⟨fun i p => x p i, fun i p => h p i, le_expect univ_nonempty fun p _ => l p⟩
    · choose x h l using fun p => (t p).pair z
      exact ⟨x, h, fun v => sub_le_iff_le_add'.1 (le_expect univ_nonempty fun p _ => (sub_le_iff_le_add'.2 (l p v)).trans (ℓ.sub id id (by simp)))⟩
    choose P z k using fun p => (t p).chain
    refine ⟨fun w x => ∀ p, P p w (x · p), fun p => by convert z p, fun h => ⟨fun v l => ?_, fun s t z => ?_⟩⟩
    · exact sub_le_comm.1 (le_expect univ_nonempty fun p _ => sub_le_comm.1 ((k p (h p)).1 v l))
    choose y f n using fun p => (k p (h p)).2 s t z
    exact ⟨y, f, fun g p => by convert n p g using 1; simp [funext_iff, Fin.forall_fin_succ]⟩

theorem full_at {x : ∀ p, B p} (h : 1 ≤ γ x) (p) : 1 ≤ γ (x p) := not_lt.1 fun l => h.not_gt (expect_lt (fun p _ => γ_le (x p)) ⟨p, by simp, l⟩)

end SteinbergForms.Canonical.Forms
