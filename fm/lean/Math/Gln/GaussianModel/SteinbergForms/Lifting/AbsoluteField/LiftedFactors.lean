import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.RegularLimits
import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.Main

noncomputable section

namespace SteinbergForms.Lifting.Field
open Topology Finset Nets IntegralOperators Function GaussianFoundations
open Filter hiding curry
open RankTwoForms (ValuedField)

variable {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {ι ι₁ ι₂ I : Type} {S T : Set Site}

@[elab_as_elim] theorem pi_induction [Fintype ι] [DecidableEq ι] {M : ι → Type} [∀ i, Monoid (M i)] {p : (∀ i, M i) → Prop} (one : p 1)
    (mul : ∀ u v, p u → p v → p (u * v)) (mulSingle : ∀ i u, p (Pi.mulSingle i u)) (u) : p u :=
  noncommProd_mulSingle u ▸ noncommProd_induction _ _ _ p mul one fun _ _ => mulSingle ..

variable (K) in
def onSites (S : Set Site) : Subring (IntegralOperators K) where
  carrier := {a | On S (val a).graph}
  zero_mem' := SteinbergRankThree.Bop.On.zero
  one_mem' := SteinbergRankThree.Bop.On.one
  neg_mem' := SteinbergRankThree.Bop.On.neg
  add_mem' := SteinbergRankThree.Bop.On.add
  mul_mem' := SteinbergRankThree.Bop.On.mul

theorem mem_onSites {a : IntegralOperators K} : a ∈ onSites K S ↔ On S (val a).graph := .rfl
theorem onSites_mono : Monotone (onSites K) := fun _ _ l _ o => On.mono o l
theorem commute_of_disjoint {a b} (o : a ∈ onSites K S) (p : b ∈ onSites K T) (d : Disjoint S T) : Commute a b := IntegralOperators.commute o (On.compl p d)

theorem rat_mem (q : ℚ →+* IntegralOperators K) (c) : q c ∈ onSites K S := ⟨∅, by simp, by simp, fun g _ => by rw [← graph_copy, ← RingHom.comp_apply (copy g), RingHom.ext_rat (.comp _ q) q]⟩

theorem image_le_of_on {a} (o : a ∈ onSites K S) {X : K.Sub Unit} (p : On Sᶜ X) : (val a).image X ≤ X := by
  obtain ⟨T, l, c, o⟩ := On.exists_countable o
  obtain ⟨e, k, -, rfl⟩ := exists_proj_off c (On.mono p (Set.compl_subset_compl.2 l))
  rw [← IntegralOperators.range_mul, IntegralOperators.commute o k, IntegralOperators.range_mul]; exact Lin.Map.image_mono _ le_top

variable (n K) in
structure Factor where
  Y : Scheme n
  q : ℕ
  [neZero : NeZero q]
  cut : Y.Cut q
  dim : (Fin 2 → ℕ) → ℕ
  sites : Set Site
  act (a b : Fin 2 → ℕ) (x y : ℕ) : Y.B →+ IntegralOperators K
  countable : sites.Countable
  act_mem (a b : Fin 2 → ℕ) (x y : ℕ) (s : Y.B) : act a b x y s ∈ onSites K sites
  act_mul {a b c : Fin 2 → ℕ} {s t : Y.B} : s ∈ Y.nets.hom b c → t ∈ Y.nets.hom a b → ∀ x z, ∑ y ∈ range (dim b), act b c y z s * act a b x y t = act a c x z (s * t)
  small (t : ℝ) : ∀ᶠ k : ℕ in atTop, ∀ a x y, power K t ∣ act a a x y (cut.ϖ ^ k)

attribute [instance] Factor.neZero

variable (n K ι) in
@[ext] structure Factors where
  get : ι → Factor n K
  disjoint : Pairwise fun i j => Disjoint (get i).sites (get j).sites
  rat : Nonempty (ℚ →+* IntegralOperators K)

variable (K ι) in
abbrev Family := (ι × Fin 2 → ℕ) → K.Sub Unit

namespace Factors
variable (R : Factors n K ι) {P Q : Family K ι} {f : ι₁ → ι} {g : ι₂ → ι}

abbrev comap (f : ι₁ → ι) (h : Injective f) : Factors n K ι₁ := ⟨fun i => R.get (f i), fun _ _ z => R.disjoint (h.ne z), R.rat⟩

def Stable (P : Family K ι) : Prop := ∀ i a b, (∀ j ≠ i, curry a j = curry b j) → ∀ s ∈ (R.get i).Y.nets.hom (curry a i) (curry b i), ∀ x y,
  (val ((R.get i).act (curry a i) (curry b i) x y s)).image (P a) ≤ P b

variable {R}

theorem Stable.top : R.Stable ⊤ := fun _ _ _ _ _ _ _ _ => le_top
theorem Stable.inf (h : R.Stable P) (k : R.Stable Q) : R.Stable (P ⊓ Q) := fun i a b e s m x y =>
  le_inf ((Lin.Map.image_mono _ inf_le_left).trans (h i a b e s m x y)) ((Lin.Map.image_mono _ inf_le_right).trans (k i a b e s m x y))
theorem Stable.sup (h : R.Stable P) (k : R.Stable Q) : R.Stable (P ⊔ Q) := fun i a b e s m x y =>
  (Lin.Map.image_sup ..).trans_le (sup_le_sup (h i a b e s m x y) (k i a b e s m x y))

variable (R) [Fintype ι] [DecidableEq ι] {a b c : ι × Fin 2 → ℕ} {x y z : ι → ℕ}

def mul : (∀ i, onSites K (R.get i).sites) →* IntegralOperators K :=
  .noncommPiCoprod (fun _ => (Subring.subtype _).toMonoidHom) fun _ _ z a b => commute_of_disjoint a.2 b.2 (R.disjoint z)

@[simp] theorem mul_single (i u) : R.mul (Pi.mulSingle i u) = u := MonoidHom.noncommPiCoprod_mulSingle ..

omit [DecidableEq ι] in
theorem mul_update {_ : DecidableEq ι} (u i v) : R.mul (update u i v) = v * R.mul (update u i 1) := by
  rw [← R.mul_single i v, ← map_mul]; simp [Pi.mulSingle, ← update_mul]

theorem mul_mem (l : ∀ i, (R.get i).sites ⊆ S) (u) : R.mul u ∈ onSites K S := by
  induction u using pi_induction with
  | one => simp
  | mul _ _ h k => simpa using MulMemClass.mul_mem h k
  | mulSingle i u => simpa using onSites_mono (l i) u.2

abbrev nets : Nets (ι × Fin 2) n := Scheme.prod fun i => (R.get i).Y

def entries (a b : ι × Fin 2 → ℕ) (x y : ι → ℕ) (i) (s : (R.get i).Y.B) : onSites K (R.get i).sites := ⟨_, (R.get i).act_mem (curry a i) (curry b i) (x i) (y i) s⟩

theorem exists_entry (a b x y) : ∃ e : R.nets.B →+ IntegralOperators K, ∀ s, e (pi.pure _ s) = R.mul fun i => R.entries a b x y i (s i) := by
  let _ := Amalgam.ratAlgebra R.rat.some
  have e {_ : DecidableEq ι} s i t : R.mul (fun j => R.entries a b x y j (update s i t j)) = _ :=
    (congrArg _ (funext (apply_update (R.entries a b x y) s i t))).trans (R.mul_update ..)
  exact ⟨(PiTensorProduct.lift (R := ℚ) (s := fun i => (R.get i).Y.B) ⟨fun s => R.mul fun i => R.entries a b x y i (s i),
    fun _ _ _ _ => by simp only [e]; simp [entries, add_mul], fun _ _ _ _ => by simp only [e]; simp [entries, map_rat_smul]⟩).toAddMonoidHom,
      fun _ => PiTensorProduct.lift.tprod _⟩

def entry (a b : ι × Fin 2 → ℕ) (x y : ι → ℕ) : R.nets.B →+ IntegralOperators K := (R.exists_entry a b x y).choose
theorem entry_pure (s) : R.entry a b x y (pi.pure _ s) = R.mul fun i => R.entries a b x y i (s i) := (R.exists_entry a b x y).choose_spec s

theorem entry_mem (l : ∀ i, (R.get i).sites ⊆ S) (s) : R.entry a b x y s ∈ onSites K S := by
  let _ := Amalgam.ratAlgebra R.rat.some
  refine PiTensorProduct.induction_on s (fun c s => ?_) fun s t h k => (R.entry a b x y).map_add s t ▸ add_mem h k
  change R.entry a b x y (c • pi.pure (fun i => (R.get i).Y.nets) s) ∈ _
  rw [map_rat_smul, entry_pure]; exact MulMemClass.mul_mem (rat_mem _ c) (R.mul_mem l _)

@[elab_as_elim] theorem induction {p : R.nets.B → Prop} {s} (m : s ∈ R.nets.hom a b) (zero : p 0) (add : ∀ s t, p s → p t → p (s + t))
    (smul : ∀ (c : ℚ) s, p s → p (c • s)) (pure : ∀ s, (∀ i, s i ∈ (R.get i).Y.nets.hom (curry a i) (curry b i)) → p (pi.pure _ s)) : p s := by
  obtain rfl | ⟨d, rfl, h⟩ := Forms.hom_cases m; exact zero
  exact Submodule.span_induction (p := fun s _ => p s) (s := pi.pure _ '' tuples _ d) (fun _ ⟨s, m, e⟩ => e ▸ pure s fun i => Forms.mem_hom (m i)) zero (fun s t _ _ => add s t) (fun c s _ => smul c s) h

def coords (a : ι × Fin 2 → ℕ) : Finset (ι → ℕ) := Fintype.piFinset fun i => range ((R.get i).dim (curry a i))

theorem mul_sum (t : ι → Finset ℕ) (u : ∀ i, ℕ → onSites K (R.get i).sites) :
    R.mul (fun i => ∑ y ∈ t i, u i y) = ∑ y ∈ Fintype.piFinset t, R.mul fun i => u i (y i) :=
  MultilinearMap.map_sum_finset (R := ℤ) (M₁ := fun i => onSites K (R.get i).sites) (M₂ := IntegralOperators K) ⟨R.mul, fun u i a b => by
    rw [mul_update, R.mul_update u i a, R.mul_update u i b]; exact add_mul .., fun u i c a => by rw [mul_update, R.mul_update u i a]; exact smul_mul_assoc c a.1 _⟩ u t

theorem entry_mul {s t} (h : s ∈ R.nets.hom b c) (k : t ∈ R.nets.hom a b) : ∑ y ∈ R.coords b, R.entry b c y z s * R.entry a b x y t = R.entry a c x z (s * t) := by
  let _ := Amalgam.ratAlgebra R.rat.some
  refine R.induction h (by simp) (by simp +contextual [add_mul, sum_add_distrib]) (by simp +contextual [map_rat_smul, ← smul_sum]) fun s h => ?_
  refine R.induction k (by simp) (by simp +contextual [mul_add, sum_add_distrib]) (by simp +contextual [map_rat_smul, ← smul_sum]) fun t k => ?_
  simp only [← map_mul, entry_pure]
  refine (R.mul_sum _ fun i y => R.entries b c (fun _ => y) z i (s i) * R.entries a b x (fun _ => y) i (t i)).symm.trans (congrArg R.mul (funext fun i => Subtype.ext ?_))
  simpa [entries] using (R.get i).act_mul (h i) (k i) _ _

def action : Action R.nets.degrees (R.coords ·) (IntegralOperators K) :=
  ⟨fun a b x y => R.entry a b x y, fun {a b c s t} h k x z => (sum_coe_sort _ fun y => R.entry b c y z s * R.entry a b x y t).trans (R.entry_mul h k)⟩

theorem action_act (x y) : R.action.act a b x y = R.entry a b x y := rfl

abbrev cuts (i) : (R.get i).Y.Cut (R.get i).q := (R.get i).cut

theorem small : R.action.Small (Scheme.parts R.cuts) := fun t => (eventually_all.2 fun i => (R.get i).small t).exists.imp fun k h i a x y => by
  rw [pi.parts_ϖ, ← map_pow, pi.single_eq, action_act, entry_pure, ← update_eq_self i fun _ => R.entries .., mul_update]
  exact .mul_right (by simpa [entries] using h i _ _ _) _

variable {R} in
theorem Stable.action (h : R.Stable P) : R.action.Stable P := fun a b s m x y => by
  let _ := Amalgam.ratAlgebra R.rat.some
  have mul (u v : IntegralOperators K) X : (val (u * v)).image X = (val u).image ((val v).image X) := by ext; simp
  rw [action_act]
  refine R.induction m (by simp [SetLike.le_def]) (fun s t h k => ?_) (fun c s h => ?_) fun s m => ?_
  · rw [Lin.Map.image_le_iff] at *; exact fun v m => by simpa using add_mem (Lin.Map.mem_preimage.1 (h m)) (Lin.Map.mem_preimage.1 (k m))
  · grw [map_rat_smul, Algebra.smul_def, mul, h]; exact image_le_of_on (S := ∅) (rat_mem _ c) (by simp)
  suffices ∀ (T : Finset ι) c, (val (T.noncommProd (fun i => (R.entries a b x y i (s i)).1) c)).image (P a) ≤ P (uncurry (T.piecewise (curry b) (curry a))) by
    rw [entry_pure]; exact (this univ fun i _ j _ z => commute_of_disjoint (Subtype.prop _) (Subtype.prop _) (R.disjoint z)).trans (by simp)
  intro T
  induction T using Finset.induction with
  | empty => simp [SetLike.le_def]
  | insert i T z k =>
    intro c
    grw [noncommProd_insert_of_notMem _ _ _ _ z, mul, k]
    have := h i (uncurry (T.piecewise (curry b) (curry a))) (uncurry ((insert i T).piecewise (curry b) (curry a))) (by simp +contextual [Finset.piecewise])
    simp only [curry_uncurry, piecewise_insert_self, piecewise_eq_of_notMem _ _ _ z] at this
    exact this _ (m i) _ _

structure Has (l : Filter I) (P : I → Family K ι) (x : ℝ) : Prop where
  stable (i : I) : R.Stable (P i)
  out : Action.Has (Scheme.total R.cuts) l (fun i => R.action.part (P i)) x

variable (h : Bijective (Sum.elim f g))

abbrev left : Factors n K ι₁ := R.comap f (h.1.comp Sum.inl_injective)
abbrev right : Factors n K ι₂ := R.comap g (h.1.comp Sum.inr_injective)

variable [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

abbrev splitting := pi.splitting (fun i => (R.cuts i).parts) h.1

theorem mul_split (u) : R.mul u = (R.right h).mul (fun i => u (g i)) * (R.left h).mul fun i => u (f i) := by
  have ne i j : f i ≠ g j := h.1.ne Sum.inl_ne_inr
  have one {ι₁ : Type} [DecidableEq ι₁] {f : ι₁ → ι} (h : Injective f) i u :
      (fun j => Pi.mulSingle (M := fun i => onSites K (R.get i).sites) (f i) u (f j)) = Pi.mulSingle i u :=
    update_comp_eq_of_injective' (1 : ∀ i, onSites K (R.get i).sites) h i u
  induction u using pi_induction with
  | one => simp [← Pi.one_def]
  | mul u v a b =>
    rw [map_mul, a, b]; refine .trans (Commute.mul_mul_mul_comm ?_ ..) congr($(map_mul ..) * $(map_mul ..)).symm
    exact commute_of_disjoint (mul_mem _ (Set.subset_iUnion _) _) (mul_mem _ (Set.subset_iUnion _) _) (by simpa using fun j i => R.disjoint (ne i j))
  | mulSingle i u =>
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ : (∃ j, f j = i) ∨ ∃ j, g j = i := by simpa using h.2 i
    · rw [one (f := f) (h.1.comp Sum.inl_injective), (R.left h).mul_single]; simp [(ne _ _).symm, ← Pi.one_def]
    · rw [one (f := g) (h.1.comp Sum.inr_injective), (R.right h).mul_single]; simp [ne, ← Pi.one_def]

theorem entry_split (s t) : R.entry a b x y ((R.splitting h).right.φ t * (R.splitting h).left.φ s) =
    (R.right h).entry (a ∘ Prod.map g id) (b ∘ Prod.map g id) (x ∘ g) (y ∘ g) t * (R.left h).entry (a ∘ Prod.map f id) (b ∘ Prod.map f id) (x ∘ f) (y ∘ f) s := by
  let _ := Amalgam.ratAlgebra R.rat.some
  have ne i j : f i ≠ g j := h.1.ne Sum.inl_ne_inr
  have push {ι₁ : Type} [Fintype ι₁] [DecidableEq ι₁] {f : ι₁ → ι} (k : Injective f) s : ∃ u, pi.pushHom (fun i => (R.get i).Y.nets) k (pi.pure _ s) = pi.pure _ u ∧
      (∀ i, u (f i) = s i) ∧ ∀ i, (∀ j, f j ≠ i) → u i = 1 := by
    induction s using pi_induction with
    | one => exact ⟨1, by simp⟩
    | mul _ _ a b => exact a.elim fun u a => b.elim fun v b => ⟨u * v, by simp +contextual [a, b]⟩
    | mulSingle i u => exact ⟨Pi.mulSingle (f i) u, pi.hom_single (fun i => (R.get i).Y.nets) k i u, congrFun (update_comp_eq_of_injective' (1 : ∀ i, (R.get i).Y.B) k i u),
        fun _ z => Pi.mulSingle_eq_of_ne (z i).symm _⟩
  have ind {ι₁ : Type} [Fintype ι₁] [DecidableEq ι₁] {A : ι₁ → Nets (Fin 2) n} (p : (Nets.pi A).B → Prop) (a : ∀ (c : ℚ) s, p (c • pi.pure A s))
    (b : ∀ s t, p s → p t → p (s + t)) s : p s := PiTensorProduct.induction_on s a b
  have p : Injective f := h.1.comp Sum.inl_injective
  have q : Injective g := h.1.comp Sum.inr_injective
  change R.entry a b x y (pi.pushHom (fun i => (R.get i).Y.nets) q t * pi.pushHom (fun i => (R.get i).Y.nets) p s) = _
  revert s; refine ind _ (fun c s => ?_) (by simp +contextual [mul_add])
  revert t; refine ind _ (fun d t => ?_) (by simp +contextual only [add_mul, map_add, implies_true])
  obtain ⟨u, e, a, b⟩ := push p s
  obtain ⟨v, e', a', b'⟩ := push q t
  simp only [map_rat_smul, smul_mul_assoc, mul_smul_comm, e, e', ← map_mul, entry_pure]
  rw [R.mul_split h]
  simp only [Pi.mul_apply, a, a', b _ (ne · _), fun i => b' (f i) fun j => (ne i j).symm, mul_one, one_mul]; rfl

end Factors
end SteinbergForms.Lifting.Field
