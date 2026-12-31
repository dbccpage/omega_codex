import Gln.Results.AllFields.RestrictedTensorProducts.Steps

set_option autoImplicit false

open NumberField Filter Matrix PiTensorProduct Module
open scoped TensorProduct Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.FlathDecomposition
open RamanujanSelberg AutomorphicRepresentation
open LocalCorrespondence (lf)
open LanglandsQuotient (IsGKSubmodule)

namespace ProductAux
section
variable {O Z : Type} [AddCommGroup Z] [Module ℂ Z] {W V : Submodule ℂ Z}

theorem mk_eq (f g : V) : (W.submoduleOf V).mkQ f = (W.submoduleOf V).mkQ g ↔ f.1 - g.1 ∈ W :=
  Submodule.Quotient.eq (W.submoduleOf V)

theorem mk_zero (f : V) : (W.submoduleOf V).mkQ f = 0 ↔ f.1 ∈ W :=
  Submodule.Quotient.mk_eq_zero (W.submoduleOf V)

variable (W V) in
theorem exists_section : ∃ s : Subquotient₂ W V →ₗ[ℂ] V, ∀ x, (W.submoduleOf V).mkQ (s x) = x := by
  obtain ⟨s, hs⟩ := (W.submoduleOf V).mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ _)
  exact ⟨s, fun x => LinearMap.congr_fun hs x⟩

theorem induces_sub {D : O → Z → Z} {A : O → End ℂ (Subquotient₂ W V)} (h : Induces W V D A) (o : O) (f g : V)
    (e : (W.submoduleOf V).mkQ g = A o ((W.submoduleOf V).mkQ f)) : g.1 - D o f.1 ∈ W := by
  obtain ⟨m, q⟩ := h o f
  exact (mk_eq g ⟨D o f.1, m⟩).1 (e.trans q)

theorem induces_eq {D : O → Z → Z} {A : O → End ℂ (Subquotient₂ W V)} (h : Induces W V D A) (o : O) (f g : V)
    (e : g.1 - D o f.1 ∈ W) : (W.submoduleOf V).mkQ g = A o ((W.submoduleOf V).mkQ f) := by
  obtain ⟨m, q⟩ := h o f
  exact ((mk_eq g ⟨D o f.1, m⟩).2 e).trans q.symm

theorem occurs_of {Y : Type} [AddCommGroup Y] [Module ℂ Y] {D : O → Z → Z} {A : O → End ℂ (Subquotient₂ W V)} (h : Induces W V D A)
    (b : O → End ℂ Y) (T : Y →ₗ[ℂ] Z) (h0 : ∃ y, T y ∉ W) (h1 : ∀ y, T y ∈ V ∧ ∀ o, T (b o y) - D o (T y) ∈ W) : Occurs b A := by
  refine ⟨(W.submoduleOf V).mkQ ∘ₗ T.codRestrict V fun y => (h1 y).1, fun z => ?_, fun o y => ?_⟩
  · obtain ⟨y, hy⟩ := h0
    exact hy ((mk_zero ⟨T y, (h1 y).1⟩).1 (LinearMap.congr_fun z y))
  · exact induces_eq h o ⟨T y, (h1 y).1⟩ ⟨T (b o y), (h1 _).1⟩ ((h1 y).2 o)

theorem onto_of {M : Type} [AddCommGroup M] [Module ℂ M] (hWV : W ≤ V) (R : Submodule ℂ M) (L : M →ₗ[ℂ] Subquotient₂ W V) (hL : R.map L = ⊤)
    (s : Subquotient₂ W V →ₗ[ℂ] V) (hs : ∀ x, (W.submoduleOf V).mkQ (s x) = x) : R.map (V.subtype ∘ₗ s ∘ₗ L) ⊔ W = V := by
  refine le_antisymm (sup_le ?_ hWV) fun f hf => ?_
  · rintro _ ⟨t, -, rfl⟩
    exact (s (L t)).2
  · have : (W.submoduleOf V).mkQ ⟨f, hf⟩ ∈ R.map L := by rw [hL]; trivial
    obtain ⟨t, ht, e⟩ := this
    have w : f - (s (L t)).1 ∈ W := (mk_eq ⟨f, hf⟩ (s (L t))).1 (by rw [hs, e])
    exact Submodule.mem_sup.2 ⟨(s (L t)).1, ⟨t, ht, rfl⟩, _, w, add_sub_cancel _ _⟩

theorem foldr_act {ι κ : Type} [DecidableEq ι] {P Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)]
    {D : ∀ i, P i → Z → Z} {a : ∀ i, P i → End ℂ (Subquotient₂ W V)} (h : ∀ i, Induces W V (D i) (a i)) (b : ∀ i, P i → End ℂ (Y i))
    (m : (∀ i, Y i) → Subquotient₂ W V) (hm : ∀ y i o, m (Function.update y i (b i o (y i))) = a i o (m y))
    (j : κ → ι) (hj : Function.Injective j) (o : ∀ k, P (j k)) (y : ∀ i, Y i) (f : V) (hf : (W.submoduleOf V).mkQ f = m y)
    (l : List κ) : l.Nodup → ∀ z : ∀ i, Y i, (∀ k ∈ l, z (j k) = b (j k) (o k) (y (j k))) → (∀ p, (∀ k ∈ l, j k ≠ p) → z p = y p) →
      ∃ g : V, g.1 = l.foldr (fun k u => D (j k) (o k) u) f.1 ∧ (W.submoduleOf V).mkQ g = m z := by
  induction l with
  | nil =>
    intro _ z _ h2
    obtain rfl : z = y := funext fun p => h2 p fun k hk => by cases hk
    exact ⟨f, rfl, hf⟩
  | cons v l ih =>
    intro nd z h1 h2
    obtain ⟨hv, nd'⟩ := List.nodup_cons.1 nd
    obtain ⟨g, e1, e2⟩ := ih nd' (Function.update z (j v) (y (j v))) (fun k hk => by
        have : j k ≠ j v := fun e => hv (hj e ▸ hk)
        rw [Function.update_of_ne this]
        exact h1 k (List.mem_cons_of_mem _ hk)) (fun p hp => by
        by_cases e : p = j v
        · subst e; rw [Function.update_self]
        · rw [Function.update_of_ne e]
          refine h2 p fun k hk => ?_
          rcases List.mem_cons.1 hk with rfl | hk
          · exact fun e' => e e'.symm
          · exact hp k hk)
    obtain ⟨mem, q⟩ := h (j v) (o v) g
    refine ⟨⟨_, mem⟩, by rw [List.foldr_cons, ← e1], ?_⟩
    rw [← q, e2, ← hm, Function.update_self, Function.update_idem, ← h1 v List.mem_cons_self, Function.update_eq_self]
end

theorem rightTranslate_list_prod {κ H : Type} [Group H] (g : κ → H) (φ : H → ℂ) (l : List κ) :
    rt (l.map g).prod φ = l.foldr (fun k u => rt (g k) u) φ := by
  induction l with
  | nil => funext x; simp [rt]
  | cons v l ih => rw [List.foldr_cons, ← ih]; funext x; simp [rt, mul_assoc]

theorem eventually_sum {α β : Type} [Finite β] {P : α ⊕ β → Prop} : (∀ᶠ p in cofinite, P p) ↔ ∀ᶠ v in cofinite, P (.inl v) := by
  refine ⟨fun h => Sum.inl_injective.tendsto_cofinite.eventually h, fun h => ?_⟩
  rw [eventually_cofinite] at h ⊢
  refine ((h.image Sum.inl).union (Set.finite_range Sum.inr)).subset ?_
  rintro (v | w) hp
  · exact .inl ⟨v, hp, rfl⟩
  · exact .inr ⟨w, rfl⟩

theorem restricted_congr {ι : Type} {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)] {e e' : ∀ i, Y i}
    (h : ∀ᶠ i in cofinite, e' i = e i) : restricted e' = restricted e := by
  refine congrArg (Submodule.span ℂ) (Set.ext fun t => exists_congr fun y => and_congr_left' ⟨fun q => ?_, fun q => ?_⟩)
  · exact (q.and h).mono fun i r => r.1.trans r.2
  · exact (q.and h).mono fun i r => r.1.trans r.2.symm

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def loc (c : Components F n) (br : ∀ w, UnitaryMatrices n ℝ ⊕ Matrix (Fin n) (Fin n) ℝ → End ℂ (Subquotient₂ (c.re w).N (c.re w).Q))
    (bc : ∀ w, UnitaryMatrices n ℂ ⊕ Matrix (Fin n) (Fin n) ℂ → End ℂ (Subquotient₂ (c.co w).N (c.co w).Q)) : ∀ p, Op n p → End ℂ (c.V p)
  | .inl v => fun g => (c.fin v).π g
  | .inr (.inl w) => br w
  | .inr (.inr w) => bc w

variable (n) in
def compact : ∀ p : Place F, Set (Op n p)
  | .inl v => (KO v n : Set (GL (Fin n) (v.adicCompletion F)))
  | .inr _ => ∅

end ProductAux
open ProductAux

theorem asProduct : AsProduct := by
  intro hD hI hP hB hBi hLI hL hLF hA hG F _ _ n π c hc
  obtain ⟨a, ha, hJ⟩ := hG F n π
  have hWV : π.W ≤ π.V := π.irr.2.2.1.le
  choose br hbr using fun w : RealPlace F =>
    (hLI ℝ n).1 (c.re w).N (c.re w).Q ⟨(c.re w).irr.2.1, (c.re w).smooth⟩ (c.re w).irr.1 (c.re w).irr.2.2.1.le
  choose bc hbc using fun w : ComplexPlace F =>
    (hLI ℂ n).1 (c.co w).N (c.co w).Q ⟨(c.co w).irr.2.1, (c.co w).smooth⟩ (c.co w).irr.1 (c.co w).irr.2.2.1.le
  have hS : ∀ p, Simple (loc c br bc p) ∧ Schur (loc c br bc p) := by
    rintro (v | w | w)
    · exact ⟨(hLF F n v (c.fin v)).1, (hLF F n v (c.fin v)).2.1⟩
    · have := (hLI ℝ n).2 (c.re w) (br w) (hbr w)
      exact ⟨this.1, hD _ _ (br w) this.1 this.2⟩
    · have := (hLI ℂ n).2 (c.co w) (bc w) (hbc w)
      exact ⟨this.1, hD _ _ (bc w) this.1 this.2⟩
  have hO : ∀ p, Occurs (loc c br bc p) (a p) := by
    rintro (v | w | w)
    · obtain ⟨T, h0, h1⟩ := hc.1 v
      exact occurs_of (ha (.inl v)) (loc c br bc (.inl v)) T h0 h1
    · exact (hL ℝ n (G F n) (realPlaceEmbedding₂ w) π.W π.V (c.re w).N (c.re w).Q (a (.inr (.inl w))) (br w) hWV (c.re w).irr.2.2.1.le
        (ha (.inr (.inl w))) (hbr w)).1 (hc.2.1 w)
    · exact (hL ℂ n (G F n) (complexPlaceAdelicEmbedding w) π.W π.V (c.co w).N (c.co w).Q (a (.inr (.inr w))) (bc w) hWV (c.co w).irr.2.2.1.le
        (ha (.inr (.inr w))) (hbc w)).1 (hc.2.2 w)
  have hfix : ∀ x : Subquotient₂ π.W π.V, ∀ᶠ v in cofinite, ∀ k ∈ KO v n, a (.inl v) k x = x := by
    intro x
    obtain ⟨f, rfl⟩ := (π.W.submoduleOf π.V).mkQ_surjective x
    refine ((hA F n).1 f.1 (π.aut f.1 f.2).toSmFin).mono fun v hv k hk => ?_
    refine (induces_eq (ha (.inl v)) k f f ?_).symm
    have : globalOperatorAction (.inl v) k f.1 = f.1 := hv k hk
    rw [this, sub_self]
    exact zero_mem _
  refine ⟨?_, fun e he => ?_⟩
  · have nt : Nontrivial (Subquotient₂ π.W π.V) := hJ.2.1
    obtain ⟨x, hx⟩ := exists_ne (0 : Subquotient₂ π.W π.V)
    have ex : ∀ v : Pl F, ∃ y : (c.fin v).V, (∀ k ∈ KO v n, a (.inl v) k x = x) →
        y ≠ 0 ∧ ∀ y' : (c.fin v).V, (∀ k ∈ KO v n, (c.fin v).π k y' = y') ↔ ∃ r : ℂ, y' = r • y := by
      intro v
      obtain ⟨J, E, hE⟩ := hI (Place F) (Subquotient₂ π.W π.V) (c.V (.inl v)) (Op n) a (.inl v) (loc c br bc (.inl v)) hJ (hS _).1 (hO _)
      have : E x ≠ 0 := fun z => hx (E.map_eq_zero_iff.1 z)
      obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 this
      refine ⟨E x j, fun hv => ?_⟩
      have fx : ∀ k ∈ KO v n, (c.fin v).π k (E x j) = E x j := fun k hk =>
        (hE k x j).symm.trans (congrArg (fun u => E u j) (hv k hk))
      refine ⟨hj, fun y' => ⟨fun q => (hLF F n v (c.fin v)).2.2 _ y' fx q hj, ?_⟩⟩
      rintro ⟨r, rfl⟩ k hk
      exact (map_smul ((c.fin v).π k) r _).trans (congrArg (fun u : (c.fin v).V => r • u) (fx k hk))
    choose e₀ he₀ using ex
    exact ⟨fun p => Sum.rec (motive := fun p => c.V p) e₀ (fun _ => 0) p, (hfix x).mono he₀⟩
  obtain ⟨x, e', hx, hee, hf⟩ := hP (Place F) (Subquotient₂ π.W π.V) (Op n) (fun p => c.V p) a (loc c br bc) e hJ hS hO (compact n)
    (eventually_sum.2 (he.mono fun v hv y hy => (hv.2 y).1 hy)) fun x => eventually_sum.2 (hfix x)
  obtain ⟨m, hme, hm⟩ := hB (Place F) (Subquotient₂ π.W π.V) (Op n) (fun p => c.V p) a (loc c br bc) e' hJ hS x hx hf
  obtain ⟨on, inj⟩ := hBi (Place F) (Subquotient₂ π.W π.V) (Op n) (fun p => c.V p) a (loc c br bc) e' hJ hS m (hme ▸ hx) hm
  rw [restricted_congr hee] at on inj
  obtain ⟨s, hs⟩ := exists_section π.W π.V
  have hT : ∀ y, (π.V.subtype ∘ₗ s ∘ₗ PiTensorProduct.lift m) (tprod ℂ y) = (s (m y)).1 := fun y =>
    congrArg (fun u => (s u).1) (PiTensorProduct.lift.tprod (φ := m) y)
  have hm' : ∀ (d : DecidableEq (Place F)) (y : ∀ p, c.V p) p o u,
      (s (m (Function.update y p (loc c br bc p o u)))).1 - globalOperatorAction p o (s (m (Function.update y p u))).1 ∈ π.W := by
    intro d y p o u
    have hm₀ : ∀ z : ∀ p, c.V p, m (Function.update z p (loc c br bc p o (z p))) = a p o (m z) := by
      obtain rfl : d = fun p q => Classical.propDecidable (p = q) := Subsingleton.elim _ _
      exact fun z => hm z p o
    refine induces_sub (ha p) o _ _ ?_
    rw [hs, hs, ← hm₀, Function.update_self, Function.update_idem]
  refine ⟨π.V.subtype ∘ₗ s ∘ₗ PiTensorProduct.lift m, onto_of hWV _ _ on s hs, fun t ht z => inj t ht ?_, ?_, ?_, ?_⟩
  · rw [← hs (PiTensorProduct.lift m t)]
    exact (mk_zero _).2 z
  · intro h g y y' hy hg h1 h2
    rw [hT, hT]
    obtain ⟨gK, ap⟩ := ((hA F n).2 h).2 g hg
    obtain ⟨S, hS'⟩ := ap (s (m y)).1 (π.aut _ (s (m y)).2).toSmFin
    have good : ∀ᶠ v in cofinite, y' (.inl v) = y (.inl v) := by
      refine (((eventually_sum.1 hy).and gK).and he).mono fun v hv => (h1 v).trans ?_
      exact (hv.2.2 (y (.inl v))).2 ⟨1, hv.1.1.trans (one_smul ℂ _).symm⟩ _ hv.1.2
    have fin := eventually_cofinite.1 good
    obtain ⟨u, e1, e2⟩ := @foldr_act _ _ _ _ _ _ _ (fun p q => Classical.propDecidable (p = q)) _ _ _ _ _ _ ha (loc c br bc) m hm
      Sum.inl Sum.inl_injective g y (s (m y)) (hs _) (S ∪ fin.toFinset).toList (Finset.nodup_toList _) y' (fun v _ => h1 v) (by
        rintro (v | w) hp
        · by_contra ne
          exact hp v (Finset.mem_toList.2 (Finset.mem_union_right _ (fin.mem_toFinset.2 ne))) rfl
        · exact h2 w)
    rw [hS' _ (Finset.nodup_toList (S ∪ fin.toFinset)) fun v hv => Finset.mem_toList.2 (Finset.mem_union_left _ hv), rightTranslate_list_prod]
    have w := (mk_eq (s (m y')) u).1 ((hs _).trans e2.symm)
    rw [e1] at w
    exact w
  · intro w o f f' y _ hf
    rw [hT, hT, induces_eq (hbr w) o f f' (by rw [hf, sub_self]; exact zero_mem _)]
    exact hm' _ y (.inr (.inl w)) o _
  · intro w o f f' y _ hf
    rw [hT, hT, induces_eq (hbc w) o f f' (by rw [hf, sub_self]; exact zero_mem _)]
    exact hm' _ y (.inr (.inr w)) o _

end MainClauses.ArithmeticGeometry.FlathDecomposition
