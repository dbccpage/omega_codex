import Mathlib
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Semisimple
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Chevalley.Main
import Gln.Motives.AbelianVarieties.Weights.Examples.Semisimplification

noncomputable section
namespace AbelianMotives.ChevalleyTensorSemisimple
open Module Matrix Cardinal
open GaussianFoundations.SlidingFunctions (IsStable IsSemisimple)

variable {k L G V U : Type} [Field k] [Field L] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
  {ρ : Representation k G V} {π : Representation k G U} {A : Subalgebra k (G → k)}

section
variable {d : ℕ}

variable (G k) in
def entries : Subalgebra k (G → k) := Algebra.adjoin k
  {x | ∃ (m : ℕ) (R : G →* Matrix (Fin m) (Fin m) k) (a b : Fin m), IsSemisimple R ∧ x = fun g => R g a b}

theorem isSemisimple_map [CharZero k] [CharZero L] {H : Subgroup G} (j : k →+* L) (R : H →* Matrix (Fin d) (Fin d) k) :
    IsSemisimple (j.mapMatrix.toMonoidHom.comp R) ↔ IsSemisimple R := by
  rw [GaussianFoundations.SlidingFunctions.Systems.isSemisimple_iff, GaussianFoundations.SlidingFunctions.Systems.isSemisimple_iff, GaussianFoundations.SlidingFunctions.Systems.tight_map]

theorem exists_finite (R : G →* Matrix (Fin d) (Fin d) k) :
    ∃ T : Set G, T.Finite ∧ ∀ H : Subgroup G, T ⊆ H → (IsSemisimple (R.comp H.subtype) ↔ IsSemisimple R) := by
  obtain ⟨t, sub, -, sp, -⟩ := Submodule.exists_finset_span_eq_linearIndepOn k (Set.range R)
  choose f hf using fun x : t => sub x.2
  refine ⟨Set.range f, Set.finite_range f, fun H le => ?_⟩
  have e (W : Submodule k (Fin d → k)) : IsStable (R.comp H.subtype) W ↔ IsStable R W := by
    refine ⟨fun h g v hv => ?_, fun h g => h g.1⟩
    have m : R g ∈ Submodule.span k (t : Set (Matrix (Fin d) (Fin d) k)) := sp ▸ Submodule.subset_span ⟨g, rfl⟩
    generalize R g = x at m
    induction m using Submodule.span_induction with
    | mem x hx =>
      have := h ⟨f ⟨x, hx⟩, le ⟨_, rfl⟩⟩ v hv
      change R (f ⟨x, hx⟩) *ᵥ v ∈ W at this
      rwa [hf] at this
    | zero => rw [zero_mulVec]; exact W.zero_mem
    | add x y _ _ a b => rw [add_mulVec]; exact W.add_mem a b
    | smul c x _ a => rw [smul_mulVec]; exact W.smul_mem c a
  exact forall_congr' fun W => imp_congr (e W) (exists_congr fun W' => and_congr_left' (e W'))

theorem exists_finite_entries {f : G → k} (h : f ∈ entries k G) :
    ∃ T : Set G, T.Finite ∧ ∀ H : Subgroup G, T ⊆ H → (fun g : H => f g) ∈ entries k H := by
  induction h using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨m, R, a, b, s, rfl⟩ := hx
    obtain ⟨T, fin, h⟩ := exists_finite R
    exact ⟨T, fin, fun H le => Algebra.subset_adjoin ⟨m, R.comp H.subtype, a, b, (h H le).2 s, rfl⟩⟩
  | algebraMap c => exact ⟨∅, Set.finite_empty, fun H _ => (entries k H).algebraMap_mem c⟩
  | add x y _ _ a b =>
    obtain ⟨T, fin, h⟩ := a
    obtain ⟨T', fin', h'⟩ := b
    exact ⟨T ∪ T', fin.union fin', fun H le =>
      (entries k H).add_mem (h H (Set.subset_union_left.trans le)) (h' H (Set.subset_union_right.trans le))⟩
  | mul x y _ _ a b =>
    obtain ⟨T, fin, h⟩ := a
    obtain ⟨T', fin', h'⟩ := b
    exact ⟨T ∪ T', fin.union fin', fun H le =>
      (entries k H).mul_mem (h H (Set.subset_union_left.trans le)) (h' H (Set.subset_union_right.trans le))⟩

theorem exists_descent (R : G →* Matrix (Fin d) (Fin d) k) (F : Subfield k) (h : ∀ g a b, R g a b ∈ F) :
    ∃ R₀ : G →* Matrix (Fin d) (Fin d) F, F.subtype.mapMatrix.toMonoidHom.comp R₀ = R := by
  let r (g : G) : Matrix (Fin d) (Fin d) F := Matrix.of fun a b => ⟨R g a b, h g a b⟩
  have e (g) : F.subtype.mapMatrix (r g) = R g := rfl
  have inj : Function.Injective (F.subtype.mapMatrix : Matrix (Fin d) (Fin d) F → _) :=
    Matrix.map_injective Subtype.val_injective
  exact ⟨⟨⟨r, inj (by rw [e, map_one, map_one])⟩, fun g g' => inj (by rw [map_mul, e, e, e, map_mul])⟩, MonoidHom.ext e⟩

theorem exists_countable_entries [CharZero k] [CharZero L] {H : Subgroup G} [Countable H] {f : H → k} (h : f ∈ entries k H) :
    ∃ T : Set k, T.Countable ∧ ∀ F : Subfield k, T ⊆ F → ∀ j : F →+* L,
      ∃ f₀ : H → F, (∀ g, (f₀ g : k) = f g) ∧ (fun g => j (f₀ g)) ∈ entries L H := by
  induction h using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨m, R, a, b, s, rfl⟩ := hx
    refine ⟨_, Set.countable_range fun p : H × Fin m × Fin m => R p.1 p.2.1 p.2.2, fun F le j => ?_⟩
    obtain ⟨R₀, rfl⟩ := exists_descent R F fun g a b => le ⟨(g, a, b), rfl⟩
    exact ⟨fun g => R₀ g a b, fun _ => rfl, Algebra.subset_adjoin ⟨m, j.mapMatrix.toMonoidHom.comp R₀, a, b,
      (isSemisimple_map j R₀).2 ((isSemisimple_map F.subtype R₀).1 s), rfl⟩⟩
  | algebraMap c =>
    exact ⟨{c}, Set.countable_singleton c, fun F le j =>
      ⟨fun _ => ⟨c, le rfl⟩, fun _ => rfl, (entries L H).algebraMap_mem (j ⟨c, le rfl⟩)⟩⟩
  | add x y _ _ a b =>
    obtain ⟨T, c, h⟩ := a
    obtain ⟨T', c', h'⟩ := b
    refine ⟨T ∪ T', c.union c', fun F le j => ?_⟩
    obtain ⟨x₀, e, m⟩ := h F (Set.subset_union_left.trans le) j
    obtain ⟨y₀, e', m'⟩ := h' F (Set.subset_union_right.trans le) j
    refine ⟨fun g => x₀ g + y₀ g, fun g => by rw [Pi.add_apply, ← e, ← e']; rfl, ?_⟩
    simp only [map_add]
    exact (entries L H).add_mem m m'
  | mul x y _ _ a b =>
    obtain ⟨T, c, h⟩ := a
    obtain ⟨T', c', h'⟩ := b
    refine ⟨T ∪ T', c.union c', fun F le j => ?_⟩
    obtain ⟨x₀, e, m⟩ := h F (Set.subset_union_left.trans le) j
    obtain ⟨y₀, e', m'⟩ := h' F (Set.subset_union_right.trans le) j
    refine ⟨fun g => x₀ g * y₀ g, fun g => by rw [Pi.mul_apply, ← e, ← e']; rfl, ?_⟩
    simp only [map_mul]
    exact (entries L H).mul_mem m m'

theorem nonempty_ringHom_complex [CharZero k] (h : #k ≤ 𝔠) : Nonempty (k →+* ℂ) := by
  let P := MvPolynomial ℂ k
  let K := FractionRing P
  let E := AlgebraicClosure K
  let i : k →+* E := (algebraMap K E).comp ((algebraMap P K).comp MvPolynomial.C)
  have : CharZero E := (RingHom.charZero_iff i.injective).1 inferInstance
  have p : #P = 𝔠 := by
    rw [MvPolynomial.cardinalMk_eq_max, mk_complex, sup_eq_right.2 h, sup_eq_left.2 aleph0_le_continuum]
  have q : #K = 𝔠 := (IsFractionRing.cardinalMk P K).trans p
  have r : #E = 𝔠 := le_antisymm ((Algebra.IsAlgebraic.cardinalMk_le_max K E).trans (max_le q.le aleph0_le_continuum))
    (q ▸ mk_le_of_injective (algebraMap K E).injective)
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := E) (L := ℂ) (r ▸ aleph0_lt_continuum)
    (Cardinal.eq.1 (r.trans mk_complex.symm))
  exact ⟨e.toRingHom.comp i⟩

theorem isSemisimple_of_entries [CharZero k] (R : G →* Matrix (Fin d) (Fin d) k)
    (h : ∀ a b, (fun g => R g a b) ∈ entries k G) : IsSemisimple R := by
  choose T fin hT using fun p : Fin d × Fin d => exists_finite_entries (h p.1 p.2)
  obtain ⟨T', fin', hT'⟩ := exists_finite R
  have : Finite ↥(T' ∪ ⋃ p, T p) := fin'.union (Set.finite_iUnion fin)
  let H := (FreeGroup.lift (Subtype.val : ↥(T' ∪ ⋃ p, T p) → G)).range
  have le : T' ∪ ⋃ p, T p ⊆ H := fun g m => ⟨.of ⟨g, m⟩, FreeGroup.lift_apply_of⟩
  have : Countable H := (MonoidHom.rangeRestrict_surjective _).countable
  refine (hT' H (Set.subset_union_left.trans le)).1 ?_
  choose S c hS using fun p : Fin d × Fin d => exists_countable_entries (L := ℂ)
    (hT p H (((Set.subset_iUnion T p).trans Set.subset_union_right).trans le))
  let F := Subfield.closure (⋃ p, S p)
  obtain ⟨j⟩ := nonempty_ringHom_complex (k := F) ((Subfield.cardinalMk_closure_le_max _).trans
    ((max_le (le_aleph0_iff_set_countable.2 (Set.countable_iUnion c)) le_rfl).trans aleph0_le_continuum))
  choose f e m using fun p => hS p F ((Set.subset_iUnion S p).trans Subfield.subset_closure) j
  obtain ⟨R₀, e₀⟩ := exists_descent (R.comp H.subtype) F fun g a b => by
    have := (f (a, b) g).2
    rwa [e] at this
  rw [← e₀, isSemisimple_map, ← isSemisimple_map j]
  refine GaussianFoundations.SlidingFunctions.Chevalley.semisimple _ fun a b => ?_
  have (g : H) : f (a, b) g = R₀ g a b := Subtype.ext ((e (a, b) g).trans (congrFun₂ (DFunLike.congr_fun e₀ g) a b).symm)
  have m := m (a, b)
  simp only [this] at m
  exact m

end

theorem semisimple_iff : ρ.IsSemisimpleRepresentation ↔ ∀ W : Submodule k V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) →
    ∃ W' : Submodule k V, (∀ g, ∀ v ∈ W', ρ g v ∈ W') ∧ IsCompl W W' := Weights.Examples.semisimple_iff

theorem Semisimple.prod (h : ρ.IsSemisimpleRepresentation) (h' : π.IsSemisimpleRepresentation) :
    (ρ.prod π).IsSemisimpleRepresentation := Weights.Examples.semisimple_prod h h'

theorem Semisimple.of_equiv (e : V ≃ₗ[k] U) (he : ∀ g v, e (ρ g v) = π g (e v)) (h : π.IsSemisimpleRepresentation) :
    ρ.IsSemisimpleRepresentation := semisimple_iff.2 fun W hW => by
  obtain ⟨W', s, c⟩ := semisimple_iff.1 h (Submodule.orderIsoMapComap e W) (by
    rintro g _ ⟨v, m, rfl⟩
    exact ⟨_, hW g v m, he g v⟩)
  refine ⟨(Submodule.orderIsoMapComap e).symm W', fun g v (m : e v ∈ W') => show e (ρ g v) ∈ W' from he g v ▸ s g _ m, ?_⟩
  simpa only [OrderIso.symm_apply_apply] using (Submodule.orderIsoMapComap e).symm.isCompl c

theorem Semisimple.dual [FiniteDimensional k V] (h : ρ.IsSemisimpleRepresentation) : ρ.dual.IsSemisimpleRepresentation :=
  semisimple_iff.2 fun W hW => by
    obtain ⟨W', s, c⟩ := semisimple_iff.1 h W.dualCoannihilator fun g v m =>
      (Submodule.mem_dualCoannihilator _).2 fun l hl => by
        have : l (ρ g⁻¹⁻¹ v) = 0 := (Submodule.mem_dualCoannihilator _).1 m _ (hW g⁻¹ l hl)
        rwa [inv_inv] at this
    refine ⟨W'.dualAnnihilator, fun g l m => (Submodule.mem_dualAnnihilator _).2 fun v hv =>
      (Submodule.mem_dualAnnihilator _).1 m _ (s g⁻¹ v hv), ?_⟩
    have := Subspace.isCompl_dualAnnihilator c
    rwa [Subspace.dualCoannihilator_dualAnnihilator_eq] at this

def HasCoeffsIn (ρ : Representation k G V) (A : Subalgebra k (G → k)) : Prop :=
  ∀ (l : Dual k V) (v : V), (fun g => l (ρ g v)) ∈ A

def coeffAlgebra (π : Representation k G U) : Subalgebra k (G → k) := Algebra.adjoin k
  {f | ∃ (l : Dual k U) (v : U), (f = fun g => l (π g v)) ∨ f = fun g => l (π g⁻¹ v)}

theorem hasCoeffsIn_self (ρ : Representation k G V) : HasCoeffsIn ρ (coeffAlgebra ρ) :=
  fun l v => Algebra.subset_adjoin ⟨l, v, .inl rfl⟩

theorem hasCoeffsIn_dual_self [FiniteDimensional k V] (ρ : Representation k G V) : HasCoeffsIn ρ.dual (coeffAlgebra ρ) :=
  fun v l => by
    obtain ⟨v, rfl⟩ := (evalEquiv k V).surjective v
    exact Algebra.subset_adjoin ⟨l, v, .inr rfl⟩

theorem sum_mul_mem {ι : Type} [Fintype ι] {x y : ι → G → k} {f : G → k} (hx : ∀ i, x i ∈ A) (hy : ∀ i, y i ∈ A)
    (e : ∀ g, f g = ∑ i, x i g * y i g) : f ∈ A := by
  have : f = ∑ i, x i * y i := funext fun g => by rw [e, Finset.sum_apply]; rfl
  exact this ▸ A.sum_mem fun i _ => A.mul_mem (hx i) (hy i)

theorem dual_eq_sum {ι : Type} [Fintype ι] (b : Basis ι k V) (l : Dual k V) (v : V) : l v = ∑ i, b.repr v i * l (b i) := by
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul]

theorem hasCoeffsIn_of_basis {ι : Type} [Fintype ι] (b : Basis ι k V) (h : ∀ i j, (fun g => b.repr (ρ g (b j)) i) ∈ A) :
    HasCoeffsIn ρ A := fun l v =>
  sum_mul_mem (fun j => A.algebraMap_mem (b.repr v j))
    (fun j => sum_mul_mem (h · j) (fun i => A.algebraMap_mem (l (b i))) fun g => dual_eq_sum b l (ρ g (b j)))
    fun g => dual_eq_sum b (l ∘ₗ ρ g) v

theorem hasCoeffsIn_linHom [FiniteDimensional k V] [FiniteDimensional k U] (h : HasCoeffsIn ρ (coeffAlgebra π)) :
    HasCoeffsIn (π.linHom ρ) (coeffAlgebra π) := by
  let b := finBasis k U
  let c := finBasis k V
  refine hasCoeffsIn_of_basis (b.linearMap c) fun i j => ?_
  generalize b.linearMap c j = f
  refine sum_mul_mem (x := fun a g => b.coord a (π g⁻¹ (b i.2))) (fun a => Algebra.subset_adjoin ⟨_, _, .inr rfl⟩)
    (fun a => h (c.coord i.1) (f (b a))) fun g => .trans ?_ (dual_eq_sum b (c.coord i.1 ∘ₗ ρ g ∘ₗ f) (π g⁻¹ (b i.2)))
  simp [Basis.linearMap, Matrix.stdBasis, LinearMap.toMatrix_apply]

section
variable {n : Type} [Fintype n] [DecidableEq n]

def ofMatrix (R : G →* Matrix n n k) : Representation k G (n → k) :=
  (Matrix.toLinAlgEquiv' (R := k) (n := n)).toAlgHom.toMonoidHom.comp R

theorem ofMatrix_apply (R : G →* Matrix n n k) (g v) : ofMatrix R g v = R g *ᵥ v := rfl

theorem hasCoeffsIn_ofMatrix {R : G →* Matrix n n k} (h : ∀ i j, (fun g => R g i j) ∈ A) : HasCoeffsIn (ofMatrix R) A :=
  hasCoeffsIn_of_basis (Pi.basisFun k n) fun i j => by simpa [ofMatrix_apply] using h i j

theorem entry_mem (R : G →* Matrix n n k) (i j) : (fun g => R g i j) ∈ coeffAlgebra (ofMatrix R) := by
  simpa [ofMatrix_apply] using hasCoeffsIn_self (ofMatrix R) (.proj i) (Pi.single j 1)

end

variable [FiniteDimensional k V] [FiniteDimensional k U] [CharZero k]

theorem semisimple_iff_entries : ρ.IsSemisimpleRepresentation ↔ HasCoeffsIn ρ (entries k G) := by
  let b := finBasis k V
  let R := (LinearMap.toMatrixAlgEquiv b).toAlgHom.toMonoidHom.comp ρ
  have e (g i j) : R g i j = b.repr (ρ g (b j)) i := LinearMap.toMatrix_apply b b (ρ g) i j
  have he (g v) : b.equivFun (ρ g v) = ofMatrix R g (b.equivFun v) := (LinearMap.toMatrix_mulVec_repr b b (ρ g) v).symm
  refine ⟨fun h => hasCoeffsIn_of_basis b fun i j => Algebra.subset_adjoin ⟨_, R, i, j, ?_, funext fun g => (e g i j).symm⟩,
    fun h => Semisimple.of_equiv b.equivFun he (semisimple_iff.2 (isSemisimple_of_entries R fun i j => ?_))⟩
  · refine (semisimple_iff (ρ := ofMatrix R)).1 (Semisimple.of_equiv b.equivFun.symm (fun g v => ?_) h)
    rw [LinearEquiv.symm_apply_eq, he, LinearEquiv.apply_symm_apply]
  · simp only [e]
    exact h (b.coord i) (b j)

theorem semisimple_of_hasCoeffsIn (h : π.IsSemisimpleRepresentation) (hρ : HasCoeffsIn ρ (coeffAlgebra π)) :
    ρ.IsSemisimpleRepresentation := semisimple_iff_entries.2 fun l v => by
  refine Algebra.adjoin_le (S := entries k G) ?_ (hρ l v)
  rintro _ ⟨l, v, rfl | rfl⟩
  exacts [semisimple_iff_entries.1 h l v, semisimple_iff_entries.1 (Semisimple.dual h) (Dual.eval k U v) l]

theorem Semisimple.tprod (h : ρ.IsSemisimpleRepresentation) (h' : π.IsSemisimpleRepresentation) :
    (ρ.tprod π).IsSemisimpleRepresentation := by
  let b := finBasis k V
  let c := finBasis k U
  refine semisimple_iff_entries.2 (hasCoeffsIn_of_basis (b.tensorProduct c) fun ⟨i, i'⟩ ⟨j, j'⟩ => ?_)
  convert (entries k G).mul_mem (semisimple_iff_entries.1 h (b.coord i) (b j))
    (semisimple_iff_entries.1 h' (c.coord i') (c j')) using 1
  ext g
  simp [mul_comm]

end AbelianMotives.ChevalleyTensorSemisimple
