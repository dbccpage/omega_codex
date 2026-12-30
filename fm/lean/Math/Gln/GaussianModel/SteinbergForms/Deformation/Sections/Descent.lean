import Gln.GaussianModel.SteinbergForms.Deformation.Sections.RegularFunctions

noncomputable section
namespace SteinbergForms.Deform.Sections
open Abelian Submodule MvPowerSeries IsLocalRing

section
variable {O J : Type} [CommRing O] [CommRing J] [Algebra O J] {ϖ c : O} {U U' T : Submodule O J} {n n' N : ℝ}

def Free (ϖ : O) (U : Submodule O J) (n : ℝ) : Prop := ∃ (κ : Type) (_ : Fintype κ) (v : κ → J), Fintype.card κ = n ∧ span O (.range v) = U ∧
  ∀ c : κ → O, ∑ i, c i • v i ∈ multiples ϖ → ∀ i, ϖ ∣ c i

theorem Free.mul (h : Free ϖ U n) {u : J} (i : IsUnit u) : Free ϖ ((O ∙ u) * U) n := by
  obtain ⟨κ, _, v, k, rfl, h⟩ := h
  obtain ⟨w, e⟩ := i.exists_left_inv
  refine ⟨κ, _, (u * v ·), k, by rw [span_mul_span, Set.singleton_mul, ← Set.range_comp]; rfl, fun c m => h c ?_⟩
  simpa [Finset.mul_sum, ← mul_assoc, e] using mul_multiples ⊤ le_rfl (mul_mem_mul (mem_top (x := w)) m)

variable [IsLocalRing O] (hϖ : maximalIdeal O = .span {ϖ})
include hϖ

theorem Free.exists_compl (u : Free ϖ U n) (t : Free ϖ T N) (d : ϖ ∣ c) (l : U ≤ T ⊔ multiples c) :
    ∃ s : Finset J, s.card + n ≤ N ∧ T ≤ U ⊔ multiples c ⊔ span O s := by
  classical
  obtain ⟨κ, _, v, rfl, rfl, u⟩ := u
  obtain ⟨μ, _, w, rfl, t, -⟩ := t
  have un {x : O} : ϖ ∣ x ↔ ¬IsUnit x := by rw [← Ideal.mem_span_singleton, ← hϖ]; rfl
  suffices ∀ r : Finset κ, ∃ s : Finset J, s.card + r.card ≤ Fintype.card μ ∧ T ≤ span O (v '' r) ⊔ multiples c ⊔ span O s from
    (this .univ).imp fun s h => ⟨mod_cast h.1, by simpa using h.2⟩
  intro r
  induction r using Finset.induction with
  | empty => exact ⟨.image w .univ, Finset.card_image_le, by simp [t]⟩
  | insert i r n h =>
    obtain ⟨s, k, h⟩ := h
    obtain ⟨z, m, _, b, e⟩ := mem_sup.1 (sup_le h (le_sup_of_le_left le_sup_right) (l (subset_span ⟨i, rfl⟩)))
    obtain ⟨g, -, rfl⟩ := mem_span_finset.1 b
    obtain ⟨x, xs, j⟩ : ∃ x ∈ s, IsUnit (g x) := by
      by_contra! g0
      obtain ⟨_, a, y, o, rfl⟩ := mem_sup.1 m
      obtain ⟨f, fs, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination O).1 a
      refine un.1 (u ((Pi.single i 1 : κ → O) - ⇑f) ?_ i) (by simp [(Finsupp.mem_supported' ..).1 fs i n])
      convert add_mem (multiples_le d o) (sum_mem (t := s) fun x m => multiples_le (un.2 (g0 x m)) (mem_multiples.2 ⟨x, rfl⟩)) using 1
      simp [sub_smul, Pi.single_apply, ← e, Finsupp.linearCombination_apply, Finsupp.sum_fintype, add_assoc]
    refine ⟨s.erase x, by have := s.card_erase_add_one xs; rw [Finset.card_insert_of_notMem n]; omega, ?_⟩
    set Z := span O (v '' ↑(insert i r)) ⊔ multiples c ⊔ span O ↑(s.erase x)
    have a : span O (v '' r) ⊔ multiples c ≤ Z := le_sup_of_le_left (sup_le_sup_right (span_mono (Set.image_mono (by simp))) _)
    have b (y) (m : y ∈ s.erase x) : y ∈ Z := mem_sup_right (subset_span m)
    refine h.trans (sup_le a (span_le.2 fun y ys => ?_))
    obtain rfl | n := eq_or_ne y x
    · have : v i ∈ Z := mem_sup_left (mem_sup_left (subset_span ⟨i, by simp, rfl⟩))
      rwa [← e, add_mem_cancel_left (a m), ← s.sum_erase_add _ xs, add_mem_cancel_left (sum_mem fun y m => Z.smul_mem _ (b y m)),
        Z.smul_mem_iff_of_isUnit j] at this
    · exact b y (by simpa [n])

theorem Free.exists_near (u : Free ϖ U n) (u' : Free ϖ U' n') (t : Free ϖ T N) (d : ϖ ∣ c) (l : Under c U T) (l' : Under c U' T) :
    n ≤ N ∧ ∃ (v : J) (s : Finset J), IsUnit v ∧ s.card ≤ 2 * N - n - n' ∧ ∀ Z, span O s ≤ Z → multiples c ≤ Z → (O ∙ v) * U ⊔ Z = U' ⊔ Z := by
  classical
  obtain ⟨w, i, l'⟩ := under_iff.1 l'
  obtain ⟨w', e⟩ := i.exists_left_inv
  have j := IsUnit.of_mul_eq_one _ e
  obtain ⟨v, i, l⟩ := under_iff.1 (l.trans (under_iff.2 ⟨w', j, le_sup_left⟩))
  replace l' := mul_le_mod (S := O ∙ w') le_sup_left l'
  rw [← mul_assoc, span_mul_span, Set.singleton_mul_singleton, e, ← one_eq_span, one_mul] at l'
  obtain ⟨s, a, b⟩ := (u.mul i).exists_compl hϖ (t.mul j) d l
  obtain ⟨s', a', b'⟩ := u'.exists_compl hϖ (t.mul j) d l'
  refine ⟨le_of_add_le_of_nonneg_right a (by simp), v, s ∪ s', i, by grw [Finset.card_union_le]; push_cast; linarith, fun Z x y => ?_⟩
  rw [Finset.coe_union, span_union, sup_le_iff] at x
  exact le_antisymm (by grw [l, b', y, x.2]; simp) (by grw [l', b, y, x.1]; simp)

end

variable {ι α O R : Type} [CommRing O] [CommRing R] [Algebra O R] {S S' : Submodule R (α → MvPowerSeries ι R)}
  {U U' : Submodule O (α → MvPowerSeries ι O)} {ϖ c : O}

variable (R) in
def up : (α → MvPowerSeries ι O) →ₐ[O] α → MvPowerSeries ι R := (MvPowerSeries.mapAlgHom (Algebra.ofId O R)).compLeft α

theorem up_eq (f : α → MvPowerSeries ι O) : up R f = mapJets (algebraMap O R) f := rfl

theorem up_apply (f : α → MvPowerSeries ι O) (a) : up R f a = (f a).map (algebraMap O R) := rfl

variable (O) in
def down (S : Submodule R (α → MvPowerSeries ι R)) : Submodule O (α → MvPowerSeries ι O) := (S.restrictScalars O).comap (up R).toLinearMap

theorem mem_down {f} : f ∈ down O S ↔ up R f ∈ S := .rfl

variable (O) in
def Defined (S : Submodule R (α → MvPowerSeries ι R)) : Prop := ∃ U, mapSys (algebraMap O R) U = S

theorem mapSys_down_le : mapSys (algebraMap O R) (down O S) ≤ S := (mapSys_le _).2 fun _ => id

theorem Defined.eq (h : Defined O S) : mapSys (algebraMap O R) (down O S) = S := by
  obtain ⟨U, rfl⟩ := h; exact mapSys_down_le.antisymm (mapSys_mono _ fun _ => mem_mapSys _)

theorem Defined.mul : Defined O S → Defined O S' → Defined O (S * S') := by rintro ⟨U, rfl⟩ ⟨V, rfl⟩; exact ⟨_, mapSys_mul _⟩

theorem Defined.one : Defined O (1 : Submodule R (α → MvPowerSeries ι R)) := ⟨1, by simp [one_eq_span, mapSys_span]⟩

theorem Defined.pow (h : Defined O S) : ∀ n : ℕ, Defined O (S ^ n)
  | 0 => .one
  | n + 1 => (h.pow n).mul h

def project (l : R →ₗ[O] O) : (α → MvPowerSeries ι R) →ₗ[O] α → MvPowerSeries ι O := (l.compLeft (ι →₀ ℕ)).compLeft α

@[simp] theorem coeff_project (l : R →ₗ[O] O) (f : α → MvPowerSeries ι R) (a d) : coeff d (project l f a) = l (coeff d (f a)) := rfl

theorem project_up (l : R →ₗ[O] O) (f : α → MvPowerSeries ι O) : project l (up R f) = l 1 • f := by
  ext; simp [up_apply, Algebra.algebraMap_eq_smul_one, mul_comm]

theorem project_mul (l : R →ₗ[O] O) (u) (f : α → MvPowerSeries ι O) : project l (u * up R f) = project l u * f := by
  classical
  rw [mul_comm u, mul_comm _ f]; ext; simp [coeff_mul, up_apply, ← Algebra.smul_def]

theorem project_mem (l : R →ₗ[O] O) {f} (m : f ∈ mapSys (algebraMap O R) U) : project l f ∈ U := by
  induction m using span_induction generalizing l with
  | mem _ m => obtain ⟨f, n, rfl⟩ := m; exact up_eq (R := R) f ▸ project_up l f ▸ smul_mem _ _ n
  | zero => simp
  | add _ _ _ _ a b => rw [map_add]; exact add_mem (a l) (b l)
  | smul r _ _ a => exact a (l ∘ₗ .mulLeft O r)

variable [IsLocalRing O]

variable (α O R) in
structure Descends : Prop where
  retract : ∃ l : R →ₗ[O] O, l 1 = 1
  card : Nat.card α < ENat.card (ResidueField O)

namespace Descends
variable (h : Descends α O R)
include h

theorem down_mapSys : down O (mapSys (algebraMap O R) U) = U :=
  let ⟨l, e⟩ := h.retract; le_antisymm (fun f m => by simpa [project_up, e] using project_mem l (mem_down.1 m)) fun _ => mem_mapSys _

theorem dvd {a b : O} : algebraMap O R a ∣ algebraMap O R b → a ∣ b := fun ⟨c, d⟩ =>
  let ⟨l, e⟩ := h.retract; ⟨l c, by simpa [Algebra.algebraMap_eq_smul_one, e] using congr(l $d)⟩

theorem injective : Function.Injective (algebraMap O R) := (injective_iff_map_eq_zero _).2 fun a e => zero_dvd_iff.1 (h.dvd (by simp [e]))

variable [Finite α]

theorem under (l : Under (algebraMap O R c) S S') (u : U ≤ down O S) (d : Defined O S') : Under c U (down O S') := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨v, i, l⟩ := l
  obtain ⟨ρ, e⟩ := h.retract
  choose w i using fun a => (isUnit_iff_constantCoeff.1 (i.apply a)).exists_left_inv
  let p (a) := project (ρ ∘ₗ .mulLeft O (w a)) v
  let q (a) := Fintype.linearCombination (ResidueField O) fun b => residue O (constantCoeff (p b a))
  obtain ⟨t, -, n⟩ := Set.exists_of_ssubset (iUnion_ssubset_of_forall_ne_top_of_card_lt .univ (fun a => (q a).ker) (fun a z => by
    simpa [q, show constantCoeff (p a a) = 1 from congr(ρ $(i a)).trans e] using congr($(LinearMap.ker_eq_top.1 z) (Pi.single a 1))) (by simpa using h.card))
  obtain ⟨r, rfl⟩ := (residue_surjective (R := O)).comp_left t
  refine ⟨∑ a, r a • p a, Pi.isUnit_iff.2 fun a => isUnit_iff_residue.2 fun z => n (Set.mem_iUnion₂.2 ⟨a, by simp, ?_⟩), fun f m => ?_⟩
  · simpa [q, Fintype.linearCombination_apply, -residue_eq_zero_iff] using z
  rw [Finset.sum_mul]
  refine sum_mem fun a _ => smul_mul_assoc (r a) (p a) f ▸ smul_mem _ _ ?_
  obtain ⟨y, m⟩ := mem_sup_multiples.1 (l _ (mem_down.1 (u m)))
  have := project_mem (ρ ∘ₗ .mulLeft O (w a)) (d.eq.ge m)
  rw [map_sub, project_mul, algebraMap_smul, map_smul] at this
  exact mem_sup_multiples.2 ⟨_, this⟩

end Descends

theorem Defined.free {V : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Nonempty α] [IsLocalRing R] [IsDomain R] {A : Torus V ι} {Λ p H}
    {X : Scheme A Λ p R} {s : α → _} (d : Defined O (sec X s H)) (h : Descends α O R) (a : A.Ample Λ H) :
    Free ϖ (down O (sec X s H)) (A.vol Λ H) := by
  classical
  obtain ⟨o⟩ := ‹Nonempty α›
  obtain ⟨r, b, -, e, -⟩ := X.exists_basis a
  replace b : Module.Basis (Fin r) R (sec X s H) := b.map <| .ofBijective ((restrict s).toLinearMap.submoduleMap _)
    ⟨(injective_iff_map_eq_zero _).2 fun f e => Subtype.ext (X.eq_zero_of_jet a f.2 congr($(e).1 o)), LinearMap.submoduleMap_surjective _ _⟩
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have := Module.finitePresentation_of_projective R (sec X s H)
  obtain ⟨κ, v, B, f⟩ := Module.exists_basis_of_span_of_flat (R := R) (fun x : down O (sec X s H) => (⟨up R x.1, x.2⟩ : sec X s H))
    ((span_range_subtype_eq_top_iff _ _).2 (.trans (by rw [mapSys, Set.image_eq_range]; rfl) d.eq))
  have := Fintype.ofEquiv _ (b.indexEquiv B)
  have sum (c : κ → R) : (∑ i, c i • B i).1 = ∑ i, c i • up R (v i).1 := by simp [f]
  refine ⟨κ, _, (v ·), by rw [← e, Fintype.card_congr (B.indexEquiv b), Fintype.card_fin], le_antisymm (span_le.2 (Set.range_subset_iff.2 (v · |>.2))) fun x m => ?_,
    fun c m i => ?_⟩
  · refine h.down_mapSys.le (mem_down.2 ?_)
    rw [show up R x = _ from congr($(B.sum_repr ⟨_, m⟩).1).symm.trans (sum _)]
    exact sum_mem fun i _ => smul_mem _ _ (mem_mapSys _ (subset_span ⟨i, rfl⟩))
  obtain ⟨y, e⟩ := mem_multiples.1 m
  have k : (∑ i, algebraMap O R (c i) • B i).1 = algebraMap O R ϖ • up R y := by rw [sum]; simpa using congr(up R $e.symm)
  obtain ⟨F, n, g⟩ := k ▸ (∑ i, algebraMap O R (c i) • B i).2
  obtain ⟨G, t, rfl⟩ := exists_smul_eq X (π := algebraMap O R ϖ) a n (a := s o) fun d => ⟨_, congr(coeff d ($g o))⟩
  have := congr(B.repr $(Subtype.ext (a2 := algebraMap O R ϖ • (⟨_, G, t, rfl⟩ : sec X s H)) (k.trans g.symm)) i)
  rw [B.repr_sum_self, map_smul] at this
  exact h.dvd ⟨_, this⟩

end SteinbergForms.Deform.Sections
