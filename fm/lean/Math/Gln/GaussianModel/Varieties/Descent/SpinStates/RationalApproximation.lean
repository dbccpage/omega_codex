import Gln.GaussianModel.Varieties.Descent.SpinStates.Summands
import Gln.GaussianModel.Varieties.Descent.CountableMarks
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent Filter Topology Function
open GaussianFoundations (Site)
open scoped Finset
variable {F U κ : Type} [OpField F] [OpField U] {S T : Set Site}

section
variable {μ : ℕ → U} {x y o : U} {A B : Submodule U U} {lo hi δ : ℝ}

theorem rdim_smul_eq (g : Sym) (A : Submodule U U) : rdim U ↥(g • A) = rdim U A := by
  have f (g : Sym) (A : Submodule U U) : rdim U ↥(g • A) ≤ rdim U A := let ⟨B, l, _, e⟩ := exists_closure A; (dim_mono (along_mono l)).trans ((rdim_along_eq _ B).trans e).le
  exact (f g A).antisymm (by have := f g⁻¹ (g • A); rwa [inv_smul_smul] at this)

theorem exc_smul_smul₂ (g : Sym) : exc (g • A) (g • B) = exc A B := by rw [exc, ← copy_sup, rdim_smul_eq, rdim_smul_eq, exc]

theorem Made.smul {Λ Λ'} (h : Made (U ∙ μ ·) Λ A) (g : Sym) (l : Λ ≤ .comap (MulSemiringAction.toRingHom _ U g) Λ') : Made (U ∙ g • μ ·) Λ' (g • A) := by
  induction h with
  | top => rw [copy_top]; exact .top
  | mark j => rw [copy_span]; exact .mark j
  | solve out eqs _ a b ih =>
    refine (Made.solve (g • out ·) (g • eqs · ·) ih (l <| a ·) (l <| b · ·)).congr fun x => .symm ?_
    rw [mem_copy, mem_solve, mem_solve]
    exact (MulAction.toPerm g).exists_congr (by simp only [MulAction.toPerm_apply, Pi.smul_apply, mem_copy, inv_smul_smul, ← smul_mul', ← Finset.smul_sum, smul_eq_zero_iff_eq,
      eq_inv_smul_iff, implies_true])

theorem IsTamed.smul (h : IsTamed S μ x y lo hi δ T A B) (g : Sym) : IsTamed (g '' S) (g • μ ·) (g • x) (g • y) lo hi δ ∅ (g • A) (g • B) := by
  obtain ⟨S', q, c, -, a, b, bal⟩ := h
  have f {μ : ℕ → U} {q S S' A} (g : Sym) (h : Made (U ∙ μ ·) (withQubits q .univ (lying U (S ∪ S')ᶜ)) A) :
      Made (U ∙ g • μ ·) (withQubits (fun i a b => g • q i a b) .univ (lying U (g '' S ∪ g '' S')ᶜ)) (g • A) :=
    h.smul g (withQubits_le (fun i _ a b => qubit_mem (q := fun i a b => g • q i a b) a b) fun _ l =>
      Subring.mem_comap.2 (mem_words (by rw [← Set.image_union, ← g.image_compl]; exact Lies.image l g)))
  have n {A} (h : Near (Made (U ∙ μ ·) (withQubits q .univ (lying U (S ∪ S')ᶜ))) A) : Near _ (g • A) := fun η p =>
    let ⟨_, m, c⟩ := h η p; ⟨_, f g m, by rwa [Close, exc_smul_smul₂, exc_smul_smul₂]⟩
  refine ⟨_, _, c.smul g, by simp, n a, n b, fun W m => ?_⟩
  obtain ⟨W, rfl⟩ := MulAction.surjective g W
  simpa only [Slices.theta, ← copy_sup, ← copy_inf, ← copy_img, exc_smul_smul₂] using
    bal W (by simpa only [inv_smul_smul, Equiv.Perm.coe_inv, g.symm_image_image] using f g⁻¹ m)

theorem IsTamed.row (h : IsTamed S μ x y lo hi δ T A B) (l : Lies (T \ S) o) (i : o * o = o) (k : o ∈ keeping A ∧ o ∈ keeping B) (lx : Lies S x) (ly : Lies S y) :
    IsTamed S μ x y lo hi δ T (img A o) (img B o) := by
  obtain ⟨S', q, c, d, a, b, bal⟩ := h
  have m : o ∈ withQubits q .univ (lying U (S ∪ S')ᶜ) := mem_words (l.mono fun _ m k => k.elim m.2 (d.notMem_of_mem_left m.1))
  exact ⟨_, _, c, d, a.img m, b.img m, bal.row (fun _ w => ⟨w.pre m, w.img m⟩) i k.1 k.2 (commute_lies l lx Set.disjoint_sdiff_left) (commute_lies l ly Set.disjoint_sdiff_left)⟩

theorem rdim_img_inf_mul_of_disjoint [Module.Finite U A] [Module.Finite U B] (d : Disjoint S T) (a : Lies S A) (b : Lies T B) (lx : Lies S x) (ly : Lies T y) :
    rdim U (img (A ⊓ B) (x * y)) = rdim U (img A x) * rdim U (img B y) := by
  obtain ⟨p, hp⟩ := exists_projects A
  obtain ⟨q, hq⟩ := exists_projects B
  obtain ⟨g, e, d⟩ := ((lies_prod.2 ⟨a, lx⟩ : Lies S (A, x)).apart (lies_prod.2 ⟨b, ly⟩ : Lies T (B, y)) d).exists_copy (p, x)
  obtain ⟨k, e', d⟩ := d.symm.exists_copy (q, y)
  simp only [Prod.smul_mk, Prod.mk.injEq] at e e' d
  replace hp := hp.smul g; replace hq := hq.smul k
  simp only [e, e'] at hp hq d
  obtain ⟨D, a, b⟩ := d.symm
  rw [lies_prod] at a b
  rw [← (hp.inf hq (commute_lies a.1 b.1 disjoint_compl_right)).span, ← hp.span, ← hq.span, img_span, img_span, img_span, realDim_span_singleton, realDim_span_singleton, realDim_span_singleton,
    (commute_lies b.1 a.2 disjoint_compl_left).mul_mul_mul_comm]
  exact Apart.rank_mul ⟨D, (lying U _).mul_mem a.1 a.2, (lying U _).mul_mem b.1 b.2⟩

theorem Close.iInf {ι : Type} [Fintype ι] {X Y : ι → Submodule U U} (h : ∀ i, Close δ (X i) (Y i)) : Close (Fintype.card ι * δ) (⨅ i, X i) (⨅ i, Y i) :=
  have f {X Y : ι → Submodule U U} (h : ∀ i, exc (X i) (Y i) ≤ δ) : exc (⨅ i, X i) (⨅ i, Y i) ≤ Fintype.card ι * δ := by
    simpa [excess_marked] using (Marked.excess_iInf_le₂ (A := ⨅ i, X i) .univ Y).trans
      (Finset.sum_le_card_nsmul _ _ δ fun i _ => (excess_marked ..).trans_le ((relDim_mono (iInf_le _ i) le_rfl).trans (h i)))
  ⟨f (h · |>.1), f (h · |>.2)⟩
end

structure Setting (φ : F →ₒ U) where
  (S S' C : Set Site)
  q : ℕ → Fin 2 → Fin 2 → F
  μ : ℕ → F
  code : IsCode S S' q μ
  countable : C.Countable
  disjoint : Disjoint (S ∪ S') C
  p : Fin 3 → F
  summand (k) : IsSummand S μ (p k)
  E : Submodule U U
  finite : Module.Finite U E
  lies : Lies (S ∪ C) E
  near : ∀ δ > 0, ∃ W, Made (fun j => U ∙ φ (μ j)) (lying U C) W ∧ Close δ W E ∧ Balanced (Made (fun j => U ∙ φ (μ j)) (lying U Sᶜ)) (φ (p 1)) (φ (p 0)) (1 / 3) (2 / 3) δ W ⊥
  pos : 0 < rdim U (img E (φ (p 2)))
  Γ : ℕ → Sym
  apart : Pairwise fun i j => Disjoint (Γ i '' (S ∪ S' ∪ C)) (Γ j '' (S ∪ S' ∪ C))

namespace Setting
attribute [instance] finite
variable {φ : F →ₒ U} (X : Setting φ) {s t : Finset ℕ} {f g : U} {i : ℕ}

abbrev sites (S : Set Site) (s : Finset ℕ) := ⋃ i ∈ s, X.Γ i '' S
abbrev mark (i j : ℕ) := U ∙ φ (X.Γ i • X.μ j)

theorem subset_sites (m : i ∈ s) : X.Γ i '' S ⊆ X.sites S s := fun _ k => Set.mem_biUnion m k
theorem subset : X.S ⊆ X.S ∪ X.S' ∪ X.C := fun _ m => .inl (.inl m)

theorem disjoint_sites (n : i ∉ s) (a : S ⊆ X.S ∪ X.S' ∪ X.C) : Disjoint (X.Γ i '' S) (X.sites S s) :=
  Set.disjoint_iUnion₂_right.2 fun _ m => (X.apart (ne_of_mem_of_not_mem m n).symm).mono (Set.image_mono a) (Set.image_mono a)

def locals (s : Finset ℕ) : Subring U := lying U (X.sites X.S s) ⊓ ⨅ (i) (j), keeping (X.mark i j)

theorem mem_locals (l : Lies (X.sites X.S s) f) (k : ∀ i ∈ s, ∀ j, f ∈ keeping (X.mark i j)) : f ∈ X.locals s :=
  ⟨l, Subring.mem_iInf.2 fun i => Subring.mem_iInf.2 fun j => (em (i ∈ s)).elim (k i · j) fun n =>
    keeps_apart (span_apart ((φ.lies_iff.2 ((X.code.marks j).image _)).apart l (X.disjoint_sites n X.subset)))⟩

theorem keeps_mark (m : f ∈ X.locals s) (i j) : f ∈ keeping (X.mark i j) := Subring.mem_iInf.1 (Subring.mem_iInf.1 m.2 i) j
theorem locals_mono (l : s ⊆ t) : X.locals s ≤ X.locals t := fun _ => And.imp_left (Lies.mono · (Set.biUnion_subset_biUnion_left l))

theorem copy_mem (m : i ∈ s) (l : Lies X.S f) (k : ∀ j, f ∈ keeping (U ∙ φ (X.μ j))) : X.Γ i • f ∈ X.locals s :=
  X.locals_mono (Finset.singleton_subset_iff.2 m) <| X.mem_locals ((l.image _).mono (X.subset_sites (by simp))) fun _ m j => by
    simpa [along_span, Finset.mem_singleton.1 m, mark] using keeps_along (MulSemiringAction.toRingHom _ U (X.Γ i)) (k j)

def P (s : Finset ℕ) : F := s.noncommProd (X.Γ · • X.p 2) fun _ _ _ _ n =>
  commute_lies ((X.summand 2).1.image _) ((X.summand 2).1.image _) ((X.apart n).mono (Set.image_mono X.subset) (Set.image_mono X.subset))

theorem P_mem {B : Subring F} (h : ∀ i ∈ s, X.Γ i • X.p 2 ∈ B) : X.P s ∈ B := B.toSubmonoid.noncommProd_mem _ _ _ h
theorem P_insert (n : i ∉ s) : X.P (insert i s) = X.Γ i • X.p 2 * X.P s := Finset.noncommProd_insert_of_notMem _ _ _ _ n
@[simp] theorem P_empty : X.P ∅ = 1 := rfl
@[simp] theorem P_one : X.P {i} = X.Γ i • X.p 2 := Finset.noncommProd_singleton ..
theorem P_mul (l : t ⊆ s) : X.P t * X.P (s \ t) = X.P s := (Finset.noncommProd_union_of_disjoint Finset.disjoint_sdiff ..).symm.trans (congrArg X.P (Finset.union_sdiff_of_subset l))

theorem summand_mem (m : i ∈ s) (k) : φ (X.Γ i • X.p k) ∈ X.locals s := have h := (X.summand k).map φ
  (map_smul φ ..).symm ▸ X.copy_mem m h.1 fun j => (projects_span ((X.code.map φ).idem j)).keeps (h.3 j).symm

theorem P_local : φ (X.P s) ∈ X.locals s := X.P_mem (B := .comap φ.toRingHom (X.locals s)) fun _ m => X.summand_mem m 2

theorem commute_P (m : f ∈ X.locals t) : Commute f (φ (X.P (s \ t))) :=
  commute_lies m.1 X.P_local.1 (Set.disjoint_iUnion₂_left.2 fun _ m => X.disjoint_sites (by simp [m]) X.subset)

theorem P_idem : φ (X.P s) * φ (X.P s) = φ (X.P s) := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s n ih =>
    rw [X.P_insert n, map_mul]
    exact IsIdempotentElem.mul_of_commute (commute_lies (((X.summand 2).smul _).map φ).1 X.P_local.1 (X.disjoint_sites n X.subset)) (((X.summand 2).smul _).map φ).2 ih

abbrev power (E : Submodule U U) (s : Finset ℕ) := ⨅ i : s, X.Γ i • E

theorem power_insert (E) : X.power E (insert i s) = X.Γ i • E ⊓ X.power E s := by simp only [power, iInf_subtype, Finset.iInf_insert]
theorem power_one (E) : X.power E {i} = X.Γ i • E := by simp only [power, iInf_subtype, Finset.iInf_singleton]
theorem lies_power {E} (l : Lies S E) : Lies (X.sites S s) (X.power E s) := lies_iInf fun i => (l.image _).mono (X.subset_sites i.2)

def wild (s : Finset ℕ) (f : U) : ℝ := rdim U (img (X.power X.E s) f) / rdim U (img X.E (φ (X.p 2))) ^ #s

theorem lies_all : Lies (X.S ∪ X.S' ∪ X.C) X.E := X.lies.mono (Set.union_subset_union_left _ Set.subset_union_left)

theorem wild_mul (l : t ⊆ s) (m : f ∈ X.locals t) : X.wild s (f * φ (X.P (s \ t))) = X.wild t f := by
  obtain ⟨s, d, rfl⟩ : ∃ r, Disjoint t r ∧ t ∪ r = s := ⟨_, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset l⟩
  rw [(X.commute_P m).eq, Finset.union_sdiff_cancel_left d]; clear l
  induction s using Finset.induction with
  | empty => simp
  | insert i s n ih =>
    rw [Finset.disjoint_insert_right] at d
    have n' : i ∉ t ∪ s := by simp [n, d.1]
    rw [← ih d.2, Finset.union_insert, wild, power_insert, X.P_insert n, map_mul, mul_assoc, map_smul, rdim_img_inf_mul_of_disjoint (X.disjoint_sites n' subset_rfl) (X.lies_all.image _)
      (X.lies_power X.lies_all) ((((X.summand 2).map φ).1.mono X.subset).image _) (Lies.mono (mul_mem (X.locals_mono Finset.subset_union_right X.P_local)
      (X.locals_mono Finset.subset_union_left m)).1 (Set.iUnion₂_mono fun _ _ => Set.image_mono X.subset)), ← copy_img, rdim_smul_eq, Finset.card_insert_of_notMem n', pow_succ',
      mul_div_mul_left _ _ X.pos.ne', wild]

theorem exists_factor (s) : ∃ c > 0, ∀ f ∈ X.locals s, rdim U (img (X.power (img X.E (φ (X.q 0 0 0))) s) f) = c * X.wild s f := by
  have u := (X.code.map φ).units 0
  have l := (X.code.map φ).lies 0 0 0
  have d : Disjoint (X.S ∪ X.C) X.S' := X.code.disjoint.union_left (X.disjoint.mono_left Set.subset_union_right).symm
  have sub : X.S' ⊆ X.S ∪ X.S' ∪ X.C := fun _ m => .inl (.inr m)
  have p : 0 < rdim U (X.power (U ∙ φ (X.q 0 0 0)) s) := by
    induction s using Finset.induction with
    | empty => rw [power, iInf_of_empty]; simp
    | insert i s n ih =>
      rw [power_insert, rdim_inf_eq_mul_of_indep (((lies_span l).image _).apart (X.lies_power (lies_span l)) (X.disjoint_sites n sub)), rdim_smul_eq, ← img_top]
      have := Marked.Marriage.rdim_eq_card_mul_rdim_corner u 0 (X := ⊤) fun _ _ _ => id
      exact mul_pos (pos_of_mul_pos_right (this ▸ by simp) (Nat.cast_nonneg (Fintype.card (Fin 2)))) (by rwa [img_top])
  refine ⟨_, mul_pos p (pow_pos X.pos #s), fun f m => ?_⟩
  rw [(projects_span (by simp only [u.mul, ite_true])).img_eq (keeps_apart (X.lies.apart l d)), power, iInf_congr fun _ => copy_inf, iInf_inf_eq, ← mul_one f,
    rdim_img_inf_mul_of_disjoint ?_ (X.lies_power X.lies) (X.lies_power (lies_span l)) (Lies.mono m.1 (Set.iUnion₂_mono fun _ _ => Set.image_mono Set.subset_union_left)) (lying U _).one_mem,
    img_one, mul_one, mul_assoc, wild, mul_div_cancel₀ _ (pow_pos X.pos _).ne', mul_comm]
  refine Set.disjoint_iUnion₂_left.2 fun i _ => Set.disjoint_iUnion₂_right.2 fun j _ => ?_
  obtain rfl | n := eq_or_ne i j
  exacts [Set.disjoint_image_of_injective (Equiv.injective _) d, (X.apart n).mono (Set.image_mono (Set.union_subset_union_left _ Set.subset_union_left)) (Set.image_mono sub)]

structure Stage (T : Set Site) (s : Finset ℕ) (ε : ℝ) where
  r : ℝ
  pos : 0 < r
  (A B : Submodule F F)
  finite_A : Module.Finite F A
  finite_B : Module.Finite F B
  le : B ≤ A
  tamed : ∀ i ∈ s, IsTamed (X.Γ i '' X.S) (φ <| X.Γ i • X.μ ·) (φ (X.Γ i • X.p 1)) (φ (X.Γ i • X.p 0)) (1 / 3) (2 / 3) (ε / r) T (along φ.toRingHom A) (along φ.toRingHom B)
  D : Set Site
  countable : D.Countable
  disjoint : Disjoint T D
  keeps (f : U) : Lies Dᶜ f → (∀ i ∈ s, ∀ j, f ∈ keeping (X.mark i j)) → f ∈ keeping (along φ.toRingHom A) ∧ f ∈ keeping (along φ.toRingHom B)

theorem exists_stage [RamanujanBound.IsHard (lin F)] [Saturated F] [Finite κ] (cT : T.Countable) (sT : ∀ i, X.Γ i '' X.S ⊆ T) (dT : ∀ i, Disjoint T (X.Γ i '' (X.S' ∪ X.C))) (s) {ε}
    (pos : 0 < ε) (a : κ → ℝ) (t : κ → Finset ℕ) (f : κ → F) (sub : ∀ k, t k ⊆ s) (loc : ∀ k, φ (f k) ∈ X.locals (t k)) (idem : ∀ k, a k < 0 → f k * f k = f k) :
    ∃ G : X.Stage T s ε, ∀ k, a k * (G.r * exc (img G.A (f k * X.P (s \ t k))) G.B - X.wild (t k) (φ (f k))) < ε := by
  choose W made close bal using fun n : ℕ => X.near _ (Nat.one_div_pos_of_nat (n := n))
  have z := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨c, c0, eq⟩ := X.exists_factor s
  have mem k : φ (f k * X.P (s \ t k)) ∈ X.locals s := map_mul φ .. ▸ mul_mem (X.locals_mono (sub k) (loc k)) (X.locals_mono Finset.sdiff_subset X.P_local)
  obtain ⟨r, r0, A, B, fA, fB, le, tests, tamed, D, cD, dD, -, keeps⟩ := exists_tamed (l := atTop) X.code (X.summand 1) (X.summand 0) φ X.countable X.disjoint made
    (lo := 1 / 3) (hi := 2 / 3) (by norm_num) (by norm_num) (by norm_num) (fun δ p => (z.eventually_le_const p).mono fun n l V m => (bal n V m).imp (·.trans l) (neg_le_neg l).trans)
    (fun i : s => X.Γ i) (X.apart.comp_of_injective Subtype.val_injective) cT (sT ·) (dT ·) (w := fun f => rdim U (img (X.power (img X.E (φ (X.q 0 0 0))) s) (φ f)))
    (fun f => tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => by
      simpa only [relDim_bot] using! ((Close.iInf fun i : s => show Close _ (X.Γ i • _) (X.Γ i • _) by rw [Close, exc_smul_smul₂, exc_smul_smul₂]; exact (close n).img (φ (X.q 0 0 0))).img (φ f)).exc (.refl ⊥))
      (by simpa using z.const_mul (#s : ℝ)))) a _ (fun k => (φ.lies_iff.1 (mem k).1).mono (Set.iUnion₂_subset fun i _ => sT i))
    (fun k i j => have p := projects_span ((X.code.smul (X.Γ i)).idem j); p.keeping_iff.2 (φ.injective (by
      simpa only [map_mul] using (projects_span (((X.code.smul (X.Γ i)).map φ).idem j)).keeping_iff.1 (X.keeps_mark (mem k) i j))))
    (fun k n => φ.injective (by simp only [map_mul]; exact IsIdempotentElem.mul_of_commute (X.commute_P (loc k)) (IsIdempotentElem.map (idem k n) φ) X.P_idem)) (mul_pos pos c0)
  refine ⟨⟨r / c, by positivity, A, B, fA, fB, le, fun i m => div_div_eq_mul_div ε r c ▸ tamed ⟨i, m⟩, D, cD, dD, fun f l k => keeps f l fun i => k i i.2⟩, fun k =>
    lt_of_mul_lt_mul_right (lt_of_eq_of_lt ?_ (tests k)) c0.le⟩
  rw [eq _ (mem k), map_mul, X.wild_mul (sub k) (loc k)]; field_simp
end Setting
end GaussianVarieties.Descent
