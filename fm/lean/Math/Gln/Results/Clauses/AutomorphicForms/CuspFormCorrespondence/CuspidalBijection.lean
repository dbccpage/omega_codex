import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.Statement
import Gln.Results.Clauses.PadicHodgeTheory.HodgeNumbers.SatakeFromPointCounts
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots

set_option autoImplicit false

open NumberField Filter Complex
open scoped Classical Topology

noncomputable section
namespace MainClauses.ArithmeticGeometry.Dict
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob satI SphI cf)
open GeneralLinearForms.MainStatements₂ (CuspidalRep Isobaric Foundations HasLevel generated)

theorem iso_of_relations {H : Type} [Group H] {ρ ρ' : AutomorphicComparison.Rp H} (i : SymplecticTransfer.Irred ρ.π) (i' : SymplecticTransfer.Irred ρ'.π) {x : ρ.Y} {y : ρ'.Y} (x0 : x ≠ 0) (y0 : y ≠ 0)
    (h : ∀ f : H →₀ ℂ, Finsupp.linearCombination ℂ (fun g => ρ.π g x) f = 0 → Finsupp.linearCombination ℂ (fun g => ρ'.π g y) f = 0) : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' := by
  have span (τ : AutomorphicComparison.Rp H) (j : SymplecticTransfer.Irred τ.π) (z : τ.Y) (z0 : z ≠ 0) : Submodule.span ℂ (Set.range fun g => τ.π g z) = ⊤ := by
    refine (j.2 _ fun g ξ m => ?_).resolve_left fun e => z0 ?_
    · refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ m)
      rintro _ ⟨a, rfl⟩
      exact Submodule.subset_span ⟨g * a, by simp⟩
    · have : z ∈ Submodule.span ℂ (Set.range fun g => τ.π g z) := Submodule.subset_span ⟨1, by simp⟩
      rwa [e] at this
  obtain ⟨s, hs⟩ := (Finsupp.linearCombination ℂ fun g => ρ.π g x).exists_rightInverse_of_surjective ((Finsupp.range_linearCombination ..).trans (span ρ i x x0))
  let T := (Finsupp.linearCombination ℂ fun g => ρ'.π g y).comp s
  have val (g) : T (ρ.π g x) = ρ'.π g y := by
    have := h (s (ρ.π g x) - Finsupp.single g 1) (by
      rw [map_sub, Finsupp.linearCombination_single, one_smul]
      exact sub_eq_zero.2 (LinearMap.congr_fun hs _))
    rw [map_sub, Finsupp.linearCombination_single, one_smul] at this
    exact sub_eq_zero.1 this
  have comm (g z) : T (ρ.π g z) = ρ'.π g (T z) := by
    refine LinearMap.congr_fun (LinearMap.ext_on_range (f := T.comp (ρ.π g)) (g := (ρ'.π g).comp T) (span ρ i x x0) fun a => ?_) z
    show T (ρ.π g (ρ.π a x)) = ρ'.π g (T (ρ.π a x))
    rw [val, ← Module.End.mul_apply, ← map_mul, val, map_mul, Module.End.mul_apply]
  refine ⟨LinearEquiv.ofBijective T ⟨LinearMap.ker_eq_bot.1 ((i.2 _ fun g ξ m => ?_).resolve_right fun e => y0 ?_), LinearMap.range_eq_top.1 ?_⟩, comm⟩
  · rw [LinearMap.mem_ker, comm, LinearMap.mem_ker.1 m, map_zero]
  · have : T (ρ.π 1 x) = 0 := LinearMap.mem_ker.1 (e ▸ Submodule.mem_top)
    rw [val] at this
    simpa using this
  · refine top_le_iff.1 ((span ρ' i' y y0).ge.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨a, rfl⟩
    exact ⟨_, val a⟩

theorem irred {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ H V} (h : σ.IsIrreducible) : SymplecticTransfer.Irred σ := by
  refine ⟨not_subsingleton_iff_nontrivial.1 fun s => ?_, fun W hW => ?_⟩
  · obtain ⟨a, b, ne⟩ := h.toNontrivial
    exact ne (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  · exact (h.eq_bot_or_eq_top ⟨W, fun g ξ m => hW g ξ m⟩).imp (congrArg Subrepresentation.toSubmodule) (congrArg Subrepresentation.toSubmodule)

variable {k : Fld} [NumberField k] {n : ℕ}

theorem isOpen_stabilizer {v : RamanujanSelberg.Pl k} {φ : RamanujanSelberg.G k n → ℂ} (h : ∀ᶠ g in 𝓝 1, ∀ x, φ (x * RamanujanSelberg.finitePlaceEmbedding v g) = φ x) : IsOpen {g | ∀ x, φ (x * RamanujanSelberg.finitePlaceEmbedding v g) = φ x} :=
  Subgroup.isOpen_of_mem_nhds
    { carrier := {g | ∀ x, φ (x * RamanujanSelberg.finitePlaceEmbedding v g) = φ x}
      one_mem' := fun x => by rw [map_one, mul_one]
      mul_mem' := fun {a b} ha hb x => by rw [map_mul, ← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha x => by rw [← ha, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] } h

theorem one_lt_q (v : RamanujanSelberg.Pl k) : 1 < RamanujanSelberg.q v := LocalLanglandsTheory.Dict.one_lt_qv₄ v

theorem same_iff {π : CuspidalRep k} {ρ : CF k} : Same {π} {ρ} ↔ ρ.f.Unitary ∧ ∀ᶠ v in cofinite, AutomorphicTensorProduct.sat (ρ.f.loc v) = π.roots v := by
  refine and_congr ⟨fun h => h ρ (Multiset.mem_singleton_self _), fun h _ m => Multiset.mem_singleton.1 m ▸ h⟩ (eventually_congr (.of_forall fun v => ?_))
  rw [satI, Isobaric.roots, Multiset.singleton_bind, Multiset.singleton_bind]

theorem Same.unique (I : AutomorphicTensorProduct.In) {P : Isobaric k} {A B : Isob k} (h : Same P A) (h' : Same P B) : A = B := I.smo k A B h.1 h'.1 (h.2.trans h'.2.symm)

theorem same_of_rel {P : Isobaric k} {A : Isob k} (h : Multiset.Rel (fun π ρ => Same {π} {ρ}) P A) : Same P A := by
  induction h with
  | zero => exact ⟨fun _ m => absurd m (Multiset.notMem_zero _), .rfl⟩
  | cons a _ ih =>
    refine ⟨fun ρ m => (Multiset.mem_cons.1 m).elim (fun e => e ▸ (same_iff.1 a).1) (ih.1 ρ), ?_⟩
    filter_upwards [(same_iff.1 a).2, ih.2] with v e e'
    rw [satI, Isobaric.roots, Multiset.cons_bind, Multiset.cons_bind, e]
    exact congrArg _ e'

def Vectors (k : Fld) [NumberField k] : Prop := ∀ (n : ℕ) (σ : AutomorphicRepresentationsGL.Cusp k (Fin n)) (e : RamanujanSelberg.G k n ≃ₜ* RamanujanSelberg.GK k n), 0 < n → σ.Unitary → RamanujanSelberg.IsAdelicModelComparison e → ∀ ψ ∈ σ.fin, ψ ≠ 0 →
  RamanujanSelberg.IsCuspForm (fun g => ψ (e g)) ∧ GeneralLinearForms.MainStatements₂.FiniteLevel (fun g => ψ (e g)) ∧ ∀ᶠ v in cofinite, RamanujanSelberg.Sat v (fun g => ψ (e g)) (AutomorphicTensorProduct.sat (σ.loc v))

variable (I : AutomorphicTensorProduct.In) (O : Foundations k) (W : Vectors k) {π : CuspidalRep k} {σ : AutomorphicRepresentationsGL.Cusp k (Fin π.n)}
include O

theorem exists_link {φ} (mem : φ ∈ π.forms) : ∃ σ : AutomorphicRepresentationsGL.Cusp k (Fin π.n), Same {π} {cf σ π.pos} ∧ RamanujanSelberg.Link φ σ := by
  obtain ⟨σ, u, l⟩ := RamanujanSelberg.down k ⟨π.n, π.pos, φ, ((π.generates φ mem.1).ge mem.1).1⟩
  refine ⟨σ, same_iff.2 ⟨u, ?_⟩, l⟩
  filter_upwards [mem.2.1] with v ⟨a, ha⟩
  exact ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k _ φ σ v l).1 a ha).2.trans (((O.invariants π).satake v a).1 ⟨φ, mem, ha⟩).2.symm

theorem exists_right (π : CuspidalRep k) : ∃ σ : AutomorphicRepresentationsGL.Cusp k (Fin π.n), Same {π} {cf σ π.pos} :=
  let ⟨_, mem, _⟩ := (O.invariants π).newform
  (exists_link O mem).imp fun _ => And.left

include W in
theorem generate (pos : 0 < n) {σ : AutomorphicRepresentationsGL.Cusp k (Fin n)} (u : σ.Unitary) {e} (he : RamanujanSelberg.IsAdelicModelComparison e) {ψ} (mem : ψ ∈ σ.fin) (ne : ψ ≠ 0) :
    ∃ V a b, (fun g => ψ (e g)) ∈ CuspidalRep.forms ⟨n, pos, V, a, b⟩ ∧ Same {⟨n, pos, V, a, b⟩} {cf σ pos} := by
  obtain ⟨c, l, s⟩ := W n σ e pos u he ψ mem ne
  obtain ⟨self, -, gen⟩ := O.eigenforms ⟨n, pos, _, c⟩
  have eig : GeneralLinearForms.MainStatements₂.IsEigen fun g => ψ (e g) := s.mono fun _ h => ⟨_, h⟩
  refine ⟨_, ⟨_, self⟩, gen eig, ⟨self, eig, l⟩, same_iff.2 ⟨u, s.mono fun v h => ?_⟩⟩
  exact (((O.invariants ⟨n, pos, _, ⟨_, self⟩, gen eig⟩).satake v _).1 ⟨_, ⟨self, eig, l⟩, h⟩).2.symm

include W in
theorem exists_left {ρ : CF k} (u : ρ.f.Unitary) : ∃ π : CuspidalRep k, Same {π} {ρ} := by
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison k ρ.rk
  obtain ⟨ψ, mem, ne, -⟩ := RamanujanSelberg.upV k _ ρ.f
  obtain ⟨V, a, b, -, h⟩ := generate O W ρ.2 u he mem ne
  exact ⟨_, h⟩

theorem Same.unique_left {P Q : Isobaric k} {A : Isob k} (h : Same P A) (h' : Same Q A) : P = Q := O.unique P Q (h.2.symm.trans h'.2)

include I

theorem rel_of_same {P : Isobaric k} {A : Isob k} (h : Same P A) :
    Multiset.Rel (fun π ρ => ∃ σ : AutomorphicRepresentationsGL.Cusp k (Fin π.n), ρ = cf σ π.pos ∧ Same {π} {cf σ π.pos}) P A := by
  choose f hf using exists_right O
  have r : Multiset.Rel (fun π ρ => ∃ σ : AutomorphicRepresentationsGL.Cusp k (Fin π.n), ρ = cf σ π.pos ∧ Same {π} {cf σ π.pos}) P (P.map fun π => cf (f π) π.pos) :=
    Multiset.rel_map_right.2 (Multiset.rel_refl_of_refl_on fun π _ => ⟨_, rfl, hf π⟩)
  rwa [h.unique I (same_of_rel (r.mono fun _ _ _ _ ⟨_, e, s⟩ => e ▸ s))]

theorem members (P : Isobaric k) (A : Isob k) : Same P A ↔ Multiset.Rel (fun π ρ => Same {π} {ρ}) P A :=
  ⟨fun h => (rel_of_same I O h).mono fun _ _ _ _ ⟨_, e, s⟩ => e ▸ s, same_of_rel⟩

include W in
theorem bijection : (∀ P : Isobaric k, ∃! A, Same P A) ∧ ∀ A : Isob k, AutomorphicTensorProduct.Unit A → ∃! P, Same P A := by
  refine ⟨fun P => existsUnique_of_exists_of_unique ?_ fun _ _ => Same.unique I, fun A u => existsUnique_of_exists_of_unique ?_ fun _ _ => Same.unique_left O⟩
  · choose f hf using exists_right O
    exact ⟨P.map fun π => cf (f π) π.pos, same_of_rel (Multiset.rel_map_right.2 (Multiset.rel_refl_of_refl_on fun π _ => hf π))⟩
  · suffices ∃ P, Multiset.Rel (fun π ρ => Same {π} {ρ}) P A from this.imp fun _ => same_of_rel
    induction A using Multiset.induction_on with
    | empty => exact ⟨0, .zero⟩
    | cons ρ A ih =>
      obtain ⟨P, h⟩ := ih fun π m => u π (Multiset.mem_cons_of_mem m)
      obtain ⟨π, s⟩ := exists_left O W (u ρ (Multiset.mem_cons_self ..))
      exact ⟨π ::ₘ P, .cons s h⟩

variable (h : Same {π} {cf σ π.pos})
include h

theorem link {φ} (mem : φ ∈ π.forms) : RamanujanSelberg.Link φ σ := by
  obtain ⟨σ', s, l⟩ := exists_link O mem
  obtain rfl : σ = σ' := eq_of_heq (Sigma.mk.inj (congrArg Subtype.val (Multiset.singleton_inj.1 (h.unique I s)))).2
  exact l

theorem component (v : RamanujanSelberg.Pl k) (c : π.Component v) : AutomorphicRepresentationsGL.IsIsomorphicRep ⟨c.V, c.σ⟩ (σ.loc v) := by
  have i := irred c.irreducible
  have := i.1
  obtain ⟨x, x0⟩ := exists_ne (0 : c.V)
  obtain ⟨y, y0, ann⟩ := (link I O h (c.mem x x0)).1 v (isOpen_stabilizer (Filter.mem_of_superset
    (((((O.invariants π).admissible v c).1 x).mem_nhds (by simp))) fun g (e : c.σ g x = x) z => by rw [← c.comm, e]))
  refine iso_of_relations (ρ := ⟨c.V, c.σ⟩) i (RamanujanSelberg.satakeLocalComponentProperties_holds k _ σ v).1.2 x0 y0 fun f e => ?_
  rw [Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_coe_sort] at e ⊢
  refine ann f.support (fun g => f g) (fun g => g) fun z => ?_
  have := congrFun (congrArg c.i e) z
  rw [map_sum, map_zero, Finset.sum_apply] at this
  exact (Finset.sum_congr rfl fun g _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul]; exact congrArg _ (c.comm ..).symm).trans this

theorem newform (v : RamanujanSelberg.Pl k) (l : ℕ) : π.conductor v ≤ l ↔ ∃ y : (σ.loc v).Y, y ≠ 0 ∧
    ∀ g ∈ RamanujanSelberg.KO v π.n, (∀ a b : Fin π.n, a.val + 1 = π.n → ‖(g.val - 1) a b‖ ≤ (RamanujanSelberg.q v)⁻¹ ^ l) → (σ.loc v).π g y = y := by
  have q1 := one_lt_q v
  have q0 : 0 < (RamanujanSelberg.q v)⁻¹ := inv_pos.2 (one_pos.trans q1)
  refine ⟨fun le => ?_, fun ⟨y, y0, fix⟩ => ?_⟩
  · obtain ⟨φ, mem, lev⟩ := (O.invariants π).newform
    have lev' : HasLevel v l φ := fun g m b => lev v g m fun a c e => (b a c e).trans (pow_le_pow_of_le_one q0.le (inv_le_one_of_one_le₀ q1.le) le)
    have near : ∀ᶠ g : GeneralLinearForms.MainStatements₂.GeneralLinearAtPlace v π.n in 𝓝 1, ∀ a b : Fin π.n, ‖(g.val - 1) a b‖ ≤ (RamanujanSelberg.q v)⁻¹ ^ l :=
      eventually_all.2 fun a => eventually_all.2 fun b => by
        have c : Continuous fun g : GeneralLinearForms.MainStatements₂.GeneralLinearAtPlace v π.n => ‖(g.val - 1) a b‖ := ((Units.continuous_val.sub continuous_const).matrix_elem a b).norm
        exact c.continuousAt.eventually (Iic_mem_nhds (by simpa using pow_pos (one_pos.trans q1) l))
    obtain ⟨y, y0, ann⟩ := (link I O h mem).1 v (isOpen_stabilizer (by
      filter_upwards [near, (RamanujanSelberg.hkL k π.n v).2.1.mem_nhds (one_mem _)] with g a b using lev' g b fun x y _ => a x y))
    refine ⟨y, y0, fun g m b => ?_⟩
    have := ann (Fin 2) ![1, -1] ![g, 1] fun x => by simp [lev' g m b x]
    simpa [add_neg_eq_zero] using this
  · obtain ⟨c⟩ := ((O.invariants π).component v).1
    obtain ⟨e, he⟩ := component I O h v c
    refine Nat.sInf_le ⟨c.i (e.symm y), c.mem _ (by simpa using y0), fun g m b x => ?_⟩
    rw [← c.comm]
    exact congrArg (c.i · x) (e.injective ((he g _).trans (by rw [e.apply_symm_apply, fix g m b])))

theorem unramified (v : RamanujanSelberg.Pl k) : (π.conductor v = 0 ↔ (σ.loc v).Sph) ∧ (π.conductor v = 0 → AutomorphicTensorProduct.sat (σ.loc v) = π.roots v) := by
  have key (z : π.conductor v = 0) : (σ.loc v).Sph ∧ RamanujanSelberg.satR σ v = π.roots v :=
    let ⟨φ, mem, s⟩ := ((O.invariants π).satake v _).2 ⟨z, rfl⟩
    (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k _ φ σ v (link I O h mem)).1 _ s
  exact ⟨⟨fun z => (key z).1, fun ⟨y, y0, fix⟩ => Nat.le_zero.1 ((newform I O h v 0).2 ⟨y, y0, fun g m _ => fix g ((RamanujanSelberg.hkL k π.n v).1 ▸ m)⟩)⟩, fun z => (key z).2⟩

theorem exponents (τ : k →+* ℂ) : σ.inf τ = π.exponents τ :=
  let ⟨_, mem, i⟩ := ((O.invariants π).infinite τ _).2 rfl
  (link I O h mem).2 τ _ i

omit I
include W in
theorem vectors {e} (he : RamanujanSelberg.IsAdelicModelComparison e) {ψ} (mem : ψ ∈ σ.fin) (ne : ψ ≠ 0) : (fun g => ψ (e g)) ∈ π.forms := by
  obtain ⟨V, a, b, m, s⟩ := generate O W π.pos (same_iff.1 h).1 he mem ne
  have eq : (⟨π.n, π.pos, V, a, b⟩ : CuspidalRep k) = ⟨π.n, π.pos, π.vectors, π.nonempty, π.generates⟩ := Multiset.singleton_inj.1 (s.unique_left O h)
  obtain rfl : V = π.vectors := eq_of_heq (CuspidalRep.mk.inj eq).2
  exact m

omit h
include I W in
theorem cuspidal (R : ∀ π : CuspidalRep k, GeneralLinearForms.MainStatements₂.Ramanujan π) (T : ∀ A : Isob k, AutomorphicTensorProduct.Unit A → LocalLanglandsTheory.TemperedFin A ∧ LocalLanglandsTheory.TemperedInf A) (π : CuspidalRep k) (ρ : CF k) :
    Same {π} {ρ} ↔ ∃ σ : AutomorphicRepresentationsGL.Cusp k (Fin π.n), ρ = cf σ π.pos ∧ σ.Unitary ∧ OneRepresentation π σ := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨σ, s⟩ := exists_right O π
    exact ⟨σ, Multiset.singleton_inj.1 (h.unique I s), (same_iff.1 s).1, ⟨RamanujanSelberg.exists_adelicModelComparison k _, (RamanujanSelberg.upV k _ σ).imp fun _ m => ⟨m.1, m.2.1⟩, fun _ he _ => vectors O W s he⟩,
      fun v => ⟨((O.invariants π).component v).1, component I O s v⟩, newform I O s, R π, T _ s.1⟩
  · rintro ⟨σ, rfl, u, ⟨⟨e, he⟩, ⟨ψ, mem, ne⟩, all⟩, -, -, -⟩
    exact same_iff.2 ⟨u, (W _ σ e π.pos u he ψ mem ne).2.2.mono fun v s => (((O.invariants π).satake v _).1 ⟨_, all e he ψ mem ne, s⟩).2.symm⟩

end MainClauses.ArithmeticGeometry.Dict
