import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.Independence
import Gln.GaussianModel.Foundations.SlidingFunctions.Purity.Basic

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences.Lift
open Systems Matrix
variable {G : Type} [Group G] [TopologicalSpace G] {𝒢 : Lift G} {ℓ : ℕ} [Fact ℓ.Prime] {ι : ℚ_[ℓ] →+* ℂ} {H : Subgroup GalQ} {f u v : GalQ → ℂ}
  {φ : G → ℂ} {w : ℤ} {k : IntermediateField ℚ Qbar} [NumberField k] {S : System k ℓ} {g : G}

variable (𝒢) in
def real (H : Subgroup GalQ) (u : GalQ → ℂ) : G → ℂ := Classical.epsilon fun φ => ∃ w, 𝒢.Gives H u w φ

variable [𝒢.IsDense]

theorem Gives.real_eq (h : 𝒢.Gives H u w φ) : 𝒢.real H u = φ :=
  (Classical.epsilon_spec (p := fun φ => ∃ w, 𝒢.Gives H u w φ) ⟨φ, w, h⟩).elim fun _ k => (k.unique h).1

variable [IsTopologicalGroup G] [Calculus] [Weights]

theorem Matches.real_eq {U : Motive S ι} {n} {π : 𝒢.above k →ₜ* unitaryGroup (Fin n) ℂ} (h : 𝒢.Matches U.ρ π) :
    𝒢.real k.fixingSubgroup U.char = char (matrices π) := (PureMotives.exists_weight U.isMotive).elim fun _ p => (h.gives p.2).real_eq

variable (𝒢) [𝒢.Carries ι]

theorem gives_real (m : IsMotive ι H u) (pure : OfWeight u w) : 𝒢.Gives H u w (𝒢.real H u) := by
  obtain ⟨_, _, h, -, p, -⟩ := 𝒢.exists_gives m
  have := m.finiteIndex
  rwa [h.real_eq, pure.unique p m.isIrr]

theorem isIrr_real (m : IsMotive ι H u) : IsIrr (𝒢.pre H) (𝒢.real H u) := let ⟨_, _, h, i, _⟩ := 𝒢.exists_gives m; h.real_eq ▸ i

theorem continuous_real (m : IsMotive ι H u) : Continuous (𝒢.real H u) := let ⟨_, _, h, _⟩ := 𝒢.exists_gives m; h.real_eq ▸ h.2

theorem star_real (m : IsMotive ι H u) : star (𝒢.real H u) = dual (𝒢.real H u) := by
  obtain ⟨f, ⟨k, _, S, rfl, rfl⟩, m⟩ := m
  obtain ⟨U, rfl⟩ := Links.mem_pieces.1 m
  obtain ⟨π, h, -⟩ := Carries.out (𝒢 := 𝒢) U
  ext g; rw [h.real_eq, Pi.star_apply, dual]
  by_cases m : g ∈ 𝒢.above k
  · rw [char_of_mem _ m, char_of_mem _ (inv_mem m), ← trace_conjTranspose]; exact congrArg (·.1.trace) (map_inv π ⟨g, m⟩).symm
  · rw [char_of_notMem _ m, char_of_notMem _ (mt inv_mem_iff.1 m), star_zero]

variable {𝒢} in
theorem Gives.pieces_eq (h : 𝒢.Gives H f w φ) (c : IsChar H f) (pure : OfWeight f w) (m : ∀ u ∈ pieces H f, IsMotive ι H u) :
    pieces (𝒢.pre H) φ = (pieces H f).map (𝒢.real H) := by
  have (s) (sub : s ⊆ pieces H f) : 𝒢.Gives H s.sum w (s.map (𝒢.real H)).sum := by
    induction s using Multiset.induction with
    | empty => exact ⟨.zero, continuous_const, by simp⟩
    | cons u s ih =>
      obtain ⟨i, sub⟩ := Multiset.cons_subset.1 sub
      have h := 𝒢.gives_real (m u i) (pure.of_mem c i)
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact ⟨h.1.add (ih sub).1, h.2.add (ih sub).2, (h.eq.and (ih sub).eq).mono fun x e j => by simp only [Pi.add_apply, e, mul_add]⟩
  rw [(h.unique (c.sum_pieces ▸ this _ (Multiset.Subset.refl _) :)).1, Characters.pieces_sum (Multiset.forall_mem_map_iff.2 fun u i => 𝒢.isIrr_real (m u i))]

theorem pieces_mul (m : IsMotive ι H u) (n : IsMotive ι H v) : pieces (𝒢.pre H) (𝒢.real H u * 𝒢.real H v) = (pieces H (u * v)).map (𝒢.real H) :=
  let ⟨_, _, p⟩ := PureMotives.exists_weight m; let ⟨_, _, q⟩ := PureMotives.exists_weight n
  ((𝒢.gives_real m p).mul (𝒢.gives_real n q)).pieces_eq (m.isChar.mul n.isChar) (p.mul q) fun _ => m.of_mul n

theorem pieces_restrict (m : IsMotive ι ⊤ u) (o : IsOpen (H : Set GalQ)) :
    pieces (𝒢.pre H) (unit (𝒢.pre H) * 𝒢.real ⊤ u) = (pieces H (unit H * u)).map (𝒢.real H) := let ⟨_, _, p⟩ := PureMotives.exists_weight m
  ((𝒢.gives_real m p).restrict o).pieces_eq (m.isChar.restrict le_top) p.restrict fun _ => m.of_restrict le_top o

theorem pieces_induce (m : IsMotive ι H u) : pieces ⊤ (induce (𝒢.pre H) ⊤ (𝒢.real H u)) = (pieces ⊤ (induce H ⊤ u)).map (𝒢.real ⊤) :=
  let ⟨_, _, p⟩ := PureMotives.exists_weight m; have := m.finiteIndex
  ((𝒢.gives_real m p).induce m.isChar).pieces_eq (m.isChar.induce le_top) p.induce fun _ => m.of_induce le_top

theorem real_twist (m : IsMotive ι H u) (j) : 𝒢.real H (cycloPow ι j * u) = 𝒢.real H u :=
  let ⟨_, _, p⟩ := PureMotives.exists_weight m; ((𝒢.gives_real m p).twist ι j).real_eq

theorem real_dual (m : IsMotive ι H u) {j} (n : IsMotive ι H (cycloPow ι j * dual u)) : 𝒢.real H (cycloPow ι j * dual u) = dual (𝒢.real H u) := by
  have : unit (𝒢.pre H) ∈ pieces (𝒢.pre H) (𝒢.real H (cycloPow ι j * dual u) * dual (dual (𝒢.real H u))) := by
    rw [dual_dual, 𝒢.pieces_mul n m, mul_assoc, (m.isChar.dual.mul m.isChar).pieces_twist, ← (Gives.unit 𝒢 m.isOpen).real_eq,
      ← 𝒢.real_twist (ι := ι) (.unit m.isOpen) j, mul_comm _ u]
    exact Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ (mult_pos.1 (by simp [m.isIrr.mult_mul_dual m.isIrr])))
  rw [← mult_pos, (𝒢.isIrr_real n).mult_mul_dual (𝒢.isIrr_real m).dual] at this
  exact (of_not_not fun n => by simp only [n, ite_false, lt_irrefl] at this : dual _ = _).symm

variable (ι) in
def null : Subgroup G := ⨅ (u) (_ : IsMotive ι ⊤ u), kernel (𝒢.real ⊤ u)

omit [𝒢.IsDense] [IsTopologicalGroup G] [Calculus] [Weights] [𝒢.Carries ι] in
theorem mem_null : g ∈ 𝒢.null ι ↔ ∀ u, IsMotive ι ⊤ u → g ∈ kernel (𝒢.real ⊤ u) := by simp [null]

instance : (𝒢.null ι).Normal := ⟨fun g h x => 𝒢.mem_null.2 fun u m => by
  simpa using conj_mem_kernel (𝒢.isIrr_real m).isChar.mem_classes (𝒢.mem_null.1 h u m) x⁻¹ trivial⟩

theorem isClosed_null : IsClosed (𝒢.null ι : Set G) := by
  simp only [null, Subgroup.coe_iInf]
  refine isClosed_iInter fun u => isClosed_iInter fun m => ?_
  have c := 𝒢.continuous_real m
  exact (congrArg IsClosed (Set.ofPred_forall _)).mpr (isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const)

theorem null_le_induce (m : IsMotive ι H u) : 𝒢.null ι ≤ kernel (induce (𝒢.pre H) ⊤ (𝒢.real H u)) := fun g h x => by
  have := m.finiteIndex
  rw [← ((𝒢.isIrr_real m).isChar.induce le_top).sum_pieces, 𝒢.pieces_induce m]
  simp only [Pi.multiset_sum_apply, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun v i => 𝒢.mem_null.1 h v (m.of_induce le_top i) x)

theorem galois_null (h : g ∈ 𝒢.null ι) : 𝒢.galois g = 1 := by_contra fun ne => by
  obtain ⟨E, _, _, sub⟩ := Motives.GalQ.exists_field (compl_singleton_mem_nhds (Ne.symm ne))
  have o := E.fixingSubgroup_isOpen
  have : E.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois E).2 ‹_›
  have := 𝒢.null_le_induce (.unit o) h 1
  rw [(Gives.unit 𝒢 o).real_eq, induce_unit, one_mul, Pi.smul_apply, Pi.smul_apply, unit_of_notMem (σ := g) (H := 𝒢.pre _) fun m => sub m rfl, unit_of_mem (one_mem _)] at this
  exact relIndex_ne_zero (𝒢.pre E.fixingSubgroup) ⊤ (by simpa using this.symm)

theorem null_le (m : IsMotive ι H u) : 𝒢.null ι ≤ kernel (𝒢.real H u) := fun g h => by
  have := m.finiteIndex
  have i := 𝒢.isIrr_real m
  refine ((i.isChar.induce le_top).restrict le_top).kernel_le_of_mem (i.mem_restrict_induce le_top) fun x => ?_
  classical simp [𝒢.null_le_induce m h x, unit_apply, 𝒢.galois_null h]

end GaussianFoundations.SlidingFunctions.Consequences.Lift
