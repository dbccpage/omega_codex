import Gln.GaussianModel.Ramanujan.Variety.Dimension.Basic
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedMaps
import Gln.GaussianModel.Ramanujan.Variety.Dimension.RegularSequences
import Gln.GaussianModel.Ramanujan.Variety.Points.AssociatedPoints
import Gln.GaussianModel.Ramanujan.Variety.Constructions

noncomputable section
namespace RamanujanBound.Variety
open Filter Function
variable {k : Type} [Field k] {X : Variety k} {x : X.Point} {Z : Set X.Point} {g h : X.G} {d : ℕ} {ι : Type*} [Fintype ι] {V : Submodule k X.A}

theorem exists_avoid [Infinite k] (hZ : Z.Finite) (H : ∀ x ∈ Z, ∃ a ∈ V, a ∉ x.ideal) : ∃ a ∈ V, ∀ x ∈ Z, a ∉ x.ideal := by
  have := hZ.to_subtype
  obtain ⟨a, h⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun x : Z => (x.1.ideal.restrictScalars k).comap V.subtype)
    fun x => by simpa [Submodule.eq_top_iff'] using H x x.2
  exact ⟨a, a.2, fun x m => h ⟨x, m⟩⟩

variable [X.Projective]

theorem Point.exists_zero (s : X.Form) (hs : X.Ample s.deg) (h : x.dim ≠ 0) : ∃ y, x ≤ y ∧ s.val ∈ y.ideal ∧ x.dim ≤ y.dim + 1 := by
  suffices ∃ y, x ≤ y ∧ s.val ∈ y.ideal from this.elim fun _ h => (krull_one s h.1 h.2).imp fun _ h => ⟨h.1, h.2.2⟩
  contrapose! h
  have unit (n : ℕ) {y} (l : x ≤ y) : s.val ^ n ∉ y.ideal := mt (y.isPrime.mem_of_pow_mem n) (h y l)
  have int {n : ℕ} {a} (m : a ∈ X.deg (n • s.deg)) : IsIntegral k (x.coords.eval a / x.coords.eval (s.val ^ n)) := by
    by_contra c
    obtain ⟨V, l, c⟩ := (integralClosure k x.ideal.ResidueField).toSubring.exists_le_valuationSubring_of_isIntegrallyClosedIn c
    obtain ⟨y, l, hy⟩ := x.exists_centre V.valuation fun c => V.valuation_le_one ⟨_, l isIntegral_algebraMap.algebraMap⟩
    exact c (V.mem_of_valuation_le_one _ ((map_div₀ ..).trans_le (div_le_one_of_le₀ (hy m (X.pow_mem s.mem n) (unit n l)).1 zero_le)))
  refine dim_eq_zero.2 (x.pt_coords ▸ x.coords.isMax_of_ratios fun g a ha b hb => ?_)
  obtain ⟨n, c, hc, nc⟩ := (hs x (-g)).exists
  have := (int (X.mul_mem ha hc (add_neg_cancel_left ..))).mul (int (X.mul_mem hb hc (add_neg_cancel_left ..))).inv
  rwa [← div_eq_mul_inv, div_div_div_cancel_right₀, map_mul, map_mul, mul_div_mul_right] at this
  exacts [mt Ideal.algebraMap_residueField_eq_zero.1 nc, mt Ideal.algebraMap_residueField_eq_zero.1 (unit n le_rfl)]

theorem Point.exists_zero_of_ample (s : ι → X.Form) (hs : ∀ i, X.Ample (s i).deg) (l : Fintype.card ι ≤ x.dim) :
    ∃ y, x ≤ y ∧ (∀ i, (s i).val ∈ y.ideal) ∧ x.dim ≤ y.dim + Fintype.card ι := by
  suffices ∀ t : Finset ι, ∃ y, x ≤ y ∧ (∀ i ∈ t, (s i).val ∈ y.ideal) ∧ x.dim ≤ y.dim + t.card by simpa using this .univ
  intro t
  induction t using Finset.cons_induction with
  | empty => exact ⟨x, by simp⟩
  | cons i t n ih =>
    obtain ⟨y, a, m, _⟩ := ih
    have := (t.cons i n).card_le_univ
    rw [Finset.card_cons] at this ⊢
    obtain ⟨w, c, m', _⟩ := y.exists_zero (s i) (hs i) (by omega)
    exact ⟨w, a.trans c, (Finset.forall_mem_cons ..).2 ⟨m', fun j h => c (m j h)⟩, by omega⟩

theorem Ample.exists_forms (hh : X.Ample h) (hZ : IsClosed Z) (l : ∀ x ∈ Z, x.dim < d) :
    ∃ n ≠ 0, ∃ s : Fin d → X.A, (∀ i, s i ∈ X.deg (n • h) ∧ s i ∈ X.irr) ∧ ∀ x ∈ Z, ∃ i, s i ∉ x.ideal := by
  induction d generalizing Z with
  | zero => exact ⟨1, one_ne_zero, 0, by simpa using l⟩
  | succ d ih =>
    obtain ⟨t, e⟩ := exists_finset_generic hZ
    obtain ⟨m, ⟨a, ha, irr, av⟩, m0⟩ := ((hh.avoid (I := X.irr) t.finite_toSet (by simp) 0).and (eventually_ne_atTop 0)).exists
    obtain ⟨n, n0, s, hs, H⟩ := ih (hZ.sdiff (Form.isOpen_chart ⟨_, a, ha⟩)) fun y ⟨hy, z⟩ => by
      obtain ⟨x, m, c⟩ := (e y).1 hy
      have := l x ((e x).2 ⟨x, m, le_rfl⟩)
      have := Point.dim_lt (c.lt_of_ne fun e => z (e ▸ av x m))
      omega
    refine ⟨n * m, mul_ne_zero n0 m0, Fin.cons (a ^ n) fun i => s i ^ m, Fin.forall_fin_succ.2 ⟨?_, fun i => ?_⟩, fun x hx => ?_⟩
    · exact ⟨by simpa [mul_smul] using X.pow_mem ha n, X.irr.pow_mem_of_mem irr n n0.bot_lt⟩
    · exact ⟨by simpa [mul_nsmul] using X.pow_mem (hs i).1 m, X.irr.pow_mem_of_mem (hs i).2 m m0.bot_lt⟩
    · simpa [Fin.exists_fin_succ, x.isPrime.pow_mem_iff_mem _ n0.bot_lt, x.isPrime.pow_mem_iff_mem _ m0.bot_lt, hx, imp_iff_not_or] using H x

theorem Ample.dim_lt_iff (hh : X.Ample h) (hZ : IsClosed Z) :
    (∀ x ∈ Z, x.dim < d) ↔ ∃ n ≠ 0, ∃ s : Fin d → X.A, (∀ i, s i ∈ X.deg (n • h)) ∧ ∀ x ∈ Z, ∃ i, s i ∉ x.ideal := by
  refine ⟨fun l => ?_, fun ⟨n, n0, s, hs, H⟩ x m => not_le.1 fun l => ?_⟩
  · obtain ⟨n, n0, s, hs, H⟩ := hh.exists_forms hZ l
    exact ⟨n, n0, s, fun i => (hs i).1, H⟩
  · obtain ⟨y, l, z, -⟩ := x.exists_zero_of_ample (fun i => ⟨_, _, hs i⟩) (fun _ => hh.nsmul n0) (by simpa)
    exact (H y (Point.mem_of_isClosed hZ m l)).elim fun i n => n (z i)

theorem Ample.exists_system (hh : X.Ample h) : ∃ n ≠ 0, ∃ S : X.System (Fin (X.dim + 1)), S.deg = n • h ∧ ∀ i, S.val i ∈ X.irr := by
  obtain ⟨n, n0, s, hs, H⟩ := hh.exists_forms isClosed_univ fun x _ => Nat.lt_succ_of_le x.dim_le
  exact ⟨n, n0, ⟨_, s, fun i => (hs i).1, (irr_le_radical_span fun i => ⟨_, _, (hs i).1⟩).2 (H · trivial)⟩, rfl, fun i => (hs i).2⟩

variable [Infinite k]

theorem exists_general_forms (V : Submodule k X.A) (hZ : IsClosed Z) (l : ∀ x ∈ Z, x.dim < d) (r : ℕ) :
    ∃ s : Fin r → X.A, (∀ i, s i ∈ V) ∧ ∀ x ∈ Z, (∀ i, s i ∈ x.ideal) → (∀ a ∈ V, a ∈ x.ideal) ∨ x.dim + r < d := by
  induction r with
  | zero => exact ⟨0, nofun, fun x m _ => .inr (l x m)⟩
  | succ r ih =>
    obtain ⟨s, hs, H⟩ := ih
    obtain ⟨t, e⟩ := exists_finset_generic (hZ.inter (isClosed_zeros (.span (.range s))))
    simp only [Set.mem_inter_iff, mem_zeros, Ideal.span_le, Set.range_subset_iff] at e
    obtain ⟨a, ha, av⟩ := exists_avoid (t.finite_toSet.sep fun x => ∃ a ∈ V, a ∉ x.ideal) fun _ => And.right
    refine ⟨Fin.cons a s, Fin.cases ha hs, fun y hy z => or_iff_not_imp_left.2 fun n => ?_⟩
    obtain ⟨x, m, c⟩ := (e y).1 ⟨hy, fun i => z i.succ⟩
    have n : ¬ ∀ a ∈ V, a ∈ x.ideal := fun h => n fun a m => c (h a m)
    have := (((e x).2 ⟨x, m, le_rfl⟩).elim (H x)).resolve_left n
    have := Point.dim_lt (c.lt_of_ne fun e => av x ⟨m, by simpa using n⟩ (e ▸ z 0))
    omega

theorem exists_forms_of_free (hZ : IsClosed Z) (l : ∀ x ∈ Z, x.dim < d) (H : ∀ x ∈ Z, ∃ a ∈ V, a ∉ x.ideal) :
    ∃ s : Fin d → X.A, (∀ i, s i ∈ V) ∧ ∀ x ∈ Z, ∃ i, s i ∉ x.ideal := by
  obtain ⟨s, hs, h⟩ := exists_general_forms V hZ l d
  refine ⟨s, hs, fun x m => not_forall.1 fun z => ?_⟩
  obtain ⟨a, ha, n⟩ := H x m
  exact n ((h x m z).resolve_right (by omega) a ha)

theorem Generated.exists_system (hg : X.Generated g) (l : X.dim < d) : ∃ S : X.System (Fin d), S.deg = g := by
  obtain ⟨s, hs, H⟩ := exists_forms_of_free isClosed_univ (fun x _ => x.dim_le.trans_lt l) fun x _ => hg x
  exact ⟨⟨g, s, hs, (irr_le_radical_span fun i => ⟨_, _, hs i⟩).2 (H · trivial)⟩, rfl⟩

theorem exists_regularSeq (M : ι → X.Mod) [∀ j, Module.Finite X.A (M j)] {e : Fin d → X.G} (V : Fin d → Submodule k X.A)
    (hV : ∀ i, V i ≤ X.deg (e i)) (H : ∀ i (x : X.Point), ∃ a ∈ V i, a ∉ x.ideal) :
    ∃ s : Fin d → X.A, (∀ i, s i ∈ V i) ∧ ∀ j n, X.RegularSeq (M j) ((List.ofFn s).take n) := by
  induction d with
  | zero => exact ⟨0, nofun, fun _ _ => by simpa using .nil⟩
  | succ d ih =>
    obtain ⟨s, hs, r⟩ := ih (V ·.castSucc) (fun _ => hV _) fun _ => H _
    have : X.Homog (.ofList (List.ofFn s)) := X.homog_span (List.forall_mem_ofFn_iff.2 fun i => ⟨_, hV _ (hs i)⟩)
    obtain ⟨a, ha, av⟩ := exists_avoid (Set.finite_iUnion fun j => X.finite_associatedPoints_of_finite ((M j).modIdeal (.ofList (List.ofFn s)))) fun x _ => H (.last d) x
    refine ⟨Fin.snoc s a, Fin.lastCases (by simpa) (by simpa), fun j n => ?_⟩
    simp only [List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append]
    obtain l | l := le_or_gt n d
    · rw [List.take_append_of_le_length (by simpa)]; exact r j n
    rw [List.take_of_length_le (by simpa)]
    exact .append (List.take_length (l := List.ofFn s) ▸ r j _)
      (regularSeq_singleton.2 (((M j).modIdeal _).injOn_smul_iff.2 fun _ _ y m _ => av y (Set.mem_iUnion_of_mem j m)))

end RamanujanBound.Variety
