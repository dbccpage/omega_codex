import Gln.Reciprocity.FontaineMazur.Traces.Purity.CentralDerivations
import Gln.Reciprocity.FontaineMazur.Traces.Deficiency.ElementarySymmetric
import Gln.Reciprocity.FontaineMazur.Character.Trace.Basic

noncomputable section

open Science.ChevalleyTensorSemisimple Filter Topology Finset FontaineMazurTheory.Character
open scoped BigOperators

namespace FontaineMazurTheory.Traces.Purity

variable {k G X ι : Type} [Field k] {f f' y y' : G → k} {s s' : G × (k →+* ℂ) → ℝ}

def logSize (f : G → k) (a : G × (k →+* ℂ)) : ℝ := Real.log ‖a.2 (f a.1)‖

theorem logSize_prod (t : Finset ι) {α : ι → G → k} (ne : ∀ i g, α i g ≠ 0) :
    logSize (∏ i ∈ t, α i) = ∑ i ∈ t, logSize (α i) := by
  ext a
  simp only [logSize, Finset.prod_apply, Finset.sum_apply, map_prod, norm_prod]
  exact Real.log_prod (by simp [ne])

variable [Group G]

def HasSlope (f : G → k) (s : G × (k →+* ℂ) → ℝ) : Prop :=
  ∃ (ψ : G →* k) (R : ℕ), R ≠ 0 ∧ logSize ψ = R • s ∧ ∀ᶠ π : Reductive k G in atTop,
    ∀ Z : invariantDerivations π.rep, IsCentral Z → ∃ e, f ∈ eigen Z e ∧ ⇑ψ ∈ eigen Z (R • e)

theorem hasSlope_one : HasSlope (1 : G → k) 0 :=
  ⟨1, 1, one_ne_zero, by ext; simp [logSize], .of_forall fun _ Z _ =>
    ⟨0, SetLike.one_mem_graded _, by rw [smul_zero]; exact SetLike.one_mem_graded (eigen Z)⟩⟩

theorem HasSlope.mul (h : HasSlope f s) (h' : HasSlope f' s') : HasSlope (f * f') (s + s') := by
  obtain ⟨ψ, R, ne, size, h⟩ := h
  obtain ⟨ψ', R', ne', size', h'⟩ := h'
  refine ⟨ψ ^ R' * ψ' ^ R, R * R', mul_ne_zero ne ne', ?_, ?_⟩
  · have : logSize ⇑(ψ ^ R' * ψ' ^ R) = R' • logSize ψ + R • logSize ψ' := by
      ext a
      simp [logSize, Real.log_mul, ((Group.isUnit a.1).map ψ).ne_zero, ((Group.isUnit a.1).map ψ').ne_zero]
    rw [this, size, size']; module
  filter_upwards [h, h'] with π h h' Z central
  obtain ⟨e, hf, hψ⟩ := h Z central
  obtain ⟨e', hf', hψ'⟩ := h' Z central
  refine ⟨e + e', SetLike.mul_mem_graded hf hf', ?_⟩
  rw [show (R * R') • (e + e') = R' • R • e + R • R' • e' by module]
  exact SetLike.mul_mem_graded (SetLike.pow_mem_graded R' hψ) (SetLike.pow_mem_graded R hψ')

theorem HasSlope.translate (h : HasSlope f s) (g : G) : HasSlope (fun x => f (g * x)) s :=
  have ⟨ψ, R, ne, size, h⟩ := h
  ⟨ψ, R, ne, size, h.mono fun _ h Z central => (h Z central).imp fun _ => .imp_left (translate_mem_eigen · g)⟩

def negative (x : X → G × (k →+* ℂ)) : Submodule k (G → k) := .span k {f | ∃ s, s ∘ x < 0 ∧ HasSlope f s}

variable {x : X → G × (k →+* ℂ)}

theorem mul_mem_negative (h : f ∈ negative x) (h' : f' ∈ negative x) : f * f' ∈ negative x := by
  have := Submodule.mul_mem_mul h h'
  rw [negative, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨f, ⟨s, neg, h⟩, f', ⟨s', neg', h'⟩, rfl⟩
  exact ⟨s + s', add_neg neg neg', h.mul h'⟩

theorem translate_mem_negative (h : f ∈ negative x) (g : G) : (fun a => f (g * a)) ∈ negative x := by
  have : negative x ≤ (negative x).comap (LinearMap.funLeft k k (g * ·)) :=
    Submodule.span_le.2 fun _ ⟨s, neg, h⟩ => Submodule.subset_span ⟨s, neg, h.translate g⟩
  exact this h

variable [CharZero k] [IsAlgClosed k]

theorem HasSlope.eventually_seen (h : HasSlope f s) (ne : s ≠ 0) : ∀ᶠ π : Reductive k G in atTop,
    (∀ Z : invariantDerivations π.rep, IsCentral Z → ∃ e, f ∈ eigen Z e) ∧
      ∃ Z : invariantDerivations π.rep, IsCentral Z ∧ ∃ e ≠ 0, f ∈ eigen Z e := by
  obtain ⟨ψ, R, pos, size, h⟩ := h
  have infinite : (Set.range ψ).Infinite := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 (size ▸ smul_ne_zero pos ne : logSize ψ ≠ 0)
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ψ (a.1 ^ n)) (fun m n eq => ?_)
      fun _ => ⟨_, rfl⟩
    have := congr(Real.log ‖a.2 $eq‖)
    simp only [map_pow, norm_pow, Real.log_pow] at this
    exact_mod_cast mul_right_cancel₀ ha this
  filter_upwards [h] with π h
  obtain ⟨_, -, a, -, eq⟩ := h 0 fun _ => rfl
  obtain ⟨Z, central, seen⟩ := exists_isCentral π.semisimple (eq ▸ a.2) infinite
  obtain ⟨e, hf, hψ⟩ := h Z central
  exact ⟨fun Z central => (h Z central).imp fun _ => And.left, Z, central, e,
    fun zero => seen (by simpa [zero] using hψ), hf⟩

theorem one_notMem_negative : 1 ∉ negative x := by
  classical
  intro mem
  obtain ⟨t, sub, mem⟩ := Submodule.mem_span_finite_of_mem_span mem
  obtain ⟨π, h⟩ := ((eventually_all_finset t).2 fun f hf =>
    (sub hf).elim fun s h => h.2.eventually_seen (by rintro rfl; exact h.1.ne rfl)).exists
  clear sub
  induction t using Finset.induction with
  | empty => simp at mem
  | insert f t _ ih =>
    obtain ⟨⟨-, Z, central, e, ne, hf⟩, rest⟩ := (forall_mem_insert _ _ _).1 h
    obtain ⟨T, hT⟩ := exists_operator Z
    refine ih ?_ rest
    have : Submodule.span k ↑(insert f t) ≤ (Submodule.span k (t : Set (G → k))).comap (1 - e⁻¹ • T) := by
      rw [Submodule.span_le, coe_insert]
      refine Set.insert_subset (by simp [hT _ _ hf, ne]) fun f' mem => ?_
      obtain ⟨e', hf'⟩ := (rest f' mem).1 Z central
      have := Submodule.subset_span (R := k) mem
      simpa [hT _ _ hf'] using sub_mem this (Submodule.smul_mem _ e⁻¹ (Submodule.smul_mem _ e' this))
    simpa [hT _ _ (SetLike.one_mem_graded (eigen Z))] using this mem

variable [TopologicalSpace G] [TopologicalSpace k]

def IsEigenvalue (y : G → k) (s : G × (k →+* ℂ) → ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (z : J → G → k), y ∈ Set.range z ∧
    ∀ j : ℕ, Continuous (∑ i, z i ^ j) ∧ HasSlope (∑ i, z i ^ j) (j • s)

theorem isEigenvalue_one : IsEigenvalue (1 : G → k) 0 :=
  ⟨Unit, inferInstance, 1, ⟨(), rfl⟩, by simp [hasSlope_one, continuous_one]⟩

variable [IsTopologicalRing k]

theorem IsEigenvalue.mul (h : IsEigenvalue y s) (h' : IsEigenvalue y' s') :
    IsEigenvalue (y * y') (s + s') := by
  obtain ⟨J, _, z, ⟨i, rfl⟩, h⟩ := h
  obtain ⟨J', _, z', ⟨i', rfl⟩, h'⟩ := h'
  refine ⟨J × J', inferInstance, fun i => z i.1 * z' i.2, ⟨(i, i'), rfl⟩, fun j => ?_⟩
  simp only [mul_pow, Fintype.sum_prod_type, ← sum_mul_sum, smul_add]
  exact ⟨(h j).1.mul (h' j).1, (h j).2.mul (h' j).2⟩

theorem IsEigenvalue.prod {y : ι → G → k} {s : ι → _} (h : ∀ i, IsEigenvalue (y i) (s i)) (t : Finset ι) :
    IsEigenvalue (∏ i ∈ t, y i) (∑ i ∈ t, s i) := by
  induction t using Finset.cons_induction with
  | empty => exact isEigenvalue_one
  | cons i t _ ih => rw [prod_cons, sum_cons]; exact (h i).mul ih

theorem IsEigenvalue.pow (h : IsEigenvalue y s) (n : ℕ) : IsEigenvalue (y ^ n) (n • s) := by
  simpa only [prod_const, sum_const, card_range] using IsEigenvalue.prod (fun _ => h) (range n)

variable [IsTopologicalGroup G]

theorem exists_isEigenvalue {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] {σ : G →* Matrix n n k}
    (full : Submodule.span k (Set.range σ) = ⊤) (continuous : Continuous fun g => (σ g).trace) :
    ∃ α : n → G → k, (∀ g j, (σ (g ^ j)).trace = ∑ i, α i g ^ j) ∧ (∀ i g, α i g ≠ 0) ∧
      ∀ i, IsEigenvalue (α i) (𝔼 i, logSize (α i)) := by
  choose α hα using fun g => Eigenvalues.exists_charpoly_eq_prod (σ g)
  have trace (g j) : (σ (g ^ j)).trace = ∑ i, α g i ^ j := by rw [map_pow, Eigenvalues.trace_pow (hα g)]
  let ψ := Matrix.detMonoidHom.comp σ
  have det : ⇑ψ = ∏ i, (α · i) := by ext g; rw [Finset.prod_apply]; exact Eigenvalues.det_eq (hα g)
  have ne (i g) : α g i ≠ 0 := fun zero => ((Group.isUnit g).map ψ).ne_zero <| by
    rw [det, Finset.prod_apply]; exact prod_eq_zero (mem_univ i) zero
  refine ⟨fun i g => α g i, trace, ne, fun i => ⟨n, inferInstance, fun i g => α g i, ⟨i, rfl⟩, fun j => ?_⟩⟩
  rw [show ∑ i, (α · i) ^ j = fun g => (σ (g ^ j)).trace by ext; rw [trace]; simp]
  refine ⟨continuous.comp (continuous_pow j), ψ ^ j, Fintype.card n, Fintype.card_ne_zero, ?_, ?_⟩
  · rw [smul_comm, Fintype.card_smul_expect, ← logSize_prod _ ne, ← det]
    ext; simp [logSize]
  filter_upwards [eventually_entry_mem full] with π h Z central
  obtain ⟨e, h⟩ := h Z central
  have all : ∀ a b, (fun g => σ (g ^ j) a b) ∈ eigen Z (j • e) := by
    induction j with
    | zero => intro a b; simp only [pow_zero, zero_smul]; exact SetLike.algebraMap_mem_graded (eigen Z) (σ 1 a b)
    | succ j ih =>
      intro a b
      rw [succ_nsmul]
      convert Submodule.sum_mem _ fun c (_ : c ∈ univ) => SetLike.mul_mem_graded (ih a c) (h c b)
      rw [pow_succ, map_mul, Matrix.mul_apply, Finset.sum_apply]; rfl
  refine ⟨j • e, ?_, ?_⟩
  · convert Submodule.sum_mem _ fun a (_ : a ∈ univ) => all a a
    rw [Finset.sum_apply]; rfl
  · rw [smul_comm, ← card_univ, ← sum_const]
    refine SetLike.pow_mem_graded (A := eigen Z) (r := ⇑ψ) j ?_
    convert Submodule.sum_mem _ fun (p : Equiv.Perm n) (_ : p ∈ univ) => Submodule.smul_mem _
      ((p.sign : ℤ) : k) (SetLike.prod_mem_graded (eigen Z) (F := univ) _ _ fun i _ => h (p i) i) using 1
    ext g
    simp [ψ, Matrix.det_apply']

theorem isEigenvalue_character (χ : G →* k) (continuous : Continuous χ) : IsEigenvalue χ (logSize χ) := by
  obtain ⟨α, trace, -, h⟩ := exists_isEigenvalue (σ := (Matrix.scalar Unit).toMonoidHom.comp χ)
    (eq_top_iff.2 fun M _ => by
      convert Submodule.smul_mem _ (M () ()) (Submodule.subset_span (R := k) (Set.mem_range_self (1 : G)))
      ext; simp) (by simpa using continuous)
  have : ⇑χ = α () := funext fun g => by simpa using trace g 1
  simpa [this] using h ()

theorem IsEigenvalue.dense [CompactSpace G] [T1Space k] (h : IsEigenvalue y s) (neg : s ∘ x < 0) :
    ∃ U : Set G, IsOpen U ∧ Dense U ∧ ∀ g ∈ U, y g ≠ 1 := by
  obtain ⟨J, _, z, ⟨i, rfl⟩, h⟩ := h
  let S : Subalgebra k (k × (G → k)) :=
    { carrier := {a | Continuous a.2 ∧ (fun g => a.2 g - a.1) ∈ negative x}
      mul_mem' {a b} ha hb := ⟨ha.1.mul hb.1, by
        convert add_mem (mul_mem_negative ha.2 hb.2)
          (add_mem (Submodule.smul_mem _ b.1 ha.2) (Submodule.smul_mem _ a.1 hb.2)) using 1
        ext; simp; ring⟩
      add_mem' ha hb := ⟨ha.1.add hb.1, by convert add_mem ha.2 hb.2 using 1; ext; simp; ring⟩
      algebraMap_mem' c := ⟨continuous_const (y := c), by convert (negative x).zero_mem; simp⟩ }
  obtain ⟨f, hf⟩ : ∃ f, f = ∏ i, (1 - z i) := ⟨_, rfl⟩
  have mem : (1, f) ∈ S := by
    have : ((1 : k), f) = ∏ i, (1 + -1 * ((0 : k), z i)) := by
      ext : 1 <;> simp [Prod.fst_prod, Prod.snd_prod, hf, sub_eq_add_neg]
    rw [this, Deficiency.prod_one_add_mul]
    refine sum_mem fun m _ => mul_mem (pow_mem (neg_mem (one_mem _)) _) (Deficiency.elem_mem S (fun j hj => ?_) m)
    rw [show ∑ i, ((0 : k), z i) ^ j = (0, ∑ i, z i ^ j) by ext : 1 <;> simp [Prod.fst_sum, Prod.snd_sum, hj]]
    exact ⟨(h j).1, Submodule.subset_span ⟨j • s, nsmul_neg neg hj, by simpa only [sub_zero] using (h j).2⟩⟩
  refine ⟨(f ⁻¹' {0})ᶜ, (isClosed_singleton.preimage mem.1).isOpen_compl, ?_, fun g hg one => hg ?_⟩
  · rw [← interior_eq_empty_iff_dense_compl]
    by_contra! nonempty
    obtain ⟨t, cover⟩ := compact_covered_by_mul_left_translates isCompact_univ nonempty
    have : ∏ a ∈ t, ((1 : k), fun g => f (a * g)) ∈ S := prod_mem fun a _ =>
      ⟨mem.1.comp (continuous_const.mul continuous_id), translate_mem_negative mem.2 a⟩
    apply one_notMem_negative (x := x)
    convert neg_mem this.2 using 1
    ext g
    obtain ⟨a, ha, zero⟩ := Set.mem_iUnion₂.1 (cover (Set.mem_univ g))
    simp [Prod.fst_prod, Prod.snd_prod, prod_eq_zero (f := fun a => f (a * g)) ha zero]
  · rw [Set.mem_preimage, hf, Finset.prod_apply]
    exact prod_eq_zero (mem_univ i) (sub_eq_zero.2 one.symm)

end FontaineMazurTheory.Traces.Purity
