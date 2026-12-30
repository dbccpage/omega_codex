import Mathlib

open Function Submodule Module End LinearMap

namespace Weil
variable {K A B : Type} [Field K] [AddCommGroup A] [AddCommGroup B] [Module K A] [Module K B]
  {a : End K A} {b : End K B} {f : A →ₗ[K] B} {l l' : K} {U : Submodule K A} {x : A}

variable (a l) in
@[mk_iff] structure NuclearAt (U : Submodule K A := ⊤) : Prop where
  finite : FiniteDimensional K ↥(U ⊓ a.maxGenEigenspace l)
  fitting (k : ℕ) : ∀ x ∈ U, ∃ y ∈ U, x - ((a - l • 1) ^ k) y ∈ a.maxGenEigenspace l

variable (a l) in
noncomputable abbrev multiplicity (U : Submodule K A := ⊤) : ℕ :=
  finrank K ↥(U ⊓ a.maxGenEigenspace l)

theorem nuclearAt_of_finiteDimensional [FiniteDimensional K A] : NuclearAt a l := by
  refine ⟨inferInstance, fun k ↦ ?_⟩
  have sum : Codisjoint (a.maxGenEigenspace l) (range ((a - l • 1) ^ k)) := by
    simpa [← iSup_genEigenspace_eq, genEigenspace_nat] using
      (isCompl_iSup_ker_pow_iInf_range_pow _).codisjoint.mono_right (iInf_le _ k)
  simpa [codisjoint_iff_exists_add_eq, ← eq_sub_iff_add_eq] using sum

theorem mem_of_pow_mem (k : ℕ) (hx : ((a - l • 1) ^ k) x ∈ a.maxGenEigenspace l) :
    x ∈ a.maxGenEigenspace l := by
  simp only [mem_maxGenEigenspace, ← End.mul_apply, ← pow_add] at hx ⊢
  exact hx.elim fun _ h ↦ ⟨_, h⟩

theorem NuclearAt.exists_pow (h : NuclearAt a l U) :
    ∃ n, U ⊓ a.maxGenEigenspace l = U ⊓ ker ((a - l • 1) ^ n) :=
  (Finite.iff_fg.1 h.finite).stabilizes_of_iSup_eq
    ⟨_, monotone_const.inf (iterateKer _).monotone⟩ (by ext; simp [↓mem_iSup_of_chain])

section
variable (hf : Semiconj f a b)
include hf

theorem map_sub_pow (k : ℕ) (x : A) : f (((a - l • 1) ^ k) x) = ((b - l • 1) ^ k) (f x) := by
  induction k <;> simp [pow_succ', hf.eq, *]

theorem map_mem (hx : x ∈ a.maxGenEigenspace l) : f x ∈ b.maxGenEigenspace l := by
  rw [mem_maxGenEigenspace] at hx ⊢
  exact hx.imp fun k hk ↦ by simp [← map_sub_pow hf, hk]

theorem NuclearAt.map_eq (kernel : NuclearAt a l (ker f)) :
    (a.maxGenEigenspace l).map f = range f ⊓ b.maxGenEigenspace l := by
  refine le_antisymm (fun _ ⟨x, hx, eq⟩ ↦ ⟨⟨x, eq⟩, eq ▸ map_mem hf hx⟩) ?_
  rintro _ ⟨⟨x, rfl⟩, mem⟩
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace ..).1 mem
  obtain ⟨y, hy, rest⟩ := kernel.fitting k _ ((map_sub_pow hf k x).trans hk)
  exact ⟨x - y, mem_of_pow_mem k (by rwa [map_sub]), by simpa⟩

theorem NuclearAt.range (ha : NuclearAt a l)
    (finite : FiniteDimensional K ↥(range f ⊓ b.maxGenEigenspace l)) : NuclearAt b l (range f) := by
  refine ⟨finite, ?_⟩
  rintro k _ ⟨x, rfl⟩
  obtain ⟨y, -, rest⟩ := ha.fitting k x trivial
  refine ⟨f y, ⟨y, rfl⟩, ?_⟩
  rw [← map_sub_pow hf, ← map_sub]
  exact map_mem hf rest

variable (l) in
theorem two_of_three {V} (image : range f = V) :
    (NuclearAt a l → NuclearAt b l → NuclearAt b l V) ∧
    (NuclearAt a l → (NuclearAt a l (ker f) ↔ NuclearAt b l V)) ∧
    (NuclearAt a l (ker f) → NuclearAt b l V → NuclearAt a l ∧
      multiplicity a l = multiplicity a l (ker f) + multiplicity b l V) := by
  subst image
  refine ⟨fun ha ⟨_, _⟩ ↦ ?_, fun ha@⟨finite, _⟩ ↦ ⟨fun kernel ↦ ?_, fun image ↦ ?_⟩,
    fun kernel@⟨_, _⟩ image@⟨_, _⟩ ↦ ?_⟩
  ·
    exact ha.range hf (finiteDimensional_of_le (inf_le_inf_right _ le_top))
  ·
    rw [top_inf_eq] at finite
    exact ha.range hf (kernel.map_eq hf ▸ inferInstance)
  ·
    refine ⟨finiteDimensional_of_le (inf_le_inf_right _ le_top), fun k x hx ↦ ?_⟩
    obtain ⟨n, hn⟩ := image.exists_pow
    obtain ⟨y, -, rest⟩ := ha.fitting (k + n) x trivial
    have mem : f y ∈ b.maxGenEigenspace l := mem_of_pow_mem (k + n) <| by
      simpa [map_sub_pow hf, mem_ker.1 hx] using map_mem hf rest
    exact ⟨_, (map_sub_pow hf n y).trans (hn.le ⟨⟨y, rfl⟩, mem⟩).2, by rwa [pow_add] at rest⟩
  have onto := kernel.map_eq hf
  have add : Module.rank K ↥(⊤ ⊓ a.maxGenEigenspace l) =
      ↑(multiplicity a l (ker f) + multiplicity b l (range f)) := by
    rw [top_inf_eq, ← (f.domRestrict _).rank_range_add_rank_ker, range_domRestrict, onto,
      ker_domRestrict, ← rank_map_eq (injective_subtype _) (comap ..), map_comap_subtype,
      inf_comm _ (ker f)]
    simp [add_comm]
  refine ⟨⟨.of_rank_eq_nat add, fun k x _ ↦ ?_⟩, finrank_eq_of_rank_eq add⟩
  obtain ⟨_, ⟨y, rfl⟩, rest⟩ := image.fitting k _ ⟨x, rfl⟩
  rw [← map_sub_pow hf, ← map_sub] at rest
  obtain ⟨m, hm, eq⟩ := onto.ge ⟨⟨_, rfl⟩, rest⟩
  obtain ⟨v, -, hv⟩ := kernel.fitting k _ (sub_mem_ker_iff.2 eq.symm)
  exact ⟨y + v, trivial, by simpa [sub_right_comm _ m, ← sub_sub] using add_mem hv hm⟩

variable (a b l) in
theorem nuclearAt_congr (inj : Injective f) (U : Submodule K A) :
    (NuclearAt a l U ↔ NuclearAt b l (U.map f)) ∧
      multiplicity a l U = multiplicity b l (U.map f) := by
  have eq : a.maxGenEigenspace l = (b.maxGenEigenspace l).comap f := by
    simp [Submodule.ext_iff, ← inj.eq_iff, map_sub_pow hf]
  have equiv := equivMapOfInjective f inj (U ⊓ a.maxGenEigenspace l)
  rw [eq, ← map_inf_eq_map_inf_comap] at equiv
  rw [@nuclearAt_iff, @nuclearAt_iff, @multiplicity, eq]
  simp [Finite.equiv_iff equiv, equiv.finrank_eq, map_sub_pow hf]

end

theorem nuclearAt_smul (u : Kˣ) : (NuclearAt (u.1 • a) l ↔ NuclearAt a (u⁻¹ • l)) ∧
    multiplicity (u.1 • a) l = multiplicity a (u⁻¹ • l) := by
  have pow (k : ℕ) : (u.1 • a - l • 1) ^ k = u ^ k • (a - (u⁻¹ • l) • 1) ^ k := by
    simp [← _root_.smul_pow, smul_sub, ← Units.smul_def]
  have eq : (u.1 • a).maxGenEigenspace l = a.maxGenEigenspace (u⁻¹ • l) := by
    simp [Submodule.ext_iff, ↓pow, smul_eq_zero_iff_eq]
  rw [@nuclearAt_iff, @nuclearAt_iff, @multiplicity, eq]
  refine ⟨and_congr_right' (forall₃_congr fun k x _ ↦ ?_), rfl⟩
  exact (MulAction.toPerm (u ^ k)).exists_congr (by simp [pow])

theorem nuclearAt_of_isUnit (unit : IsUnit (a - l • 1)) :
    NuclearAt a l ∧ multiplicity a l = 0 := by
  rw [isUnit_iff] at unit
  have zero : a.maxGenEigenspace l = ⊥ := by simp [Submodule.ext_iff, iterate_injective unit.1]
  rw [nuclearAt_iff, multiplicity, top_inf_eq, zero]
  simpa [↓sub_eq_zero, Surjective, eq_comm, finiteDimensional_bot] using iterate_surjective unit.2

theorem NuclearAt.maxGenEigenspace_eq {b : End K A} (ha : NuclearAt a l) (hb : NuclearAt b l')
    (left : b * a = 1) (inv : l * l' = 1) : a.maxGenEigenspace l = b.maxGenEigenspace l' := by
  have pow (k : ℕ) : (a - l • 1) ^ k = (b - l' • 1) ^ k * (-l • a) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ, pow_succ', mul_assoc, mul_assoc, ← mul_assoc (b - _), mul_sub,
        ← (Commute.smul_right rfl _).pow_right]
      simp [sub_mul, left, smul_smul, inv, smul_sub]
  have le : a.maxGenEigenspace l ≤ b.maxGenEigenspace l' := by
    simp only [SetLike.le_def, mem_maxGenEigenspace, pow]
    refine fun x ↦ .imp fun k hk ↦ ?_
    simpa [map_sub_pow (congr($(Commute.pow_self b k) ·)), _root_.smul_pow, -neg_smul,
      ← (b ^ k).mul_apply (a ^ k), pow_mul_pow_eq_one k left, left_ne_zero_of_mul_eq_one inv]
      using congrArg (b ^ k) hk
  refine le.antisymm fun x hx ↦ ?_
  obtain ⟨k, hk⟩ := hb.exists_pow
  obtain ⟨y, -, rest⟩ := ha.fitting k x trivial
  rw [pow, End.mul_apply] at rest
  have mem := mem_of_pow_mem k ((sub_mem_iff_right _ hx).1 (le rest))
  rwa [(hk.le ⟨trivial, mem⟩).2, sub_zero] at rest

open Topology in
theorem NuclearAt.of_scale {T : Type} [TopologicalSpace T] [PreconnectedSpace T]
    {V : T → Submodule K A} {𝓕 : Filter T} [𝓕.NeBot] (mem : ∀ x, x ∈ U ↔ ∀ᶠ t in 𝓕, x ∈ V t)
    (ne : l ≠ 0) (near : ∀ s, ∀ᶠ p in 𝓝 (s, s), ∀ x ∈ V p.1, a x ∈ V p.2)
    (nuclear : ∀ t, NuclearAt a l (V t)) (t₀ : T) :
    NuclearAt a l U ∧ multiplicity a l U = multiplicity a l (V t₀) := by
  let R (t) := {y | ∃ m, (a ^ m) y ∈ V t}
  have reach : ∀ s t, R s ⊆ R t := by
    refine PreconnectedSpace.induction₂' _ (fun s ↦ ?_) inferInstance
    have step : ∀ᶠ p in 𝓝 (s, s), R p.1 ⊆ R p.2 :=
      (near s).mono fun _ le y ⟨m, hm⟩ ↦ ⟨m + 1, pow_succ' a m ▸ le _ hm⟩
    exact step.curry_nhds.self_of_nhds.and
      (step.curry_nhds.mono fun _ ↦ Filter.Eventually.self_of_nhds)
  let b (t) : End K _ := mapQ _ _ a (near t).self_of_nhds
  have comm {t} : Semiconj (V t).mkQ a (b t) := fun _ ↦ rfl
  have regular {s t y} (hy : y ∈ V s) (mem : (V t).mkQ y ∈ (b t).maxGenEigenspace l) :
      y ∈ V t := by
    obtain ⟨m, hm⟩ := reach s t ⟨0, hy⟩
    refine (V t).ker_mkQ.le (disjoint_def.1 (disjoint_genEigenspace _ ne ⊤ m) _ mem ?_)
    rw [mem_genEigenspace_nat, mem_ker, ← map_sub_pow comm]
    simpa
  have eq : U ⊓ a.maxGenEigenspace l = V t₀ ⊓ a.maxGenEigenspace l :=
    Submodule.ext fun y ↦ and_congr_left fun hy ↦ (mem y).trans
      ⟨(regular ·.exists.choose_spec (map_mem comm hy)),
        fun h ↦ .of_forall fun _ ↦ regular h (map_mem comm hy)⟩
  refine ⟨⟨eq ▸ (nuclear t₀).finite, fun k x hx ↦ ?_⟩, congr(finrank K $eq)⟩
  rw [mem] at hx
  refine ((nuclear _).fitting k x hx.exists.choose_spec).imp fun y ⟨hy, rest⟩ ↦
    ⟨(mem y).2 (hx.mono fun t ht ↦ regular hy (mem_of_pow_mem k ?_)), rest⟩
  rw [← map_sub_pow comm]
  simpa [(Quotient.mk_eq_zero _).2 ht] using map_mem (@comm t) rest

theorem NuclearAt.finrank_map_eq {l l' : Kˣ} (ha : NuclearAt a l) (hb : NuclearAt b l')
    (β : A →ₗ[K] Dual K B) (adjoint : ∀ x y, l' * β (a x) y = l * β x (b y)) :
    finrank K ((a.maxGenEigenspace l).map β) = finrank K ((b.maxGenEigenspace l').map β.flip) := by
  wlog ge : finrank K ((b.maxGenEigenspace l').map β.flip) ≤
    finrank K ((a.maxGenEigenspace l).map β) generalizing A B l l'
  · exact (this hb ha _ (fun y x ↦ (adjoint x y).symm) (le_of_not_ge ge)).symm
  apply ge.antisymm'
  have orthogonal (k : ℕ) (x) (hk : ((a - l.1 • 1) ^ k) x = 0) (z) :
      β x (((b - l'.1 • 1) ^ k) z) = 0 := by
    induction k generalizing x with
    | zero => simp_all
    | succ k ih =>
      simpa [mul_sub, adjoint, mul_left_comm, pow_succ', sub_eq_zero] using congr(l' * $(ih _ hk))
  have finite := hb.finite
  rw [top_inf_eq] at finite
  rw [← range_domRestrict _ β.flip, ← finrank_range_dualMap_eq_finrank_range]
  refine finrank_le_finrank_of_injective (f := (dualRestrict _).restrict fun _ ⟨x, _, hx⟩ ↦
    ⟨Dual.eval K A x, hx ▸ rfl⟩) <| ker_eq_bot.1 <|
      ker_eq_bot'.2 fun ⟨_, x, hx, rfl⟩ zero ↦ Subtype.ext (ext fun y ↦ ?_)
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace ..).1 hx
  obtain ⟨z, -, rest⟩ := hb.fitting k y trivial
  have eq : β x (y - ((b - l'.1 • 1) ^ k) z) = 0 := congr($zero.1 ⟨_, rest⟩)
  simpa [orthogonal k x hk] using eq

theorem _root_.Module.End.hasSum_trace_pow [TopologicalSpace K] [IsAlgClosed K]
    [FiniteDimensional K B] (u : End K B) (r : ℕ) :
    HasSum (fun z ↦ multiplicity u z • z ^ r) (trace K B (u ^ r)) := by
  classical
  have independent := u.independent_maxGenEigenspace
  rw [trace_eq_sum_trace_restrict' (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      independent u.iSup_maxGenEigenspace_eq_top)
    (WellFoundedGT.finite_ne_bot_of_iSupIndep independent)
    (mapsTo_maxGenEigenspace_of_comm (Commute.self_pow u r))]
  convert hasSum_sum_of_ne_finset_zero (L := .unconditional K) fun z hz ↦ ?_ with z
  ·
    rw [← pow_restrict _ (mapsTo_maxGenEigenspace_of_comm rfl z), multiplicity, top_inf_eq]
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, mul_eq_comp, trace_comp_eq_mul_of_commute_of_isNilpotent z (.pow_self ..)
        (u.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap z), ih, pow_succ', mul_smul_comm]
  ·
    simp [show multiplicity u z = 0 by simpa using hz]

end Weil
