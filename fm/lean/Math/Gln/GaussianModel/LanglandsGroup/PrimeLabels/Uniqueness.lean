import Gln.GaussianModel.LanglandsGroup.PrimeLabels.FrobeniusCycles

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Topology
open GaussianFoundations.Ideles (Place pnorm primeClass)
open Maass.Legs (primesAbove eventually_primesAbove)

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z A : Flow} {N : Cover Θ Z} {E : Type} [Field E] [NumberField E] {𝔭 : Place E} {T : Subgroup Z}

noncomputable def Labels.conjHom (Λ : Labels N E) (le : T ≤ Λ.group.normalCore) (g : Z) : T →ₜ* IdeleClasses E :=
  Λ.cls.comp ⟨.mk' (fun u => ⟨g * u * g⁻¹, le u.2 g⟩) fun _ _ => Subtype.ext (by simp), .subtype_mk (by fun_prop) _⟩

theorem Labels.IsCycleOfPrime.conjHom {Λ : Labels N E} {u : T} {g : Z} (n : Λ.IsCycleOfPrime 𝔭 (g * u * g⁻¹)) (le : T ≤ Λ.group.normalCore) :
    primeDegree 𝔭 = 1 ∧ Λ.conjHom le g u = primeClass 𝔭 :=
  have one := Nat.dvd_one.1 ((n.mem_iff 1).1 (by simpa using le u.2 g))
  ⟨one, Takes.unique ⟨⟨_, le u.2 g⟩, by simp [one], rfl⟩ n.takes⟩

variable [Integers.Large L]

theorem dense_in_subgroup (o : IsOpen (T : Set Z)) {Q : T → Prop} (h : ∀ᶠ p in cofinite, ∀ u : T, IsFrobenius N p u → Q u) {z : T} {U : Set T}
    (n : U ∈ 𝓝 z) : ∀ᶠ k : ℕ in atTop, ∃ y ∈ U, Q (y * ⟨_, RayClassTheory.real_mem o 1⟩ ^ k) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (dense_frobenius N h (o.isOpenMap_subtype_val.image_mem_nhds n))]
    with k ⟨p, m, u, f, y, mem, e⟩
  refine ⟨y, mem, m _ ?_⟩
  simpa [e, ← Flow.real_nat_mul, mul_assoc, ← Flow.real_add] using f

theorem exists_pow_eq_one (o : IsOpen (T : Set Z)) {ι : Type} [Finite ι] (δ : ι → T →ₜ* A)
    (h : ∀ᶠ p in cofinite, ∀ u : T, IsFrobenius N p u → (∀ c, A.pos (δ c u) = 0) ∧ ∃ c, δ c u = 1) : ∃ c, ∃ m > 0, ∀ u, δ c u ^ (m : ℕ) = 1 := by
  let r : T := ⟨_, RayClassTheory.real_mem o 1⟩
  have zero (c) : A.pos (δ c r) = 0 := by
    by_contra ne
    have n : {y | |A.pos (δ c y)| < 1} ∈ 𝓝 (1 : T) := (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
    obtain ⟨k, ⟨y, m, e, -⟩, l⟩ := ((dense_in_subgroup o h n).and
      ((tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.2 ne)).eventually_gt_atTop 1)).exists
    have e : A.pos (δ c y) = -(k * A.pos (δ c r)) := by
      have := e c; rwa [map_mul, map_pow, Flow.pos_mul, Flow.pos_pow, add_eq_zero_iff_eq_neg] at this
    exact l.not_gt (by simpa [e] using m)
  have cover (z) : ∃ c, δ c z = 1 := by
    by_contra! ne
    let x (c) : A.ker := ⟨δ c r, zero c⟩
    have : ∀ᶠ w : T × (ι → A.ker) in 𝓝 (z, 1), ∀ c, δ c w.1 * w.2 c ≠ 1 :=
      eventually_all.2 fun c => ContinuousAt.eventually_ne (by fun_prop) (by simpa using ne c)
    obtain ⟨U, u, V, v, sub⟩ := mem_nhds_prod_iff.1 this
    obtain ⟨k, m, y, n, -, c, e⟩ := (((mapClusterPt_one_atTop_pow x).frequently v).and_eventually (dense_in_subgroup o h u)).exists
    exact sub (a := (y, x ^ k)) ⟨n, m⟩ c (by rwa [map_mul, map_pow] at e)
  have := Fintype.ofFinite ι
  obtain ⟨c, -, f⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover (H := fun c => (δ c).toMonoidHom.ker) (g := 1) (s := .univ)
    (Set.eq_univ_of_forall fun z => by simpa using cover z)
  exact ⟨c, _, Nat.pos_of_ne_zero f.1, fun u => (map_pow ..).symm.trans ((δ c).toMonoidHom.ker.pow_index_mem u)⟩

namespace Labels
variable (Λ Λ' : Labels N E)

omit [Integers.Large L] in
theorem isOpen_core : IsOpen (Λ.group.normalCore : Set Z) :=
  have := RayClassTheory.finiteIndex Λ.isOpen
  Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ Λ.isOpen))

theorem exists_conj_isCycleOfPrime_unique : ∃ g, ∀ {θ 𝔭 𝔮}, Λ.IsCycleOfPrime 𝔭 θ → Λ'.IsCycleOfPrime 𝔮 (g * θ * g⁻¹) → 𝔭 = 𝔮 := by
  let T := Λ.group.normalCore ⊓ Λ'.group.normalCore
  have o : IsOpen (T : Set Z) := Λ.isOpen_core.inter Λ'.isOpen_core
  have fin := RayClassTheory.finiteIndex o
  have le : T ≤ _ := inf_le_left
  have le' : T ≤ _ := inf_le_right
  let δ (c : Z ⧸ T) := toClassFlow.comp (Λ.conjHom le 1 / Λ'.conjHom le' c.out)
  have eq (c u) : δ c u = toClassFlow (Λ.conjHom le 1 u / Λ'.conjHom le' c.out u) := rfl
  obtain ⟨c, m, pos, h⟩ := exists_pow_eq_one (N := N) o δ <| by
    filter_upwards [Λ.eventually_good, Λ'.eventually_good] with p good good' u f
    obtain ⟨𝔭, m, n⟩ := good.prime (f.conj 1)
    refine ⟨fun c => ?_, ?_⟩
    · obtain ⟨𝔮, m', n'⟩ := good'.prime (f.conj c.out)
      simp [eq, n.conjHom le, n'.conjHom le', pos_toClassFlow, pnorm_eq_pow m, pnorm_eq_pow m']
    obtain ⟨x, n'⟩ := good'.cycle f 𝔭 m
    obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul T x
    replace n' : Λ'.IsCycleOfPrime 𝔭 (x * t * u * (x * t)⁻¹) := by convert n'.conj (le' t.2 x) using 1; group
    exact ⟨x, by rw [eq, e, (n.conjHom le).2, (n'.conjHom le').2, div_self', map_one]⟩
  refine ⟨c.out, fun {θ 𝔭 𝔮} n n' => ?_⟩
  let u : T := ⟨_, T.pow_index_mem (θ ^ primeDegree 𝔮)⟩
  have e : Λ'.conjHom le' c.out u = (primeClass 𝔮 : IdeleClasses E) ^ T.index :=
    Takes.unique ⟨⟨_, le' u.2 c.out⟩, by simp [u], rfl⟩ (n'.takes.pow _)
  replace h := h u
  rw [eq, ← map_pow, map_eq_one_iff _ injective_toClassFlow, div_pow, div_eq_one, e, ← pow_mul] at h
  refine n.eq_of_takes (m := primeDegree 𝔮 * T.index * m) (n := T.index * m) (by have := primeDegree_pos 𝔮; have := fin.1; positivity) ?_
  rw [← h, pow_mul, pow_mul]
  exact Takes.pow ⟨⟨_, le u.2 1⟩, by simp [u], rfl⟩ m

theorem exists_conj : ∃ g, (∀ z, z ∈ Λ.group ↔ g * z * g⁻¹ ∈ Λ'.group) ∧
    ∀ᶠ 𝔭 in cofinite, ∀ (u : Λ.group) (u' : Λ'.group), u' = g * u * g⁻¹ → (Λ.IsFrob 𝔭 u ↔ Λ'.IsFrob 𝔭 u') := by
  obtain ⟨g, same⟩ := Λ.exists_conj_isCycleOfPrime_unique Λ'
  have all : ∀ᶠ p in cofinite, Λ.Good p ∧ Λ'.Good p ∧ ∀ {θ 𝔭}, IsFrobenius N p θ → (Λ.IsCycleOfPrime 𝔭 θ ↔ Λ'.IsCycleOfPrime 𝔭 (g * θ * g⁻¹)) := by
    filter_upwards [Λ.eventually_good, Λ'.eventually_good] with p good good'
    refine ⟨good, good', fun f => ?_⟩
    obtain ⟨_, -, n⟩ := good.prime f
    obtain ⟨_, -, n'⟩ := good'.prime (f.conj g)
    exact ⟨fun h => same h n' ▸ n', fun h => same n h ▸ n⟩
  refine ⟨g, fun z => ?_, eventually_primesAbove.1 <| all.mono fun p ⟨good, good', h⟩ 𝔭 m u u' e => ?_⟩
  · let T := Λ.group.normalCore ⊓ Λ'.group.normalCore
    refine (dense_in_subgroup (N := N) (T := T) (Λ.isOpen_core.inter Λ'.isOpen_core) (Q := fun _ => z ∈ Λ.group ↔ g * z * g⁻¹ ∈ Λ'.group)
      (all.mono fun p ⟨good, good', h⟩ u f => ?_) (z := 1) univ_mem).exists.elim fun _ ⟨_, _, h⟩ => h
    obtain ⟨𝔭, -, n⟩ := good.prime f
    rw [good.mem_iff f (Subgroup.normalCore_le _ u.2.1) n, good'.mem_iff (f.conj g) (u.2.2 g) ((h f).1 n), h (f.conj z)]
    group
  rw [good.isFrob_iff m, good'.isFrob_iff m, e]
  refine (MulAut.conj g).toEquiv.exists_congr fun θ => show _ ↔ IsFrobenius N p (g * θ * g⁻¹) ∧ Λ'.IsCycleOfPrime 𝔭 (g * θ * g⁻¹) ∧ _ = (g * θ * g⁻¹) ^ _ from ?_
  rw [show IsFrobenius N p (g * θ * g⁻¹) ↔ IsFrobenius N p θ from ⟨fun f => by simpa [mul_assoc] using f.conj g⁻¹, (·.conj g)⟩]
  exact and_congr_right fun f => and_congr (h f) (by simp)

end Labels

end LanglandsGroupTheory
