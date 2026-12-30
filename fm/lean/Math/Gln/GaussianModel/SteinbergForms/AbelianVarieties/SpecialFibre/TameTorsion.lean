import Gln.GaussianModel.SteinbergForms.AbelianVarieties.IntegralModels

noncomputable section
namespace SteinbergForms.Abelian
open Module

variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] (Λ : Submodule ℤ V) (p : ℕ) [hp : Fact p.Prime] [Λ.IsLattice ℚ]
  {Λ' : Submodule ℤ W} [Λ'.IsLattice ℚ]

namespace Tame

theorem exists_nsmul_mem (a : V) : ∃ k : ℕ, 0 < k ∧ k • a ∈ Λ := by
  induction Submodule.eq_top_iff'.1 (Submodule.IsLattice.span_eq_top (A := ℚ) (M := Λ)) a using Submodule.span_induction with
  | mem a h => exact ⟨1, one_pos, by simpa⟩
  | zero => exact ⟨1, one_pos, by simp⟩
  | add a b _ _ x y =>
    obtain ⟨k, z, x⟩ := x; obtain ⟨l, w, y⟩ := y
    exact ⟨k * l, mul_pos z w, by rw [nsmul_add, mul_nsmul, mul_nsmul']; exact add_mem (nsmul_mem x _) (nsmul_mem y _)⟩
  | smul q a _ x =>
    obtain ⟨k, z, x⟩ := x
    refine ⟨k * q.den, mul_pos z q.pos, ?_⟩
    convert zsmul_mem x q.num using 1
    match_scalars; rw [← Rat.mul_den_eq_num]; ring

variable (Λ') in
theorem exists_nsmul_map (u : V →ₗ[ℚ] W) : ∃ k : ℕ, 0 < k ∧ ∀ a ∈ Λ, k • u a ∈ Λ' := by
  obtain ⟨s, e⟩ := Submodule.IsLattice.fg (A := ℚ) (M := Λ)
  choose k z h using fun a => exists_nsmul_mem Λ' (u a)
  refine ⟨∏ a ∈ s, k a, Finset.prod_pos fun a _ => z a, e.ge.trans (c := Λ'.comap ((∏ a ∈ s, k a) • u.restrictScalars ℤ)) (Submodule.span_le.2 fun a m => ?_)⟩
  obtain ⟨l, f⟩ := Finset.dvd_prod_of_mem k m
  show (∏ a ∈ s, k a) • u a ∈ Λ'
  rw [f, mul_nsmul]; exact nsmul_mem (h a) _

variable {Λ p} in
omit [Module ℚ V] hp [Λ.IsLattice ℚ] in
theorem eq_zero_of_pow {a : V ⧸ Λ} (t : a ∈ tame Λ p) {j : ℕ} (h : p ^ j • a = 0) : a = 0 :=
  let ⟨_, c, e⟩ := t; (nsmul_eq_zero_iff_of_coprime (c.pow_right j)).1 ⟨e, h⟩

theorem existsUnique (a : V) : ∃! t : tame Λ p, ∃ j : ℕ, p ^ j • (Λ.mkQ a - t) = 0 := by
  refine existsUnique_of_exists_of_unique ?_ fun s t ⟨i, x⟩ ⟨j, y⟩ => sub_eq_zero.1 (Subtype.ext (eq_zero_of_pow (s - t).2 (j := i + j) ?_))
  · obtain ⟨k, z, m⟩ := exists_nsmul_mem Λ a
    obtain ⟨j, l, d, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.ne' p hp.1.ne_one
    have c := (hp.1.coprime_iff_not_dvd.2 d).symm
    have m : (p ^ j * l) • Λ.mkQ a = 0 := by rw [← map_nsmul]; exact (Submodule.Quotient.mk_eq_zero _).2 m
    obtain ⟨x, y, e⟩ := (c.pow_right j).isCoprime
    refine ⟨⟨y • p ^ j • Λ.mkQ a, l, c, by linear_combination (norm := module) y • m⟩, j, ?_⟩
    show p ^ j • (Λ.mkQ a - y • p ^ j • Λ.mkQ a) = 0
    linear_combination (norm := module) x • m - e • p ^ j • Λ.mkQ a
  · rw [AddSubgroup.coe_sub]; linear_combination (norm := module) p ^ i • y - p ^ j • x

end Tame

@[irreducible] def toTame : V →+ tame Λ p := .mk' (fun a => (Tame.existsUnique Λ p a).choose) fun a b => by
  obtain ⟨i, x⟩ := (Tame.existsUnique Λ p a).choose_spec.1
  obtain ⟨j, y⟩ := (Tame.existsUnique Λ p b).choose_spec.1
  refine ((Tame.existsUnique Λ p _).choose_spec.2 _ ⟨i + j, ?_⟩).symm
  rw [map_add, AddSubgroup.coe_add]; linear_combination (norm := module) p ^ i • y + p ^ j • x

variable {Λ p} {a : V}

theorem toTame_eq_iff {t} : toTame Λ p a = t ↔ ∃ j : ℕ, p ^ j • (Λ.mkQ a - t) = 0 := by
  unfold toTame; exact (Tame.existsUnique Λ p a).choose_eq_iff

theorem toTame_eq (h : Λ.mkQ a ∈ tame Λ p) : toTame Λ p a = ⟨_, h⟩ := toTame_eq_iff.2 ⟨0, by simp⟩

theorem toTame_eq_zero : toTame Λ p a = 0 ↔ ∃ j : ℕ, p ^ j • a ∈ Λ := toTame_eq_iff.trans <| exists_congr fun _ => by
  rw [AddSubgroup.coe_zero, sub_zero, ← map_nsmul]; exact Submodule.Quotient.mk_eq_zero _

theorem toTame_of_mem (h : a ∈ Λ) : toTame Λ p a = 0 := toTame_eq_zero.2 ⟨0, by simpa⟩

theorem toTame_surjective : Function.Surjective (toTame Λ p) := fun ⟨t, h⟩ => by
  obtain ⟨a, rfl⟩ := Λ.mkQ_surjective t; exact ⟨a, toTame_eq h⟩

namespace Tame

omit [Module ℚ V] hp [Λ.IsLattice ℚ] in
theorem mem_iff : Λ.mkQ a ∈ tame Λ p ↔ ∃ k : ℕ, k.Coprime p ∧ k • a ∈ Λ := exists_congr fun _ => and_congr_right' <| by
  rw [← map_nsmul]; exact Submodule.Quotient.mk_eq_zero _

theorem pow_injective (j : ℕ) : Function.Injective fun t : tame Λ p => p ^ j • t :=
  (injective_iff_map_eq_zero (nsmulAddMonoidHom (α := tame Λ p) (p ^ j))).2 fun t h => Subtype.ext (eq_zero_of_pow t.2 (congrArg Subtype.val h))

theorem nsmul_div {k : ℕ} (z : 0 < k) (a : V) : k • (k : ℚ)⁻¹ • a = a := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by positivity)]

theorem divisible {k : ℕ} (z : 0 < k) (t : tame Λ p) : ∃ s, k • s = t := by
  obtain ⟨a, rfl⟩ := toTame_surjective t
  exact ⟨toTame Λ p ((k : ℚ)⁻¹ • a), by rw [← map_nsmul, nsmul_div z]⟩

theorem pos_of_coprime {k : ℕ} (c : k.Coprime p) : 0 < k := Nat.pos_of_ne_zero fun e => hp.1.ne_one (by simpa [e] using c)

theorem exists_order (t : tame Λ p) : ∃ k : ℕ, k.Coprime p ∧ k • t = 0 := t.2.imp fun _ h => ⟨h.1, Subtype.ext h.2⟩

theorem exists_div {k : ℕ} (z : 0 < k) {t : tame Λ p} (h : k • t = 0) : ∃ a ∈ Λ, toTame Λ p ((k : ℚ)⁻¹ • a) = t := by
  obtain ⟨t, m⟩ := t
  obtain ⟨a, rfl⟩ := Λ.mkQ_surjective t
  exact ⟨k • a, (Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val h), by rw [smul_comm, nsmul_div z, toTame_eq]⟩

theorem div_eq_zero {k : ℕ} (c : k.Coprime p) (h : a ∈ Λ) : toTame Λ p ((k : ℚ)⁻¹ • a) = 0 ↔ (k : ℚ)⁻¹ • a ∈ Λ := by
  rw [toTame_eq (mem_iff.2 ⟨k, c, by rwa [nsmul_div (pos_of_coprime c)]⟩), Subtype.ext_iff]; exact Submodule.Quotient.mk_eq_zero _

theorem card_ker {k : ℕ} (c : k.Coprime p) : Nat.card (nsmulAddMonoidHom (α := tame Λ p) k).ker = k ^ finrank ℚ V := by
  have z := pos_of_coprime c
  let f : Λ →+ tame Λ p := .mk' (fun a => toTame Λ p ((k : ℚ)⁻¹ • a.1)) (by simp)
  have r : f.range = (nsmulAddMonoidHom k).ker := le_antisymm
    (by rintro _ ⟨a, rfl⟩; show k • toTame _ _ _ = 0; rw [← map_nsmul, nsmul_div z, toTame_of_mem a.2])
    fun t h => let ⟨a, m, e⟩ := exists_div z h; ⟨⟨a, m⟩, e⟩
  have e : f.ker = (nsmulAddMonoidHom k).range := AddSubgroup.ext fun a => (div_eq_zero c a.2).trans
    ⟨fun h => ⟨⟨_, h⟩, Subtype.ext (nsmul_div z _)⟩, by rintro ⟨b, rfl⟩; show _ • k • b.1 ∈ Λ; rw [smul_comm, nsmul_div z]; exact b.2⟩
  rw [← r, ← AddSubgroup.index_ker, e, AddSubgroup.index_range_nsmul]
  exact congr(k ^ Cardinal.toNat $(Submodule.IsLattice.rank' ℚ Λ))

variable (Λ p) in
theorem eq_zero_of_smul (h : ∀ q : ℚ, toTame Λ p (q • a) = 0) : a = 0 := by
  obtain ⟨k, z, m⟩ := exists_nsmul_mem Λ a
  have : (⟨_, m⟩ : Λ) = 0 := (forall_dual_apply_eq_zero_iff ℤ _).1 fun f => by
    have c : ((f ⟨_, m⟩).natAbs * p + 1).Coprime p := by simp
    have d := (div_eq_zero c m).1 (by rw [smul_comm, map_nsmul, h, nsmul_zero])
    refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := ((f ⟨_, m⟩).natAbs * p + 1 : ℕ)) ⟨f ⟨_, d⟩, ?_⟩ ?_
    · rw [← nsmul_eq_mul, ← map_nsmul]; exact congrArg f (Subtype.ext (nsmul_div (Nat.succ_pos _) _).symm)
    · rw [Int.natAbs_natCast]; exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_right _ hp.1.pos)
  simpa [← Nat.cast_smul_eq_nsmul ℚ, z.ne'] using congrArg Subtype.val this

variable (Λ' p) in
theorem map_ext {u w : V →ₗ[ℚ] W} (h : ∀ a, toTame Λ' p (u a) = toTame Λ' p (w a)) : u = w :=
  LinearMap.ext fun a => sub_eq_zero.1 (eq_zero_of_smul Λ' p fun q => by rw [smul_sub, ← map_smul, ← map_smul, map_sub, h, sub_self])

theorem exists_lift (f : V →+ tame Λ' p) (h : ∀ a ∈ Λ, f a = 0) : ∃ g : tame Λ p →+ tame Λ' p, ∀ a, g (toTame Λ p a) = f a :=
  ⟨(toTame Λ p).liftOfSurjective toTame_surjective ⟨f, fun a m => let ⟨j, m⟩ := toTame_eq_zero.1 m; pow_injective j (by simpa using h _ m)⟩,
    fun _ => AddMonoidHom.liftOfRightInverse_comp_apply ..⟩

theorem hom_ext {f g : V →+ tame Λ' p} (h : ∀ a, Λ.mkQ a ∈ tame Λ p → f a = g a) : f = g := AddMonoidHom.ext fun a => by
  obtain ⟨j, e⟩ := (toTame_eq_iff (Λ := Λ) (p := p) (a := a)).1 rfl
  rw [nsmul_sub, sub_eq_zero, ← map_nsmul] at e
  exact pow_injective j (((f.map_nsmul ..).symm.trans (h (p ^ j • a) (e ▸ nsmul_mem (toTame Λ p a).2 _))).trans (g.map_nsmul ..))

end Tame
end SteinbergForms.Abelian
