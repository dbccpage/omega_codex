import Gln.Results.AllFields.WeightFiltration.Defs

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits Abelian Function EtaleCohomologyTheory

namespace MainClauses.ArithmeticGeometry.Mixed

namespace Lift

variable {G : Type} {ℓ : ℕ} [Fact ℓ.Prime]

theorem mem_lim {T : Tower G ℓ} {x : ∀ n, T.M n} : x ∈ T.lim ↔ ∀ n m (h : m ≤ n), T.red h (x n) = x m := by
  simp only [Tower.lim, Submodule.mem_iInf]
  rfl

theorem finite (T : Tower G ℓ) [Finite (T.M 1)]
    (smul : ∀ n (c c' : ℤ_[ℓ]) (x : T.M n), PadicInt.toZModPow n c = PadicInt.toZModPow n c' → c • x = c' • x)
    (ker : ∀ x : T.lim, x.1 1 = 0 → ∃ y : T.lim, x = (ℓ : ℤ_[ℓ]) ^ 1 • y) : Module.Finite ℤ_[ℓ] T.lim := by
  have := Fintype.ofFinite (T.M 1)
  let ev (n) : T.lim →ₗ[ℤ_[ℓ]] T.M n := LinearMap.proj n ∘ₗ T.lim.subtype
  let g : T.M 1 → T.lim := invFun (ev 1)
  have approx (x : T.lim) (n : ℕ) : ∃ s ∈ Submodule.span ℤ_[ℓ] (Set.range g), ∃ y, x = s + (ℓ : ℤ_[ℓ]) ^ n • y := by
    induction n with
    | zero => exact ⟨0, zero_mem _, x, by rw [pow_zero, one_smul, zero_add]⟩
    | succ n ih =>
      obtain ⟨s, hs, y, rfl⟩ := ih
      obtain ⟨z, hz⟩ := ker (y - g (ev 1 y)) ((map_sub (ev 1) _ _).trans (sub_eq_zero.2 (invFun_eq ⟨y, rfl⟩).symm))
      refine ⟨s + (ℓ : ℤ_[ℓ]) ^ n • g (ev 1 y), add_mem hs (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)), z, ?_⟩
      rw [pow_add, mul_smul, ← hz, add_assoc, ← smul_add, add_sub_cancel]
  refine ⟨Submodule.fg_def.2 ⟨Set.range g, Set.finite_range g, eq_top_iff.2 fun x _ => ?_⟩⟩
  obtain ⟨s, hs, compat⟩ := exists_compatible_of_finite_inverse_system (H := fun n => T.M 1 → ZMod (ℓ ^ n)) (fun h c j => ZMod.castHom (pow_dvd_pow ℓ h) _ (c j))
    (fun n c => funext fun j => by rw [ZMod.castHom_self, RingHom.id_apply])
    (fun h h' c => funext fun j => RingHom.congr_fun (ZMod.castHom_comp (pow_dvd_pow ℓ h') (pow_dvd_pow ℓ h)) (c j))
    (fun n c => ∃ c' : T.M 1 → ℤ_[ℓ], (∀ j, PadicInt.toZModPow n (c' j) = c j) ∧ ev n (∑ j, c' j • g j) = ev n x)
    (fun n => have : NeZero (ℓ ^ n) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩; inferInstance)
    (fun n => by
      obtain ⟨s, hs, y, rfl⟩ := approx x n
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hs
      refine ⟨_, c, fun _ => rfl, ?_⟩
      rw [map_add, map_smul, smul n _ 0 _ (by rw [map_pow, map_natCast, map_zero, ← Nat.cast_pow, ZMod.natCast_self]), zero_smul, add_zero])
    (fun {n m} h c ⟨c', a, b⟩ => ⟨c', fun j => (RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow m n h) (c' j)).symm.trans
      (congrArg (ZMod.castHom (pow_dvd_pow ℓ h) _) (a j)),
      (mem_lim.1 (∑ j, c' j • g j).2 n m h).symm.trans ((congrArg (T.red h) b).trans (mem_lim.1 x.2 n m h))⟩)
  choose z hz using fun j => exists_padicInt_of_compatible_zmod (fun n => s n j) fun n m h => congrFun (compat n m h) j
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨z, Subtype.ext (funext fun n => ?_)⟩
  obtain ⟨c, a, b⟩ := hs n
  refine Eq.trans (show ev n _ = _ from ?_) b
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul, smul n _ (c j) _ ((hz j n).trans (a j).symm)]

variable {C : Type 1} [Category.{1} C] [Abelian C] [Linear ℤ_[ℓ] C] [HasExt.{0} C] (Φ : ModuleCat.{0} ℤ_[ℓ] ⥤ C) (A : C) (i : ℕ)

def map {M N : ModuleCat.{0} ℤ_[ℓ]} (a : M ⟶ N) : Ext.{0} A (Φ.obj M) i →ₗ[ℤ_[ℓ]] Ext.{0} A (Φ.obj N) i :=
  (Ext.mk₀ (Φ.map a)).postcompOfLinear ℤ_[ℓ] _ (add_zero i)

abbrev tower (act : G → ∀ n, Ext.{0} A (Φ.obj (Zn ℓ n)) i →ₗ[ℤ_[ℓ]] Ext.{0} A (Φ.obj (Zn ℓ n)) i) : Tower G ℓ :=
  ⟨fun n => .of ℤ_[ℓ] (Ext.{0} A (Φ.obj (Zn ℓ n)) i), fun h => map Φ A i (Zn.r h), act⟩

variable {Φ A i}

theorem map_apply {M N : ModuleCat.{0} ℤ_[ℓ]} (a : M ⟶ N) (x) : map Φ A i a x = x.comp (Ext.mk₀ (Φ.map a)) (add_zero i) := rfl

theorem map_map {M N P : ModuleCat.{0} ℤ_[ℓ]} (a : M ⟶ N) (b : N ⟶ P) (x) : map Φ A i b (map Φ A i a x) = map Φ A i (a ≫ b) x := by
  rw [map_apply, map_apply, map_apply, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Φ.map_comp]

theorem red_id (n x) : map Φ A i (Zn.r (le_refl n)) x = x := by
  rw [zn_r_refl, map_apply, Φ.map_id, Ext.comp_mk₀_id]

theorem red_red {n m k} (h : m ≤ n) (h' : k ≤ m) (x) : map Φ A i (Zn.r h') (map Φ A i (Zn.r h) x) = map Φ A i (Zn.r (h'.trans h)) x := by
  rw [map_map, zn_r_comp]

variable [Φ.Linear ℤ_[ℓ]]

theorem map_smul_id {M : ModuleCat.{0} ℤ_[ℓ]} (c : ℤ_[ℓ]) (x) : map Φ A i (c • 𝟙 M) x = c • x := by
  rw [map_apply, Φ.map_smul, Φ.map_id, Ext.mk₀_smul, Ext.comp_smul, Ext.comp_mk₀_id]

theorem smul (n) (c c' : ℤ_[ℓ]) (x : Ext.{0} A (Φ.obj (Zn ℓ n)) i) (h : PadicInt.toZModPow n c = PadicInt.toZModPow n c') : c • x = c' • x := by
  rw [← map_smul_id, smul_id_zn_eq_of_toZModPow_eq n c c' h, map_smul_id]

variable [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]

theorem ker (fin : ∀ n, Finite (Ext.{0} A (Φ.obj (Zn ℓ n)) i)) (act) (n) (x : (tower (G := G) Φ A i act).lim) (hx : x.1 n = 0) :
    ∃ y, x = (ℓ : ℤ_[ℓ]) ^ n • y := by
  obtain ⟨s, hs, compat⟩ := exists_compatible_of_finite_inverse_system (H := fun a => Ext.{0} A (Φ.obj (Zn ℓ a)) i) (fun h => map Φ A i (Zn.r h)) red_id red_red
    (fun a y => map Φ A i (zmodMulPowMap a n) y = x.1 (a + n)) (fun _ => inferInstance)
    (fun a => Ext.covariant_sequence_exact₂ A ((zmodPowShortComplex_exact a n).map_of_exact Φ) (x.1 (a + n))
      ((mem_lim.1 x.2 _ _ (Nat.le_add_left n a)).trans hx))
    (fun h y hy => by
      rw [map_map, reduction_comp_zmodMulPowMap, ← map_map, hy]
      exact mem_lim.1 x.2 _ _ _)
  refine ⟨⟨s, mem_lim.2 compat⟩, Subtype.ext (funext fun a => (mem_lim.1 x.2 _ _ (Nat.le_add_right a n)).symm.trans ?_)⟩
  refine (congrArg (map Φ A i (Zn.r (Nat.le_add_right a n))) (hs a).symm).trans ?_
  rw [map_map, ι_r', map_smul_id]
  rfl

theorem lifts (fin : ∀ n i, Finite (Ext.{0} A (Φ.obj (Zn ℓ n)) i)) (act) : (tower (G := G) Φ A i act).Lifts := by
  have := finite (tower (G := G) Φ A (i + 1) 0) smul (ker (fun _ => fin _ _) _ 1)
  obtain ⟨K, hK⟩ := exists_bounded_pow_torsion (l := ℓ) (tower (G := G) Φ A (i + 1) 0).lim
  refine ⟨K, fun n (y : Ext.{0} A (Φ.obj (Zn ℓ n)) i) => ?_⟩
  have S (a) : (ShortComplex.mk (Φ.map (zmodMulPowMap a n)) (Φ.map (Zn.r (Nat.le_add_left n a)))
    (by rw [← Φ.map_comp, zmodMulPowMap_comp_reduction, Φ.map_zero])).ShortExact := (zmodPowShortComplex_exact a n).map_of_exact Φ
  have tors := hK n ⟨fun a => y.comp (S a).extClass rfl, mem_lim.2 fun a a' h => ext_comp_extClass_naturality (S a) (S a') (Φ.map (Zn.r h))
    (Φ.map (Zn.r (Nat.add_le_add_right h n))) _ (by rw [← Φ.map_comp, reduction_comp_zmodMulPowMap, Φ.map_comp])
    (by rw [← Φ.map_comp, zn_r_comp, Category.comp_id]) rfl y⟩ (Subtype.ext (funext fun a =>
      (Ext.smul_comp y (S a).extClass rfl _).symm.trans (by
        rw [smul n _ 0 y (by rw [map_pow, map_natCast, map_zero, ← Nat.cast_pow, ZMod.natCast_self]), zero_smul]
        exact Ext.zero_comp _ _ _ _ _)))
  obtain ⟨s, hs, compat⟩ := exists_compatible_of_finite_inverse_system (H := fun a => Ext.{0} A (Φ.obj (Zn ℓ (a + n))) i)
    (fun h => map Φ A i (Zn.r (Nat.add_le_add_right h n))) (fun _ => red_id _) (fun _ _ => red_red _ _)
    (fun a x => map Φ A i (Zn.r (Nat.le_add_left n a)) x = (ℓ : ℤ_[ℓ]) ^ K • y) (fun _ => inferInstance)
    (fun a => Ext.covariant_sequence_exact₃ A (S a) _ rfl
      ((Ext.smul_comp y (S a).extClass rfl _).trans (congrFun (congrArg Subtype.val tors) a)))
    (fun h x hx => (red_red _ _ x).trans hx)
  refine ⟨⟨fun a => map Φ A i (Zn.r (Nat.le_add_right a n)) (s a), mem_lim.2 fun a a' h => (red_red _ _ _).trans ?_⟩, hs n⟩
  exact (red_red _ _ _).symm.trans (congrArg _ (compat a a' h))

end Lift

theorem lift : St_Lift := fun G _ _ _ _ _ _ _ Φ _ _ _ _ A fin i act =>
  ⟨Lift.lifts fin act, Lift.finite (Lift.tower (G := G) Φ A i act) Lift.smul (Lift.ker (fun _ => fin _ _) _ 1), Lift.ker (fun _ => fin _ _) act⟩

end MainClauses.ArithmeticGeometry.Mixed
