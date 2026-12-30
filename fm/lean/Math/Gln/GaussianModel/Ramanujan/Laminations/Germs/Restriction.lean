import Gln.GaussianModel.Ramanujan.Laminations.Germs.Vanishing
import Gln.GaussianModel.Ramanujan.Laminations.Germs.AssociatedPoints

noncomputable section

namespace RamanujanBound.Variety.Covering

open TensorProduct

variable {k : Type} [CommRing k] {X : Variety k} [IsNoetherianRing X.A] {Γ : Type} [Group Γ] {C : X.Covering Γ} {T : C.Piece} {J : Ideal X.A}
  [X.Homog J] {M : X.Mod} {g : X.G} {φ : C.Germs M}

theorem Piece.Around.exists_ideal {y γ} (h : T.Around y γ) (n : ℕ) :
    ∃ J, X.Homog J ∧ X.zeros J ⊆ T.base ∧ C.I ^ n ≤ J ∧ ∃ t : X.Form, t.val ∉ y.ideal ∧ ∀ a ∈ J, t.val * a ∈ C.I ^ n := by
  obtain ⟨J, hJ, l, ass, t⟩ := y.exists_primary_part (C.I ^ n)
  refine ⟨J, hJ, fun z hz => ?_, l, t⟩
  obtain ⟨x, a, le⟩ := (X.O.quot J).exists_associatedPoint_le (x := z) (supp_quot_ring.ge hz)
  exact ⟨_, T.spec (h x (x.isPrime.le_of_pow_le (l.trans (supp_quot_ring.le (associatedPoints_subset_supp a)))) (ass x a) _ (inv_mul_cancel_right ..)) le⟩

theorem exists_local_fraction (z : X.zeros J ⊆ C.Z) (hφ : φ ∈ C.formal M g) (y γ) : ∃ s : X.Form, s.val ∉ y.ideal ∧ ∃ m ∈ M.deg (g + s.deg),
    ∀ x ∈ C.Z, x ≤ y → ∀ δ, δ * C.move x y = γ → ∀ n, (s.val • φ - C.toGerms m) x n δ ∈ (J • ⊤ : Submodule X.A _) := by
  obtain ⟨n₀, o⟩ := exists_order (M := M) z
  obtain ⟨s, hs, m, hm, e⟩ := hφ y n₀ γ
  refine ⟨s, hs, m, hm, fun x z l δ d n => ?_⟩
  obtain ⟨t, ht, v, -, f⟩ := sub_mem (smul_mem_formal (l := g + s.deg) s.mem hφ) (toGerms_mem hm) x (n₀ + n) δ
  obtain ⟨u, hu, h⟩ := o n₀ le_rfl x v (by
    rw [← C.toGerms_apply v x n₀ δ, ← (f.mono le_self_add).apply]
    simp only [Pi.smul_apply t.val, Pi.sub_apply, e x z l n₀ le_rfl δ d, sub_self, smul_zero, zero_mem])
  refine (Point.germ_cancel_mem ht).1 (Set.mem_of_eq_of_mem (f.mono le_add_self).apply ?_)
  exact Point.one_tmul_mem.2 ⟨u, hu, Submodule.smul_mono_left le_sup_right h⟩

theorem Piece.mul_move {x y δ γ} (p : (x, δ) ∈ T.pts) (q : (y, γ) ∈ T.pts) (l : x ≤ y) : δ * C.move x y = γ := T.unique (T.spec p l) q

variable (T J) in
def Piece.res {M : Type} [AddCommGroup M] [Module X.A M] (φ : C.Germs M) : X.H 0 (M ⧸ (J • ⊤ : Submodule X.A M)) :=
  Classical.epsilon fun c => ∀ (a : X.A) (m : M), a • c = X.toH _ (Submodule.Quotient.mk m) ↔ a • φ - C.toGerms m ∈ C.vanish M T J

variable (flat : X.FlatOn C.Z M) (base : X.zeros J ⊆ T.base) (hφ : φ ∈ C.formal M g)
include flat base hφ

theorem mem_vanish_of_associatedPoints (h : ∀ x ∈ X.ass (X.A ⧸ J), ∀ δ, (x, δ) ∈ T.pts → ∀ n, φ x n δ ∈ (J • ⊤ : Submodule X.A _)) : φ ∈ C.vanish M T J := by
  refine mem_vanish.2 fun y γ p n => ?_
  obtain ⟨n₀, o⟩ := exists_order (M := M) (base.trans T.base_subset)
  obtain ⟨s, hs, m, hm, e⟩ := hφ y (n₀ + n) γ
  obtain ⟨a, ha, i⟩ := (flat.mono (Set.singleton_subset_iff.2 (T.mem_Z p))).exists_smul_mem_of_associatedPoints (J := J) (m := m) fun x a l => by
    obtain ⟨δ, q⟩ := base (supp_quot_ring.le (associatedPoints_subset_supp a))
    obtain ⟨u, hu⟩ := o n₀ le_rfl x m
      (Set.mem_of_eq_of_mem (e x (T.mem_Z q) l n₀ le_self_add δ (T.mul_move q p l)).symm (Submodule.smul_mem _ s.val (h x a δ q n₀)))
    exact ⟨_, hu⟩
  obtain ⟨u, hu, i⟩ := M.exists_form_smul_mem hm ha i
  refine (Point.germ_cancel_mem hs).1 (Set.mem_of_eq_of_mem (e.mono le_add_self).apply ?_)
  exact Point.one_tmul_mem.2 ⟨u, hu, Submodule.smul_mono_left le_sup_right i⟩

theorem exists_numerator_at (y : X.Point) : ∃ s : X.Form, s.val ∉ y.ideal ∧ ∃ m ∈ M.deg (g + s.deg), s.val • φ - C.toGerms m ∈ C.vanish M T J := by
  by_cases z : y ∈ X.zeros J
  swap
  · exact (exists_form z).imp fun s h => ⟨h.2, 0, zero_mem _, by simpa using smul_mem_vanish h.1 φ⟩
  obtain ⟨γ, p⟩ := base z
  obtain ⟨s, hs, m, hm, e⟩ := exists_local_fraction (base.trans T.base_subset) hφ y γ
  obtain ⟨J', _, l, ass, t, ht, k⟩ := y.exists_primary_part J
  have v := mem_vanish_of_associatedPoints flat ((zeros_anti l).trans base) (sub_mem (smul_mem_formal (l := g + s.deg) s.mem hφ) (toGerms_mem hm))
    fun x a δ q n => Submodule.smul_mono_left l (e x (T.mem_Z q) (ass x a) δ (T.mul_move q p (ass x a)) n)
  refine ⟨t * s, y.isPrime.mul_notMem ht hs, t.val • m, M.smul_mem' t.mem hm (by simp; abel), ?_⟩
  rw [Form.val_mul, mul_smul, map_smul, ← smul_sub t.val (s.val • φ)]
  refine mem_vanish.2 fun x δ q n => Submodule.smul_le (P := (J • ⊤ : Submodule X.A _).comap (LinearMap.lsmul X.A _ t.val)) |>.2
    (fun a h w _ => ?_) (mem_vanish.1 v x δ q n)
  rw [Submodule.mem_comap, LinearMap.lsmul_apply, ← mul_smul]
  exact Submodule.smul_mem_smul (k a h) trivial

theorem exists_res : ∃ c ∈ ((M.modIdeal J).H 0).deg g,
    ∀ (a : X.A) (m : M), a • c = X.toH _ (Submodule.Quotient.mk m) ↔ a • φ - C.toGerms m ∈ C.vanish M T J := by
  choose s hs v hv e using exists_numerator_at flat base hφ
  have key x (a : X.A) m : (s x).val • (a • φ - C.toGerms m) ∈ C.vanish M T J ↔
      a • Submodule.Quotient.mk (v x) - (s x).val • Submodule.Quotient.mk m ∈ X.torsion (M ⧸ (J • ⊤ : Submodule X.A M)) := by
    refine Iff.trans ?_ (toGerms_mem_vanish_iff (m := a • v x - (s x).val • m) base)
    rw [← Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ a (e x)), map_sub, map_smul, map_smul]
    exact iff_of_eq (congrArg _ (by module))
  obtain ⟨c, hc, f⟩ := (M.modIdeal J).exists_glue_forms (s := s) (g := g) (m := fun x => Submodule.Quotient.mk (v x)) (fun x => ⟨x, hs x⟩)
    (fun x => ⟨_, hv x, rfl⟩) fun x y => (key y _ _).1 (Submodule.smul_mem _ _ (e x))
  have eq x (a : X.A) m : (s x).val • (a • φ - C.toGerms m) ∈ C.vanish M T J ↔ (s x).val • a • c = (s x).val • X.toH _ (Submodule.Quotient.mk m) := by
    rw [key, ← toH_eq_zero, map_sub, map_smul, map_smul, sub_eq_zero, smul_comm, f]
  exact ⟨c, hc, fun a m => ⟨fun h => mem_vanish_of_forms fun x _ => ⟨_, hs x, (eq x a m).2 (by rw [h])⟩,
    fun h => H_eq_of_forms fun x => ⟨_, hs x, (eq x a m).1 (Submodule.smul_mem _ _ h)⟩⟩⟩

theorem smul_res_eq_iff {a : X.A} {m : M} : a • T.res J φ = X.toH _ (Submodule.Quotient.mk m) ↔ a • φ - C.toGerms m ∈ C.vanish M T J :=
  Classical.epsilon_spec ((exists_res flat base hφ).imp fun _ => And.right) a m

theorem res_mem : T.res J φ ∈ ((M.modIdeal J).H 0).deg g := by
  obtain ⟨c, hc, e⟩ := exists_res flat base hφ
  convert hc
  exact H_eq_of_forms fun x => (exists_numerator_at flat base hφ x).imp fun s ⟨h, m, _, v⟩ =>
    ⟨h, ((smul_res_eq_iff flat base hφ).2 v).trans ((e ..).2 v).symm⟩

theorem numerator_proj {a : X.A} {h : X.G} {m : M} (ha : a ∈ X.deg h) (v : a • φ - C.toGerms m ∈ C.vanish M T J) :
    a • φ - C.toGerms (M.proj (h + g) m) ∈ C.vanish M T J := by
  rw [← smul_res_eq_iff flat base hφ] at v ⊢
  rw [← Mod.proj_of_mem _ (((M.modIdeal J).H 0).smul_mem ha (res_mem flat base hφ)), v]
  exact Mod.proj_hom (CategoryTheory.CategoryStruct.comp (M.toQuot (J • ⊤)) (M.modIdeal J).toH) _ m

theorem exists_numerator {s : X.Form} (hs : s.val ∈ X.irr.radical) :
    ∃ n : ℕ, ∃ m ∈ M.deg (g + n • s.deg), s.val ^ n • φ - C.toGerms m ∈ C.vanish M T J := by
  obtain ⟨n, _, ⟨m, hm, rfl⟩, e⟩ := Mod.exists_mem_deg_toH_eq_pow_smul (M := M.modIdeal J) hs (res_mem flat base hφ)
  exact ⟨n, m, hm, (smul_res_eq_iff flat base hφ).1 e.symm⟩

end RamanujanBound.Variety.Covering
