import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Excess.Contractions

noncomputable section
namespace RamanujanBound.Excess
open Function ExteriorAlgebra RingTheory.Sequence Pointwise
variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {n c : ℕ}

structure IsCliff (D E : Fin c → N →ₗ[R] N) : Prop where
  comm (i j x) : D i (D j x) = -D j (D i x)
  dd (i x) : D i (D i x) = 0
  ee (i x) : E i (E i x) = 0
  self (i x) : D i (E i x) = x - E i (D i x)
  ne {i j} (x) : i ≠ j → D i (E j x) = -E j (D i x)

namespace IsCliff
variable {D E : Fin c → N →ₗ[R] N} (h : IsCliff D E)
include h

theorem lift {u : N} {t : R} (e : ∀ j, ∃ v, t • v = D j u) (s : Finset (Fin c)) : ∃ v, ∀ j ∈ s, D j (u - t • v) = 0 := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨w, hw⟩ := e i
    have : u - t • (v + E i (w - D i v)) = D i (E i (u - t • v)) := by rw [h.self]; simp [← hw]; module
    refine ⟨v + E i (w - D i v), Finset.forall_mem_insert .. |>.2 ⟨by rw [this, h.dd], fun j hj => ?_⟩⟩
    rw [this, h.comm, h.ne _ (ne_of_mem_of_not_mem hj hi), hv j hj]
    simp

theorem cycles {t : Fin c → R} (r : IsWeaklyRegular N (.ofFn t)) {z : N} (hz : ∑ j, t j • D j z = 0) :
    ∃ w u, z = ∑ j, t j • D j w + u ∧ ∀ j, D j u = 0 := by
  induction c generalizing N with
  | zero => simp
  | succ c ih =>
    rw [List.ofFn_succ, isWeaklyRegular_cons_iff] at r
    let π := (t 0 • ⊤ : Submodule R N).mkQ
    have zero {x} : π x = 0 ↔ ∃ v, t 0 • v = x := by simp [π, Submodule.mem_smul_pointwise_iff_exists]
    have nat (f : N →ₗ[R] N) (x) : QuotSMulTop.map (t 0) f (π x) = π (f x) := rfl
    have sur : Surjective π := Submodule.mkQ_surjective _
    let d := ∑ j : Fin c, t j.succ • D j.succ
    have sum (x) : ∑ j, t j • D j x = t 0 • D 0 x + d x := by simp [d, Fin.sum_univ_succ]
    have dπ (x) : ∑ j : Fin c, t j.succ • QuotSMulTop.map (t 0) (D j.succ) (π x) = π (d x) := by simp [d, nat]
    have dD (x) : d (D 0 x) = -D 0 (d x) := by simp [d, fun j : Fin c => h.comm j.succ 0]
    have dE (x) : d (E 0 x) = -E 0 (d x) := by simp [d, h.ne]
    clear_value d π
    obtain ⟨w, u, e, hu⟩ := ih (D := fun j => QuotSMulTop.map (t 0) (D j.succ)) (E := fun j => QuotSMulTop.map (t 0) (E j.succ))
      ⟨fun i j => sur.forall.2 fun x => by simp only [nat, h.comm i.succ j.succ, map_neg], fun i => sur.forall.2 (by simp [nat, h.dd]),
        fun i => sur.forall.2 (by simp [nat, h.ee]), fun i => sur.forall.2 (by simp [nat, h.self]),
        sur.forall.2 (by simp +contextual [nat, h.ne])⟩ r.2 (z := π z)
      (by rw [dπ, zero]; exact ⟨-D 0 z, by rw [smul_neg, neg_eq_iff_add_eq_zero, ← sum, hz]⟩)
    obtain ⟨w, rfl⟩ := sur w
    obtain ⟨u, rfl⟩ := sur u
    obtain ⟨v', hv⟩ := IsCliff.lift (D := fun j : Fin c => D j.succ) (E := fun j => E j.succ)
      ⟨fun _ _ => h.comm _ _, fun _ => h.dd _, fun _ => h.ee _, fun _ => h.self _, fun x n => h.ne x (by simpa)⟩
      (fun j => zero.1 ((nat ..).symm.trans (hu j))) .univ
    obtain ⟨v, e⟩ := zero.1 (show π (z - (d w + (u - t 0 • v'))) = 0 by
      rw [map_sub, map_add, map_sub, zero.2 ⟨v', rfl⟩, sub_zero, e, dπ, sub_self])
    generalize u - t 0 • v' = u at e hv
    have vac : ∀ j, D j (D 0 (E 0 u)) = 0 := Fin.cases (h.dd ..) fun j => by rw [h.comm, h.ne _ j.succ_ne_zero, hv j (by simp)]; simp
    refine ⟨D 0 (E 0 w) + E 0 v, _, ?_, vac⟩
    have dd (x) : ∑ j, t j • D j (∑ j, t j • D j x) = 0 := by
      simp only [map_sum, map_smul, Finset.smul_sum, ← Finset.sum_product']
      refine Finset.sum_ninvolution Prod.swap (fun a => ?_) (fun a n e => n ?_) (by simp) (by simp)
      · simp only [Prod.fst_swap, Prod.snd_swap, h.comm a.1 a.2]; module
      · simp [show a.2 = a.1 from congr($(e).1), h.dd]
    set b := ∑ j, t j • D j (D 0 (E 0 w) + E 0 v) with hb
    have y : z - (b + D 0 (E 0 u)) = E 0 (D 0 z + d v) := by
      have := congr(D 0 (E 0 $e))
      rw [hb, sum]
      simp only [map_add, map_sub, map_smul, h.dd, dD, dE, map_neg, map_zero] at this ⊢
      linear_combination (norm := module) -this - h.self 0 z
    have cyc : ∑ j, t j • D j (E 0 (D 0 z + d v)) = 0 := by
      simp only [← y, map_sub, map_add _ b, vac, add_zero, smul_sub, Finset.sum_sub_distrib, hz]
      rw [hb, dd, sub_self]
    generalize D 0 z + d v = x at y cyc
    rw [← sub_eq_zero, y]
    refine r.1.right_eq_zero_of_smul ?_
    simpa [sum, dE, h.ee, h.self] using congr(E 0 $cyc)

end IsCliff

section
variable {t : Fin c → R} (r : IsWeaklyRegular R (.ofFn t))
include r

theorem cycles_of_split [Module.Free R M] (p : M →ₗ[R] Fin c → R) (q : (Fin c → R) →ₗ[R] M) (e : ∀ a, p (q a) = a) {z}
    (hz : ct (Fintype.linearCombination R t ∘ₗ p) z = 0) :
    ∃ w u, z = ct (Fintype.linearCombination R t ∘ₗ p) w + ExteriorAlgebra.map (.id - q ∘ₗ p) u := by
  let φ (j) : M →ₗ[R] R := .proj j ∘ₗ p
  have sum (x) : ct (Fintype.linearCombination R t ∘ₗ p) x = ∑ j, t j • ct (φ j) x := by
    rw [show Fintype.linearCombination R t ∘ₗ p = ∑ j, t j • φ j by ext; simp [φ, Fintype.linearCombination_apply, mul_comm]]
    simp
  have : Module.Free R (ExteriorAlgebra R M) := by
    let _ : LinearOrder (Module.Free.ChooseBasisIndex R M) := IsWellOrder.linearOrder WellOrderingRel
    exact .of_basis (Module.Free.chooseBasis R M).ExteriorAlgebra
  obtain ⟨w, u, rfl, hu⟩ := IsCliff.cycles (D := fun j => ct (φ j)) (E := fun j => .mulLeft R (ι R (q (Pi.single j 1))))
    ⟨fun _ _ => contraction_anticomm₂ _ _, by simp, by simp [← mul_assoc], by simp [φ, e], by simp +contextual [φ, e]⟩
    (((TensorProduct.rid R _).isWeaklyRegular_congr _).1 r.isWeaklyRegular_lTensor) ((sum z).symm.trans hz)
  have fix (s : Finset (Fin c)) : ExteriorAlgebra.map (.id + ∑ j ∈ s, (φ j).smulRight (-q (Pi.single j 1))) u = u := by
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi, add_comm (LinearMap.smulRight ..), ← add_assoc, map_add_smulRight, ih, hu]; simp
  refine ⟨w, u, ?_⟩
  rw [sum, add_right_inj]
  convert (fix .univ).symm using 3
  ext m
  simp [φ, ← map_smul, ← map_sum, ← Pi.single_smul, Finset.univ_sum_single, sub_eq_add_neg]

theorem exact_of_equiv (p : M ≃ₗ[R] Fin c → R) {z} (hz : down (Fintype.linearCombination R t ∘ₗ p.toLinearMap) n z = 0) :
    ∃ w, down (Fintype.linearCombination R t ∘ₗ p.toLinearMap) (n + 1) w = z := by
  have := Module.Free.of_equiv p.symm
  obtain ⟨w, u, e⟩ := cycles_of_split r p.toLinearMap p.symm (by simp) (z := z) congr($(hz).1)
  obtain ⟨a, ha⟩ := map_zero_apply (N := M) u
  exact ⟨pr _ w, by simpa [ha, pr_contraction] using congr(pr (n + 1) $e.symm)⟩

theorem relations (ν : (Fin c → R) →ₗ[R] N) (s : ∀ a b, Fintype.linearCombination R t a • ν b = Fintype.linearCombination R t b • ν a) {a}
    (h : Fintype.linearCombination R t a = 0) : ν a = 0 := by
  obtain ⟨w, e⟩ := exact_of_equiv r (.refl _ _) (n := 0) (z := exteriorPower.ιMulti R 1 ![a]) (by ext; simp [h])
  have : ν (ιInv (ct (Fintype.linearCombination R t) w.1)) = 0 := by
    clear e
    induction w using pow_induction with
    | of v => simp [ι_leftInverse _, Matrix.vecTail, s (v 0)]
    | zero => simp
    | add x y a b => simp [a, b]
    | smul a x h => simp [h]
  rwa [show ct (Fintype.linearCombination R t) w.1 = ι R a by simpa using congr($(e).1), ι_leftInverse] at this

theorem exists_surjective [IsLocalRing R] [Module.Projective R M] (m : ∀ j, t j ∈ IsLocalRing.maximalIdeal R) {ψ : M →ₗ[R] R}
    (e : ψ.range = .span R (.range t)) : ∃ p : M →ₗ[R] Fin c → R, Surjective p ∧ Fintype.linearCombination R t ∘ₗ p = ψ := by
  rw [← Fintype.range_linearCombination] at e
  obtain ⟨p, hp⟩ := Module.projective_lifting_property _ (ψ.codRestrict _ fun x => e.le ⟨x, rfl⟩) (Fintype.linearCombination R t).surjective_rangeRestrict
  replace hp (x) : Fintype.linearCombination R t (p x) = ψ x := congr(($hp x).1)
  refine ⟨p, LinearMap.range_eq_top.1 <| top_unique <| Submodule.le_of_le_smul_of_le_jacobson_bot (I := IsLocalRing.maximalIdeal R)
    Module.Finite.fg_top (IsLocalRing.maximalIdeal_le_jacobson _) fun a _ => ?_, LinearMap.ext hp⟩
  obtain ⟨x, hx⟩ := e.ge ⟨a, rfl⟩
  refine Submodule.mem_sup.2 ⟨p x, ⟨x, rfl⟩, a - p x, (Submodule.Quotient.mk_eq_zero _).1 ?_, by simp⟩
  have z (a b) : Fintype.linearCombination R t a • (IsLocalRing.maximalIdeal R • ⊤ : Submodule R (Fin c → R)).mkQ b = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul (show ∑ j, a j * t j ∈ _ from sum_mem fun j _ => Ideal.mul_mem_left _ _ (m j)) trivial)
  exact relations r (Submodule.mkQ _) (fun _ _ => by rw [z, z]) (by rw [map_sub, hp, hx, sub_self])

theorem exists_compl {ψ : N →ₗ[R] R} (s : ∀ a b, ψ a • b = ψ b • a) (e : ψ.range = .span R (.range t)) : ∃ U, IsCompl ψ.ker U := by
  choose v hv using fun j => e.ge (Submodule.subset_span ⟨j, rfl⟩)
  have h (a) : ψ (Fintype.linearCombination R v a) = Fintype.linearCombination R t a := by simp [Fintype.linearCombination_apply, hv]
  refine ⟨(Fintype.linearCombination R v).range, Submodule.disjoint_def.2 ?_, codisjoint_iff_le_sup.2 fun x _ => ?_⟩
  · rintro _ z ⟨a, rfl⟩
    exact relations r _ (fun _ _ => by rw [← h, ← h, s]) ((h a).symm.trans z)
  · obtain ⟨a, ha⟩ := (e.trans (Fintype.range_linearCombination R t).symm).le ⟨x, rfl⟩
    exact Submodule.mem_sup.2 ⟨_, by rw [LinearMap.mem_ker, map_sub, h, ha, sub_self], _, ⟨a, rfl⟩, sub_add_cancel ..⟩

end

theorem Univ.exists_smul_mem {T : Submonoid R} {N : Type} [AddCommGroup N] [Module (Localization T) N] {u : M →ₛₗ[algebraMap R (Localization T)] N}
    (h : Univ u) {U : Submodule R M} {m : M} (e : ∀ W : Submodule (Localization T) N, (∀ x ∈ U, u x ∈ W) → u m ∈ W) : ∃ a ∈ T, a • m ∈ U := by
  obtain ⟨w, hw⟩ := h.lift ((loc _ T).comp U.mkQ)
  have := e w.ker fun x hx => by simp [hw, (Submodule.Quotient.mk_eq_zero U).2 hx]
  simpa [hw, loc_eq_zero, ← Submodule.Quotient.mk_smul] using this

theorem Univ.mem {S N P : Type} [CommRing S] [AddCommGroup N] [Module S N] [AddCommGroup P] [Module S P] {σ : R →+* S} {u : M →ₛₗ[σ] N}
    (h : Univ u) (f : N →ₗ[S] P) {W : Submodule S P} (e : ∀ m, f (u m) ∈ W) (x) : f x ∈ W :=
  h.induction e (fun _ _ => (W.comap f).add_mem) (fun b _ => (W.comap f).smul_mem b) x

theorem exists_dual (T : Submonoid R) (ψ : M →ₗ[R] R) : ∃ φ : LocalizedModule T M →ₗ[Localization T] Localization T,
    (∀ m, φ (loc M T m) = algebraMap R _ (ψ m)) ∧ φ.range = Ideal.map (algebraMap R _) ψ.range ∧
      (LocalizedModule.map T ψ.ker.subtype).range = φ.ker := by
  obtain ⟨e, he⟩ := (univ_loc R T).exists_equiv (v := (algebraMap R (Localization T)).toSemilinearMap)
    ⟨Ideal.eq_top_iff_one _ |>.2 (Submodule.subset_span ⟨1, map_one (algebraMap R _)⟩),
      fun v => ⟨.toSpanSingleton _ _ (v 1), fun a => by simpa using (v.map_smulₛₗ a 1).symm⟩⟩
  have h (m) : (e.toLinearMap ∘ₗ LocalizedModule.map T ψ) (loc M T m) = algebraMap R _ (ψ m) := by simp [he]
  refine ⟨_, h, le_antisymm ?_ (Ideal.map_le_iff_le_comap.2 ?_), ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (univ_loc M T).mem _ (fun m => h m ▸ Ideal.mem_map_of_mem _ ⟨m, rfl⟩) x
  · rintro _ ⟨m, rfl⟩
    exact ⟨_, h m⟩
  · rw [LinearEquiv.ker_comp]
    exact (Exact.linearMap_ker_eq (g := LocalizedModule.map T ψ) (LocalizedModule.map_exact T _ _ ψ.exact_subtype_ker_map)).symm

def Reg (P : Ideal R) [P.IsPrime] (I : Ideal R) (c : ℕ) : Prop := ∃ t : Fin c → Localization.AtPrime P,
  IsWeaklyRegular (Localization.AtPrime P) (.ofFn t) ∧ (∀ j, t j ∈ IsLocalRing.maximalIdeal _) ∧ I.map (algebraMap R _) = .span (.range t)

namespace Reg
variable {P I J : Ideal R} [P.IsPrime] {ψ : M →ₗ[R] R}

theorem of_le (h : Reg P I c) (l : J ≤ I) (s : ∀ a ∈ I, ∃ b ∉ P, b * a ∈ J) : Reg P J c := by
  obtain ⟨t, r, m, e⟩ := h
  exact ⟨t, r, m, e ▸ (Ideal.map_mono l).antisymm (Ideal.map_le_iff_le_comap.2 fun a ha =>
    (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl _ _ _).2 (s a ha))⟩

theorem exists_retraction [IsNoetherianRing R] [Module.Finite R M] (h : Reg P ψ.range c) (s : ∀ a b, ψ a • b = ψ b • a) :
    ∃ a ∉ P, ∃ r : M →ₗ[R] ψ.ker, ∀ x : ψ.ker, r x = a • x := by
  obtain ⟨t, r, -, e⟩ := h
  obtain ⟨φ, hφ, ran, ker⟩ := exists_dual P.primeCompl ψ
  have : φ.smulRight .id = (φ.smulRight (LinearMap.id (R := Localization.AtPrime P) (M := LocalizedModule P.primeCompl M))).flip :=
    LinearMap.ext_on_range (univ_loc M _).span fun a => LinearMap.ext_on_range (univ_loc M _).span fun b => by
      simpa [hφ] using congr(loc M P.primeCompl $(s a b))
  obtain ⟨U, hU⟩ := exists_compl r (ψ := φ) (fun a b => congr($this a b)) (ran.trans e)
  let ρ := LinearMap.linearProjOfIsCompl U _ (LocalizedModule.map_injective P.primeCompl _ ψ.ker.subtype_injective) (ker ▸ hU)
  have := Module.finitePresentation_of_finite R M
  obtain ⟨g, a, hg⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule P.primeCompl (LocalizedModule.mkLinearMap P.primeCompl ψ.ker)
    (ρ.restrictScalars R ∘ₗ LocalizedModule.mkLinearMap _ M)
  obtain ⟨b, hb⟩ := Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule P.primeCompl (LocalizedModule.mkLinearMap P.primeCompl ψ.ker)
    (g ∘ₗ ψ.ker.subtype) (a • .id) <| LinearMap.ext fun x => (LinearMap.congr_fun hg x).trans <| by
      have : ρ (loc M _ x) = loc _ _ x := (congrArg ρ (map_loc _ ψ.ker.subtype x).symm).trans (LinearMap.linearProjOfIsCompl_apply_left ..)
      exact congr(a • $this).trans (LinearMap.map_smul_of_tower (LocalizedModule.mkLinearMap P.primeCompl ψ.ker) a x).symm
  exact ⟨_, (b * a).2, b • g, fun x => congr($hb x).trans (mul_smul b a x).symm⟩

variable [Module.Free (Localization.AtPrime P) (LocalizedModule P.primeCompl M)]

theorem cycles (h : Reg P ψ.range c) {z : ⋀[R]^n M} (hz : ct ψ z = 0) :
    ∃ a ∉ P, a • z ∈ (down ψ n).range ⊔ (exteriorPower.map n ψ.ker.subtype).range := by
  obtain ⟨t, r, m, e⟩ := h
  obtain ⟨φ, hφ, ran, ker⟩ := exists_dual P.primeCompl ψ
  obtain ⟨p, s, hp⟩ := exists_surjective r m (ran.trans e)
  obtain ⟨q, hq⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 s)
  replace hq (a) : p (q a) = a := congr($hq a)
  obtain ⟨w, u, e⟩ := cycles_of_split r p q hq (z := exteriorPowerSemilinearMap (loc M P.primeCompl) n z) (by rw [hp, coe_powerSemilinearMap, contraction_exteriorSemilinearMap _ hφ, hz, map_zero])
  obtain ⟨j, hj⟩ := Module.projective_lifting_property _ ((.id - q ∘ₗ p : _ →ₗ[_] _).codRestrict _ fun x => ker.ge (by simp [← hp, hq]))
    (LocalizedModule.map P.primeCompl ψ.ker.subtype).surjective_rangeRestrict
  replace hj : LocalizedModule.map P.primeCompl ψ.ker.subtype ∘ₗ j = .id - q ∘ₗ p := LinearMap.ext fun x => congr(($hj x).1)
  replace e := congr(pr n $e)
  rw [exteriorProj_coe, map_add, pr_contraction, exteriorProj_map, hp, ← hj, exteriorPower.map_comp] at e
  refine ((univ_loc M P.primeCompl).univ_exteriorPower n).exists_smul_mem fun W h => e ▸ add_mem ?_ ?_
  · exact ((univ_loc M _).univ_exteriorPower _).mem _ (fun x => down_powerSemilinearMap _ hφ x ▸ h _ (Submodule.mem_sup_left ⟨x, rfl⟩)) _
  · refine ((univ_loc ψ.ker _).univ_exteriorPower _).mem (exteriorPower.map n (LocalizedModule.map P.primeCompl ψ.ker.subtype)) (fun x => ?_) _
    rw [← locPow_loc, ← locPow_map, map_loc, locPow_loc]
    exact h _ (Submodule.mem_sup_right ⟨x, rfl⟩)

theorem exact [Module.Finite R M] (h : Reg P ψ.range c) (rk : Module.finrank (Localization.AtPrime P) (LocalizedModule P.primeCompl M) = c) {z}
    (hz : down ψ n z = 0) : ∃ a ∉ P, ∃ w, down ψ (n + 1) w = a • z := by
  obtain ⟨t, r, m, e⟩ := h
  obtain ⟨φ, hφ, ran, -⟩ := exists_dual P.primeCompl ψ
  obtain ⟨p, s, rfl⟩ := exists_surjective r m (ran.trans e)
  have b := (Module.finBasisOfFinrankEq _ _ rk).equivFun
  obtain ⟨w, e⟩ := exact_of_equiv r (.ofBijective p ⟨OrzechProperty.injective_of_surjective_of_injective b.toLinearMap p b.injective s, s⟩)
    (z := exteriorPowerSemilinearMap (loc M P.primeCompl) _ z) ((down_powerSemilinearMap _ hφ z).trans (by rw [hz, map_zero]))
  exact ((univ_loc M P.primeCompl).univ_exteriorPower _).exists_smul_mem (U := (down ψ (n + 1)).range) fun W h => e ▸
    ((univ_loc M _).univ_exteriorPower _).mem (down (Fintype.linearCombination _ t ∘ₗ p) _) (fun x => down_powerSemilinearMap _ hφ x ▸ h _ ⟨x, rfl⟩) _

end Reg
end RamanujanBound.Excess
