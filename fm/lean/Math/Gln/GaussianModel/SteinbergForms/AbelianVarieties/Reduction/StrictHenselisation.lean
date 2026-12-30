import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Reduction.GoodReduction

noncomputable section

namespace SteinbergForms.Abelian.Reduction
open MvPowerSeries Module Torus
open scoped ComplexOrder

variable {P : QPlace}

theorem exists_prime_ne (P : QPlace) : ∃ q, Nat.Prime q ∧ q ≠ P.p := (Nat.exists_infinite_primes (P.p + 1)).imp fun _ h => ⟨h.2, by omega⟩

open TensorProduct in
theorem mem_of_mem_span_complexValuationSubring {J : Type} [Fintype J] {N : Submodule P.ring (J → Qbar)} (int : ∀ y ∈ N, ∀ j, y j ∈ P.ring) {x : J → Qbar} (i : ∀ j, x j ∈ P.ring)
    (h : toC ∘ x ∈ Submodule.span P.cx ((toC ∘ ·) '' (N : Set (J → Qbar)))) : x ∈ N := by
  classical
  let φ : P.ring →+* P.cx := toC.restrict _ _ fun x m => P.mem_complexValuationSubring_iff.2 (P.v_le ⟨x, m⟩)
  let := φ.toAlgebra
  have : IsLocalHom (algebraMap P.ring P.cx) := ⟨fun x u => P.isUnit_iff.2 (P.complexValuation_toC_eq_one_iff.1 ((P.cx.valuation_eq_one_iff _).1 u))⟩
  have : FaithfulSMul P.ring P.cx := (faithfulSMul_iff_algebraMap_injective ..).2 fun x y e => Subtype.ext (toC.injective congr(($e).1))
  have : FaithfullyFlat P.ring P.cx := .of_flat_of_isLocalHom
  let M := N.comap ((Algebra.linearMap P.ring Qbar).compLeft J)
  let Φ := Fintype.linearCombination P.cx fun j => (1 : P.cx) ⊗ₜ[P.ring] M.mkQ (Pi.single j 1)
  have key (y : J → P.ring) : Φ (φ ∘ y) = 0 ↔ y ∈ M := by
    rw [← Submodule.Quotient.mk_eq_zero M, ← FaithfullyFlat.one_tmul_eq_zero_iff P.ring _ (A := P.cx) (Submodule.Quotient.mk y), ← M.mkQ_apply]
    nth_rw 2 [pi_eq_sum_univ' y]
    simp only [Φ, Fintype.linearCombination_apply, map_sum, tmul_sum, map_smul, tmul_smul]; rfl
  obtain ⟨y, z, e⟩ := Submodule.span_le (p := (LinearMap.ker Φ).map ((Algebra.linearMap P.cx ℂ).compLeft J)).2
    (Set.image_subset_iff.2 fun y m => ⟨_, (key fun j => ⟨_, int y m j⟩).2 m, rfl⟩) h
  exact (key fun j => ⟨_, i j⟩).1 ((congrArg Φ (funext fun j => Subtype.ext (congrFun e j).symm)).trans z)

variable {V W ι κ : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [AddCommGroup W] [Module ℚ W] [Fintype κ] {A : Torus V ι} {B : Torus W κ}
  {H H' : Matrix ι ι ℂ} {Λ : Submodule ℤ V} {f : Fn ι} {F G : V → MvPowerSeries ι Qbar} {q : ℕ} {a : V}

omit [Module ℚ V] in
theorem tame_iff {p} : Λ.mkQ a ∈ tame Λ p ↔ ∃ k : ℕ, k.Coprime p ∧ k • a ∈ Λ := exists_congr fun _ => and_congr_right' (Submodule.Quotient.mk_eq_zero Λ)

omit [Module ℚ V] in
theorem tame_of_pow (p : q.Prime) (n : q ≠ P.p) (h : a ∈ powAddr q Λ) : Λ.mkQ a ∈ tame Λ P.p :=
  let ⟨j, h⟩ := h; tame_iff.2 ⟨_, ((Nat.coprime_primes p P.prime).2 n).pow_left j, h⟩

variable (A H Λ P) in
def rat : Submodule P.ring (V → MvPowerSeries ι Qbar) where
  carrier := {F | F ∈ A.Θ Λ H ∧ ∀ a, Λ.mkQ a ∈ tame Λ P.p → constantCoeff (F a) ∈ P.ring}
  zero_mem' := by simp
  add_mem' x y := ⟨add_mem x.1 y.1, fun a t => add_mem (x.2 a t) (y.2 a t)⟩
  smul_mem' c _ x := ⟨Submodule.smul_mem _ c.1 x.1, fun a t => mul_mem c.2 (x.2 a t)⟩

theorem mul_mem_rat (x : F ∈ rat P A H Λ) (y : G ∈ rat P A H' Λ) : F * G ∈ rat P A (H + H') Λ :=
  ⟨mul_mem_Θ x.1 y.1, fun a t => by simpa using mul_mem (x.2 a t) (y.2 a t)⟩

def pullLin (P : QPlace) (φ : A.Hom B) : (W → MvPowerSeries κ Qbar) →ₗ[P.ring] V → MvPowerSeries ι Qbar :=
  (pullJets φ.map (.ofMatrix φ.mat)).toLinearMap.restrictScalars _

theorem pullLin_apply (φ : A.Hom B) (F) : pullLin P φ F = φ.pull F := funext fun a => (φ.pull_apply F a).symm

theorem tame_map (u : V →ₗ[ℚ] W) {L : Submodule ℤ W} (l : ∀ a ∈ Λ, u a ∈ L) {p} (t : Λ.mkQ a ∈ tame Λ p) : L.mkQ (u a) ∈ tame L p :=
  tame_iff.2 ((tame_iff.1 t).imp fun k h => ⟨h.1, by simpa using l _ h.2⟩)

theorem pull_mem_rat (φ : A.Hom B) {L K F} (l : ∀ a ∈ Λ, φ.map a ∈ L) (x : F ∈ rat P B K L) : φ.pull F ∈ rat P A (φ.cls K) Λ :=
  ⟨φ.pull_mem_Θ l x.1, fun a t => by simpa [Hom.pull_apply] using x.2 _ (tame_map _ l t)⟩

variable (A H) in
def lifts (S : Submodule P.ring (V → MvPowerSeries ι Qbar)) : Submodule P.cx (Fn ι) := .span _ {g | ∃ G ∈ S, A.HasJet H g G}

theorem lifts_mul (S S' : Submodule P.ring (V → MvPowerSeries ι Qbar)) : lifts A H S * lifts A H' S' ≤ lifts A (H + H') (S * S') :=
  (Submodule.span_mul_span ..).trans_le <| Submodule.span_mono <| Set.mul_subset_iff.2 fun _ ⟨_, a, i⟩ _ ⟨_, b, j⟩ => ⟨_, Submodule.mul_mem_mul a b, i.mul j⟩

variable (A Λ P) in
def Unram : Prop := ∀ σ, P.Inertia σ → ∀ H, A.Ample Λ H → ∀ F ∈ A.Θ Λ H, ∃ G ∈ A.Θ Λ H, ∀ a, Λ.mkQ a ∈ tame Λ P.p → constantCoeff (G a) = σ (constantCoeff (F a))

variable (A H Λ P) in
structure Frame where
  r : ℕ
  a : Fin r → V
  tame (i : Fin r) : Λ.mkQ (a i) ∈ tame Λ P.p
  F : Basis (Fin r) Qbar (A.Θ Λ H)
  f : Basis (Fin r) ℂ (A.theta Λ H)
  jet (i : Fin r) : A.HasJet H (f i) (F i)
  repr (G : A.Θ Λ H) (i : Fin r) : F.repr G i = constantCoeff (G.1 (a i))
  repr' (g : A.theta Λ H) (i : Fin r) : f.repr g i = val A H g (a i)
  mem (i : Fin r) : (F i).1 ∈ rat P A H Λ

namespace Frame
variable (E : Frame P A H Λ)

theorem dual (i j) : constantCoeff ((E.F i).1 (E.a j)) = if i = j then 1 else 0 := by rw [← E.repr, E.F.repr_self_apply]

protected theorem eq_sum (m : F ∈ A.Θ Λ H) : F = ∑ i, constantCoeff (F (E.a i)) • (E.F i).1 := by
  simpa [E.repr] using (congrArg Subtype.val (E.F.sum_repr ⟨F, m⟩)).symm

theorem integralSections_le_span : integralSections A H Λ P.cx ≤ .span _ (Set.range fun i => (E.f i).1) := fun f m => by
  rw [Reduction.eq_sum E.repr' m.1]
  exact sum_mem fun i _ => smul_mem_of_le (mem_bdd.1 m.2 _) (Submodule.subset_span ⟨i, rfl⟩)

theorem exists_rat {J : Type} [Fintype J] (φ : J → Dual Qbar (V → MvPowerSeries ι Qbar)) (int : ∀ F ∈ rat P A H Λ, ∀ j, φ j F ∈ P.ring) (x : J → P.ring)
    (m : f ∈ integralSections A H Λ P.cx) (h : ∀ j, toC (x j) = ∑ i, val A H f (E.a i) * toC (φ j (E.F i))) : ∃ F ∈ rat P A H Λ, ∀ j, φ j F = x j := by
  refine Exists.imp (fun F => .imp_right congrFun) (mem_of_mem_span_complexValuationSubring (N := (rat P A H Λ).map ((LinearMap.pi φ).restrictScalars _))
    (by rintro _ ⟨F, m, rfl⟩; exact int F m) (fun j => (x j).2) ?_)
  rw [show (toC ∘ fun j => (x j).1) = ∑ i, val A H f (E.a i) • (toC ∘ (φ · (E.F i))) from funext fun j => by simp [h]]
  exact sum_mem fun i _ => smul_mem_of_le (mem_bdd.1 m.2 _) (Submodule.subset_span ⟨_, ⟨_, E.mem i, rfl⟩, rfl⟩)

include E in
theorem le_lifts : integralSections A H Λ P.cx ≤ lifts A H (rat P A H Λ) := E.integralSections_le_span.trans (Submodule.span_mono (Set.range_subset_iff.2 fun i => ⟨_, E.mem i, E.jet i⟩))

end Frame

variable [Λ.IsLattice ℚ]

theorem eq_of_tame (P : QPlace) (x : F ∈ A.Θ Λ H) (y : G ∈ A.Θ Λ H) (h : ∀ a, Λ.mkQ a ∈ tame Λ P.p → constantCoeff (F a) = constantCoeff (G a)) : F = G :=
  let ⟨_, p, n⟩ := exists_prime_ne P
  sub_eq_zero.1 (eq_zero_of_values (Λ' := Λ) (sub_mem x y) p.one_lt fun a j m => by simp [h a (tame_of_pow p n ⟨j, m⟩)])

variable [A.Algebraic]

theorem mem_integralSections_of_jet_mem_rat (am : A.Ample Λ H) (m : f ∈ A.theta Λ H) (j : A.HasJet H f F) (x : F ∈ rat P A H Λ) : f ∈ integralSections A H Λ P.cx := by
  obtain ⟨q, p, n⟩ := exists_prime_ne P
  have G := good P A p n
  obtain ⟨a, i, e⟩ := (G.isGreatest (.of am m) (.of m)).1
  refine ⟨m, (G.nrm_le_one (.of am m)).1 (e.ge.trans ((P.cx.valuation_le_one_iff _).2 ?_))⟩
  rw [j.val_eq, P.mem_complexValuationSubring_iff]; exact P.v_le ⟨_, x.2 a (tame_of_pow p n i)⟩

namespace Unram
variable (U : Unram P A Λ) (am : A.Ample Λ H)
include U am

theorem frame : Nonempty (Frame P A H Λ) := by
  obtain ⟨q, p, n⟩ := exists_prime_ne P
  obtain ⟨r, b, c, a, j, e, k, int⟩ := exists_bases P am p n
  have t (i) := tame_of_pow p n (a i).2
  refine ⟨r, (a ·), t, b, c, j, e, k, fun i => ⟨(b i).2, fun x h => P.mem_ring.2 ⟨?_, fun σ s => ?_⟩⟩⟩
  · have G := good P A p n
    obtain ⟨y, m, e⟩ := (G.isGreatest (.of am (c i).2) (.of (c i).2)).1
    rw [← P.mem_complexValuationSubring_iff, ← (j i).val_eq]
    exact P.cx.mem_of_valuation_le_one _ ((G.le_nrm (.of am (c i).2) x).trans (e.ge.trans (P.cx.valuation_le_one ⟨_, int i y m⟩)))
  obtain ⟨G, m, eq⟩ := U σ s H am _ (b i).2
  rw [← eq x h, show b i = ⟨G, m⟩ from b.ext_elem fun j => by rw [e ⟨G, m⟩, eq _ (t j), ← e, b.repr_self_apply]; simp]

theorem rat_le {S} (l : S ≤ rat P A H Λ) (h : integralSections A H Λ P.cx ≤ lifts A H S) : rat P A H Λ ≤ S := fun F x => by
  obtain ⟨E⟩ := U.frame am
  obtain ⟨f, m, j⟩ := exists_hasJet x.1
  obtain ⟨G, i, e⟩ := mem_of_mem_span_complexValuationSubring (N := S.map (LinearMap.pi fun i => (coeff 0 ∘ₗ .proj (E.a i)).restrictScalars _))
    (by rintro _ ⟨G, m, rfl⟩ i; exact (l m).2 _ (E.tame i)) (fun i => x.2 _ (E.tame i)) <| by
    have := Submodule.apply_mem_span_image_of_mem_span ((LinearMap.funLeft ℂ ℂ E.a ∘ₗ val A H).restrictScalars P.cx) (h (mem_integralSections_of_jet_mem_rat am m j x))
    rw [show (toC ∘ fun i => constantCoeff (F (E.a i))) = val A H f ∘ E.a from funext fun i => (j.val_eq _).symm]
    refine Submodule.span_mono ?_ this
    rintro _ ⟨g, ⟨G, m, j⟩, rfl⟩
    exact ⟨_, ⟨G, m, rfl⟩, funext fun i => (j.val_eq _).symm⟩
  rw [E.eq_sum x.1]; rw [SetLike.mem_coe, E.eq_sum (l i).1] at i
  convert i using 3
  exact (congrFun e _).symm

theorem exists_unit (s : Finset V) (t : ∀ a ∈ s, Λ.mkQ a ∈ tame Λ P.p) : ∃ F ∈ rat P A H Λ, ∀ a ∈ s, P.v (constantCoeff (F a)) = 1 := by
  obtain ⟨E⟩ := U.frame am
  obtain ⟨q, p, n⟩ := exists_prime_ne P
  let v (a : s) (i) : P.ring := ⟨_, (E.mem i).2 a (t a a.2)⟩
  obtain ⟨c, h⟩ := Dual.exists_forall_ne_zero_of_forall_exists (fun a => Fintype.linearCombination P.Res fun i => P.res (v a i)) fun a => by
    obtain ⟨f, m, one⟩ := (good P A p n).exists_one (.of am) (am.2.of_dvd (by decide)) a
    by_contra! z
    refine (P.cx.valuation.map_sum_lt one_ne_zero fun i _ => ?_).ne ((congrArg _ ((val_eq_sum E.repr' m.1 a).symm.trans one)).trans (map_one _))
    rw [map_mul, (E.jet i).val_eq]
    exact (mul_le_of_le_one_left' (mem_bdd.1 m.2 _)).trans_lt (P.complexValuation_toC_lt_one_iff.2 ((P.res_eq_zero (x := v a i)).1 (by simpa using z (Pi.single i 1))))
  obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective.comp_left c
  refine ⟨_, Submodule.sum_smul_mem (t := .univ) _ c fun i _ => E.mem i, fun a m => ?_⟩
  simpa [v, Subring.smul_def] using (P.isUnit_iff (x := ∑ i, c i * v ⟨a, m⟩ i)).1
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by simpa [Fintype.linearCombination_apply] using h ⟨a, m⟩))

theorem separates {a b : V} (s : Λ.mkQ a ∈ tame Λ P.p) (t : Λ.mkQ b ∈ tame Λ P.p) (ne : b - a ∉ Λ) :
    ∃ F ∈ rat P A H Λ, constantCoeff (F a) = 0 ∧ constantCoeff (F b) = 1 := by
  obtain ⟨E⟩ := U.frame am
  obtain ⟨q, p, n⟩ := exists_prime_ne P
  obtain ⟨k, c, i⟩ := (tame_iff (a := b - a)).1 (sub_mem t s)
  obtain ⟨f, m, z, u⟩ := (good P A p n).separates am (P.complexValuation_natCast_eq_one_iff.2 c) i ne
  replace m := smul_mem_of_le (c := (val A H f b)⁻¹) (by simp [u]) m
  have f0 : val A H f b ≠ 0 := fun z => by simp [z] at u
  simpa using E.exists_rat (fun j => coeff 0 ∘ₗ .proj (![a, b] j)) (fun F x => Fin.forall_fin_two.2 ⟨x.2 a s, x.2 b t⟩) ![0, 1] m fun j =>
    .trans (by fin_cases j <;> simp [z, f0]) ((val_eq_sum E.repr' m.1 (![a, b] j)).trans (by simp only [(E.jet _).val_eq]; rfl))

theorem le_mul_self (odd : P.p ≠ 2) : rat P A (H + H) Λ ≤ rat P A H Λ * rat P A H Λ := U.rat_le (am.add am) (Submodule.mul_le.2 fun _ x _ => mul_mem_rat x) <| by
  have G := good P A Nat.prime_two odd.symm
  grw [G.le_mul_self am G.valuation_eq, (U.frame am).some.le_lifts, lifts_mul]

theorem le_pull [B.Algebraic] {L : Submodule ℤ W} [L.IsLattice ℚ] (U' : Unram P B L) (φ : A.Hom B) (l : ∀ a ∈ Λ, φ.map a ∈ L) {K} (ak : B.Ample L K) :
    ∃ H, A.Ample Λ H ∧ A.Ample Λ (φ.cls K + H) ∧ rat P A (φ.cls K + H) Λ ≤ (rat P B K L).map (pullLin P φ) * rat P A H Λ := by
  obtain ⟨q, p, n⟩ := exists_prime_ne P
  have G := good P A p n
  have add {H} (am : A.Ample Λ H) : A.Ample Λ (φ.cls K + H) :=
    ⟨.posSemidef_add (ak.1.posSemidef.conjTranspose_mul_mul_same _) am.1, .add (fun a i b j => φ.form_cls K a b ▸ ak.2 _ (l a i) _ (l b j)) am.2⟩
  obtain ⟨c, h⟩ := G.succ_le (add am) (U := (integralSections B K L P.cx).map ((along (φ.mat.map toC)).toLinearMap.restrictScalars _) * integralSections A H Λ P.cx)
    (Submodule.mul_le.2 (by rintro _ ⟨f, i, rfl⟩ g; exact mul_mem_integralSections (along_mem φ.emb_map l i))) ((((good P B p n).basePointFree_integralSections ak).along φ.emb_map).mul (G.basePointFree_integralSections am))
  have big := ((add am).nsmul c.succ_pos).add am
  refine ⟨_, big, add big, U.rat_le (add big) (Submodule.mul_le.2 ?_) ?_⟩
  · rintro _ ⟨F, x, rfl⟩ G; rw [pullLin_apply]; exact mul_mem_rat (pull_mem_rat φ l x)
  refine le_trans (by rw [add_left_comm, ← succ_nsmul]) ((h (c + 1) c.le_succ).trans ((mul_left_comm ..).trans_le (le_trans (mul_le_mul' ?_ ?_) (lifts_mul ..))))
  · refine (Submodule.map_mono (U'.frame ak).some.le_lifts).trans ((Submodule.map_span ..).trans_le (Submodule.span_mono ?_))
    rintro _ ⟨g, ⟨G, m, j⟩, rfl⟩
    exact ⟨_, ⟨G, m, pullLin_apply φ G⟩, j.pull φ⟩
  exact Submodule.mul_le.2 fun _ x _ y => (U.frame big).some.le_lifts (mul_mem_integralSections x y)

omit am in
theorem le_mul {r : ℕ} {H : Fin r → Matrix ι ι ℂ} (am : ∀ i, A.Ample Λ (H i)) :
    ∃ c : ℕ, ∀ k : Fin r → ℕ, ∀ j, c < k j → rat P A (∑ i, k i • H i + H j) Λ ≤ rat P A (∑ i, k i • H i) Λ * rat P A (H j) Λ := by
  obtain ⟨q, p, n⟩ := exists_prime_ne P
  have G := good P A p n
  refine (G.le_mul am (fun _ => le_rfl) fun i => G.basePointFree_integralSections (am i)).imp fun c h k j l => ?_
  have a := ample_sum am l.ne_bot
  refine U.rat_le (a.add (am j)) (Submodule.mul_le.2 fun _ x _ => mul_mem_rat x) ?_
  grw [h k j l.le, (U.frame a).some.le_lifts, (U.frame (am j)).some.le_lifts, lifts_mul]

end Unram
end SteinbergForms.Abelian.Reduction
