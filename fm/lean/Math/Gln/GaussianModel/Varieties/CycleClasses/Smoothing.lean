import Gln.GaussianModel.Varieties.CycleClasses.IteratedKernels
import Gln.GaussianModel.Varieties.CycleClasses.SplitComplex
import Gln.GaussianModel.Varieties.CycleClasses.Solutions
import Gln.GaussianModel.Varieties.CycleClasses.Bounds

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

noncomputable section

namespace GaussianVarieties.Class
open Filter GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Jets Function CategoryTheory TensorProduct Family
open Omega (rows Sub contract expand)
open Marked (combo combo_apply combo_injective range_combo)
open Fintype (card)

variable {F R κ ν : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {S : Blocks} [Fintype κ] [Fintype ν]

variable (R κ) in
def comb (d : S.ι → ℤ) : (κ × S.Index d → R) →ₗ[R] κ → R ⊗[Qbar] S.Ring := .pi fun k => combo R (fun p => (S.basis d p).1) ∘ₗ .funLeft R R (k, ·)

omit [Fintype κ] in
theorem comb_apply (d : S.ι → ℤ) (z) (k : κ) : comb R κ d z k = ∑ p, z (k, p) ⊗ₜ (S.basis d p).1 := combo_apply (fun p => (S.basis d p).1) (z ⟨k, ·⟩)

omit [Fintype κ] in
theorem comb_injective (d : S.ι → ℤ) : Injective (comb R κ d) := fun _ _ h => funext fun x => congrFun (combo_injective (S.basis d) (congrFun h x.1)) x.2

omit [Fintype κ] in
theorem range_comb (d : S.ι → ℤ) : (comb R κ d).range = rows S R κ d :=
  le_antisymm (fun _ ⟨_, e⟩ k _ => (range_combo (S.basis d)).le ⟨_, congrFun e k⟩) fun v h => by
    choose z e using fun k => (range_combo (S.basis d)).ge (h k trivial)
    exact ⟨fun x => z x.1 x.2, funext e⟩

theorem Realises.exists_coords {X : Variety Qbar} [e : Embedded X S] {M : X.Rep R} {V ι} (r : Realises (κ := κ) M V ι) {g d} (h : e.degree d = g) :
    ∃ j : M.Part g →ₗ[R] _, Injective j ∧ (∀ m, comb R κ d (j m) = ι m.1) ∧ ∀ z, z ∈ j.range ↔ comb R κ d z ∈ V := by
  subst h
  choose j k using fun m : M.Part (e.degree d) => (range_comb d).ge ((r.level d).le ⟨m.1, m.2, rfl⟩).1
  exact ⟨⟨⟨j, fun _ _ => comb_injective d (by simp [k])⟩, fun c m => comb_injective d ((k _).trans ((ι.map_smul c m.1).trans (by simp [k])))⟩,
    fun a b h => Rep.Part.ext (r.inj ((k a).symm.trans ((congrArg _ h).trans (k b)))), k, fun z => ⟨fun ⟨m, h⟩ => h ▸ ((r.level d).le ⟨m.1, m.2, (k m).symm⟩).2, fun h =>
      have ⟨m, a, b⟩ := (r.level d).ge ⟨(range_comb d).le ⟨z, rfl⟩, h⟩; ⟨⟨m, a⟩, comb_injective d ((k _).trans b)⟩⟩⟩

theorem ev_mul {B : Type} [CommRing B] [Algebra Qbar B] (r) (v : R ⊗[Qbar] B) (f) : ev r (v * 1 ⊗ₜ f) = f * ev r v :=
  v.inductionOn (by simp [mul_comm]) fun _ _ a b => by simp only [add_mul, mul_add, map_add, a, b]

abbrev ve {A B : Type} [AddCommGroup A] [Module Qbar A] [AddCommGroup B] [Module Qbar B] (φ : B →ₗ[Qbar] Qbar) : A ⊗[Qbar] B →ₗ[Qbar] A := ev φ ∘ₗ (TensorProduct.comm ..).1

omit [Fintype κ] in
theorem contract_eq (d : S.ι → ℤ) (φ s) : contract d φ s = comb R κ d fun x => ve φ (s x) := funext fun k => eq_of_ev fun r => by
  rw [ev_contract, comb_apply, map_sum]
  exact Finset.sum_congr rfl fun p _ => congrArg (· • (S.basis d p).1) ((s (k, p)).inductionOn (motive := fun z => φ (ev r z) = r (ve φ z)) (by simp [mul_comm])
    fun _ _ a b => by simp only [map_add, a, b])

theorem realises_free {U : Type} [AddCommGroup U] [Module Qbar U] [Module R U] [IsScalarTower Qbar R U] (j : U →ₗ[R] ν → R) (inj : Injective j) {T : (S.var Qbar).Rep R} {g}
    (u : (S.var Qbar).freeOn R U g ⟶ T) (b : Bijective u.hom) (z : g = 0) :
    ∃ V ι, Realises T V ι ∧ (∀ s, s ∈ V ↔ ∀ φ, (fun x => ve φ (s x)) ∈ j.range) ∧ ∀ (c : S.Ring) v x, ι (u (c ⊗ₜ v)) x = j v x ⊗ₜ c := by
  subst z
  let _ : Module S.Ring T := T.module
  let i : S.Ring ⊗[Qbar] U ≃ₗ[S.Ring] T := .ofBijective u.hom b
  let J : S.Ring ⊗[Qbar] U →ₗ[Qbar] ν → R ⊗[Qbar] S.Ring := .pi fun x => (TensorProduct.comm ..).1 ∘ₗ ((LinearMap.proj x ∘ₗ j).restrictScalars Qbar).lTensor _
  have hJ (c v x) : J (c ⊗ₜ v) x = j v x ⊗ₜ c := rfl
  have k (φ z) : (fun x => ve φ (J z x)) = j (ev φ z) := funext fun x => z.inductionOn (by simp [hJ]) fun _ _ a b => by simp only [map_add, Pi.add_apply, a, b]
  let E (φ : S.Ring →ₗ[Qbar] Qbar) : R ⊗[Qbar] S.Ring →ₗ[R] R := ⟨(ve φ).toAddHom, fun r z => z.inductionOn (by simp [smul_tmul']) (by simp +contextual [mul_add])⟩
  refine ⟨⨅ φ, j.range.comap ((E φ).compLeft ν), ⟨⟨fun t => J (i.symm t), by simp⟩, fun r => i.surjective.forall.2 fun z => ?_⟩,
    ⟨fun _ _ h => i.symm.injective (eq_of_ev fun φ => inj (by rw [← k, ← k, show J _ = J _ from h])), fun f t x => ?_, fun d => le_antisymm ?_ fun s h => ?_⟩,
    fun _ => Submodule.mem_iInf _, fun c v x => congrArg (J · x) (i.symm_apply_apply _)⟩
  · refine (congrArg J ((congrArg i.symm (u.comm r z).symm).trans (i.symm_apply_apply _))).trans (Eq.trans ?_ (congrArg (r • J ·) (i.symm_apply_apply z).symm))
    exact z.inductionOn (fun c v => funext fun x => congrArg (fun y : ν → R => y x ⊗ₜ[Qbar] c) (j.map_smul r v)) fun _ _ a b => by simp only [map_add, a, b, smul_add]
  · refine (congrArg (J · x) (i.symm.map_smul (S.reduce f) t)).trans ?_
    exact (i.symm t).inductionOn (motive := fun z => J (S.reduce f • z) x = J z x * 1 ⊗ₜ S.reduce f) (by simp [smul_tmul', hJ, mul_comm])
      fun _ _ a b => by simp only [smul_add, map_add, Pi.add_apply, add_mul, a, b]
  · rintro _ ⟨t, m, rfl⟩
    refine ⟨?_, (Submodule.mem_iInf _).2 fun φ => ⟨_, (k φ _).symm⟩⟩
    exact Mod.times_induction (M := (S.var Qbar).O) (P := fun z => J z ∈ rows S R ν d) ((Rep.isoOfBijective u b).inv.mod.map_mem m)
      (fun c m v x _ => Submodule.tmul_mem_baseChange_of_mem (j v x) (show c ∈ S.sections d from (congrArg (S.var Qbar).deg (add_zero _)).le m))
      fun _ _ a b => by rw [map_add]; exact add_mem a b
  · obtain ⟨⟨z, rfl⟩, h⟩ := h.imp_left fun h => (range_comb d).ge h
    choose φ e using exists_coord (S.basis d)
    choose v l using fun p => (Submodule.mem_iInf _).1 h (φ p)
    refine ⟨i (∑ p, (S.basis d p).1 ⊗ₜ v p), u.mod.map_mem (Submodule.sum_mem _ fun p _ => Mod.tmul_mem_times (M := (S.var Qbar).O)
      ((congrArg (S.var Qbar).deg (add_zero _)).ge (S.basis d p).2) _), (congrArg J (i.symm_apply_apply _)).trans (funext fun x => ?_)⟩
    simp [hJ, l, E, comb_apply, e, Finsupp.single_apply]

theorem exists_chains {M Z : (S.var Qbar).Rep R} {V : Sub S R} {n a g δ l} {ι ι'} [Spaced M] (r : Realises M V.val ι) (r' : Realises Z (tower n a g δ l V).val ι') {t} (t0 : t = 0) :
    letI X := S.var Qbar; letI N := (M.twist ((g : ℤ) • ((S.embedded Qbar).axes (S.units n)).deg)).pull (X.fst X); letI T := (copies N (Middle S n a l) t).push (X.snd X)
    ∃ (u : Z ⟶ T) (c : V.ι × (R →ₗ[Qbar] Qbar) → N →ₗ[(X.prod X).A] (X.prod X).A), Injective u.hom ∧ (∀ z, (∀ j, c j z = 0) → z = 0) ∧
      ∀ d, ∀ z ∈ T.deg d, z ∈ u.hom.range ↔ ∀ j, Chained S n a δ l fun w => (Split.flip X).ring (c j ((X.snd X).fromPush _ z w)) := by
  subst t0
  let X := S.var Qbar
  let M' := M.twist ((g : ℤ) • ((S.embedded Qbar).axes (S.units n)).deg)
  obtain ⟨i, mem⟩ := exists_tower n a g δ V l
  obtain ⟨j, inj, hj, rj⟩ := r.exists_coords (d := S.degree n g) (g := 0 + (g : ℤ) • ((S.embedded Qbar).axes (S.units n)).deg) (zero_add _).symm
  obtain ⟨f, b, hf⟩ := exists_free (Y := X) M' (Middle S n a l) 0
  let J : (Middle S n a l → M'.Part 0) →ₗ[R] (tower n a g δ l V).ι → R := .pi fun x => .proj (i.symm x).2 ∘ₗ j ∘ₗ (M.twistPart _ 0).1 ∘ₗ .proj (i.symm x).1
  have hJ (v w x) : J v (i (w, x)) = j (M.twistPart _ 0 (v w)) x := congrArg (fun y : _ × _ => j (M.twistPart _ 0 (v y.1)) y.2) (i.symm_apply_apply (w, x))
  obtain ⟨U, κ, q, hU, hκ⟩ := realises_free J (fun v v' h => funext fun w => (M.twistPart _ 0).injective (inj (funext fun x => by rw [← hJ, ← hJ, h]))) f b (by simp)
  have top (s) : s ∈ U ↔ ∀ w φ, contract _ φ (fun x => s (i (w, x))) ∈ V.val := by
    simp only [hU, contract_eq, ← rj]
    refine ⟨fun h w φ => have ⟨v, h⟩ := h φ; ⟨_, funext fun x => (hJ v w x).symm.trans (congrFun h _)⟩, fun h φ => ?_⟩
    choose v h using (h · φ)
    exact ⟨fun w => (M.twistPart _ 0).symm (v w), funext (i.surjective.forall.2 fun x => (hJ _ x.1 x.2).trans (congrFun (h x.1) x.2))⟩
  obtain ⟨u, hu⟩ := r'.exists_hom q .id (fun _ _ _ => rfl) fun _ s m => ⟨m.1, (top s).2 ((mem s).1 m.2).1⟩
  have ex (p : V.ι × (R →ₗ[Qbar] Qbar)) : ∃ c : M'.pull (X.fst X) →ₗ[(X.prod X).A] (X.prod X).A,
      ∀ (y : S.Ring) (m : M), c ((X.snd X).ring y • (X.fst X).toPull M' m) = ev p.2 (ι m p.1) ⊗ₜ y :=
    ⟨(X.fst X).descLin ((X.fst X).ring.toSemilinearMap.comp (⟨⟨fun m : M => ev p.2 (ι m p.1), by simp⟩,
      (S.embedded Qbar).surjective.forall.2 fun f m => (congrArg _ (r.smul f m p.1)).trans (ev_mul ..)⟩ : M →ₗ[X.A] X.A)), fun y m => by
        rw [map_smul, (X.fst X).descLin_toPull]; exact Split.flip_tmul (X := X) y _⟩
  choose c hc using ex
  have key (z w k r) : ev r (expand _ k fun x => κ z (i (w, x))) = (Split.flip X).ring (c (k, r) ((X.snd X).fromPush _ z w)) := by
    obtain ⟨z, rfl⟩ := b.2 z
    rw [ev_expand]
    refine z.inductionOn (fun y v => ?_) fun y z a b => ?_
    · rw [hf, hc, Split.flip_tmul, ← show comb R _ _ (j (M.twistPart _ 0 (v w))) = ι (v w).1 from hj _, comb_apply, map_sum, tmul_sum]
      exact Finset.sum_congr rfl fun p _ => by erw [hκ, hJ, ev_tmul, ev_tmul, smul_tmul]
    · simp only [map_add, Pi.add_apply, add_tmul, Finset.sum_add_distrib, a, b]
  refine ⟨u, c, fun x y h => r'.inj ((hu x).symm.trans ((congrArg κ h).trans (hu y))), fun z h => ?_, fun d z m => ?_⟩
  · obtain ⟨z : M ⊗[Qbar] S.Ring, rfl⟩ := ((M'.isBox X.O).ofIso M'.boxStructureSheafIso).equiv.surjective z
    refine (congrArg _ ((TensorProduct.comm ..).injective (eq_of_ev fun φ => r.inj (funext fun k => eq_of_ev fun l => ?_)))).trans (map_zero _)
    have : ev l (ι (ve φ z) k) = ve (A := S.Ring) φ (c (k, l) (((M'.isBox X.O).ofIso M'.boxStructureSheafIso).equiv z)) := z.inductionOn (fun m y => by
      rw [pullBox_tmul, hc]; simp) fun _ _ a b => by simp only [map_add, Pi.add_apply, a, b]
    rw [h] at this
    exact this.trans ((map_zero _).trans (by simp))
  have l := (q.level d).le ⟨z, m, rfl⟩
  refine Iff.trans ⟨fun h => ?_, fun h => have ⟨y, _, h⟩ := (r'.level d).ge ⟨l.1, h⟩; ⟨y, q.inj ((hu y).trans h)⟩⟩
    ((mem (κ z)).trans ((and_iff_right ((top _).1 l.2)).trans (by simp only [key, Prod.forall]; rfl)))
  obtain ⟨y, m', rfl⟩ := (map_level u d).ge ⟨m, h⟩
  exact ((r'.level d).le ⟨y, m', (hu y).symm⟩).2

theorem stable_omega {V : Sub S R} (n a δ) : Stable (V.Ω n a δ).val := fun f (s : _ × _ → _) h => by
  simp only [Omega.omega, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap, mem_baseChange, Submodule.restrictScalars_mem] at h ⊢
  refine ⟨fun φ => Set.mem_of_eq_of_mem (funext fun k => eq_of_ev (by simp [ev_contract, ev_mul])) (h.1 (φ ∘ₗ .mulLeft Qbar f)), fun k r => ?_⟩
  simpa [ev_expand, ev_mul, Finset.mul_sum] using Ideal.mul_mem_left _ (f ⊗ₜ 1) (h.2 k r)

theorem finite_omega {V : Sub S R} {n a : ℕ} (h : Module.Finite R ↥(rows S R _ (S.degree n a) ⊓ V.val)) (δ d) : Module.Finite R ↥(rows S R _ d ⊓ (V.Ω n a δ).val) := by
  choose φ e using exists_coord (S.basis d)
  let I := (S.thick n δ).restrictScalars Qbar
  let A := rows S R _ (S.degree n a) ⊓ V.val
  let c := comb R (V.ι × S.Index (S.degree n a)) d ∘ₗ .fst R _ (S.Index d → A)
  let f := (LinearMap.pi fun p => contract _ (φ p) ∘ₗ c - A.subtype ∘ₗ .proj p ∘ₗ .snd ..).prod (.pi fun k => I.mkQ.baseChange R ∘ₗ expand _ k ∘ₗ c)
  have k (z) : f z = 0 ↔ (∀ p, contract _ (φ p) (c z) = z.2 p) ∧ ∀ k, expand _ k (c z) ∈ I.baseChange R :=
    Prod.ext_iff.trans (and_congr (funext_iff.trans (forall_congr' fun _ => sub_eq_zero)) (funext_iff.trans (forall_congr' fun _ =>
      lTensor_exact R (LinearMap.exact_subtype_mkQ I) I.mkQ_surjective _)))
  refine .equiv (LinearEquiv.ofEq (f.ker.map c) _ (le_antisymm ?_ fun s m => ?_))
  · rintro _ ⟨z, h, rfl⟩
    refine ⟨(range_comb d).le ⟨_, rfl⟩, (Submodule.mem_iInf _).2 fun ψ => ?_, (Submodule.mem_iInf _).2 ((k z).1 h).2⟩
    refine Submodule.mem_comap.2 <| Set.mem_of_eq_of_mem ?_ (V.val.sum_mem (t := .univ) fun p _ => V.val.smul_of_tower_mem (ψ (S.basis d p)) (z.2 p).2.2)
    simp only [← ((k z).1 h).1, contract_eq, ← LinearMap.map_smul_of_tower, ← map_sum]
    exact congrArg _ (funext fun x => by simp [c, comb_apply, e, Finsupp.single_apply])
  · obtain ⟨z, rfl⟩ := (range_comb d).ge m.1
    exact ⟨(z, fun p => ⟨_, (range_comb _).le ⟨_, (contract_eq ..).symm⟩, (Submodule.mem_iInf _).1 m.2.1 (φ p)⟩), (k _).2 ⟨fun _ => rfl, (Submodule.mem_iInf _).1 m.2.2⟩, rfl⟩

section
variable {X : Variety Qbar} {σ J : Type} {x : (X.prod X).System σ} {tw : ℕ → ℤ} (L : Jets.Cx x.scale tw) {N : (X.prod X).Rep R} {Z : X.Rep R} [Spaced N] [Spaced Z]

theorem lrank_pushMap {Y : Variety Qbar} {A B : X.Rep R} (u : A ⟶ B) (f : Map X Y) [f.Linear] (g) : linearMapRealRank ((Rep.pushMap u f).part g) = linearMapRealRank (u.part (f.deg g)) := by
  have : (B.pushPart f g).1 ∘ₗ (Rep.pushMap u f).part g = u.part _ ∘ₗ (A.pushPart f g).1 := LinearMap.ext fun m => Rep.Part.ext (f.fromPush_pushMap u.mod m.1)
  exact (realModuleDim_congr ((B.pushPart f g).submoduleMap _)).trans (realModuleDim_congr (.ofEq _ _ (by rw [← LinearMap.range_comp, this, LinearEquiv.range_comp])))

theorem exists_sandwich {b G} (hG : x.scale.Maps (tw 0) b (G : Matrix (L.V 0) κ _)) (u : Z ⟶ (term N L 0).push (X.snd X)) (c : J → N →ₗ[(X.prod X).A] (X.prod X).A)
    (inj : ∀ z, (∀ j, c j z = 0) → z = 0) (P : _ → Prop) (h : ∀ d, ∀ z ∈ ((term N L 0).push (X.snd X)).deg d, z ∈ u.hom.range ↔ ∀ j, P (c j ∘ (X.snd X).fromPush _ z))
    (left : ∀ y, P (mulMat _ (L.d 0) y)) (right : ∀ y, P y → mulMat _ G y = 0) :
    ∃ v : (syz N L 1).push (X.snd X) ⟶ Rep.image u, ∀ d, linearMapRealRank (v.part d) = linearMapRealRank ((step N L 0).part ((X.snd X).deg d)) ∧
      dim (Rep.image u) d ≤ dim (Rep.ker (onMat N hG)) ((X.snd X).deg d) := by
  classical
  refine ⟨Variety.Rep.lift (Rep.pushMap (toTerm N L 0) _) fun m => ?_, fun d => ⟨?_, ?_⟩⟩
  · rw [← DirectSum.sum_support_decompose ((syz N L 1).push (X.snd X)).deg m, map_sum]
    refine Submodule.sum_mem _ fun d _ => (h d _ (Mod.Hom.map_mem _ (Subtype.prop _))).2 fun j => ?_
    erw [(X.snd X).fromPush_pushMap]
    generalize (X.snd X).fromPush (syz N L 1).toMod _ = z
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
    exact (congrArg P (mulMat_comp (L.d 0) (c j) z)).mp (left _)
  · rw [lrank_step, ← lrank_pushMap]
    exact (realModuleDim_congr (Submodule.equivMapOfInjective _ (Rep.part_injective (u := Rep.fromImage u) Subtype.val_injective d) _)).trans (linearMapRealRank_comp ..).symm
  · rw [dim_image, dim_ker, dim, ← realDim_ker_add_lrank ((onMat N hG).part _), add_sub_cancel_right, linearMapRealRank, realModuleDim_congr (((term N L 0).pushPart (X.snd X) d).submoduleMap _)]
    refine realModuleDim_mono ?_
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact Rep.Part.ext (funext fun k => inj _ fun j => congrFun ((mulMat_comp G (c j) _).symm.trans (right _ ((h d _ (u.mod.map_mem z.2)).1 ⟨_, rfl⟩ j))) k)

end

theorem Split.near_of {I : Type*} {X : Variety Qbar} [Embedded X S] {s : Stages S I} {N μ o} (p : Split X s N μ) {M Z : Family X R I} {J : I → Type}
    (h : ∀ j, |j| ≤ p.swap.kernel.radius 3 + margin R X → Order.toFun o fun i => defect (M i) (s.axes X i).form (j • (s.axes X i).deg))
    (P : ∀ i, (μ i → (X.prod X).A) → Prop) (left : ∀ i y, P i (mulMat _ (p.f i) y)) (right : ∀ i y, P i y → mulMat _ (p.g i) y = 0)
    (u : ∀ i, Z i ⟶ (copies ((M i).pull (X.fst X)) (μ i) ((0 : ℤ) • (s.axes₂ X i).deg)).push (X.snd X)) (c : ∀ i, J i → (M i).pull (X.fst X) →ₗ[(X.prod X).A] (X.prod X).A)
    (inj : ∀ i, Injective (u i).hom) (zero : ∀ i z, (∀ j, c i j z = 0) → z = 0)
    (mem : ∀ i d, ∀ z ∈ ((copies ((M i).pull (X.fst X)) (μ i) ((0 : ℤ) • (s.axes₂ X i).deg)).push (X.snd X)).deg d,
      z ∈ (u i).hom.range ↔ ∀ j, P i fun w => (flip X).ring (c i j ((X.snd X).fromPush _ z w))) : Near (o.times N) (s.axes X) (p.swap.kernel.conv M) Z := by
  have k {ι κ : Type} [Fintype ι] (G : Matrix ι κ (X.prod X).A) (y) : (flip X).ring ∘ mulMat _ (G.map (flip X).ring) y = mulMat _ G ((flip X).ring ∘ y) := funext fun _ => by
    simp only [Function.comp_apply, mulMat_apply, map_sum, smul_eq_mul, map_mul, Matrix.map_apply, flip_flip]
  choose v hv using fun i => exists_sandwich (p.swap.kernel.cx i) (p.swap.splits i).right (u i) (c i) (zero i) (fun y => P i ((flip X).ring ∘ y))
    (mem i) (fun y => (congrArg (P i) (k (p.f i) y)).mpr (left i _)) fun y h => funext fun w =>
      (flip_flip _).symm.trans ((congrArg (flip X).ring (congrFun ((k (p.g i) y).trans (right i _ h)) w)).trans (map_zero _))
  have small := ((eventually_all_finset (.Icc (-p.swap.kernel.radius 3) _)).2 fun q l => defect_pull h (abs_le.2 (Finset.mem_Icc.1 l))).mono fun j h =>
    p.swap.near (M := ⟨fun i => (M i).pull (X.fst X)⟩) fun q l => h q (Finset.mem_Icc.2 (abs_le.1 l))
  refine .trans (B := ⟨fun i => Rep.image (u i)⟩) (.of v (small.mono fun j h => Order.le _ h.1 fun i => ?_) (small.mono fun j h => Order.le _ h.2 fun i => ?_))
    (.symm (.of_bijective (fun i => Rep.toImage (u i)) fun i => ⟨fun _ _ h => inj i congr(($h).1), (u i).hom.surjective_rangeRestrict⟩))
  · exact (dim_ker ..).trans_le (sub_le_sub (dim_push ..).le (hv i _).1.ge)
  · exact (dim_coker ..).trans_le (sub_le_sub (hv i _).2 (hv i _).1.ge)

variable (γ : Germs F R) {I : Type*} (f n : I → ℕ) (a m l : ℕ) (δ : I → ℕ → ℝ)

variable (S) in
structure Block extends Split (S.var Qbar) ((γ.stages S).comap n) (fun i => S.volAt (γ.n (n i)) ^ (l + 1)) (fun i => .of (Middle S (γ.n (n i)) m l)) where
  left (i r) : Chained S (γ.n (n i)) m (δ i) l (toSplit.f i r)
  right (i v) : Chained S (γ.n (n i)) m (δ i) l v → Matrix.vecMul (α := ((S.var Qbar).prod (S.var Qbar)).A) v (toSplit.g i) = 0

variable (S) in
theorem eventually_block.{v} : ∀ᶠ a in atTop, ∀ᶠ l in atTop, ∀ {I : Type v} (f : I → ℕ) (δ : I → ℕ → ℝ), (∀ i j, δ i j ∈ Set.Ioc 0 1) → Nonempty (Block S γ f a l δ) := by
  refine (splits_syzygy (S.var Qbar)).mono fun a h => h.mono fun l ⟨c, b, C, H⟩ I f δ m => ?_
  have u0 (i k) : (0 : ℝ) < (S.units (γ.n i) k : ℕ) := Nat.cast_pos.2 (S.units_pos (γ.pos i) k)
  choose ι κ p q s le _ left right using fun i => H ⟨S.units (γ.n (f i)), fun j k => ⌈δ i j * (S.units (γ.n (f i)) k : ℕ)⌉₊, fun j k => Nat.ceil_pos.2 (mul_pos (m i j).1 (u0 _ k)),
    fun j k => Nat.ceil_le.2 (mul_le_of_le_one_left (u0 _ k).le (m i j).2)⟩ ⟨.of _, middle S (γ.n (f i)) a⟩
  obtain ⟨D, D0, d⟩ := S.exists_finrank_le fun _ => a + a
  refine ⟨{ c, a := -b - a, b := b - a, ι, κ, f := p, g := q, left, right, pos := fun i => pow_pos (γ.volAt_pos S _) _
            splits := fun i => ⟨(s i).left.cast, (s i).right.cast, (s i).zero, fun j => have ⟨h, h', x, y, z⟩ := (s i).out j; ⟨h, h', x.cast, y.cast, z⟩⟩
            card_le := ⟨D ^ l + |C|, by positivity, fun i => ?_⟩ }⟩
  have := γ.volAt_pos S (f i)
  have v : S.vol (fun k => (S.units (γ.n (f i)) k : ℕ)) = S.volAt (γ.n (f i)) := γ.vol_stages _
  have x := le i
  have y := d _ (S.degree (γ.n (f i)) (a + a)) (S.units_pos (γ.pos (f i))) (by simp [-Blocks.cast_units])
  simp only [Size.vol, Stages.vol, v, Nat.cast_add] at x y ⊢
  grw [x, show (card (Middle S (γ.n (f i)) a l) : ℝ) = Module.finrank Qbar (S.sections (S.degree (γ.n (f i)) (a + a))) ^ l by simp, y, le_abs_self C]
  exact le_of_eq (by ring)

variable {γ f a l δ}

theorem Block.chained (B : Block S γ f a l δ) (i y) : Chained S (γ.n (f i)) a (δ i) l (mulMat ((S.var Qbar).prod (S.var Qbar)).A (B.f i) y) := by
  have _ (j) : ((S.var Qbar).prod (S.var Qbar)).Homog (S.thick (γ.n (f i)) (δ i j)) := inferInstanceAs (Variety.Homog _ ((S.embedded Qbar).thick _))
  refine (mem_chain ..).1 (Set.mem_of_eq_of_mem (funext fun w => ?_) (Submodule.sum_mem _ (t := .univ) fun r _ => Submodule.smul_mem _ (y r) ((mem_chain ..).2 (B.left i r))))
  exact (mulMat_apply ..).trans ((Finset.sum_congr rfl fun _ _ => mul_comm ..).trans (Finset.sum_apply w _ fun r => y r • B.f i r).symm)

theorem Block.killed (B : Block S γ f a l δ) {i y} (h : Chained S (γ.n (f i)) a (δ i) l y) : mulMat ((S.var Qbar).prod (S.var Qbar)).A (B.g i) y = 0 :=
  (funext fun _ => (mulMat_apply ..).trans (Finset.sum_congr rfl fun _ _ => mul_comm ..)).trans (B.right i y h)

theorem Block.near_tower (B : Block S γ f a l δ) {o : Order I} {M : Family (S.var Qbar) R I} {V : I → Sub S R} (r : ∀ i, ∃ ι, Realises (M i) (V i).val ι)
    (h : M.Regular o (((γ.stages S).comap f).axes _)) : ∀ᶠ g : ℕ in atTop, ∃ Z : Family (S.var Qbar) R I, (∀ i, ∃ ι, Realises (Z i) (tower (γ.n (f i)) a g (δ i) l (V i)).val ι) ∧
      Near (o.times fun i => S.volAt (γ.n (f i)) ^ (l + 1)) (((γ.stages S).comap f).axes _) (B.swap.kernel.conv (M.twist (((γ.stages S).comap f).axes _) g)) Z := by
  let s := (γ.stages S).comap f
  choose ι r using r
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (h.window (B.swap.kernel.radius 3 + margin R (S.var Qbar)))] with g h
  choose Z ι' r' using fun i => Stable.exists_realises (S.var Qbar) (V := (tower (γ.n (f i)) a g (δ i) l (V i)).val) (by cases l <;> exact stable_omega _ _ _)
  have _ (i) := (r' i).spaced (l.rec (motive := fun l => ∀ d, Module.Finite R ↥(rows S R _ d ⊓ (tower (γ.n (f i)) a g (δ i) l (V i)).val))
    (finite_omega (.equiv ((r i).part _)) _) fun _ h => finite_omega (h _) _)
  choose u c inj zero mem using fun i => exists_chains (r i) (r' i) (zero_smul ℤ (s.axes₂ (S.var Qbar) i).deg)
  exact ⟨⟨Z⟩, fun i => ⟨_, r' i⟩, B.near_of (M := M.twist (s.axes _) g) (Z := ⟨Z⟩) h _ B.chained (fun _ _ => B.killed) u c inj zero mem⟩

end GaussianVarieties.Class
