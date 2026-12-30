import Gln.GaussianModel.Varieties.CycleClasses.SubspaceProduct
import Gln.GaussianModel.Varieties.CycleClasses.KernelPairing

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

noncomputable section

namespace GaussianVarieties.Class
open GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Function CategoryTheory TensorProduct
open Omega (rows Sub cross extend expand contract IsWindow)

variable {F R κ : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {S : Blocks} [Fintype κ] {X : Variety Qbar} [e : Embedded X S]

theorem degree_eq (n : ℕ) (j : ℤ) : e.degree (S.degree n j) = j • (e.axes (S.units n)).deg := map_zsmul e.degree j fun k => ((S.units n k : ℕ) : ℤ)

variable (X) in
theorem _root_.GaussianVarieties.Omega.IsWindow.exists_rep {n t L η} {A : ℤ → Submodule R (κ → R ⊗[Qbar] S.Ring)} (h : IsWindow n t L η A) (s : Finset ℤ) :
    ∃ (M : X.Rep R) (_ : Spaced M) (V ι : _), Realises M V ι ∧ ∀ a ∈ s, rows S R κ (S.degree n (t + a)) ⊓ V = A a := by
  obtain ⟨Q, j, q, -⟩ := exists_realises_top R κ X
  have := q.spaced fun g => by rw [inf_top_eq]; exact .equiv (piEquiv _).symm
  have _ (a) := Module.Finite.iff_fg.2 (h.fg a)
  let f (a) := (q.part (S.degree n (t + a))).symm.1 ∘ₗ Submodule.inclusion (le_inf (h.le a) le_top)
  have hf (a v) : j (f a v).1 = v := congr($((q.part _).apply_symm_apply (Submodule.inclusion (le_inf (h.le a) le_top) v)).1)
  let E (a : s) := X.freeOn R (A a) (-e.degree (S.degree n (t + a)))
  have _ (a) : Spaced (E a) := ⟨fun g => have := Module.Finite.iff_fg.2 (X.fg_deg (g + -e.degree (S.degree n (t + a))))
    Rep.Space.congr ⟨inferInstance, .of_equiv (DFinsupp.linearEquivFunOnFintype (R := R))⟩
      ((Rep.powerEquiv R (A a) (X.deg _)).symm ≪≫ₗ X.O.timesPart R (A a) _ ≪≫ₗ (Rep.twistPart ..).symm)⟩
  let _ := Variety.Rep.instModuleCarrier (.pi E)
  let u : Rep.pi E ⟶ Q := ∑ a : s, Rep.piProj E a ≫ Q.fromFree (f a)
  have hu (z) : u z = ∑ a : s, Q.fromFree (f a) (z a) := map_sum (AddMonoidHom.mk' (fun u : Rep.pi E ⟶ Q => u z) fun _ _ => rfl) ..
  refine ⟨Rep.image u, inferInstance, (j ∘ₗ u.lin).range, j ∘ₗ (Rep.fromImage u).lin, ⟨q.inj.comp Subtype.val_injective, fun f m => q.smul f m.1, fun g => le_antisymm ?_ ?_⟩,
    fun a m => le_antisymm ?_ fun v k => ⟨h.le a k, Pi.single (M := (E ·)) ⟨a, m⟩ (1 ⊗ₜ ⟨v, k⟩), ?_⟩⟩
  · rintro _ ⟨⟨_, z, rfl⟩, m, rfl⟩; exact ⟨((q.level g).le ⟨_, m, rfl⟩).1, z, rfl⟩
  · rintro v ⟨m, z, rfl⟩
    obtain ⟨y, m, k⟩ := (q.level g).ge ⟨m, trivial⟩
    exact ⟨⟨y, z, q.inj k.symm⟩, m, k⟩
  · rintro v ⟨m, z, rfl⟩
    obtain ⟨y, m, k⟩ := (q.level _).ge ⟨m, trivial⟩
    obtain ⟨y, l, rfl⟩ := (map_level u _).ge ⟨m, z, q.inj k.symm⟩
    erw [← k, hu, map_sum]
    refine Submodule.sum_mem _ fun b _ => Mod.times_induction (M := X.O) (P := fun z => j (Q.fromFree (f b) z) ∈ A a) (Mod.mem_pi.1 l b) (fun c m v => ?_)
      fun _ _ p q => by erw [(Q.fromFree (f b)).hom.map_add, map_add]; exact add_mem p q
    obtain ⟨p, m', rfl⟩ := (e.deg_eq (S.degree n (a - b))).le ((congrArg X.deg (by simp only [degree_eq]; module)).le m)
    exact Set.mem_of_eq_of_mem (funext (q.smul p (f b v).1)) (by simpa [hf] using h.mul_mem ⟨p, m', rfl⟩ v.2)
  · refine (congrArg j ((hu _).trans ((Fintype.sum_eq_single (⟨a, m⟩ : s) fun b n => ?_).trans ?_))).trans (hf a ⟨v, k⟩)
    · rw [Pi.single_eq_of_ne n]; exact map_zero _
    · rw [Pi.single_eq_same]; exact one_smul X.A _

omit e in
theorem sandwich {σ μ J U : Type} [Fintype μ] [AddCommGroup U] [Module R U] {x : X.System σ} {tw} (L : Jets.Cx x.scale tw) {G : X.Rep R} [Spaced G] {b g}
    (hg : x.scale.Maps (tw 0) b (g : Matrix (L.V 0) μ _)) {d} (Ψ : (term G L 0).Part d →ₗ[R] U) (i : Injective Ψ) {Z : Submodule R U} (le : Z ≤ Ψ.range)
    (c : J → G →ₗ[X.A] X.A) (inj : ∀ d, ∀ z ∈ G.deg d, (∀ j, c j z = 0) → z = 0) (P : _ → Prop) (h : ∀ z, Ψ z ∈ Z ↔ ∀ j, P (c j ∘ z.1))
    (left : ∀ y, P (mulMat _ (L.d 0) y)) (right : ∀ y, P y → mulMat _ g y = 0) : linearMapRealRank ((step G L 0).part d) ≤ rdim R Z ∧ rdim R Z ≤ dim (Rep.ker (onMat G hg)) d := by
  rw [← Submodule.map_comap_eq_self le, ← realModuleDim_congr (Submodule.equivMapOfInjective Ψ i _), dim_ker, dim, ← realDim_ker_add_lrank ((onMat G hg).part _), add_sub_cancel_right]
  exact ⟨realModuleDim_mono fun _ ⟨z, e⟩ => e ▸ (h _).2 fun j => (congrArg P (mulMat_comp (L.d 0) (c j) z.1)).mp (left _), realModuleDim_mono fun z m => Rep.Part.ext (funext fun k =>
    inj _ _ (Mod.mem_pi.1 ((onMat G hg).part d z).2 k) fun j => congrFun ((mulMat_comp g (c j) _).symm.trans (right _ ((h z).1 m j))) k)⟩

theorem Ambient.twisted {κ' : Type} [Fintype κ'] {P : Pairing Qbar R R R} {A M : X.Rep R} [Spaced A] [Spaced M] {V : Submodule R (κ' → _)} {V' : Submodule R (κ → _)} {ι' ι}
    (r' : Realises A V' ι') (r : Realises M V ι) {s t G b} (B : P.Boxes (A.twist s) (M.twist t) G b) {C} (hC : Ambient (M := A.twist s) (M' := M.twist t) P b ι' ι C)
    (p : (X.prod X).G) {d₁ d₂} (h₁ : e.degree d₁ = p.1 + s) (h₂ : e.degree d₂ = p.2 + t) : ∃ J : G.Part p →ₗ[R] _ → _ → R, Injective J ∧
    (∀ z k, C z.1 k = ∑ q, ∑ p, J z (k.1, p) (k.2, q) ⊗ₜ ((S.basis d₁ p).1 ⊗ₜ (S.basis d₂ q).1)) ∧
    ∀ z, z ∈ J.range ↔ (∀ q, (z · q) ∈ spread P.left (V'.comap (comb R κ d₁))) ∧ ∀ p, z p ∈ spread P.right (V.comap (comb R _ d₂)) := by
  obtain ⟨j, i, a, b⟩ := r'.exists_coords h₁
  obtain ⟨j', i', a', b'⟩ := r.exists_coords h₂
  rw [← show (j ∘ₗ (A.twistPart _ _).1).range = V'.comap _ from (LinearEquiv.range_comp ..).trans (Submodule.ext b),
    ← show (j' ∘ₗ (M.twistPart _ _).1).range = V.comap _ from (LinearEquiv.range_comp ..).trans (Submodule.ext b')]
  exact hC.coords B (i.comp (A.twistPart _ _).injective) (i'.comp (M.twistPart _ _).injective) (fun _ => a _) fun _ => a' _

theorem exists_crossing (θ : R →ₐ[Qbar] R) {U : Sub S R} (V : Submodule R (κ → _)) (n a g : ℕ) (δ l d) : letI A := extend θ (rows S R κ d ⊓ V)
    ∃ Φ : (Middle S n a l → κ × S.Index d → U.ι × S.Index (S.degree n g) → R) →ₗ[R] (tower n a g δ l U).ι → κ → R ⊗[Qbar] S.Ring, Injective Φ ∧ cross A (tower n a g δ l U).val ≤ Φ.range ∧
      ∀ z, Φ z ∈ cross A (tower n a g δ l U).val ↔ (∀ w, (∀ q, comb R κ d (z w · q) ∈ A) ∧ ∀ p, comb R U.ι (S.degree n g) (z w p) ∈ U.val) ∧
        ∀ k k' r, Chained S n a δ l fun w => ev r (∑ q, ∑ p, z w (k, p) (k', q) ⊗ₜ[Qbar] ((S.basis d p).1 ⊗ₜ (S.basis _ q).1)) := by
  have := exists_tower n a g δ U l
  generalize tower n a g δ l U = Z at *
  obtain ⟨i, mem⟩ := this
  let Φ : (Middle S n a l → κ × S.Index d → U.ι × S.Index (S.degree n g) → R) →ₗ[R] Z.ι → κ → R ⊗[Qbar] S.Ring :=
    (comb R κ d).compLeft _ ∘ₗ ⟨⟨fun z y p => z (i.symm y).1 p (i.symm y).2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hΦ (z w q) : Φ z (i (w, q)) = comb R κ d (z w · q) := by
    simp only [Φ, LinearMap.comp_apply, LinearMap.compLeft_apply, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
  clear_value Φ
  refine ⟨Φ, fun y z h => funext₃ fun w p q => ?_, fun s m => ?_, fun z => ?_⟩
  · have := congrFun h (i (w, q))
    rw [hΦ, hΦ] at this
    exact congrFun (comb_injective d this) p
  · have le : Omega.extend θ (rows S R κ d ⊓ V) ≤ (comb R κ d).range := Submodule.span_le.2 <| by
      rw [← range_comb]
      rintro _ ⟨_, ⟨⟨z, rfl⟩, -⟩, rfl⟩
      exact ⟨θ ∘ z, funext <| by simp [comb_apply]⟩
    choose z h using fun y => le (m.1 y trivial)
    exact ⟨fun w p q => z (i (w, q)) p, funext (i.surjective.forall.2 fun ⟨w, q⟩ => by rw [hΦ, h])⟩
  · have k (w k φ) : contract _ φ (fun q => comb R κ d (z w · q) k) = ∑ p, φ (S.basis d p) • comb R U.ι (S.degree n g) (z w (k, p)) := by
      simp only [contract_eq, ← LinearMap.map_smul_of_tower, ← map_sum]; exact congrArg _ (funext <| by simp [comb_apply])
    simp only [cross, Submodule.mem_inf, Submodule.mem_pi, Submodule.mem_iInf, Submodule.mem_comap, mem, LinearMap.compLeft_apply, Function.comp_apply, LinearMap.proj_apply,
      hΦ, k, forall_and, and_assoc, ← U.val.restrictScalars_mem Qbar, forall_sum_mem, Set.mem_univ, true_imp_iff, i.surjective.forall, Prod.forall (α := Middle ..)]
    refine and_congr_right' (and_congr ⟨fun h _ p => h p.1 _ p.2, fun h _ _ _ => h _ _⟩ ?_)
    simp only [ev_expand, comb_apply, map_sum, ev_tmul, sum_tmul, smul_tmul']

theorem exists_cross {P : Pairing Qbar R R R} {A M : (S.var Qbar).Rep R} [Spaced A] [Spaced M] {U : Sub S R} {V : Submodule R (U.ι → _)} {V' : Submodule R (κ → _)} {ι' ι}
    (r' : Realises A V' ι') (r : Realises M V ι) {n a g : ℕ} {δ l d G b} (x : Extends P.right V U.val (S.degree n g))
    (B : P.Boxes (A.twist ((S.embedded Qbar).degree d)) (M.twist ((S.embedded Qbar).degree (S.degree n g))) G b) {t} (t0 : t = 0) :
    letI Z := cross (extend P.left (rows S R κ d ⊓ V')) (tower n a g δ l U).val
    ∃ (Ψ : (copies G (Middle S n a l) t).Part 0 →ₗ[R] _) (c : (κ × U.ι) × (R →ₗ[Qbar] Qbar) → G →ₗ[((S.var Qbar).prod (S.var Qbar)).A] ((S.var Qbar).prod (S.var Qbar)).A),
      Injective Ψ ∧ Z ≤ Ψ.range ∧ (∀ d, ∀ z ∈ G.deg d, (∀ j, c j z = 0) → z = 0) ∧ ∀ z, Ψ z ∈ Z ↔ ∀ j, Chained S n a δ l (c j ∘ z.1) := by
  subst t0
  obtain ⟨C, hC⟩ := exists_ambient (M := A.twist _) (M' := M.twist _) ι' ι B
  have key := fun p {d₁ d₂} => hC.twisted (d₁ := d₁) (d₂ := d₂) r' r B p
  obtain ⟨J, inj, hJ, range⟩ := key (0 + 0) (d₁ := d) (d₂ := S.degree n g) (by rw [add_zero]; exact (zero_add _).symm) (by rw [add_zero]; exact (zero_add _).symm)
  rw [← show _ = _ from x, ← show _ = _ from extends_extend P.left V' d] at range
  obtain ⟨Φ, one, onto, cr⟩ := exists_crossing (U := U) P.left V' n a g δ l d
  replace cr (z) := (cr z).trans (and_congr_left' (forall_congr' fun w => (range (z w)).symm))
  refine ⟨Φ ∘ₗ .pi fun w => J ∘ₗ ⟨⟨fun z => ⟨z.1 w, Mod.mem_pi.1 z.2 w⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun j => ⟨⟨fun z => ev j.2 (C z j.1), by simp⟩, fun a z =>
      (congrArg _ (hC.smul B r'.smul r.smul (.id _) (fun _ _ => rfl) a z j.1)).trans (ev_mul ..)⟩,
    fun y z h => Rep.Part.ext (funext fun w => congrArg Rep.Part.val (inj (congrFun (one h) w))),
    fun s m => ?_, fun p z m h => ?_, fun z => (cr _).trans ((and_iff_right fun _ => ⟨_, rfl⟩).trans ?_)⟩
  · obtain ⟨z, rfl⟩ := onto m
    choose y k using ((cr _).1 m).1
    exact ⟨⟨fun w => (y w).1, Mod.mem_pi.2 fun w => (y w).2⟩, congrArg Φ (funext k)⟩
  · obtain ⟨J, inj, hJ, -⟩ := key p rfl rfl
    refine congrArg Rep.Part.val ((injective_iff_map_eq_zero _).1 inj ⟨z, m⟩ (funext₂ fun p q => (Module.forall_dual_apply_eq_zero_iff Qbar _).1 fun r => ?_))
    obtain ⟨φ, a⟩ := exists_coord (S.basis _) p.2
    obtain ⟨ψ, b⟩ := exists_coord (S.basis _) q.2
    simpa [a, b, Finsupp.single_apply] using congr(ψ (ev φ $((congrArg (ev r) (hJ ⟨z, m⟩ (p.1, q.1))).symm.trans (h ((p.1, q.1), r)))))
  · simp only [Prod.forall]
    exact forall₃_congr fun k k' r => iff_of_eq (congrArg _ (funext fun w => congrArg (ev r) (hJ ⟨z.1 w, Mod.mem_pi.1 z.2 w⟩ (k, k')).symm))

theorem Block.cross {γ : Germs F R} {I : Type*} {f : I → ℕ} {a l δ} (K : Block S γ f a l δ) (i) {P : Pairing Qbar R R R} {A M : (S.var Qbar).Rep R} [Spaced A] [Spaced M]
    {U : Sub S R} {V : Submodule R (U.ι → _)} {V' : Submodule R (κ → _)} {ι' ι} (r' : Realises A V' ι') (r : Realises M V ι) {g : ℕ} {d t G b} [Spaced G]
    (e : (S.embedded Qbar).degree (S.degree (γ.n (f i)) g) = t)    (x : Extends P.right V U.val (S.degree (γ.n (f i)) g))
    (B : P.Boxes (A.twist ((S.embedded Qbar).degree d)) (M.twist t) G b) :
    rdim R (cross (extend P.left (rows S R κ d ⊓ V')) (tower (γ.n (f i)) a g (δ i) l U).val) ∈
      Set.Icc (linearMapRealRank ((step G (K.kernel.cx i) 0).part 0)) (dim (Rep.ker (onMat G (K.splits i).right)) 0) := by
  subst e
  have ⟨Ψ, c, inj, le, zero, h⟩ := exists_cross (a := a) (δ := δ i) (l := l) r' r x B (zero_smul ℤ (((γ.stages S).comap f).axes₂ (S.var Qbar) i).deg)
  exact sandwich (K.kernel.cx i) (K.splits i).right Ψ inj le c zero (Chained S (γ.n (f i)) a (δ i) l) h (K.chained i) fun _ => K.killed

end GaussianVarieties.Class
