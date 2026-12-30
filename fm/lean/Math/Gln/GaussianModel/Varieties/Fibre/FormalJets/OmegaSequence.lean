import Gln.GaussianModel.Varieties.Fibre.FormalJets.JetFunctor
import Gln.GaussianModel.Varieties.Contraction.OrdinaryClasses

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Fibre
open RamanujanBound RamanujanBound.Variety Function Jets Filter Module Contract Finset TensorProduct
open CategoryTheory hiding Mod

variable {A ι : Type} [CommRing A] {X : Variety A} {S : Blocks}

theorem exists_koszul {σ : Type} [Fintype σ] [LinearOrder σ] (x : X.System σ) {M : X.Mod} {g} (good : ∀ n : ℕ, M.Good (g + n • x.deg)) {c : Finset σ → M}
    (m : ∀ T, c T ∈ M.deg (g + #T • x.deg)) (z : Koszul.d x.val c = 0) : ∃ b : Finset σ → M, (∀ T, b T ∈ M.deg (g + #T • x.deg)) ∧ Koszul.d x.val b = c := by
  have (p : ℕ) : ∃ b, Koszul.d x.val b = fun T => if #T = p then c T else 0 := by
    refine Mod.koszulExact_of_good (s := x.form) (p := p) (g := g) x.irr_le (fun T _ => by simpa using good #T) _ ?_ (funext fun T => ?_)
    · constructor <;> intro T <;> by_cases e : #T = p <;> simp [e, -ite_eq_right_iff]
      exact e ▸ m T
    refine (sum_congr rfl fun j h => ?_).trans ((sum_ite_irrel (#T - 1 = p) T _ fun _ => 0).trans (ite_eq_iff'.2 ⟨fun _ => congr($z T), fun _ => sum_const_zero⟩))
    simp [h]
  choose b e using this
  have : Koszul.d x.val (∑ p ∈ range (Fintype.card σ + 1), b p) = c := funext fun T => by simp [e, card_le_univ]
  generalize ∑ p ∈ _, b p = b at this
  refine ⟨fun T => M.proj _ (b T), fun _ => M.proj_mem .., funext fun T => .trans ?_ (M.proj_of_mem (m T))⟩
  rw [← this, Koszul.d_apply, Koszul.d_apply, map_sum]
  refine sum_congr rfl fun j h => ?_
  rw [map_zsmul, M.proj_smul (x.mem j), ← card_erase_add_one h]
  congr 4; module

theorem piDesc_apply [Fintype ι] [DecidableEq ι] {F : ι → X.Mod} {M} (u : ∀ i, F i ⟶ M) (c : ∀ i, F i) : Mod.piDesc u c = ∑ i, u i (c i) := by simp

theorem exists_retraction [IsDomain A] [IsPrincipalIdealRing A] {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Module.Finite A N] {f : M →ₗ[A] N}
    (inj : Injective f) (sat : ∀ r ≠ (0 : A), ∀ n, r • n ∈ f.range → n ∈ f.range) : ∃ g : N →ₗ[A] M, ∀ m, g (f m) = m := by
  have : IsTorsionFree A (N ⧸ f.range) := .of_smul_eq_zero fun r => f.range.mkQ_surjective.forall.2 fun n z => or_iff_not_imp_left.2 fun ne =>
    (Submodule.Quotient.mk_eq_zero _).2 (sat r ne n ((Submodule.Quotient.mk_eq_zero _).1 z))
  have := ((LinearMap.exact_map_mkQ_range f).split_tfae inj f.range.mkQ_surjective).out 1 2
  exact (this.1 (f.range.mkQ.exists_rightInverse_of_surjective f.range.range_mkQ)).imp fun _ => LinearMap.congr_fun

variable [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [e : Embedded X S] [base : Base X] [Fintype ι] {u : S.ι → ℕ} {a b : ℕ} {M : X.Mod} {E : Set (ι → X.A)}

omit [Algebra A Qbar] base in
theorem Nice.free (h : Nice M) {g} (c : g ∈ e.cone) : Module.Finite A (M.deg g) ∧ Free A (M.deg g) :=
  have := h.finite
  have : IsTorsionFree A (M.deg g) := .of_smul_eq_zero fun _ m z => or_iff_not_imp_left.2 fun n => Subtype.ext (h.flat c m.2 n congr(($z).1))
  ⟨inferInstance, inferInstance⟩

omit [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] base in
theorem thick_iff (g : X.G) (c f : ι → X.A) : ∑ k, (X.fst X).ring (c k) • toThickening₂ (X.O.twist g) (.id X) (e.thick u) (f k) = 0 ↔ ∑ k, f k ⊗ₜ[A] c k ∈ e.thick u := by
  let σ := ((X.snd X).pair (X.fst X)).ring
  have swap : (e.thick u).map σ ≤ e.thick u := (Ideal.map_iSup ..).trans_le <| iSup_mono fun i => (Ideal.map_pow ..).trans_le <| Ideal.pow_right_mono
    (Ideal.map_le_iff_le_comap.2 <| Ideal.span_le.2 <| Set.range_subset_iff.2 fun p => Ideal.mem_comap.2 <| Ideal.subset_span (s := .range fun p : _ × _ => e.minor i p.1 p.2) ⟨p.swap, by
      simp only [σ, Embedded.minor, map_sub, map_mul, pair_fst, pair_snd, Prod.swap]; ring⟩) _
  have tmul (a b) : (X.fst X).ring a * (X.snd X).ring b = a ⊗ₜ b := (Algebra.TensorProduct.tmul_mul_tmul ..).trans (by simp)
  have sw (c f : ι → X.A) (m : ∑ k, (X.fst X).ring (c k) * (X.snd X).ring (f k) ∈ e.thick u) : ∑ k, (X.fst X).ring (f k) * (X.snd X).ring (c k) ∈ e.thick u := by
    simpa only [σ, map_sum, map_mul, pair_fst, pair_snd, mul_comm] using swap (Ideal.mem_map_of_mem σ m)
  let ε : (X.snd X).Pull X.A ≃ₗ[(X.prod X).A] (X.prod X).A := Mod.equiv (X.snd X).pullStructureSheafIso
  refine (map_sum (Submodule.mkQ _) (fun k => (X.fst X).ring (c k) • (X.snd X).toPull X.A (f k)) _).symm.congr_left.trans <| (Submodule.Quotient.mk_eq_zero _).trans ?_
  rw [← Submodule.apply_mem_span_image_iff_mem_span ε.injective |>.trans (iff_of_eq (congrArg (_ ∈ ·) (Submodule.span_eq _))), Submodule.span_image, Submodule.span_eq,
    Submodule.map_smul'', Submodule.map_top, ε.range, cross_id, Ideal.map_id, smul_eq_mul, Ideal.mul_top, map_sum]
  simp only [map_smul, smul_eq_mul, ← tmul, show ∀ a, ε.toLinearMap ((X.snd X).toPull X.A a) = (X.snd X).ring a from fun _ => one_smul (X.prod X).A _]
  exact ⟨sw c f, sw f c⟩

variable (u a E) in
structure Models (ν : M ⟶ .pi fun _ : ι => X.O.twist (a • e.unit u)) : Prop where
  nice : Nice M
  inj : Injective ν.hom
  iff (b : ℕ) {f : ι → X.A} : (∀ i, f i ∈ X.deg ((b + a) • e.unit u)) → (f ∈ E ↔ ∃ m, ν m = f)
  sat (b : ℕ) {f : ι → X.A} {r : A} : (∀ i, f i ∈ X.deg ((b + a) • e.unit u)) → r ≠ 0 → r • f ∈ E → f ∈ E

namespace Models
variable {ν : M ⟶ .pi fun _ : ι => X.O.twist (a • e.unit u)} (h : Models u a E ν)

omit [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] base in
theorem mem {m} (hm : m ∈ M.deg (b • e.unit u)) (i) : ν m i ∈ X.deg ((b + a) • e.unit u) := add_smul b a (e.unit u) ▸ Mod.mem_pi.1 (ν.map_mem hm) i

include h

omit [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] base in
theorem image (b : ℕ) : {f ∈ E | ∀ i, f i ∈ X.deg (((b + a : ℕ) : ℤ) • e.unit u)} = ν.hom '' M.deg (b • e.unit u) := by
  rw [natCast_zsmul]
  refine subset_antisymm (fun f m => Mod.exists_preimage ν (Mod.mem_pi.2 fun i => ?_) ((h.iff b m.2).1 m.1)) (Set.image_subset_iff.2 fun m hm => ⟨(h.iff b (mem hm)).2 ⟨m, rfl⟩, mem hm⟩)
  exact X.O.mem_of_eq (m.2 i) (add_smul ..)

theorem exists_coords (b : ℕ) : ∃ g : (Index X u (b + a) × ι → A) →ₗ[A] M.deg (b • e.unit u), ∀ m, g (fun w => coord (Contract.basis X u (b + a)) w.1 (ν m.1 w.2)) = m := by
  let β := Contract.basis X u (b + a)
  obtain ⟨f, hf⟩ : ∃ f : M.deg (b • e.unit u) →ₗ[A] Index X u (b + a) × ι → A, ∀ m w, f m w = coord β w.1 (ν m.1 w.2) :=
    ⟨⟨⟨fun m w => coord β w.1 (ν m.1 w.2), fun m n => funext fun w => congr(coord β w.1 ($(ν.hom.map_add m n) w.2)).trans (map_add ..)⟩,
      fun r m => funext fun w => congr(coord β w.1 ($(ν.hom.map_smul_of_tower r m.1) w.2)).trans (map_smul ..)⟩, fun _ _ => rfl⟩
  have eq (m : M.deg (b • e.unit u)) : (fun i => ∑ p, f m (p, i) • (β p).1) = ν m.1 := funext fun i => by simp only [hf]; exact sum_coord β (mem (ν := ν) m.2 i)
  suffices ∃ g : _ →ₗ[A] _, ∀ m, g (f m) = m from this.imp fun g h m => (congrArg g (funext (hf m)).symm).trans (h m)
  refine exists_retraction (f := f) (fun m n z => Subtype.ext (h.inj (by rw [← eq m, ← eq n, z]))) fun r n c ⟨m, z⟩ => ?_
  have d (i) : ∑ p, c (p, i) • (β p).1 ∈ X.deg ((b + a) • e.unit u) := sum_mem fun p _ => Submodule.smul_mem _ _ (β p).2
  obtain ⟨v, hv, z⟩ := (h.image b).le ⟨h.sat b d n ((h.iff b fun i => Submodule.smul_mem _ r (d i)).2 ⟨m, (eq m).symm.trans (by simp [z, smul_sum, mul_smul])⟩),
    by simpa only [natCast_zsmul] using d⟩
  exact ⟨⟨v, hv⟩, funext fun w => (hf ..).trans (congr(coord β w.1 ($z w.2)).trans (by simp [coord_self]))⟩

set_option maxHeartbeats 600000 in
theorem omega' (R : Roomy X a) (pos : ∀ i, 0 < u i) (l : a ≤ b) : letI F := Mod.pi fun _ : Fin (finrank A (M.deg (b • e.unit u))) => X.O.twist (a • e.unit u)
    ∃ (K : X.Mod) (μ : K ⟶ _) (i : K ⟶ F) (π : F ⟶ (jetOf X u a b).obj M), Models u a (Contract.omega u (b + a) E) μ ∧ e.Short i π ∧ ∃ r, μ ≫ r = i := by
  obtain ⟨_, _⟩ := h.nice.free (e.smul_mem_cone b u)
  have := base.flat
  have B := finBasis A (M.deg (b • e.unit u))
  generalize finrank A (M.deg (b • e.unit u)) = n at B ⊢
  let β := Contract.basis X u (b + a)
  let F := Mod.pi fun _ : Fin n => X.O.twist (a • e.unit u)
  let N := ((thicken (.id X) (e.thick u)).obj M).twist (a • e.unit u, b • e.unit u)
  have nN : Nice N := (R.thicken pos l).nice h.nice
  have nF : Nice F := (nice_line (R.line pos)).pi _
  have nJ := (R.jet pos l).nice h.nice
  obtain ⟨π, hπ⟩ := (X.fst X).exists_pushLift N F
    (∑ k, (LinearMap.toSpanSingleton _ N (toThickening₂ M _ _ (B k))).comp ((X.fst X).ring.toSemilinearMap.comp (LinearMap.proj k))) fun g c m => by
      rw [LinearMap.sum_apply]
      exact sum_mem fun k _ => Mod.smul_mem' ((thicken (.id X) (e.thick u)).obj M) ((X.fst X).map_mem (Mod.mem_pi.1 m k)) ⟨_, (X.snd X).toPull_mem (B k).2, rfl⟩
        (Prod.ext (add_zero _) rfl)
  replace hπ (c : F) : (X.fst X).fromPush N (π c) = ∑ k, (X.fst X).ring (c k) • toThickening₂ M (.id X) (e.thick u) (B k) := (hπ c).trans (LinearMap.sum_apply ..)
  have inj := (X.fst X).fromPush_injective N fun _ _ => congrArg Prod.fst
  have onto : Surjective π.hom := LinearMap.range_eq_top.1 <| eq_top_iff.2 fun ξ _ => Mod.mem_of_proj_mem _ fun g => by
    suffices ∃ c, (X.fst X).fromPush N (π c) = _ from this.imp fun _ e => inj e
    refine thicken_induction (C := fun ξ => ∃ c, (X.fst X).fromPush N (π c) = ξ) ((X.fst X).fromPush_mem (Mod.proj_mem _ g ξ)) (fun f _ m hm => ?_)
      fun _ _ ⟨c, p⟩ ⟨d, q⟩ => ⟨c + d, by rw [map_add, map_add, p, q]⟩
    lift m to M.deg (b • e.unit u) using (zero_add (b • e.unit u) ▸ hm)
    refine ⟨fun k => B.repr m k • f, (hπ _).trans (.trans ?_ congr(_ • toThickening₂ M _ _ ($(B.sum_repr m)).1))⟩
    simp only [Submodule.coe_sum, map_sum, smul_sum, Submodule.coe_smul, ← algebraMap_smul X.A (B.repr m _), LinearMap.map_smulₛₗ, smul_eq_mul, map_mul,
      Map.Linear.commutes, smul_smul, mul_comm]
  obtain ⟨μ, hμ⟩ : ∃ μ : F ⟶ .pi fun _ : Index X u (b + a) × ι => X.O.twist (a • e.unit u), ∀ (c : Fin n → X.A) w, μ c w = ∑ k, coord β w.1 (ν (B k) w.2) • c k :=
    ⟨Mod.piLift fun w => Mod.piDesc fun k => coord β w.1 (ν (B k) w.2) • 𝟙 _, fun c w => piDesc_apply (fun k => coord β w.1 (ν (B k) w.2) • 𝟙 (X.O.twist (a • e.unit u))) c⟩
  have tens (c : Fin n → X.A) (i) : ∑ p, (β p).1 ⊗ₜ[A] (μ c (p, i) : X.A) = ∑ k, (ν (B k) i : X.A) ⊗ₜ[A] c k := by
    simp only [hμ, tmul_sum, ← smul_tmul]
    exact sum_comm.trans (sum_congr rfl fun k _ => by rw [← sum_tmul, sum_coord β (mem (B k).2 i)])
  have slice (c : Fin n → X.A) (φ : Dual A X.A) : (fun i => ∑ p, φ (μ c (p, i)) • (β p).1) = ν (∑ k, φ (c k) • B k).1 := funext fun i => by
    simpa using congr(TensorProduct.rid A X.A (φ.lTensor X.A $(tens c i)))
  have sep {f : X.A} (z : ∀ φ : Dual A X.A, φ f = 0) : f = 0 := X.O.mem_of_proj_mem (S := (⊥ : Ideal X.A)) fun g =>
    (sum_coord (finBasis A (X.deg g)) (X.O.proj_mem g f)).symm.trans (sum_eq_zero fun p _ => smul_eq_zero_of_left (z (coord (finBasis A (X.deg g)) p ∘ₗ X.O.proj g)) _)
  have lift {g} {f : Index X u (b + a) × ι → X.A} (m : ∀ w, f w ∈ X.deg g) (H : ∀ φ : Dual A X.A, (fun i => ∑ p, φ (f (p, i)) • (β p).1) ∈ E) : ∃ c, μ c = f := by
    let α := finBasis A (X.deg g)
    choose v hv eq using fun j => (h.image b).le ⟨H (coord α j), fun _ => by rw [natCast_zsmul]; exact sum_mem fun p _ => Submodule.smul_mem _ _ (β p).2⟩
    refine ⟨fun k => ∑ j, B.repr ⟨_, hv j⟩ k • (α j).1, funext fun w => .trans ?_ (sum_coord α (m w))⟩
    simp only [hμ, smul_sum, smul_smul]
    refine sum_comm.trans (sum_congr rfl fun j _ => sum_smul.symm.trans (congrArg (· • _) ?_))
    simpa [coord_self, mul_comm, -Basis.sum_repr] using congr(coord β w.1 ($(congr(ν ($(B.sum_repr ⟨_, hv j⟩)).1).trans (eq j)) w.2))
  have zero {g} (cone : g ∈ e.cone) {c} (m : c ∈ F.deg g) : π c = 0 ↔ ∀ i, ∑ p, (β p).1 ⊗ₜ[A] (μ c (p, i) : X.A) ∈ e.thick u := by
    let Φ := thicken (.id X) (e.thick u)
    have key (i) : Φ.map (ν ≫ Mod.piProj _ i) ((X.fst X).fromPush N (π c)) = 0 ↔ ∑ k, (ν (B k) i : X.A) ⊗ₜ[A] c k ∈ e.thick u := by
      rw [hπ, map_sum]
      exact thick_iff (u := u) _ c fun k => ν (B k) i
    simp only [tens, ← key]
    exact ⟨by simp +contextual, fun z => inj (.trans (thicken_eq_zero _ (fun m z => h.inj ((funext z).trans (map_zero _).symm))
      ((X.fst X).fromPush_mem (π.map_mem m)) (Mod.good_twist.1 (nN.at (e.mem_cone_prod.2 ⟨cone, zero_mem _⟩))) z) (map_zero _).symm)⟩
  have ex := LinearMap.exact_subtype_ker_map π.hom
  have nK : Nice (Mod.ker π) := ⟨inferInstance, fun v => Mod.good₁ (f := F.incl _) Subtype.val_injective ex onto (nF.good v) (nJ.good v),
    fun c m n z => Subtype.ext (nF.flat c m n congr(($z).1))⟩
  have deg (d : ℕ) {f : Index X u (b + a) × ι → X.A} (m : ∀ w, f w ∈ X.deg ((d + a) • e.unit u)) (H) : ∃ c ∈ F.deg (d • e.unit u), μ c = f :=
    Mod.exists_preimage μ (Mod.mem_pi.2 fun w => X.O.mem_of_eq (m w) (add_smul ..)) (lift m H)
  have first (c φ) := (slice c φ).symm ▸ ((h.image b).ge ⟨_, (∑ k, φ (c k) • B k).2, rfl⟩).1
  obtain ⟨g, back⟩ := h.exists_coords b
  classical
  refine ⟨Mod.ker π, F.incl _ ≫ μ, F.incl _, π, ⟨nK, .comp (g := μ.hom) ((injective_iff_map_eq_zero _).2 fun c z => funext fun k => sep fun φ => ?_) Subtype.val_injective,
    fun d f m => ⟨fun H => ?_, fun H => ?_⟩, fun d f r m n H => ?_⟩, ⟨nK.good, nF.good, nJ.good, (·.2), .of_exact Subtype.val_injective ex onto⟩,
    Mod.piLift fun k => Mod.piDesc fun w => B.repr (g (Pi.single w 1)) k • 𝟙 _, Mod.hom_ext fun c => funext fun k => ?_⟩
  · exact Fintype.linearIndependent_iff.1 B.linearIndependent (φ <| c ·) (Subtype.ext (h.inj ((slice c φ).symm.trans (by rw [z]; exact (funext fun _ => sum_eq_zero fun _ _ => smul_eq_zero_of_left φ.map_zero _).trans ν.hom.map_zero.symm)))) k
  · obtain ⟨c, hc, rfl⟩ := deg d m H.1
    exact ⟨⟨c, (zero (e.smul_mem_cone ..) hc).2 H.2⟩, rfl⟩
  · obtain ⟨c, hc, rfl⟩ := Mod.exists_preimage (g := d • e.unit u) (F.incl _ ≫ μ) (Mod.mem_pi.2 fun w => X.O.mem_of_eq (m w) (add_smul ..)) H
    exact ⟨first c.1, (zero (e.smul_mem_cone ..) hc).1 c.2⟩
  · obtain ⟨c, hc, rfl⟩ := deg d m fun φ => h.sat b (fun _ => sum_mem fun p _ => Submodule.smul_mem _ _ (β p).2) n
      (Set.mem_of_eq_of_mem (funext (by simp [smul_sum, mul_smul, β])) (H.1 φ))
    exact ⟨first c, (zero (e.smul_mem_cone ..) hc).1 (nJ.flat (e.smul_mem_cone ..) (π.map_mem hc) n ((π.hom.map_smul_of_tower ..).symm.trans
      ((zero (e.smul_mem_cone ..) (Submodule.smul_mem _ r hc)).2 (by rw [μ.hom.map_smul_of_tower]; exact H.2))))⟩
  · have (j : Fin n) : ∑ w, B.repr (g (Pi.single w 1)) k * coord β w.1 (ν (B j) w.2) = B.repr (B j) k := by
      conv_rhs => rw [← back (B j), pi_eq_sum_univ' fun w : _ × ι => coord β w.1 (ν (B j) w.2)]
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply]
      exact sum_congr rfl fun _ _ => mul_comm ..
    refine (piDesc_apply _ (μ c.1)).trans (show ∑ w, B.repr (g (Pi.single w 1)) k • (μ c.1 w : X.A) = c.1 k from ?_)
    simp only [hμ, smul_sum, smul_smul]
    rw [sum_comm]
    simp [← sum_smul, this, Finsupp.single_apply]

theorem omega (R : Roomy X a) (pos : ∀ i, 0 < u i) (l : a ≤ b) : ∃ (K : X.Mod) (μ : K ⟶ _), Models u a (Contract.omega u (b + a) E) μ ∧
    Seq K (.pi fun _ : Fin (finrank A (M.deg (b • e.unit u))) => X.O.twist (a • e.unit u)) ((jetOf X u a b).obj M) :=
  have ⟨K, μ, i, π, m, s, _⟩ := h.omega' R pos l
  ⟨K, μ, m, m.nice, (nice_line (R.line pos)).pi _, (R.jet pos l).nice h.nice, i, π, s⟩

end Models
end GaussianVarieties.Fibre
