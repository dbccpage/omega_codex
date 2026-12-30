import Gln.GaussianModel.Ramanujan.Variety.Smooth.VectorBundle
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Bundles.ProjectiveDimension
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Bundles.CompleteIntersection

noncomputable section
namespace RamanujanBound.Variety
open TensorProduct CategoryTheory Bundles
variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} {S T : Set X.Point} {M N P : Type} {m n : ℕ}
  [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module X.A N] [AddCommGroup P] [Module X.A P] {f : M →ₗ[X.A] N} {g : N →ₗ[X.A] P}

theorem IsoOn.projDimLE_iff (h : X.IsoOn S f) : X.ProjDimLE S M n ↔ X.ProjDimLE S N n := forall₂_congr fun _ hx => projDimLE_congr (h.stalkEquiv hx)

theorem projDimLE_zero_iff [Module.Finite X.A M] : X.ProjDimLE S M 0 ↔ X.FlatOn S M :=
  ⟨fun h x hx => have := projDimLE_zero_iff₂.1 (h x hx); inferInstance, fun h _ hx => have := h.free hx; projDimLE_zero_iff₂.2 inferInstance⟩

theorem projDimLE_of_points (h : ∀ x ∈ S, X.ProjDimLE {x} M n) : X.ProjDimLE S M n := fun x hx => h x hx x rfl

theorem projDimLE_of_projective [Module.Projective X.A M] : X.ProjDimLE S M n := fun x _ =>
  projDimLE_mono (projDimLE_zero_iff₂.2 (.of_equiv (LocalizedModule.equivTensorProduct x.ideal.primeCompl M).symm)) n.zero_le

theorem projDimLE_of_supp (h : X.ProjDimLE (S ∩ X.supp M) M n) : X.ProjDimLE S M n := fun x hx => by
  by_cases m : x ∈ X.supp M
  · exact h x ⟨hx, m⟩
  · have := notMem_supp_iff_stalk.1 m
    exact projDimLE_mono (projDimLE_zero_iff₂.2 inferInstance) n.zero_le

namespace ProjDimLE

theorem mono (h : X.ProjDimLE S M m) (l : T ⊆ S) (le : m ≤ n) : X.ProjDimLE T M n := fun x hx => projDimLE_mono (h x (l hx)) le
theorem of_equiv (h : X.ProjDimLE S M n) (e : M ≃ₗ[X.A] N) : X.ProjDimLE S N n := (IsoOn.of_bijective (f := e.1) e.bijective).projDimLE_iff.1 h

variable (i : X.InjOn S f) (e : X.ExactOn S f g) (s : X.SurjOn S g)
include i e s

theorem extension (hM : X.ProjDimLE S M n) (hP : X.ProjDimLE S P n) : X.ProjDimLE S N n := fun x hx =>
  projDimLE_extension (i x hx) (e x hx) (s x hx) (hM x hx) (hP x hx)

theorem kernel (hN : X.ProjDimLE S N n) (hP : X.ProjDimLE S P (n + 1)) : X.ProjDimLE S M n := fun x hx =>
  projDimLE_kernel (i x hx) (e x hx) (s x hx) (hN x hx) (hP x hx)

theorem cokernel (hM : X.ProjDimLE S M n) (hN : X.ProjDimLE S N (n + 1)) : X.ProjDimLE S P (n + 1) := fun x hx =>
  projDimLE_cokernel (i x hx) (e x hx) (s x hx) (hM x hx) (hN x hx)

omit i e s

theorem ker (hN : X.ProjDimLE S N n) (hP : X.ProjDimLE S P (n + 1)) (s : X.SurjOn S g) : X.ProjDimLE S g.ker n :=
  kernel (.of_injective g.ker.injective_subtype) (.of_exact g.exact_subtype_ker_map) s hN hP

theorem succ_iff [Module.Projective X.A N] (s : Function.Surjective g) : X.ProjDimLE S P (n + 1) ↔ X.ProjDimLE S g.ker n :=
  ⟨fun h => ker projDimLE_of_projective h (.of_surjective s), fun h =>
    cokernel (.of_injective g.ker.injective_subtype) (.of_exact g.exact_subtype_ker_map) (.of_surjective s) h projDimLE_of_projective⟩

theorem prod (h : X.ProjDimLE S M n) (h' : X.ProjDimLE S N n) : X.ProjDimLE S (M × N) n :=
  extension (.of_injective LinearMap.inl_injective) (.of_exact .inl_snd) (.of_surjective LinearMap.snd_surjective) h h'

theorem pow (h : X.ProjDimLE S M n) : ∀ r, X.ProjDimLE S (Fin r → M) n
  | 0 => projDimLE_of_projective
  | r + 1 => (h.prod (h.pow r)).of_equiv (Fin.consLinearEquiv X.A fun _ : Fin (r + 1) => M)

theorem tensor [Module.Finite X.A N] (h : X.ProjDimLE S M n) (h' : X.FlatOn S N) : X.ProjDimLE S (M ⊗[X.A] N) n :=
  projDimLE_of_points fun _ hx => (h'.exists_isoOn hx).elim fun _ i => (i.lTensor M).projDimLE_iff.1 <|
    ((h.mono (by simpa) le_rfl).pow _).of_equiv (finsuppScalarRight X.A X.A M _ ≪≫ₗ Finsupp.linearEquivFunOnFinite ..).symm

theorem generise (h : X.ProjDimLE S M n) (l : ∀ x ∈ T, ∃ y ∈ S, x ≤ y) : X.ProjDimLE T M n := by
  induction n generalizing M with
  | succ n ih => rw [succ_iff (Finsupp.linearCombination_id_surjective X.A M)] at h ⊢; exact ih h
  | zero =>
    intro x hx
    obtain ⟨y, hy, l⟩ := l x hx
    have l : y.ideal.primeCompl ≤ x.ideal.primeCompl := fun _ n m => n (l m)
    let _ := IsLocalization.localizationAlgebraOfSubmonoidLe y.Ring x.Ring _ _ l
    have := IsLocalization.localization_isScalarTower_of_submonoid_le y.Ring x.Ring _ _ l
    have := projDimLE_zero_iff₂.1 ((projDimLE_congr (LocalizedModule.equivTensorProduct _ M)).1 (h y hy))
    exact projDimLE_zero_iff₂.2 (.of_equiv (AlgebraTensorModule.cancelBaseChange X.A y.Ring x.Ring x.Ring M ≪≫ₗ (LocalizedModule.equivTensorProduct _ M).symm))

end ProjDimLE

theorem Bundle.perfect (h : X.Bundle M) : X.Perfect M := have := h.finite; ⟨this, 0, projDimLE_zero_iff.2 h.flat⟩

namespace Perfect

theorem of_isoOn [Module.Finite X.A N] (h : X.Perfect M) (i : X.IsoOn .univ f) : X.Perfect N := ⟨‹_›, h.bounded.imp fun _ => i.projDimLE_iff.1⟩
theorem of_equiv (h : X.Perfect M) (e : M ≃ₗ[X.A] N) : X.Perfect N := 
  have := h.finite; have := Module.Finite.equiv e; h.of_isoOn (.of_bijective (f := e.1) e.bijective)

theorem exists_bound (h : X.Perfect M) (h' : X.Perfect N) : ∃ n, X.ProjDimLE .univ M n ∧ X.ProjDimLE .univ N n :=
  h.bounded.elim fun m p => h'.bounded.elim fun n q => ⟨max m n, p.mono le_rfl (by simp), q.mono le_rfl (by simp)⟩

theorem prod (h : X.Perfect M) (h' : X.Perfect N) : X.Perfect (M × N) :=
  have := h.finite; have := h'.finite; ⟨inferInstance, (h.exists_bound h').imp fun _ p => p.1.prod p.2⟩

theorem tensor (h : X.Perfect M) (h' : X.Bundle N) : X.Perfect (M ⊗[X.A] N) :=
  have := h.finite; have := h'.finite; ⟨inferInstance, h.bounded.imp fun _ p => p.tensor h'.flat⟩

variable (i : X.InjOn .univ f) (e : X.ExactOn .univ f g) (s : X.SurjOn .univ g)
include i e s

theorem extension [Module.Finite X.A N] (hM : X.Perfect M) (hP : X.Perfect P) : X.Perfect N :=
  ⟨‹_›, (hM.exists_bound hP).imp fun _ p => .extension i e s p.1 p.2⟩

theorem kernel [Module.Finite X.A M] (hN : X.Perfect N) (hP : X.Perfect P) : X.Perfect M :=
  ⟨‹_›, (hN.exists_bound hP).imp fun n p => .kernel i e s p.1 (p.2.mono le_rfl n.le_succ)⟩

theorem cokernel [Module.Finite X.A P] (hM : X.Perfect M) (hN : X.Perfect N) : X.Perfect P :=
  (hM.exists_bound hN).elim fun n p => ⟨‹_›, _, .cokernel i e s p.1 (p.2.mono le_rfl n.le_succ)⟩

end Perfect

variable [IsNoetherianRing X.A]

theorem isOpen_projDimLE [Module.Finite X.A M] : IsOpen {x : X.Point | X.ProjDimLE {x} M n} := by
  induction n generalizing M with
  | zero => simpa [projDimLE_zero_iff, FlatOn] using isOpen_flat (X := X) (M := M)
  | succ n ih =>
    obtain ⟨r, u, s⟩ := Module.Finite.exists_fin' X.A M
    simpa only [ProjDimLE.succ_iff s] using ih (M := u.ker)

theorem perfect_of_forall [Module.Finite X.A M] (h : ∀ x ∈ X.supp M, ∃ n, X.ProjDimLE {x} M n) : X.Perfect M := by
  refine ⟨‹_›, (isCompact_univ.elim_directed_cover (fun n => {x : X.Point | X.ProjDimLE {x} M n}) (fun _ => isOpen_projDimLE) (fun x _ => ?_)
    (Monotone.directed_le fun _ _ l _ p => ProjDimLE.mono p le_rfl l)).imp fun _ => projDimLE_of_points⟩
  by_cases m : x ∈ X.supp M
  exacts [Set.mem_iUnion.2 (h x m), Set.mem_iUnion.2 ⟨0, projDimLE_of_supp fun y e => (m (e.1 ▸ e.2)).elim⟩]

theorem ProjDimLE.flatOn_range {F : ℕ → Type} [∀ i, AddCommGroup (F i)] [∀ i, Module X.A (F i)] [∀ i, Module.Finite X.A (F i)]
    (h : X.ProjDimLE S M (n + 1)) (hF : ∀ i, X.FlatOn S (F i)) {u : F 0 →ₗ[X.A] M} {d : ∀ i, F (i + 1) →ₗ[X.A] F i} (s : X.SurjOn S u)
    (e₀ : X.ExactOn S (d 0) u) (e : ∀ i, X.ExactOn S (d (i + 1)) (d i)) (l : n ≤ m) : X.FlatOn S (d m).range := by
  have z (i n) : X.ProjDimLE S (F i) n := (projDimLE_zero_iff.2 (hF i)).mono le_rfl n.zero_le
  have su (i) := SurjOn.of_surjective (S := S) (d i).surjective_rangeRestrict
  have inj (i) := InjOn.of_injective (S := S) (d i).range.injective_subtype
  have : ∀ m, X.ProjDimLE S (d m).range (n - m) := fun m => by
    induction m with
    | zero => exact .kernel (inj 0) ((su 0).exactOn_comp.1 e₀) s (z _ _) h
    | succ m ih =>
      refine .kernel (inj (m + 1)) ?_ (su m) (z _ _) (ih.mono le_rfl (by omega))
      rw [← (su (m + 1)).exactOn_comp, ← (inj m).exactOn_comp]
      exact e m
  exact projDimLE_zero_iff.1 ((this m).mono le_rfl (by omega))

omit [IsNoetherianRing X.A] in
theorem Point.projDimLE_ofList {x : X.Point} {l : List X.A} (h : RingTheory.Sequence.IsWeaklyRegular x.Ring l) :
    X.ProjDimLE {x} (X.A ⧸ Ideal.ofList l) l.length := by
  induction l using List.reverseRec with
  | nil => exact projDimLE_of_projective.of_equiv (Submodule.quotEquivOfEqBot _ Ideal.ofList_nil).symm
  | append_singleton l s ih =>
    obtain ⟨h, r⟩ := Point.regular_concat.1 h
    rw [List.length_append, Ideal.ofList_append, Ideal.ofList_singleton, sup_comm]
    have su := (Submodule.mkQ_surjective (Ideal.ofList l))
    refine .cokernel (f := .lsmul X.A _ s) (injOn_point.2 (su.forall.2 fun a => ?_)) (.of_exact (su.forall.2 fun a => ?_))
      (.of_surjective (Submodule.factor_surjective le_sup_right)) (ih h) ((ih h).mono le_rfl (by simp))
    · simp only [LinearMap.lsmul_apply, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact r a
    · simp only [Submodule.factor_mk, Set.mem_range, su.exists]
      simp only [LinearMap.lsmul_apply, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.eq',
        Ideal.mem_span_singleton_sup, ← eq_neg_add_iff_add_eq, exists_eq_right, smul_eq_mul, mul_comm]

omit [IsNoetherianRing X.A] in
theorem Point.Equations.projDimLE {x : X.Point} {J : Ideal X.A} {l : List X.Form} (h : x.Equations J l) : X.ProjDimLE {x} (X.A ⧸ J) l.length := by
  refine (IsoOn.mk (injOn_point.2 ?_) (.of_surjective (Submodule.factor_surjective h.le))).projDimLE_iff.1 (by simpa using x.projDimLE_ofList h.regular)
  rintro ⟨a⟩ z
  exact (h.span a (Ideal.Quotient.eq_zero_iff_mem.1 z)).imp fun _ e => ⟨e.1, Ideal.Quotient.eq_zero_iff_mem.2 e.2⟩

omit [IsNoetherianRing X.A] in
theorem IsLocalCompleteIntersectionOf.projDimLE {J : Ideal X.A} {c : ℕ} (h : X.IsLocalCompleteIntersectionOf J c) : X.ProjDimLE S (X.A ⧸ J) c :=
  projDimLE_of_supp <| projDimLE_of_points fun x m => (h x (supp_quot_ring.le m.2)).elim fun _ e => e.2 ▸ e.1.projDimLE

theorem RegularSeq.perfect {l : List X.A} (h : X.RegularSeq X.A l) : X.Perfect (X.A ⧸ Ideal.ofList l) :=
  perfect_of_forall fun x m => ⟨_, x.projDimLE_ofList (h x (supp_quot_ring.le m))⟩

theorem IsLocalCompleteIntersection.perfect {J : Ideal X.A} (h : X.IsLocalCompleteIntersection J) : X.Perfect (X.A ⧸ J) :=
  perfect_of_forall fun x m => (h x (supp_quot_ring.le m)).elim fun _ e => ⟨_, e.projDimLE⟩

theorem Perfect.trans {J : Ideal X.A} [X.Homog J] (h : X.Perfect (X.A ⧸ J)) [Module (X.cut J).A M] [IsScalarTower X.A (X.cut J).A M]
    (h' : (X.cut J).Perfect M) : X.Perfect M := by
  obtain ⟨c, h⟩ := h.bounded
  obtain ⟨fin, n, p⟩ := h'
  refine ⟨.trans (X.cut J).A M, c + n, ?_⟩
  replace h : X.ProjDimLE .univ (X.cut J).A c := h
  induction n generalizing M with
  | zero =>
    refine projDimLE_of_supp (projDimLE_of_points fun x m => ?_)
    obtain ⟨y, rfl⟩ := (range_pt_cut (X := X) (I := J)).ge <| supp_subset_zeros (fun a m => Module.mem_annihilator.2 fun v => by
      rw [← algebraMap_smul (X.cut J).A, show algebraMap X.A (X.cut J).A a = 0 from Ideal.Quotient.eq_zero_iff_mem.2 m, zero_smul]) m.2
    obtain ⟨u, i⟩ := (projDimLE_zero_iff.1 p).exists_isoOn (x := y) trivial
    have e (P : (X.cut J).A → Prop) : (∃ b ∉ y.ideal, P b) ↔ ∃ a ∉ ((X.cutMap J).pt y).ideal, P (algebraMap _ _ a) := by
      rw [ideal_pt_cut]; exact Ideal.Quotient.mk_surjective.exists
    have : X.IsoOn {(X.cutMap J).pt y} (u.restrictScalars X.A) := by
      simpa only [isoOn_iff, injOn_point, surjOn_point, e, algebraMap_smul, LinearMap.restrictScalars_apply] using i
    exact this.projDimLE_iff.1 (((h.mono le_top le_rfl).pow _).of_equiv (Finsupp.linearEquivFunOnFinite ..).symm)
  | succ n ih =>
    obtain ⟨r, u, s⟩ := Module.Finite.exists_fin' (X.cut J).A M
    have : IsNoetherianRing (X.cut J).A := inferInstanceAs (IsNoetherianRing (X.A ⧸ J))
    exact .cokernel (f := u.ker.subtype.restrictScalars X.A) (g := u.restrictScalars X.A) (.of_injective u.ker.injective_subtype)
      (.of_exact u.exact_subtype_ker_map) (.of_surjective s) (ih inferInstance ((ProjDimLE.succ_iff s).1 p)) ((h.mono le_rfl (c.le_add_right (n + 1))).pow r)

theorem IsLocalCompleteIntersection.cut {J : Ideal X.A} [X.Homog J] (h : X.IsLocalCompleteIntersection J) (t : X.Form) (ht : t.val ∈ J)
    (n : ∀ x ∈ X.zeros J, ∀ b ∉ x.ideal, b * t.val ∉ x.ideal * J) : (X.cut (.span {t.val})).IsLocalCompleteIntersection (J.map (X.cutMap _).ring) := fun y hy => by
  have hx := (Map.le_pt _).2 hy
  obtain ⟨l, e⟩ := h _ hx
  obtain ⟨l, e, -⟩ := e.exchange hx ht (n _ hx)
  exact ⟨_, e.cut⟩

theorem IsLocalCompleteIntersectionOf.cut {J : Ideal X.A} [X.Homog J] {c : ℕ} (h : X.IsLocalCompleteIntersectionOf J c) (t : X.Form) (ht : t.val ∈ J)
    (n : ∀ x ∈ X.zeros J, ∀ b ∉ x.ideal, b * t.val ∉ x.ideal * J) : (X.cut (.span {t.val})).IsLocalCompleteIntersectionOf (J.map (X.cutMap _).ring) (c - 1) := fun y hy => by
  have hx := (Map.le_pt _).2 hy
  obtain ⟨l, e, rfl⟩ := h _ hx
  obtain ⟨l, e, p⟩ := e.exchange hx ht (n _ hx)
  exact ⟨_, e.cut, by simp [← p]⟩

omit [IsNoetherianRing X.A] in
theorem Point.Equations.flat_pow {J : Ideal X.A} [X.Homog J] {y : (X.cut J).Point} {l : List X.Form} (h : ((X.cutMap J).pt y).Equations J l) (n : ℕ) :
    Module.Flat y.Ring (y.Stalk ((X.cutMap J).Pull ↥(J ^ n))) ∧ y.freeRank ((X.cutMap J).Pull ↥(J ^ n)) = (l.length + n - 1).choose n :=
  h.flat_pull (X.cutMap J) (ideal_pt_cut (y := y)).ge (fun _ => Ideal.Quotient.eq_zero_iff_mem.2) n

theorem IsLocalCompleteIntersection.bundle_pow {J : Ideal X.A} [X.Homog J] (h : X.IsLocalCompleteIntersection J) (n : ℕ) : (X.cut J).Bundle ((X.cutMap J).pull (X.O.sub (J ^ n))) :=
  ⟨inferInstance, fun y _ => (h _ ((X.range_pt_cut J).le ⟨y, rfl⟩)).elim fun _ e => (e.flat_pow n).1⟩

theorem IsLocalCompleteIntersectionOf.bundle_pow {J : Ideal X.A} [X.Homog J] {c : ℕ} (h : X.IsLocalCompleteIntersectionOf J c) (n : ℕ) :
    (X.cut J).BundleOfRank ((X.cutMap J).pull (X.O.sub (J ^ n))) ((c + n - 1).choose n) :=
  ⟨h.isLocalCompleteIntersection₂.bundle_pow n, fun y => (h _ ((X.range_pt_cut J).le ⟨y, rfl⟩)).elim fun _ e => e.2 ▸ (e.1.flat_pow n).2⟩

theorem IsLocalCompleteIntersectionOf.conormal {J : Ideal X.A} [X.Homog J] {c : ℕ} (h : X.IsLocalCompleteIntersectionOf J c) : (X.cut J).BundleOfRank (X.conormal J) c := by
  have : (X.cut J).BundleOfRank ((X.cutMap J).Pull ↥(J ^ 1)) _ := h.bundle_pow 1
  rwa [pow_one, Nat.choose_one_right] at this

end RamanujanBound.Variety
