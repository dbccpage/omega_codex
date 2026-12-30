import Gln.GaussianModel.Varieties.CycleClasses.Truncation
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianVarieties.Class
open Filter GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Function CategoryTheory Limits Family Cut HomologicalComplex

variable {R : Type} {I : Type*} [OpField R] [Algebra Qbar R] {X : Variety Qbar}

section
variable {A B C : X.Rep R} (K : CochainComplex (X.Rep R) ℤ) {K₁ K₂ K₃ : CochainComplex (X.Rep R) ℤ} (n : ℤ) {p : ℤ}

private def IsSeq (u : A ⟶ B) (v : B ⟶ C) : Prop := Injective u.hom ∧ Exact u.hom v.hom ∧ Surjective v.hom

private theorem isSeq_zero (u : A ⟶ B) (v : B ⟶ C) (_ : Subsingleton A) (_ : Subsingleton B) (_ : Subsingleton C) : IsSeq u v :=
  ⟨injective_of_subsingleton _, fun _ => iff_of_true (Subsingleton.elim ..) ⟨0, Subsingleton.elim ..⟩, surjective_to_subsingleton _⟩

private def above (n p : ℤ) (A : X.Rep R) : A ⟶ A := if n ≤ p then 0 else 𝟙 A

private theorem above_eq {n} {m : A} : above n p A m = 0 ↔ (p < n → m = 0) := by by_cases h : n ≤ p <;> simp [above, ← not_le, h]

def trunc : CochainComplex (X.Rep R) ℤ where
  X p := Rep.ker (above n p (K.X p))
  d p q := Variety.Rep.lift (Rep.fromKer _ ≫ K.d p q) fun m => above_eq.2 fun l => by
    by_cases h : p + 1 = q
    exacts [(congrArg _ (above_eq.1 m.2 (by omega))).trans (K.d p q).hom.map_zero, congr($(K.shape p q h).hom m.1)]
  shape p q h := Variety.Rep.hom_ext fun m => Subtype.ext congr($(K.shape p q h).hom m.1)
  d_comp_d' p q r _ _ := Variety.Rep.hom_ext fun m => Subtype.ext congr($(K.d_comp_d p q r).hom m.1)

def fromTrunc : trunc K n ⟶ K := ⟨fun _ => Rep.fromKer _, fun _ _ _ => rfl⟩

def truncMap (u : K₁ ⟶ K₂) : trunc K₁ n ⟶ trunc K₂ n :=
  ⟨fun p => Variety.Rep.lift (Rep.fromKer _ ≫ u.f p) fun m => above_eq.2 fun l => (congrArg _ (above_eq.1 m.2 l)).trans (u.f p).hom.map_zero,
    fun p q _ => Variety.Rep.hom_ext fun m => Subtype.ext congr($(u.comm p q).hom m.1)⟩

variable {n}

theorem bijective_fromTrunc (l : n ≤ p) : Bijective ((fromTrunc K n).f p).hom := ⟨Subtype.val_injective, fun m => ⟨⟨m, above_eq.2 fun _ => by omega⟩, rfl⟩⟩

theorem subsingleton_trunc (l : p < n) : Subsingleton ((trunc K n).X p) := ⟨fun a b => Subtype.ext ((above_eq.1 a.2 l).trans (above_eq.1 b.2 l).symm)⟩

theorem isIso_fromTrunc (l : n < p) : IsIso (homologyMap (fromTrunc K n) p) := by
  have k (q) (l : n ≤ q) : IsIso ((fromTrunc K n).f q) := (Rep.isoOfBijective _ (bijective_fromTrunc K l)).isIso_hom
  rw [← quasiIsoAt_iff_isIso_homologyMap, quasiIsoAt_iff' _ (p - 1) p (p + 1) (by simp) (by simp)]
  have := @ShortComplex.isIso_of_isIso _ _ _ _ _ ((shortComplexFunctor' _ _ (p - 1) p (p + 1)).map (fromTrunc K n)) (k _ (by omega)) (k _ l.le) (k _ (by omega))
  infer_instance

variable (T : ChainComplex (X.Rep R) ℕ) {T₁ T₂ T₃ : ChainComplex (X.Rep R) ℕ} (n : ℕ)

def start : CochainComplex (X.Rep R) ℤ := trunc (T.extend ComplexShape.embeddingDownNat) (-n)

theorem isExt_start [X.Projective] (u : T₁ ⟶ T₂) (v : T₂ ⟶ T₃) (h : ∀ p, Injective (u.f p).hom ∧ Exact (u.f p).hom (v.f p).hom ∧ Surjective (v.f p).hom) :
    IsExt ((Cx.Q X R).obj (start T₁ n)) ((Cx.Q X R).obj (start T₂ n)) ((Cx.Q X R).obj (start T₃ n)) := by
  have z := isZero_rep.1 (isZero_zero (X.Rep R))
  have a : ∀ i, IsSeq (extend.mapX u i) (extend.mapX v i) := Option.rec (isSeq_zero _ _ z z z) h
  have b (p) : IsSeq ((truncMap (-n) (extendMap u ComplexShape.embeddingDownNat)).f p) ((truncMap (-n) (extendMap v ComplexShape.embeddingDownNat)).f p) := by
    obtain l | l := lt_or_ge p (-n)
    · exact isSeq_zero _ _ (subsingleton_trunc _ l) (subsingleton_trunc _ l) (subsingleton_trunc _ l)
    obtain ⟨i, e, s⟩ := a (ComplexShape.embeddingDownNat.r p)
    have k {A : X.Rep R} (m : A) : above (-n) p A m = 0 := above_eq.2 fun _ => by omega
    exact ⟨fun _ _ h => Subtype.ext (i congr(($h).1)), fun m => Subtype.ext_iff.trans ((e m.1).trans
      ⟨fun ⟨a, h⟩ => ⟨⟨a, k a⟩, Subtype.ext h⟩, fun ⟨a, h⟩ => ⟨a.1, congr(($h).1)⟩⟩), fun m => have ⟨a, h⟩ := s m.1; ⟨⟨a, k a⟩, Subtype.ext h⟩⟩
  exact (Derived.isTri_Q _ (S := ⟨truncMap (-n) (extendMap u ComplexShape.embeddingDownNat), truncMap (-n) (extendMap v ComplexShape.embeddingDownNat),
    hom_ext (_ ≫ _) 0 fun p => Variety.Rep.hom_ext (b p).2.1.apply_apply_eq_zero⟩)
    (shortExact_of_degreewise_shortExact _ fun p => (shortExact_rep _).2 (b p))).isExt

theorem isZero_start (l : 0 < p ∨ p < -n) : IsZero ((start T n).X p) := isZero_rep.2 <| l.elim (fun l =>
  have := isZero_rep.1 (T.isZero_extend_X ComplexShape.embeddingDownNat p fun _ => by simp; omega)
  Subtype.val_injective.subsingleton) (subsingleton_trunc _)

theorem start_induction {P : X.Rep R → Prop} (null : ∀ A : X.Rep R, Subsingleton A → P A) (iso : ∀ A q, (A ≅ T.X q) → P A) (p) : P ((start T n).X p) := by
  by_cases l : 0 < p ∨ p < -n
  · exact null _ (isZero_rep.1 (isZero_start T n l))
  · exact iso _ (-p).toNat (Rep.isoOfBijective _ (bijective_fromTrunc _ (by omega)) ≪≫ T.extendXIso _ (by simp; omega))

def startIso {q : ℕ} (l : q < n) (e : -q = p) : (start T n).homology p ≅ T.homology q :=
  have := isIso_fromTrunc (T.extend ComplexShape.embeddingDownNat) (n := -n) (p := p) (by omega)
  asIso (homologyMap (fromTrunc (T.extend ComplexShape.embeddingDownNat) (-n)) p) ≪≫ T.extendHomologyIso _ e

instance [h : ∀ p, Spaced (T.X p)] : Spaced ((start T n).X p) := start_induction T n
  (fun _ _ => ⟨fun _ => .of_subsingleton Rep.Part.val_injective.subsingleton⟩) (fun _ q e => ⟨fun g => ((h q).out g).congr (Rep.partEquiv e g).symm⟩) p

theorem good_start {g} (h : ∀ q ≤ n, (T.X q).Good g) (p) : ((start T n).X p).Good g := by
  by_cases l : 0 < p ∨ p < -n
  · have := isZero_rep.1 (isZero_start T n l)
    exact (Mod.good_of_null fun m => Subsingleton.elim 0 m ▸ zero_mem _).2 (Subsingleton.elim ..)
  · exact (Mod.good_congr _ (Rep.bijective_iso (Rep.isoOfBijective _ (bijective_fromTrunc _ (by omega)) ≪≫
      T.extendXIso ComplexShape.embeddingDownNat (i := (-p).toNat) (by simp; omega)))).2 (h _ (by omega))

theorem isFin_start [X.Projective] (h : ∀ q, (T.X q).IsSheaf) : isFin _ ((Cx.Q X R).obj (start T n)) :=
  OfSheaves.isFin ⟨start_induction T n (fun _ _ => Rep.isSheaf_of_null fun m => Subsingleton.elim 0 m ▸ zero_mem _) fun _ q e => (Rep.like_of_iso e.symm).isSheaf (h q),
    n, fun _ _ => isZero_start T n (by grind)⟩

end

section
variable {σ : Type} {z : (X.prod X).System σ} {tw : ℕ → ℤ} (L : Jets.Cx z.scale tw) (M : X.Rep R) {A B : X.Rep R}

def chain : ChainComplex (X.Rep R) ℕ := .of (fun p => (term (M.pull (X.fst X)) L (p + 1)).push (X.snd X)) (fun p => Rep.pushMap (step _ L (p + 1)) _) fun _ =>
  ((repPushforwardFunctor R (X.snd X)).map_comp ..).symm.trans ((congrArg _ (Variety.Rep.hom_ext (step_step _ L))).trans ((repPushforwardFunctor R (X.snd X)).map_zero ..))

def chainMap (u : A ⟶ B) : chain L A ⟶ chain L B := ⟨fun p => Rep.pushMap (termMap L (Rep.pullMap u _) (p + 1)) _, by
  rintro _ p rfl
  simp only [chain, ChainComplex.of_d]
  exact ((repPushforwardFunctor R (X.snd X)).map_comp ..).symm.trans ((congrArg _ (Variety.Rep.hom_ext (step_termMap L _))).trans ((repPushforwardFunctor R (X.snd X)).map_comp ..))⟩

def chainIso (p : ℕ) : (chain L M).opcycles p ≅ (syz (M.pull (X.fst X)) L (p + 1)).push (X.snd X) := by
  have e : Exact ((chain L M).d (p + 1) p).hom (Rep.pushMap (Rep.toCoker (step (M.pull (X.fst X)) L (p + 1))) (X.snd X)).hom := by
    simp only [chain, ChainComplex.of_d]; exact (X.snd X).pushMap_exact (LinearMap.exact_map_mkQ_range _)
  have := (epi_rep (Rep.pushMap (Rep.toCoker (step (M.pull (X.fst X)) L (p + 1))) (X.snd X))).2 ((X.snd X).pushMap_surjective (Submodule.mkQ_surjective _))
  exact ((chain L M).opcyclesIsCokernel (p + 1) p (by simp)).coconePointUniqueUpToIso ((exact_rep ⟨_, _, Variety.Rep.hom_ext e.apply_apply_eq_zero⟩).2 e).gIsCokernel

theorem dim_congr (e : A ≅ B) (g) : dim A g = dim B g := realModuleDim_congr (Rep.partEquiv e g)

instance {S} [Embedded X S] [Spaced M] (p) : Spaced ((chain L M).X p) := inferInstanceAs (Spaced ((term (M.pull (X.fst X)) L (p + 1)).push (X.snd X)))

theorem dim_chain {S} [Embedded X S] [Spaced M] (q g) : dim ((chain L M).homology (q + 1)) g = dim ((Rep.ker (toTerm (M.pull (X.fst X)) L (q + 1))).push (X.snd X)) g := by
  have k (N : (X.prod X).Rep R) [Spaced N] : dim ((Rep.ker (toTerm N L (q + 1))).push (X.snd X)) g =
      dim ((syz N L (q + 1 + 1)).push (X.snd X)) g - dim ((term N L (q + 1)).push (X.snd X)) g + dim ((syz N L (q + 1)).push (X.snd X)) g := by
    rw [dim_push, dim_push, dim_push, dim_push]
    exact dim_ker_of_exact (v := Rep.toCoker (step N L (q + 1))) ⟨(Submodule.mkQ_surjective _).comp_exact_iff_exact.1 (LinearMap.exact_map_mkQ_range (step N L (q + 1)).hom),
      Submodule.mkQ_surjective _⟩ _
  rw [dim_homology _ (q := q) (by simp), dim_ker_of_exact (exact_from _ (by simp)), dim_congr (chainIso L M _), dim_congr (chainIso L M q)]
  exact (k _).symm

end

variable {S : Blocks} [e : Embedded X S] {s : Stages S I} {o : Order I} {M : Family X R I} {N : I → ℝ}

namespace Kernel
variable (K : Kernel X s N) (n : ℕ)

abbrev complex (i : I) (M : X.Rep R) : Cx X R := (Cx.Q X R).obj (start (chain (K.cx i) M) n)

variable (M) in
theorem fin (i) : isFin _ (K.complex n i (M i)) := isFin_start _ n fun q => (K.free_honest_axes (M := M) (q + 1)).isSheaf s.ample i

variable (M) in
theorem good : ∀ᶠ j : ℤ in atTop, ∀ i p, ((start (chain (K.cx i) (M i)) n).X p).Good (j • (s.axes X i).deg) :=
  ((eventually_all_finset (.Iic n)).2 fun q _ => K.free_honest_axes (M := M) (q + 1)).mono fun _ h i => good_start _ n fun q l => h q (by simpa) i

theorem faint (h : ∀ q < n, (K.homology M (q + 1)).Small o (s.axes X)) (p : ℤ) (a : p < 0) (b : -n < p) : Faint o (s.axes X) (fun i => K.complex n i (M i)) p := by
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, -(q + 1 : ℕ) = p := ⟨(-p - 1).toNat, by omega⟩
  refine ((h q (by omega)).and (K.good M n)).mono fun j h => Order.le _ h.1 fun i => ?_
  exact ((Class.toReal_hl_eq_dim_homology (h.2 i) _).trans ((dim_congr (startIso (chain (K.cx i) (M i)) n (q := q + 1) (by omega) rfl) _).trans (dim_chain ..))).le

theorem near (M : Family X R I) : Near o (s.axes X) (sections (fun i => K.complex (n + 1) i (M i)) (K.fin M _)) (K.conv M) :=
  (near_sections _ _ (K.good M _)).symm.trans (.of_bijective (fun i =>
    (startIso (chain (K.cx i) (M i)) _ n.succ_pos rfl ≪≫ ChainComplex.isoHomologyι₀ _ ≪≫ chainIso _ _ 0).hom) fun _ => Rep.bijective_iso _)

theorem isExt {A B C : X.Rep R} (t : Seq A B C) (i) : IsExt (K.complex n i A) (K.complex n i B) (K.complex n i C) := by
  obtain ⟨u, v, a, b, c⟩ := t
  refine isExt_start n (chainMap _ u) (chainMap _ v) fun p => ⟨(X.snd X).pushMap_injective ((X.fst X).pullLin_injective (flat_fst X X) a).comp_left, ?_⟩
  exact (termMap_exact (K.cx i) (u := Rep.pullMap u _) (v := Rep.pullMap v _) ((X.fst X).pullLin_exact b c) ((X.fst X).pullLin_surjective c) _).imp
    (X.snd X).pushMap_exact (X.snd X).pushMap_surjective

abbrev comap {J : Type*} (f : J → I) : Kernel X (s.comap f) (N ∘ f) :=
  ⟨fun j => K.pos (f j), fun j => K.cx (f j), fun j => K.split (f j), fun p => (K.card_le p).imp fun _ h => ⟨h.1, fun j => h.2 (f j)⟩, fun j => K.sheaf (f j), fun j => K.bundle (f j), fun j => K.presents (f j)⟩

variable (X R) in
def cutAt : ℕ := 2 * truncationMargin R X + S.width + 2

def round (i : I) (M : X.Rep R) : ClassSpace X R := (top (s.u i) (-cutAt R X) (K.complex (6 * cutAt R X + 1) i M)).cl

variable (o M) in
def Resolves : Prop := ∀ q < 6 * cutAt R X + 1, (K.homology M (q + 1)).Small (o.times N) (s.axes X)

theorem resolves (h : M.Regular o (s.axes X)) : ∀ᶠ g in atTop, K.Resolves o (M.twist (s.axes X) g) :=
  ((eventually_all_finset (.range _)).2 fun q _ => K.small_homology h (q + 1)).mono fun _ h q l => h q (Finset.mem_range.2 l)

variable {K} in
theorem Resolves.cuts (h : K.Resolves o M) (q : ℤ) (l : -5 * cutAt R X ≤ q ∧ q ≤ -cutAt R X) : Cuts s (o.times N)
    (fun i => K.complex (6 * cutAt R X + 1) i (M i)) (fun i => top (s.u i) q (K.complex (6 * cutAt R X + 1) i (M i))) (q - truncationMargin R X) (q + truncationMargin R X) :=
  have : cutAt R X = 2 * truncationMargin R X + S.width + 2 := rfl
  cuts_top (K.fin M _) (by omega) fun p a b => K.faint _ h p a (by omega)

variable {K} in
theorem Resolves.res (h : K.Resolves o M) :
    ∃ A, Res (o.times N) (s.axes X) (cutAt R X + truncationMargin R X + 1) A (fun i => K.round i (M i)) ∧ Near (o.times N) (s.axes X) A (K.conv M) := by
  have : cutAt R X = 2 * truncationMargin R X + S.width + 2 := rfl
  replace h := h.cuts (-cutAt R X) (by omega)
  rw [show (-cutAt R X - truncationMargin R X : ℤ) = -(cutAt R X + truncationMargin R X : ℕ) by omega] at h
  refine (h.res (by omega) (K.fin M _) ((K.good M (6 * cutAt R X + 1)).mono fun j h i p l => ?_)).imp fun _ r => ⟨r.1, r.2.trans (K.near _ M)⟩
  have k {A : X.Rep R} (z : IsZero A) (g) : moduleLength R (A.Part g) = 0 := by
    have := isZero_rep.1 z
    have := (Rep.Part.val_injective (E := A) (g := g)).subsingleton
    simp
  exact (Cx.cohomologyLength_eq_length_homology (h i) p).trans (k (ExactAt.isZero_homology (.of_isZero (isZero_start _ _ (.inl l)))) _)

theorem res_round (h : M.Regular o (s.axes X)) : ∀ᶠ g in atTop, ∃ A, Res (o.times N) (s.axes X) (cutAt R X + truncationMargin R X + 1) A
    (fun i => K.round i (M.twist (s.axes X) g i)) ∧ Near (o.times N) (s.axes X) A (K.conv (M.twist (s.axes X) g)) := (K.resolves h).mono fun _ => Resolves.res

theorem round_add [IsHard (lin R)] [AlgClosed R] {A B C : Family X R I} (t : ∀ i, Seq (A i) (B i) (C i)) (a : A.Regular o (s.axes X)) (c : C.Regular o (s.axes X)) :
    ∀ᶠ g in atTop, o.times N fun i => e.norm R (s.u i)
      (K.round i (B.twist (s.axes X) g i) - (K.round i (A.twist (s.axes X) g i) + K.round i (C.twist (s.axes X) g i))) := by
  have : cutAt R X = 2 * truncationMargin R X + S.width + 2 := rfl
  filter_upwards [K.resolves a, K.resolves (.middle t a c), K.resolves c] with g hA hB hC
  replace hA := hA.cuts; replace hB := hB.cuts; replace hC := hC.cuts
  unfold round
  generalize cutAt R X = d at *
  obtain ⟨E, h, eq⟩ := (hA (-2 * d) (by omega)).extend (hC (-3 * d) (by omega)) (fun i => K.isExt _ (t i).twist i) (by omega)
  refine Order.le _ (Order.add _ (Order.add _ ((hA (-d) (by omega)).compare (hA (-2 * d) (by omega)) (by omega))
    ((hC (-d) (by omega)).compare (hC (-3 * d) (by omega)) (by omega))) ((hB (-d) (by omega)).compare h (by omega))) fun i => ?_
  refine le_trans (le_of_eq (congrArg _ ?_)) ((map_sub_le_add ..).trans (add_le_add_left (map_add_le_add (e.norm R _) ..) _))
  rw [eq]; abel

end Kernel

end GaussianVarieties.Class
