import Gln.GaussianModel.Ramanujan.Pairing.EulerCharacteristic

noncomputable section
namespace RamanujanBound.Pairing.Value
open CategoryTheory Limits Axes HomologicalComplex

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] {k : Type} [Field k] {X : Variety k} [Algebra X.A B] {J : Ideal X.A} {M N : GrMod 𝒜 (ModuleCat.{0} R)}
  {K L : GradedComplex 𝒜 R}

theorem kills_of_mono (h : Kills J N) (f : M ⟶ N) [Mono f] : Kills J M := fun a m t =>
  Tot.map_injective f (((lin X f).map_smul a t).trans ((h a m _).trans (map_zero _).symm))

theorem kills_of_epi (h : Kills J M) (f : M ⟶ N) [Epi f] : Kills J N := fun a m => (Tot.map_surjective f).forall.2 fun t =>
  ((lin X f).map_smul a t).symm.trans (by rw [h a m, map_zero])

theorem kills_biprod (h : Kills J M) (h' : Kills J N) : Kills J (M ⊞ N) := fun a m t => by
  have e : lin X biprod.inl (Tot.map (biprod.fst : M ⊞ N ⟶ _) t) + lin X biprod.inr (Tot.map (biprod.snd : M ⊞ N ⟶ _) t) = t := by
    simpa [-biprod.total] using congr(Tot.map $(biprod.total (X := M) (Y := N)) t)
  rw [← e, smul_add, ← (lin X biprod.inl).map_smul, ← (lin X biprod.inr).map_smul, h a m, h' a m]; simp

theorem kills_homology {n} (h : Kills J (K.X n)) : Kills J (K.homology n) := kills_of_epi (kills_of_mono h (K.iCycles n)) (K.homologyπ n)

theorem kills_single (h : Kills J M) (b n : ℤ) : Kills J (((single _ (.up ℤ) b).obj M).X n) := by
  obtain rfl | ne := eq_or_ne n b
  · exact kills_of_mono h (singleObjXSelf ..).hom
  · have := (isZero_single_obj_X (.up ℤ) b M n ne).mono (0 : _ ⟶ M)
    exact kills_of_mono h 0

variable [BigLength R] {β : 𝔸.Base X} {𝔅 : Type} [BooleanAlgebra 𝔅] (e : β.ColourSections J 𝔅) {x y : 𝔅 → ℝ}

variable (𝔸 R) in
abbrev sheaf := Serre.q (𝔸.negligible R)

structure Has (K : GradedComplex 𝒜 R) (x : 𝔅 → ℝ) : Prop where
  fin : 𝔸.FinOn J K
  eq : e.chi K = x

abbrev Has₀ (M : GrMod 𝒜 (ModuleCat.{0} R)) := Has e ((single _ (.up ℤ) 0).obj M)

variable {e}

theorem has_iff (f : K ⟶ L) (i : IsIso ((𝔸.Q R).map f)) (a : ∀ n, Kills J (K.X n)) (b : ∀ n, Kills J (L.X n)) : Has e K x ↔ Has e L x :=
  ⟨fun h => have l := ⟨b, h.1.fin.of_iso (asIso ((𝔸.Q R).map f))⟩; ⟨l, (e.chi_of_isIso h.1 l f i).symm.trans h.2⟩,
    fun h => have l := ⟨a, h.1.fin.of_iso (asIso ((𝔸.Q R).map f)).symm⟩; ⟨l, (e.chi_of_isIso l h.1 f i).trans h.2⟩⟩

theorem Has.of_iso (h : Has e K x) (i : K ≅ L) : Has e L x :=
  (has_iff i.hom inferInstance h.1.kills fun n => kills_of_epi (h.1.kills n) (i.hom.f n)).1 h

theorem Has.zero (a : ∀ n, Kills J (K.X n)) (z : IsZero ((𝔸.Q R).obj K)) : Has e K 0 :=
  have h : 𝔸.FinOn J K := ⟨a, .of_isZero z⟩
  ⟨h, funext fun c => abs_nonpos_iff.1 ((e.abs_chi_le h c).trans_eq (by rw [esize_eq_zero.2 z]; rfl))⟩

theorem Has.short {S : ShortComplex (GradedComplex 𝒜 R)} (s : ∀ n, 𝔸.Short (S.map (eval _ _ n))) (a : ∀ n, Kills J (S.X₁.X n)) (b : ∀ n, Kills J (S.X₂.X n))
    (c : Has e S.X₃ y) : Has e S.X₁ x ↔ Has e S.X₂ (x + y) :=
  have t := (𝔸.isTri_Q_of_short s).isExt
  ⟨fun h => have l := ⟨b, t.fin₂ h.1.fin c.1.fin⟩; ⟨l, h.2 ▸ c.2 ▸ e.chi_short s h.1 l c.1⟩,
    fun h => have l := ⟨a, t.fin₁ h.1.fin c.1.fin⟩; ⟨l, by simpa [h.2, c.2] using (e.chi_short s l h.1 c.1).symm⟩⟩

theorem short_of_shortExact {S : ShortComplex (GrMod 𝒜 (ModuleCat.{0} R))} (h : (S.map (sheaf 𝔸 R)).ShortExact) : 𝔸.Short S :=
  have : Mono ((sheaf 𝔸 R).map S.f) := h.mono_f
  have : Epi ((sheaf 𝔸 R).map S.g) := h.epi_g
  ⟨(Serre.isZero_q _).1 ((isZero_kernel_of_mono _).of_iso (PreservesKernel.iso _ S.f)),
    (Serre.isZero_q _).1 (((ShortComplex.exact_iff_isZero_homology _).1 h.exact).of_iso (S.mapHomologyIso _).symm),
    (Serre.isZero_q _).1 ((isZero_cokernel_of_epi _).of_iso (PreservesCokernel.iso _ S.g))⟩

theorem Has₀.kills (h : Has₀ e M x) : Kills J M := kills_of_epi (h.1.kills 0) (singleObjXSelf ..).hom

theorem Has₀.zero (a : Kills J M) (z : 𝔸.negligible R M) : Has₀ e M 0 := Has.zero (kills_single a 0) (isZero_of_iff.2 z)

theorem Has₀.short {S : ShortComplex (GrMod 𝒜 (ModuleCat.{0} R))} (s : 𝔸.Short S) (a : Kills J S.X₁) (b : Kills J S.X₂) (c : Has₀ e S.X₃ y) :
    Has₀ e S.X₁ x ↔ Has₀ e S.X₂ (x + y) := by
  refine Has.short (S := S.map (single _ (.up ℤ) 0)) (fun n => short_of_shortExact ?_) (kills_single a 0) (kills_single b 0) c
  obtain rfl | ne := eq_or_ne n 0
  · exact ShortComplex.shortExact_of_iso (S.mapNatIso (Functor.isoWhiskerRight (singleCompEvalIsoSelf _ (.up ℤ) 0) (sheaf 𝔸 R))).symm s.shortExact
  · have z M := (sheaf 𝔸 R).map_isZero (isZero_single_obj_X (.up ℤ) 0 M n ne)
    exact .mk' (ShortComplex.exact_of_isZero_X₂ _ (z _)) ((z _).mono _) ((z _).epi _)

theorem has₀_iff (f : M ⟶ N) [i : IsIso ((sheaf 𝔸 R).map f)] (a : Kills J M) (b : Kills J N) : Has₀ e M x ↔ Has₀ e N x :=
  has_iff _ ((isIso_of_iff f).2 ((Serre.isIso_q _ f).1 i)) (kills_single a 0) (kills_single b 0)

theorem Has₀.of_sheaf (h : Has₀ e M x) (b : Kills J N) (i : (sheaf 𝔸 R).obj M ≅ (sheaf 𝔸 R).obj N) : Has₀ e N x := by
  obtain ⟨φ, w⟩ := Localization.exists_rightFraction (sheaf 𝔸 R) (𝔸.negligible R).isoModSerre i.hom
  have hs := (Serre.isIso_q _ _).2 φ.hs
  have hf : IsIso ((sheaf 𝔸 R).map φ.f) := by rw [← φ.map_s_comp_map _ (Localization.inverts ..), ← w]; infer_instance
  let u := biprod.lift φ.s φ.f
  have key {P} (p : M ⊞ N ⟶ P) (j : IsIso ((sheaf 𝔸 R).map (u ≫ p))) (c : Kills J P) : Has₀ e (image u) x ↔ Has₀ e P x := by
    rw [← image.fac_assoc u, Functor.map_comp] at j
    have := mono_of_mono ((sheaf 𝔸 R).map (factorThruImage u)) ((sheaf 𝔸 R).map (image.ι u ≫ p))
    have := isIso_of_mono_of_epi ((sheaf 𝔸 R).map (factorThruImage u))
    have := IsIso.of_isIso_comp_left ((sheaf 𝔸 R).map (factorThruImage u)) ((sheaf 𝔸 R).map (image.ι u ≫ p))
    exact has₀_iff (image.ι u ≫ p) (kills_of_mono (kills_biprod h.kills b) (image.ι u)) c
  exact (key biprod.snd (by simpa [u]) b).1 ((key biprod.fst (by simpa [u]) h.kills).2 h)

theorem Has₀.of_iso (h : Has₀ e M x) (i : M ≅ N) : Has₀ e N x := Has.of_iso h (Functor.mapIso _ i)

theorem isIso_Q_of_forall (f : K ⟶ L) (h : ∀ j, QuasiIsoAt f j ∨ 𝔸.negligible R (K.homology j) ∧ 𝔸.negligible R (L.homology j)) :
    IsIso ((𝔸.Q R).map f) := (isIso_Q_iff f).2 fun j => (Serre.isIso_q _ _).1 <|
  (h j).elim (fun _ => inferInstance) fun z => ((Serre.isZero_q _).2 z.1).isIso ((Serre.isZero_q _).2 z.2) _

theorem Has₀.concentrated {b : ℤ} (h : Has₀ e (K.homology b) x) (a : ∀ n, Kills J (K.X n)) (z : ∀ j ≠ b, 𝔸.negligible R (K.homology j)) :
    Has e K ((-1 : ℝ) ^ (-b) • x) := by
  let L := K.truncLE b
  have : Mono (K.ιTruncLE b) := (K.shortComplexTruncLE_shortExact b).mono_f
  have : Epi (L.πTruncGE b) := inferInstanceAs (Epi (πTruncGE ..))
  have a' n : Kills J (L.X n) := kills_of_mono (a n) ((K.ιTruncLE b).f n)
  have top j (l : b < j) : 𝔸.negligible R (L.homology j) := ObjectProperty.prop_of_isZero _ (L.exactAt_of_isLE b j l).isZero_homology
  rw [← has_iff (K.ιTruncLE b) (isIso_Q_of_forall _ fun j => (le_or_gt j b).imp (K.quasiIsoAt_ιTruncLE b j) fun l => ⟨top j l, z j l.ne'⟩) a' a,
    has_iff (L.πTruncGE b) (isIso_Q_of_forall _ fun j => (le_or_gt b j).imp (L.quasiIsoAt_πTruncGE b j) fun l =>
      have := K.quasiIsoAt_ιTruncLE b j l.le
      ⟨ObjectProperty.prop_of_mono _ (homologyMap (K.ιTruncLE b) j) (z j l.ne),
        ObjectProperty.prop_of_isZero _ (CochainComplex.exactAt_of_isGE _ b j l).isZero_homology⟩) a' fun n => kills_of_epi (a' n) ((L.πTruncGE b).f n)]
  obtain ⟨M, ⟨i⟩⟩ := (L.truncGE b).exists_iso_single b
  replace h : Has₀ e M x := h.of_iso ((isoOfQuasiIsoAt (K.ιTruncLE b) b).symm ≪≫ isoOfQuasiIsoAt (L.πTruncGE b) b ≪≫
    (homologyFunctor _ _ b).mapIso i ≪≫ singleObjHomologySelfIso ..)
  exact Has.of_iso (K := ((single _ (.up ℤ) 0).obj M)⟦-b⟧) ⟨⟨fun _ => h.1.kills _, (isFin_shift.2 h.1.fin).of_iso (((𝔸.Q R).commShiftIso (-b)).app _).symm⟩,
    by rw [e.chi_shift, h.2]⟩ (((CochainComplex.singleFunctors _).shiftIso (-b) b 0 (by simp)).app M ≪≫ i.symm)

theorem Has.of_homology (n : ℕ) {x : ℕ → 𝔅 → ℝ} (a : ∀ n, Kills J (K.X n)) (z : ∀ j : ℤ, j ≤ -n ∨ 0 < j → 𝔸.negligible R (K.homology j))
    (h : ∀ i < n, Has₀ e (K.homology (-(i : ℕ))) (x i)) : Has e K (∑ i ∈ .range n, (-1 : ℤ) ^ i • x i) := by
  induction n generalizing K with
  | zero => exact .zero a (isZero_Q_iff.2 fun j => z j (by omega))
  | succ n ih =>
    let S := K.shortComplexTruncLE (-n)
    have s : S.ShortExact := K.shortComplexTruncLE_shortExact _
    have : Mono (K.ιTruncLE (-n)) := s.mono_f
    have : Epi (K.πTruncGE (-n + 1)) := inferInstanceAs (Epi (πTruncGE ..))
    have lo := ((h n n.lt_succ_self).of_iso (isoOfQuasiIsoAt (K.ιTruncLE (-n)) _).symm).concentrated
      (fun j => kills_of_mono (a j) ((K.ιTruncLE _).f j)) fun j ne => ne.lt_or_gt.elim
        (fun l => have := K.quasiIsoAt_ιTruncLE _ j l.le; ObjectProperty.prop_of_mono _ (homologyMap (K.ιTruncLE (-n)) j) (z j (by omega)))
        fun l => ObjectProperty.prop_of_isZero _ (CochainComplex.exactAt_of_isLE _ (-n) j l).isZero_homology
    have a' j := kills_of_epi (a j) ((K.πTruncGE (-n + 1)).f j)
    have hi := ih a' (fun j o => (le_or_gt (-n + 1 : ℤ) j).elim
      (fun l => have := K.quasiIsoAt_πTruncGE _ j l; ObjectProperty.prop_of_epi _ (homologyMap (K.πTruncGE (-n + 1)) j) (z j (by omega)))
      fun l => ObjectProperty.prop_of_isZero _ (CochainComplex.exactAt_of_isGE _ (-n + 1) j l).isZero_homology) fun i l =>
        have := K.quasiIsoAt_πTruncGE (-n + 1) (-i) (by omega)
        (h i (by omega)).of_iso (isoOfQuasiIsoAt (K.πTruncGE (-n + 1)) _)
    rw [← has_iff (K.shortComplexTruncLEX₃ToTruncGE (-n) _ rfl) inferInstance (fun j => kills_of_epi (M := S.X₂.X j) (a j) (S.g.f j)) a'] at hi
    have := (Has.short (fun j => short_of_shortExact ((s.map_of_exact _).map_of_exact _)) lo.1.kills a hi).1 lo
    rwa [Finset.sum_range_succ_comm, ← Int.cast_smul_eq_zsmul ℝ, show (((-1 : ℤ) ^ n : ℤ) : ℝ) = (-1) ^ (- -n : ℤ) by simp]

end RamanujanBound.Pairing.Value
