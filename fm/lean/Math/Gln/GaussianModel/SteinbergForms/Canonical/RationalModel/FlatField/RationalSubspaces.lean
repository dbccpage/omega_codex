import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.FlatField.Bezout

noncomputable section

namespace SteinbergForms.Canonical.Model

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Integers Lin.Sub Filter Topology Absolute
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply diag_mem onMap_diag apply_diag hasMap_diag)

variable {k K : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor K] [ValuedField K] {j : SitedFieldEmbedding k K} {C : SubField K} {ι κ : Type} [Finite ι] [Finite κ]
  {H S : Set Site} {θ : ℝ} {A A' X : K.Sub ι} {B : K.Sub κ}

def inside (C : SubField K) (A : K.Sub ι) : K.Sub ι := ⨆ X : {X // C X ∧ X ≤ A}, X.1

theorem inside_mem (A : K.Sub ι) : C (inside C A) := C.closed.iSup_mem (·.2.1)
theorem inside_le (A : K.Sub ι) : inside C A ≤ A := iSup_le (·.2.2)
theorem le_inside (x : C X) (l : X ≤ A) : X ≤ inside C A := le_iSup_of_le (ι := {X // C X ∧ X ≤ A}) ⟨X, x, l⟩ le_rfl
@[gcongr] theorem inside_mono (l : A ≤ A') : inside C A ≤ inside C A' := le_inside (inside_mem _) ((inside_le _).trans l)

theorem perm_inside (g) (A : K.Sub ι) : perm g (inside C A) = inside C (perm g A) := by
  have l (g) (A : K.Sub ι) : perm g (inside C A) ≤ inside C (perm g A) := le_inside (C.perm_mem _ (inside_mem _)) (by grw [inside_le])
  exact (l g A).antisymm (by simpa [← perm_mul] using (perm g).mono (l g⁻¹ (perm g A)))

theorem on_inside (o : On S A) : On S (inside C A) := by
  obtain ⟨T, l, c, f⟩ := o
  exact ⟨T, l, c, fun g h => by rw [perm_inside, f g h]⟩

variable (j C H) in
structure Windows where
  valued : IsValued C
  trivialValuation : IsTrivialValuationOn j
  le : j.range ≤ C
  countable : H.Countable
  s : ℕ → ℝ
  p : ℕ → K.Map Unit Unit
  tendsto : Tendsto s atTop (𝓝 0)
  faithful (i) : Faithful C (s i) (p i)
  on (i) : On H (p i).graph

namespace Windows
variable (W : Windows j C H) {i : ℕ}

def sec (i : ℕ) (A : K.Sub ι) : K.Sub ι := inside C ((diag ι (W.p i)).preimage A)

theorem sec_mem (i) (A : K.Sub ι) : C (W.sec i A) := inside_mem _
theorem image_sec (i) (A : K.Sub ι) : (diag ι (W.p i)).image (W.sec i A) ≤ A := Lin.Map.image_le_iff.2 (inside_le _)
theorem le_sec (x : C X) (l : (diag ι (W.p i)).image X ≤ A) : X ≤ W.sec i A := le_inside x (Lin.Map.image_le_iff.1 l)
theorem sec_mono (i) (l : A ≤ A') : W.sec i A ≤ W.sec i A' := W.le_sec (W.sec_mem ..) ((W.image_sec ..).trans l)
theorem self_le (i) (x : C X) (o : On Hᶜ X) : X ≤ W.sec i X := W.le_sec x (image_diag_le (On.indep_compl (W.on i) o).symm)
theorem sup_le_sec (i) (A A' : K.Sub ι) : W.sec i A ⊔ W.sec i A' ≤ W.sec i (A ⊔ A') := sup_le (W.sec_mono i le_sup_left) (W.sec_mono i le_sup_right)

theorem sec_inf (i) (A A' : K.Sub ι) : W.sec i (A ⊓ A') = W.sec i A ⊓ W.sec i A' := (le_inf (W.sec_mono i inf_le_left) (W.sec_mono i inf_le_right)).antisymm <|
  le_inside (C.inf (W.sec_mem ..) (W.sec_mem ..)) (by rw [Lin.Map.preimage_inf]; exact inf_le_inf (inside_le _) (inside_le _))

theorem map_le_sec (i) (f : Mat ι κ) (A : K.Sub ι) : (W.sec i A).map f ≤ W.sec i (A.map f) := W.le_sec (C.map (W.sec_mem ..)) <| by
  simp only [← Lin.Map.image_ofMat]; grw [← Lin.Map.image_comp, diag_ofMat, Lin.Map.image_comp, image_sec]

theorem sec_comap (i) (f : Mat κ ι) (A : K.Sub ι) : W.sec i (A.comap f) = (W.sec i A).comap f :=
  (map_le_iff.1 ((W.map_le_sec ..).trans (W.sec_mono i (map_le_iff.2 le_rfl)))).antisymm <| le_inside (C.comap (W.sec_mem ..)) <| by
    simp only [← Lin.Map.preimage_ofMat]; grw [← Lin.Map.preimage_comp, ← diag_ofMat, Lin.Map.preimage_comp, sec, inside_le]

theorem sec_prod (i) (A : K.Sub ι) (B : K.Sub κ) : W.sec i (A.prod B) = (W.sec i A).prod (W.sec i B) := by simp only [Lin.Sub.prod, sec_inf, sec_comap]

theorem on_sec (o : On S A) (i) : On (H ∪ S) (W.sec i A) := on_inside (by have : On H _ := hasMap_diag (ι := ι) (W.on i); sites)

theorem rk_le (a : ((old j.range).toClass ⊓ On Hᶜ) A) (i) : rk (W.sec i A) ≤ rk A + Nat.card ι * W.s i :=
  (W.faithful i).rk_le W.valued W.trivialValuation W.le W.countable (W.on i) (W.sec_mem ..) a.1 a.2 (W.image_sec ..)

theorem tendsto_of {f : ℕ → ℝ} (a : ((old j.range).toClass ⊓ On Hᶜ) A) {x} (t : Tendsto f atTop (𝓝 x)) (c : ℝ) (l : ∀ i, rk A + f i ≤ rk (W.sec i A) + x + c * W.s i) :
    ((old j.range).toClass ⊓ On Hᶜ) A ∧ Tendsto (fun i => rk (W.sec i A)) atTop (𝓝 (rk A)) :=
  ⟨a, tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun i => rk A + f i - x - c * W.s i) (by simpa using ((t.const_add (rk A)).sub_const x).sub (W.tendsto.const_mul c))
    (by simpa using (W.tendsto.const_mul (Nat.card ι : ℝ)).const_add (rk A)) (fun i => by linarith [l i]) (W.rk_le a)⟩

def full : Class K where
  Mem A := ((old j.range).toClass ⊓ On Hᶜ) A ∧ Tendsto (fun i => rk (W.sec i A)) atTop (𝓝 (rk A))
  top {ι _} := W.tendsto_of (Class.top _) (tendsto_const_nhds (x := 0)) 0 fun i => by simpa using rk_mono (W.self_le (ι := ι) i C.top (Class.top _))
  inf {ι _ A B} a b := W.tendsto_of (Class.inf _ a.1 b.1) (a.2.add b.2) (Nat.card ι) fun i => by
    rw [sec_inf]; linarith [W.rk_le (Class.sup _ a.1 b.1) i, rk_mono (W.sup_le_sec i A B), rk_sup_add_inf A B, rk_sup_add_inf (W.sec i A) (W.sec i B)]
  map {ι _ _ _ f A} a := W.tendsto_of (Class.map _ a.1) a.2 (Nat.card ι) fun i => by
    have k := W.rk_le (Class.inf _ a.1 (Class.comap _ (f := f) (Class.bot _))) i
    grw [sec_inf, ← W.self_le i (C.comap (f := f) C.bot) (Class.comap _ (Class.bot _))] at k
    linarith [rk_mono (W.map_le_sec i f A), rk_exact f A, rk_exact f (W.sec i A)]
  comap {_ κ _ _ f A} a := W.tendsto_of (Class.comap _ a.1) a.2 (Nat.card κ) fun i => by
    have k := W.rk_le (Class.sup _ (Class.map _ (f := f) (Class.top _)) a.1) i
    grw [← sup_le_sec, ← W.self_le i (C.map (f := f) C.top) (Class.map _ (Class.top _))] at k
    rw [sec_comap]; simp only [← Lin.Map.preimage_ofMat, Lin.Map.rk_preimage, Lin.Map.image_ofMat, exc]; linarith

variable {W}

theorem full_const (x : C X) (a : old j.range X) (o : On Hᶜ X) : W.full X :=
  W.tendsto_of ⟨a, o⟩ (tendsto_const_nhds (x := 0)) 0 fun i => by simpa using rk_mono (W.self_le i x o)

theorem full_perm (a : W.full A) {g : Equiv.Perm Site} (f : ∀ s ∈ H, g s = s) : W.full (perm g A) := by
  refine ⟨⟨SubField.perm_mem _ _ a.1.1, On.mono (On.image a.1.2 g) ?_⟩, ?_⟩
  · rintro _ ⟨s, m, rfl⟩ h; exact m (g.injective (f _ h) ▸ h)
  have this (i) : W.sec i (perm g A) = perm g (W.sec i A) := by
    simp only [sec, perm_inside, Lin.Map.preimage, Hom.map_relPreimage, On.fixed (hasMap_diag (ι := ι) (W.on i)) f]
  simpa [this] using a.2

theorem tendsto_test (a : W.full A) (f : Mat ι κ) (p : 0 < θ) : Tendsto (fun i => test θ f (W.sec i A)) atTop (𝓝 (test θ f A)) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (by simp) (fun i => (W.faithful i).abs_test_le W.valued W.trivialValuation W.le W.countable (W.on i) (W.sec_mem ..)
    a.1.1 a.1.2 (W.image_sec ..) f p) (by simpa using (a.2.sub_const (rk A)).abs.add (W.tendsto.const_mul _))

variable (W) in
def field : SubField K where
  Mem A := ∃ T : Set Site, T.Countable ∧ ∀ g : Equiv.Perm Site, (∀ s ∈ T, g s ∉ H) → W.full.closure (perm g A)
  top := ⟨∅, Set.countable_empty, fun _ _ => by simpa using Class.top _⟩
  inf := fun ⟨_, s, a⟩ ⟨_, t, b⟩ => ⟨_, s.union t, fun g h => by simpa using Class.inf _ (a g fun _ m => h _ (.inl m)) (b g fun _ m => h _ (.inr m))⟩
  map := fun ⟨_, s, a⟩ => ⟨_, s, fun g h => by simpa using Class.map _ (a g h)⟩
  comap := fun ⟨_, s, a⟩ => ⟨_, s, fun g h => by simpa using Class.comap _ (a g h)⟩
  closed _ _ := IsSeqClosed.isClosed fun X A h t => by
    choose T c a using h
    exact ⟨_, Set.countable_iUnion c, fun g h => isClosed_closure.mem_of_tendsto (((perm g).continuous.tendsto _).comp t)
      (.of_forall fun n => a n g fun _ m => h _ (Set.mem_iUnion_of_mem n m))⟩
  perm_mem g _ := fun ⟨_, s, a⟩ => ⟨_, s.image g, fun σ h => by rw [← perm_mul]; exact a _ fun _ m => h _ ⟨_, m, rfl⟩⟩

theorem mem_field (a : W.full A) : W.field A := by
  obtain ⟨T, l, c, o⟩ := On.exists_countable a.1.2
  refine ⟨T, c, fun g h => ?_⟩
  obtain ⟨σ, e, f⟩ := Site.exists_glue₂ c W.countable g 1 (Set.subset_compl_iff_disjoint_right.1 l) (by simpa [Set.disjoint_left, -Set.mem_image_equiv])
  exact On.congr o e ▸ subset_closure (full_perm a f)

theorem exists_seq (a : W.field A) (c : S.Countable) (l : H ⊆ S) (o : On Sᶜ A) : ∃ Y : ℕ → _, (∀ m, (W.full ⊓ On Sᶜ) (Y m)) ∧ Tendsto Y atTop (𝓝 A) := by
  obtain ⟨T, t, a⟩ := a
  obtain ⟨U, le, u, o⟩ := On.exists_countable o
  obtain ⟨g, f, d⟩ := exists_perm_disjoint u t W.countable (by sites)
  obtain ⟨Y, y, lim⟩ := mem_closure_iff_seq_limit.1 (a g fun s m => d.notMem_of_mem_right ⟨s, m, rfl⟩)
  obtain ⟨V, v, on⟩ := exists_on_family Y
  obtain ⟨σ, fix, d⟩ := exists_perm_disjoint (u.union W.countable) v (c.mono (Set.sdiff_subset (t := H))) (by sites)
  refine ⟨fun m => perm σ (Y m), fun m => ?_, by simpa [On.fixed o f, On.fixed o fun s m => fix s (.inl m)] using! ((perm σ).continuous.tendsto _).comp lim⟩
  have x := full_perm (y m) fun s m => fix s (.inr m)
  exact ⟨x, by have := on m; have : On Hᶜ _ := x.1.2; sites⟩

theorem nonempty_imitation {U} (c : U.Countable) (d : Disjoint H U) (y : Imitation j C θ U) (p : 0 < θ) : Nonempty (Imitation j W.field θ (H ∪ U)) := by
  let 𝒰 := hyperfilter ℕ
  let P := W.full ⊓ On (H ∪ U)ᶜ
  have mem {ι : Type} [Finite ι] {A : K.Sub ι} (a : P A) (i) : (C.toClass ⊓ On Uᶜ) (W.sec i A) := ⟨W.sec_mem .., by have := W.on_sec a.2 i; sites⟩
  have has {ι : Type} [Finite ι] {A : K.Sub ι} (a : P A) : HasLim fun i => y.val (W.sec i A) := inferInstance
  let v {ι : Type} [Finite ι] (A : K.Sub ι) := ulim 𝒰 fun i => y.val (W.sec i A)
  have rank {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {A} (a : P A) : rk ((v A).map f) = test θ f A := by
    rw [← ultralimit_map₂]; exact rk_ultralimit_eq (((tendsto_test a.1 f p).mono_left Nat.hyperfilter_le_atTop).congr fun i => (y.rk_map f (mem a i)).symm)
  have prod {ι κ : Type} [Finite ι] [Finite κ] {A : K.Sub ι} {B : K.Sub κ} (a : P A) (b : P B) : v (A.prod B) = (v A).prod (v B) := by
    simp only [v, sec_prod, fun i => y.prod (mem a i) (mem b i), ultralimit_prod₂]
  have same {ι : Type} [Finite ι] {A : K.Sub ι} (a : P A) : rk (v A) = rk A :=
    rk_ultralimit_eq ((a.1.2.mono_left Nat.hyperfilter_le_atTop).congr fun i => (y.rk_val p (mem a i)).symm)
  have (ι : Type) [Finite ι] (A : K.Sub ι) : ∃ B, ∀ {Y : ℕ → _}, (∀ m, P (Y m)) → Tendsto Y atTop (𝓝 A) → Tendsto (fun m => v (Y m)) atTop (𝓝 B) := by
    have lip : LipschitzOnWith 1 (v (ι := ι)) {A | P A} := .mk_one fun A a B b => by
      have := (rank (.fst + .snd) (P.prod a b)).trans_le (test_le_rk_map _ _)
      rw [prod a b, ← Lin.Sub.sup_eq_map, ← Lin.Sub.sup_eq_map] at this
      simp only [dist_eq_two_mul_excess, exc, same a, same b]; linarith
    obtain e | _ := (𝓝[{A | P A}] A).eq_or_neBot
    · exact ⟨⊥, fun m t => ((tendsto_nhdsWithin_iff.2 ⟨t, .of_forall m⟩).neBot.ne e).elim⟩
    obtain ⟨B, h⟩ : ∃ B, Tendsto v (𝓝[{A | P A}] A) (𝓝 B) := CompleteSpace.complete ((cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le lip.uniformContinuousOn inf_le_right)
    exact ⟨B, fun {Y} m t => h.comp (f := Y) (tendsto_nhdsWithin_iff.2 ⟨t, .of_forall m⟩)⟩
  choose val lim using this
  have seq {ι : Type} [Finite ι] {A : K.Sub ι} (a : (W.field.toClass ⊓ On (H ∪ U)ᶜ) A) := exists_seq a.1 (W.countable.union c) Set.subset_union_left a.2
  refine ⟨_, _, uprod (𝒰 := 𝒰) fun _ => y.absolute, val _, fun f A a => ?_, fun a b => ?_, fun {_ _ X} o => ?_, fun {_ _ A S} a o => ?_⟩
  · obtain ⟨Y, m, t⟩ := seq a
    exact tendsto_nhds_unique (((continuous_rk.comp (continuous_map f)).tendsto _).comp (lim _ _ m t))
      ((((continuous_test f p continuous_id).tendsto _).comp t).congr fun i => (rank f (m i)).symm)
  · obtain ⟨Y, m, t⟩ := seq a
    obtain ⟨Z, m', t'⟩ := seq b
    have k {L : Lin} [Ranked L] {ι κ : Type} [Finite ι] [Finite κ] {A : L.Sub ι} {B : L.Sub κ} {Y : ℕ → _} {Z : ℕ → _} (a : Tendsto Y atTop (𝓝 A)) (b : Tendsto Z atTop (𝓝 B)) :
        Tendsto (fun i => (Y i).prod (Z i)) atTop (𝓝 (A.prod B)) := (((continuous_comap _).tendsto _).comp a).inf_nhds (((continuous_comap _).tendsto _).comp b)
    exact tendsto_nhds_unique (lim _ _ (fun i => P.prod (m i) (m' i)) (k t t')) ((k (lim _ _ m t) (lim _ _ m' t')).congr fun i => (prod (m i) (m' i)).symm)
  · have x : C (j X) := W.le ⟨X, trivial, rfl⟩
    have on := j.on o
    have a : P (j X) := ⟨full_const x (le_baseConstantPart ⟨X, trivial, rfl⟩) (by sites), on⟩
    rw [tendsto_nhds_unique (lim _ _ (fun _ => a) tendsto_const_nhds) tendsto_const_nhds]
    refine (eq_of_le_of_rk_le ?_ (by rw [same a, Emb.rk_eq, Emb.rk_eq])).symm
    simpa using! ultralimit_mono₄ (𝒰 := 𝒰) (.of_forall fun i => (y.const (X := X) (by sites)).ge.trans
      ((y.toPSpec p).mono ⟨x, by sites⟩ (mem a i) (W.self_le i x (by sites))))
  obtain ⟨T, t, on⟩ := exists_on (val _ A)
  have : On (H ∪ U)ᶜ A := a.2
  obtain ⟨Y, m, l⟩ := exists_seq a.1 ((W.countable.union c).union (t.mono (Set.sdiff_subset (t := S)))) (by sites) (by sites)
  have off (i) : On _ (Y i) := (m i).2
  have m (i) : P (Y i) := ⟨(m i).1, by have := off i; sites⟩
  have := (On.closed _ _).mem_of_tendsto (lim _ _ m l) (.of_forall fun n => on_ultralimit (.of_forall fun i => y.on_val (mem (m n) i) (W.on_sec (off n) i)))
  exact On.mono (On.inter on this) (by grind)

end Windows

end SteinbergForms.Canonical.Model
