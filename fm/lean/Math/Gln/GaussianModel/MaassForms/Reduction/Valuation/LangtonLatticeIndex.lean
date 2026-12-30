import Gln.GaussianModel.MaassForms.Reduction.Valuation.Excess

namespace Maass.Reduction.Valuation
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Lin.Sub Sheaf Filter Topology MeasureTheory
open Set (Ioi)
noncomputable section

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {F G : L.Sheaf ι} {I Λ : L.Sheaf Unit} {B X : L.Sub ι} {a η : ℝ}

theorem locLen_anti (l : F ≤ G) (s : sat F = sat G) : ∀ᵐ v : L.Place, locLen G v ≤ locLen F v := by
  filter_upwards [ae_integrableOn_tail F, ae_integrableOn_tail G] with v f g
  exact integral_mono g f fun a => by simpa [sheafCorank, s] using tail_anti l v a

theorem locLen_sup_add_inf (s : sat F ≤ sat G) : ∀ᵐ v, locLen (F ⊔ G) v + locLen (F ⊓ G) v = locLen F v + locLen G v := by
  have prod (F : L.Sheaf ι) : ∀ᵐ v, locLen (F.prod G) v = locLen F v + locLen G v := by
    filter_upwards [ae_integrableOn_tail F, ae_integrableOn_tail G] with v i j
    simp only [locLen, tail_prod, cork_prod_eq_add, add_sub_add_comm]; exact integral_add i j
  have ker : (F ⊓ G).prod G ⊓ .ker (.fst + .snd) = F.prod G ⊓ .ker (.fst + .snd) := by
    refine le_antisymm (by gcongr; simp) fun x ⟨⟨f, g⟩, k⟩ => ⟨⟨⟨f, ?_⟩, g⟩, k⟩
    exact show Mat.fst.app x ∈ G from
      eq_neg_of_add_eq_zero_left (show Mat.fst.app x + Mat.snd.app x = 0 by simpa using k) ▸ neg_mem (show Mat.snd.app x ∈ G from g)
  filter_upwards [locLen_exact (F := (F ⊓ G).prod G) (G := F.prod G) (.fst + .snd) (by gcongr; simp) (by simp [s]), prod F, prod (F ⊓ G)] with v h _ _
  rw [ker, ← Lin.Sub.sup_eq_map, ← Lin.Sub.sup_eq_map, sup_eq_right.2 inf_le_right] at h; linarith

theorem cork_eq_zero_of_sat_eq_top (f : sat F = ⊤) : sheafCorank F = 0 := by simp [sheafCorank, f]

theorem locLen_modify (f : Mat ι Unit) (b : Bdl B) (x : Bdl X) (k : B ⊓ ker f ≤ X) (full : sat I = ⊤) (i : Sheaf.Apart I (sheaf B))
    (j : Sheaf.Apart I (sheaf X)) : ∀ᵐ v : L.Place, locLen ((sheaf B ⊓ (sheaf X ⊔ I.pow ι)).map f) v =
      locLen ((sheaf B).map f) v + ∫ a in Ioi 0, excessAtDepth₂ v a B X * tail I v a := by
  have e : sheaf B ⊓ (sheaf X ⊔ I.pow ι) ⊓ ker f = sheaf B ⊓ ker f := by
    rw [inf_right_comm, inf_eq_left]
    exact le_sup_of_le_left ((le_sheaf_iff x).2 (by simpa [b, Lin.Sub.ker] using k))
  have s (F : L.Sheaf ι) : sheafCorank (F ⊔ I.pow ι) = 0 := cork_eq_zero_of_sat_eq_top (by simp [full])
  filter_upwards [locLen_exact f (inf_le_left (a := sheaf B) (b := sheaf X ⊔ I.pow ι)) (by simp [full]),
    locLen_sup_add_inf (F := sheaf B) (G := sheaf X ⊔ I.pow ι) (by simp [full]), ae_integrableOn_tail (sheaf X ⊔ I.pow ι),
    ae_integrableOn_tail (sheaf B ⊔ sheaf X ⊔ I.pow ι)] with v h h' p q
  have : locLen (sheaf X ⊔ I.pow ι) v - locLen (sheaf B ⊔ sheaf X ⊔ I.pow ι) v = ∫ a in Ioi 0, excessAtDepth₂ v a B X * tail I v a := by
    rw [locLen, locLen, ← integral_sub p q]
    simp only [s, tail_sup_pow j, tail_sup_pow (i.sup_right j), excAt_eq b x, tail_sheaf, sheafCorank_sheaf x, sub_zero, ← sub_mul]
  rw [e] at h; rw [← sup_assoc] at h'; linarith

theorem integral_excAt_le (full : sat I = ⊤) (p : 0 ≤ a) (B X : L.Sub ι) (l : exc B X ≤ 1) : ∀ᵐ v : L.Place,
    ∫ b in Ioi 0, excessAtDepth₂ v b B X * tail I v b ≤ excessAtDepth₂ v a B X * locLen I v + ∫ b in Ioi a, tail I v b := by
  filter_upwards [ae_integrableOn_tail I] with v i
  simp only [locLen, cork_eq_zero_of_sat_eq_top full, sub_zero] at i ⊢
  have j := Integrable.indicator i (measurableSet_Ioi (a := a))
  refine (integral_mono_of_nonneg (.of_forall fun b => mul_nonneg (by simp) (by simp)) ((i.const_mul (excessAtDepth₂ v a B X)).add j)
    (.of_forall fun b => ?_)).trans_eq ?_
  · have := tail_nonneg I v b
    rcases le_or_gt b a with h | h
    · simpa [h] using mul_le_mul_of_nonneg_right (monotone_excAt v B X h) this
    · simp [h]; nlinarith [excessAtDepth_le_excess v b B X, excAt_nonneg v a B X]
  · rw [integral_add' (i.const_mul _) j, integral_const_mul, setIntegral_indicator measurableSet_Ioi]; simp [p]

theorem ae_exists_near_min (D : PrimeDivisors L Nat.Primes) (p) {T : Type*} [Nonempty T] {φ : T → L.Place → ℝ} {m ε : L.Place → ℝ} {s : Set L.Place}
    {α : T → Type*} {P : ∀ t, α t → L.Place → Prop} (hφ : ∀ t, Measurable (φ t)) (hε : Measurable ε) (hs : MeasurableSet s)
    (low : ∀ t, ∀ᵐ v, m v ≤ φ t v) (cl : ∀ t x, IsClosed {v | P t x v}) (h : ∀ t x, ∃ t', ∀ᵐ v, v ∈ s → φ t v - ε v ≤ φ t' v → P t x v) :
    ∀ᵐ v ∂placesOver D p, v ∈ s → 0 < ε v → ∃ t, ∀ x, P t x v := by
  obtain ⟨C, n, ne, ess⟩ : ∃ C : Set T, C.Countable ∧ C.Nonempty ∧ ∀ t, ∀ᵐ v ∂placesOver D p, ∀ q : ℚ, φ t v < q → ∃ t' ∈ C, φ t' v < q := by
    have (q : ℚ) : ∃ C : Set T, C.Countable ∧ ∀ t, ∀ᵐ v ∂placesOver D p, φ t v < q → ∃ t' ∈ C, φ t' v < q := by
      obtain ⟨E, l, n, h⟩ := (placesOver D p).exists_ae_subset_biUnion_countable (C := .range fun t => {v | φ t v < q})
        (Set.forall_mem_range.2 fun t => measurableSet_lt (hφ t) measurable_const)
      choose f e using fun e : E => l e.2
      have := n.to_subtype
      exact ⟨_, Set.countable_range f, fun t => (h _ ⟨t, rfl⟩).mono fun v h l =>
        have ⟨u, a, b⟩ := h l; ⟨f ⟨u, a⟩, ⟨_, rfl⟩, (e ⟨u, a⟩).ge b⟩⟩
    choose C n h using this
    exact ⟨insert Classical.ofNonempty (⋃ q, C q), (Set.countable_iUnion n).insert _, by simp, fun t => ae_all_iff.2 fun q =>
      (h q t).mono fun v h l => (h l).imp fun t' k => ⟨.inr (Set.mem_iUnion.2 ⟨q, k.1⟩), k.2⟩⟩
  have := n.to_subtype; have := ne.to_subtype
  have dens := (measurable_order (D.div p)).ennreal_ofReal
  have all (t) : ∀ᵐ v ∂placesOver D p, v ∈ s → (∀ t' : C, φ t v - ε v ≤ φ t' v) → ∀ x, P t x v := by
    have one (x) : ∀ᵐ v ∂placesOver D p, v ∈ s → (∀ t' : C, φ t v - ε v ≤ φ t' v) → P t x v := by
      obtain ⟨t', h⟩ := h t x
      filter_upwards [(placesOver_ac D p).ae_le h, ess t'] with v h e a b
      refine h a (le_of_forall_lt_rat_imp_le fun q l => ?_)
      obtain ⟨u, c, l⟩ := e q l; exact (b ⟨u, c⟩).trans l.le
    simp only [placesOver, ae_withDensity_iff dens, ← and_imp] at one ⊢
    exact ae_forall_of_isClosed (s := {v | (ENNReal.ofReal (order (D.div p) v) ≠ 0 ∧ v ∈ s) ∧ ∀ t' : C, φ t v - ε v ≤ φ t' v})
      (((dens (.compl (.singleton 0))).inter hs).inter (measurableSet_setOfPred.2 (.forall fun t' =>
        measurableSet_setOfPred.1 (measurableSet_le ((hφ t).sub hε) (hφ t'))))) (cl t) (by simpa [and_assoc] using one) |>.mono (by simp [and_assoc])
  filter_upwards [ae_all_iff.2 fun t : C => all t, (placesOver_ac D p).ae_le (ae_all_iff.2 fun t : C => low t)] with v all low a b
  obtain ⟨t, l⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ t : C, φ t v) b)
  exact ⟨t, all t a fun t' => by linarith [ciInf_le (f := fun t : C => φ t v) ⟨m v, Set.forall_mem_range.2 low⟩ t']⟩

structure Presented (N : SubField L) where
  ι : Type
  [finite : Finite ι]
  B : L.Sub ι
  f : Mat ι Unit
  mem : N B
  bdl : Bdl B
  full : B.map f = ⊤

attribute [instance] Presented.finite

def index (s : Finset (L.Sub Unit)) (Λ : L.Sheaf Unit) (v : L.Place) : ℝ := ∑ K ∈ s, locLen (sheaf K ⊓ Λ) v - locLen Λ v

theorem le_index (s : Finset (L.Sub Unit)) (span : sat (s.sup sheaf) = ⊤) (full : sat Λ = ⊤) : ∀ᵐ v, -locLen (s.sup sheaf) v ≤ index s Λ v := by
  classical
  have : ∀ᵐ v, -locLen (s.sup sheaf ⊔ Λ) v ≤ index s Λ v := by
    clear span
    induction s using Finset.induction with
    | empty => simp [index]
    | insert K s n ih =>
      filter_upwards [ih, locLen_sup_add_inf (F := sheaf K) (G := s.sup sheaf ⊔ Λ) (by simp [full]),
        locLen_anti (inf_le_inf_left (sheaf K) (le_sup_right (a := s.sup sheaf) (b := Λ))) (by simp [full])] with v a b c
      simp only [index, Finset.sum_insert n, Finset.sup_insert, sup_assoc, locLen_sheaf] at *; linarith
  filter_upwards [this, locLen_anti (le_sup_left (a := s.sup sheaf) (b := Λ)) (by rw [Hom.map_sup, span, top_sup_eq])] with v a b
  linarith

theorem ae_exists_presented (D : PrimeDivisors L Nat.Primes) (p) {N : SubField L} {A : Type} [Fintype A] {s : A → Finset (L.Sub Unit)}
    (mem : ∀ i, ∀ K ∈ s i, N K ∧ Bdl K) (span : ∀ i, (s i).sup id = ⊤) (im : images N.toClass I) (full : sat I = ⊤) (pa : 0 ≤ a) (pη : 0 < η) :
    ∀ᵐ v ∂placesOver D p, ∫ b in Ioi a, tail I v b < η * locLen I v → ∃ t : Presented N, ∀ X, N X → Bdl X → t.B ⊓ ker t.f ≤ X → X ≤ t.B →
      0 ≤ η + ∑ i, (∑ K ∈ s i, (excessAtDepth₂ v a (t.B ⊓ K.comap t.f) X + η) - (rk t.B - rk X)) := by
  have : Nonempty (Presented N) := ⟨{ ι := Unit, B := ⊤, f := 1, mem := N.top, bdl := Bdl.top, full := by simp }⟩
  have bdl (t : Presented N) {i K} (m : K ∈ s i) : Bdl (t.B ⊓ K.comap t.f) := Bdl.inf t.bdl (Bdl.comap (mem i K m).2)
  refine (ae_exists_near_min D p (φ := fun (t : Presented N) v => ∑ i, index (s i) ((sheaf t.B).map t.f) v) (ε := fun v => η * locLen I v)
    (m := fun v => ∑ i, -locLen ((s i).sup sheaf) v) (s := {v | ∫ b in Ioi a, tail I v b < η * locLen I v})
    (α := fun t => {X // N X ∧ Bdl X ∧ t.B ⊓ ker t.f ≤ X ∧ X ≤ t.B})
    (P := fun t X v => 0 ≤ η + ∑ i, (∑ K ∈ s i, (excessAtDepth₂ v a (t.B ⊓ K.comap t.f) X.1 + η) - (rk t.B - rk X.1)))
    (fun t => by unfold index; fun_prop) (by fun_prop)
    (measurableSet_lt (measurable_tail I).stronglyMeasurable.integral_prod_right'.measurable (by fun_prop)) (fun t => ?_) (fun t X => ?_) ?_).mono
      fun v h l => (h l ((integral_nonneg (tail_nonneg I v)).trans_lt l)).imp fun t h X a b c d => h ⟨X, a, b, c, d⟩
  · refine (ae_all_iff.2 fun i => le_index (s i) ?_ (by simp [t.bdl, t.full])).mono fun v h => Finset.sum_le_sum fun i _ => h i
    rw [Hom.map_finsetSup, ← span i]; exact Finset.sup_congr rfl fun K m => by simp [(mem i K m).2]
  · have const (c : ℝ) : UpperSemicontinuous fun _ : L.Place => c := upperSemicontinuous_const
    have (i K) (m : K ∈ s i) : UpperSemicontinuous fun v => excessAtDepth₂ v a (t.B ⊓ K.comap t.f) X.1 := by
      simp only [excAt_eq (bdl t m) X.2.2.1]
      exact (continuous_sub_left _).comp_lowerSemicontinuous_antitone (lowerSemicontinuous_tail _ a) fun _ _ l => sub_le_sub_left l _
    exact ((const η).add <| upperSemicontinuous_sum fun i _ =>
      (upperSemicontinuous_sum fun K m => (this i K m).add (const η)).add (const (-(rk t.B - rk X.1)))).isClosed_preimage 0
  rintro t ⟨X, n, x, lo, hi⟩
  obtain ⟨S, c, oB, oX, oK⟩ := Site.exists_large ((eventually_on t.B).and ((eventually_on X).and
    (eventually_all.2 fun i => (s i).eventually_all.2 fun K _ => eventually_on K)))
  obtain ⟨T, c', o⟩ := exists_lies I
  obtain ⟨g, d⟩ := Site.exists_disjoint c' c
  have apart {Y : L.Sub t.ι} (y : On S Y) := Lies.apart (Lies.image o g) (lies_sheaf y) d.symm
  have full' : sat (move g I) = ⊤ := by simp [full]
  obtain ⟨κ, _, B, f, n', b, e⟩ := images_iff.1 (show images N.toClass ((sheaf t.B ⊓ (sheaf X ⊔ (move g I).pow t.ι)).map t.f) from
    Class.map _ (Class.inf _ (images_sheaf t.mem) (Class.sup _ (images_sheaf n) (Class.pow _ (images_move (fun _ => N.perm_mem g) im)))))
  refine ⟨{ ι := κ, B, f, mem := n', bdl := b, full := by simpa [b, t.bdl, full, t.full] using congrArg (sat ·) e }, ?_⟩
  have step (i) (K) (m : K ∈ s i) : ∀ᵐ v, ∫ b in Ioi a, tail I v b < η * locLen I v → locLen (sheaf K ⊓ (sheaf B).map f) v ≤
      locLen (sheaf K ⊓ (sheaf t.B).map t.f) v + (excessAtDepth₂ v a (t.B ⊓ K.comap t.f) X + η) * locLen I v := by
    have : exc (t.B ⊓ K.comap t.f) X ≤ 1 := (excess_mono₃ inf_le_left lo).trans (by
      rw [excess_of_ge₂ inf_le_left]; linarith [rk_exact t.f t.B, rk_le_one (t.B.map t.f)])
    filter_upwards [locLen_modify t.f (bdl t m) x ((inf_le_inf_right _ inf_le_left).trans lo) full' (apart (by have := oK i K m; in_class)) (apart oX),
      integral_excAt_le full pa _ _ this] with v h l k
    rw [sheaf_inf t.bdl (Bdl.comap (mem i K m).2), sheaf_comap _ (mem i K m).2, inf_right_comm, map_inf_comap, map_inf_comap, ← e, tail_move] at h
    simp only [inf_comm (sheaf K)]; linarith
  filter_upwards [ae_all_iff.2 fun i => (s i).eventually_all.2 (step i), locLen_modify t.f t.bdl x lo full' (apart oB) (apart oX)] with v step h l k
  have pos : 0 < locLen I v := pos_of_mul_pos_right ((integral_nonneg (tail_nonneg I v)).trans_lt l) pη.le
  have len : ∫ a in Ioi 0, tail I v a = locLen I v := by simp [locLen, cork_eq_zero_of_sat_eq_top full]
  simp only [← e, excessAtDepth₂_of_ge hi, tail_move, integral_const_mul, len] at h
  have (i : A) : index (s i) ((sheaf B).map f) v ≤ index (s i) ((sheaf t.B).map t.f) v +
      (∑ K ∈ s i, (excessAtDepth₂ v a (t.B ⊓ K.comap t.f) X + η) - (rk t.B - rk X)) * locLen I v := by
    have := Finset.sum_le_sum fun K m => step i K m l
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at this
    unfold index; linarith
  have := Finset.sum_le_sum (s := .univ) fun i _ => this i
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at this
  exact nonneg_of_mul_nonneg_left (by linarith) pos

end
end Maass.Reduction.Valuation
