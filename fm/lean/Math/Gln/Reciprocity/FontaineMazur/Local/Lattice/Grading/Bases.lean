import Gln.Reciprocity.FontaineMazur.Local.Lattice.Grading.Gauges
import Gln.Reciprocity.FontaineMazur.Local.Lattice.DigitReadings

noncomputable section

open Real FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale Function

namespace FontaineMazurTheory.Local.Lattice.Grading

variable (P : Points) {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

section

variable {R : Type} [CommRing R] (M : ℕ) (b : ι × ι → Matrix ι ι R)

variable (ι R) in
def entries : Reg ι R M ≃+ (ι × ι → Digit R M) where
  toFun m l := entry m l.1 l.2
  invFun x := (.of fun j l => (x (j, l)).1, .of fun j l => (x (j, l)).2)
  map_add' _ _ := rfl

theorem logIndex_tails (kind : Bool) (N : Ideal R) : logIndex (tails ι M kind N) = logIndex (layer M kind fun _ : ι × ι => N) := by
  rw [logIndex, logIndex, ← AddSubgroup.index_comap_of_surjective _ (f := (entries ι R M).toAddMonoidHom) (entries ι R M).surjective]
  congr 3; ext m
  exact ⟨fun h l _ => h l.1 l.2, fun h j l => h (j, l) trivial⟩

@[simps!] def combine : (ι × ι → Digit R M) →+ Reg ι R M :=
  .mk' (fun x => (∑ l, (x l).1 • b l, .of fun j l => (x (j, l)).2)) fun _ _ => Prod.ext (by simp [add_smul, Finset.sum_add_distrib]) rfl

@[simps!] def traces : Reg ι R M →+ ι × ι → Digit R M :=
  .mk' (fun m l => ((b l * m.1).trace, m.2 l.1 l.2)) fun _ _ => funext fun _ => by simp [Matrix.mul_add]

theorem exists_isAxis {ϖ d : R} (nil : IsNilpotent ϖ) (spans : ∀ m : Matrix ι ι R, d • m ∈ Submodule.span R (Set.range b)) {a j}
    (h : ∃ m : Matrix ι ι R, a = b j + (ϖ * d) • m) : ∃ ψ, IsAxis ϖ ψ j ∧ a = ∑ l, ψ l • b l := by
  obtain ⟨m, rfl⟩ := h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (spans m)
  refine ⟨fun l => (if l = j then 1 else 0) + ϖ * c l, ⟨?_, fun l h => by simp [h]⟩, ?_⟩
  · simpa using ((Commute.all ϖ (c j)).isNilpotent_mul_right nil).isUnit_one_add
  · simp [add_smul, Finset.sum_add_distrib, mul_smul, ← hc, Finset.smul_sum]

theorem trace_fst (a : Mat ι R) : a.trace.1 = (a.map Prod.fst).trace := Prod.fst_sum

theorem trace_snd (a : Mat ι R) : a.trace.2 = (a.map Prod.snd).trace := Prod.snd_sum

end

variable {I J : Type} {S : Scale I} {R : I → Type} [∀ i, CommRing (R i)] [∀ i, Finite (R i)] {M : I → ℕ} [∀ i, NeZero (M i)]
  {d : ∀ i, R i} (small : S.Small fun i => log (Nat.card (R i ⧸ Ideal.span {d i}))) {b : ∀ i, ι × ι → Matrix ι ι (R i)}
  (spans : ∀ i (m : Matrix ι ι (R i)), d i • m ∈ Submodule.span (R i) (Set.range (b i)))

include small spans

theorem fewValues_quotient_range_combine : S.HasSmallRange fun i (m : Reg ι (R i) (M i)) => (m : _ ⧸ (combine (M i) (b i)).range) := by
  have := fun i => Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I := Ideal.span {d i}))
  have few : S.HasSmallRange fun i (m : Reg ι (R i) (M i)) j l => Ideal.Quotient.mk (Ideal.span {d i}) (m.1 j l) :=
    fewValues_pi fun _ => fewValues_pi fun _ => fewValues_of_small_card small _
  refine few.of_factors fun i x y e => QuotientAddGroup.eq_iff_sub_mem.2 ?_
  choose m hm using fun j l => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (congrFun₂ e j l))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (spans i (.of m))
  exact ⟨fun l => (c l, (x - y).2 l.1 l.2), Prod.ext (hc.trans (Matrix.ext fun j l => (hm j l).symm)) rfl⟩

theorem fewValues_ker_traces : S.HasSmallRange fun i (m : (traces (M i) (b i)).ker) => (m : Reg ι (R i) (M i)) := by
  have zero i (m : (traces (M i) (b i)).ker) l : (b i l * m.1.1).trace = 0 ∧ m.1.2 l.1 l.2 = 0 := Prod.mk_eq_zero.1 (congrFun m.2 l)
  have kills i (m : (traces (M i) (b i)).ker) j l : m.1.1 j l ∈ (AddMonoidHom.mulLeft (d i)).ker := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (spans i (.single l j 1))
    simpa [Finset.sum_mul, (zero _ _ _).1, Matrix.trace_single_mul] using congrArg (fun a => (a * m.1.1).trace) hc.symm
  have few : S.HasSmallRange fun i (m : (traces (M i) (b i)).ker) j l => (⟨_, kills i m j l⟩ : (AddMonoidHom.mulLeft (d i)).ker) :=
    fewValues_pi fun _ => fewValues_pi fun _ => fewValues_of_small_card (small.mono fun i => by
      rw [card_ker_eq _ rfl, show (AddMonoidHom.mulLeft (d i)).range = (Ideal.span {d i}).toAddSubgroup by
        ext; simp [Ideal.mem_span_singleton', mul_comm]]
      exact (congrArg (fun n : ℕ => log n) (Nat.card_congr (.refl _))).le) _
  exact few.of_factors fun i x y e => Prod.ext (Matrix.ext fun j l => congrArg Subtype.val (congrFun₂ e j l))
    (Matrix.ext fun j l => (zero i x (j, l)).2.trans (zero i y (j, l)).2.symm)

theorem exists_coordinates {D : ∀ i, Set (Digit (R i) (M i))} {N : ∀ i, Ideal (R i)} {kind : Bool} (approx : S.IsApprox D)
    (h : IsComplement S D fun i => tail (M i) kind (N i)) (p : J → I) {a : ∀ j, Mat ι (R (p j))} (mild : MildMat (S.comap p) a)
    {ψ : ∀ j, ι × ι → R (p j)} {cls : J → ι × ι} (unit : ∀ j, IsUnit (ψ j (cls j))) (eq : ∀ j, (a j).map Prod.fst = ∑ l, ψ j l • b (p j) l) :
    ∃ e : ∀ i, (ι × ι → Digit (R i) (M i)) ≃ Reg ι (R i) (M i),
      (S.Short fun i => dist (P.relabel (e i) (P.infoMod (layer (M i) kind fun _ => N i))) (P.infoMod (tails ι (M i) kind (N i)))) ∧
      HasGauge P (S.comap p) kind (fun j => N (p j)) ψ (fun j => e (p j)) fun j => figure kind (a j) (D (p j)) := by
  have h' := pull_complement h fun h => h.comap p
  have card i := Nat.card_congr (entries ι (R i) (M i)).toEquiv
  cases kind
  · obtain ⟨e, c⟩ := exists_equiv_close _ card (.inl (fewValues_ker_traces small spans))
    refine ⟨fun i => (e i).symm, ?_, ?_⟩
    · refine (short_infoMod P c (N := fun i => tails ι (M i) false (N i)) (fun i m hm => mem_layer.2 fun l =>
        ⟨(N i).sum_mem fun j _ => (N i).sum_mem fun k _ => (N i).mul_mem_left _ (mem_tail.1 (hm k j)).1, (mem_tail.1 (hm l.1 l.2)).2⟩)
        fun _ => logIndex_tails ..).of_dist_le fun i => ?_
      rw [← P.dist_relabel (e i), P.relabel_relabel_symm, dist_comm]
    · have real j (m m' : Reg ι (R (p j)) (M (p j))) (e : m.2 = m'.2) : (form (a j) m).2 = (form (a j) m').2 := by
        simp [form, dig, Matrix.trace, Matrix.mul_apply, Prod.snd_sum, lifts, lift, entry, e]
      refine hasGauge_plane P (approx.comap p) h' unit (c.comap p)
        ((isAlmostHom fun j => dot (M (p j)) (ψ j)).prod (isAlmostHom_snd.comp ((isAlmostHom_form mild).comp
          (isAlmostHom fun j => (entries ι (R (p j)) (M (p j))).symm.toAddMonoidHom)))) (fun j x t ht => Prod.ext (map_add _ x t) ?_)
        fun j m => Prod.ext ?_ (real _ _ _ rfl)
      · refine (real _ _ _ (Matrix.ext fun k l => ?_)).trans (add_zero _).symm
        exact add_eq_left.2 ((mem_layer.1 ht (k, l)).2 rfl)
      · change ∑ l, ψ j l * (b (p j) l * m.1).trace = (a j * lifts m).trace.1
        rw [trace_fst, map_fst_mul, eq, show (lifts m).map Prod.fst = m.1 from rfl]
        simp [Finset.sum_mul]
  · obtain ⟨e, c⟩ := exists_equiv_close _ (fun i => (card i).symm) (.inr (fewValues_quotient_range_combine small spans))
    refine ⟨e, short_infoMod P c (fun i x hx j l => mem_tail.2 ⟨?_, nofun⟩) fun _ => (logIndex_tails ..).symm,
      hasGauge_line P (approx.comap p) h' unit (c.comap p) (isAlmostHom_line mild)
        (fun j z l => (ψ j l * z.1, (line (a j) z).2 l.1 l.2)) (fun _ _ _ => rfl) fun j z => Prod.ext ?_ rfl⟩
    · change (∑ k, (x k).1 • b i k) j l ∈ _
      rw [Matrix.sum_apply]
      exact (N i).sum_mem fun k _ => (N i).mul_mem_right _ (mem_layer.1 hx k).1
    · change ∑ l, (ψ j l * z.1) • b (p j) l = z.1 • (a j).map Prod.fst
      simp only [eq, Finset.smul_sum, smul_smul, mul_comm]

omit small spans

theorem relabel_datum {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] (e : A ≃ B) (s kind) (κ : B → ℕ) :
    P.relabel e (datum P s kind (P.noise fun x => κ (e x))) = datum P s kind (P.noise κ) := by
  cases kind <;> simp only [datum, P.relabel_coneAdd, P.relabel_smul, P.noise_relabel_infoSubWhole, P.relabel_whole, P.relabel_neg, e.apply_symm_apply]

open CatZeroCone EuclideanCone in
open scoped RealInnerProductSpace in
theorem norm_sq_add_le {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] (e : A ≃ B) (η u : P.Point B) {m : P.Point A} {c : ℝ}
    (h : ‖P.relabel e.symm η‖ ^ 2 + ⟪P.relabel e.symm η, m⟫ ≤ c) : ‖η‖ ^ 2 + ‖η ∔ u‖ ^ 2 / 2 ≤ ‖m‖ ^ 2 + 2 * c + dist (P.relabel e m) u ^ 2 := by
  rw [P.norm_relabel, ← P.inner_relabel e, P.relabel_relabel_symm] at h
  rw [← P.norm_relabel e m]
  generalize P.relabel e m = m at *
  have a := (abs_le.1 (P.innerPairing.abs_norm_sub_le_pairingDist (η ∔ m) (η ∔ u))).1
  have b : dist (η ∔ m) (η ∔ u) ≤ dist m u := by grw [dist_coneAdd_coneAdd_le]; simp
  rw [Points.innerPairing_dis_eq_dist] at a
  have := pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) (show ‖η ∔ u‖ ≤ ‖η ∔ m‖ + dist m u by linarith) 2
  linarith [norm_coneAdd_sq η m, sq_nonneg (‖η ∔ m‖ - dist m u)]

end FontaineMazurTheory.Local.Lattice.Grading
