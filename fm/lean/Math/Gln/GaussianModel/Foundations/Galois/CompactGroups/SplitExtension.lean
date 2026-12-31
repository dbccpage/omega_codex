import Gln.GaussianModel.Foundations.Galois.CompactGroups.NearlyInnerAutomorphisms
import Gln.GaussianModel.Foundations.Hecke.CompactDual

noncomputable section
namespace GaussianFoundations.Galois
open Set Filter Topology Function Multiplicative Subgroup
open scoped Pointwise

section
variable {Z : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]

theorem isProperMap_of_ker {Γ : Type} [Group Γ] [TopologicalSpace Γ] (p : Z →* Γ) (c : Continuous p) (o : IsOpenMap p) (s : Surjective p)
    (k : IsCompact (p.ker : Set Z)) : IsProperMap p := by
  have e (C : Set Z) : p ⁻¹' (p '' C) = C * p.ker := Set.ext fun z =>
    ⟨fun ⟨x, m, e⟩ => ⟨x, m, x⁻¹ * z, by simp [e], by simp⟩, fun ⟨x, m, g, (k : p g = 1), e⟩ => ⟨x, m, by simp [← e, k]⟩⟩
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨c, fun C h => ?_, s.forall.2 fun z => ?_⟩
  · rw [← (o.isQuotientMap c s).isClosed_preimage, e]; exact h.mul_right_of_isCompact k
  · rw [← image_singleton, e]; exact isCompact_singleton.mul k

variable [T2Space Z] (p : Z →* Multiplicative ℝ) (h : IsProperMap p) (s : Surjective p)
include h s

open scoped Matrix.Norms.L2Operator in
theorem exists_centralizes (t) : ∃ z, p z = t ∧ ∀ g, p g = 1 → Commute z g := by
  have : CompactSpace p.ker := isCompact_iff_compactSpace.1 (h.isCompact_preimage (isCompact_singleton (x := 1)))
  let α : Z →* MulAut p.ker := MulAut.conjNormal
  have k : Continuous fun q : Z × p.ker => α q.1 q.2 := continuous_induced_rng.2 (by simp only [comp_def, α, MulAut.conjNormal_apply]; fun_prop)
  let I := {V : Set p.ker // V ∈ 𝓝 1 ∧ IsClosed V}
  have : Nonempty I := ⟨univ, univ_mem, isClosed_univ⟩
  by_contra! n
  obtain ⟨V, cover⟩ := (h.isCompact_preimage (isCompact_singleton (x := t))).elim_directed_cover (fun V : I => ⋃ x, {z | α z x * x⁻¹ ∈ V.1ᶜ})
    (fun V => isOpen_iUnion fun x => V.2.2.isOpen_compl.preimage ((k.comp (.prodMk_left x)).mul continuous_const)) (fun z m => by
      obtain ⟨g, e, n⟩ := n z m
      obtain ⟨V, a, b, l⟩ := exists_mem_nhds_isClosed_subset (compl_singleton_mem_nhds (y := 1) (x := α z ⟨g, e⟩ * (⟨g, e⟩ : p.ker)⁻¹)
        fun e => n (commutatorElement_eq_one_iff_commute.1 congr($e.symm.1)))
      exact mem_iUnion₂.2 ⟨⟨V, a, b⟩, ⟨g, e⟩, fun m => l m rfl⟩)
    fun V W => ⟨⟨V ∩ W, inter_mem V.2.1 W.2.1, V.2.2.inter W.2.2⟩, iUnion_mono fun _ _ n m => n m.1, iUnion_mono fun _ _ n m => n m.2⟩
  obtain ⟨d, ρ, c, u, small⟩ := exists_rep V.2.1
  obtain ⟨τ, tr⟩ := exists_isTrace d
  let C : Subgroup Z := ⟨⟨⟨{z | ∀ x, ρ (α z x) = ρ x}, fun a b x => by rw [α.map_mul, MulAut.mul_apply, a, b]⟩, fun x => by simp⟩,
    fun a x => by rw [← a]; simp⟩
  have : IsOpen (C.map p : Set (Multiplicative ℝ)) := isOpen_of_mem_nhds _ <| mem_of_superset
    ((MonoidHom.isOpenQuotientMap_of_isQuotientMap (h.isClosedMap.isQuotientMap h.continuous s)).isOpenMap.image_mem_nhds
      (tr.eventually_inner ρ c u (fun z => α z) k (o := 1) (by simp))) <| by
    rintro _ ⟨z, ⟨a, e⟩, rfl⟩
    refine ⟨z * a, fun x => ?_, by simp [p.mem_ker.1 a.2]⟩
    rw [α.map_mul, MulAut.conjNormal_val]
    exact (e _).trans (congrArg ρ (by simp [mul_assoc]))
  have _ : PreconnectedSpace (Multiplicative ℝ) := inferInstanceAs (PreconnectedSpace ℝ)
  obtain ⟨z, m, e⟩ := (IsClopen.eq_univ ⟨isClosed_of_isOpen _ this, this⟩ ⟨1, one_mem _⟩).ge (mem_univ t)
  obtain ⟨x, n⟩ := mem_iUnion.1 (cover e)
  exact n (small _ (by rw [map_mul, m, ← map_mul]; simp))

theorem exists_central (t) : ∃ z ∈ Subgroup.center Z, p z = t := by
  rcases eq_or_ne t.toAdd 0 with e | n
  · exact ⟨1, one_mem _, p.map_one.trans e.symm⟩
  obtain ⟨z, rfl, c⟩ := exists_centralizes p h s t
  have (r : ℝ) : ofAdd (r * (p z).toAdd) ∈ p '' {w | Commute z w} := by
    refine Rat.denseRange_cast.induction_on r
      ((h.isClosedMap _ (isClosed_eq (continuous_const_mul z) (continuous_mul_const z))).preimage (by fun_prop)) fun q => ?_
    obtain ⟨w, e, k⟩ := exists_centralizes p h s (ofAdd ((p z).toAdd / q.den))
    have := (k (z / w ^ q.den) (toAdd.injective (by simp [e, mul_div_cancel₀]))).mul_right (.self_pow w q.den)
    exact ⟨w ^ q.num, .zpow_right (by simpa using this.symm) _, toAdd.injective (by simp [e, Rat.cast_def]; ring)⟩
  refine ⟨z, mem_center_iff.2 fun y => ?_, rfl⟩
  obtain ⟨w, k, e⟩ := this ((p y).toAdd / (p z).toAdd)
  rw [div_mul_cancel₀ _ n] at e
  simpa using ((c (y / w) (by simp [e])).mul_right k).eq.symm

end

section
variable {Z : Type} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [T2Space Z] (p : Z →* Multiplicative ℝ)
  (h : IsProperMap p) (s : Surjective p)
include h s

theorem exists_char_of_ker {a : Z} (k : p a = 1) (n : a ≠ 1) : ∃ χ : Z →* Circle, Continuous χ ∧ χ a ≠ 1 := by
  obtain ⟨z, e⟩ := s (ofAdd 1)
  have h : IsProperMap fun z => (p z).toAdd := h
  have : IsClosed (zpowers z : Set Z) := (isProperMap_of_comp_of_t2 (f := fun n : ℤ => z ^ n) continuous_of_discreteTopology h.continuous
    (by simpa [comp_def, e] using Int.isClosedEmbedding_coe_real.isProperMap)).isClosed_range
  have : CompactSpace (Z ⧸ zpowers z) := ⟨((h.isCompact_preimage (isCompact_Icc (a := 0) (b := 1))).image
    QuotientGroup.continuous_mk).of_isClosed_subset isClosed_univ <| QuotientGroup.forall_mk.2 fun w _ =>
      ⟨w / z ^ ⌊(p w).toAdd⌋, by simp [e, (Int.fract_lt_one _).le], by simp [(QuotientGroup.eq_one_iff z).2 (mem_zpowers z)]⟩⟩
  obtain ⟨χ, n⟩ := HeckeCharacters₂.exists_char (a := (a : Z ⧸ zpowers z)) fun m => by
    obtain ⟨i, rfl⟩ := (QuotientGroup.eq_one_iff a).1 m
    simp [show i = 0 by simpa [e] using congr(toAdd $k)] at n
  exact ⟨χ.toMonoidHom.comp (QuotientGroup.mk' _), χ.continuous.comp QuotientGroup.continuous_mk, n⟩

theorem injective_of_minimal (min : ∀ S : Subgroup Z, IsClosed (S : Set Z) → (∀ t, ∃ z ∈ S, p z = t) → ∀ z, z ∈ S) : Injective p := by
  refine (injective_iff_map_eq_one p).2 fun a k => by_contra fun n => ?_
  obtain ⟨χ, c, n⟩ := exists_char_of_ker p h s k n
  let B : AddSubgroup ℝ := (p.ker.map χ).toAddSubgroup.comap Circle.expHom
  have closed : IsClosed (B : Set ℝ) := ((h.isCompact_preimage (isCompact_singleton (x := 1))).image c).isClosed.preimage Circle.exp.continuous
  obtain d | ⟨b, e⟩ := B.dense_or_cyclic
  · refine n (min χ.ker (isClosed_eq c continuous_const) (s.forall.2 fun z => ?_) a)
    obtain ⟨g, k : p g = 1, e : χ g = Circle.exp _⟩ := closed.closure_subset (d (χ z : ℂ).arg)
    exact ⟨z / g, by simp [e], by simp [k]⟩
  have mul {x : ℝ} {g} (k : p g = 1) (m : χ g = .exp x) : ∃ i : ℤ, i • b = x := AddSubgroup.mem_closure_singleton.1 (e.le ⟨g, k, m⟩)
  obtain ⟨i, e⟩ := mul (x := 2 * Real.pi) p.map_one (by simp)
  have ne : (i : ℝ) ≠ 0 := fun z => by simp [z, Real.pi_ne_zero] at e
  have h : IsProperMap fun z => (p z).toAdd := h
  obtain ⟨g, rfl : g ^ i = a⟩ := min (zpowGroupHom i : Z →* Z).range (isProperMap_of_comp_of_t2 (continuous_zpow i) h.continuous
    (by simpa [comp_def] using (Homeomorph.mulLeft₀ _ ne).isProperMap.comp h)).isClosed_range (fun t =>
      have ⟨z, e⟩ := s (ofAdd (t.toAdd / i))
      ⟨z ^ i, ⟨z, rfl⟩, toAdd.injective (by simp [e, mul_div_cancel₀ _ ne])⟩) a
  obtain ⟨j, f⟩ := mul (g := g) (toAdd.injective (mul_left_cancel₀ ne (by simpa using congr(toAdd $k)))) (Circle.exp_arg _).symm
  exact n (by rw [map_zpow, ← Circle.exp_arg (χ g), ← f, ← Circle.exp_zsmul, smul_comm, e, Circle.exp_zsmul]; simp)

end

open scoped IsMulCommutative in
theorem exists_section {Z : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [T2Space Z] (p : Z →* Multiplicative ℝ)
    (h : IsProperMap p) (s : Surjective p) : ∃ s : Multiplicative ℝ →* Z, Continuous s ∧ (∀ t, p (s t) = t) ∧ ∀ t z, Commute (s t) z := by
  let P (S : Subgroup Z) := IsClosed (S : Set Z) ∧ ∀ t, ∃ z ∈ S, p z = t
  obtain ⟨H, le, ⟨closed, onto⟩, min⟩ : ∃ H ≤ Subgroup.center Z, Minimal P H := by
    refine zorn_le_nonempty₀ (α := (Subgroup Z)ᵒᵈ) {S | P S} (fun (C : Set (Subgroup Z)) sub chain S m => ?_) (center Z)
      ⟨centralizer_univ (G := Z) ▸ Set.isClosed_centralizer _, exists_central p h s⟩
    refine ⟨(sInf C : Subgroup Z), ⟨isClosed_biInter fun _ m => (sub m).1, fun t => ?_⟩, fun _ m => sInf_le (s := C) m⟩
    have : Nonempty C := ⟨S, m⟩
    have k (S : C) := (h.isCompact_preimage (isCompact_singleton (x := t))).inter_left (sub S.2).1
    obtain ⟨z, e⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ (fun S T : C =>
      have ⟨U, m, a, b⟩ := chain.directedOn S.1 S.2 T.1 T.2
      ⟨⟨U, m⟩, inter_subset_inter_left _ a, inter_subset_inter_left _ b⟩) (fun S => (sub S.2).2 t) k fun S => (k S).isClosed
    replace e := mem_iInter.1 e
    exact ⟨z, mem_sInf.2 fun S m => (e ⟨S, m⟩).1, (e ⟨S, m⟩).2⟩
  have : IsMulCommutative H := ⟨⟨fun a b => Subtype.ext (mem_center_iff.1 (le b.2) a)⟩⟩
  let q := p.comp H.subtype
  have h : IsProperMap q := h.restrict closed
  have s : Surjective q := fun t => have ⟨z, m, e⟩ := onto t; ⟨⟨z, m⟩, e⟩
  let e := MulEquiv.ofBijective q ⟨injective_of_minimal q h s fun S c o z => (mem_map_iff_mem H.subtype_injective).1 <|
    min (y := S.map H.subtype) ⟨closed.isClosedMap_subtype_val _ c, fun t => have ⟨z, m, e⟩ := o t; ⟨z, ⟨z, m, rfl⟩, e⟩⟩
      (map_subtype_le S) z.2, s⟩
  exact ⟨H.subtype.comp e.symm, continuous_subtype_val.comp ((h.isClosedMap.isQuotientMap h.continuous s).continuous_iff.2
    (continuous_id.congr fun z => (e.symm_apply_apply z).symm)), e.apply_symm_apply, fun t z => (mem_center_iff.1 (le (e.symm t).2) z).symm⟩

end GaussianFoundations.Galois
