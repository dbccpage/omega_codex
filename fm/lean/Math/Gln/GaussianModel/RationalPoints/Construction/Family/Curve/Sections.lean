import Gln.GaussianModel.RationalPoints.Construction.Family.Curve.PointConditions

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Topology Lin.Sub Module Finsupp
open scoped ENNReal
variable {k : Type} [Field k] [Ground k] {ι κ β β' : Type} [Finite ι] [Finite κ] [Finite β] [Finite β'] {L : Lin} [Module k L.M] [Linear k L] [Ranked L]
  {w : β → M k → k} {w' : β' → M k → k} {m : M k → k} {a : ℤ} {G : Set (M k)} {S T : Finset (M k)} {D E : M k →₀ ℤ} {F F' : M k → L.Sub ι}
  {N : L.Sub (β × ι)} {h ε : ℝ}

omit [Finite β] in
theorem inSystem_sec (D : M k →₀ ℤ) : InSystem (secBasis D) := (isBasis_sec D).inSystem

theorem InSystem.exists_regular (h : InSystem w) (u : M k) : evalAt ι w u = 0 ∨ ∃ g : M k → k, g u ≠ 0 ∧ (∀ᶠ s in cofinite, g s ≠ 0) ∧
    ∀ i b, RegularAt (fun s => (g s • evalAt ι w s) i b) u := by
  classical
  have := Fintype.ofFinite β
  obtain ⟨U, a, s, m⟩ := h
  by_cases! z : ∀ b, w b u = 0
  · exact .inl (ext_act fun x => by ext; simp [act_evalAt, z])
  obtain ⟨c, z⟩ := z
  refine .inr ⟨(w c)⁻¹, by simpa, by simpa using s.eventually_ne_zero (m c) fun e => z (congrFun e u), fun i b => ?_⟩
  have r b := s.regularAt (m b) (m c) z
  simp only [evalAt, scalarMatrixOf, Matrix.smul_apply, Matrix.of_apply, act_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← mul_assoc,
    Pi.inv_apply, ← div_eq_inv_mul]
  exact .sum _ fun b _ => by simpa only [mul_div_right_comm] using (r b).mul (.const _)

theorem InSystem.eventually_lt [Uncountable k] (s : InSystem w) {u} (l : h < rk (N.scalarMap₂ (evalAt ι w u))) : ∀ᶠ v in cofinite, h < rk (N.scalarMap₂ (evalAt ι w v)) := by
  obtain z | ⟨g, n, e, r⟩ := s.exists_regular (ι := ι) u
  · exact .of_forall fun _ => l.trans_le (by simp [z, rk_bot])
  by_contra! f
  refine l.not_ge ?_
  simpa [scalarMap_smul _ _ n] using (GoodAt.const (p := u) (⊥ : L.Sub ι)).excess_le_of_zariskiDense (N := N) (A := fun s => g s • evalAt ι w s) (r := h) r <|
    zDense_of_infinite <| frequently_cofinite_iff_infinite.1 <| (f.and_eventually e).mono fun v h => ⟨.const _, by simpa [scalarMap_smul _ _ h.2] using h.1⟩

omit [Finite β] in
theorem IsBasis.add (h : IsBasis w a) (c : M k) : IsBasis (fun b u => w b (u + c)) a :=
  ⟨h.indep.map' (.funLeft k k (· + c)) (LinearMap.ker_eq_bot.2 (LinearMap.funLeft_injective_of_surjective _ _ _ (add_right_surjective c))), by
    simpa only [composed, Submodule.map_span, ← Set.range_comp] using! h.system.add c⟩

theorem exists_sec_eq (d : D.degree = E.degree) (s : divSum D = divSum E) : ∃ m : M k → k, (∀ u, m u ≠ 0) ∧ Sec D = scaled m (Sec E) :=
  let ⟨m, h, n⟩ := exists_unit_sec (E := D - E) (by simp [d]) (by simp [s]); ⟨m, n, by simp [scaled_sec h n]⟩

variable [Uncountable k]

theorem IsFamily.tame (h : IsFamily F) : Curve.Tame {u | GoodAt F u} F where
  general := h.goodAt
  rk_eq h := h.rk_eq
  le {β _ w N u} s i g := by
    obtain z | ⟨m, n, e, r⟩ := s.exists_regular (ι := ι) u
    · simp [z]
    rw [← scalarMap_le_iff_le_scalarComap, ← excess_eq_zero₂, ← scalarMap_smul _ _ n]
    refine le_antisymm (GoodAt.excess_le_of_zariskiDense (A := fun s => m s • evalAt ι w s) g r (zDense_of_infinite ?_)) (exc_nonneg ..)
    exact frequently_cofinite_iff_infinite.1 <| (i.frequently_cofinite.and_eventually e).mono fun v h =>
      ⟨h.1.1, by rw [scalarMap_smul _ _ h.2, excess_eq_zero₂.2 (scalarMap_le_iff_le_scalarComap.2 h.1.2)]⟩

omit [Module k L.M] [Linear k L] in
theorem genericRank_eq_of_eventually {X : Type} [Variety k X] {F : X → L.Sub ι} (e : ∀ᶠ p in general X, rk (F p) = h) : generalFibreRank F = h :=
  (tendsto_nhds_of_eventually_eq e).limUnder_eq

theorem infinite_of_general (g : ∀ᶠ u in general (M k), u ∈ G) : G.Infinite :=
  frequently_cofinite_iff_infinite.1 (g.frequently.filter_mono general_le_cofinite)

theorem exists_finset_sum (g : ∀ᶠ u in general (M k), u ∈ G) (n : ℕ) (c : M k) : ∃ T : Finset (M k), ↑T ⊆ G ∧ T.card = n + 2 ∧ ∑ u ∈ T, u = c := by
  classical
  obtain ⟨T, t, rfl⟩ := (infinite_of_general g).exists_subset_card_eq n
  obtain ⟨c, rfl⟩ := add_right_surjective (∑ u ∈ T, u) c
  obtain ⟨c, rfl⟩ := zsmul_surjective (a := 2) (by simp) c
  have a := g.and (general_notMem T.countable_toSet)
  have b := (Morphism.general (φ := fun u : M k => (2 : ℤ) • c - u) (by fun_prop) (Equiv.subLeft _).surjective).eventually a
  obtain ⟨u, a, b, d⟩ := (a.and (b.and (general_notMem ((finite_torsion (a := 2) (by simp)).image (c - ·)).countable))).exists
  have : u ≠ (2 : ℤ) • c - u := fun e => d ⟨c - u, by rw [eq_sub_iff_add_eq] at e; simp only [Set.mem_ofPred, smul_sub, ← e]; abel, by simp⟩
  refine ⟨insert u (insert ((2 : ℤ) • c - u) T), by simp_all [Set.insert_subset_iff], by simp_all, ?_⟩
  rw [Finset.sum_insert (by simp_all), Finset.sum_insert b.2]; beta_reduce; abel

namespace Curve
variable [Complete L]

omit [Uncountable k] in
theorem eventually_sections_le (w : β → M k → k) (F : M k → L.Sub ι) : ∀ᶠ u in general (M k), sections w F ≤ (F u).scalarComap (evalAt ι w u) := by
  have c : IsClosed {N : L.Sub (β × ι) | ∀ᶠ u in general (M k), N ≤ (F u).scalarComap (evalAt ι w u)} := IsSeqClosed.isClosed fun _ _ h t => by
    simp only [Set.mem_ofPred] at h ⊢; exact (eventually_countable_forall.2 h).mono fun _ => le_of_tendsto' t
  exact c.mem_of_tendsto (Flag.tendsto_lub _) (.of_forall fun s => (s.eventually_all.2 fun N _ => N.2).mono fun _ => Finset.sup_le)

omit [Uncountable k] in
theorem le_sections : N ≤ sections w F ↔ ∀ᶠ u in general (M k), N ≤ (F u).scalarComap (evalAt ι w u) :=
  ⟨fun l => (eventually_sections_le w F).mono fun _ => l.trans, fun h => Flag.le_lub (fun N : Subtype _ => N.1) ⟨N, h⟩⟩

section
omit [Uncountable k]

theorem sections_mono (l : ∀ᶠ u in general (M k), F u ≤ F' u) : sections w F ≤ sections w F' := le_sections.2 <| by
  filter_upwards [l, eventually_sections_le w F] with u l h using h.trans (scalarComap_mono _ l)

theorem sections_congr (e : ∀ᶠ u in general (M k), F u = F' u) : sections w F = sections w F' :=
  (sections_mono (e.mono fun _ => Eq.le)).antisymm (sections_mono (e.mono fun _ => Eq.ge))

theorem sections_inf : sections w (fun u => F u ⊓ F' u) = sections w F ⊓ sections w F' := eq_of_forall_le_iff fun _ => by simp [le_sections, scalarComap_inf]
@[simp] theorem sections_top : sections w (fun _ => (⊤ : L.Sub ι)) = ⊤ := top_unique (le_sections.2 (by simp))

theorem sections_kcomap (f : Matrix ι κ k) : sections w (fun u => (F u).scalarComap f) = (sections w F).scalarComap (kroneckerOneLeft β f) := eq_of_forall_le_iff fun N => by
  rw [← scalarMap_le_iff_le_scalarComap, le_sections, le_sections]
  simp only [scalarMap_le_iff_le_scalarComap]; simp only [SetLike.le_def, mem_scalarComap, act_evalAt_kroneckerOneLeft]

theorem rk_sections_le (i : LinearIndependent k w) (h : ∀ b, w b ∈ scaled m (.span k (.range w'))) (n : ∀ᶠ u in general (M k), m u ≠ 0) :
    rk (sections w F) ≤ rk (sections w' F) := by
  obtain ⟨N, l, c⟩ := transfer (N := sections w F) (K := ⊥) (fun x _ => coeff_mem h) fun x => eq_zero_of_evalAt i
  exact excess_bot₂ (sections w F) ▸ l.trans (rk_mono (le_sections.2 (by filter_upwards [n, eventually_sections_le w F] with u using c u _)))

theorem rk_sections_eq (i : LinearIndependent k w) (i' : LinearIndependent k w') (h : .span k (.range w) = scaled m (.span k (.range w')))
    (n : ∀ u, m u ≠ 0) : rk (sections w F) = rk (sections w' F) :=
  (rk_sections_le i (h ▸ mem_span_self w) (.of_forall n)).antisymm
    (rk_sections_le (m := m⁻¹) i' (by rw [h, scaled_inv_scaled n]; exact mem_span_self w') (by simp [n]))

theorem defect_le_height (F : M k → L.Sub ι) (D) : .ofReal (defect F D) ≤ height F := le_iSup (fun D => ENNReal.ofReal (defect F D)) D

theorem le_rk_sections (b : IsBasis w a) (f : height F ≠ ⊤) : a * generalFibreRank F - (height F).toReal ≤ rk (sections w F) := by
  obtain ⟨m, D, n, rfl, e⟩ := b.system
  have := (ENNReal.ofReal_le_iff_le_toReal f).1 (defect_le_height F D)
  rw [rk_sections_eq b.indep (isBasis_sec D).indep (by simpa using e) n]; rw [defect] at this; linarith

theorem height_congr (e : ∀ᶠ u in general (M k), F u = F' u) : height F = height F' := by
  have : generalFibreRank F = generalFibreRank F' := congrArg lim (map_congr (e.mono fun _ => congrArg rk))
  simp only [height, defect, sections_congr e, this]

theorem rk_sections_vanishing (D : M k →₀ ℤ) (T) : rk (sections (secBasis D) F ⊓ cut (secBasis D) T ⊥) ≤ rk (sections (secBasis (D - divOf T)) F) := by
  obtain ⟨N, l, c⟩ := transfer (N := sections (secBasis D) F ⊓ cut (secBasis D) T ⊥) (K := ⊥) (w' := secBasis (D - divOf T)) (m := theta T)
    (fun x m i g => by simpa [vanishing_sec] using coeff_mem_vanishing (secBasis_mem D) m.2 i g) fun x => eq_zero_of_evalAt (isBasis_sec D).indep
  rw [excess_bot₂] at l
  refine l.trans (rk_mono (le_sections.2 ?_))
  filter_upwards [general_notMem T.countable_toSet, eventually_sections_le (secBasis D) F] with u n h using c u _ (by simpa using n) (inf_le_left.trans h)

end

namespace Tame
variable (t : Tame G F)
include t

theorem sections_le (s : InSystem w) {u} (m : u ∈ G) : sections w F ≤ (F u).scalarComap (evalAt ι w u) :=
  t.le s (infinite_of_general (t.general.and (eventually_sections_le w F))) m

theorem sections_le_cut (s : InSystem w) (l : ↑S ⊆ G) : sections w F ≤ cut w S F := le_cut.2 fun _ m => t.sections_le s (l m)

theorem tendsto_cut (s : InSystem w) {S : ℕ → Finset (M k)} (l : ∀ n, ↑(S n) ⊆ G) (m : Monotone S) (large : Tendsto (fun n => (S n).card) atTop atTop) :
    Tendsto (fun n => cut w (S n) F) atTop (𝓝 (sections w F)) := by
  have i : (⋃ n, (S n : Set (M k))).Infinite := fun f => (large.eventually_gt_atTop f.toFinset.card).exists.elim fun n h =>
    h.not_ge (Finset.card_le_card fun u m => by simpa using ⟨n, m⟩)
  have e : (Flag.glb fun n => cut w (S n) F) = sections w F := le_antisymm
    (le_sections.2 <| t.general.mono fun _ => t.le s <| i.mono <| Set.iUnion_subset fun n u m =>
      ⟨l n m, le_cut.1 (Flag.glb_le (fun n => cut w (S n) F) n) u m⟩) (Flag.le_glb fun n => t.sections_le_cut s (l n))
  refine e ▸ ((Flag.tendsto_finset_inf_glb _).comp (tendsto_finset_range.comp (tendsto_add_atTop_nat 1))).congr fun n => ?_
  exact le_antisymm (Finset.inf_le (by simp)) (Finset.le_inf fun j h => cut_anti (m (Finset.mem_range_succ_iff.1 h)))

theorem exists_cut (s : InSystem w) (pos : 0 < ε) : ∃ S : Finset (M k), ↑S ⊆ G ∧ dist (cut w S F) (sections w F) < ε := by
  let e := ((infinite_of_general t.general).natEmbedding G).trans (.subtype _)
  have l n : ↑((Finset.range n).map e) ⊆ G := by simp [Set.subset_def, e]
  exact (Metric.tendsto_nhds.1 (t.tendsto_cut s l (fun _ _ h => by simpa) (by simpa using! tendsto_id)) ε pos).exists.elim fun n h => ⟨_, l n, h⟩

theorem defect_le_of_sum (l : ↑T ⊆ G) (d : E.degree = D.degree + T.card) (s : ∑ u ∈ T, u = divSum E - divSum D) : defect F D ≤ defect F E := by
  obtain ⟨m, n, e⟩ := exists_sec_eq (D := E - divOf T) (E := D) (by simp [d]) (by simp [s])
  have a := rk_le_of_cut (t.sections_le_cut (inSystem_sec E) l) fun u m => t.rk_eq (l m)
  grw [rk_sections_vanishing, rk_sections_eq (isBasis_sec (E - divOf T)).indep (isBasis_sec D).indep (by simpa using e) n] at a
  simp only [defect, d]; push_cast; linarith

theorem defect_mono (d : D.degree + 2 ≤ E.degree) : defect F D ≤ defect F E := by
  obtain ⟨n, d⟩ := Int.le.dest d
  obtain ⟨T, l, c, s⟩ := exists_finset_sum t.general n (divSum E - divSum D)
  exact t.defect_le_of_sum l (by omega) s

theorem tendsto_defect {α : Type*} {l : Filter α} {D : α → M k →₀ ℤ} (large : Tendsto (fun n => (D n).degree) l atTop) :
    Tendsto (fun n => .ofReal (defect F (D n))) l (𝓝 (height F)) := by
  refine tendsto_order.2 ⟨fun c h => ?_, fun c h => .of_forall fun n => (defect_le_height ..).trans_lt h⟩
  obtain ⟨E, h⟩ := lt_iSup_iff.1 h
  exact (large.eventually_ge_atTop _).mono fun n d => h.trans_le (ENNReal.ofReal_le_ofReal (t.defect_mono d))

theorem defect_nonneg (pos : 0 < D.degree) : 0 ≤ defect F D := by
  obtain ⟨S, l, c⟩ := (infinite_of_general t.general).exists_subset_card_eq (D.degree.toNat + 1)
  obtain ⟨u, g⟩ := t.general.exists
  rw [defect, sub_nonneg, ← (isBasis_sec D).card_eq pos]
  exact (rk_mono (t.sections_le_cut (inSystem_sec D) l)).trans
    (rk_cut_of_gt (isBasis_sec D) (fun u m => t.rk_eq (l m)) (by omega) (t.rk_eq g ▸ rk_nonneg _))

theorem tendsto_defect_real {α : Type*} {l : Filter α} {D : α → M k →₀ ℤ} (f : height F ≠ ⊤) (large : Tendsto (fun n => (D n).degree) l atTop) :
    Tendsto (fun n => defect F (D n)) l (𝓝 (height F).toReal) :=
  ((ENNReal.tendsto_toReal f).comp (t.tendsto_defect large)).congr' ((large.eventually_gt_atTop 0).mono fun _ h => ENNReal.toReal_ofReal (t.defect_nonneg h))

theorem exists_uniform (lt : h < defect F D) : ∃ (G₀ : Finset (M k)) (ℓ : ℕ), ↑G₀ ⊆ G ∧ ∀ {β : Type} [Finite β] {w : β → M k → k} {a S}, IsBasis w a →
    G₀ ⊆ S → ↑S ⊆ G → ℓ ≤ a → a + ℓ ≤ S.card → rk (cut w S F) ≤ a * generalFibreRank F - h := by
  classical
  let D₁ := D + single 0 1
  obtain ⟨G₀, g, near⟩ := t.exists_cut (inSystem_sec D₁) (sub_pos.2 lt)
  set C := cut (secBasis D₁) G₀ F
  have few : ∀ᶠ q in cofinite, rk (C ⊓ scalarKer (evalAt ι (secBasis D₁) q)) ≤ D.degree * generalFibreRank F - h := by
    have a := rk_sections_vanishing (F := F) D₁ {0}
    rw [show D₁ - divOf {0} = D by simp [D₁], cut, Finset.inf_singleton] at a
    have b := rk_le_rk_add_excess (C ⊓ scalarKer (evalAt ι (secBasis D₁) 0)) (sections (secBasis D₁) F ⊓ scalarKer (evalAt ι (secBasis D₁) 0))
    grw [excess_inf_right_le, excess_le_dist₂] at b
    refine ((inSystem_sec D₁).eventually_lt (N := C) (u := 0) (h := rk C - (D.degree * generalFibreRank F - h)) ?_).mono fun q l => ?_
    · rw [defect] at near; simp only [Pi.bot_apply] at a; linarith [rk_kexact (evalAt ι (secBasis D₁) 0) C]
    · linarith [rk_kexact (evalAt ι (secBasis D₁) q) C]
  obtain ⟨B, hB⟩ := (eventually_cofinite.1 few).exists_finset
  refine ⟨G₀, D.degree.natAbs + G₀.card + B.card + 1, g, fun {β} _ w a S b l s big long => ?_⟩
  obtain ⟨m, E, n, rfl, e⟩ := b.system
  have c := Finset.card_sdiff_of_subset l
  obtain ⟨T, l', c', good⟩ : ∃ T ⊆ S \ G₀, T.card = E.degree - D.degree ∧ divSum D - divSum E + ∑ u ∈ T, u ∉ B := by
    obtain ⟨T, l, c'⟩ := Finset.exists_subset_card_eq (s := S \ G₀) (n := (E.degree - D.degree - 1).toNat) (by omega)
    have := Finset.card_sdiff_of_subset l
    obtain ⟨u, i, o⟩ := Finset.exists_mem_notMem_of_card_lt_card (t := (S \ G₀) \ T) (s := B.image (· - (divSum D - divSum E + ∑ u ∈ T, u)))
      (Finset.card_image_le.trans_lt (by omega))
    rw [Finset.mem_sdiff] at i
    exact ⟨.cons u T i.2, Finset.cons_subset.2 ⟨i.1, l⟩, by rw [Finset.card_cons]; omega,
      fun m => o (Finset.mem_image.2 ⟨_, m, by rw [Finset.sum_cons]; abel⟩)⟩
  set q := divSum D - divSum E + ∑ u ∈ T, u
  obtain ⟨m', n', e'⟩ := exists_sec_eq (D := E - divOf T) (E := D₁ - divOf {q}) (by simp [D₁, c']) (by simp [D₁, q]; abel)
  obtain ⟨N, r, p⟩ := transfer (N := cut w S F ⊓ cut w T ⊥) (K := ⊥) (w' := secBasis (D₁ - divOf {q})) (m := m * (theta T * m'))
    (fun x h i g => by simpa only [e, vanishing_scaled n, vanishing_sec, e', scaled_scaled, span_secBasis] using coeff_mem_vanishing (mem_span_self w) h.2 i g)
    fun x => eq_zero_of_evalAt b.indep
  obtain ⟨N', r', p'⟩ := transfer (N := N) (K := ⊥) (w := fun b => theta {q} * secBasis (D₁ - divOf {q}) b) (w' := secBasis D₁) (m := 1)
    (fun x _ => coeff_mem fun b => by simpa only [scaled_one, span_secBasis] using! ((vanishing_sec D₁ {q}).ge ⟨_, secBasis_mem _ b, rfl⟩).1) fun x z => by
      obtain ⟨S, l, c⟩ := (Set.finite_singleton q).infinite_compl.exists_subset_card_eq ((D₁ - divOf {q}).degree.toNat + 1)
      exact eq_zero_of_evalAt (isBasis_sec _).indep <| ((isSystem_sec _).determined (S := S) (by omega)).evalAt (secBasis_mem (D₁ - divOf {q})) fun u m =>
        (smul_eq_zero.1 ((act_evalAt_mul u).symm.trans (z u))).resolve_left (by simpa using l m)
  have fin : N' ≤ C ⊓ scalarKer (evalAt ι (secBasis D₁) q) := by
    refine le_inf (le_cut.2 fun u g => p' u _ one_ne_zero fun x h => ?_) (p' q _ one_ne_zero fun x _ => by rw [mem_scalarComap, act_evalAt_mul]; simp)
    rw [mem_scalarComap, act_evalAt_mul]
    exact smul_mem _ _ (p u _ (by simpa [n, n'] using fun m => (Finset.mem_sdiff.1 (l' m)).2 g) (le_cut.1 inf_le_left u (l g)) h)
  have sub := l'.trans Finset.sdiff_subset
  rw [excess_bot₂] at r r'
  grw [rk_le_of_cut (cut_anti sub) fun u m => t.rk_eq (s (sub m)), r, r', fin, not_not.1 ((hB q).not.1 good),
    show (T.card : ℝ) = E.degree - D.degree from mod_cast c']
  linarith

end Tame
end Curve
end GaussianFoundations.Points.Construction
