import Gln.GaussianModel.SteinbergForms.FilledFibre.AffinoidFractions.FractionAction

noncomputable section
namespace SteinbergForms.Filling.Stokes.Make
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small IsProj)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Filling.Stage (Back SectionFractionData Blocks mix)
open Cells (apart above)
open SteinbergForms.Leaf.Potential (lg)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} {Y : Set (Pt (m + 1))}
  {b : Back L} {D E : Divisor (m + 1)} {B : ℝ} {O : Set G} {a : G × Pt (m + 1) → Bop K} {p p' : Set G × ℝ} {ψ : Pt (m + 1) → ℝ}

theorem eventually_wall (A : Leaf.Annulus) {c : ℝ≥0} (p : 0 < c) (l : Fin 2 × (Fin (m + 1) → ℚ_[ℓ])) :
    ∀ᶠ l' in 𝓝 l, ∀ z : Pt (m + 1), z.base ∈ A.set 0 → c ≤ z.wall l.1 l.2 ∨ c ≤ z.wall l'.1 l'.2 → z.wall l'.1 l'.2 = z.wall l.1 l.2 := by
  have h := (A.steady (n := m + 1) ∅ 0).wall_le (half_pos p)
  filter_upwards [continuous_fst.tendsto l (mem_nhds_discrete.2 (mem_singleton l.1)), ((continuous_snd.sub (continuous_const (y := l.2))).tendsto' l 0 (sub_self _)).eventually h,
    (((continuous_const (y := l.2)).sub continuous_snd).tendsto' l 0 (sub_self _)).eventually h] with l' (e : l'.1 = l.1) a c z i
  have x := z.wall_add_le l.1 (l'.2 - l.2) l.2; have y := z.wall_add_le l.1 (l.2 - l'.2) l'.2
  replace a := (a z ⟨i, by simp⟩ l.1).trans_lt (half_lt_self p); replace c := (c z ⟨i, by simp⟩ l.1).trans_lt (half_lt_self p)
  rw [sub_add_cancel, le_max_iff] at x y; rw [e]
  dsimp only [Pi.sub_apply] at a c
  rintro (k | k) <;> obtain x | x := x <;> obtain y | y := y <;> order

variable (A W) in
def Serves (O : Set G) (n n' : ℕ) (ψ ψ' : Pt (m + 1) → ℝ) (L : Setting K (m + 1) Γ G) (f : (G × Pt (m + 1) → Bop K) × Set G × ℝ) : Prop :=
  ∀ S : L.Fun, Ripe A W n' ψ' S → ∃ (x : Bop K) (S' : L.Fun), Shrinks x (1 / (n + 1)) ∧ Ripe A W n ψ S' ∧
    ∀ y ∈ O ×ˢ region A W n, Weak (y.1 • f.2.1) (blob y.2 f.2.2) (1 / (n + 1)) (Leaf.pw n) (L.left (f.1 y) (op x • S) - S')

theorem Serves.perm {n n' ψ'} {g : Equiv.Perm Site} (h : Serves A W O n n' ψ ψ' L (a, p')) (f : ∀ s ∈ L.sites, g s = s) (o : ∀ x, (a x).On L.sitesᶜ) (l : p ≤ p') :
    Serves A W O n n' ψ ψ' L (g • a, p) := (L.copy g f).map.surjective.forall.2 fun S r => by
  obtain ⟨x, S', s, r, w⟩ := h S ⟨(isSection_copy f).1 r.1, (le_copy f).1 r.2⟩
  refine ⟨_, _, s.perm g, ⟨(isSection_copy f).2 r.1, (le_copy f).2 r.2⟩, fun y i => ?_⟩
  obtain ⟨e, n, k⟩ := (w y i).onto (Y' := blob y.2 p.2) (smul_set_mono l.1) fun _ k => le_trans k l.2
  refine ⟨g • e, ⟨by simpa [image_compl_eq g.bijective, Site.image_of_fix f] using n.off.perm g, n.deep.perm g,
    by simpa only [← Bop.rank_perm g (1 - e), smul_sub, smul_one] using n.rank⟩, ?_⟩
  simpa only [(L.copy g f).left _ n.off, map_sub, (L.copy g f).left _ (o y), (L.copy g f).smul, Pi.smul_apply] using (le_copy f).2 k

set_option maxHeartbeats 400000 in
variable (A b) in
theorem exists_rules (two : 2 ≤ m) (pB : 0 ≤ B) : ∃ 𝒮 ⊆ (fractions A b (low · (B • border m) - B)).sets, 𝒮.Countable ∧ ∀ W [Fence W], ∀ D ∈ poles W,
    ∃ E ∈ poles W, 0 ≤ E ∧ D ≤ E ∧ ∀ n, ∃ n', ∃ s ∈ 𝒮, ∀ f ∈ s, Serves A W b.home n n' (low · (E + B • border m) - (B + 1)) (low · E) L f := by
  classical
  let P := {l : Fin 2 × (Fin (m + 1) → ℚ_[ℓ]) // ‖l.2‖ = 1}
  let wall (l : P) : Wall (m + 1) := ⟨l.1.1, l.1.2, fun e => by simpa [e] using l.2⟩
  let V {k} (l : Fin k → P) : Walls m := coords m ∪ .image (l · |>.1) .univ
  let F {k} (l : Fin k → P) (N : ℕ) : Divisor (m + 1) := border m + ∑ i, .single (wall (l i)) N
  have mem {k} (l : Fin k → P) (i) : (l i).1 ∈ V l := by simp [V]
  have fence {k} (l : Fin k → P) : Fence (V l) := ⟨Finset.subset_union_left, Finset.forall_mem_union.2 ⟨Fence.norm_eq, Finset.forall_mem_image.2 fun i _ => (l i).2⟩⟩
  have pole {k} (l : Fin k → P) (N) : F l N ∈ poles (V l) := add_mem border_mem (sum_mem fun i _ => Finsupp.single_mem_supported _ _ (mem l i))
  let s {k} (l : Fin k → P) (N n n') := {f | Serves A (V l) b.home n n' (low · (F l N + B • border m) - (B + 1)) (low · (F l N)) L f}
  have main {k} (N n) (l : Fin k → P) : ∃ n', s l N n n' ∈ fractions A b (low · (B • border m) - B) ∧ ∀ᶠ l' in 𝓝 l, s l N n n' ⊆ s l' N n n' := by
    obtain ⟨r, H⟩ := eventually_acts b two (pole l N) (fun j => by
      simp only [F, map_add, Pi.add_apply, deg_border]
      exact add_pos_of_pos_of_nonneg (by positivity) (deg_nonneg (Finset.sum_nonneg (by simp)) j)) pB (.nth (A := A) n)
    obtain ⟨n', le, big⟩ := (r.le_nth.and (eventually_ge_atTop n)).exists
    refine ⟨n', H.mono fun f H S h => ?_, ?_⟩
    · obtain ⟨x, S', a, c, w⟩ := H S (Good.mono (q' := .nth n') ⟨h.1, h.2.weaken fun z i => by simp [(interior_region n').divisorWeight_eq_powNeg_of_interior (pole l N) i]⟩ le)
      exact ⟨x, S', a, ⟨c.1, c.2.weaken fun z i => ((interior_region n).divisorWeight_eq_powNeg_of_interior (widen_mem (pole l N) B) i _).le⟩, w⟩
    have cont (i) : Continuous fun l : Fin k → P => (l i).1 := (continuous_apply i).subtype_val
    filter_upwards [eventually_all.2 fun i => ((cont i).tendsto l).eventually
      (eventually_wall A (c := 1 / (n' + 1)) (by positivity) (l i).1)] with l' same f H S h
    replace same (i) {j z} (le : j ≤ n') {W : Walls m} (k : z ∈ region A W j) (w : (l i).1 ∈ W ∨ (l' i).1 ∈ W) :
        z.wall (l' i).1.1 (l' i).1.2 = z.wall (l i).1.1 (l i).1.2 :=
      same i z (set_anti A (by positivity) k.1.1) (w.imp ((region_mono le k).1.2 (l i).1) ((region_mono le k).1.2 (l' i).1))
    have reg {j} (le : j ≤ n') : region A (V l') j = region A (V l) j := Set.ext fun z => by
      constructor <;> refine fun k => ⟨⟨k.1.1, Finset.forall_mem_union.2 ⟨(Finset.forall_mem_union.1 k.1.2).1, Finset.forall_mem_image.2 fun i _ => ?_⟩⟩, k.2⟩
      exacts [(k.1.2 _ (mem l' i)).trans_eq (same i le k (.inr (mem l' i))), (k.1.2 _ (mem l i)).trans_eq (same i le k (.inl (mem l i))).symm]
    have eq {j z} (le : j ≤ n') (k : z ∈ region A (V l) j) : low z (F l' N) = low z (F l N) := by
      simp only [F, map_add, map_sum]; simp [low, wall, fun i => same i le k (.inl (mem l i))]
    obtain ⟨x, S', a, c, w⟩ := H S ⟨reg le_rfl ▸ h.1, (reg le_rfl ▸ h.2).weaken fun z i => by simp only [eq le_rfl i, le_rfl]⟩
    exact ⟨x, S', a, ⟨reg big ▸ c.1, reg big ▸ c.2.weaken fun z i => by simp only [map_add _ _ (B • _), eq big i, le_rfl]⟩, reg big ▸ w⟩
  choose n' good near using @main
  have : TopologicalSpace.SeparableSpace ℚ_[ℓ] := (Padic.denseRange_ratCast ℓ).separableSpace'
  have : SecondCountableTopology P := IsInducing.subtypeVal.secondCountableTopology
  choose T count cover using fun k N n => TopologicalSpace.countable_cover_nhds (near (k := k) N n)
  refine ⟨⋃ (k) (N) (n), (fun l => s l N n (n' N n l)) '' T k N n, by simp only [iUnion_subset_iff]; exact fun k N n => forall_mem_image.2 fun l _ => good N n l,
    by simpa using fun k N n => (count k N n).image _, fun W f D d => ?_⟩
  let l (i) : P := ⟨_, f.norm_eq _ (W.equivFin.symm i).2⟩
  have all {w} (i : w ∈ W) : ∃ i, (l i).1 = w := ⟨W.equivFin ⟨w, i⟩, by simp [l]⟩
  have e : V l = W := (Finset.union_subset f.subset (Finset.forall_mem_image.2 fun i _ => (W.equivFin.symm i).2)).antisymm fun w i => (all i).elim fun i e => e ▸ mem l i
  obtain ⟨N, le⟩ := (D.support.eventually_all.2 fun w _ => tendsto_natCast_atTop_atTop.eventually_ge_atTop (D w)).exists
  have pos : 0 ≤ F l N := add_nonneg border_nonneg (Finset.sum_nonneg (by simp))
  refine ⟨F l N, poles_mono e.le (pole l N), pos, fun w => ?_, fun n => ?_⟩
  · by_cases i : w ∈ D.support; swap; · exact (Finsupp.notMem_support_iff.1 i).trans_le (pos w)
    obtain ⟨j, e⟩ := all (d i)
    exact le_trans (by simpa [wall, e] using le w i) ((le_add_of_nonneg_of_le border_nonneg
      (Finset.single_le_sum (f := fun i => Finsupp.single (wall (l i)) (N : ℝ)) (by simp) (Finset.mem_univ j))) w)
  obtain ⟨l₀, i, h⟩ := mem_iUnion₂.1 (cover _ N n ▸ mem_univ l)
  exact ⟨n' N n l₀, _, mem_iUnion₂.2 ⟨_, N, mem_iUnion.2 ⟨n, l₀, i, rfl⟩⟩, fun f k => by simpa only [s, mem_ofPred, e] using h k⟩

theorem eventually_sites : ∀ᶠ f in fractions A b ψ, ∃ S ⊆ L.sitesᶜ, S.Countable ∧ ∀ x, (f.1 x).On S :=
  fractions_iff.2 <| .of_forall fun _ _ _ _ _ _ R => .of_forall fun t a h => by
    have off := h.off
    obtain ⟨φ, v, -, o, -, -, -, rfl⟩ := h
    obtain ⟨⟨S, s, p⟩, T, c, q⟩ := And.intro φ.exists_on v.exists_on
    refine ⟨(S ∪ T ∪ R.far) \ R.all, fun x i n => i.2 (R.subset (R.sites n)), ((s.union c).union R.isSwap.right).mono sdiff_subset, fun x => ?_⟩
    have a := t.fractionData.on_frac (R := S ∪ T ∪ R.far) ((p.inter o).mono (by grind)) (q.mono (by grind)) subset_union_right x; have c := off x
    dsimp only at c ⊢; generalize t.fractionData.frac v x φ = z at a c; clear * - a c; sites

theorem eventually_deep (k : ∀ A, Mild A (coords m) ψ) {ε : ℝ} (p : 0 < ε) : ∀ᶠ f in fractions A b ψ, ∀ x, Deep (ψ x.2 - ε) (f.1 x) :=
  fractions_iff.2 <| .of_forall fun _ _ _ _ _ h _ => (eventually_makes h (k _) p).mono fun _ h _ => h

theorem eventually_near (k : ∀ A, Mild A (coords m) ψ) (q : Request A (coords m)) : ∀ᶠ f in fractions A b ψ, ∀ (x y : G × Pt (m + 1)) γ, x.2 ∈ q.set → y.2 ∈ q.set →
    (L.toG γ * x.1)⁻¹ * y.1 ∈ f.2.1 → apart y.2 (L.toSL γ • x.2) ≤ f.2.2 → Small q.depth q.err (f.1 y - f.1 x) := fractions_of q.interior one_pos fun ν Y _ sub h R => by
  obtain ⟨C, p, a, c⟩ := ((eventually_ge_atTop 0).and ((eventually_tame (b := b) (R := R) h (k _)).and (eventually_tame (b := b) (R := R) h (mild_low border_mem 0)))).exists
  filter_upwards [a, c, eventually_narrow one_pos, eventually_err one_pos, eventually_err (div_pos q.pos four_pos), eventually_leaves univ_mem,
    eventually_of_eventually_cellData (p := fun P => q.depth + 2 * (1 + C) + 5 * P.loss ≤ P.err * P.depth) <| eventually_cellData_of_eventually_parameters <| eventually_nhdsWithin_of_forall fun e (p : 0 < e) => .of_forall fun l =>
      ((tendsto_id.const_mul_atTop p).eventually_ge_atTop (q.depth + 2 * (1 + C) + 5 * l)).mono fun _ h =>
        .of_forall fun _ => ⟨_, univ_mem, by rintro _ rfl rfl rfl - -; exact h⟩] with t a c n e₁ e₂ step big
  rintro _ ⟨φ, v, r, o, cut, -, d, rfl⟩ x y γ i j u w
  exact (t.fractionData.near d o cut p (a r) (c (by simpa using n)) (sub i) (sub j) (step.2 u) w).mono (by linarith [e₁.2.2]) (by linarith [e₂.1.2])

end SteinbergForms.Filling.Stokes.Make
