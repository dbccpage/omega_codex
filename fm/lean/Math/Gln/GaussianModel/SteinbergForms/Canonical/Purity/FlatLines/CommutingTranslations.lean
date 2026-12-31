import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Lemmas
import Gln.GaussianModel.SteinbergForms.Model.CartanDecomposition
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ergodic.Main
import Gln.GaussianModel.SteinbergForms.FilledFibre.GenericFibre.FilledFibres
import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.EmbeddingPoints

namespace SteinbergForms.Canonical.Folding.Flats
open GaussianFoundations.Ideles Filter Topology Set SteinbergForms.Filling SteinbergForms.Filling.Ergodic
open MeasureTheory (MeasureSpace Measure volume)
open scoped MatrixGroups Pointwise BigOperators

theorem exists_mixes_in {Λ G H : Type} [Group Λ] [Countable Λ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasureSpace (G × H)] [BorelSpace (G × H)] [T2Space (G × H)] [SecondCountableTopology (G × H)] [LocallyCompactSpace (G × H)]
    [(volume : Measure (G × H)).IsHaarMeasure] [(volume : Measure (G × H)).IsMulRightInvariant] {d : Λ →* G × H} [IsLattice d] {N : Subgroup G}
    (gap : IsLattice.Gap d fun s : N => (s.1, 1)) {π : G → N} (cont : Continuous π) (one : π 1 = 1) (comm : ∀ x, ∀ g ∈ N, Commute ((π x).1⁻¹ * x) g)
    {ε : ℝ} (e : 0 < ε) : ∃ (k : ℕ) (g : Fin (k + 1) → G), (∀ j, g j ∈ N) ∧ Mixes d g ε := by
  obtain ⟨k, g, h⟩ := exists_mix (ι := (MonoidHom.inl G H).comp N.subtype) gap (π := (π ·.1)) ((continuous_subtype_val.comp (cont.comp continuous_fst)).prodMk continuous_const) one
    (fun x g => .prod (comm x.1 g g.2) (.one_right _)) e
  obtain ⟨C, c, m⟩ := IsLattice.cocompact (d := d)
  choose β m using m
  refine ⟨k, (g ·), (g · |>.2), (β ⟨·, 1⟩), _, c.union (c.mul (finite_range fun j => ((g j).1, 1)).isCompact), fun _ => .inl (m _), fun δ pos V v => ?_⟩
  obtain ⟨S, p, p0, p1, h⟩ := h δ pos V v
  refine ⟨S.map (.subtype _), Function.extend Subtype.val p 0, Function.extend_nonneg p0 le_rfl, by simpa [Subtype.val_injective.extend_apply] using p1, fun T t f b s x => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ F : _ → ℝ, f = (F · * T) := ⟨(f · / T), by simp [t.ne']⟩
  simp only [← sub_mul, abs_mul, abs_of_pos t, mul_le_mul_iff_left₀ t] at s
  obtain ⟨M, h⟩ := h (fun x => f (d (β x) * x)) (fun x => by simpa [t] using b _) fun γ x y k =>
    s (β y * γ * (β x)⁻¹) _ (.inl (m x)) _ (.inl (m y)) (by simpa [mul_assoc] using k)
  replace h (x : G) := h (x, 1)
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, MonoidHom.inl_apply, Prod.mk_mul_mk, mul_one, abs_le] at h
  simp only [Finset.sum_map, Function.Embedding.coe_subtype, Subtype.val_injective.extend_apply, ← mul_assoc (p _), ← Finset.sum_mul, ← add_mul, avg, ← Finset.expect_mul]
  refine ⟨fun y => mul_le_mul_of_nonneg_right (by linarith [(h x).1.1, (h y).1.2]) t.le, (mul_right_surjective₀ t.ne').forall.2 fun c => ?_⟩
  have q (a : ℝ) : max (a * T) 0 = max a 0 * T := by rw [max_mul_of_nonneg _ _ t.le, zero_mul]
  simp only [← sub_mul, q, ← mul_assoc (p _), ← Finset.sum_mul, ← add_mul, mul_le_mul_iff_left₀ t]
  have l (y) : max (𝔼 j, f (d (β y) * y * ((g j).1, 1)) - c) 0 ≤ max (avg ((MonoidHom.inl G H).comp N.subtype ∘ g) (fun x => f (d (β x) * x)) y - c) 0 + δ := by
    have := Finset.expect_le Finset.univ_nonempty fun j _ => (abs_le.1 (s (β y * (β (y * ((g j).1, 1)))⁻¹) _ (.inl (m (y * ((g j).1, 1)))) _
      (.inr (mul_mem_mul (m y) ⟨j, rfl⟩)) (by convert mem_of_mem_nhds v; simp only [_root_.map_mul, map_inv]; group))).2
    rw [Finset.expect_sub_distrib] at this
    simp only [avg, Function.comp, MonoidHom.comp_apply, Subgroup.coe_subtype, MonoidHom.inl_apply]; grind only [max_def]
  refine (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (l _) (p0 y)).trans ?_
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p1]
  have a := (h x).1.1; have b := (h x).2 c
  clear * - a b pos; grind only [max_def]

variable [Datum] {S : Finset (Place F)} {e f : Away S}

variable (e) in
def quiet : Subgroup (NormOneGroup D (Away S)) where
  carrier := {x | e • x.1.1 = e • 1}
  one_mem' := rfl
  mul_mem' {x y} (a : _ = _) (b : _ = _) := show e • (x.1.1 * y.1.1) = _ by rw [← smul_mul_assoc, a, smul_mul_assoc, one_mul, b]
  inv_mem' {x} (a : _ = _) := show e • (x.1⁻¹).1 = _ by simpa using congr($a * (x.1⁻¹).1).symm

theorem mem_trivialPart_iff {x} : x ∈ quiet e ↔ e • x.1.1 = e • 1 := .rfl

theorem commute_of_mem_quiet (h : (1 - e) * f = 1 - e) {x y} (a : x ∈ quiet e) (b : y ∈ quiet f) : Commute x y := by
  replace b : (1 - e) • y.1.1 = (1 - e) • 1 := by rw [← h, mul_smul, mul_smul, mem_trivialPart_iff.1 b]
  have key {e : Away S} {x y : Alg D (Away S)} (a : e • x = e • 1) : e • (x * y) = e • (y * x) := by rw [← smul_mul_assoc, ← mul_smul_comm, a]; simp
  exact Subtype.ext (Units.ext (show x.1.1 * y.1.1 = y.1.1 * x.1.1 by linear_combination (norm := module) key (y := y.1.1) a - key (y := x.1.1) b))

theorem exists_cut (idem : e * e = e) : ∃ π : _ → quiet e, Continuous π ∧ π 1 = 1 ∧ ∀ x, ∀ g ∈ quiet e, Commute ((π x).1⁻¹ * x) g := by
  have z : e * (1 - e) = 0 := by linear_combination -idem
  have i : (1 - e) * (1 - e) = 1 - e := by linear_combination idem
  let c : Alg D (Away S) →* Alg D (Away S) := ⟨⟨fun x => e • 1 + (1 - e) • x, by module⟩, fun x y => by
    simp only [add_mul, mul_add, smul_mul_smul_comm, idem, z, i, mul_comm (1 - e) e]; simp⟩
  have a (x) : e • c x = e • 1 := by simp [c, smul_smul, z, idem]
  have b (x) : (1 - e) • c x = (1 - e) • x := by simp [c, smul_smul, z, i, mul_comm (1 - e) e]
  have norm {e : Away S} {x y : Alg D (Away S)} (i : IsIdempotentElem e) (h : e • x = e • y) : e * reducedNorm₂ x = e * reducedNorm₂ y := by
    simpa only [reducedNorm_smul₂, i.pow_eq (NeZero.ne n)] using congr(reducedNorm₂ $h)
  refine ⟨fun x => ⟨⟨Units.map c x.1, mem_G.2 ?_⟩, a _⟩, .subtype_mk (.subtype_mk ((Units.continuous_map (f := c) ?_).comp continuous_subtype_val) _) _,
    Subtype.ext (Subtype.ext (map_one (Units.map c))), fun x g m => (commute_of_mem_quiet i m ?_).symm⟩
  · have := norm idem (a x.1.1); have := norm i (b x.1.1); have := mem_G.1 x.2
    simp_all only [map_one, Units.coe_map]; grind only
  · exact (continuous_const_smul (1 - e)).const_add _
  change (1 - e) • (c (x.1⁻¹).1 * x.1.1) = _
  rw [← smul_mul_assoc, b]; simp

open Matrix.SpecialLinearGroup (transvection) in
theorem gap_incl_quiet_of_frequently_zero {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [MeasureSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [(volume : Measure X).IsHaarMeasure] [(volume : Measure X).IsMulRightInvariant] (P : DirectFactor X (NormOneGroup D (Away S))) (d : Gamma D →* X)
    [IsArith d] (h : ∃ᶠ v in cofinite, ev v (Away.adele e) = 0) : IsLattice.Gap d fun x : quiet e => P.incl x := fun ε pos => by
  classical
  obtain ⟨N, big⟩ := exists_lt_nsmul (pow_pos pos 2) 64
  obtain ⟨v, z, ⟨s, val, -⟩, u⟩ := (h.and_eventually ((eventually_split D S).and (eventually_norm_sub_nat N))).exists
  obtain ⟨r, l⟩ := NormedField.exists_one_lt_norm (v.adicCompletion F)
  let w (t : ℕ) : SL(n, v.adicCompletion F) := transvection one_ne_zero t
  have mem (x) : s.sl x ∈ quiet e := by
    have : s.idem * e = 0 := by simpa using s.idem_mul_eq (r := e) (r' := 0) (by rw [val, z, map_zero])
    rw [mem_trivialPart_iff, s.val_sl, s.val_gl, smul_add, ← s.idem_smul_single, smul_smul, mul_comm, this]; simp
  refine ⟨(Finset.range N).image fun t => ⟨_, mem ((w t)⁻¹ * transvection zero_ne_one r * w t)⟩, fun f g p a b a' b' => ?_⟩
  obtain ⟨t, m, h⟩ := (P.trans s.directFactor).exists_independent d zero_ne_one l pos.le (by simpa using big) u p ⟨a, a'⟩ ⟨b, b'⟩
  exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.2 m), h⟩

variable (S) in
structure Usable (N : Subgroup LeafGroup) : Prop where
  real {g} : g ∈ N → realFactor.proj g = 1
  conj {g} (z) : g ∈ N → LeafGroup.conj (Full.toAddr z) g ∈ N
  lifts [SteinbergRankThree.Datum] {c : Local.Choice} {g} : c.𝔭.place ∈ S → g ∈ N → ∃ x, Map.toModel c (x, 1) = g
  mixes [SteinbergRankThree.Datum] {c : Local.Choice} {ε} : c.𝔭.place ∈ S → 0 < ε →
    ∃ (k : ℕ) (g : Fin (k + 1) → _), (∀ j, Map.toModel c (g j, 1) ∈ N) ∧ Mixes (Cover.Points.flip.toMonoidHom.comp c.𝔭.diag) g ε

theorem lift_mem [SteinbergRankThree.Datum] {c : Local.Choice} {e : FullAdeleRing} (one : ev c.𝔭.place (Away.adele e) = 1) {x} :
    x ∈ quiet e ↔ ∃ g ∈ quiet (FullAdeleRing.away _ e), c.lift (g, 1) = x := by
  have val : (c.𝔭.removed.prime ()).full.val e = 1 := (c.𝔭.split_val _ e).trans ((congrArg _ one).trans (map_one _))
  have lift (g) : c.lift (g, 1) = x ↔ c.𝔭.removed.sl x = (g, 1) := by
    rw [eq_comm, ← c.𝔭.removed.sl.injective.eq_iff, c.sl_lift, show (Cover.Points.flip (g, 1)).2 = 1 from (congrArg Prod.snd (map_one (Cover.Points.flip (P := c.𝔭))) :)]; rfl
  simp only [lift, Removed.sl_apply, Prod.mk.injEq, mem_trivialPart_iff]
  constructor
  · exact fun h => ⟨_, by simpa using! congr(Alg.map (FullAdeleRing.away {c.𝔭.place}) $h), rfl, funext fun _ => Subtype.ext (by simpa [val] using congr((c.𝔭.removed.prime ()).full.mat $h))⟩
  rintro ⟨_, h, rfl, k⟩
  exact c.𝔭.removed.full_ext (by simpa using! h) fun i => by simpa [val] using congr(($k i).1)

theorem usable {e : FullAdeleRing} (idem : e * e = e) (real : Away.inf e = 1) (one : ∀ v ∈ S, ev v (Away.adele e) = 1) (zero : ∃ᶠ v in cofinite, ev v (Away.adele e) = 0) :
    Usable S ((quiet e).map Full.toGc) where
  real := by
    rintro _ ⟨x, m, rfl⟩
    rw [← Full.toGc_toG, proj_toG, show G.realPart x = 1 from funext fun w => Subtype.ext ?_, map_one]
    simpa [show (realSplit D ∅ w).val e = 1 by simp [val_realSplit, real]] using! congr((realSplit D ∅ w).mat $(mem_trivialPart_iff.1 m))
  conj z := by
    rintro ⟨x, m, rfl⟩
    refine ⟨⟨z * x.1 * z⁻¹, (MonoidHom.normal_ker _).conj_mem _ x.2 z⟩, ?_, congrArg G.toGc (Subtype.ext (show Full.toAddr _ = _ by simp))⟩
    change e • (z.1 * x.1.1 * (z⁻¹).1) = _
    rw [← smul_mul_assoc, ← mul_smul_comm, mem_trivialPart_iff.1 m]; simp
  lifts k := by rintro ⟨x, m, rfl⟩; obtain ⟨g, -, rfl⟩ := (lift_mem (one _ k)).1 m; exact ⟨g, rfl⟩
  mixes {_ c _} k p := by
    obtain ⟨π, a, b, comm⟩ := exists_cut (e := FullAdeleRing.away {c.𝔭.place} e) (by rw [← map_mul, idem])
    obtain ⟨l, g, m, h⟩ := exists_mixes_in (d := Cover.Points.flip.toMonoidHom.comp c.𝔭.diag) (gap_incl_quiet_of_frequently_zero .fst _ <|
      (zero.and_eventually (eventually_cofinite_ne c.𝔭.place)).mono fun v h => (Away.fin_restrict (Finset.empty_subset _) (by simpa using h.2) e).trans h.1) a b comm p
    exact ⟨l, g, fun j => ⟨_, (lift_mem (one _ k)).2 ⟨_, m j, rfl⟩, rfl⟩, h⟩

variable (S) in
theorem exists_usable : ∃ N : Bool → Subgroup LeafGroup, (∀ b, Usable S (N b)) ∧ ∀ x ∈ N true, ∀ y ∈ N false, Commute x y := by
  classical
  have := SteinbergRankThree.Constants.infinite_place F
  let v := S.finite_toSet.infinite_compl.natEmbedding
  let A (b) := range fun k => (v (Nat.bit b k)).1
  have mask (A : Set (Place F)) : ∃ e : FullAdeleRing, Away.inf e = 1 ∧ ∀ v h, Away.fin v h e = if v ∈ A then 0 else 1 :=
    ⟨Away.proj ∅ (1, ⟨fun v => if v ∈ A then 0 else 1, .of_forall fun _ => by beta_reduce; split; exacts [zero_mem _, one_mem _]⟩),
      (Away.inf_proj _).trans (map_one (arch (K := F))), fun _ h => Away.fin_proj h _⟩
  choose e real fin using fun b => mask (A b)
  refine ⟨_, fun b => usable (e := e b) (Away.ext_fin (by simp [real]) fun _ _ => by simp +contextual [fin]) (real b)
    (fun w m => (fin b w (by simp)).trans (ite_eq_right fun ⟨k, h⟩ => (v _).2 (h ▸ m))) ?_, ?_⟩
  · exact (infinite_range_of_injective fun i j h => by simpa [Nat.bit_val] using v.injective (Subtype.ext h) : (A b).Infinite).frequently_cofinite.mono
      fun w m => (fin b w (by simp)).trans (ite_eq_left m)
  rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩
  refine (commute_of_mem_quiet (Away.ext_fin (by simp [real]) fun w h => ?_) a b).map _
  have : w ∈ A true → w ∉ A false := fun ⟨i, a⟩ ⟨j, b⟩ => by have := v.injective (Subtype.ext (a.trans b.symm)); simp [Nat.bit_val] at this; omega
  by_cases m : w ∈ A true <;> simp [fin, m, this]

end SteinbergForms.Canonical.Folding.Flats
