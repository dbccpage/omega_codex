import Gln.GaussianModel.MaassForms.Reduction.Valuation.Scale
import Gln.GaussianModel.MaassForms.Reduction.Valuation.ResidueField
import Gln.GaussianModel.Foundations.Motives.Reductions.Main
import Gln.GaussianModel.Foundations.Integers.Main

namespace Maass.Reduction.Valuation
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Lin.Sub Sheaf Filter Topology MeasureTheory
open GaussianFoundations.Motives (RegularPlace redAt)
noncomputable section

variable {L : Lin} [World L] {N : SubField L} {ι κ : Type} [Finite ι] [Finite κ]

def consts (l : constants L ≤ N) : SubField N.lin := (N.toLin.restrict l).range

theorem consts_iff (l : constants L ≤ N) {X : N.lin.Sub ι} : consts l X ↔ Neutral (N.incl X) :=
  ⟨by rintro ⟨Y, y, rfl⟩; exact (N.incl_toLin (l y)).symm ▸ y, fun n => ⟨_, n, N.toLin_incl X⟩⟩

theorem rich_constants₅ [HasCopies L] (l : constants L ≤ N) : (consts l).Rich := (Integers.rich le_rfl).range _

theorem exchangeable_consts [HasCopies L] (l : constants L ≤ N) (X : N.lin.Sub ι) : old (consts l) X := by
  simpa using (Integers.rich le_rfl).compatible_with_map (k' := consts l) N.toLin l (fun _ _ Y y => ⟨Y, y, rfl⟩) (N.incl_mem X) (exchangeable_of_constants_le le_rfl _)

variable [Sheaves L] [Places L] {v : L.Place}

theorem exists_unit_at [HasCopies L] (l : constants L ≤ N) (v : L.Place) {A' A : L.Sub ι} (a' : N A') (a : N A) (h : A' ≤ A) (r : rk A - rk A' = 1) :
    ∃ R : L.Sub (ι ⊕ Unit), N R ∧ GraphIso R A' A ⊥ ⊤ ∧ rk ((val v R).map .fst) = rk A ∧ rk ((val v R).map .snd) = 1 := by
  have : Unbounded (hyperfilter ℕ : Filter ℕ) := ⟨id, Nat.hyperfilter_le_atTop⟩
  let x := (udiag (hyperfilter ℕ) (Fib v)).toPoint.comp ((⟨val v, val_perm v⟩ : Galois.Point L _).comp N.incl.toPoint)
  have ex {ι : Type} [Finite ι] (X : N.lin.Sub ι) : x X = udiag _ _ (val v (N.incl X)) := rfl
  have : HasConstants x (consts l) := ⟨rich_constants₅ l, exchangeable_consts l, fun ι _ X Y a b => by
    rw [ex, ex, ← Hom.map_sup, ← val_sup v ((consts_iff l).1 a) ((consts_iff l).1 b), ← Hom.map_sup, Emb.rk_eq, Spec.rk_eq, Emb.rk_eq]⟩
  obtain ⟨k, _, _, _, ρ, j, o, -, e⟩ := this.exists_onto
  obtain ⟨R, g, g'⟩ := exists_unit (κ := Unit) o (N.toLin.mono a' a h) (bot_le (a := ⊤)) (by simpa [N.toLin.rk_eq a, N.toLin.rk_eq a'])
  have same {κ : Type} [Finite κ] (f : Mat _ κ) : rk ((val v (N.incl R)).map f) = rk ((ρ R).map f) := by
    rw [← j.rk_eq, Hom.map_map, e, ex, ← Hom.map_map, Emb.rk_eq]
  exact ⟨_, N.incl_mem R, by simpa [a, a'] using g.hom N.incl.toHom, by simp [same, g'.source, N.toLin.rk_eq a], by simp [same, g'.target]⟩

theorem Presented.exists_turn [HasCopies L] (l : constants L ≤ N) (t : Presented N) (r : RegularPlace v) : ∃ Θ, N Θ ∧ IsPacking Θ ∧
    ∀ X, N X → ∃ Y, N Y ∧ t.B ⊓ ker t.f ≤ Y ∧ Y ≤ t.B ∧ rk t.B - rk Y = 1 - rk X ∧
      ∀ K, ∀ a > 0, ∀ b ∈ Set.Icc 0 1, excessAtDepth₂ v (b * a) (t.B ⊓ K.comap t.f) Y ≤ excessAtDepth₂ v a (turn Θ K) X + b := by
  have one : rk t.B - rk (t.B ⊓ ker t.f) = 1 := by have := rk_exact t.f t.B; simp [t.full] at this; linarith
  obtain ⟨R, m, g, p, q⟩ := exists_unit_at l v (N.inf t.mem (N.comap (Class.bot _))) t.mem inf_le_left one
  have rel (x y) : (R.map (t.f.prod 1)).Rel x y ↔ ∃ b, R.Rel b y ∧ t.f.app b = x :=
    ⟨fun ⟨w, h, e⟩ => ⟨fun i => w (.inl i), by have := mem_iff_rel.1 h; simp_all [Sum.elim_eq_iff]⟩, fun ⟨b, h, e⟩ => ⟨_, h, by simp [e]⟩⟩
  have zero {x y : Unit → L.M} (k : (R.map (t.f.prod 1)).Rel x y) : x = 0 ↔ y = 0 := by
    obtain ⟨b, h, rfl⟩ := (rel ..).1 k
    refine ⟨fun z => ?_, fun z => (g.mem_kernel.2 (z ▸ h)).2⟩
    exact g.mem_slack.2 (by simpa using h.sub (g.mem_kernel.1 ⟨g.mem_source.2 ⟨_, h⟩, z⟩))
  have turn (K) : turn (R.map (t.f.prod 1)) K = R.relImage (t.B ⊓ K.comap t.f) := by
    ext y; rw [mem_turn, mem_relImage]
    refine ⟨fun ⟨x, k, w⟩ => ?_, fun ⟨b, k, h⟩ => ⟨_, k.2, fun _ => (rel ..).2 ⟨b, h, rfl⟩⟩⟩
    obtain ⟨b, h, rfl⟩ := (rel x y).1 (w ()); exact ⟨b, ⟨g.mem_source.2 ⟨_, h⟩, k⟩, h⟩
  refine ⟨R.map (t.f.prod 1), N.map m, ⟨⟨⊤, ?_⟩, top_unique fun y k => ?_, ?_, ?_⟩, fun X x => ?_⟩
  · ext x; obtain ⟨b, k, e⟩ := t.full.ge (show x ∈ ⊤ from trivial)
    exact iff_of_true (mem_map_fst.2 ((g.mem_source.1 k).imp fun y h => (rel ..).2 ⟨b, h, e⟩)) (by simp)
  · obtain ⟨b, h⟩ := g.mem_target.1 k; exact mem_map_snd.2 ⟨_, (rel ..).2 ⟨b, h, rfl⟩⟩
  iterate 2 exact bot_unique fun w ⟨h, k⟩ => by have := zero (mem_iff_rel.1 h); simp_all [funext_iff]
  have e : R.relImage (R.relPreimage X) = X := by simp [g.relImage_relPreimage]
  have y : R.relPreimage X ∈ Set.Icc (t.B ⊓ ker t.f) t.B := by rw [← relImage_relSymm]; exact ⟨g.symm.le_relImage, g.symm.relImage_le⟩
  refine ⟨_, N.relPreimage m x, y.1, y.2, ?_, fun K a pa b hb => ?_⟩
  · simpa [e, g.relImage_source, excess_of_ge₂, y.2] using (g.excess_relImage le_rfl y.1).symm
  have := excess_relImage_eq (redAt v a) (X := t.B ⊓ K.comap t.f) g (p ▸ rk_val_le_redAt r pa ..) (by simpa [q] using rk_val_le_redAt r pa .snd R)
    ⟨inf_le_inf_left _ (comap_mono _ bot_le), inf_le_left⟩ y
  rw [e, ← turn] at this
  have bound := (excessAtDepth_le_excess v (b * a) (t.B ⊓ K.comap t.f) _).trans ((excess_mono₃ inf_le_left y.1).trans_eq ((excess_of_ge₂ inf_le_left).trans one))
  nlinarith [this ▸ exc_redAt_le_excessAtDepth r pa .., mul_excAt_le_excess_redAt r pa hb.1 hb.2 (t.B ⊓ K.comap t.f) (R.relPreimage X), hb.1]

variable {A J : Type} [Fintype A] [Fintype J]

variable (N v) in
def Balanced (K : A → J → L.Sub Unit) : Prop := ∀ a > 0, ∀ η > 0, ∃ Θ, N Θ ∧ IsPacking Θ ∧
  ∀ X, N X → ∑ i, (rk (Finset.univ.sup (K i)) - rk X) ≤ ∑ i, ∑ j, excessAtDepth₂ v a (turn Θ (K i j)) X + η

theorem isClosed_balanced : IsClosed {K : A → J → L.Sub Unit | Balanced N v K} := isClosed_of_closure_subset fun K h a pa η pη => by
  have : Continuous fun K' : A → J → L.Sub Unit => ∑ i, (rk (Finset.univ.sup (K i)) - rk (Finset.univ.sup fun j => K' i j) + ∑ j, dist (K' i j) (K i j)) :=
    continuous_finsetSum _ fun i _ => (continuous_const.sub (continuous_rk.comp (.finset_sup_apply fun j _ => by fun_prop))).add (by fun_prop)
  obtain ⟨K', b, l⟩ := ((mem_closure_iff_frequently.1 h).and_eventually ((this.tendsto' K 0 (by simp)).eventually_lt_const (half_pos pη))).exists
  obtain ⟨Θ, m, p, h⟩ := b a pa _ (half_pos pη)
  refine ⟨Θ, m, p, fun X x => ?_⟩
  have : ∑ i, ∑ j, excessAtDepth₂ v a (turn Θ (K' i j)) X ≤ ∑ i, ∑ j, (excessAtDepth₂ v a (turn Θ (K i j)) X + dist (K' i j) (K i j)) := by
    gcongr with i _ j
    have := Remote.meetAt_le_add_excess v a (turn Θ (K i j)) (turn Θ (K' i j)) X X
    simp only [excessAtDepth₂, ← turnEmb_apply p, Emb.rk_eq, Emb.excess_hom_eq, excess_self₃] at this ⊢
    linarith [excess_swap₂ (K i j) (K' i j), excess_le_dist₂ (K' i j) (K i j)]
  have h := h X x
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at this h l ⊢; linarith

variable [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} (N : Cover Θ Z) (p : Nat.Primes) {P : ℝ}

omit [Sheaves L] [Places L] in
theorem mem_closure_bdl_of_field {X : L.Sub ι} (x : N.field X) : X ∈ closure {X | N.field X ∧ Bdl X ∧ ∀ u, Bdl (N.act u X)} := Metric.mem_closure_iff.2 fun ε p => by
  obtain ⟨Y, y, d, C, h⟩ := Twist.exists_finiteHeight N x p
  exact ⟨Y, ⟨y, N.act.one_apply y ▸ (h 1).1, fun u => (h u).1⟩, d⟩

theorem ae_presented (pos : 0 < P) {s : A → Finset (L.Sub Unit)} (mem : ∀ i, ∀ K ∈ s i, N.field K ∧ Bdl K) (span : ∀ i, (s i).sup id = ⊤) :
    ∀ᵐ v ∂placesOver Θ.primes p, ∀ z ∈ N.act.periods v, Z.pos z = P → ∀ a > 0, ∀ η > 0, ∃ t : Presented N.field,
      ∀ X, N.field X → t.B ⊓ ker t.f ≤ X → X ≤ t.B → 0 ≤ η + ∑ i, (∑ K ∈ s i, (excessAtDepth₂ v a (t.B ⊓ K.comap t.f) X + η) - (rk t.B - rk X)) := by
  obtain ⟨t, c, pc, -, share, small⟩ := exists_scale N.toAbove pos
  choose I h conc using fun n => exists_concentrated (Class.map _ (f := (t n).f) (images_sheaf (t n).mem)) (by simp [(t n).bdl, (t n).full])
  have := ae_all_iff.2 fun q : ℕ × ℕ × ℕ => ae_exists_presented Θ.primes p mem span (h q.1 q.2.1).1 (h q.1 q.2.1).2
    (Nat.one_div_pos_of_nat (n := q.2.2)).le (Nat.one_div_pos_of_nat (n := q.2.2))
  filter_upwards [this, (placesOver_ac _ p).ae_le (small.and (ae_all_iff.2 conc))] with v main ⟨small, conc⟩ z per e a pa η pη
  obtain ⟨k, l⟩ := exists_nat_one_div_lt (lt_min pa pη); obtain ⟨la, lη⟩ := le_min_iff.1 l.le
  have pk : 0 < 1 / (k + 1 : ℝ) := by positivity
  obtain ⟨n, l⟩ := ((small _ pk).eventually_lt_const pc).exists
  obtain ⟨m, l⟩ := conc n _ pk.le _ pk (l.trans_le (share n v z per e))
  obtain ⟨t, h⟩ := main (n, m, k) l
  refine ⟨t, fun X x lo hi => ?_⟩
  have := closure_minimal (s := {X | N.field X ∧ Bdl X ∧ ∀ u, Bdl (N.act u X)}) (t := {X | 0 ≤ η + ∑ i, (∑ K ∈ s i, (excessAtDepth₂ v a (t.B ⊓ K.comap t.f) (t.B ⊓ ker t.f ⊔ X ⊓ t.B) + η) -
    (rk t.B - rk (t.B ⊓ ker t.f ⊔ X ⊓ t.B)))}) (fun X ⟨x, b, _⟩ => (h (t.B ⊓ ker t.f ⊔ X ⊓ t.B) (by have := t.mem; in_class)
      (by have := t.bdl; in_class) le_sup_left (by simp)).trans (by gcongr; exact monotone_excAt _ _ _ la))
    (isClosed_le continuous_const (by fun_prop)) (mem_closure_bdl_of_field N x)
  rwa [Set.mem_ofPred, inf_of_le_left hi, sup_of_le_right lo] at this

theorem ae_balanced_placesOver (pos : 0 < P) {K : A → J → L.Sub Unit} (mem : ∀ i j, N.field (K i j) ∧ Bdl (K i j)) :
    ∀ᵐ v ∂placesOver Θ.primes p, ∀ z ∈ N.act.periods v, Z.pos z = P → Balanced N.field v K := by
  classical
  choose C n c using fun i => (Integers.rich le_rfl).exists_isCompl (exchangeable_of_constants_le le_rfl (Finset.univ.sup (K i)))
  let K' (i : A) (j : Option J) := j.elim (C i) (K i)
  have := ae_presented N p pos (s := fun i => .image (K' i) .univ)
    (fun i => Finset.forall_mem_image.2 (by rintro (_ | j) -; exacts [⟨N.act.constants_le (n i), (n i).1⟩, mem i j])) fun i => by
      rw [Finset.sup_image, eq_top_iff, ← (c i).sup_eq_top]
      exact sup_le (Finset.sup_le fun j _ => Finset.le_sup (f := K' i) (Finset.mem_univ (some j))) (Finset.le_sup (f := K' i) (Finset.mem_univ none))
  filter_upwards [this, Motives.ae_liesOver Θ.primes p] with v h r z per e a pa η pη
  obtain ⟨b, pb, l, l'⟩ : ∃ b > (0 : ℝ), b ≤ 1 ∧ b + ∑ _i : A, ∑ _j : Option J, 2 * b ≤ η :=
    ((eventually_le_nhds one_pos).and ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_le_const pη)).exists_gt
  obtain ⟨t, h⟩ := h z per e _ (mul_pos pb pa) b pb
  obtain ⟨Θ, m, q, k⟩ := t.exists_turn N.act.constants_le r.regular
  refine ⟨Θ, m, q, fun X x => ?_⟩
  obtain ⟨Y, y, lo, hi, e, k⟩ := k X x
  have each (i : A) : ∑ K ∈ .image (K' i) .univ, (excessAtDepth₂ v (b * a) (t.B ⊓ K.comap t.f) Y + b) - (rk t.B - rk Y) + (rk (Finset.univ.sup (K i)) - rk X) ≤
      ∑ j, excessAtDepth₂ v a (turn Θ (K i j)) X + ∑ _j : Option J, 2 * b := by
    have : ∑ K ∈ .image (K' i) .univ, (excessAtDepth₂ v (b * a) (t.B ⊓ K.comap t.f) Y + b) ≤ ∑ j, (excessAtDepth₂ v a (turn Θ (K' i j)) X + 2 * b) :=
      (Finset.sum_image_le_of_nonneg fun _ _ => add_nonneg (by simp) pb.le).trans (Finset.sum_le_sum fun j _ => by linarith [k (K' i j) a pa b ⟨pb.le, l⟩])
    rw [Finset.sum_add_distrib (s := .univ), Fintype.sum_option] at this
    have u := (excessAtDepth_le_excess v a (turn Θ (C i)) X).trans ((excess_le_rk₂ ..).trans_eq (by rw [← turnEmb_apply q, Emb.rk_eq]))
    have w := rk_add_of_isCompl (c i)
    simp only [K', Option.elim, Nat.card_unique, Nat.cast_one] at this w ⊢; linarith
  have := Finset.sum_le_sum (s := .univ) fun i _ => each i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at this
  linarith [h Y y lo hi]

theorem ae_balanced (pos : 0 < P) {S : Set (N.field.lin.Sub Unit)} (sep : TopologicalSpace.IsSeparable S) :
    ∀ᵐ v ∂placesOver Θ.primes p, ∀ z ∈ N.act.periods v, Z.pos z = P → ∀ (A J : Type) [Fintype A] [Fintype J] (K : A → J → N.field.lin.Sub Unit),
      (∀ i j, K i j ∈ S) → Balanced N.field v fun i j => N.field.incl (K i j) := by
  obtain ⟨C, n, l⟩ := sep; have := n.to_subtype
  choose B b t using fun X : C => mem_closure_iff_seq_limit.1 (mem_closure_bdl_of_field N (N.field.incl_mem X.1))
  have dense {X} (x : X ∈ S) : N.field.incl X ∈ closure (.range (Function.uncurry B)) :=
    closure_minimal (t := (N.field.incl ·) ⁻¹' closure (.range (Function.uncurry B)))
      (fun X x => mem_closure_of_tendsto (t ⟨X, x⟩) (.of_forall fun n => ⟨(_, n), rfl⟩))
      (isClosed_closure.preimage N.field.incl.continuous) (l x)
  have := ae_all_iff.2 fun q : Σ m n, Fin m → Fin n → C × ℕ =>
    ae_balanced_placesOver N p pos (K := fun i j => Function.uncurry B (q.2.2 i j)) fun i j => ⟨(b ..).1, (b ..).2.1⟩
  filter_upwards [this] with v h z per e A J _ _ K m
  refine closure_minimal (s := Set.univ.pi fun _ => Set.univ.pi fun _ => .range (Function.uncurry B)) (fun K m => ?_) isClosed_balanced
    (by simpa only [closure_pi_set, Set.mem_univ_pi] using fun i j => dense (m i j))
  choose q k using fun i j => m i trivial j trivial
  let f := (Fintype.equivFin A).symm; let g := (Fintype.equivFin J).symm
  have sup (i : A) : Finset.univ.sup (K i) = Finset.univ.sup fun j => K i (g j) := by rw [← Finset.map_univ_equiv g, Finset.sup_map]; rfl
  simpa only [Set.mem_ofPred, Balanced, k, sup, ← f.sum_comp, ← g.sum_comp] using h ⟨_, _, fun i j => q (f i) (g j)⟩ z per e

end
end Maass.Reduction.Valuation
