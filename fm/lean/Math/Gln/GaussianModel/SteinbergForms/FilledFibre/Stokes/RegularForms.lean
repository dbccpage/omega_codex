import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.NefWeights
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.FractionSolutions

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small deep_zero_iff)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} {F : Divisor (m + 1)}
  {Z : AnnulusStageData L A} {𝒦 : Ultrafilter ℕ} {S : Set Site} {a b f p : ℕ → G × Pt (m + 1) → Bop K}

variable (Z 𝒦) in
structure Look where
  I : Type
  𝒰 : Ultrafilter I
  out : I → ℕ
  tendsto : Tendsto out 𝒰 𝒦
  V : View Z 𝒰.1

instance [g : Grows 𝒦.1] (v : Look Z 𝒦) : Grows v.𝒰.1 := ⟨_, g.out.choose_spec.comp v.tendsto⟩

variable (Z 𝒦) in
def finerModuliFilter : Filter (Look Z 𝒦) where
  sets := {s | ∃ P : ℕ → Set (Set G × ℝ), (∀ k, P k ∈ fine G) ∧ ∀ v : Look Z 𝒦, (∀ᶠ i in v.𝒰, (v.V.U i, v.V.r i) ∈ P (v.out i)) → v ∈ s}
  univ_sets := ⟨_, fun _ => univ_mem, by simp⟩
  sets_of_superset := fun ⟨P, m, h⟩ l => ⟨P, m, fun v k => l (h v k)⟩
  inter_sets := fun ⟨_, a, h⟩ ⟨_, b, k⟩ => ⟨_, fun j => inter_mem (a j) (b j), fun v e => ⟨h v (e.mono fun _ => And.left), k v (e.mono fun _ => And.right)⟩⟩

omit [SteinbergRankThree.Datum] [MeasureSpace G] in
theorem exists_fine {P : Set G × ℝ → Prop} (h : ∀ᶠ p in fine G, P p) (k : ℕ) : ∃ U ∈ 𝓝 1, ∃ r ∈ Ioc (0 : ℝ) (1 / (k + 1)), P (U, r) := by
  obtain ⟨_, a, _, b, h⟩ := eventually_prod_iff.1 h
  obtain ⟨U, u, a⟩ := a.exists_mem_of_smallSets
  obtain ⟨r, b, i⟩ := (b.and (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / (k + 1) by positivity))).exists
  exact ⟨U, u, r, i, h a b⟩

abbrev View.look (V : View Z 𝒦.1) : Look Z 𝒦 := ⟨ℕ, 𝒦, id, tendsto_id, V⟩

theorem exists_view [Grows 𝒦.1] {P : Look Z 𝒦 → Prop} (h : ∀ᶠ v in finerModuliFilter Z 𝒦, P v) : ∃ V : View Z 𝒦.1, P V.look ∧ Tendsto (fun i => (V.U i, V.r i)) 𝒦 (fine G) := by
  have := L.second
  obtain ⟨Q, q, h⟩ := h
  obtain ⟨N, top⟩ := Grows.out (l := 𝒦.1)
  have := (𝓝 (1 : G)).exists_antitone_basis.choose_spec.1.smallSets.isCountablyGenerated
  have : (fine G).IsCountablyGenerated := by unfold fine; infer_instance
  obtain ⟨B, basis⟩ := (fine G).exists_antitone_basis
  choose U u r i k using fun j => exists_fine (inter_mem (q j) (basis.mem (N j))) (N j)
  exact ⟨⟨U, r, u, fun j => (i j).1, squeeze_zero (fun j => (i j).1.le) (fun j => (i j).2) (tendsto_one_div_add_atTop_nhds_zero_nat.comp top)⟩,
    h _ (.of_forall fun j => (k j).1), basis.1.tendsto_right_iff.2 fun n _ => (top.eventually_ge_atTop n).mono fun j l => basis.2 l (k j).2⟩

variable (K m G) in
def off (S : Set Site) : Subring (ℕ → G × Pt (m + 1) → Bop K) where
  carrier := {a | ∀ i x, (a i x).On Sᶜ}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' h i x := (h i x).neg
  add_mem' h k i x := (h i x).add (k i x)
  mul_mem' h k i x := (h i x).mul (k i x)

theorem mem_off (h : ∀ i, a i ∈ sited L _) : a ∈ off K m G L.sites := fun i x => let ⟨_, l, _, o⟩ := h i; (o x).mono l

namespace AnnulusStageData
variable (Z 𝒦)

def IsFrac (a : ℕ → G × Pt (m + 1) → Bop K) : Prop := ∃ (B : ℝ) (n : ℕ → ℕ), Tendsto n 𝒦 atTop ∧ ∀ᶠ i in 𝒦, a i ∈ Z.Frac B (n i)

def regular : Subring (ℕ → G × Pt (m + 1) → Bop K) :=
  .closure {a | (∀ i, a i ∈ sited L _) ∧ (Z.IsFrac 𝒦 a ∨ ∃ (c : ℕ → Bop K) (t : ℝ), (∀ᶠ i in 𝒦, Deep t (c i)) ∧ a = fun i _ => c i)}

def Injective (a : ℕ → G × Pt (m + 1) → Bop K) : Prop := ∀ᶠ v in finerModuliFilter Z 𝒦, v.V.Inj (a ∘ v.out)

variable {Z 𝒦}

theorem mem_sited (h : a ∈ Z.regular 𝒦) (i) : a i ∈ sited L _ := (Subring.closure_le (t := (sited L (G × Pt (m + 1))).comap (Pi.evalRingHom (fun _ : ℕ => G × Pt (m + 1) → Bop K) i))).2 (fun _ h => h.1 i) h

variable [m.AtLeastTwo] [Grows 𝒦.1]

theorem eventually_acts (h : a ∈ Z.regular 𝒦) (W : Walls m) [Fence W] : ∀ᶠ v in finerModuliFilter Z 𝒦, v.V.Acts W (a ∘ v.out) := by
  induction h using Subring.closure_induction with
  | mem a h =>
    obtain ⟨s, ⟨B, n, t, h⟩ | ⟨c, t, d, rfl⟩⟩ := h
    · exact ⟨fun i => Iic (Z.modulus (a i) B (n i)), fun i => (eventually_smallSets_subset.2 (Z.modulus_pos ..).1).prod_mk
        ((eventually_le_nhds (Z.modulus_pos ..).2).filter_mono nhdsWithin_le_nhds), fun v k => .frac (t.comp v.tendsto) ((v.tendsto.eventually h).and k) fun _ => mem_off s _⟩
    · exact .of_forall fun v => .const (c := c ∘ v.out) (fun _ => mem_off s _ (1, ⟨0, by simp⟩)) (v.tendsto.eventually d)
  | zero => exact .of_forall fun _ => .const (c := 0) (t := 0) (by simp) (.of_forall fun _ => .zero)
  | one => exact .of_forall fun _ => .const (c := 1) (by simp) (.of_forall fun _ => .one)
  | add _ _ _ _ h k => filter_upwards [h, k] with _ using .add
  | mul _ _ _ _ h k => filter_upwards [h, k] with _ using .mul
  | neg a _ h => exact h.mono fun v h => by
                  convert (View.Acts.const (c := -1) (fun _ => .neg (by simp)) (.of_forall fun _ => Deep.one.neg)).mul h; ext1; ext1; simp

theorem tame (h : a ∈ Z.regular 𝒦) : Z.Tame 𝒦 a := (exists_view (eventually_acts h (coords m))).choose_spec.1.1

theorem Injective.mul (h : Z.Injective 𝒦 a) (k : Z.Injective 𝒦 b) (u : a ∈ Z.regular 𝒦) (v : b ∈ Z.regular 𝒦) : Z.Injective 𝒦 (a * b) := by
  filter_upwards [h, k, eventually_acts u (coords m), eventually_acts v (coords m)] with _ h k u v using h.mul k u.1 v

theorem solve {J : Type} [Fintype J] (V : View Z 𝒦.1) (pole : F ∈ poles (coords m)) (flat : F.deg = 0) (cS : S.Countable)
    (c : Option J → ℕ → G × Pt (m + 1) → Bop K) (mem : ∀ j, c j ∈ Z.regular 𝒦 ⊓ off K m G S) (φ : J → G × Pt (m + 1) → ℝ) (B : ℝ)
    (h : ∀ q : Request A (coords m), ∀ᶠ η in 𝓝[>] 0, ∀ T : ℕ → L.Fun, (∀ r : Request A (coords m), ∀ᶠ i in 𝒦, Good r (F + η • border m) η (T i)) →
      ∀ r : Request A (coords m), ∀ᶠ i in 𝒦, ∃ (x : Bop K) (S : J → L.Fun), Shrinks x r.err ∧ (∀ j, Good r (B • border m) B (S j)) ∧ ∀ y ∈ Z.O ×ˢ q.set,
        Weak (y.1 • V.U i) (blob y.2 (V.r i)) q.err (pw q.depth) (∑ j, L.left (c j i y) (j.elim (op x • T i) S)) ∧
        ∀ j, Weak (y.1 • V.U i) (blob y.2 (V.r i)) q.err (pw (min q.depth (φ j y - q.err))) (S j)) :
    ∃ w : Option J → _, (∀ j, w j ∈ Z.regular 𝒦 ⊓ off K m G S) ∧ Z.Injective 𝒦 (w none) ∧ (∀ j, Z.ValuationGe₂ (coords m) 𝒦 (w j) (j.elim (low ·.2 F) φ)) ∧
      Z.Zero 𝒦 (∑ j, c j * w j) := by
  obtain ⟨w, B, n, top, sites, frac, ⟨C, k, t, u, pass⟩, ge, zero⟩ := V.solve pole flat (fun j => tame (mem j).1) (fun j => mem_sited (mem j).1) φ B h
  choose P _ cP oP using fun j => mem_sited (mem j).1
  choose R lR cR oR using sites
  obtain ⟨Q, -, iQ, dQ⟩ := Stage.exists_room (cS.union (L.countable.union (countable_iUnion fun j => countable_iUnion (cP j))))
  obtain ⟨g, fix, sub⟩ := Limit.exists_perm_into (T := Q) (L.countable.union ((countable_iUnion fun j => countable_iUnion (cP j)).mono (sdiff_subset (t := S))))
    (countable_iUnion fun j => countable_iUnion (cR j)) (iQ.mono fun _ h => ⟨h, fun k => dQ.subset_compl_left h (.inr (k.imp_right And.left))⟩)
  have f x m := fix x (.inl m)
  have away (j i) : g '' R j i ⊆ L.sitesᶜ ∩ Sᶜ := fun x h => (sub (image_mono (subset_iUnion₂ j i) h)).elim
    (fun h => have := iUnion₂_subset lR h.1; ⟨this, (h.2.resolve_left this).2⟩) fun h => ⟨fun k => dQ.subset_compl_left h (.inr (.inl k)), fun k => dQ.subset_compl_left h (.inl k)⟩
  have reg (j) : g • w j ∈ Z.regular 𝒦 := Subring.subset_closure ⟨fun i => ⟨_, (away j i).trans inter_subset_left, (cR j i).image g, fun x => (oR j i x).perm g⟩,
    .inl ⟨B, n, top, (frac j).mono fun _ h => Z.perm h f⟩⟩
  refine ⟨g • w, fun j => ⟨reg j, fun i x => ((oR j i x).perm g).mono ((away j i).trans inter_subset_right)⟩, (eventually_acts (reg none) (coords m)).mono fun v a =>
    Basic.inj ⟨C, _, t.comp v.tendsto, v.tendsto.eventually (u.mono fun _ h => Z.perm h f), fun k N θ e => (v.tendsto.eventually (pass k N θ e)).mono fun _ h => ?_⟩ a.1,
    fun j => (ge j).perm g, fun φ => ?_⟩
  · simpa [Passes, Z.modulus_perm _ f] using h
  convert (zero φ).perm g
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; rw [smul_mul']; congr 1; funext i x
  exact (((oP j i x).inter ((mem j).2 i x)).fixed fun s h => fix s (.inr ⟨mem_iUnion₂.2 ⟨j, i, h.1⟩, h.2⟩)).symm

@[simp] theorem _root_.SteinbergForms.Filling.Stokes.left_zero : L.left 0 = 0 := by simpa using left_sub (L := L) (c := 1) (d := 1) (by simp) (by simp)

omit [m.AtLeastTwo] [Grows 𝒦.1] in
theorem left_neg {c : Bop K} (o : c.On L.sitesᶜ) : L.left (-c) = -L.left c := by simpa using left_sub (c := 0) (by simp) o

theorem exists_flat (pole : F ∈ poles (coords m)) (flat : F.deg = 0) (cS : S.Countable) :
    ∃ p ∈ Z.regular 𝒦 ⊓ off K m G S, Z.Injective 𝒦 p ∧ Z.ValuationGe₂ (coords m) 𝒦 p (low ·.2 F) :=
  let ⟨w, a, b, c, _⟩ := solve (J := Empty) (exists_view (Z := Z) (𝒦 := 𝒦) (.of_forall fun _ => trivial)).choose pole flat cS 0 (fun _ => zero_mem _) 0 0 fun q =>
    .of_forall fun _ _ _ r => .of_forall fun _ => ⟨1, 0, Shrinks.one.mono r.pos.le, nofun, fun _ _ => ⟨.of_le (by simpa using .zero) q.pos.le, nofun⟩⟩
  ⟨w none, a _, b, c _⟩

omit [m.AtLeastTwo] [Grows 𝒦.1] in
theorem narrow (q : Request A (coords m)) : ∀ᶠ η in 𝓝[>] 0, ∃ τ, Nef A τ ∧ (∀ z ∈ q.set, -q.err ≤ τ z) ∧ (∀ z, Roots.log z.base ≠ 0 → low z (border m) - 1 ≤ τ z) ∧
    ∀ T : ℕ → L.Fun, (∀ r : Request A (coords m), ∀ᶠ i in 𝒦, Good r (0 + η • border m) η (T i)) → Sec A (coords m) 𝒦 T ∧ Obeys A (coords m) 𝒦 T τ := by
  obtain ⟨C, b⟩ := exists_abs_le q.interior.bounded (q.interior.slow_low border_mem)
  filter_upwards [Ioc_mem_nhdsGT one_pos, Ioc_mem_nhdsGT (div_pos q.pos (show 0 < |C| + 1 by positivity))] with η ⟨p, l⟩ ⟨_, k⟩
  rw [le_div_iff₀ (by positivity)] at k
  have n := smul_nonneg p.le (border_nonneg (m := m))
  simp only [zero_add]
  exact ⟨_, (Nef.low (border_smul_mem η) (deg_nonneg n)).add (.const (-η)), fun z i => by simp; nlinarith [abs_le.1 (b z i), le_abs_self C],
    fun z o => by simp; nlinarith [low_border_le o], fun T g => ⟨⟨_, border_smul_mem η, n, η, g⟩, fun Y y => (g (y.ask 0)).mono fun _ h => h.2.weaken fun _ i =>
      (y.divisorWeight_eq_powNeg_of_interior (border_smul_mem _) i _).le⟩⟩

omit [m.AtLeastTwo] [Grows 𝒦.1] in
theorem bdd_of_obeys {T : ℕ → L.Fun} {φ} {N : ℕ} (o : Obeys A (coords m) 𝒦 T φ) (l : ∀ c > 0, ∀ z ∈ A.zone 0 (coords m) c, low z ((N : ℝ) • border m) - N ≤ φ z) :
    Sec A (coords m) 𝒦 T → Bdd A 𝒦 N T
  | ⟨_, _, _, _, t⟩, q => let ⟨_, p, _, c, n, s⟩ := q.inner
    (t q).mp ((o _ q.interior).mono fun _ o t => ⟨t.1, o.weaken fun z i =>
      (negPower_anti (l c n z (A.zone_mono p.le le_rfl (s i)))).trans (q.interior.divisorWeight_eq_powNeg_of_interior (border_smul_mem _) i _).ge⟩)

theorem ore (cS : S.Countable) (hp : p ∈ Z.regular 𝒦 ⊓ off K m G S) (inj : Z.Injective 𝒦 p) (int : Z.ValuationGe₂ (coords m) 𝒦 p 0) (hf : f ∈ Z.regular 𝒦 ⊓ off K m G S) {φ χ}
    (nef : Nef A χ) (crude : Z.ValuationGe₂ (coords m) 𝒦 f (χ ·.2)) (ge : Z.ValuationGe₂ (coords m) 𝒦 f φ) : ∃ u ∈ Z.regular 𝒦 ⊓ off K m G S, ∃ w ∈ Z.regular 𝒦 ⊓ off K m G S,
      Z.Injective 𝒦 u ∧ Z.ValuationGe₂ (coords m) 𝒦 u 0 ∧ Z.ValuationGe₂ (coords m) 𝒦 w φ ∧ Z.Zero 𝒦 (f * u - p * w) := by
  obtain ⟨V, ⟨inj, ap, af⟩, -⟩ := exists_view (inj.and ((eventually_acts hp.1 (coords m)).and (eventually_acts hf.1 (coords m))))
  obtain ⟨N, below⟩ := (tendsto_natCast_atTop_atTop.eventually nef.below).exists
  obtain ⟨w, a, b, c, z⟩ := solve (J := Unit) V (zero_mem _) (map_zero _) cS (·.elim f fun _ => -p) (·.rec hf fun _ => neg_mem hp) (fun _ => φ) (N + 1 : ℕ) fun q => by
    filter_upwards [narrow (L := L) (𝒦 := 𝒦) q.half] with η ⟨τ, nτ, small, big, h⟩ T g r
    obtain ⟨sec, obeys⟩ := h T g
    obtain ⟨x, S, thin, s, o, c⟩ := View.Acts.obeys (V := V) af crude sec obeys nef.1 nτ.1
    obtain ⟨y, S', bdd, low, H⟩ := View.Inj.onto (V := V) inj ap int (bdd_of_obeys (N := N + 1) o (fun c p z i => by
      have := add_le_add (below c p z i) (big z (log_ne_of_mem i.1 le_rfl)); simp at this ⊢; linarith) s) (q.interior.ask q.depth _ (lt_min q.half.pos r.half.pos))
    filter_upwards [H, bdd r, thin _ r.half.pos, c q.half, low _ (c.low af.1 ge (View.low_of_obeys (obeys.times thin.deep) nτ.1) (sec.times thin.deep)) q.half]
      with i ⟨sy, H⟩ g sx c low
    refine ⟨x i * y i, fun _ => S' i, by simpa using sx.mul (sy.mono inf_le_right), fun _ => g, fun z j => ⟨?_, fun _ => (low z j).mono (half_le_self q.pos.le) (negPower_anti ?_)⟩⟩
    · exact ((((c z j).smul (deep_zero_iff.2 sy.norm_le)).mono le_rfl (by simp)).add ((H z j).mono inf_le_left le_rfl)).cast
        (by simp [times, mul_smul, smul_sub, left_neg (show (p i z).On _ from ap.off i z)]; abel)
    · have := small _ j.2; dsimp [Request.half] at this ⊢; grind
  exact ⟨_, a none, _, a (some ()), b, (c none).mono fun _ => by simp, c _, by simpa [sub_eq_add_neg] using z⟩

open Classical in
theorem split (cS : S.Countable) (hf : f ∈ Z.regular 𝒦 ⊓ off K m G S) {ψ χ lab} (u : Nef A ψ) (v : Nef A χ) (h : Labels L A lab (ψ - χ))
    (ge : Z.ValuationGe₂ (coords m) 𝒦 f (ψ ·.2)) : ∃ p ∈ Z.regular 𝒦 ⊓ off K m G S, ∃ w : Bool → _, Z.Injective 𝒦 p ∧ Z.ValuationGe₂ (coords m) 𝒦 p 0 ∧
      (∀ b, w b ∈ Z.regular 𝒦 ⊓ off K m G S ∧ Z.ValuationGe₂ (coords m) 𝒦 (w b) fun y => if y.1 ∈ lab y.2 ↔ b then min (ψ y.2) (χ y.2) else χ y.2) ∧
      Z.Zero 𝒦 (f * p - (w true + w false)) := by
  obtain ⟨V, af, small⟩ := exists_view (eventually_acts hf.1 (coords m))
  obtain ⟨B, below⟩ := (u.inf v).below.exists
  obtain ⟨w, a, b, c, z⟩ := solve (J := Bool) V (zero_mem _) (map_zero _) cS (·.elim f fun _ => -1) (·.rec hf fun _ => neg_mem (one_mem _))
      (fun b y => if y.1 ∈ lab y.2 ↔ b then min (ψ y.2) (χ y.2) else χ y.2) (B + 2) fun q => by
    filter_upwards [narrow (L := L) (𝒦 := 𝒦) q.half] with η ⟨τ, nτ, thin, big, k⟩ T g r
    obtain ⟨x, S, tx, ⟨D, d, n, C, good⟩, o, c⟩ := View.Acts.obeys (V := V) af ge (k T g).1 (k T g).2 u.1 nτ.1
    obtain ⟨Y, around, y⟩ := q.interior.around
    obtain ⟨j, l₁, l₂⟩ := (r.half.le_nth.and (y.ask 0 _ (lt_min one_pos q.half.half.pos)).le_nth).exists
    generalize Request.nth j = r₁ at l₁ l₂
    obtain ⟨e₁, e₂ : _ ≤ q.err / 2 / 2⟩ := le_min_iff.1 (Request.le_def.1 l₂).2.2
    obtain ⟨r₂, split⟩ := exists_split (lab := lab) (ψ := ψ + τ) (χ := χ + τ) (by simpa) (u.add nτ).1 (v.add nτ) d (deg_nonneg n) C r₁
    filter_upwards [small.eventually split, good r₂, good r, o _ r₂.interior, o _ r₁.interior, tx _ r.half.pos, c q, V.tendsto.eventually (eventually_blob around),
      V.eventually_flat ((u.add nτ).slow q.interior) q.half.half.pos, V.eventually_flat ((v.add nτ).slow q.interior) q.half.half.pos] with i split g₂ g o₂ o sx c near f₁ f₂
    obtain ⟨x', S', sx', sec, le, loc⟩ := split _ g₂ o₂
    let R (b : Bool) := cond b S' (op x' • S i - S')
    have all (b) : (R b).IsBoundedByPow univ r₁.set fun z => pw (min ((ψ + τ) z) ((χ + τ) z - r₁.err)) :=
      b.rec ((((Stable.le ..).smul o sx'.norm_le).weaken fun _ _ => negPower_anti inf_le_left).sub le) le
    refine ⟨x i * x', R, by simpa using sx.mul (sx'.mono (Request.le_def.1 l₁).2.2), fun b => ⟨b.rec (((Stable.isSection ..).smul g.1 sx'.norm_le).sub (sec.mono l₁.1 l₁.2.1))
      (sec.mono l₁.1 l₁.2.1), ((all b).onto l₁.1).weaken fun z j => ?_⟩, fun z j => ⟨((c z j).smul (deep_zero_iff.2 sx'.norm_le)).cast ?_, fun b => .of_le ?_ q.pos.le⟩⟩
    · obtain ⟨_, p, _, c, n, s⟩ := r.inner
      have := below c n z (A.zone_mono p.le le_rfl (s j)); have := big z (r.interior.log_ne j); have := low_border_le (r.interior.log_ne j)
      rw [r.interior.divisorWeight_eq_powNeg_of_interior (border_smul_mem _) j, negPower_le_negPower]; simp only [map_smul, smul_eq_mul, Pi.add_apply, Pi.inf_apply, le_inf_iff] at *
      constructor <;> linarith
    · simp [R, times, mul_smul, smul_sub, left_neg (L := L) (c := 1) (by simp)]; abel
    have t : -(q.err / 2) ≤ _ := thin _ j.2
    replace f₁ := f₁ _ j.2; replace f₂ := f₂ _ j.2; simp only [Pi.add_apply, Request.half_err] at f₁ f₂
    split
    · exact ((all b).onto fun y k => l₂.1 (near _ j.2 y k)).weaken fun y k => negPower_anti (inf_le_right.trans (le_min
        (by rw [Pi.add_apply]; linarith [f₁ y k, min_le_left (ψ z.2) (χ z.2), q.pos]) (by rw [Pi.add_apply]; linarith [f₂ y k, min_le_right (ψ z.2) (χ z.2)])))
    · rw [show R b = if z.1 ∈ lab z.2 then op x' • S i - S' else S' by rename_i h; cases b <;> simp at h <;> simp [R, h]]
      exact (loc z ⟨Z.subset j.1, l₂.1 (Potential.subset_of_around around j.2)⟩).weaken fun y k => negPower_anti (inf_le_right.trans (by rw [Pi.add_apply]; linarith [f₂ y k]))
  exact ⟨_, a none, w ∘ some, b, (c none).mono fun _ => by simp, fun _ => ⟨a _, c _⟩, by convert z using 1; simp; abel⟩

end AnnulusStageData
end SteinbergForms.Filling.Stokes
