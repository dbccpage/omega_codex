import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.FittingLemma

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small deep_zero_iff)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} {F : Divisor (m + 1)}
  {J : Type} [Fintype J] {Z : AnnulusStageData L A} {l : Filter ℕ} {R Q : Set Site}

theorem Weak.exists_on {U Y ε r} {S : L.Fun} (h : Weak U Y ε r S) (o : S.On R) (c : R.Countable) (s : L.sites ⊆ R) (i : (Q \ R).Infinite) :
    ∃ e, Nearly L.sites ε e ∧ e.On (R ∪ Q) ∧ (L.left e S).IsBoundedByPow U Y fun _ => r := by
  obtain ⟨e, a, h⟩ := h
  obtain ⟨T, t, k⟩ := e.exists_on
  obtain ⟨g, fix, sub⟩ := Limit.exists_perm_into c t i
  have f x m := fix x (s m)
  refine ⟨g • e, ⟨by simpa [image_compl_eq g.bijective, Site.image_of_fix f] using a.off.perm g, a.deep.perm g,
    by simpa [smul_sub] using (Bop.rank_perm g _).trans_le a.rank⟩, (k.perm g).mono (sub.trans (union_subset_union_left _ inter_subset_right)), ?_⟩
  rwa [← le_copy f, (L.copy g f).left S a.off, o.copy_eq f fix] at h

variable (L) in
def sited (X : Type) : Subring (X → Bop K) where
  carrier := {a | ∃ S ⊆ L.sitesᶜ, S.Countable ∧ ∀ x, (a x).On S}
  zero_mem' := ⟨∅, by simp⟩
  one_mem' := ⟨∅, by simp⟩
  neg_mem' := fun ⟨S, l, c, h⟩ => ⟨S, l, c, fun x => (h x).neg⟩
  add_mem' := fun ⟨_, l, c, h⟩ ⟨_, m, d, k⟩ => ⟨_, union_subset l m, c.union d, fun x => ((h x).mono subset_union_left).add ((k x).mono subset_union_right)⟩
  mul_mem' := fun ⟨_, l, c, h⟩ ⟨_, m, d, k⟩ => ⟨_, union_subset l m, c.union d, fun x => ((h x).mono subset_union_left).mul ((k x).mono subset_union_right)⟩

variable [m.AtLeastTwo]

omit [m.AtLeastTwo] in
theorem AnnulusStageData.Passes.mono {V} {X : L.Listing (gauss m) V} {δ ε a p} (h : Z.Passes X δ a p) (k : δ ≤ ε) : Z.Passes X ε a p :=
  ⟨h.1, h.2.1, h.2.2.1, le_trans (Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (sub_le_sub_left (Bop.count_mono _ k) _)
    (by have := X.covolume_pos; unfold Listing.share; positivity)) (h.2.2.2.trans k)⟩

variable (Z) in
def AnnulusStageData.PassesFirstTests (B : ℝ) (k : ℕ) (a : G × Pt (m + 1) → Bop K) : Prop :=
  ∀ τ ≤ (k, k, k, k), ∃ X ∈ (Z.test τ.1 τ.2.1 τ.2.2.1 τ.2.2.2).lists, Z.Passes X (Z.test τ.1 τ.2.1 τ.2.2.1 τ.2.2.2).δ a (Z.modulus a B k)

variable [Grows l] (V : View Z l) (pole : F ∈ poles (coords m)) (flat : F.deg = 0)
include pole flat

theorem View.make {B : ℝ} (one : 1 ≤ B) (big : F ≤ B • border m) (q : Request A (coords m)) (k : ℕ) : ∃ (T : ℕ → L.Fun) (r : Request A (coords m)),
    (∀ r : Request A (coords m), ∀ᶠ i in l, Good r (F + q.err • border m) q.err (T i)) ∧ ∀ᶠ i in l, ∀ (x : Bop K) (S : J → L.Fun), Shrinks x r.err →
      (∀ j, Good r (B • border m) B (S j)) → ∀ R : Set Site, R.Countable → ∃ w : Option J → G × Pt (m + 1) → Bop K, (∀ j, w j ∈ Z.Frac (B + 1) k) ∧
        Z.PassesFirstTests (B + 1) k (w none) ∧ ∀ c : Option J → Bop K, (∀ j, (c j).On (R \ L.sites) ∧ Deep (-q.depth) (c j)) → ∀ y ∈ Z.O ×ˢ q.set, ∀ t ≤ q.depth, ∀ ε,
          Weak (y.1 • V.U i) (blob y.2 (V.r i)) ε (pw t) (∑ j, L.left (c j) (j.elim (op x • T i) S)) → Small (t - q.err) (q.err + ε) (∑ j, c j * w j y) := by
  classical
  obtain ⟨η, η0, ηq, η1, tests⟩ := ((eventually_le_nhds q.pos).and ((eventually_le_nhds one_pos).and ((finite_Iic (k, k, k, k)).eventually_all.2 fun τ _ =>
    eventually_le_nhds (Z.test τ.1 τ.2.1 τ.2.2.1 τ.2.2.2).pos))).exists_gt
  obtain ⟨δ, δ0, μ, μ0, make⟩ := Z.make (𝒱 := (Finset.Iic k).image (edgeCircles L A)) (q.interior.ask q.depth η) (B + 1) k
    (Finset.forall_mem_image.2 fun j _ => ⟨(rims_pairwise_apart_and_holds_margin j).1, _, margin_pos j, (rims_pairwise_apart_and_holds_margin j).2⟩) (hasPoles pole) flat
  choose Y θ inner make using fun i => make _ (V.mem i) _ (V.pos i)
    (fun V => {X | ∀ τ ≤ (k, k, k, k), ∀ e : V = edgeCircles L A τ.1, e ▸ X ∈ (Z.test τ.1 τ.2.1 τ.2.2.1 τ.2.2.2).lists}) fun V =>
      (finite_Iic _).eventually_all.2 fun τ _ => eventually_all.2 (by rintro rfl; exact (Z.test ..).mem)
  obtain ⟨Y₀, near, y₀⟩ := q.interior.around
  let need (i) : Request A (coords m) := ⟨Y i, ⟨μ, μ0, inner i⟩, θ i, 1, one_pos⟩
  obtain ⟨N, top⟩ := Grows.out (l := l)
  choose M le ge using fun i => ((need i).le_nth.and (eventually_ge_atTop (N i))).exists
  choose T sec bound make using fun i => make i (.nth (M i))
  have good (i) : Good (.nth (M i) : Request A (coords m)) (F + η • border m) η (T i) := ⟨sec i, bound i⟩
  obtain ⟨r, ext⟩ := extend L (border_smul_mem B) (deg_nonneg (smul_nonneg (by linarith) border_nonneg)) B
    (y₀.ask (q.depth + q.depth) (δ / 2 / (Fintype.card J + 1))) μ0 one_pos
  have := border_nonneg (m := m)
  refine ⟨T, r.interior.ask r.depth (δ / 2), fun r => ((tendsto_atTop_mono ge top).eventually r.le_nth).mono fun i l =>
    ((good i).mono l).widen (widen_mem pole _) (widen_mem pole _) (by gcongr) ηq, (V.tendsto.eventually (eventually_blob near)).mono fun i near x S sx g R cR => ?_⟩
  obtain ⟨u, su, H⟩ := shrinks_all .univ (P := fun j u => ∃ S' : L.Fun, Good (need i) ((B + 1) • border m) (B + 1) S' ∧
      (S' - op u • S j).IsBoundedByPow univ Y₀ fun _ => pw (q.depth + q.depth))
    (fun _ _ _ ⟨_, g, h⟩ l => ⟨_, Good.stable.smul g l, by simpa [smul_sub, mul_smul] using (Stable.le ..).smul h l⟩) fun j _ =>
      let ⟨u, S', s, g, h⟩ := ext _ ⟨(g j).1, (g j).2⟩ (need i) (inner i)
      ⟨u, s, S', g.widen (widen_mem (border_smul_mem _) _) (border_smul_mem _) (add_smul ..).ge (by linarith), h⟩
  choose S' g' same using fun j => H j (Finset.mem_univ j)
  let S₀ (j : Option J) := j.elim (op x • T i) S
  let S₁ (j : Option J) := j.elim (op (x * u) • T i) S'
  choose P cP oP using fun j => (S₀ j).exists_on
  have cU := (cR.union L.countable).union (countable_iUnion cP)
  obtain ⟨Q, cQ, iQ, dQ⟩ := Stage.exists_room cU
  obtain ⟨Φ, frac, rel, pass⟩ := make i (x * u) (range S₁) ((sx.mul su).mono (by simp; field_simp; linarith)) (finite_range _) ⟨none, rfl⟩
    (forall_mem_range.2 fun j => suffices h : Good (need i) ((B + 1) • border m) (B + 1) (S₁ j) from ⟨h.1, h.2⟩
      j.rec (Good.stable.smul (((good i).mono (le i)).widen (widen_mem pole _) (border_smul_mem _) (by rw [add_smul]; gcongr) (by linarith)) (sx.mul su).norm_le) g')
    _ inter_subset_right ((cU.union cQ).mono inter_subset_left)
  refine ⟨fun j => Φ (S₁ j), fun j => frac _ ⟨j, rfl⟩, fun τ l => ?_, fun c hc y m t lt ε weak => ?_⟩
  · obtain ⟨X, m, p⟩ := pass _ (Finset.mem_image_of_mem _ (Finset.mem_Iic.2 l.1))
    exact ⟨X, m τ l rfl, .mono p (tests τ l)⟩
  have off (j) := (hc j).1.mono (sdiff_subset_compl ..)
  obtain ⟨e, a, o, small⟩ := weak.exists_on (Q := Q) (.sum fun j _ => ((oP j).mono fun _ h => .inl (.inr (mem_iUnion.2 ⟨j, h⟩))).left (off j)
    ((hc j).1.mono fun _ h => .inl (.inl h.1))) cU (fun _ h => .inl (.inr h)) (by rwa [dQ.symm.sdiff_eq_left])
  have diff (j) : (L.left (c j) (S₁ j - op u • S₀ j)).IsBoundedByPow (y.1 • V.U i) (blob y.2 (V.r i)) fun _ => pw t :=
    j.rec (by simpa [S₀, S₁, mul_smul] using .zero) fun j => (((same j).onto (near _ m.2)).left (off _)).weaken fun _ _ => by
      grw [deep_iff_nnnorm_le_power.1 (hc _).2]; simpa [← pw_add]
  refine (((rel _ (e * c ·) S₁ (fun j => ⟨⟨j, rfl⟩, (o.mul ((hc j).1.mono fun _ h => .inl (.inl (.inl h.1)))).inter (a.off.mul (off j)),
    a.deep.mul (hc j).2 (by simp)⟩) y m t lt ?_).add (Bop.small_of_rank ((Bop.rank_mul_le_left (1 - e) (∑ j, c j * Φ (S₁ j) y)).trans a.rank))).mono
      (sub_le_sub_left ηq _) (add_le_add_left ηq _)).of_eq (by simp only [mul_assoc, ← Finset.mul_sum]; noncomm_ring)
  refine Eq.subst (motive := fun S : L.Fun => S.IsBoundedByPow _ _ _) ?_ (((Stable.le ..).smul small su.norm_le).add
    ((Stable.le ..).left (Fun.IsBoundedByPow.sum (t := .univ) fun j _ => diff j) a.off (deep_zero_iff.1 a.deep)))
  simp [-Fintype.sum_option, left_mul a.off (off _), Finset.smul_sum, S₀]

theorem View.solve {c : Option J → ℕ → G × Pt (m + 1) → Bop K} (tame : ∀ j, Z.Tame l (c j)) (sites : ∀ j i, c j i ∈ sited L _) (φ : J → G × Pt (m + 1) → ℝ) (B : ℝ)
    (h : ∀ q : Request A (coords m), ∀ᶠ η in 𝓝[>] 0, ∀ T : ℕ → L.Fun, (∀ r : Request A (coords m), ∀ᶠ i in l, Good r (F + η • border m) η (T i)) →
      ∀ r : Request A (coords m), ∀ᶠ i in l, ∃ (x : Bop K) (S : J → L.Fun), Shrinks x r.err ∧ (∀ j, Good r (B • border m) B (S j)) ∧ ∀ y ∈ Z.O ×ˢ q.set,
        Weak (y.1 • V.U i) (blob y.2 (V.r i)) q.err (pw q.depth) (∑ j, L.left (c j i y) (j.elim (op x • T i) S)) ∧
        ∀ j, Weak (y.1 • V.U i) (blob y.2 (V.r i)) q.err (pw (min q.depth (φ j y - q.err))) (S j)) :
    ∃ (w : Option J → ℕ → G × Pt (m + 1) → Bop K) (B : ℝ) (n : ℕ → ℕ), Tendsto n l atTop ∧ (∀ j i, w j i ∈ sited L _) ∧ (∀ j, ∀ᶠ i in l, w j i ∈ Z.Frac B (n i)) ∧
      Z.Basic l (w none) ∧ (∀ j, Z.ValuationGe₂ (coords m) l (w j) (j.elim (low ·.2 F) φ)) ∧ Z.Zero l (∑ j, c j * w j) := by
  classical
  obtain ⟨C, one, big, le⟩ := ((eventually_ge_atTop 1).and ((eventually_le_border pole).and (eventually_ge_atTop B))).exists
  obtain ⟨w, H⟩ := Request.diag (l := l) (P := fun (q : Request A (coords m)) i (w : ℕ × (Option J → sited L (G × Pt (m + 1)))) => q.depth ≤ w.1 ∧
      (∀ j, (w.2 j).1 ∈ Z.Frac (C + 1) w.1) ∧ Z.PassesFirstTests (C + 1) w.1 (w.2 none) ∧ ∀ y ∈ Z.O ×ˢ q.set, Small q.depth q.err (∑ j, c j i y * (w.2 j).1 y) ∧
      ∀ j : Option J, Small (min q.depth (j.elim (low ·.2 F) φ y - q.err)) q.err ((w.2 j).1 y)) fun q => by
    have := q.pos
    choose s deep using fun j => (tame j).deep q.interior
    obtain ⟨θ, ⟨lθ, θ0⟩, sθ⟩ := (((eventually_ge_atTop (q.depth + q.err)).and (eventually_ge_atTop 0)).and (eventually_all.2 fun j => eventually_ge_atTop (-s j))).exists
    obtain ⟨M, bound⟩ := exists_abs_le q.interior.bounded (q.interior.slow_low border_mem)
    obtain ⟨η, η0 : 0 < η, h, lη⟩ := (eventually_mem_nhdsWithin.and ((h (q.interior.ask θ (q.err / 2))).and
      ((eventually_le_nhds (show 0 < q.err / (|M| + 4) by positivity)).filter_mono nhdsWithin_le_nhds))).exists
    rw [le_div_iff₀ (by positivity)] at lη
    have : 0 ≤ η * |M| := by positivity
    obtain ⟨T, r, good, make⟩ := V.make (J := J) pole flat one big (q.interior.ask θ η) ⌈q.depth⌉₊
    filter_upwards [make, h T good r, eventually_all.2 deep, V.low_of_obeys (S := T) (fun Y y => (good (y.ask 0)).mono fun _ h => h.2.weaken fun _ i =>
      (y.divisorWeight_eq_powNeg_of_interior (widen_mem pole η) i η).le) (mild_low (widen_mem pole η) η) (q.interior.ask θ η)] with i make ⟨x, S, sx, g, weak⟩ deep low
    choose R off cR on using (sites · i)
    obtain ⟨w, frac, tested, rel⟩ := make x S sx (fun j => (g j).widen (border_smul_mem _) (border_smul_mem _) (smul_le_smul_of_nonneg_right le border_nonneg) le) _
      (countable_iUnion cR)
    refine ⟨(⌈q.depth⌉₊, fun j => ⟨w j, Z.sites (frac j)⟩), Nat.le_ceil _, frac, tested, fun y m => ⟨(rel (c · i y) (fun j =>
      ⟨(on j y).mono fun _ h => ⟨mem_iUnion.2 ⟨j, h⟩, off j h⟩, (deep j y m).mono (neg_le.1 (sθ j))⟩) y m θ le_rfl _ (weak y m).1).mono
        (by simp; linarith) (by simp; linarith), fun j => ?_⟩⟩
    have one (t) (l : t ≤ θ) (ε) (h : Weak (y.1 • V.U i) (blob y.2 (V.r i)) ε (pw t) (j.elim (op x • T i) S)) : Small (t - η) (η + ε) (w j y) := by
      simpa using rel (if · = j then 1 else 0) (fun _ => by split; exacts [⟨by simp, Deep.one.mono (by simpa)⟩, ⟨by simp, .zero⟩]) y m t l ε (h.cast (by
        rw [Finset.sum_eq_single j] <;> simp +contextual [by simpa using left_sub (L := L) (c := 1) (d := 1) (by simp) (by simp)]))
    cases j with
    | none =>
      have := mul_le_mul_of_nonneg_left (abs_le.1 ((bound _ m.2).trans (le_abs_self M))).1 η0.le
      exact (one (min θ (Stokes.low y.2 (F + η • border _) - η - η)) inf_le_left η (((low y m).smul (deep_zero_iff.2 sx.norm_le)).cast rfl)).mono
        (by simp only [Option.elim, map_add, map_smul, smul_eq_mul, Interior.ask_depth, Interior.ask_err]; grind) (by linarith)
    | some j => exact (one _ inf_le_left _ ((weak y m).2 j)).mono (by dsimp [Interior.ask]; grind) (by simp; linarith)
  have top : Tendsto (w · |>.1) l atTop := tendsto_atTop.2 fun k => (H (.nth k)).mono fun _ ⟨_, l, h⟩ => Nat.cast_le.1 (l.2.1.trans h.1)
  have frac (j) := (H (.nth 0)).mono fun _ h => h.choose_spec.2.2.1 j
  exact ⟨fun j i => (w i).2 j, _, _, top, fun _ _ => Subtype.prop _, frac, ⟨_, _, top, frac _, fun k N θ e => (top.eventually_ge_atTop (k + N + θ + e)).mp
    ((H (.nth 0)).mono fun _ ⟨_, _, h⟩ l => h.2.2.1 (k, N, θ, e) (by simp only [Prod.mk_le_mk]; omega))⟩,
    fun j q => (H q).mono fun _ ⟨_, l, h⟩ y m => ((h.2.2.2 y ⟨m.1, l.1 m.2⟩).2 j).mono (min_le_min l.2.1 (sub_le_sub_left l.2.2 _)) l.2.2,
    AnnulusStageData.zero_iff.2 fun q => (H q).mono fun _ ⟨_, l, h⟩ y m => ((h.2.2.2 y ⟨m.1, l.1 m.2⟩).1.mono l.2.1 l.2.2).of_eq (by simp)⟩

end SteinbergForms.Filling.Stokes
