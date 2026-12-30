import Gln.GaussianModel.RankTwo.Descent.DirectImage.Closure.IsomorphismInvariance
import Gln.GaussianModel.RankTwo.Descent.DirectImage.Defs
import Gln.GaussianModel.RankTwo.Descent.DirectImage.HallExact
import Gln.GaussianModel.RankTwo.Descent.DirectImage.Closure.KernelSubstitution

noncomputable section
namespace RankTwoForms.Descent.Image
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Equiv
variable {k : Lin} [Tensor k] {ι κ : Type} [Finite ι] [Finite κ] {n : ℕ} {Φ : k.Sub (Fin n ⊕ Unit)} {R T U : Set Site}

def overLabel (Φ : k.Sub (Fin n ⊕ Unit)) (X : Fin n → k.Sub ι) : k.Sub ι := pack (packAlong ι Φ) (kernels X)

omit [Tensor k] in
theorem mem_overLabel {P : Class k} {X : Fin n → k.Sub ι} (p : P Φ) (x : ∀ i, P (X i)) : P (overLabel Φ X) := P.pack (P.packAlong p) (mem_kernels x)

theorem turn_overLabel (p : IsPacking Φ) (o : On Uᶜ Φ) {Θ : Fin n → k.Sub (Unit ⊕ Unit)} (t : ∀ i, On U (Θ i)) (q : ∀ i, IsPacking (Θ i)) :
    IsPacking (overLabel Φ Θ) ∧ ∀ {X : Fin n → k.Sub Unit} {Z δ}, (∀ i, On U (X i)) → On U Z → (∀ i, dist (turn (Θ i) (X i)) Z ≤ δ) →
      dist (turn (overLabel Φ Θ) (overLabel Φ X)) Z ≤ δ := by
  have i {ι : Type} [Finite ι] {X : Fin n → k.Sub ι} (x : ∀ i, On U (X i)) : Indep (kernels X) Φ := On.indep_compl (mem_kernels x) o
  have comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat κ ι) (X : Fin n → k.Sub ι) : (overLabel Φ X).comap f = overLabel Φ fun i => (X i).comap f := by
    rw [overLabel, ← p.pack_comap, overLabel]; apply congrArg; ext; simp [kernels]
  have map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : Fin n → k.Sub ι} (x : ∀ i, On U (X i)) : (overLabel Φ X).map f = overLabel Φ fun i => (X i).map f := by
    rw [overLabel, ← p.pack_map f (i x), overLabel]; apply congrArg; ext v; simp [kernels]
    exact ⟨fun ⟨w, h, e⟩ i => ⟨_, h i, e ▸ rfl⟩, fun h => by
      choose w m e using h
      exact ⟨fun p => w p.2 p.1, m, funext fun p => congrFun (e p.2) p.1⟩⟩
  have const {Z : k.Sub Unit} (z : On U Z) : (overLabel Φ fun _ => Z) = Z :=
    (congrArg (pack _) (by ext; simp [kernels])).trans (p.pack_left (On.indep_compl z o))
  have iso i := isPacking_iff_iso.1 (q i)
  have Q : IsPacking (overLabel Φ Θ) := isPacking_iff_iso.2 <| by
    constructor <;> simp [comap, map _ t, (iso _).source, (iso _).kernel, (iso _).target, (iso _).slack, const]
  refine ⟨Q, fun {X Z δ} x z d => ?_⟩
  have : turn (overLabel Φ Θ) (overLabel Φ X) = overLabel Φ fun i => turn (Θ i) (X i) := by
    simp only [turn_eq_relImage, Q, q, relImage]
    rw [← map _ fun i => by sites [x i, t i], comap, overLabel, overLabel, ← (p.along _).pack_inf, overLabel]; refine congrArg _ (congrArg _ ?_); ext; simp [kernels, forall_and]
  have ne := p.nonempty
  rw [this, ← const z, overLabel, overLabel, (p.along _).dist_pack (i fun i => by rw [turn_eq_relImage (q i)]; sites [x i, t i]).base (i fun _ => z).base, p.rk_base]
  simp only [kernels, dist_reindex, dist_pi]
  grw [d]
  simp [mul_right_comm _ δ, (Fin.pos' : 0 < n).ne']

variable [Complete k] [IsRich k] {P : SubField k} {g : ℕ → Perm Site} {X J : k.Sub Unit} {u δ : ℝ}

omit [IsRich k] in
theorem hallRank_le_hull (h : Copies R T g) (x : On R X) (j : On (R ∪ T) J) (p : 0 < u) (l : u ≤ 1) :
    hallRank T ⊤ u X J ≤ u * Fun.mean.hull u⁻¹ X fun i => perm (g i) J := by
  classical
  have m := Fun.mean.isMinimiser u⁻¹ X fun i => perm (g i) J
  have o (i) : On (g i '' T)ᶜ (Fun.mean.minimiser u⁻¹ X fun i => perm (g i) J) := by
    have e : Fun.mean.share (fun i => perm (g i) J) = Fun.mean.share fun a => if a = i then ⊤ else perm (g a) J := by
      ext; rw [Fun.share_eq, Fun.share_eq]
      exact congrArg _ (ultralimit_congr₄ (((eventually_cofinite_ne i).filter_mono hyperfilter_le_cofinite).mono fun _ n => by simp [n]))
    convert Fun.mean.on_minimiser (S := (g i '' T)ᶜ) (A := fun a => if a = i then ⊤ else perm (g a) J) u⁻¹ (On.compl x (h.shared i).symm) fun a => ?_ using 1
    · unfold Weight.minimiser; rw [e]
    · split
      exacts [Class.top _, On.compl (On.copy j (h.fix a)) (Disjoint.union_left (h.shared i) (h.pairwise ‹_›)).symm]
  generalize Fun.mean.minimiser u⁻¹ X (fun i => perm (g i) J) = Z at m o
  rw [← m.eq, mul_add, mul_inv_cancel_left₀ p.ne', ← sub_le_iff_le_add']
  refine Fun.mean.const_le fun i => ?_
  obtain ⟨Z, rfl⟩ : ∃ Z', perm (g i) Z' = Z := ⟨_, perm_perm_inv ..⟩
  have e := On.fixed x (h.fix i)
  have := hallRank_le (S := T) (J := J) (r := u) (X' := Z) (Class.top _) (On.compl x h.disjoint.symm) (by simpa) (by simpa using on_perm.1 (o i))
    ((perm (g i)).le_iff.1 (m.le.trans e.ge))
  nth_rw 2 [← e]
  simpa [excess_of_ge₂ (m.le.trans e.ge), add_comm] using this

theorem exists_general (r : P.Rich) (c : R.Countable) (t : T.Countable) (h : Copies R T g) (x : On R X) (j : On (R ∪ T) J) (K : k.Sub Unit)
    (p : 0 < u) (l : u ≤ 1) (d : 0 < δ) : ∃ (n : ℕ) (y : Fin n → ℕ) (Φ G Θ : _), (P.toClass ⊓ On (R ∪ ⋃ i, g i '' T)ᶜ) Φ ∧
      (P.toClass ⊓ On (R ∪ ⋃ i, g i '' T)ᶜ) G ∧ IsPacking Θ ∧ On Rᶜ Θ ∧ rk G = u ∧ dist (turn Θ (overLabel Φ fun i => perm (g (y i)) K)) K ≤ δ ∧
        hallRank T ⊤ u X J ≤ exc (X ⊓ turn Θ G) J + 3 * δ := by
  choose Θ _ off q near using fun i => (rich_top (Ω := k)).swaps (g i)⁻¹ R c (fun s m => (g i).symm_apply_eq.2 (h.fix i s m).symm) (X := perm (g i) (J.prod K)) trivial δ d
  replace near (i) : dist (turn (Θ i) (perm (g i) J)) J + dist (turn (Θ i) (perm (g i) K)) K < δ := by simpa [← turnEmb_apply (q i), dist_prod] using near i
  obtain ⟨U, cU, s, oJ, oK, o⟩ := Site.exists_large <| (Site.eventually_subset (c.union (Set.countable_iUnion fun i => t.image (g i)))).and <| (eventually_on J).and <|
    (eventually_on K).and <| eventually_countable_forall.2 fun i => (eventually_on (Θ i)).and ((eventually_on (perm (g i) J)).and (eventually_on (perm (g i) K)))
  have oX : On U X := On.mono (On.inl x) s
  obtain ⟨n, n0, small⟩ := ((eventually_gt_atTop 0).and
    (((tendsto_const_div_atTop_nhds_zero_nat u⁻¹).sqrt.const_mul 3).eventually_lt_const (u := δ) (by simpa))).exists
  obtain ⟨G, kG, oG, rG, le⟩ := exists_mean_hullTest r cU (one_le_inv₀ p |>.2 l) n0 small
  replace rG : rk G = n * u := by rw [← inv_inv u, ← rG]; field_simp
  obtain ⟨y, big⟩ : ∃ y : Fin n → ℕ, Fun.mean.hull u⁻¹ X (fun i => perm (g i) J) - 2 * δ < hullTest G X fun i => perm (g (y i)) J := by
    by_contra! b
    nlinarith [le Fun.mean oX (o · |>.2.1), (Fun.mean.pow n).le_const b, rk_le_one X]
  obtain ⟨V, cV, v⟩ := exists_on G
  have := NeZero.of_pos n0
  obtain ⟨Φ, φ, kΦ, oΦ⟩ := r.ample.exists_packing (Fin n) (cU.union cV)
  obtain ⟨Q, turns⟩ := turn_overLabel (U := U) φ (by sites) (fun i => (o (y i)).1) fun _ => q _
  have mΦ : (P.toClass ⊓ On (R ∪ ⋃ i, g i '' T)ᶜ) Φ := ⟨kΦ, by sites⟩
  refine ⟨n, y, Φ, pack Φ G, _, mΦ, Class.pack _ mΦ ⟨kG, by sites⟩, Q, mem_overLabel (by sites) fun _ => off _, by simp [φ.rk_pack (X := G) (by sites), rG, n0.ne'],
    turns (fun _ => (o _).2.2) oK fun _ => (le_add_of_nonneg_left dist_nonneg).trans (near _).le, ?_⟩
  have a := turns (fun _ => (o _).2.1) oJ fun _ => (le_add_of_nonneg_right dist_nonneg).trans (near _).le
  have m := mem_kernels fun i => (o (y i)).2.1
  have b : exc (X ⊓ pack Φ G) (overLabel Φ fun i => perm (g (y i)) J) = u * hullTest G X fun i => perm (g (y i)) J := by
    have := φ.pack_tens (Y := X) (by sites) G
    rw [pow_unit] at this
    rw [← this, overLabel, (φ.along _).excess_pack_eq_mul_rank (Indep.base (by sites)) (Indep.base (by sites)), φ.rk_base, hullTest, rG, Nat.card_fin]; field_simp
  rw [← (turnEmb Q).excess_hom_eq, Hom.map_inf, turnEmb_of_indep Q (On.indep_compl x (mem_overLabel (by sites) fun _ => off _)), turnEmb_apply, turnEmb_apply] at b
  have := b.ge.trans ((excess_triangle₄ _ J _).trans (add_le_add_right ((excess_le_dist₂ ..).trans ((dist_comm ..).trans_le a)) _))
  nlinarith [hallRank_le_hull h x j p l]

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} (Y : Presented k S) (f : SitedFieldEmbedding S.const.lin k)

def Labelled (R : Set Site) (K : k.Sub Unit) (ε : ℝ) (U : k.Sub Unit) : Prop := ∃ (g : ℕ → Perm Site) (n : ℕ) (y : Fin n → ℕ) (Φ G Θ : _),
  Copies R Y.sites g ∧ (∀ i, On (g i '' Y.sites ∪ (⋃ i, g i '' Y.sites)ᶜ) (perm (g i) K)) ∧ (f.range.toClass ⊓ On (⋃ i, g i '' Y.sites)ᶜ) Φ ∧
    (f.range.toClass ⊓ On (⋃ i, g i '' Y.sites)ᶜ) G ∧ IsPacking Θ ∧ On Rᶜ Θ ∧ dist (turn Θ G) U ≤ ε ∧ dist (turn Θ (overLabel Φ fun i => perm (g (y i)) K)) K ≤ ε

theorem supplies_labelled (w : Y.source = ⊤) : Y.Supplies (Labelled Y f) := fun R T X J K u ε c d sub x j p e => by
  obtain ⟨V, v, s, oJ, oK⟩ := Site.exists_large <| (Site.eventually_subset Y.countable).and <| (eventually_on J).and (eventually_on K)
  replace v : (V \ R).Countable := v.mono Set.sdiff_subset
  replace s : Y.sites ⊆ V \ R := by sites
  obtain ⟨g, h, -⟩ := exists_copies ℕ c v c Set.disjoint_sdiff_right
  obtain ⟨ζ, z, z₁, z₂, z₃⟩ : ∃ ζ > 0, 3 * ζ < ε / 2 ∧ 3 * ζ < (ε / 2 / 2) ^ 2 ∧ 3 * ζ < u * ε / 2 := by
    simpa only [lt_min_iff] using exists_pos_mul_lt (a := min (ε / 2) (min ((ε / 2 / 2) ^ 2) (u * ε / 2))) (by positivity) 3
  obtain ⟨n, y, Φ, G, Θ, ⟨kΦ, oΦ⟩, ⟨kG, oG⟩, q, o, r, near, big⟩ := exists_general (J := J) f.rich_range c v h (On.mono x sub) (by sites) K (lt_min p one_pos) (min_le_right ..) z
  have oU : On Rᶜ (turn Θ G) := by rw [turn_eq_relImage q]; sites
  rw [← rk_turn q] at r
  obtain ⟨X₁, l₁, o₁, b₁, s₁⟩ : ∃ X₁ ≤ X, On T X₁ ∧ u * exc X X₁ ≤ exc X J + 3 * ζ ∧ exc X₁ (X ⊓ turn Θ G ⊔ J) ≤ 3 * ζ := by
    generalize turn Θ G = U at *
    obtain l | l := le_total 1 u
    · obtain rfl : U = ⊤ := eq_of_le_of_rk_le le_top (by simpa [r])
      exact ⟨X, le_rfl, x, by simp; linarith [exc_nonneg X J], by simpa [excess_eq_zero₂.2] using z.le⟩
    have le := hallSub_le (S := V \ R) (N := ⊤) (r := u) (X := X) (J := J)
    have o := hallSub_on (S := V \ R) (r := u) (J := J) (Class.top _) x (by sites)
    rw [min_eq_left l] at big r
    unfold hallRank at big
    generalize hallSub (V \ R) ⊤ u X J = X₁ at *
    have a := excess_triangle₄ (X ⊓ U) (X₁ ⊓ U) J
    have b : exc (X ⊓ U) (X₁ ⊓ U) = exc X X₁ * u := by simpa [r] using excess_inf_pow₃ (X := X) (X' := X₁) (Q := U) (by sites) (by sites)
    simp only [pow_unit, inf_top_eq, ← excess_of_ge₂ le] at big
    refine ⟨X₁, le, o, by linarith [excess_mono₃ (inf_le_left : X ⊓ U ≤ X) (le_refl J), exc_nonneg X₁ J], (excess_mono₃ le_rfl (sup_le_sup_right (inf_le_inf_right U le) J)).trans ?_⟩
    rw [sup_comm, Hulls.exc_sup_eq_sub_of_le inf_le_left]; linarith
  obtain ⟨X', U, l, o', -, -, -, off, rU, b, span⟩ := exists_span_of_near (k := ⊤) (F := ⊤) (N := ⊤) (J := J) (U₁ := turn Θ G) rich_top (c.mono sub) trivial (Class.top _) le_rfl
    (fun _ _ _ _ => auxiliaryOperator_top) trivial trivial l₁ o₁ trivial trivial le_top (by sites) (half_pos e) (by simpa using s₁.trans z₂.le)
  obtain ⟨W, cW, oW⟩ := exists_on (turn Θ G)
  obtain ⟨π, W', fix, -, -, dW, new⟩ := exists_perm_fresh ((c.mono sub).union (v.union (cW.mono (Set.sdiff_subset (t := R))))) c U
  replace off := Values.off_perm off fun s m => fix s (.inl m)
  rw [← (perm π).dist_eq, On.fixed (X := turn Θ G) (by sites) fix] at rU
  replace span := (perm π).mono span
  simp only [inf_top_eq, Hom.map_inf, Hom.map_sup, On.fixed (On.inl x) fix, On.fixed (On.inl o') fix, On.fixed (X := J) (by sites) fix] at span
  have le : ⋃ i, g i '' Y.sites ⊆ ⋃ i, g i '' (V \ R) := by gcongr
  simp only [w, inf_top_eq]
  refine ⟨X', perm π U, l.trans l₁, o', le_top, by sites, by linarith [(abs_le.1 (abs_rk_sub_le (turn Θ G) (perm π U))).1, min_le_left u 1],
    by nlinarith [excess_triangle₄ X X₁ X'], span, g, n, y, Φ, G, Θ, h.mono le_rfl s, fun i => ?_, ⟨kΦ, by sites⟩, ⟨kG, by sites⟩, q, o, by linarith, by linarith⟩
  refine On.mono (On.copy (T := V \ R) (by sites) (h.fix i)) fun a m => or_iff_not_imp_right.2 fun b => ?_
  obtain ⟨j, b⟩ := Set.mem_iUnion.1 (not_not.1 b)
  obtain rfl | ne := eq_or_ne i j
  exacts [b, (Disjoint.union_left (h.shared j) (h.pairwise ne) |>.notMem_of_mem_left m (Set.image_mono s b)).elim]

end RankTwoForms.Descent.Image
