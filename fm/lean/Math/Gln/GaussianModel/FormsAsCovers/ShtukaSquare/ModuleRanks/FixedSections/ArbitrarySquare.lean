import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.ThetaPartition
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.QuotientComparison
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.RowPresentation
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.LargeSubrings

set_option maxHeartbeats 300000
noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Fixed
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology Image Diagonal Square
open QuaternionForms (Gauge consts)
open Grand.Variety (ev od map_ev commute_evenEmbedding_oddEmbedding)
open scoped ENNReal
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝔎 ℒ R Λ : Type} [Group 𝔎] [Preorder ℒ] [OrderBot ℒ] [Sections R] [Ring Λ] (S : Square L n)

def realDeg : ℚ × ℚ →+ ℝ × ℝ := .mk' (fun D => (D.1, D.2)) (by simp)

def mult (𝔞 : Set ((ℚ × ℚ) × S.R)) (D : ℚ × ℚ) : Submodule S.Λ S.Amb := ⨆ p ∈ 𝔞, S.im p.2 (realDeg (D - p.1))

variable {S} {𝔞 𝔟 𝔣 : Set ((ℚ × ℚ) × S.R)} {D : ℚ × ℚ} {A : Set (Label n)} {𝓢 : Graded (ℚ × ℚ) S.R}

theorem mult_le (h : 𝔞 ⊆ S.graded.all) : mult S 𝔞 D ≤ S.Γ (realDeg D) :=
  iSup₂_le fun p m => (im_le (D := realDeg p.1) (h m) _).trans_eq (by rw [← map_add, add_sub_cancel])

theorem mult_mono (h : 𝔞 ⊆ 𝔟) : mult S 𝔞 D ≤ mult S 𝔟 D := biSup_mono h

theorem isIdeal_equations (le : 𝓢 ≤ S.graded) (A) : 𝓢.IsIdeal (S.eqs 𝓢 A) := ⟨fun _ => And.left, fun {a s p} m k =>
  ⟨(a + p.1, s * p.2), ⟨𝓢.mul_mem m k.1, k.2.mul_left (S.poly_mem (Graded.mem_of_le le m))⟩, 1, 𝓢.one_mem' _, (mul_one _).symm⟩⟩

theorem rational (dim : S.d ≠ 0) (A D) : S.G (S.space₂.ideal S.Γ (S.rels A) (realDeg D)) (mult S (S.eqs S.graded A) D) = 0 := by
  refine (S.G.iSup_eq_zero).2 fun ⟨E, f⟩ => (S.G.iSup_eq_zero).2 fun m => bot_unique (le_of_forall_gt_imp_ge_of_dense fun ε pos => ?_)
  let len (E : ℝ × ℝ) := S.vol * max (realDeg D - E).1 0 ^ S.d * max (realDeg D - E).2 0 ^ S.d
  obtain ⟨r, r0, h⟩ := Metric.eventually_nhds_iff.1 (((show Continuous fun E' => ENNReal.ofReal (len E - len E') from
    ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto E).eventually_le_const (u := ε) (by simpa))
  obtain ⟨a, a₁, a₂⟩ := exists_rat_btwn (lt_add_of_pos_right E.1 r0)
  obtain ⟨b, b₁, b₂⟩ := exists_rat_btwn (lt_add_of_pos_right E.2 r0)
  have θ := (IsDenom.theta (S := S) (D := realDeg (a, b) - E) (sub_nonneg.2 ⟨a₁.le, b₁.le⟩)).mem
  have le := im_le θ (realDeg D - realDeg (a, b))
  rw [sub_add_sub_cancel'] at le
  refine le_trans (S.G.anti_right ?_) ((S.G.map_le (DistribSMul.toLinearMap _ _ f) (S.Γ (realDeg D - E)) (S.im (S.theta (realDeg (a, b) - E)) (realDeg D - realDeg (a, b)))).trans
    (le_trans ?_ (h (y := realDeg (a, b)) (max_lt (abs_sub_lt_iff.2 ⟨sub_lt_iff_lt_add'.2 a₂, (sub_neg.2 a₁).trans r0⟩) (abs_sub_lt_iff.2 ⟨sub_lt_iff_lt_add'.2 b₂, (sub_neg.2 b₁).trans r0⟩)))))
  · refine le_iSup₂_of_le ((a, b), f * S.theta (realDeg (a, b) - E)) ⟨by simpa only [add_sub_cancel] using! S.mul_mem m.1 θ, m.2.mul_right (S.poly_mem θ)⟩ ?_
    rintro _ ⟨_, ⟨ξ, x, rfl⟩, rfl⟩; exact ⟨ξ, by rwa [map_sub], mul_smul ..⟩
  have := S.vol_pos
  rw [ENNReal.ofReal_sub _ (by positivity), ← len_eq dim, ← len_eq dim]
  refine ENNReal.le_sub_of_add_le_right (S.finite _) (le_trans (add_le_add le_rfl ?_) (S.G.add_of_le le bot_le).le)
  rw [im, S.G.map_bot, LinearMap.ker_eq_bot.2 fun _ _ => (theta_unit _).smul_left_cancel.1]

theorem eventually_dense (dim : S.d ≠ 0) (A) : ∀ᶠ 𝓢 in S.graded.large, ∀ D, S.G (S.space₂.ideal S.Γ (S.rels A) (realDeg D)) (mult S (S.eqs 𝓢 A) D) = 0 := by
  refine eventually_countable_forall.2 fun D => ?_
  have top : mult S (S.eqs S.graded A) D ≤ _ := mult_le fun _ m => m.1
  have zero : S.G (mult S (S.eqs S.graded A) D) (⨆ p : S.eqs S.graded A, S.im p.1.2 (realDeg (D - p.1.1))) = 0 := by rw [mult, iSup_subtype', S.G.self]
  choose Z near using fun k : ℕ => exists_finset_near S.G (Square.ne_top top) (zero.trans_lt (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top k)))
  have : ∀ᶠ 𝓢 in S.graded.large, ∀ k, ∀ p : Z k, p.1.1.2 ∈ 𝓢.sec p.1.1.1 := eventually_countable_forall.2 fun k => eventually_all.2 fun p => Graded.eventually_mem p.1.2.1
  refine this.mono fun 𝓢 h => S.G.zero_trans (rational dim A D) (nonpos_iff_eq_zero.1 (ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero fun k => le_trans ?_ (near k).le))
  refine S.G.anti_right (iSup_le fun p => ?_)
  exact le_iSup₂ (f := fun p (_ : p ∈ S.eqs 𝓢 A) => S.im p.2 (realDeg (D - p.1))) p.1.1 ⟨h k p, p.1.2.2⟩

variable {y : R →ₒ S.R} {𝓒 : Cells n 𝔎 ℒ} {C : ℝ} {s T : ℚ} {𝓓 𝒢 : Finset ℚ} {Δ : ℝ≥0∞} {𝓡₀ : Graded ℚ R}

variable (S) in
structure IsFine (β : Set (Label n)) (C : ℝ) (s : ℚ) (Δ : ℝ≥0∞) (𝔣 : Set ((ℚ × ℚ) × S.R)) (D : ℚ × ℚ) : Prop where
  thin : (s : ℝ) < (realDeg D).1 ∧ (s : ℝ) < (realDeg D).2 ∧ S.colength β ((C, C) + realDeg D) < S.colength β (realDeg D - ((s : ℝ), (s : ℝ))) + Δ
  le : S.G (mult S (S.eqs S.graded β) D) (mult S 𝔣 D) ≤ Δ
  ge : S.G (mult S 𝔣 D) (mult S (S.eqs S.graded β) D) ≤ Δ

theorem mult_le_ideal : mult S (S.eqs S.graded A) D ≤ S.space₂.ideal S.Γ (S.rels A) (realDeg D) :=
  iSup₂_le fun p m => le_iSup₂_of_le (realDeg p.1, p.2) m (by rw [map_sub]; rfl)

theorem coker_le {σ} (dense : S.G (S.space₂.ideal S.Γ (S.rels A) (realDeg D)) (mult S 𝔞 D) = 0) :
    S.G (mult S {(0, 1)} D) (mult S ({((s, s), σ)} ∪ 𝔞) D) ≤ S.space₂.excess {(0, 1)} ({(((s : ℝ), (s : ℝ)), σ)} ∪ S.rels A) (realDeg D) := by
  refine (S.G.triangle _ _ _).trans ((add_le_add (S.G.mono_left ?_) ?_).trans_eq (add_zero _))
  · simp [mult, Space₂.ideal_singleton, im]
  rw [Space₂.ideal_union, Space₂.ideal_singleton, mult, iSup_union, iSup_singleton, map_sub]
  exact (S.G.sup_sup ..).trans (add_eq_zero.2 ⟨S.G.self _, dense⟩).le

theorem slice_along {R R₂ : Type} (B : SubquotientModule₂ (ℚ × ℚ) R₂ Λ) (y : R → R₂) : (B.slice y (T - s)).along (· - s) id = B.along (fun t => (t, T) - (s, s)) y := rfl

theorem IsCut.rank_le {k β} {A : Fin k → Set (Label n)} (cut : IsCut S β A C) {G ρ} {B : SubquotientModule₂ (ℚ × ℚ) S.R Λ} {σ : S.R} {χ : Fin k → S.R} {θ θ' : R} {p E E'} (r : IsLipschitz 𝓡₀ G 𝓓 ρ)
    (h : B.Over 𝓢) (le : 𝓢 ≤ S.graded) (maps : 𝓡₀.Maps 𝓢 p fun _ _ => y) (maps' : 𝓡₀.Maps 𝓢 p fun _ _ => (y <| ev ·)) (mσ : σ ∈ 𝓢.sec E) (mχ : ∀ i, od (χ i) ∈ 𝓢.sec E)
    (part : ∀ i, IsPart S A i E' σ (od (χ i))) (mθ : y θ ∈ 𝓢.sec 0) (mθ' : y θ' ∈ 𝓢.sec 0) (inv : θ * θ' = 1) (swap : ∀ t, ∀ f ∈ 𝓡₀.sec t, θ * f = ev f * θ) :
    ρ ((B.cut (S.eqs 𝓢 β)).along p (y <| ev ·)) ≤ ∑ i, ρ ((B.cut (S.eqs 𝓢 (A i))).along (p · - E) y) + ∑ t ∈ 𝓓, (B.cut ({(E, σ)} ∪ S.eqs 𝓢 β)).len G (p t) := by
  have poly {a f} (m : f ∈ 𝓢.sec a) := S.poly_mem (Graded.mem_of_le le m)
  have all {f} (h : ∀ i, S.Nearly (A i) 1 0 f) : S.Nearly β 1 0 f := cut.union ▸ nearly_iUnion h
  have mχ' (i) : od (χ i) * y θ ∈ 𝓢.sec E := add_zero E ▸ 𝓢.mul_mem (mχ i) mθ
  refine le_sum_rank r h cut.nonempty.some.pos.ne' maps maps' (isIdeal_equations le β) (fun i => isIdeal_equations le (A i)) mσ mχ' mθ' ?_
    (fun i q m => ⟨𝓢.mul_mem (mχ' i) m.1, all fun j => (eq_or_ne j i).elim (· ▸ m.2.mul_left (poly (mχ' i))) fun ne => (((part i).other ne).mul_right (poly mθ)).mul_right (poly m.1)⟩)
    fun i t f m => ?_
  · simp only [mul_assoc, ← map_mul, inv, map_one, mul_one]
    refine ⟨(𝓢.sec _).sub_mem mσ (sum_mem fun i _ => mχ i), all fun i => ?_⟩
    simpa using (part i).self.sub (Finset.sum_induction (s := Finset.univ.erase i) (od <| χ ·) (S.Nearly (A i) 1 0) (fun _ _ a b => by simpa using a.add b)
      (.of_norm (by simp)) fun j m => (part j).other (Finset.ne_of_mem_erase m).symm)
  rw [mul_assoc, ← map_mul, swap t f m, map_mul]
  exact (show Commute (y (ev f)) _ by rw [map_ev]; exact commute_evenEmbedding_oddEmbedding ..).symm.left_comm _

theorem compare [Countable ℒ] (pure : S.IsPure) (solves : S.Solves) (dim : S.d ≠ 0) (side : ∀ t : ℚ, ∀ f ∈ sec R t, y f ∈ S.graded.sec (t, 0)) (small : 𝓒.IsSmall S C) (lt : C + C < s)
    (fine : ∀ t ∈ 𝓓, ∀ g ∈ 𝒢, IsFine S (𝓒.set ⊥) C s Δ 𝔣 (t, T - g)) (le₀ : 𝓡₀ ≤ sections R) (count : 𝓡₀.all.Countable) :
    ∀ᶠ 𝓢 in S.graded.large, 𝓢 ≤ S.graded → 𝔣 ⊆ 𝓢.all → ∀ ⦃Λ : Type⦄ [Ring Λ] ⦃G : Gauge Λ⦄ ⦃B : SubquotientModule₂ (ℚ × ℚ) S.R Λ⦄ (m : ℝ≥0∞), B.Over 𝓢 →
      (∀ 𝔞 ⊆ 𝓢.all, ∀ 𝔟 ⊆ 𝓢.all, ∀ t ∈ 𝓓, G (B.ideal 𝔞 B.top (t, T)) (B.bot (t, T) ⊔ B.ideal 𝔟 B.top (t, T)) ≤
        m * ∑ g ∈ 𝒢, S.G (mult S 𝔞 (t, T - g)) (mult S 𝔟 (t, T - g))) → ∀ l,
        (∀ t ∈ 𝓓, ∑ i, (B.cut (S.eqs 𝓢 (𝓒.coset l i))).len G (t, T) ≤ (B.cut 𝔣).len G (t, T) + 2 * (m * ∑ _ ∈ 𝒢, Δ)) ∧
        ∀ ρ, IsLipschitz 𝓡₀ G 𝓓 ρ → (B.slice (y <| ev ·) T).Stable 𝓡₀ (fun t => B.ideal 𝔣 B.top (t, T)) →
          ρ ((B.cut 𝔣).slice (y <| ev ·) T) ≤ ∑ i, ρ (((B.cut (S.eqs 𝓢 (𝓒.coset l i))).slice y (T - s)).along (· - s) id) + ∑ _ ∈ 𝓓, 2 * (m * ∑ _ ∈ 𝒢, Δ) := by
  choose σ χ mσ part tiny using fun l => (isCut small l).exists_partition pure solves lt (𝓓.finite_toSet.image2 (fun t g => realDeg (t, T - g)) 𝒢.finite_toSet) (Δ := Δ)
    (Set.forall_mem_image2.2 fun t a g b => (fine t a g b).thin)
  simp only [Set.forall_mem_image2] at tiny
  obtain ⟨θ, swap⟩ := exists_exchange TestsBoundedBy.even (count.image Prod.snd)
  have const (c : consts R) := Graded.eventually_mem (side 0 c (by simpa using const_mem c.2))
  filter_upwards [eventually_dense dim (𝓒.set ⊥), eventually_countable_forall.2 fun l => eventually_all.2 fun i => eventually_dense dim (𝓒.coset l i),
    eventually_countable_forall.2 fun l => Graded.eventually_mem (𝓐 := S.graded) (a := (s, s)) (mσ l),
    eventually_countable_forall.2 fun l => eventually_all.2 fun i => Graded.eventually_mem (𝓐 := S.graded) (a := (s, s)) (part l i).mem, const θ, const θ⁻¹.1,
    (eventually_countable_ball count).2 fun p m => Graded.eventually_mem (side p.1 _ (Graded.mem_of_le le₀ m)),
    (eventually_countable_ball count).2 fun p m => Graded.eventually_mem (side p.1 _ (Image.move_mem TestsBoundedBy.even (Graded.mem_of_le le₀ m)))]
    with 𝓢 dense dense' mσ mχ mθ mθ' my my' le sub Λ _ G B m h below l
  have cut := isCut small l
  have piece (i) : 𝓒.coset l i ⊆ 𝓒.set ⊥ := cut.union ▸ Set.subset_iUnion _ i
  have coker {A t} (x : t ∈ 𝓓) (dense : ∀ D, S.G (S.space₂.ideal S.Γ (S.rels A) (realDeg D)) (mult S (S.eqs 𝓢 A) D) = 0) := (len_cut _ _).trans_le <|
    (below {(0, 1)} (Set.singleton_subset_iff.2 𝓢.one_mem) ({((s, s), od (σ l))} ∪ S.eqs 𝓢 A) (Set.union_subset (Set.singleton_subset_iff.2 (mσ l)) fun _ => And.left) t x).trans
      (mul_le_mul_right (Finset.sum_le_sum fun g _ => coker_le (dense (t, T - g))) _)
  refine ⟨fun t x => ?_, fun ρ r stable => ?_⟩
  · refine (sum_len_le h (𝔞 := S.eqs 𝓢 (𝓒.set ⊥)) (𝔟 := fun i => S.eqs 𝓢 (𝓒.coset l i)) (fun i _ m => ⟨m.1, m.2.subset (piece i)⟩) (mσ l) (mχ l)
      (fun i => ⟨(𝓢.sec _).sub_mem (mσ l) (mχ l i), (part l i).self⟩) (fun i _ ne => ⟨mχ l i, (part l i).other ne⟩) _).trans ?_
    rw [two_mul, add_left_comm]
    refine add_le_add ((Finset.sum_le_sum fun i _ => coker x (dense' l i)).trans ?_) ((len_near _ 𝔣 _).trans (add_le_add le_rfl ?_))
    · rw [← Finset.mul_sum, Finset.sum_comm]; exact mul_le_mul_right (Finset.sum_le_sum fun g m => (tiny l t x g m).2) _
    refine (below _ sub (S.eqs 𝓢 _) (fun _ => And.left) t x).trans (mul_le_mul_right (Finset.sum_le_sum fun g m => ?_) _)
    exact (S.G.triangle ..).trans ((add_le_add (fine t x g m).ge ((S.G.mono_left mult_le_ideal).trans (dense _).le)).trans_eq (add_zero _))
  have maps : 𝓡₀.Maps 𝓢 (·, T) fun _ _ => y := Graded.maps_hom y fun m => by simpa using my (_, _) m
  have maps' : 𝓡₀.Maps 𝓢 (·, T) fun _ _ => (y <| ev ·) := Graded.maps_hom (y.toRingHom.comp ev) fun m => by rw [Prod.mk_sub_mk, sub_self]; exact my' (_, _) m
  refine (cut_near r h maps' (isIdeal_equations le (𝓒.set ⊥)) stable).trans ((add_le_add (cut.rank_le r h le maps maps' (mσ l) (mχ l) (part l) mθ mθ'
    (congrArg Subtype.val θ.mul_inv) fun t f m => swap f ⟨(t, f), m, rfl⟩) le_rfl).trans ?_)
  rw [add_assoc, ← Finset.sum_add_distrib, two_mul]
  simp only [slice_along]
  exact add_le_add le_rfl (Finset.sum_le_sum fun t x => add_le_add ((coker x dense).trans (mul_le_mul_right (Finset.sum_le_sum fun g m => (tiny l t x g m).1) _))
    ((below (S.eqs 𝓢 _) (fun _ => And.left) _ sub t x).trans (mul_le_mul_right (Finset.sum_le_sum fun g m =>
      le_trans (S.G.mono_left (mult_mono (𝔞 := S.eqs 𝓢 _) (𝔟 := S.eqs S.graded _) fun _ m => ⟨Graded.mem_of_le le m.1, m.2⟩)) (fine t x g m).le) _)))

theorem box_le {N : SubquotientModule₂ ℚ R Λ} {𝓡 G Y m Φ} {t : ℚ} {c} (h : N.Thick 𝓡 G Y 𝒢 m) (maps : 𝓢.Maps 𝓡 Prod.snd Φ) (a : 𝔞 ⊆ 𝓢.all) (b : 𝔟 ⊆ 𝓢.all)
    (shift : ∀ p ∈ 𝓢.all, ∀ T', Φ ((t, T') - p.1) (t, T') p.2 = Φ ((t, T) - p.1) (t, T) p.2)
    (len : ∀ (T : ℚ) (Gen Rel : Set ((ℚ × ℚ) × (Unit → S.R))), (∀ p ∈ Gen ∪ Rel, ∀ ω, p.2 ω ∈ 𝓢.sec p.1) →
      Y.G (spanOf (fun t : ℚ => Y.Γ t) (ModuleRanks.push true Φ (t, T) Gen) (second true (t, T)))
        (spanOf (fun t : ℚ => Y.Γ t) (ModuleRanks.push true Φ (t, T) Rel) (second true (t, T))) =
        c * S.G (spanOf (fun D : ℚ × ℚ => S.Γ (D.1, D.2)) Gen (t, T)) (spanOf (fun D : ℚ × ℚ => S.Γ (D.1, D.2)) Rel (t, T))) :
    G ((N.box Φ).ideal 𝔞 (N.box Φ).top (t, T)) ((N.box Φ).bot (t, T) ⊔ (N.box Φ).ideal 𝔟 (N.box Φ).top (t, T)) ≤
      m * c * ∑ g ∈ 𝒢, S.G (mult S 𝔞 (t, T - g)) (mult S 𝔟 (t, T - g)) := by
  simp only [second, Bool.cond_true] at len
  let col (𝔞 : Set ((ℚ × ℚ) × S.R)) := (fun p => (p.1, fun _ : Unit => p.2)) '' 𝔞
  have mem : ∀ p ∈ col 𝔞 ∪ col 𝔟, ∀ ω, p.2 ω ∈ 𝓢.sec p.1 := by rintro _ (⟨p, m, rfl⟩ | ⟨p, m, rfl⟩) _; exacts [a m, b m]
  have same {𝔞} (a : 𝔞 ⊆ 𝓢.all) (T') : ModuleRanks.push true Φ (t, T) (col 𝔞) = ModuleRanks.push true Φ (t, T') (col 𝔞) :=
    Set.image_congr (Set.forall_mem_image.2 fun p m => by simp only [shift p (a m) T'])
  have up (𝔞) : N.span (ModuleRanks.push true Φ (t, T) (col 𝔞)) T = ((N.box Φ).ideal 𝔞 (N.box Φ).top (t, T)).map (.pi fun _ => .id) := by
    simp only [SubquotientModule₂.span, ModuleRanks.push, col, iSup_image, SubquotientModule₂.ideal, Submodule.map_iSup, ← Submodule.map_comp]; rfl
  have down (𝔞 D) : spanOf (fun D : ℚ × ℚ => S.Γ (D.1, D.2)) (col 𝔞) D = (mult S 𝔞 D).map (.pi fun _ => .id) := by
    simp only [spanOf, col, iSup_image, mult, im, Submodule.map_iSup, ← Submodule.map_comp]; rfl
  refine le_trans ?_ ((h.le (Gen := ModuleRanks.push true Φ (t, T) (col 𝔞)) (Rel := ModuleRanks.push true Φ (t, T) (col 𝔟)) T ?_).trans ?_)
  · rw [up, up, G.map_left]
    refine G.anti_right fun ξ m => ?_
    obtain ⟨_, ⟨u, i, rfl⟩, v, j, e⟩ := Submodule.mem_sup.1 m
    exact Submodule.mem_sup.2 ⟨_, j () trivial, u, i, (add_comm ..).trans (congrFun e ())⟩
  · rw [ModuleRanks.push, ModuleRanks.push, ← Set.image_union]
    exact Set.forall_mem_image.2 fun p m ω => by simpa using maps.mem (Graded.mem_sub (p := (_, _)) (mem p m ω) (t, T))
  rw [mul_assoc, Finset.mul_sum _ _ c]
  refine mul_le_mul_right (Finset.sum_le_sum fun g _ => ?_) _
  rw [same a (T - g), same b (T - g), len _ _ _ mem, down, down]; exact mul_le_mul_right (S.G.map_le ..) _

end FormsAsCovers.Blur.ModuleRanks.Fixed
