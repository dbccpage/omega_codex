import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RiemannRoch.SubquotientDimension
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StableDimension.Realisation
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Saturation.Petridis
import Gln.GaussianModel.MaassForms.RichFields.Hall

namespace SteinbergRankThree.Picard.Modules.Count

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Hodge Hodge.Saturation Filter Topology Finset

noncomputable section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι : Type} [Finite ι] {t : ℝ}

section

variable {k : SubField Ω} {S U : Set Site} {P D X B C A J : Ω.Sub Unit} {δ Λ : ℝ} {M : Sys Ω} (r : k.Rich) (u : U.Countable) (d : Disjoint U S) (kP : k P)

include r u d kP

theorem exists_general {X C J : ι → Ω.Sub Unit} (s : S.Countable) (oP : On S P) (kX : ∀ i, k (X i)) (kC : ∀ i, k (C i)) (kJ : ∀ i, k (J i))
    (oX : ∀ i, On U (X i)) (oC : ∀ i, On U (C i)) (oJ : ∀ i, On (U ∪ S) (J i)) (l : ∀ i, C i ≤ X i) (t0 : 0 ≤ t) (t1 : t ≤ 1) (e : 0 < δ) (D) :
    ∃ G, k G ∧ G ≤ P ∧ rk G = exc P D ∧ On Uᶜ G ∧ ∀ i, ∃ B, On U B ∧ C i ≤ B ∧ IsPetridis k S (t * exc P D) (X i) P (J i ⊔ C i ⊓ P) B ∧
      t * exc P D * exc (X i) B ≤ exc (X i ⊓ G) (C i ⊓ P ⊔ J i) + δ := by
  have c (i) : k (J i ⊔ C i ⊓ P) := Class.sup _ (kJ i) (Class.inf _ (kC i) kP)
  obtain ⟨Q, G, _, kG, rG, dQ, h, j⟩ := exists_isHall (ι := fun _ => Unit) r s u kP oP (exc_nonneg P D) (excess_le_rk₂ ..) (half_pos e) fun i => Nullstellensatz.Constants.le_baseConstantPart (c i)
  refine ⟨G, kG, h.le, rG, by have := h.on_sites; sites, fun i => ?_⟩
  specialize oX i; specialize oC i; specialize oJ i
  obtain ⟨B, p, oB, lo⟩ := exists_isPetridis k (mul_nonneg t0 (exc_nonneg P D)) s oP (X i) (J i ⊔ C i ⊓ P)
  refine ⟨B, oB U oX (by sites), lo _ (kC i) (l i) (by sites) le_sup_right, p, ?_⟩
  obtain ⟨-, J', m, n⟩ := j i
  have a := h.near (X := X i) (by sites) m (J i ⊔ C i ⊓ P)
  have b := p.min (hallSub_mem (r := rk G) kP (kX i) (c i)) hallSub_le (hallSub_off (by sites))
  have z := mul_nonneg (mul_nonneg (sub_nonneg.2 t1) (exc_nonneg P D)) (sub_nonneg.2 (rk_mono (hallSub_le (S := S) (N := P) (r := rk G) (X := X i) (J := J i ⊔ C i ⊓ P))))
  simp only [hallRank, pow_unit, rG] at a b z
  rw [excess_eq_rank_sub_rank_inf₂ (X i), inf_eq_right.2 p.le, sup_comm]
  linarith [mul_le_of_le_one_right e.le (rk_le_one (X i)), exc_nonneg (B ⊓ P) (J i ⊔ C i ⊓ P)]

theorem rawWith_le (p : IsPetridis k S (t * exc P D) X P (J ⊔ C ⊓ P) B) (oC : On U C) (oB : On U B) (oA : On U A) (oD : On S D) (oJ : On (U ∪ S) J) (kC : k C)
    (kJ : k J) (lJ : J ≤ P) (m : M.Over k ⊤) (t0 : 0 ≤ t) (l : 0 ≤ Λ) (z : 0 < exc P D) (j : ℕ) : rawWith k (t ^ j * Λ) B A (M * sys P D ^ j) ≤
      rawWith k (t ^ j * Λ) C A (M * sys P D ^ j) + t ^ j * (rawWith k Λ B A M + j * Λ * (exc J (A ⊔ D) / exc P D)) := by
  have o (j : ℕ) := m.mul ((Sys.over_sys.2 ⟨kP, trivial, z⟩).pow j)
  have l' : 0 ≤ t ^ j * Λ := by positivity
  have pos {Λ} (l : 0 ≤ Λ) (N M) : 0 ≤ rawWith k Λ N A M := rawWith_unit N A M ▸ div_nonneg (unnormalisedHull_nonneg l) M.rank_nonneg
  obtain b | b := (exc_nonneg B A).eq_or_lt'
  · refine le_trans ?_ (add_nonneg (pos l' ..) (by have := pos l B M; have := exc_nonneg J (A ⊔ D); positivity))
    obtain ⟨N, E, oN, oE, e⟩ := Dims.exists_beside (M * sys P D ^ j) u
    rw [← e, rawWith_eq oB oA oN oE, pow_unit, pow_unit]
    exact div_nonpos_of_nonpos_of_nonneg ((unnormalisedHull_le_mul (Class.inf _ p.mem (Sys.over_sys.1 (e ▸ o j)).1) l').trans (by simp [excess_inf_sup_of_on_compl₂ oB oA oN oE, b]))
      (exc_nonneg ..)
  have g : Gap k U C B A (M * sys P D ^ j) (t ^ j * Λ) (t ^ j * (rawWith k Λ B A M + j * Λ * (exc J (A ⊔ D) / exc P D)) / exc B A) := by
    clear l'
    induction j with
    | zero => simpa [rawWith_unit, Sys.hull, Sys.raw, div_div, mul_comm M.rank] using gap_hull (C := C) oB oA u (Sys.over_sys.2 ⟨p.mem, trivial, b⟩) m l
    | succ j ih =>
      convert ih.step oC oB oA r p u d oD oJ kC kP kJ lJ (o j) t0 (by positivity) (div_mul_cancel₀ _ (mul_pos b z).ne').ge using 1
      exacts [by rw [pow_succ, mul_assoc], by ring, by push_cast; ring]
  obtain ⟨N, E, K, oN, oE, e, kK, -, g⟩ := g
  rw [← mul_assoc _ (exc B A), div_mul_cancel₀ _ b.ne'] at g
  have n := (Sys.over_sys.1 (e ▸ o j)).2.2
  rw [← e, rawWith_eq oB oA oN oE, rawWith_eq oC oA oN oE, pow_unit, pow_unit, div_add' _ _ _ n.ne']
  refine div_le_div_of_nonneg_right ?_ n.le
  linarith [rawHull_le_add_excess (k := k) l' (B ⊓ N) (C ⊓ N ⊔ K) (A ⊔ E), unnormalisedHull_sup_le (k := k) l' (C ⊓ N) K (A ⊔ E), unnormalisedHull_le_mul (A := A ⊔ E) kK l']

end

variable {V : Variety Ω} {𝓕 : Family V} {Q C E : ℕ → Pair Ω} {L L' M : ℕ → Sys Ω} {x : ℕ → Four Ω} {U : ℕ → Set Site} {g : Copy V} {κ ω : ℕ → ℝ}

theorem hullOf_le {N A : ℕ → Ω.Sub Unit} {Λ} (t : 𝓕.Tempered κ N A) (m : 𝓕.Mild M) (l : 0 ≤ Λ) : 𝓕.hullOf κ N A M Λ ≤ 𝓕.dimOf κ N A M := by
  obtain ⟨X, x⟩ := t.exists_packed
  rw [t.hullOf_packed m.over l x, t.dimOf_packed m.over x]
  obtain z | z := t.shareOf_nonneg.eq_or_lt'
  · simp [z]
  exact have y := m.out (t.modest_packed x z); mul_le_mul_of_nonneg_left (y.finiteDim.hull_le y.over.sourced l) z.le

theorem dimOf_le {X B C A J : ℕ → Ω.Sub Unit} (b : 𝓕.Tempered κ B A) (c : 𝓕.Tempered κ C A) (u : ∀ n, (U n).Countable) (o : g.Off U)
    (p : ∀ n, IsPetridis V.const (g.sites n) (t * g.rank n) (X n) (g.source n) (J n ⊔ C n ⊓ g.source n) (B n)) (oC : ∀ n, On (U n) (C n))
    (oB : ∀ n, On (U n) (B n)) (oA : ∀ n, On (U n) (A n)) (oJ : ∀ n, On (U n ∪ g.sites n) (J n)) (kJ : ∀ n, V.const (J n)) (lJ : J ≤ g.source)
    (z : 𝓕.Little (κ * g.rank) fun n => exc (J n) (A n ⊔ g.kernel n)) (l : 𝓕.Mild g.sys) (m : 𝓕.Mild M) (t0 : 0 < t) (j : ℕ) :
    𝓕.dimOf κ B A (M * g.sys ^ j) ≤ 𝓕.dimOf κ C A (M * g.sys ^ j) + t ^ j * 𝓕.dimOf κ B A M := by
  have y := m.mul (l.pow j)
  refine le_of_tendsto_of_tendsto' (b.tendsto_hullOf y) ((c.tendsto_hullOf y).add_const _) fun Λ => ?_
  have w : 0 ≤ Λ / t ^ j := by positivity
  have k (n) := mul_pos (b.pos n) (o.pos n)
  have s : Tendsto (fun n => exc (J n) (A n ⊔ g.kernel n) / (κ n * g.rank n)) 𝓕.𝒰 (𝓝 0) :=
    Family.Little.tendsto (.of_forall k) (z.mono (by simp)) (z.mono (by simp))
  grw [← hullOf_le b m w]
  refine (le_of_tendsto_of_tendsto (b.tendsto_termOf y.over Λ.cast_nonneg) ((c.tendsto_termOf y.over Λ.cast_nonneg).add
    (((b.tendsto_termOf m.over w).add ((s.comp 𝓕.tendsto_fst_ultrafilter).const_mul (j * (Λ / t ^ j)))).const_mul (t ^ j))) ?_).trans (by simp)
  filter_upwards [𝓕.eventually_over_and_pos, 𝓕.tendsto_fst_ultrafilter.eventually m.over] with ⟨n, q⟩ ⟨h, a⟩ m
  have := 𝓕.unit_pos n; have := b.pos n; have := o.pos n
  have e := rawWith_le V.polarised_const_rich (u n) (o.2 n) (g.const n) (p n) (oC n) (oB n) (oA n) (g.on_kernel n) (oJ n) (c.source n) (kJ n) (lJ n) (h.mul m).top t0.le
    (Λ := q.2 * 𝓕.unit n ^ 2 * (Λ / t ^ j)) (by positivity) (o.pos n) j
  rw [mul_left_comm, mul_div_cancel₀ _ (by positivity), mul_assoc q.1] at e
  refine (div_le_div_of_nonneg_right e (by positivity)).trans_eq ?_
  simp only [Family.termOf, Function.comp, Pi.mul_apply, Pi.pow_apply, Copy.sys, Copy.rank] at *
  field_simp

omit [Complete Ω] in
theorem exists_copy (o : ∀ n, (L n).Over V.const V.field) (u : ∀ n, (U n).Countable) : ∃ g : Copy V, g.Off U ∧ g.sys = L := by
  choose N A T t d a b e using fun n => (L n).exists_off (u n)
  simp only [← e, Sys.over_sys] at o
  exact ⟨⟨N, A, T, t, fun n => (o n).1, fun n => (o n).2.1, a, b⟩, ⟨fun n => (o n).2.2, d⟩, funext e⟩

omit [Complete Ω] in
theorem IsMildOverVariety.over_whole (q : IsMildOverVariety 𝓕 Q) (n) : (whole Q n).Over V.const V.field := by
  obtain ⟨x, -, rfl⟩ := exists_pairs Q fun _ => Set.countable_empty
  exact have o := q.over n rfl; Sys.over_sys.2 ⟨o.1, o.2, o.5⟩

omit [Complete Ω] in
variable (𝓕) in
theorem frequently_bases : ∃ᶠ p in 𝓕.bases, ∀ n, (p n).1.Over V.const V.field ∧ 0 < (p n).2 := fun h => by
  obtain ⟨k, h, z⟩ := ((eventually_bind.1 h).and 𝓕.slow_width_pos).exists
  obtain ⟨S, s, h⟩ := Family.eventually_pads.1 h
  have _ (n) := V.pads_neBot (z n)
  have o (n) := 𝓕.pad_over (div_pos (z n) (𝓕.unit_pos n)) n
  simp only [div_mul_cancel₀ _ (𝓕.unit_pos _).ne'] at o
  choose p a b using fun n => ((o n).and (s n)).exists
  exact h p (.of_forall b) a

variable (𝓕) in
structure Based (x : ℕ → Four Ω) (U : ℕ → Set Site) (g : Copy V) (κ ω : ℕ → ℝ) : Prop where
  on (n) : (x n).SubquotientOn (U n)
  filled : 𝓕.Filled κ ω (fun n => (x n).upper) fun n => (x n).kernel
  out : ∃ J : ℕ → _, (∀ n, J n ≤ (x n).upper ⊓ g.source n) ∧ (∀ n, On (U n ∪ g.sites n) (J n)) ∧
    𝓕.IsTightRealisation (κ * g.rank) ω (fun n => (x n).upper ⊓ g.source n) (fun n => (x n).kernel ⊔ g.kernel n) J ∧
      𝓕.Tight (κ * g.rank) ω (fun n => (x n).lower ⊓ g.source n) (fun n => (x n).kernel ⊔ g.kernel n) J

variable (𝓕) in
def Beats (t : ℝ) (L L' : ℕ → Sys Ω) (E Q : ℕ → Pair Ω) : Prop := ∀ ⦃W F⦄, 𝓕.Equivalent W (L * L') → IsCut 𝓕 W F → ∀ n,
  loss 𝓕 L E Q ≤ (1 - t) * 𝓕.dim (whole Q) + t ^ n * 𝓕.dim (whole Q * L' ^ n) + ∑ j ∈ range n, loss 𝓕 W F (Q * twist ((L * L') ^ j))

variable [V.HasWidths]

theorem IsMildOverVariety.part_le (q : IsMildOverVariety 𝓕 (pairs x)) {N} (i : Inside V N fun n => (x n).source) (m : 𝓕.Mild M) : part 𝓕 x N M ≤ 𝓕.dim (whole (pairs x) * M) := by
  have t := q.tempered (fun n => (q.over n rfl).source) fun _ => le_rfl
  refine (t.dimOf_mono m i.const i.le).trans_eq ?_
  simp only [t.dimOf_eq m.over, div_self (q.over _ rfl).pos.ne', Family.lim, tendsto_const_nhds.limUnder_eq, one_mul]; rfl

theorem IsMildOverVariety.mass_nonneg (q : IsMildOverVariety 𝓕 Q) : 0 ≤ mass 𝓕 Q := by
  obtain ⟨x, -, rfl⟩ := exists_pairs Q fun _ => Set.countable_empty
  exact q.mass_eq ▸ sub_nonneg.2 (q.upper.dimOf_mono .one q.lower.source fun _ => inf_le_left)

theorem IsMildOverVariety.mass_le (q : IsMildOverVariety 𝓕 Q) : mass 𝓕 Q ≤ 𝓕.dim (whole Q) := by
  obtain ⟨x, -, rfl⟩ := exists_pairs Q fun _ => Set.countable_empty
  simpa only [q.mass_eq, mul_one] using (sub_le_self _ (q.lower.dimOf_nonneg .one)).trans (q.part_le ⟨q.upper.source, fun _ => inf_le_left⟩ .one)

theorem IsMildOverVariety.eventually_based (q : IsMildOverVariety 𝓕 (pairs x)) (u : ∀ n, (U n).Countable) (a : ∀ n, (x n).SubquotientOn (U n)) (o : g.Off U) (m : 𝓕.Mild g.sys) :
    ∀ᶠ p in 𝓕.bases, ∀ f : Copy V, f.Off (fun n => U n ∪ g.sites n) → (∀ n, f.sys n = (p n).1 ∧ 0 < (p n).2) → letI y := x * cut f ⊥
      Based 𝓕 y (fun n => U n ∪ f.sites n) g (fun n => exc (y n).source (y n).kernel) fun n => (p n).2 * 𝓕.unit n ^ 2 := by
  let X : Sheaf V := ⟨⟨_, _, U, u, q.upper.source, q.upper.kernel, fun n => (a n).upper, fun n => (a n).2⟩, _, _, fun _ => le_rfl, q.upper.source,
    fun n => (q.over n rfl).bot, fun n => (a n).upper, fun n => (a n).bot⟩
  have t := Family.Tempered.mul (f := X.toCopy) q.upper o m
  filter_upwards [X.eventually_realised q.upper, (X.mul g).eventually_realised t, 𝓕.bases_isBase] with p h k b f off e
  have d : f.Off U := ⟨off.pos, fun n => (off.2 n).mono_left Set.subset_union_left⟩
  have s := Eventually.of_forall (f := 𝓕.𝒰.1) fun n => (e n).1
  have w (n) := mul_pos (e n).2 (pow_pos (𝓕.unit_pos n) 2)
  obtain ⟨Λ, r⟩ := ((k f off s).1.slow_relations (t.mul off ((funext fun n => (e n).1 : f.sys = _) ▸ b.null.mild)) w).exists
  replace r := (k f off s).2 _ r
  rw [show (X.mul g).mul f = (X.mul f).mul g by ext : 2 <;> simp [Sheaf.mul, Copy.mul, inf_right_comm, sup_right_comm, Set.union_right_comm], mul_right_comm] at r
  have up (n) : ((x * cut f ⊥) n).upper = (x n).upper ⊓ f.source n := Four.upper_mul.trans (by simp [Four.upper])
  have z (n) : 0 ≤ (p n).2 * 𝓕.unit n ^ 2 * Λ n := mul_nonneg (w n).le (Nat.cast_nonneg _)
  rw [show (fun n => exc ((x * cut f ⊥) n).source ((x * cut f ⊥) n).kernel) = (fun n => exc (x n).source (x n).kernel) * f.rank from
    funext fun n => excess_inf_sup_of_on_compl₂ (a n).1 (a n).2 (On.compl (f.on_source n) (d.2 n)) (On.compl (f.on_kernel n) (d.2 n))]
  let Y := (X.mul f).mul g
  refine ⟨fun n => ?_, by simp only [up]; exact (h f d s).1, ?_⟩
  · have ⟨_, _, _, _⟩ := a n; have := f.on_source n; have := f.on_kernel n
    constructor <;> simp only [Pi.mul_apply, Four.mul_source, Four.mul_kernel, Four.mul_top, Four.mul_bot, cut, Pi.bot_apply] <;> sites
  simp only [Four.lower, up, inf_right_comm _ ((x * cut f ⊥) _).bot]
  simp only [Pi.mul_apply, Four.mul_bot, cut_bot, Pi.bot_apply, sup_bot_eq]
  exact ⟨_, fun n => (isMinimiser (Y.const n) (z n) _).le, fun n => on_minimiser (z n) (Y.on_source n) (Y.on_kernel n),
    r.relations.realm r.filled r.tempered r.pos, r.bot⟩

theorem IsQuot.beats (h : IsQuot V Q C) (q : IsMildOverVariety 𝓕 Q) (l : IsMildOverVariety 𝓕 (twist (L * L'))) (t1 : t ≤ 1) (a : t * mass 𝓕 C ≤ mass 𝓕 (Q * twist L) - mass 𝓕 (Q * E))
    (b : ∀ n, mass 𝓕 (Q * twist ((L * L') ^ n)) - mass 𝓕 (C * twist ((L * L') ^ n)) ≤ t ^ n * 𝓕.dim (whole Q * L' ^ n)) : Beats 𝓕 t L L' E Q := by
  intro W F e f n
  suffices mass 𝓕 Q - mass 𝓕 C ≤ mass 𝓕 (Q * twist ((L * L') ^ n)) - mass 𝓕 (C * twist ((L * L') ^ n)) + ∑ j ∈ range n, loss 𝓕 W F (Q * twist ((L * L') ^ j)) by
    rw [loss]; nlinarith [b n, h.mass_le q, q.mass_le]
  induction n with
  | zero => simp
  | succ n ih =>
    have r : IsMildOverVariety 𝓕 (Q * twist ((L * L') ^ n)) := n.rec (by simpa) fun _ r => by simpa only [pow_succ, map_mul, mul_assoc] using r.mul l
    have k := h.mul (twist ((L * L') ^ n))
    have z := f.nonneg (k.isMildOverVariety_of_isQuot r)
    rw [sum_range_succ, pow_succ, map_mul, ← mul_assoc, ← mul_assoc, ← r.mass_congr e, ← (k.isMildOverVariety_of_isQuot r).mass_congr e]
    rw [loss] at z ⊢
    linarith [(k.mul F).mass_le (r.mul f.fair)]

theorem exists_beats_of_based {x : ι → ℕ → Four Ω} (q : ∀ i, IsMildOverVariety 𝓕 (pairs (x i))) (b : ∀ i, Based 𝓕 (x i) U g (fun n => exc (x i n).source (x i n).kernel) ω)
    (u : ∀ n, (U n).Countable) (o : g.Off U) (w : ∀ n, 0 < ω n) (l : IsMildOverVariety 𝓕 (twist g.sys)) (l' : IsMildOverVariety 𝓕 (twist L')) (t0 : 0 < t) (t1 : t ≤ 1) :
    ∃ E, IsCut 𝓕 g.sys E ∧ ∀ i, Beats 𝓕 t g.sys L' E (pairs (x i)) := by
  choose J lJ oJ realm tight using fun i => (b i).out
  have m : 𝓕.Mild g.sys := l.mild
  have m' : 𝓕.Mild L' := whole_twist (X := L') ▸ l'.mild
  have z (i n) := mul_pos (w n) (mul_pos ((q i).over n rfl).pos (o.pos n))
  choose δ δ0 small using fun n => (eventually_all.2 fun i => eventually_lt_nhds (div_pos (z i n) (𝓕.unit_pos n))).exists_gt
  choose G kG lG rG oG B oB lB p le using fun n => exists_general V.polarised_const_rich (u n) (o.2 n) (g.const n) (g.countable n) (g.on_source n) (fun i => (q i).upper.source n)
    (fun i => (q i).lower.source n) (fun i => (realm i).constant n) (fun i => ((b i).on n).upper) (fun i => ((b i).on n).lower) (oJ · n) (fun _ => inf_le_left) t0.le t1
    (δ0 n) (g.kernel n)
  have e : IsMildOverVariety 𝓕 (pairs (cut g G)) := ⟨fun n _ => Four.Over.congr ⟨g.const n, g.field n, Class.top _, kG n, o.pos n⟩, m⟩
  refine ⟨pairs (cut g G), ?_, fun i => ?_⟩
  · choose T c a using fun n => (cut g G n).exists_on
    have k (n) : (sys (G n) ⊥).Over V.const V.const := Sys.over_sys.2 ⟨kG n, Class.bot _, by simpa [rG] using o.pos n⟩
    refine isCut_of_image (f := fun _ => 1) e ⟨G, fun _ => ⊥, T, c, kG, fun _ => Class.bot _, fun n => (a n).bot, fun _ => Class.bot _⟩ a (fun ε h => ?_)
      (by simp [Copy.rank, rG]) (fun _ => rfl) (by simp) ⟨fun _ => .one, by simpa, by simp⟩ fun _ => Class.HasMap.one
    filter_upwards [𝓕.covers_mul_const .one (.of_forall k) ε h] with n c
    exact ⟨(k n).mono le_rfl V.le, 1, V.width_mono V.width_one (mul_pos h (𝓕.unit_pos n)).le, by simpa using c⟩
  have h : IsQuot V (pairs (x i)) (pairs fun n => { x i n with bot := (x i n).bot ⊔ B n i }) := fun n => ⟨_, _, (p n i).mem, rfl, rfl⟩
  have lo (n) : Four.lower { x i n with bot := (x i n).bot ⊔ B n i } = B n i := (inf_sup_assoc_of_le _ (p n i).le).symm.trans (sup_eq_right.2 (lB n i))
  have s : Inside V (B · i) fun n => (x i n).upper := ⟨fun n => (p n i).mem, fun n => (p n i).le⟩
  refine h.beats (q i) (map_mul twist _ L' ▸ l.mul l') t1 ?_ fun j => ?_
  · rw [(q i).mass_sub e (b i).on o oG lG, (h.isMildOverVariety_of_isQuot (q i)).mass_eq, ← sub_nonpos]
    simp only [lo]
    refine Family.Little.nonpos (𝓕 := 𝓕) (.of_forall (z i)) fun ε e => ?_
    filter_upwards [(b i).filled.little_dim_sub_excess (q i).upper (.of_forall w) s (ε / 3) (by positivity), 𝓕.large.eventually_ge_atTop (3 / ε),
      (realm i).excess_sup_le₄ ⟨fun n => Class.inf _ ((q i).upper.source n) (kG n), fun n => inf_le_inf_left _ (lG n)⟩
        ⟨fun n => Class.inf _ ((q i).lower.source n) (g.const n), fun n => inf_le_inf_right _ inf_le_left⟩ (tight i) (ε / 3) (by positivity)] with n a c d
    replace a := mul_le_mul_of_nonneg_left a (mul_pos t0 (o.pos n)).le
    replace c := (small n i).le.trans (div_le_div_of_nonneg_left (z i n).le (by positivity) c)
    simp only [Pi.mul_apply, Pi.sup_def, part, Four.upper, Copy.rank, div_div_eq_mul_div] at a c d ⊢
    linarith [le n i, mul_le_of_le_one_left (mul_pos e (z i n)).le t1]
  · have y := (m'.pow j).mul (m.pow j)
    rw [mul_comm g.sys, mul_pow, (q i).mass_twist y.over, (h.isMildOverVariety_of_isQuot (q i)).mass_twist y.over]
    grw [← (q i).part_le ⟨s.const, fun n => (s.le n).trans inf_le_left⟩ (m'.pow j)]
    simp only [lo, part, Four.upper]
    linarith [dimOf_le ((q i).upper.mono s.const s.le) (q i).lower u o (p · i) (fun n => ((b i).on n).lower) (oB · i) (fun n => ((b i).on n).kernel) (oJ i)
      (realm i).constant (fun n => (lJ i n).trans inf_le_right) ((realm i).small.mono fun n => by rw [inf_eq_right.2 (lJ i n)]) m (m'.pow j) t0 j]

theorem exists_beats {Q : ι → ℕ → Pair Ω} (q : ∀ i, IsMildOverVariety 𝓕 (Q i)) (l : IsMildOverVariety 𝓕 (twist L)) (l' : IsMildOverVariety 𝓕 (twist L')) (t0 : 0 < t) (t1 : t ≤ 1) :
    ∃ E, IsCut 𝓕 L E ∧ ∀ i, Beats 𝓕 t L L' E (Q i) := by
  choose x _ e using fun i => exists_pairs (Q i) fun _ => Set.countable_empty
  obtain rfl := funext e
  choose T c a using fun n i => (x i n).exists_on
  have u (n) := Set.countable_iUnion (c n)
  replace a (i n) := (a n i).mono (Set.subset_iUnion (T n) i)
  obtain ⟨g, o, rfl⟩ := exists_copy (whole_twist (X := L) ▸ l.over_whole) u
  obtain ⟨p, z, b, h⟩ := ((frequently_bases 𝓕).and_eventually (𝓕.bases_isBase.and (eventually_all.2 fun i => (q i).eventually_based u (a i) o l.mild))).exists
  obtain ⟨f, off, e⟩ := exists_copy (fun n => (z n).1) fun n => (u n).union (g.countable n)
  have null := e ▸ b.null
  have m (i) : pairs (x i) * twist f.sys = pairs (x i * cut f ⊥) := funext fun n =>
    have d := (off.2 n).mono_left Set.subset_union_left
    Pair.pair_mul (y := cut f ⊥ n) (a i n) ⟨On.compl (f.on_source n) d, On.compl (f.on_kernel n) d, Class.top _, Class.bot _⟩
  obtain ⟨E, s, k⟩ := exists_beats_of_based (fun i => m i ▸ (q i).mul (fair_twist_of_mild (fun n => e ▸ (z n).1) null.mild))
    (fun i => h i f off fun n => ⟨congrFun e n, (z n).2⟩) (fun n => (u n).union (f.countable n))
    ⟨o.pos, fun n => (o.2 n).union_left ((off.2 n).mono_left Set.subset_union_right).symm⟩ (fun n => mul_pos (z n).2 (pow_pos (𝓕.unit_pos n) 2)) l l' t0 t1
  have r {Q X E} (q : IsMildOverVariety 𝓕 Q) (s : IsCut 𝓕 X E) : loss 𝓕 X E (Q * twist f.sys) = loss 𝓕 X E Q := by
    have x := s.whole_eq ▸ fair_twist_of_mild s.fair.over_whole s.fair.mild
    simp only [loss, mul_right_comm Q (twist f.sys), IsMildOverVariety.mass_congr _ null.equivalent, q, q.mul s.fair, q.mul x, _root_.map_one, mul_one]
  have d {X} (x : 𝓕.Over X) : 𝓕.dim (X * f.sys) = 𝓕.dim X := iSup_congr fun Λ => null.hull_mul x Λ.cast_nonneg
  refine ⟨E, s, fun i W F w c n => ?_⟩
  have y (j : ℕ) : IsMildOverVariety 𝓕 (pairs (x i) * twist ((g.sys * L') ^ j)) :=
    j.rec (by simpa using q i) fun _ r => by simpa only [pow_succ, map_mul, mul_assoc] using (r.mul l).mul l'
  simpa only [← m, r (q i) s, mul_right_comm _ (twist f.sys), r (y _) c, map_mul whole, whole_twist, mul_right_comm _ f.sys, d (q i).mild.over,
    d ((q i).mild.mul ((whole_twist (X := L') ▸ l'.mild).pow n)).over] using k i w c n

end

end SteinbergRankThree.Picard.Modules.Count
