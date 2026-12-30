import Gln.GaussianModel.SteinbergRankThree.Line.Sites.Ideles

noncomputable section
namespace SteinbergRankThree.Line
open GaussianFoundations.Ideles Filter Topology
variable {K : Type} [Field K] [NumberField K] {v : Place K} {r R j : ℤ} {a b c : K}

variable (v) in
theorem exists_small_site : ∃ ρ : ℕ → ℝ, Summable ρ ∧ ∀ (j : ℕ) a, ∃ b, a - b ∈ disc v j ∧ Away.adele (addr v b) ∈ cube K (ρ j) := by
  obtain ⟨A, l, red⟩ := exists_reduced K
  obtain ⟨B, -, dom⟩ := exists_domain_subset K
  have n := Module.finrank_pos (R := ℚ) (M := K)
  obtain ⟨θ, p, e⟩ : ∃ θ ≥ 0, θ ^ Module.finrank ℚ K = (pnorm v : ℝ)⁻¹ := ⟨_, by positivity, Real.rpow_inv_natCast_pow (by positivity) n.ne'⟩
  have s : θ < 1 := (pow_lt_one_iff_of_nonneg p n.ne').1 (e ▸ inv_lt_one_of_one_lt₀ (one_lt_pnorm' v))
  refine ⟨fun j => A * θ ^ j * B, ((summable_geometric_of_lt_one p s).mul_left A).mul_right B, fun j a => ?_⟩
  obtain ⟨γ, m⟩ := red (primeIdele v ^ j) (A * θ ^ j) (by positivity) (by
    rw [mul_pow, pow_right_comm, e, map_pow, inorm_primeIdele]; gcongr; exact le_self_pow₀ l n.ne')
  have m : site (idele (v := v) 1 * primeIdele v ^ (j : ℤ)) (Away.adele (v := v) 0) γ ∈ cube K (A * θ ^ j) := by simpa [site] using m
  obtain ⟨d, i⟩ := (site_mem_integral ..).1 m.2
  have m := m.1
  rw [arch_site] at m; rw [zero_add, one_smul] at m i
  obtain ⟨c, u, k⟩ := (existsUnique_square (addr v (a / γ))).exists
  refine ⟨γ * (a / γ + c), by simpa [mul_add, mul_div_cancel₀] using disc_mul d u, ?_⟩
  rw [map_mul, map_mul, map_add (addr v), ← small_one]; exact mul_mem_small (small_one.ge ⟨m, i⟩) (dom k)

variable (v) in
structure AreCentres (r R : ℤ) (S : Finset K) : Prop where
  zero : 0 ∈ S
  mem : ∀ c ∈ S, c ∈ disc v R
  unique : ∀ b ∈ S, ∀ c ∈ S, b - c ∈ disc v r → b = c
  near : ∀ a ∈ disc v R, ∃ c ∈ S, a - c ∈ disc v r
  card : S.card = pnorm v ^ (R - r).toNat

section
open scoped Classical Pointwise

theorem AreCentres.add {S T} (s : AreCentres v r j S) (t : AreCentres v j R T) (l : r ≤ j) (u : j ≤ R) : AreCentres v r R (S + T) := by
  have k {a b c d} (x : a ∈ S) (y : b ∈ T) (z : c ∈ S) (w : d ∈ T) (h : a + b - (c + d) ∈ disc v r) : a = c ∧ b = d := by
    obtain rfl := t.unique b y d w (by convert sub_mem (disc_mono l h) (sub_mem (s.mem a x) (s.mem c z)) using 1; ring)
    exact ⟨s.unique a x c z (by simpa using h), rfl⟩
  refine ⟨add_zero (0 : K) ▸ Finset.add_mem_add s.zero t.zero, Finset.forall_mem_image₂.2 fun a x b y => add_mem (disc_mono u (s.mem a x)) (t.mem b y),
    Finset.forall_mem_image₂.2 fun a x b y => Finset.forall_mem_image₂.2 fun c z d w h => by simp [k x y z w h], fun a m => ?_, ?_⟩
  · obtain ⟨b, y, m⟩ := t.near a m
    obtain ⟨c, x, m⟩ := s.near _ m
    exact ⟨_, Finset.add_mem_add x y, by rwa [sub_add_eq_sub_sub_swap]⟩
  · rw [Finset.card_add_iff.2 fun a x b y e => Prod.ext_iff.2 (k x.1 x.2 y.1 y.2 ((sub_eq_zero.2 e).symm ▸ zero_mem _)), s.card, t.card, ← pow_add]
    congr 1; omega

theorem AreCentres.of_residues {d : _ ⧸ v.asIdeal → K} (z : d 0 = 0) (h : ∀ q, (uniformiser v : K) ^ (-(j + 1)) * (q.out : K) - d q ∈ disc v j) :
    AreCentres v j (j + 1) (Set.finite_range d).toFinset := by
  set π := (uniformiser v : K) ^ (-(j + 1))
  have i {a} : π * a ∈ disc v (j + 1) ↔ a ∈ disc v 0 := by rw [zpow_smul_mem_disc, add_neg_cancel]
  have s {a} : π * a ∈ disc v j ↔ ‖algebraMap K (v.adicCompletion K) a‖ < 1 := by
    rw [zpow_smul_mem_disc, mem_disc_iff_norm, norm_lt_one_iff]; simp
  have e (n : NumberField.RingOfIntegers K) (q) : π * n - d q ∈ disc v j ↔ Ideal.Quotient.mk _ n = q := by
    rw [← sub_add_sub_cancel _ (π * (q.out : K)), add_mem_cancel_right (h q), ← mul_sub, s]
    exact (norm_int_lt_iff v (n - q.out)).trans (by rw [← Ideal.Quotient.eq, Ideal.Quotient.mk_out])
  have u (p q) (m : d p - d q ∈ disc v j) : p = q := (Ideal.Quotient.mk_out p).symm.trans ((e _ _).1 (by simpa using add_mem (h p) m))
  refine ⟨by simpa using ⟨0, z⟩, ?_, ?_, fun a m => ?_, ?_⟩
  · simpa using fun q => sub_mem (i.2 (intCast_mem_disc q.out)) (disc_mono (Int.le_add_one le_rfl) (h q))
  · simpa using fun p q m => congrArg d (u p q m)
  · obtain ⟨a, rfl⟩ := mul_left_surjective₀ (a := π) (zpow_ne_zero _ ((v.valuation K).ne_zero_iff.1 (by rw [valuation_uniformiser]; simp))) a
    obtain ⟨n, l⟩ := exists_int_near v (mem_disc_iff_norm.1 (i.1 m)) one_pos
    exact ⟨d n, by simp, by simpa [mul_sub] using add_mem (s.2 (by rwa [map_sub] : ‖algebraMap K (v.adicCompletion K) (a - n)‖ < 1)) ((e n _).2 rfl)⟩
  · rw [← Set.ncard_eq_toFinset_card _ (Set.finite_range d), Set.ncard_range_of_injective fun p q k => u p q (by simp [k]), add_sub_cancel_left]; exact (pow_one _).symm

variable (v) in
theorem exists_digits : ∃ (S : ℤ → Finset K) (ρ : ℕ → ℝ), Summable ρ ∧ (∀ j, AreCentres v j (j + 1) (S j)) ∧
    ∀ j : ℕ, ∀ c ∈ S j, Away.adele (addr v c) ∈ cube K (ρ j) := by
  obtain ⟨ρ, s, h⟩ := exists_small_site v
  have (j : ℤ) (a) : ∃ b, a - b ∈ disc v j ∧ (a ∈ disc v j → b = 0) ∧ (0 ≤ j → Away.adele (addr v b) ∈ cube K (ρ j.toNat)) := by
    obtain ⟨b, d, m⟩ := h j.toNat a
    by_cases z : a ∈ disc v j; · exact ⟨0, by simp [z, cube, (norm_nonneg _).trans m.1]⟩
    by_cases p : 0 ≤ j
    exacts [⟨b, by simpa [z, p, m] using d⟩, ⟨a, by simp [z, p]⟩]
  choose f d z m using this
  refine ⟨_, ρ, s, fun j => .of_residues (z j _ ?_) fun q => d j _, fun j => by simpa using fun _ => m j _ (by simp)⟩
  rw [zpow_smul_mem_disc, mem_disc_iff_norm, show j + -(j + 1) = -1 by ring, zpow_neg_one, ← norm_lt_one_iff, norm_int_lt_iff,
    ← Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.mk_out]

@[irreducible] def centres (v : Place K) (r R : ℤ) : Finset K := ∑ j ∈ .Ico r R, (exists_digits v).choose j

theorem centres_of_le (h : R ≤ r) : centres v r R = {0} := by rw [centres, Finset.Ico_eq_empty_of_le h]; rfl

theorem centres_add (l : r ≤ j) (u : j ≤ R) : centres v r j + centres v j R = centres v r R := by
  simp only [centres, ← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive r j R), Finset.Ico_union_Ico_eq_Ico l u]

theorem centres_succ (l : r ≤ j) : centres v r (j + 1) = centres v r j + (exists_digits v).choose j := by
  rw [← centres_add l (Int.le_add_one le_rfl)]; simp [centres, Finset.Ico_add_one_right_eq_Icc]

theorem areCentres : AreCentres v r R (centres v r R) := by
  have z {R} (h : R ≤ r) : AreCentres v r R (centres v r R) :=
    centres_of_le (v := v) h ▸ ⟨by simp, by simp, by simp, fun a m => by simpa using disc_mono h m, by simp [show (R - r).toNat = 0 by omega]⟩
  refine (le_total R r).elim z fun l => ?_
  induction R, l using Int.leInduction with
  | base => exact z le_rfl
  | succ j l h => rw [centres_succ l]; exact h.add ((exists_digits v).choose_spec.choose_spec.2.1 j) l (by omega)

theorem add_mem_centres (l : r ≤ j) (u : j ≤ R) (h : a ∈ centres v r j) (k : b ∈ centres v j R) : a + b ∈ centres v r R :=
  centres_add (v := v) l u ▸ Finset.add_mem_add h k

variable (v) in
theorem exists_compact_centres : ∃ S, IsCompact S ∧ ∀ R, ∀ c ∈ centres v 0 R, addr v c ∈ S := by
  obtain ⟨ρ, s, d, h⟩ := (exists_digits v).choose_spec
  have k (n : ℕ) : ∀ c ∈ centres v 0 n, Away.adele (addr v c) ∈ cube K (∑ j ∈ .range n, ρ j) := by
    induction n with
    | zero => simp [centres_of_le, cube]
    | succ n k =>
      rw [Nat.cast_succ, centres_succ (by simp), Finset.sum_range_succ, ← small_one]
      exact Finset.forall_mem_image₂.2 fun a x b y => by rw [map_add, map_add]; exact add_mem_small (small_one.ge (k a x)) (small_one.ge (h n b y))
  refine ⟨_, Away.isClosedEmbedding_adele.isCompact_preimage (isCompact_cube (r := ∑' j, ρ j)), fun R c m =>
    cube_mono (s.sum_le_tsum _ fun j _ => (norm_nonneg _).trans (h j 0 (d j).zero).1) (k R.toNat c ?_)⟩
  obtain l | l := le_total R 0 <;> simpa [l, centres_of_le] using m

end

theorem zero_mem_centres : 0 ∈ centres v r R := areCentres.zero
theorem card_centres : (centres v r R).card = pnorm v ^ (R - r).toNat := areCentres.card

theorem cast_card_centres (h : r ≤ R) : ((centres v r R).card : ℝ) = (pnorm v : ℝ) ^ R / (pnorm v : ℝ) ^ r := by
  rw [card_centres, Nat.cast_pow, ← zpow_natCast, ← zpow_sub₀ (pnorm_pos v).ne']; congr 1; omega

theorem mem_disc_of_centre (h : c ∈ centres v r R) : c ∈ disc v R := areCentres.mem c h
theorem centre_unique (h : b ∈ centres v r R) (k : c ∈ centres v r R) (e : b - c ∈ disc v r) : b = c := areCentres.unique b h c k e
theorem exists_centre (r) (h : a ∈ disc v R) : ∃ c ∈ centres v r R, a - c ∈ disc v r := areCentres.near a h

open Classical in
theorem card_filter_centres (l : r ≤ j) (u : j ≤ R) (m : c ∈ disc v R) : {a ∈ centres v r R | a - c ∈ disc v j}.card = (centres v r j).card := by
  obtain ⟨b, m, d⟩ := exists_centre j m
  refine (Finset.card_bij (fun a _ => a + b) (fun a k => ?_) (by simp) fun a k => ?_).symm
  · exact Finset.mem_filter.2 ⟨add_mem_centres l u k m, sub_sub_eq_add_sub a c b ▸ sub_mem (mem_disc_of_centre k) d⟩
  · rw [Finset.mem_filter] at k
    obtain ⟨e, x, y⟩ := exists_centre r (add_mem k.2 d)
    exact ⟨e, x, (centre_unique k.1 (add_mem_centres l u x m) (by convert y using 1; ring)).symm⟩

open Classical in
theorem sum_filter_centres {M : Type*} [AddCommMonoid M] (r) {n : K →₀ M} (h : ∀ a, n a ≠ 0 → a ∈ disc v R) :
    ∑ c ∈ centres v r R, n.filter (· - c ∈ disc v r) = n := by
  ext a; simp only [Finsupp.finsetSum_apply, Finsupp.filter_apply]
  by_cases z : n a = 0; · simp [z]
  obtain ⟨c, m, e⟩ := exists_centre r (h a z)
  rw [Finset.sum_eq_single_of_mem c m fun b k ne => ite_eq_right fun d => ne (centre_unique k m (by simpa using sub_mem e d)), ite_eq_left e]

variable {S : Set (Away v)}

theorem finite_sites (h : IsCompact S) (r u) : {a | a ∈ disc v r ∧ u + addr v a ∈ S}.Finite :=
  (GaussianFoundations.Ideles.finite_sites (isCompact_lift h) (idele 1 * primeIdele v ^ r) (Away.adele u)).subset fun a m =>
    ⟨by rw [proj_site, one_smul]; exact m.2, (norm_site_le 1 u r a).2 m.1⟩

theorem eventually_site_eq_zero (h : IsCompact S) : ∀ᶠ r in atBot, ∀ a ∈ disc v r, addr v a ∈ S → a = 0 := by
  have (a : K) : ∀ᶠ r in atBot, a ∈ disc v r → a = 0 := by
    obtain rfl | z := eq_or_ne a 0; · simp
    obtain ⟨j, e⟩ := exists_valuation v z
    exact (eventually_lt_atBot j).mono fun r l m => absurd ((mem_disc_of_valuation e).1 m) l.not_ge
  filter_upwards [(finite_sites h 0 0).eventually_all.2 fun a _ => this a, eventually_le_atBot 0] with r k l a d m
  exact k a ⟨disc_mono l d, by rwa [zero_add]⟩ d

theorem eventually_separated (h : IsCompact S) : ∀ᶠ r in atBot, ∀ u a b, u + addr v a ∈ S → u + addr v b ∈ S → a - b ∈ disc v r → a = b :=
  (eventually_site_eq_zero ((h.prod h).image continuous_sub)).mono fun _ h u a b x y d =>
    sub_eq_zero.1 (h _ d ⟨(_, _), ⟨x, y⟩, by simp only [add_sub_add_left_eq_sub, map_sub]⟩)

theorem exists_card_sites_le (h : IsCompact S) : ∃ C : ℕ, ∀ (r : ℤ) u c (s : Finset K),
    (∀ a ∈ s, a - c ∈ disc v r ∧ u + addr v a ∈ S) → s.card ≤ C * pnorm v ^ r.toNat := by
  obtain ⟨j, h⟩ := (eventually_separated h).exists
  refine ⟨pnorm v ^ (-j).toNat, fun r u c s m => le_trans (b := (centres v j r).card) ?_ ?_⟩
  · exact Finset.card_le_card_of_forall_subsingleton (fun a b => a - c - b ∈ disc v j) (fun a k => exists_centre j (m a k).1)
      fun b _ a x a' y => h u _ _ (m a x.1).2 (m a' y.1).2 (by simpa using sub_mem x.2 y.2)
  · rw [card_centres, ← pow_add]; exact Nat.pow_le_pow_right (one_lt_pnorm v).le (by omega)

theorem Embedding.exists_separated {E : Type} [NormedField E] (F : Embedding v E) (h : IsCompact S) :
    ∃ δ > 0, ∀ u a b, u + addr v a ∈ S → u + addr v b ∈ S → a ≠ b → δ ≤ ‖F.pos a - F.pos b‖ :=
  let ⟨r, h⟩ := (eventually_separated h).exists
  ⟨_, zpow_pos F.base_pos r, fun u a b x y n => le_of_not_ge fun l => n (h u a b x y (F.norm_pos_sub_le.1 l))⟩

end SteinbergRankThree.Line
