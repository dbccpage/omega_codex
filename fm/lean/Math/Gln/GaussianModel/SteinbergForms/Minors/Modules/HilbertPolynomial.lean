import Gln.GaussianModel.SteinbergForms.Minors.Modules.BundleFromSections
import Gln.GaussianModel.SteinbergForms.Minors.Modules.FamilyHilbertPolynomial
import Gln.GaussianModel.SteinbergRankThree.Picard.SaturatedDiagonals

noncomputable section
namespace SteinbergForms.Minors.Modules
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass RankTwoForms Filter Topology Finset
open SteinbergRankThree (AdicField)
open SteinbergRankThree.Picard (Line Integral)

variable [Datum] {σ : Scale} {K Ω : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P ι κ : Type}
  [MulAction G P] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {S : Variety Ω G P} {O : Over K S} {R : Roots K ι} {μ : Lines ι} {l : κ → Lines ι}
  {D n : κ → ℕ} {x : ∀ j, Fin (n j) → Scalars σ ι}

set_option linter.unusedSectionVars false

theorem pow_mem_sec (l : κ → Lines ι) (m) : (cox σ ι).ϖ ^ m ∈ (cox σ ι).sec (∑ j, (0 : κ → ℕ) j • l j) := by
  simp only [Pi.zero_apply, zero_smul, sum_const_zero]
  induction m with
  | zero => exact pow_zero (cox σ ι).ϖ ▸ (cox σ ι).one_mem
  | succ m h => simpa only [pow_succ, add_zero] using (cox σ ι).mul_mem h (cox σ ι).ϖ_mem

theorem exists_integral {A : _ → R.At} {w U V} (p : Presentation A w μ l D x U V) {v : ℕ} (big : 1 ≤ v * w.1) (cu : U.Countable) (cv : V.Countable)
    {L : ι → Frame K 𝔾 Lam.Point} (off : ∀ i, Disjoint (⋃ a, R.sites a) (L i).sites) (ψ) :
    ∃ T : Set Site, T.Countable ∧ ∀ U' V', U ⊆ U' → T ⊆ V' → Nonempty (Integral (fun a => (cox σ ι).sec (∑ j, a j • l j)) D (fun a e s => (A a).op (A e) (s w))
      (fun a => (A a).line p.W w (μ + ∑ j, a j • l j).1) (fun i a => (L i).D ((A a).frame i) ψ) x ((cox σ ι).ϖ ^ v) U' V') := by
  simp only [← p.range_b]
  refine p.toPresented.exists_integral cu cv p.b p.g p.c big (fun a => ⟨p.on_b a, p.on_g a, p.on_c a⟩) (fun _ l _ _ => p.inj l) (fun _ => p.g_mul_c)
    (fun a k => ?_) p.splits fun {a d e s} h k m => have f := p.maps h k m
      ⟨(Roots.At.on_op f.1).mono p.subset, p.norm_le h k m, (f.op_mul (p.maps (add_zero e) k p.one_mem).1).trans (congrArg _ (one_mul _)), by simp,
        p.b_mul h k m, fun i => f.image_D_le (off i) i ψ⟩
  clear big
  induction v with
  | zero => simp
  | succ v h =>
    rw [pow_succ, p.op_mul (add_zero a) (add_zero a) k (pow_mem_sec l v) (by simpa using pow_mem_sec (σ := σ) l 1), Subring.coe_mul, p.op_ϖ k, ← mul_assoc,
      ← Subring.coe_mul, ← p.op_mul (add_zero a) (add_zero a) k (pow_mem_sec l v) p.one_mem, mul_one, h, mul_assoc, ← SteinbergRankThree.Lam.dilate_add]
    congr 2; push_cast; ring

theorem exact_line {μ ν : PiLine ι} {w h} {q : Fin h → σ → _} (net : SteinbergRankThree.Picard.IsNet μ w q) (p : 0 < w) {A : ℕ → R.At} {d : ℕ → PiLine ι}
    (e : ∀ a ≤ h, d a = ν + (a + 1) • μ) (holds : ∀ a ≤ h, (A a).Holds room w (d a)) :
    Exact (fun a c => ((A a).op (A (a + 1)) (q c)).val) (fun a => (A a).line room w (d a)) ⊥ 0 := by
  simpa [Hanging.netDiagonalSum] using! Hanging.Fits.exact_net (Λ := Empty) (F := ⟨nofun, nofun, nofun, nofun⟩) (S := nofun) (L := nofun)
    ⟨nofun, nofun, nofun, nofun, nofun, nofun, by simp [Hanging.load, rate_pos], nofun⟩ net p e holds

theorem Over.defect_le (O : Over K S) {h} {t : ℕ → Fin h → K.Map Unit Unit} {N} (x : Exact t N ⊥ 0) : defect (O.emb.onMap <| t · ·) (O.emb <| N ·) ⊥ ≤ 0 := by
  simpa using! (O.exact x).defect_le

namespace BundleWithWideSections
variable [S.Smooth] [Tight S] (H : BundleWithWideSections ι O) (adic : SteinbergRankThree.Picard.Adic O.emb)
include adic

theorem imitates (off : Disjoint H.sites (⋃ i, R.sites i)) {A : _ → R.At} {w : Step} (wide : ∀ a, room ≤ (A a).w)
    (holds : ∀ a ≤ D, (A a).Holds room w (μ + ∑ j, a j • l j).1) (nets : ∀ j, (cox σ ι).IsNet (l j) (x j))
    (base : ∀ j, ∃ ν : PiLine ι, ν.Wide (piPolar ι) ∧ μ = ν + l j) {Q : Lines ι → ℝ}
    (eq : ∀ a ≤ D, Q (∑ j, a j • l j) = H.rank (O.tuple (A a)) (O.emb ((A a).line room w (μ + ∑ j, a j • l j).1)) ⊥) {η} (pos : 0 < η) :
    Imitates (cox σ ι) Q l x D η := by
  have far := (Set.disjoint_union_left.1 off).2.symm
  obtain ⟨U, cu, du, V, cv, h⟩ := exists_presentation holds nets base H.countable_sites off.symm
  obtain ⟨p, spare⟩ := h _ le_rfl
  obtain ⟨v, big⟩ := exists_nat_ge w.1⁻¹
  obtain ⟨T, ct, C⟩ := exists_integral p ((inv_le_iff_one_le_mul₀ w.2).1 big) cu cv (L := H.M.frame)
    (fun i => far.mono_right ((H.M.subset i).trans (Set.subset_iUnion _ i))) (O.f.push (O.cell H.b ()))
  rw [spare] at C
  have const {X : Ω.Sub Unit} (o : On H.sites X) := On.mono o du.subset_compl_left
  have u := (O.tuple (A 0)).unit_pos
  obtain ⟨E, X, Y, le, reg, ⟨M, kills⟩, rank, near⟩ := exists_torsion O.emb (C U (U ∪ T) le_rfl Set.subset_union_right).some adic (cu.union ct)
    Set.subset_union_left (fun _ => pow_mul (cox σ ι).ϖ .. ▸ pow_mem_sec l _) (fun j i => by simpa [Pi.single_apply] using (cox σ ι).net_mem (nets j) i)
    (Y := fun a => H.tupleDiagonals (O.tuple (A a)) ⊥) (const H.on_source) (by
      simp only [tupleDiagonals, bot_sup_eq, O.hang_eq _ _ far]
      refine isSublattice_latticeClosure.1 (subset_latticeClosure (.inl ⟨_, const H.on_rels, rfl⟩)) ?_
      induction (univ : Finset ι) using cons_induction with
      | empty => exact subset_latticeClosure (.inl ⟨⊥, (On Uᶜ).bot, by simp⟩)
      | cons i s _ h => simp only [sup_cons, Hom.map_sup]; exact isSublattice_latticeClosure.1 (subset_latticeClosure (.inr ⟨i, rfl⟩)) h) (mul_pos u pos)
  choose ν _ base using base
  have step (j a) (m) (_ : m ≤ n j) : (μ + ∑ k, (a + m • Pi.single j 1 : κ → ℕ) k • l k).1 = ν j + (∑ j, a j • l j).1 + (m + 1) • (l j).1 := by
    simp [base j, add_smul, sum_add_distrib, Pi.single_apply]; abel
  have low {j a} (l : a + n j • Pi.single j 1 ≤ D) (m) (k : m ≤ n j) : a + m • Pi.single j 1 ≤ D := le_trans (by gcongr) l
  have maps {j a} (k : a + n j • Pi.single j 1 ≤ D) (m) (lt : m < n j) (c) := p.maps (a := a + m • Pi.single j 1) (d := Pi.single j 1) (s := x j c)
    (by rw [succ_nsmul, add_assoc]) (low k (m + 1) lt) (by simpa [Pi.single_apply] using (cox σ ι).net_mem (nets j) c)
  have on {j a} (k : a + n j • Pi.single j 1 ≤ D) (m lt c) := on_ring O.emb (Roots.At.on_op (A := A (a + m • Pi.single j 1)) (B := A (a + (m + 1) • Pi.single j 1))
    (maps k m lt c).1)
  refine ⟨E, X, Y, le, reg, ⟨_, (pow_mul (cox σ ι).ϖ v M).symm ▸ kills⟩, _, u, fun j a k => (near j a k).1.trans (add_le_of_nonpos_left ?_),
    fun j a k => (near j a k).2.trans (add_le_of_nonpos_left ?_), fun a k => ?_⟩
  · exact (SteinbergRankThree.Picard.Modules.defect_inf_le (on k) (fun _ => O.emb.on (Roots.At.on_sub ..)) (fun _ => Class.bot _) H.on_source off.symm).trans <|
      mul_nonpos_of_nonpos_of_nonneg (O.defect_le (exact_line ((nets j).2 w) w.2 (step j a) fun m b => holds _ (low k m b))) (rk_nonneg _)
  · refine (H.flat off (fun _ => wide _) (on k) (fun m lt b c => ?_) (fun m b => stable_line (holds _ (low k m b)))
      (fun _ => ⟨O.emb.on (Roots.At.on_sub ..), Class.bot _⟩) (fun m lt c => ⟨?_, by simp⟩) (fun m lt c => O.image_hang _ (maps k m lt c) far _) fun g =>
        ⟨fun m lt c => g.diag (maps k m lt c), fun _ le => g.net le ((nets j).2 w) w.2 (step j a) fun m b => holds _ (low k m b)⟩).defect_le
    · rw [← map_mul, ← map_mul, (maps k m (by omega) c).op_mul (maps k _ lt b).1, (maps k m (by omega) b).op_mul (maps k _ lt c).1, mul_comm]
    rw [image_ring, ← spare, ← p.range_b, ← p.range_b, Lin.Map.range, ← SteinbergRankThree.Picard.image_val_mul, ← p.b_mul (d := Pi.single j 1) (by rw [succ_nsmul, add_assoc])
      (low k _ lt) (by simpa [Pi.single_apply] using (cox σ ι).net_mem (nets j) c), SteinbergRankThree.Picard.image_val_mul]
    exact O.emb.mono (Lin.Map.image_mono _ le_top)
  rw [eq a k, BundleWithWideSections.rank, O.unit_congr (A a) (A 0), ← sub_div, abs_div,
    abs_of_pos u, div_le_iff₀' u]
  exact rank a k

omit adic in
theorem rank_le {T : Tuple Ω G P ι} {N} (l : N ≤ T.space) (Z) : |H.rank T N Z| ≤ ∏ i, G.vol (T.frame i).width := by
  rw [rank, abs_of_nonneg (div_nonneg (exc_nonneg ..) T.unit_pos.le), div_le_iff₀' T.unit_pos, ← T.rk_space]
  exact (excess_le_rk₂ ..).trans (rk_mono (inf_le_of_left_le l))

def Counts (C : Chow (cox σ ι) (Line.Like.comap (admissible ι).subtype (map_add _))) : Prop :=
  ∀ u > 0, ∀ μ ∈ (cox σ ι).cone, ∀ I : Set ℝ, IsClosed I → (∀ ξ, ∀ᶠ v : ℕ in atTop, u ∣ v → ∀ k (R : Roots K ι) (A : R.At),
    Disjoint H.sites (⋃ i, R.sites i) → (∀ i j, A.w i j = rate⁻¹ + (1 + degree μ i j / u)) → letI ν := ξ + (canonicalPowerProduct₂ ι k + (v / u) • μ)
      Has A room (v : ℝ)⁻¹ ν → H.rank (O.tuple A) (O.emb (A.line room (v : ℝ)⁻¹ ν)) ⊥ ∈ I) → C.φ (IsNilpotent.exp ((u : ℝ)⁻¹ • C.D μ)) ∈ I

theorem exists_counts : ∃ C, H.Counts C := by
  classical
  have r := rate_pos
  let size : Lines ι →+ ℕ := ⟨⟨fun μ => ∑ p : ι × Fin 2, degree μ p.1 p.2, by simp⟩, by simp [sum_add_distrib]⟩
  have le_size (μ i j) : degree μ i j ≤ size μ := single_le_sum (f := fun p : ι × Fin 2 => degree μ p.1 p.2) (by simp) (mem_univ (i, j))
  let ξ (s : Finset (Lines ι)) := canonicalPowerProduct₂ ι 1 + ∑ μ ∈ s, μ
  let v (s : Finset (Lines ι) × ℕ) := (s.2 + size (ξ s.1)).factorial
  have v0 (s) : 0 < v s := Nat.factorial_pos _
  obtain ⟨pad, full⟩ : ∃ k : _ → ι → Fin 2 → ℕ, ∀ s i j, degree (ξ s.1) i j + k s i j = v s :=
    ⟨_, fun s i j => Nat.add_sub_cancel' ((le_add_left (le_size _ i j)).trans (Nat.self_le_factorial _))⟩
  let width (s) (k : ι → Fin 2 → ℕ) (i j) : ℝ := rate⁻¹ + (1 + k i j / v s)
  choose R off A using fun s => exists_roots O.label.some ι ((Set.finite_Iic (v s • degree (ξ s.1))).image2 (width s) Set.finite_univ) H.countable_sites
  replace off (s) := Set.disjoint_iUnion_right.2 (off s)
  choose A eq using fun s k => A s (width s (k ⊓ v s • degree (ξ s.1))) (fun _ _ => by positivity) fun i => Set.mem_image2_of_mem (Set.mem_Iic.2 inf_le_right) trivial
  have has {s μ} (l : degree μ ≤ v s • degree (ξ s.1)) : Has (A s (degree μ)) room (v s : ℝ)⁻¹ (ξ s.1 + canonicalPowerProduct₂ ι (pad s) + μ) :=
    ⟨fun _ _ => inv_nonneg.2 r.le, by positivity, fun i j => by
      simp only [eq, inf_of_le_left l, map_add, degree_canons, Pi.add_apply, full]; simp [width, add_mul, (v0 s).ne', div_eq_mul_inv]⟩
  let Q (s) (μ : Lines ι) := H.rank (O.tuple (A s (degree μ))) (O.emb ((A s (degree μ)).line room (v s : ℝ)⁻¹ (ξ s.1 + canonicalPowerProduct₂ ι (pad s) + μ).1)) ⊥
  let F : Filter (Finset (Lines ι) × ℕ) := atTop.curry atTop
  have : F.NeBot := (frequently_true_iff_neBot _).1 (frequently_curry_iff _ |>.2 (.of_forall fun _ => .of_forall fun _ => trivial))
  have mem (μ) : ∀ᶠ s in F, μ ∈ s.1 := eventually_curry_iff.2 ((eventually_ge_atTop {μ}).mono fun _ l => .of_forall fun _ => l (by simp))
  have deg {μ s} (m : μ ∈ s) : degree μ ≤ degree (ξ s) := by simp only [ξ, ← sum_erase_add _ _ m, ← add_assoc, map_add]; exact le_add_self
  have family : IsFamily (cox σ ι) (Line.Like.comap (admissible ι).subtype (map_add _)) F v Q := by
    refine ⟨v0, fun {w} p => eventually_curry_iff.2 (.of_forall fun _ => (eventually_ge_atTop w).mono fun _ l => Nat.dvd_factorial p (le_add_right l)),
      ⟨(1 + rate) ^ (2 * G.m * Fintype.card ι), 2 * G.m * Fintype.card ι, size, fun s μ => ?_⟩, fun s a b (h : Line.Like a.1 b.1) => ?_, fun {κ _ _ l n x} N nets => ?_⟩
    · refine (H.rank_le (O.space_eq (A s (degree μ)) ▸ O.emb.mono ((A s (degree μ)).source.sub_le _)) _).trans <|
        (prod_le_prod₀ (fun _ _ => (G.vol_pos (Frame.width_pos _)).le) fun i _ =>
          G.vol_mono (b := fun _ => (1 + rate) * (1 + size μ / v s)) (Frame.width_pos _).le fun j => ?_).trans_eq (by simp [mul_pow, pow_mul])
      have : (0 : ℝ) ≤ size μ / v s := by positivity
      simp only [O.width_eq, eq, width, Pi.smul_apply, Pi.inf_apply, smul_eq_mul]
      grw [min_le_left, le_size, mul_add, mul_inv_cancel₀ r.ne']; linarith
    · simp only [Q, degree_congr h.1.factor]
      rw [(line_mono (μ := _ + a) (ξ := _ + b) (.add .rfl h.1)).antisymm (line_mono (.add .rfl h.2))]
    filter_upwards [mem (∑ j, N j • l j), eventually_all.2 (mem <| l ·)] with s big base D le η pos
    refine H.imitates adic (off s) (w := ⟨_, inv_pos.2 (Nat.cast_pos.2 (v0 s))⟩) (fun a => eq .. ▸ fun _ _ => le_add_of_nonneg_right (by positivity))
      (fun a k => (has (le_trans ?_ (nsmul_le_nsmul_right (deg big) _))).holds) nets (fun j => ?_) (fun _ _ => rfl) pos
    · simp only [map_sum, map_nsmul, smul_sum, smul_smul]; exact sum_le_sum fun j _ => nsmul_le_nsmul_left zero_le (k.trans le j)
    exact ⟨_, (wide_canons (ι := ι) le_rfl).add_right (∑ μ ∈ s.1.erase (l j), μ + canonicalPowerProduct₂ ι (pad s)).1, by
      simp only [ξ, ← sum_erase_add _ _ (base j), AddSubmonoid.coe_add]; abel⟩
  obtain ⟨C, lim⟩ := (family.mono (Ultrafilter.of_le F)).exists_chow
  refine ⟨C, fun u p μ cone I closed h => closed.mem_of_tendsto (lim u p μ cone) (Ultrafilter.of_le F ?_)⟩
  have large (s) : Tendsto (v ⟨s, ·⟩) atTop atTop := tendsto_atTop_mono (fun _ => le_self_add.trans (Nat.self_le_factorial _)) tendsto_id
  refine eventually_curry_iff.2 ((eventually_curry_iff.1 ((mem μ).and (family.dvd p))).mono fun s k => ?_)
  filter_upwards [k, (large s).eventually (h (ξ s))] with n ⟨m, dvd⟩ h
  have l : degree ((v (s, n) / u) • μ) ≤ v (s, n) • degree (ξ s) := by rw [map_nsmul]; exact nsmul_le_nsmul (deg m) zero_le (Nat.div_le_self ..)
  simp only [← add_assoc (ξ s)] at h
  refine h dvd _ _ _ (off _) (fun i j => ?_) (has l)
  have := (Nat.cast_pos (α := ℝ)).2 (v0 (s, n))
  rw [eq, inf_of_le_left l]; simp [width, Nat.cast_div_charZero dvd]; field_simp

end BundleWithWideSections
end SteinbergForms.Minors.Modules
