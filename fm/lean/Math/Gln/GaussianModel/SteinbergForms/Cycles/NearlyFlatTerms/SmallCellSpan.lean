import Gln.GaussianModel.SteinbergForms.Cycles.NearlyFlatTerms.DiagonalApproximation
import Gln.GaussianModel.SteinbergForms.Cycles.NearlyFlatTerms.ProductPolynomial

noncomputable section
namespace SteinbergForms.Cycle.Joint
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P α : Type} [MulAction G P] [Fintype α] {S : Variety Ω G P} [S.Smooth] {F : S.Ground}
  {U V : Set Site} {v : ℝ} {Z : Sheaf Ω G P Unit} {e : G → ℝ}

variable (F) in
theorem exists_dot_eq_sum (u : ℝ) (k : ℕ) : ∃ w : ℝ, ∀ {Y Z : Sheaf Ω G P Unit} {U V v T l x} {N : Tuple Ω G P Unit}, Y.IsBundle F u → Z.IsBundle F u → Y.LiesOn U →
    Z.LiesOn V → (V ∪ U).Countable → Disjoint V U → IsPath F v (V ∪ U) (T :: l) → l.length = k + 1 → (∀ a, w ≤ (T.frame ()).width a) → w ≤ x →
    N.IsFresh F (V ∪ U ∪ sitesOf (T :: l)) (fun _ _ => x) →
      ∀ g, dot (Z.term.along (T :: l)) Y.term N g = ∑ b ∈ .range (k + 1), (-1) ^ b * dot ((Z.term.hang T).part l k b) Y.term N g := by
  obtain ⟨w₀, flat⟩ := Flat.exists_flat₂ G u (k + 1)
  obtain ⟨w, one, lu, l₀⟩ : ∃ w, 1 ≤ w ∧ u ≤ w ∧ w₀ ≤ w := ⟨max 1 (max u w₀), by simp⟩
  refine ⟨w + w, fun {Y Z U V v T l x N} y z oy oz c d p len wide lx n g => ?_⟩
  replace c := c.union (countable_sitesOf (T :: l))
  obtain ⟨M, m⟩ := F.exists_isFresh c (w := fun (_ : Unit) _ => w) fun _ _ => by linarith
  obtain ⟨N', n'⟩ := F.exists_isFresh (c.union M.countable) (w := fun (_ : Unit) _ => x - w) fun _ _ => by linarith
  obtain ⟨β, thin⟩ := G.thin.exists_seq_tendsto
  have slim : ∀ᶠ j in atTop, Stop.IsSlim ⟨M, fun _ => β j⟩ F (max v w) := ((Cell.tendsto_star_thin.comp thin).eventually (eventually_isThinCell_star (S := S))).mono fun j h =>
    have h : IsThinCell S (β j) := by simpa using h
    ⟨m.mem, by simp [m.width, one], fun _ => h.1, fun _ => h.2⟩
  have d₁ := p.2.1; have d₂ := p.2.2.disjoint; have d₃ := m.off; have d₄ := n'.off; rw [sitesOf_cons] at d₃ d₄
  have a := (z.isOver.valid oz).hang' p.1.mem (p.1.fits p.1) (fun i => z.fits_of (p.1.mem i) (fun a => by linarith [wide a]) i) (by sites)
  have q : IsPath F v (V ∪ T.sites) l := p.2.2.off (by sites)
  have fit := y.fits_of (m.mem ()) (by simpa [m.width]) ()
  have lim {X : Term Ω G P Unit Unit} (h : X.Valid F (V ∪ T.sites ∪ sitesOf l)) (s : X.IsSlim F v) :=
    Sides.tendsto_dot (Y := Y.term) (Y' := X) ⟨_, _, y.isOver.valid oy, h, by sites, by rw [sitesOf_cons]; sites⟩ c thin slim fit
      (s.fits_of () (n'.mem _) fun _ => by rw [n'.width]; linarith) m n' (by rwa [sub_add_cancel]) g.swap
  rw [dot, Term.pairing_comm]; simp only [dot, Term.pairing_comm (Y := Term.part ..)]
  refine tendsto_nhds_unique_of_eventuallyEq (lim (a.along p.1 q).1 (a.along p.1 q).2) (tendsto_finsetSum _ fun b i =>
    (lim ((lists a).part p.1 q (Finset.mem_range_succ_iff.1 i) (by omega)).2.valid (by rw [Term.part_toStop]; exact (a.along p.1 q).2)).const_mul _) (slim.mono fun j t => ?_)
  have f := flat (M' := ⟨M, fun _ => β j⟩) (l' := []) (N := N') z y oz oy d (isPath_append.2 ⟨p.mono (le_max_left ..), t, m.off, trivial⟩)
    (by simp only [sitesOf_append, sitesOf_cons, sitesOf_nil, Set.union_empty]; sites) len.le (by simp)
    (fun i => ⟨n'.mem i, fun a => ⟨by linarith [wide a], by rwa [m.width], by rw [n'.width]; linarith⟩⟩) (fun _ => g.1) fun _ => g.2
  have := f.pairing_eq_sum (l' := []) (k := k) (k' := 0) (F := F) ⟨_, _, a, fun _ => p.1, q, le_rfl⟩
    ⟨U ∪ M.sites, max v w, (y.isOver.valid oy).hang' t.mem (t.fits t) (fun _ => fit) (show Disjoint U M.sites by sites), fun _ => t, trivial, (Set.union_empty (U ∪ M.sites)).le⟩
    (by sites) (by sites) (by omega) le_rfl
  simp only [← mul_div_assoc, ← Finset.sum_div]; congr 1
  refine Term.pairing_comm.trans (this.trans (Finset.sum_congr rfl fun b _ => congrArg _ ?_))
  rw [Finset.sum_range_one, pow_zero, one_mul, Term.pairing_comm]; congr

theorem sum_pair_eq_zero_of_liesOn {Y : α → Sheaf Ω G P Unit} (b : ∀ a, (Y a).IsBundle F v) (z : Z.IsBundle F v) (one : 1 ≤ v) (oy : ∀ a, (Y a).LiesOn U) (oz : Z.LiesOn V)
    (cnt : (V ∪ U).Countable) (d : Disjoint V U) (n : Integrable e) {c : α → ℝ} {Q : Cell G → Prop} (q : ∀ᶠ β in G.thin, Q β)
    (h : ∀ (Z : Sheaf Ω G P Unit) v, Z.IsBundle F v → Q (Z.cell ()) → ∑ a, c a * ((Y a).box Z).pair S (.refl _) (fun _ => e) = 0) :
    ∑ a, c a * ((Y a).box Z).pair S (.refl _) (fun _ => e) = 0 := by
  let χ (B : Sheaf Ω G P Unit) (t : ℝ) (a g) := (((Y a).box B).poly S (Sum.elim id id) (Sum.elim 1 fun _ => g)).eval fun _ => t
  let Φ (B t) := ∑ a, c a * ∫ g, e g * χ B t a g
  have pair (B) : ∑ a, c a * ((Y a).box B).pair S (.refl _) (fun _ => e) = Φ B 0 := Finset.sum_congr rfl fun a _ => congrArg _ <| by
    rw [← (volume_preserving_funUnique Unit G).integral_comp']; exact integral_congr_ae (.of_forall fun g => by simp only [Fintype.prod_unique]; rfl)
  have int {B u} (k : Sheaf.IsBundle B F u) (l : 1 ≤ u) (t a) : Integrable fun g => e g * χ B t a g :=
    have ⟨C, h⟩ := ((b a).box k one l).isNice (κ := Unit) fun _ => t
    n.mul_bdd ((h.continuous _).comp (continuous_pi (Sum.forall.2 ⟨fun _ => continuous_const, fun _ => continuous_id⟩))).aestronglyMeasurable (.of_forall fun _ => h.le ..)
  have weights (w : ℝ) : ∃ (N : _) (a : Fin N → ℝ), ∀ {B u}, Sheaf.IsBundle B F u → 1 ≤ u → ∀ t, ∑ j, a j * Φ B (t + (w + j.1)) = Φ B t := by
    obtain ⟨N, a, k⟩ := exists_weights (Unit × Fin 2) G.m w
    refine ⟨N, a, fun {B u} i l t => ?_⟩
    have e' (x g) : χ B t x g = ∑ j, a j * χ B (t + (w + j.1)) x g := (k _ (((b x).box i one l).degreeOf_le _ _) _).symm
    simp only [Φ, e', Finset.mul_sum, mul_left_comm _ (a _), integral_finsetSum _ fun j _ => (int i l _ _).const_mul (a j), integral_const_mul]
    exact Finset.sum_comm
  simp only [pair] at h ⊢
  suffices ∀ᶠ t in atTop, Φ Z t = 0 by
    obtain ⟨t, k⟩ := eventually_atTop.1 this; obtain ⟨N, a, s⟩ := weights t
    rw [← s z one]; exact Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ (k _ (by simp))
  obtain ⟨k, dim⟩ := exists_nat_ge (2 * G.m * Fintype.card Unit)
  obtain ⟨w₁, flat⟩ := z.exists_flat (κ := Unit) (k + 1); obtain ⟨w₂, sum⟩ := exists_dot_eq_sum F v k
  refine eventually_atTop.2 ⟨max v (max w₁ w₂) + (k + 1), fun t l => ?_⟩
  obtain ⟨w, rfl⟩ : ∃ w, w + (k + 1 : ℝ) = t := ⟨_, sub_add_cancel ..⟩
  simp only [add_le_add_iff_right, max_le_iff] at l; obtain ⟨lv, l₁, l₂⟩ := l
  let u := max v (reach G Unit (max (max (max 1 w₁) (pathSize G Unit w (k + 1 + 1))) S.bound))
  have ou : 1 ≤ u := le_max_of_le_left one
  obtain ⟨w₃, poly⟩ := Sheaf.exists_reach G (Unit ⊕ Unit) Unit (v * u)
  obtain ⟨x, xv, x₂, x₃⟩ : ∃ x, v ≤ x ∧ w₂ ≤ x ∧ w₃ ≤ x := ⟨max v (max w₂ w₃), by simp⟩
  obtain ⟨m, a, interp⟩ := weights x
  have le (j : Fin m) : x ≤ x + j.1 := by simp
  have ox (j) := (one.trans xv).trans (le j)
  let J (X : Term Ω G P Unit Unit) (N : ℝ → Tuple Ω G P Unit) := ∑ j, ∑ i, a j * c i / (Y i).unit * ∫ g, e g * dot X (Y i).term (N (x + j.1)) (g, 1)
  have key {B X A t} {N : ℝ → Tuple Ω G P Unit} (r : Sheaf.Represents B X F A) (k : B.IsBundle F u) (d : Disjoint A U) (p : 0 ≤ t)
      (f : ∀ j : Fin m, (N (x + j.1)).IsFresh F (U ∪ A) fun _ _ => t + (x + j.1)) :
      J X N = B.unit * Φ B t ∧ ∀ (j : Fin m) i, Integrable fun g => e g * dot X (Y i).term (N (x + j.1)) (g, 1) := by
    have (j : Fin m) (i g) : e g * dot X (Y i).term (N (x + j.1)) (g, 1) = (Y i).unit * B.unit * (e g * χ B (t + (x + j.1)) i g) := by
      have := ((b i).isOver.represents (oy i)).pairing (π := id) (π' := id) (g := 1) (g' := fun _ => g) r d.symm (f j).off (poly ((b i).box k one ou) _ _).1
        (fun _ => F.subset ((f j).mem _)) fun _ _ => by rw [(f j).width]; linarith [le j]
      simp only [(f j).width] at this; rw [mul_left_comm]; exact congrArg _ (Term.pairing_comm.trans this)
    simp only [J, this, integral_const_mul]
    refine ⟨?_, fun _ _ => (int k ou ..).const_mul _⟩
    rw [← interp k ou]; simp only [Φ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun i _ => by have := (Y i).unit_pos; field_simp
  have total : (w :: .replicate (k + 1) 1).sum = w + (k + 1) := by simp
  have ow := one.trans lv
  have : Nonempty (Tuple Ω G P Unit) := ⟨Z.toTuple⟩
  choose! N₀ n₀ using fun (x : ℝ) (l : 1 ≤ x) => F.exists_isFresh cnt (w := fun (_ : Unit) _ => x + (w + (k + 1))) fun _ _ => by positivity
  refine (mul_eq_zero_iff_left Z.unit_pos.ne').1 ((key (N := N₀) (z.isOver.represents oz) (z.mono (.refl F) (le_max_left ..)) d (by positivity)
    fun j => by rw [Set.union_comm, add_comm (w + _)]; exact n₀ _ (ox j)).1.symm.trans (abs_nonpos_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε pε => ?_)))
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt pε (∑ j, ∑ i, |a j * c i / (Y i).unit|)
  have peak {A : Sheaf Ω G P Unit} (b : A.IsBundle F v) (j) : S.bound * (A.term.cell ()).peak j ≤ v := ((b.fits ()).wide j).trans (b.within.width () j).2
  obtain ⟨l, C, N, shape, p, fresh, near⟩ := exists_path (.refl F) n (s := fun g => (g, 1)) (v := w) (by fun_prop) q (w :: .replicate (k + 1) 1) (by simp [ow])
    (Y := fun _ : Fin m × α => Z.term) (Y' := (Y ·.2 |>.term)) (x := fun i => x + i.1.1) (fun i => ⟨V, U, z.isOver.valid oz, (b _).isOver.valid (oy _), d, le_rfl⟩) cnt
    (by rintro _ ⟨⟩ _ j; exact (peak z j).trans lv) (fun i => ⟨ox _, fun j => (peak (b _) j).trans (xv.trans (le _))⟩) (total ▸ n₀) pδ
  have last (T) (m : T ∈ l) : Q (T.cell ()) := have ⟨_, _, h⟩ := forall_of_forall₂ shape T m; h.1
  obtain _ | @⟨T, _, l, _, ⟨-, wT⟩, shape⟩ := shape
  have len : l.length = k + 1 := by simpa using shape.length_eq
  suffices C * J (Z.term.along (T :: l)) N = 0 by
    rw [← abs_neg, ← zero_sub, ← this]; refine le_trans ?_ small.le
    simp only [J, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_))
    have y := (key (N := N₀) (t := w + (k + 1)) (z.isOver.represents oz) (z.mono (.refl F) (le_max_left ..)) d (by positivity)
      fun j => by rw [Set.union_comm, add_comm (w + _)]; exact n₀ _ (ox j)).2 j i
    rw [mul_left_comm, ← mul_sub, abs_mul, ← integral_const_mul C, ← integral_sub (by simpa only [Pi.add_def, sub_add_cancel] using (near (j, i)).1.add y) y]
    gcongr; exact abs_integral_le_integral_abs.trans (near (j, i)).2
  have d₁ := p.2.1; have d₂ := p.2.2.disjoint
  have y := (z.isOver.valid oz).hang' p.1.mem (p.1.fits p.1) (fun i => z.fits_of (p.1.mem i) (by simpa [wT]) i) (by sites)
  have p' : IsPath F w (V ∪ T.sites) l := p.2.2.off (by sites)
  have cV := (cnt.mono Set.subset_union_left).union T.countable
  choose B A bundle _ off r using fun i : Fin (k + 1) => y.exists_parts p.1 p' (w := max 1 w₁) (fun s i =>
    have ⟨M, m⟩ := F.exists_isFresh (cV.union (countable_sitesOf l)) (w := fun i _ => s i) fun _ _ => one_pos.trans_le (le_of_max_le_left (i _))
    ⟨M, m.off, fun i => ⟨m.mem i, congrFun (m.width i)⟩, flat M _ _ oz ⟨p.1, by sites, p'⟩ len.le (by simpa [wT]) (Set.union_assoc .. ▸ m.off)
      fun j => ⟨m.mem j, fun _ => m.width j ▸ le_of_max_le_right (i j)⟩⟩) (k := k) dim (by omega) cV
    ((cnt.mono Set.subset_union_right).union (Set.countable_iUnion fun j : Fin m => (N (x + j.1)).countable))
    (.union_right (by sites) (Set.disjoint_iUnion_right.2 fun j => by have := (fresh _ (ox j)).off; rw [sitesOf_cons] at this; sites)) i.is_le
  simp only [Set.disjoint_union_right, Set.disjoint_iUnion_right] at off; rw [len] at bundle
  have part (i) := key (N := N) (r i) ((bundle i).mono (.refl F) (le_max_right ..)) (off i).1 le_rfl fun j =>
    have f := fresh _ (ox j); ⟨f.mem, by simpa using f.width, (f.off.mono_left fun _ m => .inl (.inr m)).union_left ((off i).2 j)⟩
  have : J (Z.term.along (T :: l)) N = ∑ i : Fin (k + 1), (-1) ^ i.1 * J ((Z.term.hang T).part l k i) N := by
    simp only [J, Finset.mul_sum]; rw [Finset.sum_comm (γ := Fin (k + 1))]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [sum (b i) z (oy i) oz cnt d p len (by simpa [wT]) (x₂.trans (le j)) (fresh _ (ox j)), Finset.sum_range, Finset.mul_sum, mul_left_comm _ ((-1 : ℝ) ^ _)]
    rw [integral_finsetSum _ fun b _ => ((part b).2 j i).const_mul _]; simp only [integral_const_mul, Finset.mul_sum, mul_left_comm _ ((-1 : ℝ) ^ _)]
  rw [this]; refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
  rw [(part i).1, h _ _ (bundle i) (by
    change Q ((B i).term.toStop.cell ()); rw [(r i).stop, Term.part_toStop, Term.along_toStop]; exact last _ List.getLastD_mem_cons), mul_zero, mul_zero]

theorem sum_pair_eq_zero {Y : α → Sheaf Ω G P Unit} (b : ∀ a, (Y a).IsBundle F v) (n : Integrable e) {c : α → ℝ} {V : Set G} (m : V ∈ 𝓝 1)
    (h : ∀ (Z : Sheaf Ω G P Unit) v, Z.IsBundle F v → (Z.cell ()).supp ⊆ V → ∑ a, c a * ((Y a).box Z).pair S (.refl _) (fun _ => e) = 0) {w} (z : Z.IsBundle F w) :
    ∑ a, c a * ((Y a).box Z).pair S (.refl _) (fun _ => e) = 0 := by
  choose U u o using fun a => (Y a).exists_liesOn
  obtain ⟨A, k, oz⟩ := Z.exists_liesOn; obtain ⟨g, d⟩ := Site.exists_disjoint k (Set.countable_iUnion u)
  have e' (a π x) : ((Y a).box (Z.move g)).poly (κ := Unit) S π x = ((Y a).box Z).poly S π x := by rw [← poly_box_move (B' := Z) 1 g, (o a).move_eq fun _ _ => rfl]
  simpa only [Sheaf.pair, Sheaf.chi, Sheaf.euler, e'] using sum_pair_eq_zero_of_liesOn (v := max 1 (max v w)) (fun a => (b a).mono (.refl F) (by simp))
    ((z.move g).mono (.refl F) (by simp)) (by simp) (fun a => (o a).mono (Set.subset_iUnion U a)) (oz.move g) ((k.image g).union (Set.countable_iUnion u)) d.symm n
    (Cell.thin_support m) h

end SteinbergForms.Cycle.Joint
