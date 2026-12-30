import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.RegularFormRing
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.Localisation

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Limit
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {I : Type} {𝒰 : Ultrafilter I} {X Λ : Type} (V : ValuedPow 𝒰 1 K)
  [IsScaled V] {D E : Divisor n} {a b : I → X → Bop K} {f : (I → X) → Bop V.K} {S : Set Site}

theorem Limit.exists_inverter (c : S.Countable) : ∃ φ : Bop K → Bop K, ∀ p : I → Bop K, (∀ i, (p i).On S) →
    Limited 𝒰 (fun i => φ (p i)) ∧ (Limited 𝒰 p → (limitBoundedOperator V p).lattice = ball 0 → limitBoundedOperator V p * limitBoundedOperator V (fun i => φ (p i)) = 1) := by
  obtain ⟨u, inj, new⟩ := Site.exists_new ℕ c
  have H (p : Bop K) (o : p.On S) : ∃ b : Bop K, b.On (S ∪ .range u) ∧ Deep (-1) b ∧ (1 - p * b).rank = 1 - p.count 1 := by
    obtain ⟨b, d, i, -, r, -⟩ := p.exists_right_inverse 1
    obtain ⟨R, n, x⟩ := b.exists_on
    obtain ⟨g, f, m⟩ := exists_perm_into (T := .range u) c n (Set.infinite_of_injective_forall_mem inj fun j => ⟨by simp, new j⟩)
    refine ⟨g • b, (x.perm g).mono (m.trans (by gcongr; simp)), d.perm g, ?_⟩
    rw [← r, ← Bop.rank_one_sub i.idem, ← Bop.rank_perm g (1 - p * b), smul_sub, smul_mul', o.fixed f, smul_one]
  choose! φ o d r using H
  refine ⟨φ, fun p s => ?_⟩
  have L : Limited 𝒰 fun i => φ (p i) := ⟨⟨_, c.union (Set.countable_range u), fun i => o _ (s i)⟩, _, .of_forall fun i => d _ (s i)⟩
  refine ⟨L, fun l e => ?_⟩
  rw [eq_comm, ← sub_eq_zero, ← limitBoundedOperator_mul V l L, ← limitBoundedOperator_one V, ← limitBoundedOperator_sub V (.const 1) (l.mul L)]
  refine limitBoundedOperator_of_null V fun t δ q => ((tendsto_lenIn V l 0 1).eventually_const_le (u := 1 - δ) (by simpa [lenIn, e, len_ball_ball])).mono fun i h => ?_
  exact Bop.small_of_rank (by rw [lenIn_of_le zero_le_one] at h; linarith [r _ (s i), ((p i).len_sub_len_mem zero_le_one).2])

namespace Stages
variable {Z : Stages n K 𝒰 X Λ} {v : Λ}

theorem IsForm.exists_seq (h : Z.IsForm V D f) : ∃ (a : I → X → Bop K) (S : Set Site), S.Countable ∧ (∀ i x, (a i x).On S) ∧
    (∀ᶠ x in Z.proper, Limited 𝒰 fun i => a i (x i)) ∧ f =ᶠ[Z.large V] limFun V a :=
  let ⟨g, a, m, e⟩ := h.out; let ⟨⟨_, s, o⟩, _, W, l⟩ := Z.fine m
  ⟨g • a, _, s.image g, fun i x => (o i x).perm g, eventually_of_mem (Z.pts_mem W) fun x m => (l x m).perm g, limFun_perm V g a ▸ e⟩

theorem exists_internal (h : (Z.forms V).IsFraction D f) :
    ∃ a : I → X → Bop K, (∀ᶠ x in Z.proper, Limited 𝒰 fun i => a i (x i)) ∧ f =ᶠ[Z.large V] limFun V a := by
  obtain ⟨P, u, Q, m, e⟩ := h.out
  obtain ⟨⟨p, S, s, o, l, x⟩, q, -, -, -, k, y⟩ := And.intro (IsForm.exists_seq V u.mem) (IsForm.exists_seq V m)
  obtain ⟨φ, H⟩ := exists_inverter V s
  refine ⟨fun i z => q i z * φ (p i z), k.mono fun z k => k.mul (H _ fun _ => o ..).1, ?_⟩
  filter_upwards [e, x, y, u.unit, mem_inf_of_left l, mem_inf_of_left k] with z e x y u l k
  obtain ⟨L, H⟩ := H _ fun i => o i (z i)
  simp only [limFun, Pi.mul_apply] at x y e ⊢
  rw [limitBoundedOperator_mul V k L, ← y, ← e, mul_assoc, x, H l (x ▸ u), mul_one]

namespace Twigs
variable (T : Z.Twigs)

theorem integral_of_deep (h : a ∈ Z.regular D) : (∃ W, ∀ x ∈ Z.pts W, ∀ t < -Z.weight v x D, ∀ᶠ i in 𝒰, Deep t (a i (x i))) →
    ((T.source V).list v).Integral D (limFun V a)
  | ⟨W, d⟩ => ⟨Z.isForm V h, eventually_of_mem (Z.pts_large V W) fun x m => le_of_le_of_eq (deep_limitBoundedOperator V (d x m)) (by rw [neg_neg]; rfl)⟩

theorem integral (h : T.Frac v D a) : ((T.source V).list v).Integral D (limFun V a) := T.integral_of_deep V (T.mem h) (T.deep h)

theorem off (h : ∀ i, Off S (a i)) : Off S (limFun V a) := fun _ => on_limitBoundedOperator V (.of_forall fun _ => h _ _)

theorem unital (h : a ∈ Z.units V) : (T.source V).Unital (limFun V a) := ⟨Z.isForm V h.1, Z.unit_large V h⟩

theorem exists_rep (h : ((T.source V).list v).Integral D f) (c : S.Countable) (l : Z.sites ⊆ S) (o : Off S f) :
    ∃ a ∈ Z.regular D, (∀ i, Off S (a i)) ∧ f =ᶠ[Z.large V] limFun V a ∧ Deep (-Z.height v D) (Z.value V v a) :=
  let ⟨a, m, x, e⟩ := IsForm.exists_rep h.mem c l o
  ⟨a, m, x, e, Z.val_eq V m e ▸ Bop.deep_iff.2 (by simpa using (((T.source V).vertex v).vanishes_iff_value h.mem (o.mono l)).1 h.vanishes)⟩

theorem units (v) : ((T.source V).list v).Units := by
  intro p h l
  obtain ⟨g, o⟩ := (Z.forms V).exists_off Z.countable h.mem
  obtain ⟨a, m, -, e, d⟩ := T.exists_rep V (h.perm g) Z.countable le_rfl o
  obtain ⟨u, U, s⟩ := T.exists_unit V (A := Unit) (fun _ => m) fun _ => d
  obtain ⟨s, F, r⟩ := s ()
  have L := (T.unital V U).lattice_eq ((e.mul .rfl).trans (r.filter_mono inf_le_left))
  have B : ∀ᶠ x in Z.proper, Deep 0 (limFun V s x) := by simpa [RegularFormGerms.weight] using T.deep_limFun V F
  have := Z.unit_large V ⟨T.mem F, B, Z.lenIn_unit V (T.mem F) B ((Z.lenIn_value V v (Z.fine (T.mem F)) 0 1).trans
    ((((T.source V).list v).length_eq_of_lattice L 0 1).symm.trans ((Frames.List.length_perm _ g).trans l)))⟩
  exact ⟨h.mem, by filter_upwards [L, this] with x L e using (move_inj (g := g)).1 (by simpa using L.trans e)⟩

theorem sections (v) : ((T.source V).list v).Sections := by
  classical
  intro J A ι _ _ _ D F E B c θ ε S e t s x i
  choose r m _ q _ using fun a j => T.exists_rep V (i a j).1 Z.countable le_rfl (i a j).2
  obtain ⟨W, ⟨w, hE⟩, d, C⟩ := (((eventually_ge_atTop T.walls).and (eventually_all.2 fun j : J ⊕ A => eventually_ge_atTop (Sum.elim (0 : J → Divisor n) E j).support)).and
    ((eventually_all.2 fun j => eventually_ge_atTop (Sum.elim D F j).support).and
    (eventually_all.2 fun a => eventually_all.2 fun j => Z.eventually_clear (m a j)))).exists
  have I (a) : (∑ j, ((T.source V).act (D j) (F a) (c a j)).comp (B j)).act (ball 0) ≤ ((T.source V).list v).lattice (F a) := sum_act_le fun j =>
    (act_comp ..).trans_le ((act_mono _ (x j)).trans (((T.source V).vertex v).act_le_lattice (i a j).1 (i a j).2))
  obtain ⟨y, z, h⟩ := T.strong V (D := Sum.elim D F) (Sum.elim 0 E) (θ := Sum.elim 1 θ)
    (B := Sum.rec B fun a => ∑ j, ((T.source V).act (D j) (F a) (c a j)).comp (B j)) (hW := w) (hE := hE) e (Sum.rec (fun _ => one_pos) t) s d
    (Sum.rec (fun j => (x j).trans_eq (Source.lattice_eq ..)) fun a => (I a).trans_eq (Source.lattice_eq ..)) C fun a G =>
      (comp_sum ..).trans (Finset.sum_congr rfl fun j _ => Z.val_eq V (m a j) (q a j) ▸
        congr(Lin.Map.comp $(((T.source V).carries (i a j).1.mem (i a j).2).jet v G) (B j)))
  have N (j) := Z.fine (T.mem (h j).1)
  refine ⟨fun j => limFun V (y (.inl j)), fun j => ⟨T.integral V (h (.inl j)).1, off V (N _).off⟩, fun a => ?_⟩
  obtain ⟨f, lo, n, u, U, hi⟩ := h (.inr a)
  have k : ∑ j, c a j * limFun V (y (.inl j)) =ᶠ[Z.large V] limFun V (y (.inr a)) := by
    filter_upwards [Z.pts_large V W, eventually_all.2 fun j => Z.limited_large V (N j),
      eventually_all.2 fun j => Z.limited_large V (Z.fine (m a j)), eventually_all.2 (q a)] with x w l k q
    have := limitBoundedOperator_of_null V (z a x w)
    rw [limitBoundedOperator_sub V (.sum _ fun j _ => (k j).mul (l _)) (l _), limitBoundedOperator_sum V _ fun j _ => (k j).mul (l _), sub_eq_zero] at this
    simpa [limitBoundedOperator_mul V (k _) (l _), q, limFun] using this
  have δ : ((T.source V).list v).depth (F a) (θ a) (∑ j, c a j * limFun V (y (.inl j))) = (Z.value V v (y (.inr a))).len (θ a - Z.height v (F a)) :=
    (Frames.List.length_congr _ k).trans (Z.val_eq V (T.mem f) .rfl ▸ ((T.source V).vertex v).depth_eq_value (T.integral V f) (off V (N _).off) _)
  simp only [δ, (T.source V).frames.rk_frame]
  refine ⟨(((T.source V).vertex v).len_eq_jet _ (.of_le (I a))).trans_le (ge_of_tendsto (((Z.tendsto_len_value V v (N _) _).const_mul _).add_const _) lo),
    fun M l H => hi.trans (add_le_add_left (le_trans ?_ (((T.source V).vertex v).len_jet_le (F a + E a) _ (.of_le l))) _)⟩
  refine len_mono_left (Finset.sup_le fun j _ => ?_) _ (((T.source V).vertex v).jet_within _ (.of_le l))
  have o := off V (Z.fine (U j).1.1).off
  refine le_trans ?_ (act_mono _ (H _ (T.integral_of_deep V (U j).1.1 (U j).1.2) (o.union (off V (U j).2))))
  rw [← Z.val_eq V (U j).1.1 .rfl]
  exact (((T.source V).vertex v).act_jet (.of_mem (T.integral_of_deep V (U j).1.1 (U j).1.2).mem o (by simp)) _ _).ge

theorem exists_family {A : Type} [Finite A] {D : A → Divisor n} {f : A → (I → X) → Bop V.K} (c : S.Countable)
    (h : ∀ j, ((T.source V).list v).Integral (D j) (f j)) (o : ∀ j, Off (Z.sites ∪ S) (f j)) :
    ∃ p, (T.source V).Unital p ∧ ∀ j, ∃ s, T.Frac v (D j) s ∧ (∀ i, Off S (s i)) ∧ f j * p =ᶠ[Z.large V] limFun V s := by
  choose a m _ e d using fun j => T.exists_rep V (h j) Z.countable le_rfl (o j).left
  obtain ⟨p, U, s⟩ := T.exists_unit V m d
  choose s F r using s
  choose R l n x using fun j => Z.exists_on (T.mem (F j))
  obtain ⟨Q, q, y⟩ := (Z.forms V).exists_sites fun j => ⟨_, (h j).mem⟩
  obtain ⟨u, inj, new⟩ := Site.exists_new ℕ ((Z.countable.union c).union q)
  obtain ⟨g, k, t⟩ := exists_perm_into (A := Z.sites ∪ Q ∩ Sᶜ) (T := Sᶜ) (Z.countable.union (q.mono Set.inter_subset_left)) (Set.countable_iUnion n)
    (Set.infinite_of_injective_forall_mem inj fun j => by have := new j; simp_all)
  refine ⟨_, (T.unital V U).perm g, fun j => ⟨_, T.perm (F j) fun s m => k s (.inl m), fun i z =>
    (((x j i z).mono (Set.subset_iUnion R j)).perm g).mono (t.trans (Set.union_subset (fun s m => (m.2.resolve_left (Set.iUnion_subset l m.1)).2) le_rfl)), ?_⟩⟩
  filter_upwards [e j, mem_inf_of_left (r j)] with z e r
  simp [limFun_perm, ← r, ← e, Bop.On.fixed (On.inter (y j z) ((o j).right z)) fun s m => k s (.inr m)]

theorem exists_frac (v D) (c : S.Countable) : ∃ s, T.Frac v D s ∧ ∀ i, Off S (s i) :=
  have := Z.unbounded
  let ⟨V, _⟩ := exists_isScaled 𝒰 K
  let ⟨_, _, h⟩ := T.exists_family V (A := Unit) (D := fun _ => D) (v := v) c (fun _ => .zero) fun _ => .zero
  (h ()).imp fun _ h => ⟨h.1, h.2.1⟩

theorem limits (v) : ((T.source V).list v).Limits := by
  classical
  intro J A _ _ D E ε q u c s t L S n e i r h
  wlog o : ∀ k j, Off S (q k j) generalizing S
  · exact (this Set.countable_empty (by simp [Off, Bop.On])).imp fun _ h => ⟨h.1, (o · |>.elim), h.2.2⟩
  wlog p : ∀ k j, Off Z.sites (q k j) generalizing S q c
  · obtain ⟨g, p⟩ := (Z.forms V).exists_off_family Z.countable fun j : ℕ × J => ⟨_, (i j.1 j.2).mem⟩
    have l (g : Equiv.Perm Site) (a) (c x : J → _) := ((T.source V).list v).length_perm (s := s a) (t := t a) (a := ∑ j ∈ u a, c j * x j) g
    simp only [Finset.smul_sum, smul_mul'] at l
    obtain ⟨x, I, O, H⟩ := this (c := fun a j => g • c a j) (fun k j => (i k j).perm g) (fun a j => (r a j).imp fun _ h => h.perm g) (by simpa only [l])
      (n.image g) (fun k j z => Set.image_compl_eq g.bijective ▸ (o k j z).perm g) fun k j => p (k, j)
    replace O := O fun k j z => Set.image_compl_eq g.bijective ▸ (o k j z).perm g
    exact ⟨_, fun j => (I j).perm g⁻¹, fun _ j z => by simpa [Equiv.image_eq_preimage_symm] using (O j z).perm g⁻¹, fun a => by
      simpa only [← l g a (c a), smul_inv_smul] using H a⟩
  obtain ⟨N, hN⟩ := exists_seq_tendsto (atTop : Filter (Finset J))
  have H (k) : ∃ P, (T.source V).Unital P ∧ ∀ j, ∃ y, T.Frac v (D j + ε k • E) y ∧ (∀ i, Off S (y i)) ∧ (j ∈ N k → q k j * P =ᶠ[Z.large V] limFun V y) := by
    refine (T.exists_family V (A := N k) n (i k ·) fun j => (p k j).union (o k j)).imp fun P h => ⟨h.1, fun j => ?_⟩
    by_cases m : j ∈ N k
    exacts [by simpa [m] using h.2 ⟨j, m⟩, by simpa [m] using T.exists_frac v _ n]
  choose P U y F O R using H
  choose b B C using fun a j => exists_internal V (r a j).choose_spec
  have M (a) {y : J → _} (f : ∀ j, Z.Fine (y j)) : Tendsto (fun i => Z.mass v i fun l => lenIn (s a) (t a) (∑ j ∈ u a, b a j i (Z.pt v i l) * y j i (Z.pt v i l)))
      𝒰 (𝓝 (((T.source V).list v).length (s a) (t a) (∑ j ∈ u a, c a j * limFun V (y j)))) := by
    rw [Frames.List.length_congr _ (b := limFun V fun i z => ∑ j ∈ u a, b a j i z * y j i z)]
    · exact Z.tendsto_mean V v (a := fun i z => ∑ j ∈ u a, b a j i z * y j i z)
        (fun l => .sum _ fun j _ => .mul (Z.point_mem v l (B a j)) (Z.limited_point v (f j) l)) _ _
    filter_upwards [eventually_countable_forall.2 (C a), mem_inf_of_left (eventually_countable_forall.2 (B a)),
      eventually_countable_forall.2 fun j => Z.limited_large V (f j)] with x e k l
    simp [limFun, limitBoundedOperator_sum V _ fun j _ => (k j).mul (l j), limitBoundedOperator_mul V (k _) (l _), e]
  have := T.isSlow.neBot; have := T.isSlow.countableInter
  obtain ⟨m, f, l⟩ := ((eventually_countable_forall.2 fun j => T.diag e (F · j)).and (eventually_countable_forall.2 fun a =>
    T.isSlow.tendsto_diag (fun k => M a fun j => Z.fine (T.mem (F k j))) ((h a).congr' ((hN.eventually_ge_atTop (u a)).mono fun k l =>
      Frames.List.length_eq_of_lattice _ ((U k).lattice_eq (((u a).eventually_all.2 fun j m => R k j (l m)).mono fun _ e => by
        simp only [Pi.mul_apply, Finset.sum_apply, Finset.sum_mul, mul_assoc]; exact Finset.sum_congr rfl fun j m => congrArg _ (e j m))) _ _)))).exists
  exact ⟨_, fun j => T.integral_of_deep V (f j).1 (f j).2, fun _ j => off V fun _ => O _ j _, 
    fun a => tendsto_nhds_unique (M a fun j => Z.fine (f j).1) (l a)⟩

theorem ore : (T.source V).Ore := Source.ore _ (T.sections V _) (T.limits V _) (T.units V _)

abbrev all := Source.localise (T.ore V)

end Twigs
end Stages
end SteinbergForms.Filling
