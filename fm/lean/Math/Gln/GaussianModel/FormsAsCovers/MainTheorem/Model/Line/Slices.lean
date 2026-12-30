import Gln.GaussianModel.FormsAsCovers.NearClass.ProductWithLine.Defs

noncomputable section
namespace FormsAsCovers.Summit.Line
open Grand.Limit Set Filter Topology
open Near.Line (Gen)

variable {P ι : Type} {u v : P × ℝ → ℝ} {a b a' b' c t δ ε η M : ℝ}

def slice (u : P × ℝ → ℝ) (t : ℝ) (p : P) : ℝ := ⨅ υ : ℝ, u (p, υ) - t * υ

theorem slice_eq {A : P → ℝ} (l : ∀ p υ, A p + t * υ ≤ u (p, υ)) (e : ∀ p, ∃ υ, u (p, υ) ≤ A p + t * υ) : slice u t = A := funext fun p =>
  let ⟨υ, h⟩ := e p
  IsLeast.csInf_eq ⟨⟨υ, by linarith [l p υ]⟩, forall_mem_range.2 fun υ => by linarith [l p υ]⟩

theorem nonpos_of_bounded (h : ∀ υ ≥ 0, a * υ ≤ c) : a ≤ 0 := not_lt.1 fun p => let ⟨n, l⟩ := exists_lt_nsmul p c
  by rw [nsmul_eq_mul] at l; linarith [h n n.cast_nonneg]

theorem abs_iInf_sub {f g : ℝ → ℝ} (low : ∀ υ, η * |υ| ≤ f υ + M) (top : f 0 ≤ M) (p : 0 ≤ η) (m : δ ∈ Icc 0 1) (h : ∀ υ, |g υ - f υ| ≤ c + δ * (η * |υ|)) :
    |iInf g - iInf f| ≤ c + 2 * δ * M := by
  have b : BddBelow (range f) := ⟨-M, forall_mem_range.2 fun υ => by linarith [low υ, mul_nonneg p (abs_nonneg υ)]⟩
  have k υ := abs_le.1 ((h υ).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (low υ) m.1)))
  have i := mul_le_mul_of_nonneg_left ((ciInf_le b 0).trans top) m.1
  have l υ : iInf f - (c + 2 * δ * M) ≤ g υ := by nlinarith [(k υ).1, ciInf_le b υ, m.2]
  have : (iInf g - c - δ * M) / (1 + δ) ≤ iInf f := le_ciInf fun υ =>
    (div_le_iff₀ (by linarith [m.1])).2 (by linarith [(k υ).2, ciInf_le ⟨_, forall_mem_range.2 l⟩ υ])
  rw [div_le_iff₀ (by linarith [m.1])] at this
  exact abs_le.2 ⟨by linarith [le_ciInf l], by linarith⟩

structure IsNet (u W : P × ℝ → ℝ) (A : ι → P → ℝ) (s : ι → ℝ) : Prop where
  le (i x) : A i x.1 + s i * x.2 ≤ u x + W x
  ge (x) : ∃ i, u x ≤ A i x.1 + s i * x.2 + W x

theorem IsNet.abs_le {W A s} [Fintype ι] [Nonempty ι] (h : IsNet u W A s) (x) :
    |Finset.univ.sup' Finset.univ_nonempty (fun i : ι => A i x.1 + s i * x.2) - u x| ≤ W x := abs_sub_le_iff.2
  ⟨sub_le_iff_le_add'.2 (Finset.sup'_le _ _ fun i _ => h.le i x), (h.ge x).elim fun i l => sub_le_comm.1 (Finset.le_sup'_of_le _ (Finset.mem_univ i) (by linarith))⟩

variable [Divisors P]

theorem majorant_eq (x : P × ℝ) : majorant x = majorant x.1 + |x.2| := rfl

theorem isConvex_fst {A : P → ℝ} (h : IsConvex A) : IsConvex fun x : P × ℝ => A x.1 := Gen.old h

theorem isConvex_snd (c : ℝ) : IsConvex fun x : P × ℝ => c * x.2 := Gen.unit c

@[fun_prop] theorem isConvex_pt : IsConvex (Near.Line.pt (P := P)) := ((isConvex_snd 1).max .zero).congr fun _ => by rw [one_mul]; rfl

theorem exists_net (h : IsConvex u) : ∀ ε > 0, ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (A : ι → P → ℝ) (s : ι → ℝ),
    (∀ i, IsConvex (A i)) ∧ IsNet u (ε * majorant ·) A s := by
  replace h : Gen u := h
  induction h with intro ε p
  | @old A h => exact ⟨Unit, inferInstance, inferInstance, fun _ => A, 0, fun _ => h, by simp [p, (majorant_pos _).le], by simp [p, (majorant_pos _).le]⟩
  | unit c => exact ⟨Unit, inferInstance, inferInstance, 0, fun _ => c, fun _ => .zero, by simp [p, (majorant_pos _).le], by simp [p, (majorant_pos _).le]⟩
  | add _ _ a b =>
    obtain ⟨⟨ι, _, _, A, s, c, h⟩, κ, _, _, B, t, e, k⟩ := And.intro (a _ (half_pos p)) (b _ (half_pos p))
    exact ⟨ι × κ, inferInstance, inferInstance, _, fun i => s i.1 + t i.2, fun i => (c i.1).add (e i.2), fun i x => by dsimp only [Pi.add_apply]; linarith [h.le i.1 x, k.le i.2 x],
      fun x => let ⟨i, a⟩ := h.ge x; let ⟨j, b⟩ := k.ge x; ⟨(i, j), by dsimp only [Pi.add_apply]; linarith⟩⟩
  | @smul u c z _ a =>
    obtain ⟨δ, q, l⟩ := exists_pos_mul_lt p c
    obtain ⟨ι, f, n, A, s, e, h⟩ := a δ q
    have m (x : P × ℝ) := mul_lt_mul_of_pos_right l (majorant_pos x)
    refine ⟨ι, f, n, _, (c * s ·), fun i => (e i).const_mul z, fun i x => ?_, fun x => (h.ge x).imp fun i k => ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
    exacts [by linarith [m x, mul_le_mul_of_nonneg_left (h.le i x) z], by linarith [m x, mul_le_mul_of_nonneg_left k z]]
  | sup _ _ a b =>
    obtain ⟨⟨ι, _, _, A, s, c, h⟩, κ, _, _, B, t, e, k⟩ := And.intro (a _ p) (b _ p)
    exact ⟨ι ⊕ κ, inferInstance, inferInstance, Sum.elim A B, Sum.elim s t, Sum.forall.2 ⟨c, e⟩,
      Sum.forall.2 ⟨fun i x => (h.le i x).trans (by simp), fun i x => (k.le i x).trans (by simp)⟩,
      fun x => max_rec' (fun y => ∃ i, y ≤ Sum.elim A B i x.1 + Sum.elim s t i * x.2 + _) (Sum.exists.2 (.inl (h.ge x))) (Sum.exists.2 (.inr (k.ge x)))⟩
  | limit v _ l a =>
    obtain ⟨ι, f, n, A, s, c, h⟩ := a _ (half_pos p) _ (half_pos p)
    replace l x := abs_le.1 (l _ (half_pos p) x)
    simp only [← majorant_eq] at l
    exact ⟨ι, f, n, A, s, c, fun i x => by linarith [h.le i x, (l x).1], fun x => (h.ge x).imp fun i k => by linarith [(l x).2]⟩

structure HasEnds (u : P × ℝ → ℝ) (a b : ℝ) : Prop where
  le : a ≤ b
  near : ∀ ε > 0, ∃ M, ∀ x, |u x - max (a * x.2) (b * x.2)| ≤ ε * |x.2| + M * majorant x.1

theorem ends_le (l : a' ≤ b') (h : ∀ υ, max (a * υ) (b * υ) ≤ max (a' * υ) (b' * υ) + δ * |υ| + c) : a' ≤ a + δ ∧ b ≤ b' + δ := by
  constructor <;> refine sub_nonpos.1 (nonpos_of_bounded (c := c) fun υ p => ?_) <;> have k := mul_le_mul_of_nonneg_right l p
  · have := le_of_max_le_left (h (-υ)); rw [abs_neg, abs_of_nonneg p, max_eq_left (by linarith)] at this; linarith
  · have := le_of_max_le_right (h υ); rw [abs_of_nonneg p, max_eq_right k] at this; linarith

theorem HasEnds.compare (h : HasEnds u a b) (k : HasEnds v a' b') {p} (l : ∀ υ, u (p, υ) ≤ v (p, υ) + δ * |υ| + c) : a' ≤ a + δ ∧ b ≤ b' + δ := by
  have (ε) (z : 0 < ε) : a' ≤ a + (δ + ε) ∧ b ≤ b' + (δ + ε) := by
    obtain ⟨⟨M, x⟩, N, y⟩ := And.intro (h.near _ (half_pos z)) (k.near _ (half_pos z))
    exact ends_le (c := c + (M + N) * majorant p) k.le fun υ => by linarith [l υ, (abs_le.1 (x (p, υ))).1, le_of_abs_le (y (p, υ))]
  constructor <;> exact le_of_forall_pos_le_add fun ε z => by linarith [this ε z]

theorem exists_ends (h : IsConvex u) : ∃ a : ℝ × ℝ, HasEnds u a.1 a.2 := by
  have (ε : Ioi (0 : ℝ)) : ∃ a b M, a ≤ b ∧ ∀ x, |u x - max (a * x.2) (b * x.2)| ≤ ε * |x.2| + M * majorant x.1 := by
    obtain ⟨ι, _, _, A, s, c, h⟩ := exists_net h ε ε.2
    choose M m using fun i => (c i).exists_size
    obtain ⟨⟨i, a⟩, ⟨j, b⟩, N, l⟩ := And.intro (Finite.exists_min s) (And.intro (Finite.exists_max s) (Finite.exists_le M))
    replace m i p := abs_le.1 (((m i).mono (l i)).abs_le p)
    simp only [majorant_eq] at h
    refine ⟨s i, s j, N + ε, a j, fun x => abs_sub_le_iff.2 ⟨(h.ge x).elim fun k l => ?_, sub_le_iff_le_add.2 (max_le ?_ ?_)⟩⟩
    · have : s k * x.2 ≤ max (s i * x.2) (s j * x.2) := le_max_iff.2 ((le_total x.2 0).imp (mul_le_mul_of_nonpos_right (a k)) (mul_le_mul_of_nonneg_right (b k)))
      linarith [(m k x.1).2]
    exacts [by linarith [h.le i x, (m i x.1).1], by linarith [h.le j x, (m j x.1).1]]
  choose a b M l k using this
  obtain ⟨p⟩ := Divisors.nonempty P
  have e ε δ := ends_le (a := a ε) (b := b ε) (δ := ε.1 + δ) (c := (M ε + M δ) * majorant p) (l δ) fun υ => by
    linarith [(abs_le.1 (k ε (p, υ))).1, le_of_abs_le (k δ (p, υ))]
  have lim (f : Ioi (0 : ℝ) → ℝ) (h : ∀ ε δ, f ε - ε ≤ f δ + δ) : ∃ y, ∀ ε, |f ε - y| ≤ ε := ⟨⨆ ε, f ε - ε, fun ε =>
    abs_le.2 ⟨by linarith [ciSup_le (h · ε)], by linarith [le_ciSup ⟨_, forall_mem_range.2 (h · ε)⟩ ε]⟩⟩
  obtain ⟨⟨α, x⟩, β, y⟩ := And.intro (lim a fun ε δ => by linarith [e δ ε]) (lim b fun ε δ => by linarith [e ε δ])
  refine ⟨(α, β), le_of_forall_pos_le_add fun ε z => ?_, fun ε z => ?_⟩ <;> obtain ⟨δ, rfl⟩ : ∃ δ : Ioi (0 : ℝ), δ.1 + δ = ε := ⟨⟨_, half_pos z⟩, add_halves ε⟩
  · dsimp only; linarith [abs_le.1 (x δ), abs_le.1 (y δ), l δ]
  · exact ⟨M δ, fun q => by grw [abs_sub_le _ (max (a δ * q.2) (b δ * q.2)), k, abs_max_sub_max_le_max, ← sub_mul, ← sub_mul, abs_mul, abs_mul, x, y, max_self]; linarith⟩

def lo (u : P × ℝ → ℝ) : ℝ := (Classical.epsilon fun a : ℝ × ℝ => HasEnds u a.1 a.2).1

def hi (u : P × ℝ → ℝ) : ℝ := (Classical.epsilon fun a : ℝ × ℝ => HasEnds u a.1 a.2).2

theorem hasEnds (h : IsConvex u) : HasEnds u (lo u) (hi u) := Classical.epsilon_spec (exists_ends h)

theorem HasEnds.eq (h : HasEnds u a b) : lo u = a ∧ hi u = b := by
  have k : HasEnds u (lo u) (hi u) := Classical.epsilon_spec (p := fun a : ℝ × ℝ => HasEnds u a.1 a.2) ⟨(a, b), h⟩
  obtain ⟨p⟩ := Divisors.nonempty P
  have l υ : u (p, υ) ≤ u (p, υ) + 0 * |υ| + 0 := by simp
  constructor <;> linarith [h.compare k l, k.compare h l]

theorem HasEnds.of_le {B : P → ℝ} (c : IsConvex B) (l : a ≤ b) (h : ∀ x, |u x - max (a * x.2) (b * x.2)| ≤ B x.1) : HasEnds u a b :=
  ⟨l, fun ε z => c.exists_size.imp fun _ k x => le_add_of_nonneg_of_le (by positivity) ((h x).trans (k.le _))⟩

theorem HasEnds.proper (h : HasEnds u a b) (m : t ∈ Ioo a b) :
    ∃ η > 0, ∃ M > 0, ∀ p, u (p, 0) ≤ M * majorant p ∧ ∀ υ, η * |υ| ≤ u (p, υ) - t * υ + M * majorant p := by
  obtain ⟨η, z, l⟩ := exists_pos_mul_lt (lt_min (sub_pos.2 m.1) (sub_pos.2 m.2)) 2
  obtain ⟨M, k⟩ := h.near η z
  replace k p υ := abs_le.1 ((k (p, υ)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left M 1) (majorant_pos p).le)))
  rw [lt_min_iff] at l
  refine ⟨η, z, max M 1, by positivity, fun p => ⟨by simpa using (k p 0).2, fun υ => ?_⟩⟩
  suffices t * υ + 2 * η * |υ| ≤ max (a * υ) (b * υ) by linarith [(k p υ).1]
  exact le_max_iff.2 ((le_total υ 0).imp (fun n => by rw [abs_of_nonpos n]; nlinarith) fun n => by rw [abs_of_nonneg n]; nlinarith)

theorem HasEnds.slice_near (h : HasEnds u a b) (m : t ∈ Ioo a b) {w : P → ℝ} (big : majorant ≤ w) (z : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ v s, (∀ x, |v x - u x| ≤ δ * (w x.1 + |x.2|)) → |s - t| ≤ δ → ∀ p, |slice v s p - slice u t p| ≤ ε * w p := by
  obtain ⟨η, q, M, pos, k⟩ := h.proper m
  obtain ⟨θ, y, l⟩ := exists_pos_mul_lt z (η + 2 * M)
  wlog one : θ ≤ 1 generalizing θ
  · exact this 1 one_pos (by nlinarith) le_rfl
  filter_upwards [Ioo_mem_nhdsGT (half_pos (mul_pos y q))] with δ i v s e f p
  have x := mul_le_mul_of_nonneg_left (big p) pos.le
  have w0 := (majorant_pos p).trans_le (big p)
  refine (abs_iInf_sub (M := M * w p) (c := θ * η * w p) (fun υ => by linarith [(k p).2 υ]) (by linarith [(k p).1]) q.le ⟨y.le, one⟩ fun υ => ?_).trans (by nlinarith)
  grw [sub_sub_sub_comm, abs_sub, e, ← sub_mul, abs_mul, f, i.2]
  linarith [mul_pos (mul_pos y q) w0]

theorem isConvex_slice (h : IsConvex u) (m : t ∈ Ioo (lo u) (hi u)) : IsConvex (slice u t) := .of_limit fun ε z => by
  obtain ⟨η, q, M, -, k⟩ := (hasEnds h).proper m
  obtain ⟨δ, near, pos, small⟩ := (((hasEnds h).slice_near m le_rfl z).and (Ioo_mem_nhdsGT q)).exists
  obtain ⟨ι, _, _, A, s, c, net⟩ := exists_net h δ pos
  have side (e : ℝ) (one : |e| = 1) : ∃ i, 0 < e * (s i - t) := by
    by_contra! n
    obtain ⟨p⟩ := Divisors.nonempty P
    obtain ⟨N, l⟩ := Finite.exists_le (A · p)
    refine small.not_ge (sub_nonpos.1 (nonpos_of_bounded (c := N + (M + δ) * majorant p) fun υ y => (net.ge (p, e * υ)).elim fun i a => ?_))
    have b := (k p).2 (e * υ)
    simp only [majorant_eq, abs_mul, one, abs_of_nonneg y] at a b
    nlinarith [l i, mul_nonpos_of_nonpos_of_nonneg (n i) y]
  have : Nonempty {i // s i < t} := (side (-1) (by simp)).elim fun i _ => ⟨i, by linarith⟩
  have : Nonempty {i // t ≤ s i} := (side 1 (by simp)).elim fun i _ => ⟨i, by linarith⟩
  let B p := Finset.univ.sup' Finset.univ_nonempty fun i : {i // s i < t} × {i // t ≤ s i} => ((s i.2 - t) * A i.1 p + (t - s i.1) * A i.2 p) / (s i.2 - s i.1)
  refine ⟨B, .sup' _ fun i _ => (((c _).const_mul (sub_nonneg.2 i.2.2)).add ((c _).const_mul (sub_pos.2 i.1.2).le)).div_const (by linarith [i.1.2, i.2.2]), .symm ?_⟩
  refine slice_eq (A := B) (fun p υ => le_sub_iff_add_le.1 (Finset.sup'_le _ _ fun (i, j) _ => ?_)) (fun p => ?_) ▸ near _ t net.abs_le (by simp [pos.le])
  · have l i := Finset.le_sup' (fun i => A i p + s i * υ) (Finset.mem_univ i)
    exact (div_le_iff₀ (by linarith [i.2, j.2])).2 (by dsimp only; nlinarith [l i, l j, i.2, j.2])
  obtain ⟨i, l⟩ := Finite.exists_max fun i : {i // s i < t} => (A i p - B p) / (t - s i)
  have e := div_mul_cancel₀ (A i p - B p) (sub_pos.2 i.2).ne'
  generalize (A i p - B p) / _ = υ at l e
  refine ⟨υ, Finset.sup'_le _ _ fun j _ => ?_⟩
  obtain n | n := lt_or_ge (s j) t
  · linarith [(div_le_iff₀ (sub_pos.2 n)).1 (l ⟨j, n⟩)]
  have : ((s j - t) * A i p + (t - s i) * A j p) / (s j - s i) ≤ B p := Finset.le_sup'_of_le _ (Finset.mem_univ (i, ⟨j, n⟩)) le_rfl
  rw [div_le_iff₀ (by linarith [i.2]), ← eq_sub_iff_add_eq.1 e] at this
  exact le_of_mul_le_mul_left (by dsimp only; linarith) (sub_pos.2 i.2)

end FormsAsCovers.Summit.Line
