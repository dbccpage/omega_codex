import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.SecondSlices.StepBetweenCuts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.SecondSlices.AlmostOptimalCuts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.SecondSlices.TransferComposition

namespace FormsAsCovers.Summit.Products.Lat.Second

open Grand.Limit Stage Finset Flight

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {K : Rounding F.first} {K' : Rounding F.second}
  {E E' : Stage F} {g : Point} {I J : (K.on (K'.on E)).Part} {𝓢 : Profiles} {C Λ γ : ℝ}

local notation "𝐟" => Dir.by Dir.two 1

theorem slice_all {α : Type} {Q} {R : α → 𝓢.Ψ → Prop} (h : 𝓢.Slice (1 / 2) Q) (s : Finset α)
    (k : ∀ i ∈ s, ∀ Q', 𝓢.Slice (1 / 2) Q' → (∀ ψ, Q' ψ → Q ψ) → 𝓢.Slice (1 / 2) fun ψ => Q' ψ ∧ R i ψ) : 𝓢.Slice (1 / 2) fun ψ => Q ψ ∧ ∀ i ∈ s, R i ψ := by
  classical
  induction s using Finset.induction with
  | empty => simpa using h
  | insert i s _ ih =>
    simp only [forall_mem_insert] at k ⊢
    exact (k.1 _ (ih k.2) fun _ => And.left).mono fun _ h => ⟨h.1.1, h.2, h.1.2⟩

theorem below_copy {Δ : Deform F} [fits : ∀ E, Δ.Fits (K.both K' E)] {c : Copy E E'} {Y} (prep : c.IsPrepared) (h : (K.both K' E).Def g I) (y : (K.both K' E').Def g Y)
    (s : Same g Y ((c.both K K').map g I)) (q) : Below Δ (K.both K' E') (K.both K' E) g q Y I :=
  have fall {g I Y} (h : (K.both K' E).Def g I) (y : (K.both K' E').Def g Y) (s : Same g Y ((c.both K K').map g I)) : Δ.φ (K.both K' E') g Y ≤ Δ.φ (K.both K' E) g I :=
    (sub_nonpos.1 ((Δ.φ_sub_le ((c.both K K').isDef h) y).trans (mul_nonpos_of_nonneg_of_nonpos zero_le_two (s.span _).le))).trans
      ((c.maps_both K K').φ_le ((prep.pow _).pow _) Δ h)
  ⟨(s.exc (.refl _)).trans (len_map _ h),
    (((s.span 𝐟).trans (Same.of ((c.both K K').span rfl rfl rfl h)).symm).exc (.refl _)).trans (len_map _ (h.span (fits E).fine rfl)), fall h y s,
    sum_le_sum fun _ _ => fall (h.span (fits _).fine (Flight.grid_flat ..)) (y.span (fits _).fine (Flight.grid_flat ..))
      ((s.span _).trans (Same.of ((c.maps_both K K').gap_copy h ..)).symm)⟩

variable (g I J) in
structure SliceStepData where
  {D : Stage F}
  c : Copy E D
  prep : c.IsPrepared
  (A B : (K.on (K'.on D)).Part)
  left : (K.both K' D).Def g A
  right : (K.both K' D).Def g B
  le : A ≤ B
  lower : Same g A ((c.both K K').map g I)
  upper : Same g B ((c.both K K').map g J)

variable (K K') in
def Treats (Δ : 𝓢.Ψ → Deform F) [∀ ψ E, (Δ ψ).Fits (K.both K' E)] (g : Point) (q : ℕ) (l Λ γ β : ℝ) (v : 𝓢.Ψ → ∀ W : Stage F, W.Part → ℝ) : Prop :=
  ∀ ⦃E M κ A B m Q⦄, κ ∈ Set.Icc Λ⁻¹ Λ → 0 < m → 𝓢.Slice (1 / 2) Q → (∀ ψ, Q ψ → (Δ ψ).Ready (K.both K' E) g q M l κ A B m (γ * m) ∧
    ∀ ⦃E'⦄ (c : Copy E E'), c.IsPrepared → (Δ ψ).Ready (K.both K' E') g q M l κ ((c.both K K').map g A) ((c.both K K').map g B) m (γ * m)) →
      𝓢.Slice (1 / 2) fun ψ => Q ψ ∧ |v ψ _ B - v ψ _ A| ≤ β * m

set_option maxHeartbeats 600000 in
variable (K K') in
theorem exists_slice_bound_of_tight (Cp : 0 ≤ C) (big : 1 ≤ Λ) (γp : 0 < γ) : ∃ δ > 0, ∀ {Δ : 𝓢.Ψ → Deform F} [∀ ψ E, (Δ ψ).Fits (K.both K' E)] {g q l β v E I J s Q B},
    Treats K K' Δ g q l Λ γ β v → (∀ ψ, bulk d ((Δ ψ).C 1) = B) → (∀ E ⦃g N⦄, (K.both K' E).Def g N → 𝓢.Concave fun ψ => (Δ ψ).φ (K.both K' E) g N) →
      (∀ ψ E, ∀ κ ∈ Set.Icc Λ⁻¹ Λ, (Δ ψ).Ranges (K.both K' E) q C l κ) → l ≤ 2 * (d + 1 : ℝ) → 0 < s → 0 ≤ β → (K.both K' E).Def g I → (K.both K' E).Def g J →
      𝓢.Slice (1 / 2) Q →
      (∀ ψ, Q ψ → ∀ ⦃E'⦄ (c : Copy E E'), c.IsPrepared → IsFirst (Δ ψ) (K.both K' E') g q Λ l ((c.both K K').map g I) ((c.both K K').map g J) s (δ * s)) →
        ∃ p : SliceStepData g I J, 𝓢.Slice (1 / 2) fun ψ => Q ψ ∧ |v ψ _ p.B - v ψ _ p.A| ≤ β * (B * (3 * s)) := by
  have Λp : 0 < Λ := by linarith
  obtain ⟨n, fine⟩ := exists_lt_nsmul γp (Λ - Λ⁻¹)
  obtain ⟨h, h0, hγ, total⟩ : ∃ h ≥ 0, h ≤ γ ∧ (n + 1) * h = Λ - Λ⁻¹ := ⟨(Λ - Λ⁻¹) / (n + 1), div_nonneg (by linarith [inv_le_one_of_one_le₀ big]) (by positivity),
    (div_le_iff₀ (by positivity)).2 (by rw [nsmul_eq_mul] at fine; linarith), mul_div_cancel₀ _ (by positivity)⟩
  obtain ⟨η, ηp, share⟩ := exists_pos_mul_lt one_pos (n + 1 : ℝ)
  obtain ⟨γ₂, γ₂p, ready⟩ := exists_ready F Cp (lt_min ηp (mul_pos γp ηp))
  obtain ⟨γ₃, γ₃p, small⟩ := exists_pos_mul_lt γ₂p (4 * n + 6)
  obtain ⟨L, L1, cuts⟩ := exists_cuts.{1} F n Λp.le γ₃p
  refine ⟨γ₃ / L, by positivity, ?_⟩
  intro Δ fits g q l β v E I J s Q B treats cost concave ranges slope sp βp left right slice tight
  let κ (i : ℕ) := Λ⁻¹ + i * h
  have mono : Monotone κ := fun i j l => by simp only [κ]; gcongr
  have last : κ (n + 1) = Λ := by simp [κ, total]
  have mem {i} (l : i ≤ n + 1) : κ i ∈ Set.Icc Λ⁻¹ Λ := ⟨le_add_of_nonneg_right (by positivity), (mono l).trans last.le⟩
  have first {ψ} (k : Q ψ) (p : SliceStepData g I J) := (tight ψ k p.c p.prep).congr p.left p.right p.le p.lower.symm p.upper.symm
  obtain ⟨ψ₀, good, -⟩ := slice.most (by norm_num)
  have r₀ := ranges ψ₀ E _ (mem le_rfl)
  have B1 : 1 ≤ B := cost ψ₀ ▸ one_le_bulk ..
  have : Nonempty (SliceStepData g I J) := let ⟨_, c, prep, _⟩ := E.exists_prepared
    have t := tight _ good c prep
    ⟨c, prep, _, _, t.left, t.right, t.le, .refl _, .refl _⟩
  obtain ⟨M, ML, one, p, Z, within, best⟩ := cuts (fun p : SliceStepData g I J => K.both K' p.D) (·.A) (·.B) Δ (κ <| ·.1 + 1) r₀.pos sp r₀.nonneg.2.1
    (fun i => Set.Icc_subset_Icc_left (by positivity) (mem (by omega))) (fun _ => concave _) slice (fun p => (first good p).1) fun p =>
      have b := below_copy (Δ := Δ ψ₀) p.prep left p.left p.lower q
      ⟨b.len, b.wide, fun ψ => (below_copy p.prep right p.right p.upper q).penalty.trans <| sum_le_sum fun b _ =>
        have k := right.span (K.isFine_both K' E) (Flight.grid_flat q 0 b)
        (le_sub_self_iff _).2 (First.φ_bot (Δ := Δ ψ) k.has).le |>.trans ((Δ ψ).φ_sub_le (.bot k.has) k)⟩
  let V (i : ℕ) := if l : i < n then Z ⟨i, l⟩ else p.B
  have inside i : Within (K.both K' p.D) g p.A p.B (V i) := by unfold V; split_ifs; exacts [within _, ⟨p.right, p.le, le_rfl⟩]
  obtain ⟨Y, zero, next⟩ : ∃ Y : ℕ → _, Y 0 = p.A ∧ ∀ i, Y (i + 1) = Y i ⊔ V i := ⟨Nat.rec p.A fun i Y => Y ⊔ V i, rfl, fun _ => rfl⟩
  have y i : Within (K.both K' p.D) g p.A p.B (Y i) := by
    induction i with
    | zero => rw [zero]; exact ⟨p.left, le_rfl, p.le⟩
    | succ i ih => rw [next]; exact ⟨ih.1.sup (inside i).1, le_sup_of_le_left ih.2, sup_le ih.3 (inside i).3⟩
  have up : Monotone Y := monotone_nat_of_le_succ fun i => le_sup_left.trans (next i).ge
  have top : V n = p.B := dite_eq_right n.lt_irrefl
  have stop : Y (n + 1) = p.B := by rw [next, top, sup_of_le_right (y n).3]
  let m i := exc g (Y (i + 1)) (Y i) + exc (g + 𝐟) ((K.both K' p.D).span 𝐟 (Y (i + 1))) ((K.both K' p.D).span 𝐟 (Y i)) + η * s
  have large i : exc g (Y (i + 1)) (Y i) + η * s ≤ m i := add_le_add (le_add_of_nonneg_right (excess_nonneg₃ ..)) le_rfl
  have mp i : 0 < m i := (add_pos_of_nonneg_of_pos (excess_nonneg₃ ..) (mul_pos ηp sp)).trans_le (large i)
  refine ⟨p, (slice_all (R := fun i ψ => |v ψ _ (Y (i + 1)) - v ψ _ (Y i)| ≤ β * (B * m i)) best (range (n + 1)) fun i lt R part sub => ?_).mono fun ψ k => ⟨k.1.1, ?_⟩⟩
  swap
  · rw [← stop, ← zero, ← sum_range_sub (v ψ _ <| Y ·)]
    refine ((abs_sum_le_sum_abs ..).trans (sum_le_sum k.2)).trans ?_
    rw [← mul_sum, ← mul_sum]
    gcongr
    rw [sum_add_distrib, sum_add_distrib, sum_excess_succ up, sum_excess_succ (Y := fun i => (K.both K' p.D).span 𝐟 (Y i)) ((Family.span_mono ..).comp up), zero, stop]
    refine (add_le_add_three ((first good p).len_le (K.isFine_both ..)) ((first good p).wide_le r₀.pos) (?_ : _ ≤ s)).trans_eq (by ring)
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right share.le sp.le
  rw [mem_range] at lt
  refine treats (M := M) (mem lt.le) (mul_pos (by linarith) (mp i)) part fun ψ k => ?_
  obtain ⟨k, cut⟩ := sub ψ k
  have main (r : SliceStepData g I J) (f : _ → _) (a : f p.A = r.A) (b : f p.B = r.B) (order : Monotone f)
      (keeps : ∀ {N}, (K.both K' p.D).Def g N → (K.both K' r.D).Def g (f N) ∧ Below (Δ ψ) (K.both K' r.D) (K.both K' p.D) g q (f N) N ∧
        ∀ {N'}, (K.both K' p.D).Def g N' → Same g (f (N ⊔ N')) (f N ⊔ f N')) :
      (Δ ψ).Ready (K.both K' r.D) g q M l (κ i) (f (Y i)) (f (Y (i + 1))) (B * m i) (γ * (B * m i)) := by
    have move {N} (w : Within (K.both K' p.D) g p.A p.B N) : Within (K.both K' r.D) g r.A r.B (f N) := ⟨(keeps w.1).1, a.ge.trans (order w.2), (order w.3).trans b.le⟩
    have t := (first k r).mono (e' := γ₃ * s / M) (by rw [div_mul_eq_mul_div]; gcongr)
    have e0 := mul_pos γ₃p sp
    have all {j} (le : j ≤ n + 1) := (t.chain (one := one) (Y := (f <| Y ·)) (Z := (f <| V ·)) mono (by simp [κ]) (fun j (lt : j < n + 1) => by
      obtain lt | rfl := Nat.lt_succ_iff_lt_or_eq.1 lt
      · rw [show V j = _ from dite_eq_left lt]
        exact (cut r (f <| Z ·) (fun i => ⟨move (within i), (keeps (within i).1).2.1⟩) ⟨j, lt⟩).mono (by linarith)
      · rw [top, b, last]; exact t.cut_right one) (move <| y ·) (zero ▸ a) (fun j => by rw [next]; exact (keeps (y j).1).2.2 (inside j).1) le).mono (e' := 3 * (γ₂ * s))
      (by linarith [mul_le_mul_of_nonneg_right (mod_cast le : (j : ℝ) ≤ n + 1) e0.le, mul_lt_mul_of_pos_right small sp, mul_pos γ₂p sp])
    have le := up (Nat.le_add_right i 1)
    obtain ⟨u, x, -⟩ := keeps (y i).1
    obtain ⟨-, z, -⟩ := keeps (y (i + 1)).1
    have len : exc g (f (Y (i + 1))) (f (Y i)) = exc g (Y (i + 1)) (Y i) := by
      rw [excess_eq_sub_of_le (u.bot_le (K.isFine_both ..)) (order le), x.len, z.len, ← excess_eq_sub_of_le ((y i).1.bot_le (K.isFine_both ..)) le]
    have out := ready (e := γ * (B * m i)) sp slope (t.mono (by gcongr; nlinarith)) (ranges ψ _ _ (mem lt.le)) (ranges ψ _ _ (mem lt)) (all lt.le) (all (j := i + 1) lt) (order le)
      (mono i.le_succ) (by
        rw [len, show κ (i + 1) - κ i = h by simp only [κ]; push_cast; ring]
        linarith [mul_le_mul_of_nonneg_left ((large i).trans (le_mul_of_one_le_left (mp i).le B1)) γp.le, mul_le_mul_of_nonneg_right (min_le_right η (γ * η)) sp.le,
          mul_le_mul_of_nonneg_right hγ (excess_nonneg₃ g (Y (i + 1)) (Y i))])
    rw [cost, len, ← Family.grow_sub _ (order le), x.wide, z.wide, Family.grow_sub _ le] at out
    exact { out with size := fun a la b lb => (out.size a la b lb).trans (by simp only [m]; gcongr; exact min_le_left ..) }
  refine ⟨main p id rfl rfl monotone_id fun n => ⟨n, ⟨rfl, rfl, le_rfl, le_rfl⟩, fun _ => .refl _⟩, fun D c prep => ?_⟩
  let t := c.both K K'
  exact main ⟨p.c.trans c, p.prep.trans c, _, _, t.isDef p.left, t.isDef p.right, t.mono g p.le,
    (same_map t p.left (Transfer.isDef _ left) p.lower).trans (same_trans _ _ left).symm,
    (same_map t p.right (Transfer.isDef _ right) p.upper).trans (same_trans _ _ right).symm⟩ (t.map g) rfl rfl (t.mono g)
    fun n => ⟨t.isDef n, below_copy prep n (t.isDef n) (.refl _) q, same_sup t n⟩

end FormsAsCovers.Summit.Products.Lat.Second
