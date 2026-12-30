import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Semistability.LowSlopeSubspaces

noncomputable section

namespace FormsAsCovers.Summit.Products

open Row

variable {L L' L'' : Type*} [Row L] [Row L'] [Row L''] {θ : Weight} {P Q N : L} {S : L → L'} {T : L → L''} {κ U u v h c e τ δ : ℝ}

def Weight.drop (θ : Weight) (P Q : L) (u : ℝ) : ℝ := (θ.add u).val P - (θ.add u).least P Q

namespace Weight

theorem le_drop (θ : Weight) (a : P ≤ N) (b : N ≤ Q) (u : ℝ) : θ.val P - θ.val N + u * (len N - len P) ≤ θ.drop P Q u := by
  have := (θ.add u).least_le a b
  simp only [drop, val_add] at *; linarith

theorem drop_le (l : P ≤ Q) (h : ∀ ⦃N⦄, P ≤ N → N ≤ Q → θ.val P - θ.val N + u * (len N - len P) ≤ c) : θ.drop P Q u ≤ c :=
  sub_le_comm.1 (le_least l fun N a b => by simp only [val_add]; linarith [h a b])

theorem drop_nonneg (θ : Weight) (l : P ≤ Q) (u : ℝ) : 0 ≤ θ.drop P Q u := by simpa using θ.le_drop le_rfl l u

theorem drop_mono (θ : Weight) (l : P ≤ Q) : Monotone (θ.drop P Q) :=
  fun _ v _ => drop_le l fun _ a b => by nlinarith [θ.le_drop a b v, len_mono a]

theorem drop_le_add (θ : Weight) (l : P ≤ Q) (k : u ≤ v) : θ.drop P Q v ≤ θ.drop P Q u + (v - u) * (len Q - len P) :=
  drop_le l fun _ a b => by nlinarith [θ.le_drop a b u, len_mono b]

end Weight

theorem Least.drop_le (k : Least (θ.add u) P Q N τ) : θ.drop P Q u ≤ θ.val P - θ.val N + u * (len N - len P) + τ := by
  have := (least_iff.1 k).2.2
  simp only [Weight.drop, Weight.val_add] at *; linarith

theorem IsSpan.step (s : IsSpan S) (l : P ≤ Q) (κp : 0 ≤ κ) (p : 0 ≤ h)
    (k : ∀ ⦃N τ⦄, Least (θ.add u) P Q N τ → κ * (len N - len P) - (len (S N) - len (S P)) ≤ c + τ) :
    κ * θ.drop P Q u - θ.drop (S P) (S Q) (u + h) ≤ κ * θ.drop P Q (u - h) - θ.drop (S P) (S Q) u + h * c := by
  refine le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨τ, τp, small⟩ := exists_pos_mul_lt pos (κ + h + 2)
  obtain ⟨N, n, low⟩ := exists_low (fun _ : Unit => s) (θ.add u) l τp
  obtain ⟨N', n'⟩ := exists_least (θ.add u) (s.mono l) τp
  have m := n'.sup (low ()) (s.mono n.right)
  linarith [m.drop_le, θ.le_drop m.left m.right (u + h), mul_le_mul_of_nonneg_left n.drop_le κp, mul_le_mul_of_nonneg_left (θ.le_drop n.left n.right (u - h)) κp,
    mul_le_mul_of_nonneg_left (k n) p, mul_le_mul_of_nonneg_left (len_mono (le_sup_left (a := S N) (b := N'))) p]

structure Balanced (θ : Weight) (κ : ℝ) (S : L → L') (P Q : L) (e : ℝ) : Prop where
  le : P ≤ Q
  low ⦃N : L⦄ : P ≤ N → N ≤ Q → θ.val Q - θ.val N + (len (S Q) - len (S N)) - κ * (len Q - len N) ≤ e
  first : θ.val P ≤ θ.val Q + e
  second : κ * (len Q - len P) ≤ len (S Q) - len (S P) + e

structure Capped (θ : Weight) (U : ℝ) (P Q : L) (e : ℝ) : Prop where
  low : Low (θ.add U) P Q e
  mean : θ.val P ≤ θ.val Q + e

theorem Capped.le (k : Capped θ U P Q e) (a : P ≤ N) (b : N ≤ Q) : θ.val P - θ.val N ≤ U * (len Q - len N) + 2 * e := by
  have := k.low.le a b
  simp only [Weight.val_add] at this; linarith [k.mean]

namespace Balanced

theorem nonneg (b : Balanced θ κ S P Q e) : 0 ≤ e := by simpa using b.low b.le le_rfl

theorem top (b : Balanced θ κ S P Q e) : θ.val Q ≤ θ.val P + 2 * e := by linarith [b.low le_rfl b.le, b.second]

theorem drop_le (b : Balanced θ κ S P Q e) (s : IsSpan S) (cap : Capped θ U (S P) (S Q) e) (κp : 0 ≤ κ) (Up : 0 ≤ U) (δp : 0 < δ) :
    δ * θ.drop P Q (-δ) ≤ (5 * κ + 3 * δ + 7 * U + 2) * e := by
  have ep := b.nonneg
  have rp := len_mono b.le
  refine le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨n, np, small⟩ := ((Filter.eventually_gt_atTop 0).and
    (((tendsto_const_div_atTop_nhds_zero_nat δ).mul_const (κ * (len Q - len P) + 9 * e)).eventually_le_const (u := ε) (by simpa))).exists
  obtain ⟨h, eq⟩ : ∃ h, δ / n = h := ⟨_, rfl⟩
  have p : 0 < h := eq ▸ by positivity
  have nh : n * h = δ := eq ▸ by field_simp
  let G u := κ * θ.drop P Q u - θ.drop (S P) (S Q) (u + h)
  have step {u c} (k : ∀ ⦃N τ⦄, Least (θ.add u) P Q N τ → θ.val N - θ.val P ≤ c + τ) : G u ≤ G (u - h) + h * (c + 3 * e) := by
    simpa [G] using s.step (θ := θ) (u := u) (c := c + 3 * e) b.le κp p.le fun N τ n => by linarith [k n, b.low n.left n.right, b.first, b.second]
  have neg {u} (l : u ≤ 0) := step (u := u) (c := -θ.drop P Q u) fun N τ n => by nlinarith [n.drop_le, len_mono n.left]
  have start (j : ℕ) : ∀ u ≤ 0, u ≤ j * h - |θ.l| → G u ≤ 3 * κ * e := by
    have easy {u} (l : θ.drop P Q u ≤ 3 * e) : G u ≤ 3 * κ * e := by
      simp only [G]; nlinarith [θ.drop_nonneg (s.mono b.le) (u + h)]
    induction j with
    | zero => exact fun u _ l => easy (θ.drop_le b.le fun N a _ => by push_cast at l; nlinarith [θ.le_sub a, len_mono a])
    | succ j ih =>
      refine fun u l k => (le_total (θ.drop P Q u) (3 * e)).elim easy fun big => ?_
      nlinarith [neg l, ih (u - h) (by linarith) (by push_cast at k; linarith)]
  have climb {u c} (j : ℕ) (k : ∀ v, u ≤ v → v ≤ u + j * h → G v ≤ G (v - h) + h * c) : G (u + j * h) ≤ G u + j * h * c := by
    induction j with
    | zero => simp
    | succ j ih =>
      have a := k _ (le_add_of_nonneg_right (by positivity)) le_rfl
      rw [show u + (j + 1 : ℕ) * h - h = u + j * h by push_cast; ring] at a
      push_cast at *; linarith [ih fun v a b => k v a (by linarith)]
  have one := start ⌈|θ.l| / h⌉₊ (-δ) (by linarith) (by linarith [(div_le_iff₀ p).1 (Nat.le_ceil (|θ.l| / h))])
  have two := climb (u := -δ) (c := 3 * e - θ.drop P Q (-δ)) n fun v a l => by nlinarith [neg (u := v) (by linarith), θ.drop_mono b.le a]
  have three := climb (u := 0) ⌈U / h⌉₊ fun v a _ => step (c := 2 * e) fun N τ n => by
    have := n.le b.le le_rfl
    simp only [Weight.val_add] at this; nlinarith [b.top, len_mono n.right]
  have lo := (div_le_iff₀ p).1 (Nat.le_ceil (U / h))
  have hi : ⌈U / h⌉₊ * h ≤ U + h := (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le p.le).trans_eq (by field_simp)
  generalize ⌈U / h⌉₊ * h = v at *
  rw [nh, neg_add_cancel] at two
  rw [zero_add] at three
  have d₀ := mul_le_mul_of_nonneg_left (θ.le_drop b.le le_rfl v) κp
  have d₁ : θ.drop (S P) (S Q) (v + h) ≤ (v + h) * (len (S Q) - len (S P)) + 2 * e :=
    θ.drop_le (s.mono b.le) fun N a l => by nlinarith [cap.le a l, len_mono l]
  have r : len (S Q) - len (S P) ≤ κ * (len Q - len P) + 2 * e := by linarith [b.low le_rfl b.le, b.first]
  have gv : G v = κ * θ.drop P Q v - θ.drop (S P) (S Q) (v + h) := rfl
  rw [eq] at small
  linarith [mul_le_mul_of_nonneg_left r (show 0 ≤ v + h by linarith), mul_le_mul_of_nonneg_left b.top κp, mul_le_mul_of_nonneg_left hi ep]

theorem drop_span (b : Balanced θ κ S P Q e) (t : IsSpan T) (cap : Capped θ U (T P) (T Q) e) (κp : 0 ≤ κ) (Up : 0 ≤ U) (cp : 0 ≤ c) (δp : 0 < δ) (τp : 0 < τ)
    (rows : ∀ ⦃N⦄, P ≤ N → N ≤ Q → len (T Q) - len (T N) ≤ c * (len Q - len N + (len (S Q) - len (S N)) + e)) (small : θ.drop P Q 0 + 2 * e + τ ≤ δ * u) :
    θ.drop (T P) (T Q) 0 ≤ δ * (len (T Q) - len (T P)) + U * (c * (u + κ * u + 2 * e + τ)) + 2 * e + τ := by
  obtain ⟨N, n, low⟩ := exists_low (fun _ : Unit => t) (θ.add δ) b.le τp
  have q := n.le b.le le_rfl
  simp only [Weight.val_add] at q
  have first : len Q - len N ≤ u := le_of_mul_le_mul_left (by linarith [b.top, θ.le_drop n.left n.right 0]) δp
  have last : len (S Q) - len (S N) ≤ κ * u + e + τ := by nlinarith [b.low n.left n.right, len_mono n.right]
  have row : len (T Q) - len (T N) ≤ c * (u + κ * u + 2 * e + τ) := (rows n.left n.right).trans (mul_le_mul_of_nonneg_left (by linarith) cp)
  refine θ.drop_le (t.mono b.le) fun Y a l => ?_
  have k := low () a
  have m := sup_le (t.mono n.right) l
  simp only [Weight.val_add] at k
  nlinarith [cap.le (a.trans le_sup_right) m, len_mono m, len_mono a, len_mono (le_sup_left (a := T N) (b := Y))]

end Balanced

theorem exists_balanced.{a, b, c} {C : ℝ} (Cp : 0 ≤ C) (pos : 0 < δ) : ∃ γ > 0, ∀ {L : Type a} {L' : Type b} {L'' : Type c} [Row L] [Row L'] [Row L''] {θ : Weight} {κ m : ℝ}
    {S : L → L'} {T : L → L''} {P Q : L}, 0 < m → κ ∈ Set.Icc 0 C → IsSpan S → IsSpan T → Balanced θ κ S P Q (γ * m) → Capped θ C (S P) (S Q) (γ * m) →
    Capped θ C (T P) (T Q) (γ * m) → (∀ ⦃N⦄, P ≤ N → N ≤ Q → len (T Q) - len (T N) ≤ C * (len Q - len N + (len (S Q) - len (S N)) + γ * m)) →
    len Q - len P ≤ m → len (T Q) - len (T P) ≤ m → ∀ ⦃Y⦄, T P ≤ Y → Y ≤ T Q → θ.val (T P) ≤ θ.val Y + δ * m := by
  obtain ⟨u, up, hu⟩ := exists_pos_mul_lt pos (C * C * (C + 4) + 4)
  obtain ⟨d, dp, hd⟩ : ∃ d > 0, 5 * d = u * u := ⟨u * u / 5, by positivity, by ring⟩
  obtain ⟨g, gp, hg⟩ := exists_pos_mul_lt (mul_pos dp dp) (12 * C + 3 * d + 2)
  obtain ⟨γ, γp, g₁, g₂, g₃⟩ : ∃ γ, 0 < γ ∧ γ ≤ g ∧ γ ≤ d ∧ γ ≤ u := ⟨min g (min d u), by positivity, by simp, by simp, by simp⟩
  refine ⟨γ, γp, fun {L L' L'' _ _ _ θ κ m S T P Q} mp k s t b cs ct rows r₀ r₁ Y a l => ?_⟩
  obtain ⟨κp, κC⟩ := k
  have one : θ.drop P Q (-d) ≤ d * m := le_of_mul_le_mul_left ((b.drop_le s cs κp Cp dp).trans <|
    calc _ ≤ (12 * C + 3 * d + 2) * (g * m) := mul_le_mul (by linarith) (by gcongr) (by positivity) (by positivity)
      _ ≤ _ := by nlinarith) dp
  have two := b.drop_span (u := u * m) t ct κp Cp Cp up (mul_pos γp mp) rows (by
    rw [← mul_assoc u, ← hd]; nlinarith [θ.drop_le_add b.le (neg_nonpos.2 dp.le)])
  have three : θ.drop (T P) (T Q) 0 ≤ u * m + C * (C * (u * m + C * (u * m) + 2 * (u * m) + u * m)) + 2 * (u * m) + u * m := two.trans (by gcongr)
  linarith [θ.le_drop a l 0, mul_lt_mul_of_pos_right hu mp]

end FormsAsCovers.Summit.Products
