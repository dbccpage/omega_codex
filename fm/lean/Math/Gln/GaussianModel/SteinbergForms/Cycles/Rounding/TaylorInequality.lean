import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.Persistence

noncomputable section

namespace SteinbergForms.Round
open CategoryTheory Cx Filter Topology Theory Matrix
open scoped NNReal

variable {σ : Type} {𝔅 : Bundles σ} {F G : Cx 𝔅} {K : Theory 𝔅} {w w' m T ε : ℝ} {N : ℝ≥0} {n c i j : ℕ}

abbrev Grid.one (x : Grid 𝔅 w) : Sec 𝔅 w 1 := x.corner 1 1 (by simp)

namespace Theory

def wides (K : Theory 𝔅) (s : Sec 𝔅 w 1) : ℕ → Theory 𝔅
  | 0 => K
  | r + 1 => (K.wides s r).wide s

theorem wides_tensor (s : Sec 𝔅 w 1) (r Z) : (K.tensor Z).wides s r = (K.wides s r).tensor Z := by induction r <;> simp [wides, *]
@[simp] theorem smul_wides (s : Sec 𝔅 w 1) (r) (c : ℝ≥0) : (c • K).wides s r = c • K.wides s r := by induction r <;> simp [wides, *]
@[simp] theorem tw_wides (s : Sec 𝔅 w 1) (r j t) : (K.tw j t).wides s r = (K.wides s r).tw j t := wides_tensor ..
theorem wide_wides (s : Sec 𝔅 w 1) (r) (t : Sec 𝔅 w' N) : (K.wide t).wides s r = (K.wides s r).wide t := by simp [wide, cut, wides_tensor]

theorem Dim.wides (d : K.Dim n) (s : Sec 𝔅 w 1) : ∀ r, (K.wides s r).Dim n := Nat.rec d fun _ i => i.wide s

theorem Nil.wides {s : Sec 𝔅 w 1} : ∀ {n r}, Nil s (n + r) K → Nil s n (K.wides s r)
  | _, 0, h => h
  | n, r + 1, h => ((Cuts.refl (wides (n := n + 1) (r := r) (by rwa [add_right_comm]))).tw _ _).smul _

theorem Nil.small_wides {s : Sec 𝔅 (η i) 1} (h : Nil s n K) (r) (b : K.Small F (c + r * (reach n + 1)) m) : (K.wides s r).Small F c (cost n ^ r * m) := by
  induction r generalizing K m with
  | zero => simpa [Theory.wides] using b
  | succ r i => rw [Theory.wides, ← wide_wides, pow_succ, mul_assoc]; exact i (h.wide s) (h.small_wide (b.mono (by linarith)))

theorem exists_wider (l : i ≤ j) (t : Sec 𝔅 (η j) 1) : ∃ u : Sec 𝔅 (η i) 1, ∀ s : Sec 𝔅 (η i) 1, s.Beats u → ∀ {K : Theory 𝔅} {F n m}, K.Dim n →
    (K.wide t).Small F (reach n + 3) m → (K.wide s).h F ≤ (K.wide t).h F + η i * (cost n * m) := by
  obtain ⟨k, e⟩ := exists_mul_η l
  obtain ⟨u, o⟩ : ∃ u : Sec 𝔅 (η i) 1, ∀ K : Theory 𝔅, K.cut u = K.cut (t.pow k) :=
    (fun w N (a : k * η j = w) (b : 1 ^ k = N) => show ∃ u : Sec 𝔅 w N, ∀ K : Theory 𝔅, K.cut u = K.cut (t.pow k) by subst a b; exact ⟨_, fun _ => rfl⟩)
      _ _ e (one_pow k)
  refine ⟨u, fun s g K F n m d b => ?_⟩
  have p := η_pos j; have := b.nonneg
  have a (r : ℕ) (l : r ≤ k) : ((K.wide t).tw 0 (-(r * η j))).h F ≤ (K.wide t).h F + r * η j * (cost n * m) := by
    induction r with
    | zero => simp
    | succ r h =>
      have := (((d.wide t).tw _ _).lipschitz (b.tw 0 (t := -(r * η j)) 1 (by
        rw [abs_neg, abs_of_nonneg (by positivity)]; grw [show r ≤ k by omega, e, η_le]; simp)) j).2 (𝟙 F)
      rw [tw_tw, ← neg_add, add_zero] at this; rw [Nat.cast_succ, add_one_mul]; linarith [h (by omega)]
  have z := (K.wide t).nonneg (𝟙 F)
  rw [Theory.h, wide_ρ _ _ (η_pos i), div_le_iff₀' (η_pos i), ← tw_cut]
  grw [show ρ _ (𝟙 F) ≤ _ from g.cut (K.tw (-1) (-η i)) F, o, h_cut_pow _ t le_rfl (m := η j * ((K.wide t).h F + k * η j * (cost n * m))) (by positivity)]
  · simp [← e, mul_assoc]
  intro r u
  have := a (k - (r + 1)) (by omega)
  nth_grw 2 [Nat.sub_le] at this
  grw [← this]; apply le_of_eq; simp [wide, Theory.h, p.le, p.ne', Nat.cast_sub u, ← e]; congr 2; ring

variable [𝔅.Perfect]

theorem conv_zero : ∃ t : ∀ v : Stage 𝔅, Sec 𝔅 (η v.1) 1, (∀ v s, v.2.Beats s → (t v).Beats s) ∧ ∀ (K : Theory 𝔅) [K.Tame], Conv (K.wide <| t ·) (K.D 0) := by
  have (v : Stage 𝔅) (N) (e : shape 0 v.1 = N) : ∃ t : Sec 𝔅 (η v.1) N, (∀ s, v.2.Beats s → t.Beats s) ∧ ∀ K : Theory 𝔅, K.wide t = K.wide (v.sec 0) := by
    subst e; exact ⟨v.sec 0, fun s h => by unfold Stage.sec; apply h, fun _ => rfl⟩
  choose t a b using fun v => this v 1 (by simp [shape])
  exact ⟨t, a, fun K _ => by simpa only [b] using K.conv 0⟩

theorem Dim.wides_le (d : K.Dim n) (r i) (b : K.Small F (reach n + 3 + r * (reach n + 1)) m) (z : 0 < ε) :
    ∀ᶠ x : Grid 𝔅 (η i) in generic, (K.wides x.one r).h F ≤ (K.IteratedDerivative (.replicate r 0)).h F + η i * (r * cost n ^ (r + 1) * m) + ε := by
  induction r generalizing K m ε with
  | zero => simp [Theory.wides, z.le]
  | succ r h =>
    have := d.tame
    obtain ⟨t, g, c⟩ := conv_zero (𝔅 := 𝔅)
    choose s k using fun i => d.exists (η_pos i).le
    obtain ⟨v, l, e, o⟩ := ((tendsto_stages.eventually_ge_atTop i).and (((c (K.IteratedDerivative (.replicate r 0)) (𝟙 F)).eventually_le_const
      (lt_add_of_pos_right _ (half_pos z))).and (eventually_stages (p := fun v => v.2.Beats (s v.1)) (.of_forall fun i => (s i).eventually_generic_beats)))).exists
    obtain ⟨u, a⟩ := exists_wider l (t v)
    replace b := ((k _).beats (g _ _ o)).small_wide (c := reach n + 3 + r * (reach n + 1)) (b.mono (by linarith))
    filter_upwards [h (d.wide _) b (half_pos z), u.eventually_generic_beats, (s i).eventually_generic_beats] with x h p q
    have := a x.one (p _ _ _) (d.wides x.one r) (wide_wides x.one r (t v) ▸ (((k i).beats (q 1 1 (by simp))).wide _).small_wides r b)
    rw [wide_wides, iteratedDerivative_wide] at h
    grw [Theory.wides, this, h, show Theory.h _ F ≤ _ from e, List.replicate_succ, iteratedDerivative_cons]; apply le_of_eq; push_cast; ring

theorem Dim.le_wides (d : K.Dim n) (r) {s : ∀ i, Sec 𝔅 (η i) 1} (k : ∀ i, Nil (s i) n K) (z : 0 < ε) :
    ∀ᶠ i in atTop, (K.IteratedDerivative (.replicate r 0)).h F < (K.wides (s i) r).h F + ε := by
  induction r generalizing K ε with
  | zero => simp [Theory.wides, z]
  | succ r h =>
    have := d.tame
    obtain ⟨t, g, c⟩ := conv_zero (𝔅 := 𝔅)
    obtain ⟨m, b⟩ := d.exists_small F (reach n + 3 + (r + 1) * (reach n + 1))
    choose u a using fun i j (l : i ≤ j) => exists_wider l (s j)
    have y : 0 < ε / 3 := by positivity
    obtain ⟨v, l, e, o⟩ := ((tendsto_stages.eventually (eventually_η (cost n * (cost n ^ (r + 1) * m)) y)).and
      (((c (K.IteratedDerivative (.replicate r 0)) (𝟙 F)).eventually_const_le (sub_lt_self _ y)).and (eventually_stages (p := fun v => ∀ j l, v.2.Beats (u v.1 j l))
        (.of_forall fun i => eventually_countable_forall.2 fun j => eventually_countable_forall.2 fun l => (u i j l).eventually_generic_beats)))).exists
    filter_upwards [h (d.wide (t v)) (fun i => (k i).wide _) y, eventually_ge_atTop v.1] with j h p
    have := a _ _ p _ (g _ _ (o j p)) (d.wides (s j) r) ((k j).small_wides (r + 1) b)
    rw [wide_wides, iteratedDerivative_wide] at h
    rw [Theory.wides, List.replicate_succ, iteratedDerivative_cons]; linarith

theorem Dim.tendsto_wides (d : K.Dim n) (r F) : Tendsto (fun v : Stage 𝔅 => (K.wides v.2.one r).h F) stages.1 (𝓝 ((K.IteratedDerivative (.replicate r 0)).h F)) := by
  refine tendsto_order.2 ⟨fun a l => eventually_stages ?_, fun a l => eventually_stages ?_⟩
  · have (i : ℕ) : ∃ s : Sec 𝔅 (η i) 1, Nil s n K ∧ (a < (K.wides s r).h F → ∀ t : Sec 𝔅 (η i) 1, Nil t n K → a < (K.wides t r).h F) := by
      have := d.exists (η_pos i).le; grind
    choose s k h using this
    exact (d.le_wides (F := F) r k (sub_pos.2 l)).mono fun i u => (s i).eventually_generic_beats.mono fun x g => h i (by linarith) _ ((k i).beats (g _ _ _))
  · obtain ⟨m, b⟩ := d.exists_small F (reach n + 3 + r * (reach n + 1))
    have z := half_pos (sub_pos.2 l)
    exact (eventually_η (r * cost n ^ (r + 1) * m) z).mono fun i u => (d.wides_le r i b z).mono fun x v => v.trans_lt (by linarith)

end Theory

structure Layers (s : Sec 𝔅 w 1) (T : ℝ) where
  Z : Cx 𝔅
  wt : Z.ι → ℕ
  sorted : Z.Sorted (wt ·)
  le (K : Theory 𝔅) {F G : Cx 𝔅} (f : F ⟶ G) : K.ρ f ≤ (K.tensor Z).ρ f
  part (K : Theory 𝔅) {F G : Cx 𝔅} (f : F ⟶ G) (r : ℕ) : (K.tensor (sorted.part r (r + 1))).ρ f ≤ T ^ r * ((K.wides s r).tw 0 T).ρ f

theorem Theory.tensor_sum_le (K : Theory 𝔅) (A B : Cx 𝔅) (f : F ⟶ G) : (K.tensor (A.sum B)).ρ f ≤ (K.tensor A).ρ f + (K.tensor B).ρ f := by
  rw [tensor_ρ, show 𝟙 (A.sum B) = desc (lift (𝟙 _) 0) (lift 0 (𝟙 _)) by ext (i | i) (j | j) <;> simp [one_apply]]
  grw [K.comm, desc_le₁, ← K.comm f, ← K.comm f, le_tensor_source, le_tensor_source]

theorem Cx.Sorted.exists_tensor {Z A C : Cx 𝔅} {wt : Z.ι → ℕ} (s : Z.Sorted (wt ·)) (δ : Cocycle C A) :
    ∃ (w : _ → ℕ) (S : (Z ⊠ glue δ).Sorted (w ·)), ∀ (K : Theory 𝔅) r,
      K.tensor ((s.part r (r + 1) ⊠ C).sum (s.part (r - 1) r ⊠ A)) = K.tensor (S.part r (r + 1)) := by
  have S : (Z ⊠ glue δ).Sorted fun i => (wt i.1 + i.2.elim (fun _ => 1) fun _ => 0 : ℕ) := by
    rintro ⟨i, a | a⟩ ⟨j, b | b⟩ <;> have := s i j <;> by_cases e : i = j <;> by_cases z : Z.d i j = 0 <;> simp_all [sgn]
  have e {a b} (i j : (s.part a b).ι) : (s.part a b).sgn i j = Z.sgn i j := by simp only [sgn, diagonal_apply, Subtype.ext_iff]
  refine ⟨_, S, fun K r => K.tensor_within (a := Sum.elim (fun i => ⟨(i.1, .inr i.2), i.1.2⟩) fun i =>
    ⟨(i.1, .inl i.2), by have := i.1.2; dsimp at this ⊢; omega⟩) ⟨?_, Sum.rec (fun _ => rfl) fun _ => rfl, Sum.rec (fun _ => rfl) fun _ => rfl, ?_⟩ ?_⟩
  · refine .of_comp (f := Subtype.val) ?_; rintro (i | i) (j | j) <;> simp [Prod.ext_iff, Subtype.val_inj]
  · have n (i : (s.part (r - 1) r).ι) (j : (s.part r (r + 1)).ι) : Z.sgn i j = 0 := diagonal_apply_ne _ fun e => (e ▸ i.2.2 : (wt j : ℤ) < r).not_ge j.2.1
    rintro (i | i) (j | j) <;> simp [e, n, one_apply]
  · rintro ⟨⟨i, a | a⟩, h⟩; exacts [⟨.inr (⟨i, by dsimp at h ⊢; omega⟩, a), rfl⟩, ⟨.inl (⟨i, h⟩, a), rfl⟩]

theorem Sec.layers (s : Sec 𝔅 w 1) (o : Fintype.card s.B.ι = 1) (p : 0 < w) (k : ℕ) : Nonempty (Layers s (k * w)) := by
  induction k with
  | zero =>
    have S : 𝔅.unit.Sorted fun _ => (0 : ℕ) := fun _ _ _ => le_rfl
    refine ⟨𝔅.unit, fun _ => 0, S, by simp, fun K _ _ f r => ?_⟩
    obtain _ | r := r
    · rw [tensor_part _ _ (by simp)]; simp [wides]
    · rw [tensor_empty _ ⟨fun i => by have := i.2; simp at this; omega⟩]; simp
  | succ k L =>
    obtain ⟨L⟩ := L
    have one : (1 : Matrix s.A.ι s.A.ι _) ∈ maps s.A s.A 0 := one_maps _
    let δ : Cocycle s.B ((cone s.x).shift (-1)) := ⟨fromRows 1 0, (fibre (toMappingCone s.x)).mem, (fibre (toMappingCone s.x)).comm⟩
    obtain ⟨wt, S, W⟩ := L.sorted.exists_tensor δ
    refine ⟨_, wt, S, fun K _ _ f => ?_, fun K _ _ f r => ?_⟩
    · grw [tensor_tensor, ← L.le]
      let a : s.A ⟶ glue δ := hom (fromRows (fromRows 0 1) (mat s.x)) (by
        rintro ((i | i) | i) j; exacts [zero_mem _, Bundles.When.mono (one i j) (by simp), mat_maps s.x i j])
        (by ext ((i | i) | i) j <;> blocks [δ, s.source.d, s.target.d])
      let b : glue δ ⟶ s.A := hom (fromCols (fromCols 0 1) 0) (by
        rintro i ((j | j) | j); exacts [zero_mem _, Bundles.When.mono (one i j) (by simp), zero_mem _]) (by blocks [δ, s.source.d])
      simpa [ρ_source, o, tensor_ρ] using K.le_of_eq₂ f (x := 𝟙 _) (y := 𝟙 _) a b (by ext1; blocks [a, b])
    grw [← W, tensor_sum_le, tensor_tensor, tensor_tensor, L.part]
    rw [show ((k + 1 : ℕ) : ℝ) * w = w + k * w by push_cast; ring]
    obtain _ | r := r
    · rw [tensor_empty _ ⟨fun i => by have := i.2; simp at this; omega⟩]; simp [tensor_target, o]
    have e : K.tensor ((cone s.x).shift (-1)) = w.toNNReal • (K.wide s).tw 0 w := by simp [wide, cut, o, p]
    rw [Nat.cast_succ, add_sub_cancel_right]; grw [L.part, e]
    simp [tensor_target, o, wide_wides, wides, tw_wide, p.le, ← mul_assoc, ← add_mul]
    gcongr ?_ * _; simp
    rw [_root_.pow_succ, _root_.pow_succ, ← mul_add, add_comm]; gcongr; linarith

theorem System.taylor [𝔅.Perfect] {Φ : System 𝔅} (d : K.Dim n) (h : ∀ r < n, Φ.Bound (K.IteratedDerivative (.replicate r 0)) m ∧ Φ.Bound ((K.IteratedDerivative (.replicate r 0)).tw 1 0) m)
    (T : ℕ) : Φ.Bound (K.tw 0 (-T)) (∑ r ∈ .range n, T ^ r * (2 * m)) := by
  have := d.tame
  have mid {w} {s : Sec 𝔅 w 1} (L : Layers s T) (r : ℕ) {F G H : Cx 𝔅} (f : F ⟶ G) (g : G ⟶ H) :
      ((K.tw 0 (-T)).tensor (L.sorted.part 0 (r + 1 : ℕ))).ρ (f ≫ g) ≤ ((K.tw 0 (-T)).tensor (L.sorted.part 0 r)).ρ f + T ^ r * (K.wides s r).ρ g := by
    rw [Nat.cast_succ]; grw [((K.tw 0 (-T)).tri (L.sorted.extension (b := r) (by omega) (by omega))).snd f g, L.part]; simp
  have key (r) (l : r ≤ n) (i) : ∀ ε > 0, ∃ j f, Φ.Step i j f ∧ ∀ᶠ v : Stage 𝔅 in stages.1, ∀ L : Layers v.2.one T,
      ((K.tw 0 (-T)).tensor (L.sorted.part 0 r)).ρ f ≤ ∑ r ∈ .range r, T ^ r * (2 * m) + ε := by
    induction r with
    | zero => exact fun ε z => ⟨i, _, Φ.id i, .of_forall fun _ L => by rw [tensor_empty _ ⟨fun i => by have := i.2; omega⟩]; simp [z.le]⟩
    | succ r k =>
      intro ε z
      obtain ⟨θ, z, u⟩ := exists_pos_mul_lt z (3 * T ^ r + 1 : ℝ)
      obtain ⟨j, f, a, k⟩ := k (by omega) θ z
      obtain ⟨j₁, g, b, x⟩ := (h r l).1 j θ z
      obtain ⟨j₂, g', c, y⟩ := (h r l).2 j₁ θ z
      refine ⟨_, _, Φ.comp a (Φ.comp b c), ?_⟩
      filter_upwards [k, (((d.tendsto_wides r (Φ.obj j₂)).add ((d.tw 1 0).tendsto_wides r (Φ.obj j))).sub (d.tendsto_wides r (cone (g ≫ g')))).eventually_le_const
        (lt_add_of_pos_right _ z)] with v k t L
      simp only [h_cone, tw_wides, iteratedDerivative_tw] at t
      grw [← le_left _ g g'] at x; grw [← le_right _ g] at y
      grw [mid, k, show (K.wides v.2.one r).ρ (g ≫ g') ≤ 2 * m + 3 * θ by linarith [((K.wides v.2.one r).tw 1 0).nonneg (g ≫ g')], Finset.sum_range_succ]
      linarith
  intro i ε z
  obtain ⟨j, f, s, k⟩ := key n le_rfl i ε z
  obtain ⟨v, k, o⟩ := (k.and (eventually_stages (p := fun v => Nil v.2.one n K) (.of_forall fun i =>
    have ⟨s, k⟩ := d.exists (η_pos i).le; s.eventually_generic_beats.mono fun x g => k.beats (g _ _ _)))).exists
  have L := v.2.one.layers rfl (η_pos _) (T * 2 ^ v.1)
  rw [Nat.cast_mul, mul_assoc, mul_η, mul_one] at L
  obtain ⟨L⟩ := L
  obtain ⟨r, u⟩ := Finite.exists_le L.wt
  refine ⟨j, f, s, ?_⟩
  grw [← k L, L.le, ← tensor_part _ L.sorted (a := 0) (b := (n + (r + 1) : ℕ)) fun i => by have := u i; omega]
  have zero : ∀ r, Nil v.2.one 0 (K.wides v.2.one (n + r)) := Nat.rec (Nil.wides (by simpa)) fun _ h => h.wide _
  induction r + 1 with
  | zero => rfl
  | succ r h => have := mid L (n + r) f (𝟙 _); grw [Category.comp_id, show ρ _ (𝟙 _) ≤ 0 from zero r _, h, mul_zero, add_zero] at this; exact this

end SteinbergForms.Round
