import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Separation

noncomputable section
namespace FormsAsCovers.Blur.Diagonal.Square
open Grand GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Filter Topology
open QuaternionForms hiding red ulim
open Grand.Variety (late ev od)
open scoped ENNReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {A A' : Set (Label n)} {θ θ' ε w : ℝ} {S : Square L n} {f g σ s : S.R} {D D' : ℝ × ℝ}
  {ξ : S.Amb} {X Y : Submodule S.Λ S.Amb}

abbrev act (S : Square L n) (s : S.R) : S.Amb →ₗ[S.Λ] S.Amb := DistribSMul.toLinearMap S.Λ S.Amb s

theorem im_le (h : s ∈ S.sec D) (D') : S.im s D' ≤ S.Γ (D + D') := Submodule.map_le_iff_le_comap.2 fun _ => S.smul_mem h
theorem im_mul (f g : S.R) (D) : S.im (f * g) D = (S.im g D).map (S.act f) := by ext; simp [im, mul_smul]
theorem ne_top (h : X ≤ S.Γ D) : S.G X Y ≠ ∞ := ne_top_of_le_ne_top (S.finite D) (S.G.mono h bot_le)
theorem im_le_null (h : S.Nearly A θ 0 f) (D) : S.im f D ≤ S.null A θ := le_iSup₂_of_le f h (le_iSup (S.im f) D)
theorem null_mono (l : A' ⊆ A) (k : θ' ≤ θ) : S.null A θ ≤ S.null A' θ' := iSup₂_le fun _ h => iSup_le (im_le_null ((h.subset l).mono k le_rfl))

theorem map_null (h : g ∈ S.poly) : (S.null A θ).map (S.act g) ≤ S.null A θ := by
  conv_lhs => simp only [null, Submodule.map_iSup, ← im_mul]
  exact iSup₂_le fun _ k => iSup_le (im_le_null (k.mul_left h))

theorem IsDenom.comap_null (h : S.IsDenom D σ) : (S.null A θ).comap (S.act σ) = S.null A θ :=
  let ⟨τ, p, e⟩ := h.inv
  le_antisymm (fun ξ m => map_null p ⟨_, m, by simp [← mul_smul, e]⟩) (Submodule.map_le_iff_le_comap.1 (map_null (S.poly_mem h.mem)))

theorem ideal_le_rel : S.ideal A θ D ≤ S.rel A θ D :=
  iSup_le fun D₀ => iSup₂_le fun f m => le_inf (by simpa using im_le m.1 (D - D₀)) (im_le_null m.2 _)

theorem length_eq : S.length A θ D = (S.G (S.Γ D) (S.null A θ)).toReal := by simp [length, rel]

theorem IsDenom.len_map (h : S.IsDenom D σ) (X) : S.G (Submodule.map (S.act σ) X) (S.null A θ) = S.G X (S.null A θ) := by rw [S.G.map_left, h.comap_null]

theorem length_mono (l : A ⊆ A') (k : θ ≤ θ') (h : D ≤ D') : S.length A θ D ≤ S.length A' θ' D' := by
  have d := IsDenom.theta (S := S) (sub_nonneg.2 h)
  rw [length_eq, length_eq, ← d.len_map]
  exact ENNReal.toReal_mono (ne_top le_rfl) (S.G.mono (by simpa [im] using im_le d.mem D) (null_mono l k))

theorem length_le {a b : ℝ} (p : 0 < a) (q : 0 < b) : S.length A θ (a, b) ≤ S.vol * (a * b) ^ S.d :=
  ENNReal.toReal_le_of_le_ofReal (by have := S.vol_pos; positivity) ((S.G.anti_right bot_le).trans (S.len_eq p q).le)

theorem IsMonomial.mul (h : S.IsMonomial f) (k : S.IsMonomial g) : S.IsMonomial (f * g) :=
  ⟨fun γ => by rw [smul_mul', h.scalar, k.scalar], fun ne => by rw [← map_pow, (h.comm g).mul_pow, map_mul, map_pow, map_pow, h.root ne, k.root ne]⟩

theorem exists_common {ι : Type} (Z : Finset ι) {s : ι → S.R} {s₀ : S.R} (fix₀ : ∀ γ : 𝔖, γ • s₀ = s₀)
    (h : ∀ i ∈ Z, (∀ γ : 𝔖, γ • s i = s i) ∧ ∃ σ, S.IsDenom D σ ∧ ∃ b ∈ S.sec (D' + D), S.Nearly A θ 0 (s i * σ - s₀ * b)) :
    ∃ σ, S.IsDenom (Z.card • D) σ ∧ ∀ i ∈ Z, ∃ b ∈ S.sec (D' + Z.card • D), S.Nearly A θ 0 (s i * σ - s₀ * b) := by
  classical
  induction Z using Finset.induction with
  | empty => exact ⟨1, by simpa using .one, by simp⟩
  | insert j Z no i =>
    obtain ⟨σ, d, k⟩ := i fun i m => h i (by simp [m])
    obtain ⟨fix, τ, d', b, m, x⟩ := h j (by simp)
    obtain ⟨γ, a⟩ := exists_apart_copy τ σ
    rw [Finset.card_insert_of_notMem no, succ_nsmul]
    refine ⟨_, d.mul (d'.copy γ), (Finset.forall_mem_insert ..).2 ⟨⟨γ • b * σ, ?_, ?_⟩, fun i m => ?_⟩⟩
    · convert S.mul_mem (S.copy_mem γ m) d.mem using 2; abel
    · have := (x.copy γ).mul_right (S.poly_mem d.mem)
      rwa [smul_sub, smul_mul', fix, smul_mul', fix₀, sub_mul, mul_assoc, a.comm.eq, mul_assoc s₀] at this
    · obtain ⟨b, m, x⟩ := k i m
      exact ⟨_, add_assoc D' .. ▸ S.mul_mem m (d'.copy γ).mem, by simpa only [sub_mul, mul_assoc] using x.mul_right (S.poly_mem (d'.copy γ).mem)⟩

protected theorem IsDenom.pow (h : S.IsDenom D σ) (N : ℕ) : S.IsDenom (N • D) (σ ^ N) := by
  induction N with
  | zero => simpa using .one
  | succ N i => rw [succ_nsmul, pow_succ]; exact i.mul h

variable (S) in
def CongruentToDegree (A : Set (Label n)) (θ : ℝ) (Z : Set S.R) (D D' : ℝ × ℝ) : Prop :=
  ∃ E σ s₀, S.IsDenom E σ ∧ S.IsDenom (E + D - D') s₀ ∧ ∀ s ∈ Z, s ∈ S.sec D ∧ ∃ b ∈ S.sec D', S.Nearly A θ 0 (σ * s - s₀ * b)

theorem CongruentToDegree.len_le {Z : Set S.R} (h : S.CongruentToDegree A θ Z D D') (E) : S.G (⨆ s ∈ Z, S.im s E) (S.null A θ) ≤ S.G (S.Γ (D' + E)) (S.null A θ) := by
  obtain ⟨_, σ, s₀, d, d₀, k⟩ := h
  rw [← d.len_map, ← d₀.len_map (S.Γ _), ← S.G.sup_self (.map (S.act s₀) _)]
  refine S.G.mono_left ?_
  simp only [Submodule.map_iSup, iSup_le_iff, ← im_mul]
  rintro s m _ ⟨ξ, x, rfl⟩
  obtain ⟨-, b, mb, near⟩ := k s m
  exact Submodule.mem_sup.2 ⟨_, ⟨_, S.smul_mem mb x, rfl⟩, _, im_le_null near E ⟨ξ, x, rfl⟩, by simp [← mul_smul, ← add_smul]⟩

variable (S) in
def side (y : Bool) : S.R₁ →ₒ S.R := cond y S.fst S.snd

def bidegree (y : Bool) (a b : ℝ) : ℝ × ℝ := cond y (a, b) (b, a)

variable (S) in
structure HasMonomials : Prop where
  theta (y : Bool) : S.IsMonomial (S.side y (S.Θ 1))
  generate {w : ℝ} : 0 < w → ∃ Z : Finset S.R₁, (∀ s ∈ Z, s ∈ S.sec₁ 1 ∧ S.IsTame s ∧ ∀ y, S.IsMonomial (S.side y s)) ∧
    ∀ y (N : ℕ) a b, w * N < a → 0 < b →
      S.G (S.im (S.theta (bidegree y (w * N) 0)) (bidegree y (a + N) b)) (⨆ s ∈ Z, S.im (S.side y s ^ N) (bidegree y (a + w * N) b)) = 0

theorem side_mem {s : S.R₁} {t} (m : s ∈ S.sec₁ t) : ∀ y, S.side y s ∈ S.sec (bidegree y t 0) | true => m.1 | false => m.2
theorem IsDenom.side {s : S.R₁} {t} (m : s ∈ S.sec₁ t) (u : IsUnit s) : ∀ y, S.IsDenom (bidegree y t 0) (S.side y s) | true => .fst m u | false => .snd m u

theorem IsTame.nearly {s : S.R₁} (tame : S.IsTame s) (m : s ∈ S.sec₁ 1) (mono : ∀ y, S.IsMonomial (S.side y s)) (pw : 0 < w) (p : 0 < ε) (y : Bool) :
    ∃ θ > 0, ∃ A ∈ 𝓝 1, ∃ σ, S.IsDenom (w, w) σ ∧ ∃ g ∈ S.sec (bidegree (!y) 1 0 + (w, w)),
      S.Nearly A θ ε (S.side (!y) (S.Θ 1) * S.side y s * σ - S.side y (S.Θ 1) * g) := by
  obtain ⟨a, σ, mσ, τ, mτ, uσ, uτ, l⟩ := tame w pw (ε / 3) (by positivity)
  obtain ⟨θ, pos, near⟩ := S.congruence a (show 0 < ε / 3 by positivity)
  obtain ⟨A, nA, near⟩ := near 1
  replace near : S.Nearly A θ (ε / 3) (ev (S.side y (S.fam a)) - ev (S.side (!y) (S.fam a))) := by
    rw [translate_one] at near; rw [← map_sub]; cases y; exacts [(neg_sub _ (S.snd _) ▸ near.neg).move _, near.move _]
  replace l (y) : ‖S.side y (S.Θ 1) * ev (S.side y (S.fam a)) * od (S.side y σ) - S.side y s * S.side y τ‖ ≤ ε / 3 := by
    rw [← (S.side y).rank_map] at l; simp only [map_sub, map_mul, Variety.map_ev, Variety.map_oddEmbedding] at l; exact l
  have fix (y) (γ : 𝔖) : γ • S.side y (S.Θ 1) = S.side y (S.Θ 1) := by rw [← map_smul, S.Θ_scalar]
  obtain ⟨γ, e, apart⟩ := (Variety.evenEmbedding_apart_oddEmbedding (S.side (!y) (S.fam a)) (S.side y σ)).exists_copy (od (S.side (!y) σ))
  have l' := l !y
  rw [← rank_smul (g := γ), smul_sub, smul_mul', smul_mul', smul_mul', e, fix, (mono _).scalar] at l'
  have d₁ : S.IsDenom _ (od (S.side y σ)) := (IsDenom.side mσ uσ y).move _
  have d₂ : S.IsDenom _ (γ • od (S.side (!y) σ)) := ((IsDenom.side mσ uσ !y).move _).copy γ
  have deg : bidegree y w 0 + bidegree (!y) w 0 = (w, w) := by cases y <;> simp [bidegree]
  have Θ (y) := S.poly_mem (side_mem (S.Θ_mem zero_le_one) y)
  refine ⟨θ, pos, A, nA, _, deg ▸ (IsDenom.side mτ uτ y).mul d₂, _, S.mul_mem (side_mem m !y) ((add_comm ..).trans deg ▸ S.mul_mem (S.copy_mem γ (side_mem mτ !y)) d₁.mem), ?_⟩
  convert (((near.mul_right (S.poly_mem (d₁.mul d₂).mem)).mul_left (S.poly.mul_mem (Θ !y) (Θ y))).sub
    (((Pair.Nearly.of_norm (l y)).mul_right (S.poly_mem d₂.mem)).mul_left (Θ !y))).add (((Pair.Nearly.of_norm l').mul_right (S.poly_mem d₁.mem)).mul_left (Θ y)) using 1
  · ring
  · simp only [mul_sub, sub_mul, mul_assoc, apart.comm.eq, (Apart.of_fixed (z := S.side (!y) (S.Θ 1)) (fix y)).comm.left_comm]; abel

theorem exists_scalar_identity (h : S.HasMonomials) (pw : 0 < w) (y : Bool) : ∃ β ∈ 𝓝 (1 : Label n), ∀ θ, ∀ᶠ N : ℕ in atTop, ∃ Z : Set S.R, Z.Finite ∧
    (∀ a b, w * N < a → 0 < b → S.G (S.im (S.theta (bidegree y (w * N) 0)) (bidegree y (a + N) b)) (⨆ s ∈ Z, S.im s (bidegree y (a + w * N) b)) = 0) ∧
      ∃ D ≤ bidegree y (w * N) ((1 + w) * N), ∃ E σ s₀, (∀ f, Commute s₀ f) ∧ S.IsDenom E σ ∧ S.IsDenom (E + N • bidegree y 1 0 - D) s₀ ∧
        ∀ s ∈ Z, s ∈ S.sec (N • bidegree y 1 0) ∧ ∃ b ∈ S.sec D, S.Nearly β θ 0 (σ * s - s₀ * b) := by
  obtain ⟨Z, tame, gen⟩ := h.generate pw
  obtain ⟨δ, pδ, one, small⟩ : ∃ δ > (0 : ℝ), δ < 1 ∧ (Z.card + 2) * δ < w :=
    ((eventually_lt_nhds one_pos).and ((Continuous.tendsto (by fun_prop) 0).eventually_lt_const (by simpa))).exists_gt
  choose! θ₀ pos β nhd σ d g mg near using fun s m => (tame s m).2.1.nearly (tame s m).1 (tame s m).2.2 pδ (Real.exp_pos (-(2 / δ) - 1)) y
  refine ⟨_, (biInter_finset_mem Z).2 nhd, fun θ => ?_⟩
  filter_upwards [Z.eventually_all.2 fun s _ => tendsto_natCast_atTop_atTop.eventually_ge_atTop ((2 / δ + 1) / θ₀ s * θ),
    (tendsto_natCast_atTop_atTop.const_mul_atTop pδ).eventually_ge_atTop 1] with N large big
  have Θ := IsDenom.side (S.Θ_mem zero_le_one) (S.Θ.val_isUnit 1)
  have lo := Nat.sub_one_lt_floor ((1 - δ) * N)
  have hi := Nat.floor_le (mul_nonneg (sub_pos.2 one).le N.cast_nonneg)
  generalize ⌊(1 - δ) * N⌋₊ = j at lo hi
  have mono (s m) := (h.theta !y).mul ((tame s m).2.2 y)
  obtain ⟨τ, dτ, key⟩ := exists_common (A := ⋂ s ∈ Z, β s) (θ := θ) Z (s := fun s => (S.side (!y) (S.Θ 1) * S.side y s) ^ N) (s₀ := S.side y (S.Θ 1) ^ j)
    (D := N • (δ, δ)) (D' := N • (bidegree (!y) 1 0 + bidegree y 1 0) - j • bidegree y 1 0) (fun γ => by rw [smul_pow', (h.theta y).scalar]) fun s m => by
      rw [sub_add_eq_add_sub, ← nsmul_add]
      exact ⟨fun γ => by rw [smul_pow', (mono s m).scalar], exists_trade (mono s m) (h.theta y) (S.mul_mem (Θ _).mem (side_mem (tame s m).1 y)) (Θ y).mem (d s m)
        (by rw [add_right_comm, add_sub_cancel_right]; exact mg s m) (pos s m) pδ ((near s m).subset (Set.iInter₂_subset s m)) (large s m) hi⟩
  have := mul_le_mul_of_nonneg_right small.le N.cast_nonneg
  refine ⟨_, Z.finite_toSet.image (S.side y · ^ N), by simpa only [iSup_image, Finset.mem_coe] using gen y N,
    N • (bidegree (!y) 1 0 + bidegree y 1 0) - j • bidegree y 1 0 + Z.card • N • (δ, δ), by cases y <;> constructor <;> simp [bidegree] <;> linarith,
    _, _, S.side y (S.Θ 1) ^ j, fun f => ((h.theta y).comm f).pow_left j, dτ.mul ((Θ !y).pow N), by convert (Θ y).pow j using 1; module, Set.forall_mem_image.2 fun s m => ⟨?_, ?_⟩⟩
  · exact ((tame s m).2.2 y).tensorPow_eq_pow (fr := (exists_frame ()).choose) N ▸ tensorPow_mem_sec (side_mem (tame s m).1 y) N
  · rw [mul_assoc, ← ((h.theta !y).comm _).mul_pow, ← (((mono s m).comm τ).pow_left N).eq]; exact key s m

theorem trade (h : S.HasMonomials) (pw : 0 < w) (y : Bool) : ∃ β ∈ 𝓝 (1 : Label n), ∀ θ, ∀ᶠ N : ℕ in atTop, ∀ A ⊆ β, ∀ a b, w * N < a → 0 < b →
    S.length A θ (bidegree y (a + N) b) ≤ S.length A θ (bidegree y (a + w * N) (b + (1 + w) * N)) := by
  refine (exists_scalar_identity h (half_pos pw) y).imp fun β k => ⟨k.1, fun θ => (k.2 θ).mono fun N ⟨Z, _, gen, D, l, E, σ, s₀, _, d, d₀, t⟩ A sub a b pa pb => ?_⟩
  have pos : 0 ≤ w / 2 * N := by positivity
  have key := CongruentToDegree.len_le ⟨E, σ, s₀, d, d₀, fun s m => ⟨(t s m).1, (t s m).2.imp fun _ x => ⟨x.1, x.2.subset sub⟩⟩⟩ (bidegree y (a + w / 2 * N) b)
  replace key := ENNReal.toReal_mono (ne_top le_rfl) ((S.G.triangle ..).trans ((add_le_add (gen a b (by linarith) pb).le key).trans (zero_add _).le))
  rw [im, (IsDenom.theta (by cases y <;> simp [bidegree, Prod.le_def, pos])).len_map, ← length_eq, ← length_eq] at key
  exact key.trans (length_mono le_rfl le_rfl ((add_le_add l le_rfl).trans (by cases y <;> constructor <;> simp [bidegree] <;> linarith)))

theorem length_le_trade (h : S.HasMonomials) {c : ℝ} (big : 1 < c) (y : Bool) : ∃ β ∈ 𝓝 (1 : Label n), ∀ θ, ∃ t₀ > 0, ∀ A ⊆ β, ∀ a ≥ 0, ∀ b > 0,
    S.length A θ (bidegree y a b) ≤ S.length A θ (bidegree y t₀ (b + c * a)) := by
  obtain ⟨w, pw, one, small⟩ : ∃ w > (0 : ℝ), w < 1 ∧ 1 + w + c * w < c :=
    ((eventually_lt_nhds one_pos).and ((Continuous.tendsto (by fun_prop) 0).eventually_lt_const (by simpa))).exists_gt
  refine (trade h pw y).imp fun β k => ⟨k.1, fun θ => ?_⟩
  obtain ⟨N, step, pos⟩ := ((k.2 θ).and (eventually_gt_atTop 0)).exists
  refine ⟨w * N + N, by positivity, fun A sub a => ?_⟩
  have mono {a b a' b' : ℝ} (p : a ≤ a') (q : b ≤ b') : S.length A θ (bidegree y a b) ≤ S.length A θ (bidegree y a' b') :=
    length_mono le_rfl le_rfl (by cases y <;> simp [bidegree, p, q])
  have p : 0 < w * N := by positivity
  obtain ⟨k, l⟩ := Archimedean.arch a (mul_pos (sub_pos.2 one) (Nat.cast_pos.2 pos))
  induction k generalizing a with
  | zero => exact fun pa b _ => mono (l.trans (by rw [zero_smul]; positivity)) (by nlinarith)
  | succ k i =>
    refine fun pa b pb => (le_or_gt a (w * N + N)).elim (mono · (by nlinarith)) fun large => ?_
    refine (sub_add_cancel a N ▸ step A sub (a - N) b (by linarith) pb).trans ((i _ (by rw [succ_nsmul] at l; linarith) (by linarith) _ (by positivity)).trans (mono le_rfl ?_))
    linarith [mul_le_mul_of_nonneg_right small.le N.cast_nonneg]

theorem finite_rank (h : S.HasMonomials) : ∃ β ∈ 𝓝 (1 : Label n), ∀ θ, ∃ μ, ∀ a > 0, ∀ b > 0, S.length β θ (a, b) ≤ μ * (b + 2 * a) ^ S.d :=
  (length_le_trade h one_lt_two true).imp fun β k => ⟨k.1, fun θ => let ⟨t₀, p, l⟩ := k.2 θ
    ⟨S.vol * t₀ ^ S.d, fun a pa b pb => (l β le_rfl a pa.le b pb).trans ((length_le p (by positivity)).trans_eq (by rw [mul_pow, mul_assoc]))⟩⟩

end FormsAsCovers.Blur.Diagonal.Square
