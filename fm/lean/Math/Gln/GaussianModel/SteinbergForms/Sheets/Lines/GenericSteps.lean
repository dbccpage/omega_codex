import Gln.GaussianModel.SteinbergForms.Sheets.Lines.NeumannSeries

noncomputable section
namespace SteinbergForms.Sheets.Lines
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree SteinbergRankThree.Bop Lin.Sub
open SteinbergRankThree.Half (Cl)
open Fintype (card)

structure Design (m : ℕ) (ε : ℝ) extends Shape where
  (s η n : ℕ)
  δ : ℝ
  fill : D ≤ η * n
  thin : 61 / D ≤ 2 * δ
  small : n * (3 * m + 4) * ((m + 4) * (2 * δ)) ≤ ε

variable {m : ℕ} {ε δ : ℝ}

theorem Design.δ_pos (S : Design m ε) : 0 < S.δ := by have := S.D_pos; linarith [S.thin, show (0 : ℝ) < 61 / S.D by positivity]

def Design.depth (S : Design m ε) : ℝ := (m + 4) * (2 * S.δ) * S.β / 1536
theorem Design.depth_pos (S : Design m ε) : 0 < S.depth := by have := S.δ_pos; have := S.β_pos; unfold depth; positivity

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {Λ : Type} [Fintype Λ] {𝒦 : Ultrafilter ℕ}
  {Z : ℕ → K.Sub Unit} {M : Λ → K.Sub Unit} {pt : Λ → ℕ} {a : ℕ} {low : Prop}

theorem Tight.mul {a : Form K} (h : Tight a) (c n) : Tight (stage c n * a) := fun ε p =>
  let ⟨b, r, d⟩ := h ε p
  ⟨stage c n * b, fun k z => rank_of_eq (rank_left (r k z) (c k)) (by simp only [map_sub, mul_sub]; rfl),
    d.mono fun _ d => d.mono fun _ d k y l => Zeros.mul_le (n k) (d k y l)⟩

theorem Congruent.mul {a : Form K} {d} (h : Congruent ε d a) (o : d.On ∅) (c n) : Congruent ε d (stage c n * a) :=
  let ⟨b, r⟩ := h
  ⟨stage c n * b, fun k z l => rank_of_eq (rank_left (r k z l) (c k)) (by simp only [map_sub, mul_sub, ← (o.central _).left_comm]; rfl)⟩

namespace Shape
variable (S : Shape) (R : ∀ k, Chart (S.ToricModelIndex (σ := σ) k)) (s c : ℕ)

theorem evalAt_sub (k z) : evalAt k z (S.form K R s c 1 - freeze 0 (S.form K R s c 1)) =
    ordOp K (R k) (S.toric k s c z) - ordOp K (R k) (S.toric k s c (level k .unity)) := by
  conv_rhs => rw [← pow_one z, ← pow_one (level ..)]
  rfl

theorem tight : Tight (S.form K R s c 1) := fun ε p => by
  choose π n r h using fun k => S.exists_cutoff K (R k) s c (y := ⟨_, level_mem_integers k .unity⟩) (periodic_nodes k _) (mul_one _) p
  refine ⟨stage π n * (S.form K R s c 1 - freeze 0 (S.form K R s c 1)), fun k z => ?_, ?_⟩
  · rw [← one_sub_mul, map_mul]; exact rank_right (r k) _
  have := S.β_pos
  filter_upwards [Ioo_mem_nhdsGT (show 0 < ε * S.β / 128 by positivity)] with t ⟨t0, l⟩
  filter_upwards [eventually_ge_atTop 4] with M four k y near
  rw [map_mul, evalAt_sub]
  refine (h k (agree_cyclotomic (isPrimitiveRoot_level k) ⟨_, level_mem_integers k y⟩)).trans ?_
  grw [show ‖((Polynomial.cyclotomic (ℓ ^ k) integers).eval ⟨_, level_mem_integers k y⟩).1‖ ≤ _ from
    (congrArg norm (Polynomial.cyclotomic.eval_apply _ _ integers.subtype)).ge.trans
      (norm_cyclotomic_circle (n := ⌈M / 2⌉₊) near (by linarith [Nat.ceil_lt_add_one (a := M / 2) (by positivity)]) k)]
  rw [← Real.rpow_neg_one, ← Real.rpow_mul_natCast (by simp), ← Real.rpow_mul (by simp)]
  exact Real.rpow_le_rpow_of_exponent_le one_lt.le (by push_cast; nlinarith [Nat.le_ceil (M / 2)])

theorem congruent (p : 0 < ε) : Congruent ε ((power K (ε * S.β / 1536)).1 ^ 3) (S.form K R s c 1) := by
  set u := power K (ε * S.β / 1536)
  have := Bop.On.norm_mul (a := u.1) (on_power ∅ _) ((on_power ∅ _).of_mul_eq_one u.mul_inv) (by simp)
  rw [u.mul_inv, norm_one, norm_power, Real.rpow_neg (by simp), eq_comm, inv_mul_eq_one₀ (Real.rpow_pos_of_pos (one_pos.trans one_lt) _).ne'] at this
  choose b m h using fun k => S.exists_holo (R k) s c p (u ^ 3).mul_inv (by
    grw [← inv_pow, Units.val_pow_eq_pow_val, norm_pow_le, ← this, ← Real.rpow_mul_natCast (by simp)]; exact le_of_eq (by congr 1; ring))
  exact ⟨fun k => ⟨_, m k⟩, fun k z l => by rw [evalAt_sub]; exact h k z l⟩

end Shape

def Design.Fits (S : Design (card Λ) ε) (pt : Λ → ℕ) (a : ℕ) (M : Λ → K.Sub Unit) (Z : ℕ → K.Sub Unit) (low : Prop) : Prop :=
  ∃ (T : Set Site) (κ : ℝ), T.Countable ∧ (∀ k, On T (M k)) ∧ ∀ j, On T (Z j) ∧ ∃ R, Full K T R ∧
    let l k := S.cut K (ℓ ^ j) R S.s (pt k)
    let r := S.cut K (ℓ ^ j) R S.η a
    rk (sols (val <| l ·) M) = κ ∧ dist ((val r).image (sols (val <| l ·) M)) ((val r).image (Z j)) ≤ S.δ ∧
      (low ∧ j = 0 → loss S.depth l M ≤ S.δ ∧ loss S.depth (Option.elim · r l) (Option.elim · ⊥ M) ≤ S.δ)

theorem Design.Fits.exists_problem {S : Design (card Λ) ε} (h : S.Fits pt a M Z low) : ∃ (s : Problem (Form K)) (δ κ : ℝ) (θ : ℕ → ℝ),
    s.Solves δ κ θ Z ∧ s.error δ ≤ ε ∧ ((∀ k, Tight (s.cond k)) ∧ ∀ k, Tight (s.read k)) ∧
      (low → (∀ k, Congruent δ ((power K (θ 0)).1 ^ 3) (s.cond k)) ∧ ∀ k, Congruent δ ((power K (θ 0)).1 ^ 3) (s.read k)) ∧
      ∀ (u : ℚ_[ℓ]) (n : ℕ), u ≠ 0 → u.valuation = n → ∃ t : Problem (Form K), t.Follows ε (Z <| · + n) ∧
        ∀ {𝒦} {P : Power K 𝒦} {F F' : Fibre P}, F'.pt = u • F.pt → s.value F'.value = t.value F.value := by
  obtain ⟨T, κ, cT, oM, h⟩ := h
  choose oZ B full count near deep using h
  have cB := Set.countable_iUnion fun j => (B j).sites.countable_toSet
  choose p op np idem range using fun k => exists_proj_off cB (On.mono (oM k) (Set.disjoint_iUnion_right.2 (full · |>.off)).subset_compl_right)
  choose U off cU oU using fun k => (op k).exists_countable
  have along (k) : Along (1 - p k) (M k) := ⟨((aux K _).sub_mem (one_mem _) ⟨np k, op k⟩).1, IsIdempotentElem.one_sub (idem k), fun {x} => by
    rw [← range, map_sub, Lin.Map.sub_apply, sub_eq_zero, Lin.Map.mem_image]
    exact ⟨fun ⟨y, _, e⟩ => e ▸ congr(val $((idem k).symm) y), fun e => ⟨x, trivial, e.symm⟩⟩⟩
  replace cT := cT.union (Set.countable_iUnion cU)
  replace full (j) : Full K (T ∪ ⋃ k, U k) (B j) :=
    ⟨(full j).off.union_left (Set.disjoint_iUnion_left.2 fun k => Set.disjoint_iUnion_right.1 (Set.subset_compl_iff_disjoint_right.1 (off k)) j), (full j).one⟩
  replace oZ (j) := On.mono (oZ j) (T.subset_union_left (t := ⋃ k, U k))
  choose R f using fun k => exists_full K (S.poly (σ := σ) k) (fun _ => inferInstance) cT
  choose g g' mg fill using fun k => S.exists_fill (f k) S.fill
  have δ0 := S.δ_pos
  have large {Λ : Type} [Fintype Λ] (l : Λ → Bop K) (M) : ∀ᶠ θ in atTop, loss θ l M ≤ S.δ := ((tendsto_test_atTop ..).const_sub _).eventually_le_const (by simpa)
  have pick {q : ℝ → Prop} {p : Prop} (h : p → q S.depth) (k : ∀ᶠ θ in atTop, q θ) : ∃ θ > 0, q θ ∧ (p → θ = S.depth) := by
    by_cases x : p
    exacts [⟨_, S.depth_pos, h x, fun _ => rfl⟩, by simpa [x] using ((eventually_gt_atTop 0).and k).exists]
  choose θ θ0 loss first using fun j => pick (q := fun θ => loss θ _ M ≤ _ ∧ loss θ _ _ ≤ _) (deep j) ((large ..).and (large ..))
  let s (e) : Problem (Form K) := ⟨fun k => .const _ (along k).norm_le * S.form K R S.s (pt k) e, fun m => stage (g · m) (mg · m |>.1.1) * S.form K R S.η a e⟩
  have solves {e : ℕ → ℕ} {n} (h : ∀ k j (ζ : Cl), IsPrimitiveRoot ζ (ℓ ^ (n + j)) → IsPrimitiveRoot (ζ ^ e k) (ℓ ^ j)) :
      (s e).Solves ((card Λ + 4) * (2 * S.δ)) κ (θ <| · + n) (Z <| · + n) := by
    refine ⟨by positivity, ⟨⟨0, Nat.pos_of_mul_pos_left (S.D_pos.trans_le S.fill)⟩⟩, fun _ => θ0 _, fun k => (S.steady R _ _ e).mul fun _ => (along k).norm_le,
      fun m => (S.steady R _ _ e).mul (mg · m |>.1.1), fun j => (eventually_ge_atTop (j + n)).mono fun k le ζ prim => ?_⟩
    replace prim := h k (k - (j + n)) ζ (by convert prim using 2; omega)
    obtain ⟨u, mu, v, mv, uv, match'⟩ := S.exists_matches cT (f k) (full (j + n)) prim (pow_sub_mul_pow _ le)
    replace match' (s c) : Matches _ (2 * S.δ) _ _ _ _ := let ⟨a, b, c⟩ := match' s c
      ⟨a.trans S.thin, b.imp fun _ => .imp_right S.thin.trans', c.imp fun _ => .imp_right S.thin.trans'⟩
    have mem (s c) : ordOp K (R k) (S.toric k s c (ζ ^ e k)) ∈ aux K _ := ⟨S.norm_toric _ _ _ (root_mem prim.1), (on_ordOp ..).mono (f k).off.subset_compl_left⟩
    rw [← count (j + n)]
    exact (lineReads along (θ0 _) (loss _).1 (loss _).2 (on_power ..) (norm_power _).le
      (by simpa only [Full.op_apply, map_cutMat, Shape.cut] using (full (j + n)).op_mem ⊥ fun i => cutMat _ _ (S.η * ℓ ^ (j + n) * block S.β i) a) (oZ _) (near _)).transfer (on_power ..) (oZ _)
      (fun k => .sub .one ((oU k).mono (Set.subset_union_of_subset_right (Set.subset_iUnion U k) T))) mu mv uv (fun _ => mem ..) (fun _ => match' ..) (mem ..) (match' ..)
      (mg k) (fill k)
  refine ⟨s 1, _, κ, θ, solves (n := 0) (by simp), by simpa [Problem.error, s] using S.small, ⟨fun k => (S.tight R _ _).mul _ fun _ => (along k).norm_le, fun _ => (S.tight R _ _).mul _ _⟩,
    fun l => ?_, fun u n z v => ?_⟩
  · rw [first 0 ⟨l, rfl⟩]
    have this (s c) := (S.congruent (K := K) (ε := (card Λ + 4) * (2 * S.δ)) R s c (by positivity)).mul ((on_power ..).pow _)
    exact ⟨fun k => this _ _ _ fun _ => (along k).norm_le, fun _ => this ..⟩
  obtain ⟨e, prim, eq⟩ := S.exists_smul (K := K) R z v
  refine ⟨s e, (solves prim).follows.mono (by simpa [Problem.error, s] using S.small), fun h => ?_⟩
  simp only [Problem.value, s, map_mul, eq h]; rfl

structure Good (Z : ℕ → K.Sub Unit) : Prop where
  real : Realisable Z
  smul {u : ℚ_[ℓ]} {n : ℕ} : u ≠ 0 → u.valuation = n → Realisable (Z <| · + n) ∧
    ∀ {𝒦} {P : Power K 𝒦} {F F' : Fibre P}, F'.pt = u • F.pt → generic F' Z = generic F (Z <| · + n)
  near (𝒦 : Ultrafilter ℕ) : ∀ ε > 0, ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ᶠ M in atTop, ∀ (P : Power K 𝒦) (F : Fibre P), F.OnCircle M → excMod (c * M) (P.diag (Z 0)) (generic F Z) ≤ ε

theorem good (h : ∀ ε > 0, ∃ δ ≤ ε, ∃ S : Design (card Λ) δ, S.Fits pt a M Z False) : Good Z := by
  choose δ le S h using h
  choose s _ κ θ solves error tight _ smul using fun ε p => (h ε p).exists_problem
  have f (ε p) := (solves ε p).follows.mono ((error ε p).trans (le ε p))
  have real : Realisable Z := fun ε p => ⟨_, f ε p⟩
  refine ⟨real, fun z v => ?_, fun 𝒦 ε p => ?_⟩
  · choose t k e using fun n : ℕ => smul (1 / (n + 1)) Nat.one_div_pos_of_nat _ _ z v
    replace k (n) := (k n).mono (le ..)
    exact ⟨.of_seq k, fun h => tendsto_nhds_unique ((tendsto_generic _ fun _ => f ..).congr (e · h)) (tendsto_generic _ k)⟩
  have q : 0 < ε / 49 := by positivity
  exact ((solves _ q).near real (tight ..).1 (tight ..).2).mono fun _ h => h.mono fun _ h P F c => (h P F c).trans (by linarith [error _ q, le _ q])

theorem Design.Fits.exists_form {S : Design (card Λ) (ε / 49)} (h : S.Fits pt a M Z True) (real : Realisable Z) :
    ∃ (c d : Bop K) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ < 1) (b : Form K), c.lattice = lat (Z 0) ∧ ∀ (P : Power K 𝒦) (F : Fibre P),
      exc (val (F.value (.const c hc + .const d hd.le * b))).range (generic F Z) ≤ ε := by
  obtain ⟨s, δ, κ, θ, solves, error, -, low, -⟩ := h.exists_problem
  obtain ⟨c, d, hc, hd, b, e, h⟩ := solves.exists_form (𝒦 := 𝒦) real (low trivial).1 (low trivial).2
  exact ⟨c, d, hc, hd, b, e, fun P F => (h P F).trans (by linarith)⟩

end SteinbergForms.Sheets.Lines
