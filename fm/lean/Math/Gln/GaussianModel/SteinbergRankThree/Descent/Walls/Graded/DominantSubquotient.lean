import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Wall
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Graded.Staircase

noncomputable section
namespace SteinbergRankThree.Descent.Graded
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Pieces Walls Finset Filter Topology

variable {K F : RankTwoForms.Ground} (e : K.Hom F)

structure Ladder (N : (Fun F.k).Sub Unit) (X : ℕ → (Fun K.k).Sub Unit) (m : ℕ) (p μ : ℕ → ℝ) : Prop where
  layer (j) : Layer K.S (X j) (X (j + 1)) (μ j)
  top : X m = ⊤
  part (j) : exc N (Fun.map e.emb (X j)) - exc N (Fun.map e.emb (X (j + 1))) = p j

structure Core (N : (Fun F.k).Sub Unit) (Z A B : (Fun K.k).Sub Unit) (μ C η : ℝ) : Prop where
  const : F.S.V.const N
  field : K.S.V.field Z
  le : Z ≤ A
  layer : Layer K.S A B μ
  top : Gentle K.S B C
  share : (1 - η) * exc N (Fun.map e.emb Z) ≤ exc N (Fun.map e.emb A) - exc N (Fun.map e.emb B)

def HasVarianceBand (c μ C V : ℝ) (Y : Sys (Fun F.k)) : Prop := ∃ (R : Set Site) (N : _) (Z : _) (A B : ℝ × ℝ → _), R.Countable ∧ On R N ∧ On R Z ∧ wild e N Z = Y ∧
  Monotone A ∧ Monotone B ∧ ∀ x, On R (A x) ∧ On R (B x) ∧ Core e N Z (A x) (B x) (μ + x.1 - x.2) C ((x.1 ^ 2 + x.2 ^ 2 + V) / c ^ 2)

variable {e} {N : (Fun F.k).Sub Unit} {A B Z : (Fun K.k).Sub Unit} {μ c C η δ : ℝ}

theorem Ladder.perm {X m p μ} (h : Ladder e N X m p μ) (g) : Ladder e (perm g N) (fun j => perm g (X j)) m p μ :=
  have r (A : (Fun K.k).Sub Unit) : exc (GaussianFoundations.perm g N) (Fun.map e.emb (GaussianFoundations.perm g A)) = exc N (Fun.map e.emb A) :=
    Eq.trans (by simp) ((GaussianFoundations.perm g).excess_hom_eq N (Fun.map e.emb A))
  ⟨fun j => (h.layer j).perm g, by simp [h.top], by simp only [r, h.part, implies_true]⟩

theorem Ladder.extend {X m p μ l} (h : Ladder e N X m p μ) (f : Filters A B l) (z : X 0 = B) :
    ∃ Y n q ν, Ladder e N Y n q ν ∧ Y 0 = A ∧ ∑ j ∈ range n, q j * ν j = ∑ j ∈ range m, p j * μ j + total e N l id := by
  induction f generalizing X m p μ with
  | single a =>
    refine ⟨fun j => j.casesOn a.lower X, m + 1, fun j => j.casesOn (a.part e N) p, fun j => j.casesOn a.slope μ, ⟨?_, h.top, ?_⟩, rfl, ?_⟩
    · rintro (_ | j)
      exacts [show Layer _ _ (X 0) _ from z ▸ ⟨a.lower_mem, a.upper_mem, a.le, a.bound⟩, h.layer j]
    · rintro (_ | j)
      exacts [by simp [z, Piece.part, excess_eq_rank_sub_rank_inf₂], h.part j]
    · simp [sum_range_succ', total]
  | add _ _ a b =>
    obtain ⟨_, _, _, _, h, z, s⟩ := b h z
    obtain ⟨_, _, _, _, h, z, t⟩ := a h z
    exact ⟨_, _, _, _, h, z, by simp only [t, s, total, Multiset.map_add, Multiset.sum_add]; ring⟩

theorem band_one_of_pos (p : 0 < c) : HasVarianceBand e c (2 * c) 0 0 1 := by
  refine ⟨∅, ⊤, ⊥, fun x => if c < x.2 then ⊤ else ⊥, fun x => if c < x.2 then ⊤ else if -c < x.1 then ⊤ else ⊥, by simp, Class.top _, Class.bot _,
    by simp [wild, Sys.one_def], fun x y ⟨a, b⟩ => ?_, fun x y ⟨a, b⟩ => ?_, fun x => ?_⟩ <;> dsimp only
  iterate 2 split_ifs <;> first | exact le_top | exact bot_le | linarith
  have out (h : c ^ 2 ≤ x.1 ^ 2 + x.2 ^ 2) := (one_le_div (pow_pos p 2)).2 h
  split_ifs
  · exact ⟨Class.top _, Class.top _, Class.top _, Class.bot _, bot_le, .refl (Class.top _), Layer.gentle (.refl (Class.top _)), by simpa using out (by nlinarith)⟩
  · exact ⟨Class.bot _, Class.top _, Class.top _, Class.bot _, bot_le, .whole (by linarith), Layer.gentle (.refl (Class.top _)), by simp; positivity⟩
  · exact ⟨Class.bot _, Class.bot _, Class.top _, Class.bot _, bot_le, .refl (Class.bot _), (Layer.whole le_rfl).gentle, by simpa using out (by nlinarith)⟩

theorem exists_weights {m} {p ν : ℕ → ℝ} (z : 0 < ∑ j ∈ range m, p j) (h : ∑ j ∈ range m, p j * ν j ≤ μ * ∑ j ∈ range m, p j) :
    ∃ w : ℕ → ℝ × ℝ, (∀ j, w j ≤ w (j + 1)) ∧ (∀ j, ν j ≤ μ + (w j).1 - (w j).2) ∧ ∑ j ∈ range m, p j * (w j).1 = 0 ∧ ∑ j ∈ range m, p j * (w j).2 = 0 := by
  let g n := ∑ j ∈ range n, |ν (j + 1) - ν j|
  have s j : g (j + 1) = g j + _ := sum_range_succ ..
  let c (f : ℕ → ℝ) n := f n - (∑ j ∈ range m, p j * f j) / ∑ j ∈ range m, p j
  have zero f : ∑ j ∈ range m, p j * c f j = 0 := by simp [c, mul_sub, ← sum_mul, mul_div_cancel₀ _ z.ne']
  refine ⟨fun j => (c ν j + c g j, c g j), fun j => ⟨?_, by simp [c, s]⟩, fun j => ?_, by simp [mul_add, sum_add_distrib, zero], zero g⟩ <;> dsimp only [c]
  · linarith [s j, neg_abs_le (ν (j + 1) - ν j)]
  · linarith [(div_le_iff₀ z).2 h]

theorem exists_step {X} (h : MeanWall e μ X) : ∃ C V, ∀ {c ν C' V' Y}, HasVarianceBand e c ν C' V' Y → HasVarianceBand e c (ν + μ) (C' + C) (V' + V) (Y * X) := by
  obtain ⟨N, A, l, n, f, mean, pos, rfl⟩ := h
  obtain ⟨X, m, p, s, h, rfl, t⟩ := Ladder.extend (e := e) (N := N) (X := fun _ => ⊤) (m := 0) (p := 0) (μ := 0) ⟨fun _ => .refl (Class.top _), rfl, by simp⟩ f rfl
  have sum {N X} (h : Ladder e N X m p s) : exc N (Fun.map e.emb (X 0)) = ∑ j ∈ range m, p j := by
    simp only [← h.part, sum_range_sub' fun j => exc N (Fun.map e.emb (X j))]; simp [h.top, excess_eq_rank_sub_rank_inf₂]
  have p0 j : 0 ≤ p j := h.part j ▸ sub_nonneg.2 (excess_mono₃ le_rfl ((Fun.map e.emb).mono (h.layer j).le))
  rw [sum h] at mean pos
  obtain ⟨w, up, le, w₁, w₂⟩ := exists_weights pos (t.trans_le (by simpa using mean))
  obtain ⟨C, bound⟩ := ((range m).image s).exists_le
  obtain ⟨V, var⟩ : ∃ V, V * ∑ j ∈ range m, p j = ∑ j ∈ range m, p j * ((w j).1 ^ 2 + (w j).2 ^ 2) := ⟨_, div_mul_cancel₀ _ pos.ne'⟩
  refine ⟨C, V, ?_⟩
  rintro c ν C' V' _ ⟨R, M, Z, A, B, r, oM, oZ, rfl, a, b, k⟩
  obtain ⟨N, X, n, h, oN, oX, eq⟩ : ∃ N' X', F.S.V.const N' ∧ Ladder e N' X' m p s ∧ On Rᶜ N' ∧ (∀ j, On Rᶜ (X' j)) ∧ wild e N (X 0) = wild e N' (X' 0) := by
    obtain ⟨T, t, oN, oX⟩ := Site.exists_large ((eventually_on N).and (eventually_countable_forall.2 fun j => eventually_on (X j)))
    obtain ⟨g, d⟩ := Site.exists_disjoint t r
    exact ⟨_, _, by simpa, h.perm g, On.compl (On.image oN g) d, fun j => On.compl (On.image (oX j) g) d,
      (sys_perm g ..).symm.trans (by simp [wild, -sys_perm])⟩
  obtain ⟨T, t, sub, tN, tX⟩ : ∃ T, T.Countable ∧ R ⊆ T ∧ On T N ∧ ∀ j, On T (X j) := by
    obtain ⟨T, t, oN, oX⟩ := Site.exists_large ((eventually_on N).and (eventually_countable_forall.2 fun j => eventually_on (X j)))
    exact ⟨_, r.union t, by simp, On.inr oN, fun j => On.inr (oX j)⟩
  have cc {L : Lin} [Tensor L] {Y : L.Sub Unit} (o : On R Y) : On Rᶜᶜ Y := by rwa [compl_compl]
  have rank {U : ℕ → _} (o : ∀ j, On R (U j)) (d : ∀ j, U (j + 1) ≤ U j) :
      exc (M ⊓ N) (Fun.map e.emb (stair m X U)) = ∑ j ∈ range m, p j * exc M (Fun.map e.emb (U j)) := by
    rw [map_stair, inf_comm, excess_staircase₂ oN (cc oM) (fun j => (Fun.map e.emb).on (oX j)) (fun j => cc ((Fun.map e.emb).on (o j)))
      (fun j => (Fun.map e.emb).mono (h.layer j).le) (fun j => (Fun.map e.emb).mono (d j)) (by simp [h.top])]
    simp only [h.part]
  choose oA oB k using k
  have down (x : ℝ × ℝ) j := sub_le_sub_left (up j) x
  refine ⟨T, M ⊓ N, Z ⊔ X 0, fun x => stair m X fun j => A (x - w j), fun x => stair m X fun j => B (x - w j), t, Class.inf _ (On.mono oM sub) tN,
    Class.sup _ (On.mono oZ sub) (tX 0), ?_, fun x y l => stair_mono fun j => a (by gcongr), fun x y l => stair_mono fun j => b (by gcongr), fun x =>
    ⟨stair_mem _ tX fun _ => On.mono (oA _) sub, stair_mem _ tX fun _ => On.mono (oB _) sub, F.S.V.const.inf (k 0).const n, K.S.V.field.sup (k 0).field (h.layer 0).1.1,
    le_stair fun j => (sup_comm ..).trans_le (sup_le_sup (monotone_nat_of_le_succ (fun j => (h.layer j).le) j.zero_le) (k _).le), ?_, ?_, ?_⟩⟩
  · rw [← wild, eq, sys_mul oM ((Fun.map e.emb).on oZ) oN ((Fun.map e.emb).on (oX 0)), ← Hom.map_sup]
  · exact layer_stair h.layer (fun j => (k (x - w j)).layer) oX (fun _ => cc (oA _)) (fun _ => cc (oB _)) (fun j => a (down x j)) h.top fun j _ => by
      rw [Prod.fst_sub, Prod.snd_sub]; linarith [le j]
  · have := layer_stair (c := C' + C) h.layer (fun j => (k (x - w j)).top.layer) oX (fun _ => cc (oB _)) (fun _ => Class.top _) (fun j => b (down x j)) h.top
      fun j l => by linarith [bound _ (mem_image_of_mem _ (mem_range.2 l))]
    rw [top_unique (le_stair (U := fun _ => ⊤) fun _ => le_sup_right)] at this
    exact this.gentle
  dsimp only
  rw [rank (fun _ => oA _) fun j => a (down x j), rank (fun _ => oB _) fun j => b (down x j), Hom.map_sup,
    excess_inf_sup_of_on_compl₂ oM ((Fun.map e.emb).on oZ) oN ((Fun.map e.emb).on (oX 0)), sum h]
  simp only [← sum_sub_distrib, ← mul_sub]
  refine le_trans (Eq.ge ?_) (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (k _).share (p0 j))
  generalize exc M (Fun.map e.emb Z) = u
  trans ∑ j ∈ range m, ((1 - (x.1 ^ 2 + x.2 ^ 2 + V') / c ^ 2) * u * p j +
    u / c ^ 2 * (2 * x.1 * (p j * (w j).1) + 2 * x.2 * (p j * (w j).2) - p j * ((w j).1 ^ 2 + (w j).2 ^ 2)))
  · exact sum_congr rfl fun j _ => by rw [Prod.fst_sub, Prod.snd_sub]; ring
  · simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, w₁, w₂, ← var]; ring

theorem Core.mono {μ' C' η'} (h : Core e N Z A B μ C η) (a : μ ≤ μ') (b : C ≤ C') (c : η ≤ η') : Core e N Z A B μ' C' η' :=
  { h with layer := h.layer.mono a, top := h.top.mono b, share := le_trans (by gcongr; exact exc_nonneg ..) h.share }

theorem eventually_core {X} (h : MeanWall e μ X) : ∀ᶠ C in atTop, ∀ δ > 0, ∀ η > 0, ∀ᶠ n : ℕ in atTop,
    ∃ N Z A B, wild e N Z = X ^ n ∧ Core e N Z A B (n * (μ + δ)) (n * C) η := by
  obtain ⟨C, V, h⟩ := exists_step h
  filter_upwards [eventually_ge_atTop C] with C' le δ d η p
  filter_upwards [eventually_gt_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat (4 * V / δ ^ 2)).eventually_le_const p] with n n0 small
  have pow (m : ℕ) : HasVarianceBand e (n * δ / 2) (2 * (n * δ / 2) + m * μ) (m * C) (m * V) (X ^ m) := by
    induction m with
    | zero => simpa using band_one_of_pos (e := e) (c := n * δ / 2) (by positivity)
    | succ m b => simpa [add_mul, add_assoc, pow_succ] using h b
  obtain ⟨_, N, Z, A, B, -, -, -, eq, -, -, k⟩ := pow n
  exact ⟨N, Z, _, _, eq, (k 0).2.2.mono (by simp; linarith) (by gcongr) (small.trans_eq' (by simp; field_simp; ring))⟩

end SteinbergRankThree.Descent.Graded
