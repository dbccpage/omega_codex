import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.MatrixInvariance
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Defs

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over RamanujanBound Matrix
open Fintype (card)

local notation "I" => ℕ × ℕ × ℕ

variable {K F α β γ : Type} [OpField K] [OpField F] [Fintype α] [Fintype β] [Fintype γ] {k l : ℕ} {v : ℝ × ℝ} {r ε : ℝ} {B : Ground} {A : B.Tame tripleUltrafilter}

variable (A) in
structure Link [Consts K F] (S : Twin K F) where
  Φ : Up F →+* UltraPower B.E tripleUltrafilter
  norm_Φ (x : Up F) : ‖Φ x‖ = ‖x‖
  splits : B.SplitsAt tripleUltrafilter
  order : Order K F
  isLocal {x : Up F} : x ∈ order.ring → B.IsLocal (Φ x)
  sample {v : ℝ × ℝ} {z : Up F} : S.IsSample v z → B.IsLocal (Φ z) ∧ Φ z ∈ Set.range A.ι
  const (c : Up K) : Φ (emb _ _ c) ∈ Set.range A.ι
  narrow (c : B.Cell tripleUltrafilter) (k : ℕ) {ε : ℝ} : 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ m (z : Matrix (Fin k) (Fin k) (Up F)), (∀ a b, S.IsSample (t, t) (z a b)) → k - t ≤ Mx.rk z →
    k - ε ≤ Mx.rk (z.map fun x => c.loc m (Φ x))

namespace Link
section
variable [Consts K F] {S : Twin K F} (N : Link A S) (c : B.Cell tripleUltrafilter) (m : ℕ) {x : Matrix α β (Up F)} {y : Matrix β γ (Up F)}

def ring : Subring (Up F) := N.splits.ring.comap N.Φ

theorem mem_ring {x} : x ∈ N.ring ↔ B.IsLocal (N.Φ x) := N.splits.mem_ring

def Local (x : Matrix α β (Up F)) : Prop := ∀ i j, x i j ∈ N.ring

def hom : N.ring →+* Op (c.Λ m).L := (N.splits.loc c m).comp (N.Φ.restrict N.ring N.splits.ring fun _ => id)

def on (x : Matrix α β (Up F)) := x.map fun x => c.loc m (N.Φ x)

theorem rk_const (p : Matrix α β (Up K)) : Mx.rk (N.on c m (p.map (emb _ (Up F)))) = Mx.rk p :=
  let φ := (N.hom c m).comp ((emb (Up K) (Up F)).toRingHom.codRestrict _ fun _ => N.mem_ring.2 (N.isLocal (N.order.const _)))
  Mx.rk_map (φ := φ) (norm_hom φ) p

attribute [irreducible] ring

variable {N}

omit [Fintype α] [Fintype γ] in
theorem Local.mul (p : N.Local x) (q : N.Local y) : N.Local (x * y) := fun i j => by rw [mul_apply]; exact sum_mem fun _ _ => mul_mem (p ..) (q ..)

omit [Fintype α] [Fintype γ] in
theorem on_mul (p : N.Local x) (q : N.Local y) : N.on c m (x * y) = N.on c m x * N.on c m y := by
  have e {α β : Type} (z : Matrix α β N.ring) : N.on c m (z.map N.ring.subtype) = z.map (N.hom c m) := rfl
  rw [show x = (Matrix.of fun i j => (⟨_, p i j⟩ : N.ring)).map N.ring.subtype from rfl, show y = (Matrix.of fun i j => (⟨_, q i j⟩ : N.ring)).map N.ring.subtype from rfl,
    ← Matrix.map_mul, e, e, e, Matrix.map_mul]

variable (N) in
theorem exists_narrow (k) (p : 0 < ε) : ∃ t : ℚ, 0 < t ∧ ∀ l ≤ k, ∀ m {γ α : Type} [Fintype α] {y : Matrix γ (Fin l) (Up F)} {z : Matrix γ α (Up F)}, S.Frac (t, t) t y z →
    ∃ (q : Matrix (Fin l) (Fin l) (Up F)) (p : Matrix α (Fin l) (Up F)), N.Local q ∧ N.Local p ∧ y * q = z * p ∧ l - ε ≤ Mx.rk (N.on c m q) := by
  obtain ⟨u, z, sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((Set.finite_Iic k).eventually_all.2 fun l _ => N.narrow c l p)
  obtain ⟨t, h⟩ := exists_rat_btwn (show 0 < u from z)
  exact ⟨t, mod_cast h.1, fun l le m _ _ _ _ _ ⟨q, p, a, b, e, k⟩ =>
    ⟨q, p, fun _ _ => N.mem_ring.2 (N.sample (a ..)).1, fun _ _ => N.mem_ring.2 (N.sample (b ..)).1, e, sub h l le m q a (by simpa using k)⟩⟩

theorem local_of {x : Matrix α (Fin k) (Up F)} (h : ∀ t : ℚ, 0 < t → ∃ (n : ℕ) (z : Matrix α (Fin n) (Up F)), N.Local z ∧ S.Frac (t, t) t x z) : N.Local x := fun i j => by
  obtain ⟨R, row⟩ : ∃ R, R = fromCols (1 : Matrix (Fin 1) (Fin 1) (Up F)) (x.submatrix (fun _ => i) id) := ⟨_, rfl⟩
  obtain ⟨C, u, mem, rk, eq⟩ := N.order.bezout R
  obtain ⟨D, reg, -⟩ := Mx.regular C
  obtain ⟨U, V, comp⟩ := exists_compress (E := D * C) (n := 1) (by rw [mul_assoc, ← mul_assoc C, reg])
    ((Mx.rk_mul_le_right ..).trans (rk.trans ((Mx.rk_le_rows _).trans (by simp))))
  obtain ⟨z, w, out, int, e⟩ : ∃ (z : Matrix (Fin 1 ⊕ Fin k) (Fin 1) (Up F)) (w : Matrix (Fin 1) (Fin 1 ⊕ Fin k) (Up F)), N.Local z ∧ N.Local w ∧ R * z * w = R :=
    ⟨(C * V).map (emb _ (Up F)), U.map (emb _ (Up F)) * u, fun _ _ => N.mem_ring.2 (N.isLocal (N.order.const _)),
      .mul (fun _ _ => N.mem_ring.2 (N.isLocal (N.order.const _))) fun _ _ => N.mem_ring.2 (N.isLocal (mem ..)), by
        rwa [← Matrix.mul_assoc, Matrix.mul_assoc R, ← Matrix.map_mul, Matrix.mul_assoc C, comp, ← mul_assoc C, reg]⟩
  have back := congrArg (w.toCols₁ * · * z) e
  beta_reduce at back; rw [Matrix.mul_assoc _ R] at back
  generalize R * z = d at e back
  rw [row, ← fromCols_toCols w, mul_fromCols, fromCols_ext_iff] at e
  have unit (c : B.Cell tripleUltrafilter) (m) : IsUnit (c.loc m (N.Φ (w 0 (.inl 0)))) := isUnit_iff_rank.2 <| (Laurent.rank_le_one _).antisymm <| le_of_forall_pos_le_add fun ε pos => by
    obtain ⟨t, pos, narrow⟩ := N.exists_narrow c k pos
    obtain ⟨_, y, loc, f⟩ := h t pos
    obtain ⟨q, p, a, b, same, large⟩ := narrow k le_rfl m f
    have inv : w.toCols₁ * d = 1 := (Mx.isUnit_iff_rk.2 ((Mx.rk_le_rows d).antisymm (by
      rw [← Mx.rk_one (A := Up F), ← e.1]; exact Mx.rk_mul_le_left ..))).mul_right_injective (by simp only [← mul_assoc, e.1, one_mul, _root_.mul_one])
    rw [← Matrix.mul_assoc, inv, Matrix.one_mul] at back
    have full := Mx.rk_mul_le_left (N.on c m w) (N.on c m z)
    rw [← on_mul c m int out, back, show N.on c m 1 = 1 from Matrix.map_one _ (N.hom c m).map_zero (N.hom c m).map_one, Mx.rk_one] at full
    have rel : w.toCols₂ * q = w.toCols₁ * (y * p).submatrix (fun _ : Fin 1 => i) id := by
      rw [← same, ← Matrix.one_mul w.toCols₂, ← inv, Matrix.mul_assoc _ d, e.2, Matrix.mul_assoc]; rfl
    replace rel := congrArg (N.on c m) rel
    rw [on_mul (x := w.toCols₂) c m (fun _ _ => int ..) a, on_mul (x := w.toCols₁) (y := (y * p).submatrix _ id) c m (fun _ _ => int ..) fun _ _ => loc.mul b ..] at rel
    have K := Mx.rk_sylvester (N.on c m w) (fromBlocks (1 : Matrix (Fin 1) (Fin 1) _) 0 0 (N.on c m q))
    rw [Mx.rk_fromBlocks, Mx.rk_one, show N.on c m w * fromBlocks (1 : Matrix (Fin 1) (Fin 1) _) 0 0 (N.on c m q) =
        N.on c m w.toCols₁ * fromCols (1 : Matrix (Fin 1) (Fin 1) _) (N.on c m ((y * p).submatrix (fun _ : Fin 1 => i) id)) by
      rw [mul_fromCols, ← rel, ← fromCols_toCols (N.on c m w), fromCols_mul_fromBlocks]; simp; rfl] at K
    grw [Mx.rk_mul_le_left, Mx.rk_le_sum (N.on c m w.toCols₁)] at K
    simp only [Fintype.card_sum, Fintype.card_fin, Fin.sum_univ_one, Nat.cast_add, Nat.cast_one] at K full
    change _ ≤ _ + ‖c.loc m (N.Φ (w 0 (.inl 0)))‖ at K; linarith
  have one : d 0 0 * w 0 (.inl 0) = 1 := by simpa [mul_apply] using congrFun₂ e.1 0 0
  rw [← show d 0 0 * w 0 (.inr j) = x i j by simpa [mul_apply] using congrFun₂ e.2 0 j]
  exact mul_mem (N.mem_ring.2 (.of_mul N.splits (y := N.Φ (w 0 (.inl 0))) (by rw [← map_mul, one]; exact N.mem_ring.1 (one_mem _)) (N.mem_ring.1 (int ..)) unit)) (int ..)

variable (N) in
def Near (r : ℝ) (x : Matrix α β (Up F)) : Prop := ∃ z : Matrix α β (Op A.L), Mx.rk (x.map N.Φ - z.map A.ι) ≤ r

omit [Fintype α] [Fintype β] in
theorem exists_tame (h : ∀ i j, N.Φ (x i j) ∈ Set.range A.ι) : ∃ z : Matrix α β (Op A.L), z.map A.ι = x.map N.Φ := by choose z e using h; exact ⟨z, Matrix.ext e⟩

theorem Near.frac {z : Matrix α γ (Up F)} : N.Near ε z → S.Frac v r x z → N.Near (ε + r) x := by
  rintro ⟨Z, near⟩ ⟨q, p, a, b, e, l⟩
  obtain ⟨⟨Q, eQ⟩, P, eP⟩ := And.intro (exists_tame fun i j => (N.sample (a i j)).2) (exists_tame fun i j => (N.sample (b i j)).2)
  obtain ⟨R, one, two⟩ := Mx.regular Q
  have k := Mx.rk_sylvester (x.map N.Φ - (Z * P * R).map A.ι) ((Q * R).map A.ι)
  rw [Matrix.sub_mul, ← Matrix.map_mul, Matrix.mul_assoc _ R, ← Matrix.mul_assoc R, two, rk_hom, show x.map N.Φ * (Q * R).map A.ι - (Z * P * R).map A.ι = (z.map N.Φ - Z.map A.ι) * (P * R).map A.ι by
    simp only [Matrix.map_mul, eQ, eP, ← Matrix.mul_assoc, Matrix.sub_mul]; rw [← Matrix.map_mul, e, Matrix.map_mul]] at k
  rw [← Mx.rk_map (φ := N.Φ) N.norm_Φ, ← eQ, rk_hom, ← one] at l
  exact ⟨Z * P * R, by linarith [Mx.rk_mul_le_left (Q * R) Q, Mx.rk_mul_le_left (z.map N.Φ - Z.map A.ι) ((P * R).map A.ι)]⟩

theorem Near.tame (h : ∀ ε > 0, N.Near ε x) (i j) : N.Φ (x i j) ∈ Set.range A.ι :=
  (AddMonoidHomClass.isometry_of_norm A.ι A.ι.rank_map).isClosedEmbedding.isClosed_range.closure_subset <| Metric.mem_closure_range_iff.2 fun ε p =>
    let ⟨z, l⟩ := h _ (half_pos p); ⟨z i j, (dist_eq_norm ..).trans_lt (((Mx.rkOf_le_rk (x.map N.Φ - z.map A.ι) i j).trans l).trans_lt (half_lt_self p))⟩

end

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F] {a b : Deg H} {M : Y.Mod H}
  {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M}

theorem _root_.FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair.exists_chain {𝒪} (U : T.Frame L 𝒪 a k) (V : T.Frame L 𝒪 b l) (f : T.Maps M a b) {n ρ : ℚ}
    (p : dim M (a + T.deg (n, n)) < (ρ + Mx.rk U.P) * area (n, n)) (q : dim M (b + T.deg (n, n)) < (ρ + Mx.rk V.P) * area (n, n)) :
    ∃ (x : Matrix (Fin l) (Fin k) (Up F)) (y : Matrix (Fin l) (Fin l) (Up F)), S.Frac (n, n) ρ (NearSectionPair.mat U V f) x ∧ S.Frac (n, n) ρ x y ∧ S.Frac (n, n) ρ y V.one := by
  obtain ⟨_, _, e, w, -, c, -, first, -⟩ := U.low ((T.Rk_letters L ..).trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg dim_nonneg).2 p))
  obtain ⟨_, _, _, _, -, c', low, -, last⟩ := V.low ((T.Rk_letters L ..).trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg dim_nonneg).2 q))
  replace first := first.mul (NearSectionPair.mat U V f)
  rw [NearSectionPair.mat_one, ← Matrix.mul_assoc, NearSectionPair.mat_mul_matrix] at first
  exact ⟨_, _, first, V.coords.obeys.frac_frame (T.isRow L b) (c · · |>.poly) _ (c' · · |>.poly) low, last⟩

variable {N : Link A S.toTwin} (U : T.Frame L N.order a k) (V : T.Frame L N.order b l) (f : T.Maps M a b)

omit [Fintype α] in
theorem local_G (e : α → T.Letter M a) : N.Local (mx U.G e) := fun i j => local_of (x := mx U.G fun _ : Fin 1 => e j) (fun _ p =>
  let ⟨_, _, m, l, _⟩ := U.narrow p (Rat.cast_pos.2 p)
  ⟨_, _, fun i j => N.mem_ring.2 (N.isLocal ((U.mem (m j)).2 i)), U.coords.obeys.frac_self (T.isRow L a) _ l⟩) i 0

theorem local_mat : N.Local (NearSectionPair.mat U V f) := local_of fun t p => by
  obtain ⟨_, e, -, -, h⟩ := U.narrow p (Rat.cast_pos.2 p)
  replace h := h.mul (NearSectionPair.mat U V f)
  rw [NearSectionPair.mat_one, NearSectionPair.mat_mul_matrix] at h; exact ⟨_, _, local_G V _, h⟩

theorem tame_mat (g : T.Generates L a) (h : T.Generates L b) : ∀ i j, N.Φ (NearSectionPair.mat U V f i j) ∈ Set.range A.ι := Near.tame fun ε p => by
  obtain ⟨ρ, z, lt⟩ := exists_rat_btwn (div_pos p three_pos)
  obtain ⟨n, pos, x, y⟩ := ((eventually_gt_atTop 0).and (((g.tendsto_dim U).eventually_lt_const (lt_add_of_pos_left _ z)).and
    ((h.tendsto_dim V).eventually_lt_const (lt_add_of_pos_left _ z)))).exists
  rw [div_lt_iff₀ (by positivity), ← area_diag n.cast_nonneg, ← Rat.cast_natCast] at x y
  obtain ⟨_, _, x, y, z⟩ := NearSectionPair.exists_chain U V f x y
  obtain ⟨Z, e⟩ := exists_tame (N := N) (x := V.one) fun _ _ => N.const _
  exact (((Near.frac (ε := 0) ⟨Z, by rw [e, sub_self, Mx.rk_zero]⟩ z).frac y).frac x).imp fun _ l => by linarith

omit [Serves Y.C F] in
theorem _root_.FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair.Rk_map_le (e : α → T.Letter M a) (v) :
    Rk ⊤ ((T.letters L b).image S.toTwin (fun i => (e i).map f) v) ≤ Rk ⊤ (f.lim L v).range + Rk ⊤ ((T.letters L a).image S.toTwin e v) := by
  refine (Rk.triangle _ (Submodule.map (PermutationTwist.map (K := Up Y.C) S.γ (f.lim L v)) ⊤) _).trans (add_le_add ?_ (le_trans (Rk.anti_right ?_) (Rk.map_le ..)))
  · exact le_trans (Rk.anti_right (by rintro _ ⟨x, e⟩; exact ⟨x, trivial, e⟩)) (PermutationTwist.Rk_sub S.γ ⊤ (f.lim L v).range).le
  · rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩
    exact ⟨x, m, by rw [Letters.sum_apply, Letters.sum_apply, map_sum]; exact Finset.sum_congr rfl fun i _ => NearSectionPair.ψ_map L _ f (m i trivial)⟩

variable (N) in
theorem exists_onto (c : B.Cell tripleUltrafilter) (n) (p : 0 < ε) : ∃ t : ℚ, 0 < t ∧ ∃ η > 0, ∀ {a b k l} (U : T.Frame L N.order a k) (V : T.Frame L N.order b l) (f : T.Maps M a b) m, l ≤ n →
    Rk ⊤ (f.lim L (t, t)).range ≤ .ofReal η → Mx.rk V.P ≤ Mx.rk (N.on c m (NearSectionPair.mat U V f)) + ε := by
  obtain ⟨t, pos, narrow⟩ := N.exists_narrow c n (half_pos p)
  have z : (0 : ℝ) < t := mod_cast pos
  have ar : 0 < area (t, t) := by rw [area_diag z.le]; positivity
  refine ⟨t, pos, t / 2 * area (t, t), by positivity, fun {a b k l} U V f m le onto => ?_⟩
  have step {α : Type} [Fintype α] {y : Matrix (Fin l) (Fin l) (Up F)} {z : Matrix (Fin l) α (Up F)} (a : N.Local y) (b : N.Local z) (f : S.Frac (t, t) t y z) :
      Mx.rk (N.on c m y) ≤ Mx.rk (N.on c m z) + ε / 2 := by
    obtain ⟨q, p, i, j, e, large⟩ := narrow l le m f
    have := Mx.rk_sylvester (N.on c m y) (N.on c m q)
    rw [← on_mul c m a i, e, on_mul c m b j, Fintype.card_fin] at this; linarith [Mx.rk_mul_le_left (N.on c m z) (N.on c m p)]
  have const (c) : emb (Up Y.C) (Up F) c ∈ N.ring := N.mem_ring.2 (N.isLocal (N.order.const _))
  obtain ⟨⟨_, e, -, small, -⟩, _, e', -, -, first⟩ := And.intro (U.narrow pos (half_pos z)) (V.narrow pos z)
  obtain ⟨w, -, u, C, int, -, -, eq⟩ := V.coords.exists_frame (k := l) (T.isRow L b) N.order e' (by simpa using Mx.rk_le_rows (mx V.G e'))
  have loc := (local_G V e').mul (y := w) fun i j => let ⟨_, _, e⟩ := C i j; e ▸ const _
  replace first := step (y := V.one) (fun _ _ => const _) (local_G V _) first
  have second := step loc (local_G V fun i => NearSectionPair.Letter.map (e i) f) <| V.coords.obeys.frac (T.isRow L b) (C · · |>.poly) e' <| by
    refine (NearSectionPair.Rk_map_le f e _).trans_lt ((ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top onto) onto small).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul, add_halves]
  rw [← NearSectionPair.mat_mul_matrix U, on_mul c m (local_mat U V f) (local_G U e)] at second
  rw [← eq, on_mul c m loc fun _ _ => N.mem_ring.2 (N.isLocal (int ..))] at first
  rw [rk_const] at first
  linarith [Mx.rk_mul_le_left (N.on c m (mx V.G e' * w)) (N.on c m u), Mx.rk_mul_le_left (N.on c m (NearSectionPair.mat U V f)) (N.on c m (mx U.G e))]

end FormsAsCovers.Summit.Prime.Yoneda.Link
