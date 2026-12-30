import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Cover.SparseSubsystems

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology RankTwoForms

variable {K F : RankTwoForms.Ground} (e : K.Hom F) {Λ : ℝ}

theorem Sparse.rawHull_cover_le {N : (Fun F.k).Sub Unit} {R A : (Fun K.k).Sub Unit} {M : Sys (Fun K.k)} {s ε : ℝ}
    (h : Sparse (K.S.V.field.image (Fun.map e.emb)) N (Fun.map e.emb A) s ε) (s0 : 0 ≤ s) (n : F.S.V.const N) (r : K.S.V.const R) (a : K.S.V.field A)
    (le : N ≤ Fun.map e.emb R) (m : M.Over K.S.V.const K.S.V.field) (l : 0 ≤ Λ) :
    (sys N (Fun.map e.emb A) * Fun.sys e.emb.toPoint M).raw F.S.V.const Λ ≤ s * (sys R A * M).raw K.S.V.const Λ + ε * Λ * M.rank := by
  obtain ⟨S, cs, oN, oR, oA⟩ := Site.exists_large ((eventually_on N).and ((eventually_on R).and (eventually_on A)))
  obtain ⟨P, Q, T, -, d, oP, oQ, rfl⟩ := M.exists_off cs
  replace oP := On.compl oP d
  replace oQ := On.compl oQ d
  have ⟨p, q, _⟩ := Sys.over_sys.1 m
  let j := Fun.map e.emb
  have const {Z : (Fun K.k).Sub Unit} (z : K.S.V.const Z) : F.S.V.const (j Z) := e.change.toChange_apply Z ▸ e.change.toChange.const z
  rw [show Fun.sys e.emb.toPoint (sys P Q) = sys (j P) (j Q) from (Sys.map_sys _ trivial trivial).trans (by simp [j]),
    sys_mul oN (j.on oA) (j.on oP) (j.on oQ), sys_mul oR oA oP oQ, Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull, Sys.rank_sys, mul_right_comm]
  have g := h.mul s0 ((K.S.rich.hasPackingsAndSwaps_of_le_of_le K.S.V.le (K.S.rich.swaps_iff_le_exchangeable.1 K.S.V.swaps)).image j)
    ⟨P, K.S.V.le p, rfl⟩ ⟨Q, q, rfl⟩ cs oN (j.on oA) (j.on oP) (j.on oQ)
  have i := isMinimiser (K.S.V.const.inf r p) l (A ⊔ Q)
  have c := F.S.V.const.inf n (const p)
  obtain ⟨N₀, eq⟩ : ∃ N₀, Fun.const F.k N₀ = N ⊓ j P ⊔ j (minimiser K.S.V.const Λ (R ⊓ P) (A ⊔ Q)) := by
    have z := F.S.V.const.sup c (const i.mem)
    simpa [F.S.const_eq] using z
  obtain ⟨B, b, k⟩ := Cover.exists_casts e.emb (hyperfilter ℕ) N₀
  rw [← Hom.map_sup] at g ⊢
  rw [j.excess_hom_eq] at g
  exact g.rawHull_le j s0 K.S.V.le (K.S.V.field.sup a q) i (by rw [Hom.map_inf]; gcongr) (F.S.V.const.inf c (const i.mem)) (eq ▸ b) (K.S.const_eq ▸ k)

theorem hull_le_of_sparse (u : ℕ → ℕ) {N : ℕ → (Fun F.k).Sub Unit} {R A : ℕ → (Fun K.k).Sub Unit} {M} :
    letI 𝓕 := F.S.V.family.scale u; letI X (n) := sys (N n) (Fun.map e.emb (A n)); letI P (n) := sys (R n) (A n)
    (∀ᶠ n in hyperfilter ℕ, F.S.V.const (N n) ∧ K.S.V.const (R n) ∧ K.S.V.field (A n) ∧ N n ≤ Fun.map e.emb (R n) ∧ 0 < (X n).rank) →
    (∀ ε > 0, ∀ᶠ n in hyperfilter ℕ,
      Sparse (K.S.V.field.image (Fun.map e.emb)) (N n) (Fun.map e.emb (A n)) ((X n).rank / (P n).rank) (ε * (X n).rank)) →
    (K.S.V.family.scale u).Over M → 0 ≤ Λ →
    𝓕.hull (X * fun n => Fun.sys e.emb.toPoint (M n)) Λ ≤
      𝓕.hull ((fun n => Fun.sys e.emb.toPoint (P n)) * fun n => Fun.sys e.emb.toPoint (M n)) Λ := by
  intro h sp m l
  let c := e.change.toChange.family.scale u
  let X (n) := sys (N n) (Fun.map e.emb (A n))
  let P (n) := sys (R n) (A n)
  have x : (F.S.V.family.scale u).Over X := h.mono fun n ⟨w, _, a, _, p⟩ =>
    Sys.over_sys.2 ⟨w, e.change.toChange_apply (A n) ▸ e.change.toChange.field a, by simpa using p⟩
  have p : (K.S.V.family.scale u).Over P := h.mono fun n ⟨_, r, a, le, p⟩ =>
    Sys.over_sys.2 ⟨r, a, p.trans_le (by simpa using excess_mono₃ le (le_refl (Fun.map e.emb (A n))))⟩
  simp only [← e.change.toChange_sys]
  change Varieties.hull _ (X * c.sys M) Λ ≤ Varieties.hull _ (c.sys P * c.sys M) Λ
  rw [← show (F.S.V.family.scale u).hull (c.sys (P * M)) Λ = (F.S.V.family.scale u).hull (c.sys P * c.sys M) Λ from
    iInf_congr fun _ => (F.S.V.family.scale u).lim_congr ((c.sys_mul p m).mono fun n h => by rw [h]), c.hull (p.mul m) l]
  refine ge_of_tendsto (Change.tendsto_hullIn_hull (p.mul m) l) ((c.eventually_isPad₂ _).mono fun T t => (t.hull_le (x.mul (c.over m)) l).trans ?_)
  have o := T.over
  refine le_of_forall_pos_le_add fun δ z => ?_
  obtain ⟨ε, e0, small⟩ := exists_pos_mul_lt z Λ
  refine le_of_tendsto_of_tendsto (tendsto_hullIn ((c.over o).mul (x.mul (c.over m))) t.unit_pos l)
    ((tendsto_hullIn (o.mul (p.mul m)) t.unit_pos l).add_const δ) ?_
  filter_upwards [h, sp ε e0, o.mul m, p, c.sys_mul o m] with n ⟨w, r, a, le, (x0 : 0 < (X n).rank)⟩ s v p eq
  have κ := t.unit_pos n; have p0 := p.pos; have v0 := v.pos
  have key := s.rawHull_cover_le e (Λ := Λ * T.κ n) (div_pos x0 p0).le w r a le v (by positivity)
  rw [← e.change.toChange_sys] at key
  rw [mul_left_comm, mul_left_comm T.sys, Pi.mul_apply, Pi.mul_apply P, ← eq, Sys.hull_eq_div, Sys.hull_eq_div, Sys.rank_mul, Sys.rank_mul (P n),
    show (c.sys (T.sys * M) n).rank = _ from Sys.rank_map _ K.S.V.le v, div_div, div_le_iff₀ (by positivity)]
  refine key.trans ?_
  grw [← small]
  change (X n).rank / (P n).rank * (P n * _).raw ((K.S.V.family.scale u).const n) _ + ε * (X n).rank * _ * _ ≤ _
  apply le_of_eq; field_simp

end SteinbergRankThree.Descent
