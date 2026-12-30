import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.AuxiliarySubspaces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.UniquePoint
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules GaussianFoundations.Laurent Lin.Sub Filter Topology Legs
open Grand.Volume (Exact)
variable {L Ω : Lin} [World L] [Sheaves L] [Places L] {Z : GaussianFoundations.Flow} (c : GaussianFoundations.Curve L Z) {ι : Type} [Finite ι] {α φ ψ : Z → ℝ} {δ ε : ℝ} {S : Set Site}

abbrev funs : SubField L := ⟨c.Alg, c.closed_alg, fun _ _ => c.alg_perm.2⟩

def scalars : SubField (funs c).lin := SubField.preimage (funs c).incl ⟨c.C.toClass, c.closed_const, fun _ _ => c.const_perm.2⟩

def translate (u : Z) : SitedFieldEmbedding (funs c).lin (funs c).lin :=
  (PartialFieldEmb.toSitedFieldEmbedding (⟨c.tr u, fun _ _ _ => c.tr_perm ..⟩ : PartialFieldEmb (funs c) L)).codRestrict _ fun _ _ X => c.alg_tr u ((funs c).incl_mem X)

@[simp] theorem incl_translate (u) (X : (funs c).lin.Sub ι) : (funs c).incl (translate c u X) = c.tr u ((funs c).incl X) := SitedFieldEmbedding.incl_codRestrict ..

@[simp] theorem translate_one (X : (funs c).lin.Sub ι) : translate c 1 X = X := (funs c).incl.eq_iff.1 (by simp)
@[simp] theorem translate_mul (u v) (X : (funs c).lin.Sub ι) : translate c u (translate c v X) = translate c (v * u) X := (funs c).incl.eq_iff.1 (by simp [c.tr_tr])

@[fun_prop] theorem continuous_translate (X : (funs c).lin.Sub ι) : Continuous (translate c · X) :=
  (funs c).incl.isometry.comp_continuous_iff.1 (by simpa [Function.comp_def] using c.continuous_tr ((funs c).incl X))

variable (Ω) [Tensor Ω] in
structure Doubled where
  k : SubField Ω
  leg : Bool → SitedFieldEmbedding (funs c).lin Ω
  packs : (scalars c).HasPackings
  const {ι : Type} [Finite ι] {X : (funs c).lin.Sub ι} : scalars c X → k (leg true X) ∧ leg false X = leg true X
  gen : k ⊔ (leg false).range ⊔ (leg true).range = ⊤
  slide (t : ℝ) : ∃ (u : Z) (τ : SitedFieldEmbedding Ω Ω), Z.pos u = t ∧ k ⊔ (leg false).range ≤ .equalizer τ (.id Ω) ∧ ∀ Y : (funs c).lin.Sub Unit, τ (leg true Y) = leg true (translate c u Y)

variable {c} [RegularDivisors L] [MovingDivisors c] [Graphs c] [PurePlaces c] [GraphHeights c] [GraphBoxes c]

theorem K_add (F : Factor c.square) (p : IsProfile φ) (q : IsProfile ψ) (h : ∀ σ, φ σ = 0 ∨ ψ σ = 0) : F.K (φ + ψ) = F.K φ ⊓ F.K ψ := by
  rw [← F.K_sup p q]; congr; ext σ; have := p.1 σ; have := q.1 σ; obtain e | e := h σ <;> simp_all

theorem eventually_diagonal (F : Factor c.square) : ∀ᶠ α in c.square.thin, ∀ n : ℕ, n * mass α = F.width →
    ∃ P : Diagonal (translate c), P.n = n ∧ P.T = F.sites ∧ (funs c).incl P.K = F.K α := by
  obtain ⟨δ, d, near⟩ := Metric.continuous_iff.1 Z.continuous_pos 1 _ one_half_pos
  filter_upwards [c.square.eventually_diagonal (half_pos d), c.square.eventually_mass_le (half_pos F.width_pos)] with α diag light n e
  have p (u) := (diag.thin.shift u).1; have pos := diag.mass_pos
  obtain ⟨K, k⟩ := (funs c).exists_incl (F.alg_K α)
  have tr (u) : (funs c).incl (translate c u K) = F.K (Z.shift u α) := by rw [incl_translate, k]; exact F.tr_K diag.thin.1 u
  have apart {u v} (l : Z.pos u + 1 ≤ Z.pos v) (σ) : Z.shift u α σ = 0 ∨ Z.shift v α σ = 0 := by
    by_contra! h
    have a := near _ ((diag.thin.3 h.1).trans_lt (half_lt_self d)); have b := near _ ((diag.thin.3 h.2).trans_lt (half_lt_self d))
    simp [abs_lt] at a b; linarith [a.2, b.1]
  have r := F.rk_K diag.thin.1
  rw [max_eq_left (by linarith), ← k, Emb.rk_eq] at r
  refine ⟨⟨n, _, K, F.countable, (funs c).incl.on_iff.1 (k ▸ F.on_K α), mul_left_cancel₀ F.width_pos.ne' (by linear_combination e - n * r), fun {u v} l => (funs c).incl.eq_iff.1 ?_,
    fun {u} h => (funs c).incl.eq_iff.1 ?_⟩, rfl, rfl, k⟩
  · have a := F.rk_K ((p u).add (p v)); have x := F.rk_K (p u); have y := F.rk_K (p v)
    rw [K_add F (p u) (p v) (apart l), mass_add (p u) (p v)] at a; simp only [mass_shift] at a x y
    rw [max_eq_left (by linarith)] at a x y; rw [Hom.map_sup, tr, tr, Lax.map_top]
    exact F.eq_of_le le_top (by rw [rk_top, Nat.card_unique, Nat.cast_one]; linear_combination a - x - y - F.width * rk_sup_add_inf (F.K (Z.shift u α)) (F.K (Z.shift v α)))
  have (j : ℕ) : ∃ φ, IsProfile φ ∧ mass φ = j * mass α ∧ (Finset.range j).inf (fun i => F.K (Z.shift (u i) α)) = F.K φ ∧ ∀ i ≥ j, ∀ σ, φ σ = 0 ∨ Z.shift (u i) α σ = 0 := by
    induction j with
    | zero => exact ⟨0, IsOpenProfile.zero.profile, by simp⟩
    | succ j ih =>
      obtain ⟨φ, q, m, e, d⟩ := ih
      refine ⟨_, q.add (p (u j)), by simp [mass_add q (p _), m, add_mul], by rw [K_add F q (p _) (d j le_rfl), Finset.range_add_one, Finset.inf_insert, e, inf_comm], fun i l σ => ?_⟩
      have := apart (u := u j) (v := u i) (by simp only [h]; norm_cast; omega) σ; have := d i (by omega) σ
      dsimp only [Pi.add_apply]; grind
  obtain ⟨φ, q, m, eq, -⟩ := this n
  simpa only [Hom.map_finsetInf, tr, eq, Lax.map_bot, F.T_width, inf_top_eq] using F.K_inf_T_eq_bot q le_rfl (m.trans e).ge

variable (c) in
def serving (Y : (funs c).lin.Sub Unit) (S : Set Site) (δ : ℝ) : Set (Diagonal (translate c)) := {P | Disjoint S P.T ∧ 1 ≤ P.n * δ ∧ ∃ N, scalars c N ∧ rk Y ≤ rk N + δ ∧
  P.n * exc N (Y ⊔ P.K) ≤ δ ∧ ∀ S : Set Site, S.Countable → ∀ ε > 0, ∃ p : P.Pad (scalars c) ε, Disjoint S p.U ∧ (N ⊔ p.D) ⊓ p.z ≤ N ∧ exc (N ⊓ p.V) (Y ⊔ p.Q) ≤ δ * rk p.q}

theorem exists_serving (Y : (funs c).lin.Sub Unit) (s : S.Countable) (pos : 0 < δ) : ∃ (R : Set Site) (w : ℝ), R.Countable ∧ ∀ F : Factor c.square, HasTriangle F → w ≤ F.width →
    Disjoint R F.sites → ∀ᶠ α in c.square.thin, ∀ P : Diagonal (translate c), P.T = F.sites → (funs c).incl P.K = F.K α → P ∈ serving c Y S δ := by
  obtain ⟨γ, g, rfl⟩ : ∃ γ > 0, 4 * γ = δ := ⟨δ / 4, by linarith, by ring⟩
  obtain ⟨X, x, near⟩ := Metric.mem_closure_iff.1 ((funs c).incl_mem Y) γ g
  obtain ⟨⟨R, r, oX⟩, R', r', oY⟩ := And.intro (exists_on X) (exists_on ((funs c).incl Y))
  obtain ⟨w, wide⟩ := (eventually_sections (C := c.square) (c.alg_of_expr x) (c.isBundle_of_expr x) g).exists
  refine ⟨_, w, s.union (r.union r'), fun F tri l d => ?_⟩
  simp only [Set.disjoint_union_left] at d
  replace oX := On.mono oX d.2.1.subset_compl_right
  filter_upwards [eventually_values F (c.alg_of_expr x) oX g (wide F l oX), c.square.eventually_diagonal g, c.square.eventually_mass_le F.width_pos,
    c.square.eventually_mass_le (mul_pos F.width_pos pos)] with α ⟨val, gen, m⟩ diag le thin P t k
  have n : P.n * (1 - rk (F.K α)) = 1 := by rw [← k, Emb.rk_eq, P.rank]
  rw [dist_eq_excess_add_excess] at near
  replace val : exc (F.Γ X) ((funs c).incl Y ⊔ F.K α) ≤ 2 * γ * (1 - rk (F.K α)) := by
    have := exc_sup_pow_of_indep (On.indep_compl (F.on_K α) oX).symm (On.indep oY (F.on_K α) d.2.2)
    rw [pow_unit] at this; grw [excess_triangle₄ _ (X ⊔ F.K α), excess_sup_le₂, excess_eq_zero₂.2 le_sup_right, this, val]
    nlinarith [exc_nonneg ((funs c).incl Y) X, show rk (F.K α) ≤ 1 by simpa using rk_le_card (F.K α)]
  obtain ⟨N, e⟩ := (funs c).exists_incl (c.alg_of_const (F.const_Γ X))
  refine ⟨t ▸ d.1, n.ge.trans (mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left (m.trans_le thin) F.width_pos) P.n.cast_nonneg), N, (congrArg (c.C ·) e).mpr (F.const_Γ X), ?_, ?_, fun S s ε z => ?_⟩
  · rw [← (funs c).incl.rk_eq, ← (funs c).incl.rk_eq N, e]; linarith [wide F l oX, excess_swap₂ ((funs c).incl Y) X, exc_nonneg X ((funs c).incl Y)]
  · grw [← (funs c).incl.excess_hom_eq, Hom.map_sup, e, k, val]; linear_combination 2 * γ * n + 2 * g.le
  obtain ⟨U, V, D, z, q, r, u, d, r0, const, alg, h, le, on, rank, free, sat, small⟩ := tri.exists_pad diag le ((funs c).incl Y) (c.alg_of_expr x) oX s (lt_min z g)
  obtain ⟨V, rfl⟩ := (funs c).exists_incl (c.alg_of_const const.1); obtain ⟨D, rfl⟩ := (funs c).exists_incl (c.alg_of_const const.2.1)
  obtain ⟨q, rfl⟩ := (funs c).exists_incl (c.alg_of_const const.2.2); obtain ⟨z, rfl⟩ := (funs c).exists_incl alg
  replace small := small.trans (show _ ≤ 4 * γ * ((1 - rk (F.K α)) * r) by
    have : 0 < 1 - rk (F.K α) := pos_of_mul_pos_right (one_pos.trans_eq n.symm) P.n.cast_nonneg
    grw [min_le_right, ← gen, val]; linarith)
  rw [Emb.rk_eq] at rank; rw [← rank] at h small; rw [eq_inv_of_mul_eq_one_right n] at h rank
  have one := P.one_le
  have q0 : 0 < rk q := by rw [rank]; positivity
  obtain rfl : P.n * rk q = r := by rw [rank]; field_simp
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, b₁, b₂, b₃⟩ := h
  simp only [← e, ← k, ← t, ← Hom.map_sup, ← Hom.map_inf, ← (funs c).incl.map_bot (ι := Unit), SitedFieldEmbedding.on_iff, Emb.le_iff, Emb.eq_iff, Emb.excess_hom_eq, Emb.rk_eq]
    at a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ b₁ b₂ b₃ le on free sat small
  exact ⟨⟨U, V, D, z, q, u, const, ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, b₁, by grw [b₂, min_le_left], b₃⟩, q0, le, on, by rw [free, rk_bot]; positivity⟩, d, sat, small⟩

variable (c) in
def diagonals : Filter (Diagonal (translate c)) := ⨅ i : (funs c).lin.Sub Unit × {S : Set Site // S.Countable} × Set.Ioi (0 : ℝ), 𝓟 (serving c i.1 i.2.1 i.2.2)

instance : (diagonals c).NeBot := (hasBasis_iInf_principal_finite _).neBot_iff.2 fun {t} fin => by
  choose R w r h using fun i : (funs c).lin.Sub Unit × {S : Set Site // S.Countable} × Set.Ioi (0 : ℝ) => exists_serving i.1 i.2.1.2 i.2.2.2
  obtain ⟨n, pos, l⟩ := ((eventually_gt_atTop 0).and (fin.eventually_all.2 fun i _ => tendsto_natCast_atTop_atTop.eventually_ge_atTop (w i))).exists
  obtain ⟨F, e, d, tri⟩ := exists_triangle c (fin.countable.biUnion fun i _ => r i) pos
  obtain ⟨α, ⟨n, m⟩, diag, all⟩ := ((c.square.frequently_thin F.width_pos).and_eventually ((eventually_diagonal F).and
    (fin.eventually_all.2 fun i m => h i F tri (e ▸ l i m) (Set.disjoint_iUnion₂_left.1 d i m)))).exists
  exact (diag n m).imp fun P k => Set.mem_iInter₂.2 (all · · P k.2.1 k.2.2)

theorem eventually_serving (Y) (s : S.Countable) (d : 0 < δ) : ∀ᶠ P in diagonals c, P ∈ serving c Y S δ := mem_iInf_of_mem (Y, ⟨S, s⟩, ⟨δ, d⟩) (mem_principal_self _)

namespace Doubled
variable [Tensor Ω] [Complete Ω] (D : Doubled Ω c)

abbrev plane : Plane (funs c).lin Ω Z where
  k := scalars c
  B := D.k ⊔ (D.leg false).range
  slow := D.leg true
  mem h := SubField.sup_left (D.const h).1
  fast := D.leg false
  tr := translate c
  fast_mem X := SubField.sup_right ((D.leg false).range_self X)
  const h := (D.const h).2
  tr_const u _ h := (funs c).incl.eq_iff.1 ((incl_translate ..).trans (c.tr_const h))
  slide t := let ⟨u, τ, a, b, c⟩ := D.slide t; ⟨u, τ.toEmb, a, b, c⟩
  gen {P} closed low all ι _ X := by
    let Q : SubField Ω := ⟨⟨fun X => ∀ g, P (perm g X), by simp [P.top], fun x y g => by simpa using P.inf (x g) (y g), fun x g => by simpa using P.map (x g),
      fun x g => by simpa using P.comap (x g)⟩, fun ι _ => by simpa only [Set.ofPred_forall] using! isClosed_iInter fun g => (closed ι).preimage (perm g).isometry.continuous,
      fun h _ x g => by simpa [perm_mul] using x (g * h)⟩
    refine perm_one X ▸ (D.gen.ge.trans (sup_le (c := Q) (fun _ _ _ x g => low (by simpa)) ((SitedFieldEmbedding.range_le _).2 fun _ _ Y => ?_)) (X := X) trivial 1)
    obtain ⟨_, q, e⟩ := c.alg_le (P := ((Q.preimage (D.leg true)).image (funs c).incl).toClass) (SubField.closed _) (fun _ _ X x => by
      obtain ⟨X, rfl⟩ := (funs c).exists_incl (c.alg_of_const x)
      exact ⟨X, fun g => low (SubField.sup_left (by simpa using (D.const x).1)), rfl⟩)
      (fun g z => ((funs c).exists_incl (c.alg_of_expr (c.expr_copy g z))).imp fun Y e => ⟨fun g => by simpa using all (perm g Y), e⟩) ((funs c).incl_mem Y)
    exact (funs c).incl.eq_iff.1 e ▸ q
  thin := diagonals c
  off s := (eventually_serving ⊤ s one_pos).mono fun _ => And.left
  large d := (eventually_serving ⊤ Set.countable_empty d).mono fun _ h => h.2.1
  sections Y _ d := (eventually_serving Y Set.countable_empty d).mono fun _ h => h.2.2

variable [Products Ω] [Exact D.k]

instance : Exact D.plane.B := let ⟨p, e⟩ := ‹Exact D.k›
  ⟨fun ι _ _ => (p ι).imp fun _ => .imp_right SubField.sup_left, fun t s c g R r f => (e t s c g R r f).imp fun _ => .imp_left SubField.sup_left⟩

def val (σ : Z) : Spec Ω Ω := ((D.plane.isNear_res σ).exists_extends D.packs).choose

theorem extends_val (σ) : (D.plane.res σ).Extends (D.val σ) := ((D.plane.isNear_res σ).exists_extends D.packs).choose_spec

theorem continuous_val (X : Ω.Sub ι) : Continuous (D.val · X) := continuous_of_uniform_approx_of_continuous fun u m => by
  obtain ⟨ε, e, h⟩ := Metric.mem_uniformity_dist.1 m
  obtain ⟨F, s⟩ := Plane.exists_spans (E := D.plane) D.packs X (show 0 < ε / 6 by linarith)
  obtain ⟨κ, _, Y, C, f, -, eq, -⟩ := (s _ (D.plane.isNear_res 1)).flat
  exact ⟨(F <| D.plane.res ·), (by fun_prop : Continuous fun σ => (D.leg false (translate c σ Y) ⊓ C).map f).congr fun σ => (eq (D.plane.res σ)).symm,
    fun σ => h (by linarith [(D.extends_val σ).dist_le (s _ (D.plane.isNear_res σ)), dist_comm (D.val σ X) (F (D.plane.res σ))])⟩

theorem natural {P : D.plane.Place} {φ : Spec Ω Ω} (near : D.plane.IsNear P) (p : P.Extends φ) (ψ : Spec Ω Ω) (τ τ' : Emb Ω Ω)
    (slow : ∀ ⦃ι : Type⦄ [Finite ι] (Y : (funs c).lin.Sub ι), ψ (τ (D.leg true Y)) = τ' (P.slow Y))
    (fast : ∀ ⦃ι : Type⦄ [Finite ι] ⦃C : Ω.Sub ι⦄, D.plane.B C → ψ (τ C) = τ' (P.fast C)) (X : Ω.Sub ι) : ψ (τ X) = τ' (φ X) := .symm <| by
  refine eq_of_le_of_rk_le (excess_eq_zero₂.1 (le_antisymm (le_of_forall_pos_le_add fun ε e => ?_) (exc_nonneg ..))) (by simp)
  obtain ⟨F, s⟩ := Plane.exists_spans (E := D.plane) D.packs X (show 0 < ε / 7 by linarith)
  obtain ⟨⟨κ, _, Y, C, f, b, eq, flat⟩, le, -⟩ := s P near
  have sub : ψ (τ (D.plane.generic.meet Y C)) ≤ τ' (P.meet Y C) := by
    rw [Hom.map_inf, Hom.map_inf]; exact (ψ.inf_le ..).trans (inf_le_inf (slow Y).le (fast b).le)
  have : exc (τ' (F P)) (ψ (τ (F D.plane.generic))) ≤ ε / 7 := by
    grw [eq, eq, Hom.map_map, Hom.map_map, ← ψ.map_le, excess_map_le₃, excess_of_ge₂ sub, ψ.rk_eq, τ.rk_eq, τ'.rk_eq, flat P, add_sub_cancel_left]
  grw [excess_triangle₄ _ (τ' (F P)), excess_triangle₄ (τ' (F P)) (ψ (τ (F D.plane.generic))), this, ψ.excess_spec_le, τ.excess_hom_eq, le, τ'.excess_hom_eq, excess_le_dist₂, dist_comm, p.dist_le (s P near)]
  linarith

end Doubled
end FormsAsCovers.Summit.Prime
