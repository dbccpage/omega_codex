import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.NearlySpanned
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Lin.Sub Filter Topology FormsAsCovers.Tuples Legs
open Grand.Volume (Exact)
open scoped Grand.Volume
variable {A Ω : Lin} [Tensor A] [Tensor Ω] {Z : GaussianFoundations.Flow} {ι : Type} [Finite ι] {δ ε : ℝ} {X N : Ω.Sub ι} {S : Set Site}

theorem exists_cover [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {q : Ω.Sub Unit} (m : k q) (c : S.Countable) (o : On Sᶜ q) {n : ℕ} (l : 1 ≤ n * rk q) :
    ∃ a : Fin n → Op Ω, (∀ i, k (a i).graph ∧ Lies Sᶜ (a i)) ∧ Finset.univ.sup (fun i => img (a i) q) = ⊤ := by
  have : NeZero n := ⟨by rintro rfl; norm_num at l⟩
  obtain ⟨e, T, u, -, d, lies⟩ := Hall.exists_units (Fin n) (Op k.lin) c
  let f := Grand.Variety.emb (Op k.lin) (Op Ω)
  choose a x y z using fun i => exists_img (Q := (f (e i i)).range) m (Grand.Volume.const_range k _) (le_of_mul_le_mul_left (le_trans (le_of_eq (by
    simpa using u.norm_corner (x := 1) (by simp) i)) l) (mod_cast n.pos_of_neZero)) c o
    (Class.map _ (Op.lies_iff.1 (Near.Diagonal.lies_emb ((lies i i).mono d.subset_compl_left))))
  refine ⟨a, fun i => ⟨x i, y i⟩, top_unique ?_⟩
  rw [← img_one (X := ⊤), img_top, ← map_one f, ← u.sum, map_sum]
  exact Finset.sum_induction _ (Op.range · ≤ _) (fun _ _ a b => Op.range_add_le.trans (sup_le a b)) (by simp [← img_top])
    fun i m => (z i).ge.trans (Finset.le_sup (f := fun i => img (a i) q) m)

theorem excess_finsetSup_le_card_mul {I : Type} (s : Finset I) {X Y : I → Ω.Sub ι} (h : ∀ i, exc (X i) (Y i) ≤ δ) : exc (s.sup X) (s.sup Y) ≤ s.card * δ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ k => grw [Finset.sup_cons, Finset.sup_cons, excess_sup_sup, h, k, Finset.card_cons]; simp [add_mul, add_comm]

namespace Plane
variable {E : Plane A Ω Z} {R : E.Place}

theorem IsNear.rk_le (h : E.IsNear R) (Y : A.Sub Unit) {C} (c : E.B C) : rk (E.slow Y ⊓ C) ≤ rk (R.meet Y C) := le_of_forall_pos_le_add fun γ pos => by
  obtain ⟨δ, d, rfl⟩ : ∃ δ > 0, 9 * δ = γ := ⟨γ / 9, by linarith, by ring⟩
  obtain ⟨⟨S, s, y⟩, S', s', x⟩ := And.intro (exists_on Y) (exists_on C)
  obtain ⟨P, ⟨N, n, big, small, pad⟩, t, t'⟩ := ((E.sections Y d).and ((E.off s).and (E.off s'))).exists
  obtain ⟨W, w, o⟩ := exists_on (E.slow N ⊓ C)
  obtain ⟨p, u, sat, val⟩ := pad _ ((s.union s').union w) δ d
  simp only [Set.disjoint_union_left] at u
  replace y : On (P.T ∪ p.U)ᶜ Y := On.mono y (t.union_right u.1.1).subset_compl_right
  replace x : On (P.T ∪ p.U)ᶜ C := On.mono x (t'.union_right u.1.2).subset_compl_right
  have fair := E.rk_le_rk_add_mul_excess (P := P) (E.B.sup (E.mem n) c) (On.mono (Class.sup _ (E.slow.on y) x) (by simp))
  grw [sup_right_comm, excess_sup_right_le, pow_unit, ← Hom.map_sup, Emb.excess_hom_eq, small] at fair
  suffices rk (E.slow N ⊓ C) ≤ rk (R.meet Y C) + 7 * δ by linarith [rk_sup_add_inf (E.slow N) C, rk_sup_add_inf (E.slow Y) C, E.slow.rk_eq N, E.slow.rk_eq Y]
  set M := E.slow N ⊓ C ⊓ E.slow p.V
  set ρ := P.n * rk p.q * rk (E.slow N ⊓ C)
  have thick := E.thick p E.fast E.const
  have same (σ) : exc M (E.fast (E.tr σ p.z) ⊔ E.slow p.D) = exc M (E.slow p.D) - ρ := by
    have : (M ⊔ E.slow p.D) ⊓ E.fast (E.tr σ p.z) = E.slow N ⊓ C ⊓ E.fast (E.tr σ p.z) := by
      have a : (E.slow N ⊔ E.slow p.D) ⊓ E.fast (E.tr σ p.z) ≤ E.slow N := by simpa [E.tr_const, E.const, n, p.const] using (E.res σ).slow.mono sat
      have b := join_pow_inf (On.indep_compl (thick σ).on_D x).symm (On.indep_compl (On.mono (thick σ).on_z le_sup_right) x).symm
      simp only [pow_unit, inf_comm (E.slow p.D), (thick σ).free, sup_bot_eq] at b
      exact le_antisymm (le_inf (le_inf (le_trans (by gcongr; exact inf_le_left.trans inf_le_left) a) ((inf_le_inf (sup_le_sup_right (inf_le_left.trans inf_le_right) _)
        le_sup_right).trans b.le)) inf_le_right) (le_inf (le_sup_of_le_left (inf_le_inf_left _ (thick σ).z_le)) inf_le_right)
    have a := rk_sup_add_inf (M ⊔ E.slow p.D) (E.fast (E.tr σ p.z)); have b := rk_sup_add_inf (E.fast (E.tr σ p.z)) (E.slow p.D)
    have r := rk_meet_pow (On.indep o (thick σ).on_z u.2)
    rw [pow_unit, (thick σ).rk_z] at r; rw [this, r, sup_right_comm, sup_assoc] at a; rw [(thick σ).free, rk_bot] at b
    simp only [exc]; linarith
  have lower := E.excess_pow_le_of_forall p E.fast E.const (u := (Z.real ·)) (by simp [GaussianFoundations.Flow.pos_real]) (N := M) (by simp [M]) fun j =>
    (excess_mono₃ le_rfl (by rw [← E.kernel p _ E.const, pow_unit]; order)).trans (same (Z.real j)).le
  have e := mul_pos d p.pos; have one := P.one_le
  have near := h p.Q (C := M) (θ := rk p.q * rk (E.slow N ⊓ C) - 3 * (δ * rk p.q)) (E.B.inf (E.B.inf (E.mem n) c) (E.mem p.const.1)) fun σ => by
    have := (same σ).ge
    grw [excess_triangle₄ M (E.fast (E.tr σ p.Q) ⊓ E.slow p.V) (_ ⊔ _), excess_inf_le₂, (excess_eq_zero₂ (a := M)).2 inf_le_right] at this
    simp only [← E.kernel p _ E.const, pow_unit, Nat.card_unique, Nat.cast_one, ρ] at this lower ⊢
    nlinarith [(thick σ).excess_sup_inf_le]
  have large := E.le_remainder p R (N := M) (by simp [M])
  have free : rk (R.slow p.Q ⊓ R.slow p.q) ≤ δ * rk p.q := by rw [← Hom.map_inf, Emb.rk_eq]; exact p.free
  have a := exc_sup_inf_le_add_rk (X := R.slow Y) (N := R.fast M) (Q := R.slow p.Q) (q := R.slow p.q) (by
    simpa using congrArg (R.slow ·) (join_pow_inf (On.indep_compl p.thick.on y).symm (On.indep_compl p.on y).symm))
  have ind {Q : A.Sub Unit} (o : On (P.T ∪ p.U) Q) := On.indep_compl (R.on_fast x) (R.on_slow (X := Q) (by rwa [compl_compl]))
  have b := exc_sup_inf_le_add_rk (N := R.fast M) (by simpa only [pow_unit] using join_pow_inf (ind p.thick.on) (ind p.on))
  have v : exc (R.fast M) (R.slow Y ⊔ R.slow p.Q) ≤ δ * rk p.q := by
    grw [← val, ← R.slow.excess_hom_eq, ← R.const (E.k.inf n p.const.1), Hom.map_sup _ Y]; exact excess_mono₃ (R.fast.mono (by simp only [M, Hom.map_inf]; order)) le_rfl
  have r := rk_meet_pow (X := R.meet Y C) (P := R.slow p.q) (Class.inf (Apart _) (R.const p.const.2.2 ▸ (On.indep_compl (R.on_fast (E.slow.on p.on)) (R.on_slow y)).symm) (ind p.on))
  have k := excess_inf_le₂ ((R.fast M ⊔ R.slow p.Q) ⊓ R.slow p.q) (R.slow Y) (R.fast C)
  rw [excess_eq_rank_sub_rank_inf₂] at k
  simp only [pow_unit, Nat.card_unique, Nat.cast_one, Emb.rk_eq] at large r
  rw [(excess_eq_zero₂ (a := R.fast M)).2 (le_sup_of_le_left (R.fast.mono (inf_le_left.trans inf_le_right)))] at b
  exact le_of_mul_le_mul_left (by linarith [rk_mono (show (R.fast M ⊔ R.slow p.Q) ⊓ R.slow p.q ⊓ R.meet Y C ≤ R.meet Y C ⊓ R.slow p.q by order)]) p.pos

theorem IsNear.isSpecial (h : E.IsNear R) (packs : E.k.HasPackings) : R.IsSpecial := fun ι _ Y C c => by
  cases isEmpty_or_nonempty ι
  · exact (rk_le_card _).trans (by simp [rk_nonneg])
  obtain ⟨⟨S, s, x⟩, T, t, y⟩ := And.intro (exists_on (E.generic.meet Y C)) (exists_on (R.meet Y C))
  obtain ⟨Φ, p, k⟩ := packs ι
  obtain ⟨U, u, o⟩ := exists_on Φ
  obtain ⟨g, -, d⟩ := exists_copy Set.countable_empty u (s.union (t.preimage R.j.injective)) (by simp)
  replace o : On _ (perm g Φ) := On.mono (on_image_perm.2 o) d.subset_compl_left
  replace k : E.k (perm g Φ) := by simpa
  have key (R : E.Place) {T} (y : On T (R.meet Y C)) (o : On (R.j ⁻¹' T)ᶜ (perm g Φ)) :
      rk (R.meet (pack (perm g Φ) Y) (pack (E.slow (perm g Φ)) C)) = rk (R.meet Y C) / Nat.card ι := by
    have p := (p.hom (perm g).toHom).hom R.slow.toHom
    rw [Place.meet, Hom.map_pack, Hom.map_pack, R.const k, ← p.packs.pack_inf]
    exact p.rk_pack (On.indep_compl y (R.const k ▸ On.mono (R.on_fast (E.slow.on o)) (by simp)))
  refine (div_le_div_iff_of_pos_right (mod_cast Nat.card_pos (α := ι) : (0 : ℝ) < Nat.card ι)).1 ?_
  rw [← key _ x (On.mono o (Set.compl_subset_compl.2 Set.subset_union_left)), ← key _ y (On.mono o (by simp))]
  exact h.rk_le _ (Class.pack _ (E.mem k) c)

variable [Complete Ω] [Products Ω] [Exact E.B] (packs : E.k.HasPackings)
include packs

theorem exists_even (X : Ω.Sub ι) (d : 0 < δ) : ∃ (P : Diagonal E.tr) (ε : ℝ) (p : P.Pad E.k ε) (N : _), E.B N ∧ N ≤ (E.slow p.V).pow ι ∧ On (P.T ∪ p.U)ᶜ X ∧
    Nat.card ι ≤ P.n * δ ∧ Nat.card ι * (ε * rk p.q) ≤ δ * rk p.q ∧ exc N (X ⊔ (E.slow p.Q).pow ι) ≤ 6 * δ * rk p.q ∧
    ∀ σ, (rk X - 7 * δ) * rk p.q ≤ exc N ((E.fast (E.tr σ p.Q)).pow ι) := by
  obtain ⟨γ, g, wide⟩ := exists_pos_mul_lt d (Nat.card ι)
  obtain ⟨P, ⟨N₀, n₀, big, small⟩, x, large, _, -, -, -, pad⟩ := ((E.eventually_sections X δ d).and ((E.eventually_off X).and ((E.large g).and (E.sections ⊤ d)))).exists
  obtain ⟨ε, e, tiny⟩ := exists_pos_mul_lt d ((2 * P.n + 3) * Nat.card ι)
  obtain ⟨⟨S, s, o⟩, W, w, o'⟩ := And.intro (exists_on X) (exists_on N₀)
  obtain ⟨p, u, -⟩ := pad _ ((s.union P.countable).union w) ε e
  rw [Set.disjoint_union_left] at u
  have one := P.one_le; have pos := p.pos
  replace wide : Nat.card ι ≤ P.n * δ := by grw [← wide, mul_left_comm, ← large, mul_one]
  replace tiny : (2 * P.n + 3) * (Nat.card ι * (ε * rk p.q)) ≤ δ * rk p.q := by grw [← tiny]; linarith
  have t0 : 0 ≤ Nat.card ι * (ε * rk p.q) := by positivity
  have t : Nat.card ι * (ε * rk p.q) ≤ δ * rk p.q := by nlinarith only [tiny, t0, one]
  replace x : On (P.T ∪ p.U)ᶜ X := Set.compl_union .. ▸ On.inter x (On.mono o (Set.disjoint_union_left.1 u.1).1.subset_compl_right)
  have thick := E.thick p E.fast E.const
  have top (σ) : E.fast (E.tr σ P.K) ⊔ E.slow P.K = ⊤ := by
    let v := Z.real (Z.pos σ + 1)
    have a := (E.isNear_res v).isSpecial packs P.K (E.fast_mem (E.tr σ P.K)); have b := rk_sup_add_inf (E.tr σ P.K) (E.tr v P.K)
    have c := rk_sup_add_inf (E.fast (E.tr σ P.K)) (E.slow P.K)
    change rk (E.slow _ ⊓ E.fast _) ≤ rk (E.fast (E.tr v _) ⊓ E.fast _) at a
    rw [← Hom.map_inf, Emb.rk_eq, inf_comm, inf_comm (E.tr v _)] at a
    simp only [P.apart (Z.pos_real _).ge, v, Emb.rk_eq, rk_top] at b c
    exact eq_of_le_of_rk_le le_top (by rw [rk_top]; linarith)
  obtain ⟨N, n, le, best, even⟩ := exists_spread (B := E.B.toClass) (X := X ⊔ (E.slow p.Q).pow ι) (Q := fun σ => (E.fast (E.tr σ p.Q)).pow ι) (Λ := 2 * (P.n + 1))
    (E.B.pow (E.mem p.const.1)) (E.B.pow (E.mem p.const.2.1)) (Lin.Sub.pow_mono (thick 1).D_le) (mul_pos d pos) (by positivity)
    ((E.fills p E.fast E.const fun j => Z.pos_real j).trans (by grw [t]; simp)) (E.B.inf n₀ (E.B.pow (E.fast_mem _))) (inf_le_right.trans (Lin.Sub.pow_mono (thick 1).z_le))
    (fun i j N n a b => ((thick i).exists_move (thick j) (p.thick.map E.slow) (top i) (s.union P.countable) le_sup_right u.1.subset_compl_left (On.mono o le_sup_left) x
      (E.mem p.const.2.1) (E.fast_mem _) (E.fast_mem _) n a b).imp fun M ⟨m, a, b, c, d⟩ => by
        rw [E.kernel p _ E.const] at b c; simp only [← Hom.map_sup] at d
        exact ⟨m, a, b, by linear_combination c + 2 * (P.n + 1 : ℝ) * d + tiny⟩) (le_sup_of_le_right (Lin.Sub.pow_mono (E.slow.mono le_sup_right)))
  have profit : (P.n + 1) * ((rk X - 4 * δ) * rk p.q) ≤ exc N ((E.slow p.D).pow ι) - 2 * (P.n + 1) * exc N (X ⊔ (E.slow p.Q).pow ι) := by
    have i := On.indep o' (thick 1).on_z u.2
    have a := (excess_mono₃ le_rfl (sup_le_sup_left (Lin.Sub.pow_mono (E.slow.mono (le_sup_of_le_left le_sup_left : P.K ≤ p.Q))) X)).trans
      (exc_inf_pow_of_indep i (On.indep (Class.sup _ (On.mono o le_sup_left) (Class.pow _ (On.mono (E.slow.on P.on) le_sup_right))) (thick 1).on_z u.1)).le
    grw [a, excess_eq_rank_sub_rank_inf₂ (N₀ ⊓ _), inf_assoc, ← pow_inf, (thick 1).free, pow_bot, inf_bot_eq, rk_bot, rk_meet_pow i, (thick 1).rk_z] at best
    linear_combination best + P.n * rk p.q * big + 2 * (P.n + 1) * rk p.q * small + rk p.q * ((rk_le_card X).trans wide + d.le)
  refine ⟨P, ε, p, N, n, le, x, wide, t, ?_, fun σ => by linarith [le_of_mul_le_mul_left (profit.trans (by simpa only [Nat.cast_succ] using even σ)) (by positivity)]⟩
  obtain ⟨v, step, same⟩ := E.exists_slides n
  have fair := E.excess_pow_le_of_forall p E.slow (fun _ => rfl) step le (same · _ |>.le)
  have : exc N ((E.slow p.Q).pow ι) ≤ exc N (X ⊔ (E.slow p.Q).pow ι) + (rk X + δ) * rk p.q := by
    have r {Y : A.Sub Unit} (o : On (P.T ∪ p.U) Y) := rk_meet_pow (On.indep_compl (E.slow.on o) x).symm
    have l : (E.slow p.Q).pow ι ≤ (E.slow (p.V ⊔ p.Q)).pow ι := Lin.Sub.pow_mono (E.slow.mono le_sup_right)
    have k := p.thick.le; have z := rk_nonneg X
    rw [inv_mul_cancel_left₀ (by positivity), exc] at k
    grw [excess_triangle₄ N ((X ⊔ (E.slow p.Q).pow ι) ⊓ (E.slow (p.V ⊔ p.Q)).pow ι), excess_inf_le₂, excess_eq_zero₂.2 (le.trans (Lin.Sub.pow_mono (E.slow.mono le_sup_left))),
      add_zero, add_le_add_iff_left, sup_comm X, sup_inf_assoc_of_le _ l, excess_sup_le₂, excess_self₃, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_of_le_right l, r p.thick.on,
      r (Class.sup _ (On.mono p.thick.on_V le_sup_right) p.thick.on), Emb.rk_eq, Emb.rk_eq]
    linear_combination rk X * k + t + ε * rk p.q * rk_le_card X
  exact le_of_mul_le_mul_left (a := (P.n + 1 : ℝ)) (by linear_combination profit + fair + (P.n + 1 : ℝ) * (this + t)) (by positivity)

theorem exists_spans (X : Ω.Sub ι) {γ} (g : 0 < γ) : ∃ F, ∀ R, E.IsNear R → R.Spans F X γ := by
  obtain ⟨δ, d, rfl⟩ : ∃ δ > 0, 17 * δ = γ := ⟨γ / 17, by linarith, by ring⟩
  obtain ⟨P, ε, p, N, n, le, x, wide, t, small, big⟩ := exists_even packs X d
  have one := P.one_le; have pos := p.pos
  have thin : P.n * rk p.q ≤ 1 := by simpa [p.thick.rk_z] using rk_le_card p.z
  obtain ⟨m, lo, hi⟩ : ∃ m : ℕ, 1 ≤ m * rk p.q ∧ m * rk p.q ≤ 1 + rk p.q := ⟨⌈(rk p.q)⁻¹⌉₊, by grw [← Nat.le_ceil, inv_mul_cancel₀ pos.ne'],
    by grw [Nat.ceil_lt_add_one (by positivity), add_mul, inv_mul_cancel₀ pos.ne', one_mul]⟩
  have two : m * rk p.q ≤ 2 := by nlinarith only [hi, thin, one, pos]
  obtain ⟨a, h, top⟩ := exists_cover (E.mem p.const.2.2) x.choose_spec.2.1 (On.mono (E.slow.on p.on) (Set.subset_compl_comm.1 x.choose_spec.1)) (n := m) (by simpa)
  have flat := Flat.remainder (Q := p.Q.pow ι) (E.k.pow p.const.1) (E.k.pow p.const.2.2) (Lin.Sub.pow_mono p.le) n (by simpa)
  refine ⟨_, fun R near => ⟨(Flat.finsetSup .univ (flat.under <| h · |>.1)).mono ?_, ?_, ?_⟩⟩
  · grw [excess_pow, excess_pow, p.thick.le, excess_eq_rank_sub_rank_inf₂, inf_comm, p.free, inv_mul_cancel_left₀ (by positivity), Finset.card_fin]
    linear_combination 2 * (m : ℝ) * t + 2 * δ * two + 13 * d.le
  · refine (excess_mono₃ le_rfl Finset.sup_const_le).trans ((excess_finsetSup_le_card_mul (δ := 7 * δ * rk p.q) _ fun i => ?_).trans (by rw [Finset.card_fin]; linear_combination 7 * δ * two + 3 * d.le))
    rw [show (a i).map E.generic.fast.toHom = a i from Op.graph_inj.1 (by simp)]
    change exc (under _ ((N ⊔ E.slow _) ⊓ E.slow _)) X ≤ _
    grw [excess_mono₃ le_rfl (under_le ⟨_, le_rfl, x.choose_spec.2⟩ (h i).2), exc_under_le, Lax.map_pow, Lax.map_pow,
      exc_sup_inf_le_add_rk (by rw [join_pow_inf (On.indep_compl (E.slow.on p.thick.on) x).symm (On.indep_compl (E.slow.on p.on) x).symm, pow_inf]),
      ← pow_inf, rk_pow, ← Hom.map_inf, Emb.rk_eq, p.free]
    linarith
  · have k := near (p.Q.pow ι) n (by simpa only [Lax.map_pow] using big)
    have := excess_finsetSup_le_card_mul .univ fun i => (exc_under_le (a := (a i).map R.fast.toHom)).trans (show exc (R.slow (p.q.pow ι)) ((R.fast N ⊔ R.slow (p.Q.pow ι)) ⊓ R.slow (p.q.pow ι)) ≤
      (Nat.card ι - rk X + 8 * δ) * rk p.q by rw [excess_of_ge₂ inf_le_right, Emb.rk_eq, rk_pow]; linarith [E.le_remainder p R le])
    have all : (Finset.univ.sup fun i => under ((a i).map R.fast.toHom) (R.slow (p.q.pow ι))) = (R.fast (Finset.univ.sup fun i => img (a i) (E.slow p.q))).pow ι := by
      simp only [Lax.map_pow, under_pow, ← R.const p.const.2.2, img_map]
      induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
      | empty => simp
      | cons _ _ _ e => rw [Finset.sup_cons, Finset.sup_cons, Hom.map_sup, pow_sup, e]
    rw [all, top, Lax.map_top, pow_top, excess_of_ge₂ le_top, rk_top, Finset.card_fin] at this
    have z := rk_nonneg X
    linear_combination this + 8 * δ * two + rk X * lo + (Nat.card ι : ℝ) * hi + rk p.q * wide + δ * thin

theorem IsNear.exists_extends (h : E.IsNear R) : ∃ φ, R.Extends φ := (h.isSpecial packs).exists_extends fun _ _ X _ p => (exists_spans packs X p).imp fun _ k => k R h

theorem IsNear.unique (h : E.IsNear R) {φ ψ} (a : R.Extends φ) (b : R.Extends ψ) (X : Ω.Sub ι) : φ X = ψ X :=
  a.unique (fun _ _ X _ p => (exists_spans packs X p).imp fun _ k => k R h) b X

end Plane
end FormsAsCovers.Summit.Prime
