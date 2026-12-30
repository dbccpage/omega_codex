import Gln.GaussianModel.Foundations.Moduli.Tripod.NearlyEqualRanks
import Gln.GaussianModel.Foundations.Moduli.Tripod.TensorFactor.Subquotient
import Gln.GaussianModel.Foundations.Moduli.Tripod.TensorFactor.Swaps

noncomputable section
namespace GaussianFoundations.Moduli.Tripod
open Lin.Sub Set Filter Topology Galois
variable {Ω : Lin} [Tensor Ω] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {V : Rough Ω ι} {S R : Set Site} {T e δ : ℝ} {N : ℕ}

theorem excess_map₄ (f : Mat ι κ) (A : Ω.Sub ι) (X) : exc (A.map f) X = exc A (X.comap f) := by
  have := rk_exact f (A ⊓ X.comap f); rw [Lin.Sub.map_inf_comap, inf_assoc, inf_eq_right.2 (Lin.Sub.comap_mono f bot_le)] at this
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [rk_exact f A]

@[simps] def carry (V : Rough Ω ι) (f : Ω.Sub ι → Ω.Sub μ) (q : ℝ) : Rough Ω μ :=
  ⟨f V.zero, V.unit / q, fun t => f (V.A t), fun t => f (V.x t), fun t => f (V.m t)⟩

omit [Tensor Ω] in
theorem valid_carry {f : Ω.Sub ι → Ω.Sub μ} {q} (h : V.Valid) (m : Monotone f) (p : 0 < q) : (carry V f q).Valid :=
  ⟨div_pos h.unit_pos p, m.comp h.mono, m.comp_antitone h.anti_x, m.comp_antitone h.anti_m,
    fun t => le_inf (le_inf (m (h.le_A t)) (m (h.zero_x t))) (m (h.zero_m t)), fun t => (m (h.le t)).trans (m.map_inf_le ..)⟩

omit [Tensor Ω] in
theorem in_carry {f : Ω.Sub ι → Ω.Sub μ} {q} {P : Class Ω} (h : V.In P) (l : ∀ X, P X → P (f X)) : (carry V f q).In P :=
  ⟨l _ h.1, fun t => ⟨l _ (h.2 t).1, l _ (h.2 t).2.1, l _ (h.2 t).2.2⟩⟩

theorem like_comap (v : V.Valid) (f : Mat μ ι) (P : Ω.Sub μ) (h : exc (V.A T) (P.map f ⊔ V.zero) ≤ e * V.unit) :
    Like (carry V (P ⊓ ·.comap f) 1) V T e := by
  obtain ⟨S, c, o, p⟩ := Site.exists_large (v.eventually_on.and (eventually_on P))
  refine like_of_map (P := On univ) (q := 1) (.map f) c (valid_carry v (fun _ _ _ => by gcongr) one_pos) v
    (in_carry o fun _ _ => by in_class) o (by simp [Rough.In]) (fun _ _ _ _ => on_univ _) (fun _ => Class.map _)
    (fun κ _ => ⟨.map (f.right κ), fun _ _ _ => Lin.Sub.map_sup .., fun _ _ => by grw [← le_sup_left, excess_map_le₃, one_mul],
      fun _ a _ b => (tens_map (On.indep_compl a b).symm f).symm⟩) (by simp) (map_le_iff.2 inf_le_right) ?_ fun p l => ?_
  · have := nonneg_of_mul_nonneg_left ((exc_nonneg ..).trans h) v.unit_pos
    rw [excess_map₄, size, excess_eq_rank_sub_rank_inf₂, carry_A, carry_zero, ← inf_inf_distrib_left]; simpa [excess_eq_rank_sub_rank_inf₂, inf_assoc]
  have z : V.zero ≤ V.step p := le_inf (le_inf (v.le_A _) (v.zero_x _)) (v.zero_m _)
  rw [show (carry V _ 1).step p = P ⊓ (V.step p).comap f by simp only [Rough.step, carry, Lin.Sub.comap_inf, ← inf_inf_distrib_left],
    Lin.Sub.map_inf_comap, inf_comm, inf_sup_assoc_of_le _ z, dist_of_le inf_le_left, ← excess_eq_rank_sub_rank_inf₂]
  exact (excess_mono₃ (inf_le_left.trans (inf_le_left.trans (v.mono l))) le_rfl).trans h

theorem like_pack {Φ} (v : V.Valid) (h : IsPacking Φ) (c : R.Countable) (p : On R Φ) (k : V.In (On Rᶜ)) :
    Like V (carry V (pack Φ) (Nat.card ι)) T 0 := by
  obtain ⟨S, c, o, r⟩ := Site.exists_large (v.eventually_on.and (Site.eventually_subset c))
  have := h.nonempty; have n : (0 : ℝ) < Nat.card ι := mod_cast Nat.card_pos
  have i {κ : Type} [Finite κ] {X : Ω.Sub κ} (o : On Rᶜ X) := (On.indep_compl p o).symm
  have off : On Sᶜ ≤ (On Rᶜ : Class Ω) := fun _ _ _ o => On.mono o (compl_subset_compl.2 r)
  have m (X) (o : On S X) := Class.pack _ (On.mono p r) o
  refine like_of_map (q := (Nat.card ι)⁻¹) (pack Φ) c v (valid_carry v (fun _ _ => pack_mono) n) o (in_carry o m) k off m
    (fun κ _ => ⟨fun X => (pack (packAlong κ Φ) X).left Unit, fun x y _ => by rw [(h.along κ).pack_sup (i x).base (i y).base, left_sup],
      fun x y => by grw [← le_sup_left, excess_left₂, (h.along κ).excess_pack_eq_mul_rank (i x).base (i y).base, h.rk_base]; simp [mul_comm],
      fun _ _ _ y => by rw [h.pack_tens (i (off y))]; ext; simp [Unique.forall_iff]⟩) (inv_mul_eq_div ..).le le_rfl ?_ fun p _ => ?_
  · simp [size, h.excess_pack_eq_div_card (i (k.2 T).1) (i k.1), div_div_div_cancel_right₀ n.ne']
  · rw [carry_zero, sup_eq_left.2 (pack_mono (X' := V.step p) (le_inf (le_inf (v.le_A _) (v.zero_x _)) (v.zero_m _)))]; simp [Rough.step, h.packs.pack_inf]

theorem exists_pack (k : (⊤ : SubField Ω).HasPackings) (v : V.Near δ) (p : 0 < δ) (l : δ < 1) :
    ∃ W : Rough Ω Unit, W.Near δ ∧ ∀ {Ω' : Lin} [Tensor Ω'] (j : SitedFieldEmbedding Ω Ω') (T), Like (V.map (j ·)) (W.map (j ·)) T 0 := by
  have : Nonempty ι := not_isEmpty_iff.1 fun _ => by
    have := v.rk_step p ((one_le_inv₀ p).2 l.le) 0 0
    rw [le_antisymm ((excess_le_rk₂ ..).trans ((rk_le_card _).trans (by simp))) (exc_nonneg ..)] at this; norm_num at this; linarith
  obtain ⟨Φ, h, -⟩ := k ι; obtain ⟨S, c, o⟩ := v.exists_on; obtain ⟨g, a⟩ := exists_on_compl c Φ
  obtain ⟨R, r, c, a⟩ := On.exists_countable a; replace h := h.perm g; generalize perm g Φ = Φ at *
  have n : (0 : ℝ) < Nat.card ι := mod_cast Nat.card_pos
  replace o := o.on (subset_compl_comm.1 r)
  refine ⟨carry V (pack Φ) _, ⟨valid_carry v.1 (fun _ _ => pack_mono) n, fun t x b y c z => ?_⟩, fun j T => ?_⟩
  · have := h.excess_pack_eq_div_card (On.indep_compl a (o.step (t, b, c))).symm (On.indep_compl a o.1).symm; rw [Rough.step] at this
    simpa only [carry, ← h.packs.pack_inf, this, div_div_div_cancel_right₀ n.ne'] using v.rk_near t x b y c z
  · simpa [carry, Rough.map] using like_pack (T := T) (v.map j.toEmb).1 (h.hom j.toHom) c (j.on a) (o.map fun _ => j.on)

theorem like_factor {B E d} (v : V.Valid) (h : Factor.Factors S B E @d) (c : S.Countable) (o : V.In (On S)) (ob : On S B) (l : V.A T ≤ E.pow ι)
    (b : ∀ t, V.A t ≤ V.A T ∧ V.x t ≤ V.A T ∧ V.m t ≤ V.A T)    (k : exc (V.A T ⊓ B.pow ι) V.zero ≤ e * V.unit) : Like V (carry V d (rk E - rk B)) T (2 * e) := by
  have i := h.induces; have p := i.pos
  let D : Lax Ω Ω := ⟨d, h.off (Class.top _), h.off (Class.bot _), i.le_comap (on_univ _) (on_univ _)⟩
  have m (X : Ω.Sub ι) (o : On S X) : On S (d X) := (on_iff c).2 fun g f => by rw [← h.map_perm X f, On.fixed o f]
  have ex {ι : Type} [Finite ι] (X Y : Ω.Sub ι) : exc (d X) (d Y) = (rk E - rk B)⁻¹ * _ := (eq_inv_mul_iff_mul_eq₀ p.ne').2 (i.rk_sub_mul_exc_eq_exc_ind (on_univ X) (on_univ Y))
  have le {ι : Type} [Finite ι] (X Y : Ω.Sub ι) : exc (d X) (d Y) ≤ (rk E - rk B)⁻¹ * exc X Y := by
    grw [ex, Limit.ind, Limit.ind, excess_sup_sup, excess_inf_right_le, excess_self₃, zero_add]
  have u := v.unit_pos
  have top : size V T - e ≤ exc (d (V.A T)) (d V.zero) / (V.unit / (rk E - rk B)) := by
    have : exc (V.A T) V.zero ≤ exc (Limit.ind B E (V.A T)) (Limit.ind B E V.zero) + e * V.unit := by
      rw [Limit.ind, Limit.ind, inf_eq_left.2 l]; refine (excess_triangle₄ _ (V.A T ⊓ B.pow ι ⊔ V.zero) _).trans (add_le_add ?_ (by rwa [excess_sup_self₃]))
      grw [inf_sup_assoc_of_le _ (v.le_A T), excess_inf_le₂, excess_self₃, zero_add]; exact excess_mono₃ le_sup_right (sup_le_sup_left inf_le_left _)
    rw [ex, size]; field_simp; linarith
  have I : Injects (fun X => V.zero ≤ X ∧ X ≤ V.A T) d V.zero (V.A T) V.unit (V.unit / (rk E - rk B)) e :=
    ⟨by positivity, ⟨le_rfl, v.le_A T⟩, ⟨v.le_A T, le_rfl⟩, fun x y => ⟨⟨le_sup_of_le_left x.1, sup_le x.2 y.2⟩, le_inf x.1 y.1, inf_le_of_left_le x.2⟩, id,
      fun x _ => i.sup (on_univ _) (on_univ _) (x.2.trans l), fun _ _ => by grw [le]; field_simp; rfl, top⟩
  refine like_of_map (P := On univ) d c v (valid_carry v (fun _ _ => D.mono) p) o (in_carry o m) (by simp [Rough.In]) (fun _ _ _ _ => on_univ _) m
    (fun κ _ => ⟨d, fun x y k => i.sup x y (k.trans (by simpa using right_mono (κ := κ) l)), fun _ _ => (excess_mono₃ le_rfl le_sup_left).trans (le ..),
      fun {a b} _ x _ y => ?_⟩) (inv_mul_eq_div ..).le le_rfl (le_trans (by linarith [I.nonneg]) top) fun p _ => ?_
  · have : d (b.tens (B.pow ι ⊔ a)) = d (b.tens a) := by
      rw [tens_sup (by indep) (by indep), ← i.bot_sup (on_univ _), ← sup_assoc, 
        (sup_eq_left (b := b.tens (B.pow ι))).2 (inf_le_right.trans (pow_right B).le), i.bot_sup (on_univ _)]
    rw [← this, tens, inf_comm, i.inf (on_univ _) (on_univ _) (by simp [right_sup]), h.off (Class.left _ y), show d (right κ _) = (d _).right κ from D.map_right _,
      i.bot_sup (on_univ _), inf_comm]; rfl
  have x := And.intro (v.le_A p.1) (b p.1).1; have y := And.intro (v.zero_x p.2.1) (b p.2.1).2.1
  rw [carry_zero, sup_eq_left.2 (D.mono (Y := V.step p) (le_inf (le_inf x.1 y.1) (v.zero_m _)))]
  exact (dist_triangle ..).trans ((add_le_add (I.dist_inf (I.lat x y).2 ⟨v.zero_m p.2.2, (b _).2.2⟩) (dist_inf_inf ..)).trans
    (by have := I.dist_inf x y; simp only [carry, dist_self]; linarith))

theorem excess_le_of_pieces_le (v : V.Near δ) (p : 0 < δ) (l : N ≤ δ⁻¹) {Z} (z : V.zero ≤ Z) (h : ∀ i < N, V.A (i + 1) ⊓ V.x i ≤ Z) :
    exc (V.A N) Z ≤ (4 * N + 1) * δ * V.unit := by
  have r {t a : ℝ} (l : t ≤ δ⁻¹) (q : 0 ≤ a) (k : a ≤ t) : |(rk (V.A t ⊓ V.x a) - rk V.zero) / V.unit - (t - a)| ≤ δ := by
    simpa [v.step_x, q, k, excess_of_ge₂ (le_inf (v.le_A t) (v.zero_x a))] using v.rk_step p l a 0
  have r' {t : ℝ} (l : t ≤ δ⁻¹) (q : 0 ≤ t) := inf_eq_left.2 (v.le_x (t := t) le_rfl) ▸ abs_le.1 (r l le_rfl q)
  have u := v.unit_pos; rw [← div_le_iff₀ u]
  induction N with
  | zero => grw [← z, excess_of_ge₂ (v.le_A _)]; simpa using (r' l (by simp)).2
  | succ n ih =>
    push_cast at l ⊢; have k : n ≤ δ⁻¹ := by linarith
    have m : V.A n ≤ V.A (n + 1) := v.mono (by simp)
    have e := rk_sup_add_inf (V.A n) (V.A (n + 1) ⊓ V.x n); rw [← inf_assoc, inf_eq_left.2 m] at e
    grw [excess_triangle₄ _ (V.A n ⊔ V.A (n + 1) ⊓ V.x n), excess_of_ge₂ (sup_le m inf_le_left), excess_sup_le₂, excess_eq_zero₂.2 (h n (by simp))]
    linear_combination ih k (fun i l => h i (by omega)) + (r' l (by positivity)).2 + (r' k (by simp)).1 + (abs_le.1 (r l n.cast_nonneg (by simp))).1 +
      (abs_le.1 (r k n.cast_nonneg le_rfl)).2 - e / V.unit

def sel (N : ℕ) (f : ι → ℕ) : Mat ι (Fin N) := .ofEntries fun k i => if f i = k then 1 else 0

theorem selectionMatrix_apply {M : Type} [AddCommGroup M] (f : ι → ℕ) (x : ι → M) : (sel N f).app x = fun k : Fin N => Lines.place f x k := by
  have := Fintype.ofFinite ι; simp [sel, Lines.place_apply, Finsupp.single_apply]

def IsStandard (V : Rough Ω ι) (W : Rough Ω (Fin N)) (e : ℝ) : Prop :=
  ∀ K ≤ N, ∀ F, Finset.range K ⊆ F → Like (carry W (.comap (sel N ((↑) : F → ℕ))) 1) V K e

theorem like_standard {V : Rough Ω Unit} {d} (v : V.Near δ) (p : 0 < δ) (l : N ≤ δ⁻¹) (h : Factor.Factors S (V.m 1) (V.A N ⊔ V.m 1) @d)
    (c : S.Countable) (o : V.In (On S)) :
    ∃ W : Rough Ω (Fin N), W.Valid ∧ W.unit = V.unit / exc (V.A N) (V.m 1) ∧ IsStandard V W ((10 * N + 2) * δ) := by
  let P := inter fun i : Fin N => (V.A (i + 1) ⊓ V.x i).comap (.pull fun _ => i)
  let U := carry V (P ⊓ ·.comap (.total _)) 1
  have u : U.Valid := valid_carry v.1 (fun _ _ _ => by gcongr) one_pos
  have i := h.induces; have pu := v.unit_pos; have w := valid_carry (f := d) u (fun _ _ => i.mono (on_univ _) (on_univ _)) i.pos
  have le : P ≤ (V.A N).pow _ := inter_mono fun i => Lin.Sub.comap_mono _ (inf_le_left.trans (v.mono (mod_cast i.2)))
  have top : P ≤ U.A N := le_inf le_rfl (by simpa using le.trans (pow_le_comap _ (.total _)))
  have pieces {K F} (k : K ≤ N) (s : Finset.range K ⊆ F) :
      exc (V.A K) ((P ⊓ .map (sel N ((↑) : F → ℕ)) ⊤).map (.total _) ⊔ V.zero) ≤ (4 * N + 1) * δ * V.unit := by
    refine (excess_le_of_pieces_le v p (le_trans (mod_cast k) l) le_sup_right fun i m => le_sup_of_le_left fun x h => ?_).trans (by gcongr)
    refine mem_map.2 ⟨Pi.single ⟨i, by omega⟩ (x ()), ⟨mem_inter.2 fun j => ?_, mem_map.2 ⟨Pi.single ⟨i, s (by simpa)⟩ (x ()), trivial, ?_⟩⟩, by simp⟩
    · obtain rfl | n := eq_or_ne j ⟨i, by omega⟩
      exacts [by simpa using h, by simp [n]]
    · ext j; rw [sel, Mat.ofEntries_app]; dsimp only; rw [Fintype.sum_eq_single ⟨i, s (by simpa)⟩ (by simp +contextual)]; simp [Pi.single_apply, Fin.ext_iff, eq_comm]
  have a : Like U V N ((4 * N + 1) * δ) := like_comap v.1 _ P (le_trans (by gcongr; exact inf_le_left) (pieces le_rfl subset_rfl))
  have b := like_factor (T := N) (e := N * δ) u h c
    (in_carry o fun _ x => Class.inf _ (Class.inter _ fun _ => Class.comap _ (Class.inf _ (o.2 _).1 (o.2 _).2.1)) (Class.comap _ x)) (o.2 1).2.2
    (inf_le_left.trans (le.trans (pow_mono le_sup_left))) (fun _ => ⟨inf_le_left.trans top, inf_le_left.trans top, inf_le_left.trans top⟩) <| by
    refine (excess_mono₃ ?_ ?_).trans ((excess_inter_le_sum (fun i : Fin N => (V.step (i + 1, i, 1)).comap (.pull fun _ => i)) fun i => V.zero.comap (.pull fun _ => i)).trans ?_)
    · exact fun x h => mem_inter.2 fun i => ⟨mem_inter.1 h.1.1 i, mem_inter.1 h.2 i⟩
    · exact le_inf (inter_mono fun _ => Lin.Sub.comap_mono _ (le_inf (v.le_A _) (v.zero_x _))) ((pow_le_comap V.zero (.total _)).trans (by simp))
    refine (Finset.sum_le_card_nsmul _ _ (δ * V.unit) fun i _ => (excess_comap_le₄ ..).trans ?_).trans (by simp [U, mul_assoc])
    simpa [div_le_iff₀ pu] using (abs_le.1 (v.rk_step p (t := i + 1) (le_trans (mod_cast i.2) l) i 1)).2
  refine ⟨_, w, by simp [U, exc], fun K k F s => ?_⟩
  have := like_comap (T := K) (e := (4 * N + 1) * δ) w (sel N ((↑) : F → ℕ)) ⊤ <| by
    have e := pieces k s; have z := h.off (X := Lin.Sub.map (sel N ((↑) : F → ℕ)) ⊤) (by in_class)
    generalize Lin.Sub.map (L := Ω) (sel N ((↑) : F → ℕ)) ⊤ = Q at e z ⊢
    have : exc (U.A K) (P ⊓ Q ⊔ U.zero) ≤ (4 * N + 1) * δ * V.unit := by
      refine le_trans ?_ ((excess_comap_le₄ (.total (Fin N)) ..).trans e)
      refine (excess_inf_right_le _ _ P).trans' (excess_mono₃ (inf_comm ..).le ?_); rintro x ⟨a, b⟩
      obtain ⟨_, ⟨y, m, rfl⟩, z⟩ := mem_sup_iff_sub.1 (mem_comap.1 a)
      exact Lin.Sub.mem_sup.2 ⟨y, m, x - y, ⟨P.group.sub_mem b m.1, Lin.Sub.mem_comap.2 (by rw [map_sub]; exact z)⟩, by simp⟩
    rw [carry_unit, ← mul_div_assoc, le_div_iff₀' i.pos, show U.unit = _ from div_one _]
    refine le_trans (mul_le_mul_of_nonneg_left (excess_mono₃ le_rfl ?_) i.pos.le) ((i.rk_sub_mul_exc_eq_exc_ind (on_univ (U.A K)) (on_univ (P ⊓ Q ⊔ U.zero))).trans_le ?_)
    · rw [i.sup (on_univ _) (on_univ _) (inf_le_left.trans (le.trans (pow_mono le_sup_left)))]
      exact sup_le_sup_right ((i.mono (on_univ _) (on_univ _) inf_le_right).trans z.le) _
    · grw [Limit.ind, Limit.ind, excess_sup_sup, excess_inf_right_le, excess_self₃, zero_add, this]
  simp only [top_inf_eq] at this
  exact (this.trans ((b.symm.trans a).mono (mod_cast k) le_rfl)).mono le_rfl (by linarith)

theorem imitates_direct (E : Factor.Constant Ω) : Imitates (⊤ : Class Ω) (⊤ : Class E.Direct) := fun I ι _ _ Y _ ε p => by
  obtain ⟨F, h⟩ := (eventually_all.2 fun i => E.eventually_at (Y i)).exists; choose X h using h; have m := E.mass_pos F
  exact ⟨ι, ‹_›, X, _, (E.mass F)⁻¹ * rk ((E.lo F).pow ι), inv_pos.2 m, fun _ => trivial, fun i j => by
    rw [← mul_sub, ← ((h i).inf (h j)).rk_eq]; simpa [m.ne'] using p.le⟩

theorem exists_standard (k : (⊤ : SubField Ω).HasPackings) (v : V.Near δ) (p : 0 < δ) (q : δ < 1 / 2) (n : 1 ≤ N) (l : N ≤ δ⁻¹) :
    ∃ (Ω' : Lin) (_ : Tensor Ω') (j : SitedFieldEmbedding Ω Ω') (W : Rough Ω' (Fin N)), W.Valid ∧ |W.unit⁻¹ - 1| ≤ 2 * δ ∧
      Imitates (⊤ : Class Ω) (⊤ : Class Ω') ∧ ((⊤ : Class Ω).ExactSwaps → (⊤ : SubField Ω').Rich) ∧ IsStandard (V.map (j ·)) W ((10 * N + 2) * δ) := by
  obtain ⟨U, u, H⟩ := exists_pack k v p (by linarith)
  have e : |exc (U.A N) (U.m 1) / U.unit - 1| ≤ 2 * δ := by
    refine le_trans (le_of_eq ?_) ((abs_sub ..).trans ((add_le_add (u.rk_step p l 0 0) (u.rk_step p l 0 1)).trans (two_mul δ).ge))
    rw [u.step_A, u.step_m, excess_of_ge₂ (u.le_A _), excess_of_ge₂ (le_inf (u.le_A _) (u.zero_m _)), excess_eq_rank_sub_rank_inf₂]; congr 1; simp [n]; ring
  let E : Factor.Constant Ω := ⟨U.m 1, U.A N ⊔ U.m 1, right_lt_sup.2 fun h => by rw [excess_eq_zero₂.2 h] at e; norm_num at e; linarith⟩
  obtain ⟨R, r, i, -⟩ := Limit.exists_infinite countable_empty
  obtain ⟨S, c, o, s⟩ := Site.exists_large (u.eventually_on.and (Site.eventually_subset r))
  obtain ⟨d, h⟩ := E.exists_factors c (Limit.nonempty_hotel (i.mono s)).some (o.2 1).2.2 (Class.sup _ (o.2 _).1 (o.2 1).2.2)
  obtain ⟨W, w, a, b⟩ := like_standard (d := @d) (u.map E.ext.toEmb) p l (E.ext.map_sup (U.A N) _ ▸ h) c (o.map fun _ => E.ext.on)
  exact ⟨_, _, E.ext, W, w, by simpa [a, Rough.map] using e, imitates_direct E,
    fun s => .of_hasSwaps (k := ⊤) (fun ι _ _ => let ⟨_, p, _⟩ := k ι; ⟨_, p.hom E.ext.toHom, trivial⟩) (E.exactSwaps s).hasSwaps le_rfl,
    fun K k F s => ((b K k F s).trans (H E.ext K).symm).mono le_rfl (by simp)⟩

end GaussianFoundations.Moduli.Tripod
