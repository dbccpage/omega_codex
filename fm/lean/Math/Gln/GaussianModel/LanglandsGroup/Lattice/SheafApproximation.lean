import Gln.GaussianModel.LanglandsGroup.Lattice.Steps

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Sheaf Lin.Sub Filter Topology Finset
open GaussianFoundations.Probe (Separate)

variable {L L' : Lin} [World L] [World L'] {ι κ α : Type} [Finite ι] [Finite κ] [Fintype α] {V V' : L.Div} {X : L.Sub ι} {Y : α → L.Sub ι}
  {J : α → L.Div} {δ ε η : ℝ} {B : L.Sub κ}

namespace Lattices
variable [Core L] {F E : L.Sheaf ι} {I : L.Sheaf Unit}

structure Near (V : L.Div) (ε : ℝ) (F : L.Sheaf ι) : Prop where
  le_rk : Nat.card ι - ε ≤ rk (sat F)
  len_le : len F ((ideal V).pow ι) ≤ ε
  height_le : height F ≤ Nat.card ι * ddeg V + ε

theorem near_unit : Near V ε I ↔ 1 - ε ≤ rk (sat I) ∧ len I (ideal V) ≤ ε ∧ height I ≤ ddeg V + ε :=
  ⟨fun ⟨a, b, c⟩ => by simp_all, fun _ => by constructor <;> simp_all⟩

theorem nearIdeal_iff {f : Mat κ Unit} (p : 0 ≤ V) (b : Bdl B) : NearIdeal V ε f B ↔ Near V ε ((sheaf B).map f) := by
  rw [near_unit, height_map_sheaf f b, Hom.map_map, sat_sheaf b, ← pow_unit (ideal V), ← lenAt_eq_len p f b]
  exact ⟨fun h => ⟨h.2, h.3, h.4⟩, fun h => ⟨b, h.1, h.2.1, h.2.2⟩⟩

theorem Near.pow (h : Near V ε I) : Near V (Nat.card ι * ε) (I.pow ι) := by
  obtain ⟨a, b, c⟩ := near_unit.1 h
  have p : (0 : ℝ) ≤ Nat.card ι := Nat.cast_nonneg _
  constructor <;> simp only [Lax.map_pow, rk_pow, len_pow, height_pow] <;> nlinarith

theorem le_height_inf (p : 0 ≤ V) (F : L.Sheaf ι) : rk (sat F) * ddeg V ≤ height (F ⊓ (ideal V).pow ι) := by
  grw [← height_anti (inf_le_inf_right _ (le_sheaf_sat F)) (by simp [sat_sheaf_le]), height_inf_ideal p (isBundle_sat F)]
  exact le_add_of_nonneg_left (Degrees.ht_nonneg (isBundle_sat F))

theorem Near.len_sup_le (h : Near V δ F) (p : 0 ≤ V) (n : Neutral X) (G : L.Sheaf ι) :
    len G (sheaf X ⊔ F) ≤ len G (sheaf X ⊔ (ideal V).pow ι) + δ * (3 + 2 * ddeg V) := by
  have d := divisor_degree_nonneg p
  have a : len F (G ⊔ (sheaf X ⊔ (ideal V).pow ι)) ≤ δ := (len_mono le_rfl (by order) (by simp)).trans h.len_le
  have b : len (sheaf X ⊓ F) ((ideal V).pow ι) ≤ δ := (len_mono inf_le_right le_rfl (by simp)).trans h.len_le
  rw [len, show F ⊔ (G ⊔ (sheaf X ⊔ (ideal V).pow ι)) = G ⊔ (sheaf X ⊔ F) ⊔ (ideal V).pow ι by ac_rfl] at a
  rw [len_eq] at b
  have r : Nat.card ι - δ ≤ rk (sat (G ⊔ (sheaf X ⊔ F))) := h.le_rk.trans (rk_mono (sat.mono (by order)))
  have r' : rk X - δ ≤ rk (sat (sheaf X ⊓ F)) := by
    rw [Hom.map_inf, sat_sheaf n.1]; linarith [rk_sup_add_inf X (sat F), rk_le_card (X ⊔ sat F), h.le_rk]
  have m : height ((ideal V).pow ι) = Nat.card ι * ddeg V := by rw [height_pow, height_ideal p]
  simp only [len]
  linarith [height_sup_add_inf (G ⊔ (sheaf X ⊔ F)) ((ideal V).pow ι), (mul_le_mul_of_nonneg_right r d).trans (le_height_inf p _),
    (mul_le_mul_of_nonneg_right r' d).trans (le_height_inf p _), height_sup_add_inf (sheaf X) F, height_sup_add_inf (sheaf X) ((ideal V).pow ι),
    height_inf_ideal p n.1, n.2, h.height_le]

structure Approx (Y : α → L.Sub ι) (J : α → L.Div) (η : ℝ) (E : L.Sheaf ι) : Prop where
  exc_le (X : L.Sub ι) : exc X (sat E) ≤ η
  height_le {X : L.Sub ι} : Bdl X → height (sheaf X ⊓ E) ≤ -latDeg Y J X + η
  le_latDeg {G} : G ≤ E → -height G - η ≤ latDeg Y J (sat G)

theorem approx {F : α → L.Sheaf ι} (y : ∀ k, Neutral (Y k)) (s : Separate J) (h : ∀ k, Near (J k) δ (F k)) (l : ∑ _k : α, δ ≤ η)
    (l' : ∑ k, δ * (3 + 2 * ddeg (J k)) ≤ η) : Approx Y J η (univ.inf fun k => sheaf (Y k) ⊔ F k) where
  exc_le X := by
    refine le_trans ?_ l
    induction (univ : Finset α) using Finset.cons_induction with
    | empty => simp [exc]
    | cons a t n ih =>
      grw [inf_cons, sum_cons, Hom.map_inf, excess_inf_le₂, ih, add_le_add_iff_right, exc, rk_le_card]
      linarith [(h a).le_rk, rk_mono (sat.mono (le_sup_right (a := sheaf (Y a)) (b := F a)))]
  height_le {X} x := by
    have (t : Finset α) : len (sheaf X) (t.inf fun k => sheaf (Y k) ⊔ F k) ≤ ∑ k ∈ t, (excessLength (J k) X (Y k) + δ * (3 + 2 * ddeg (J k))) := by
      induction t using Finset.cons_induction with
      | empty => simp
      | cons a t n ih =>
        grw [inf_cons, sum_cons, inf_comm, len_inf_eq, ih, (h a).len_sup_le (s.nonneg a) (y a), excessLength_eq_len (s.nonneg a) x (y a).1,
          len_mono inf_le_left le_rfl (by simp), add_comm]
    have := this univ
    rw [len_eq, height_sheaf x, sum_add_distrib] at this; rw [latDeg]; linarith
  le_latDeg {G} le := by
    grw [← le_latDeg_sat (fun k => (y k).1) s G, ← l]; gcongr with k m
    grw [len_mono (le.trans (inf_le m)) le_rfl (by simp), len_sup_sup le_rfl (by simp), len_self, zero_add, (h k).len_le]

theorem eventually_approx (y : ∀ k, Neutral (Y k)) (s : Separate J) (p : 0 < η) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ I : α → L.Sheaf Unit, (∀ k, Near (J k) ε (I k)) → Approx Y J η (univ.inf fun k => sheaf (Y k) ⊔ (I k).pow ι) := by
  have small {g : ℝ → ℝ} (c : Continuous g) (z : g 0 = 0) : ∀ᶠ ε in 𝓝[>] 0, g ε ≤ η := nhdsWithin_le_nhds ((c.tendsto' 0 0 z).eventually_le_const p)
  filter_upwards [small (g := fun ε => ∑ _k : α, Nat.card ι * ε) (by fun_prop) (by simp),
    small (g := fun ε => ∑ k, Nat.card ι * ε * (3 + 2 * ddeg (J k))) (by fun_prop) (by simp)] with ε a b I h using approx y s (fun k => (h k).pow) a b

theorem height_inf_map (x : Bdl X) (b : Bdl B) (f : Mat κ ι) : height (sheaf X ⊓ (sheaf B).map f) = ht (B ⊓ X.comap f) - ht (B ⊓ ker f) := by
  rw [inf_comm, ← map_inf_comap, ← sheaf_comap f x, ← sheaf_inf b (Bdl.comap x), height_map_sheaf f (by in_class), inf_assoc,
    inf_eq_right.2 (comap_mono f bot_le)]

theorem eventually_abs_height (y : ∀ k, Bdl (Y k)) (s : Separate J) (x : Bdl X) (p : 0 < ε) :
    ∀ᶠ η in 𝓝[>] 0, ∀ E, Approx Y J η E → |height (sheaf X ⊓ E) + latDeg Y J X| ≤ 2 * ε := by
  obtain ⟨r, r0, h⟩ := Metric.isOpen_iff.1 ((latSuper y s).closed (latDeg Y J X + ε)).isOpen_compl X fun h => (lt_add_of_pos_right _ p).not_ge h.2
  filter_upwards [Ioo_mem_nhdsGT r0, Ioo_mem_nhdsGT p] with η a b E k
  have : latDeg Y J (sat (sheaf X ⊓ E)) < latDeg Y J X + ε := not_le.1 fun l => h (by
    rw [Metric.mem_ball, Hom.map_inf, sat_sheaf x, dist_of_le inf_le_left, ← excess_eq_rank_sub_rank_inf₂]; exact (k.exc_le X).trans_lt a.2) ⟨isBundle_sat _, l⟩
  rw [abs_le]; constructor <;> linarith [k.height_le x, k.le_latDeg (inf_le_right (a := sheaf X)), b.2]

end Lattices
open Lattices

variable {F₀ F : SubField L}

theorem NearIdeal.ext {f : Mat κ Unit} (h : NearIdeal V ε f B) (φ : Ext L L') : NearIdeal (φ.div V) ε f (φ B) := by
  refine ⟨φ.bdl_iff.2 h.bdl, by simpa only [← Hom.map_map, φ.rk_eq] using h.le_rk, φ.lenAt_eq V f B ▸ h.lenAt_le, ?_⟩
  have := h.ht_le
  rw [← φ.ht_eq h.bdl, ← φ.ht_eq (Bdl.inf h.bdl (Bdl.comap Bdl.bot)), ← φ.divisorDegree_div] at this
  simpa only [Hom.map_inf, Hom.map_comap, Lax.map_bot] using this

theorem DivOver.mono (h : DivOver F₀ V) (l : F₀ ≤ F) : DivOver F V := fun ε e => let ⟨_, _, f, B, m, n⟩ := h ε e; ⟨_, _, f, B, l m, n⟩

theorem DivOver.ext (h : DivOver F V) (φ : Ext L L') : DivOver (F.image φ.toFieldEmbedding) (φ.div V) := fun ε e =>
  let ⟨_, _, f, B, m, n⟩ := h ε e; ⟨_, _, f, φ B, ⟨B, m, rfl⟩, n.ext φ⟩

theorem DivMap.divOver {σ : PartialFieldEmb F L'} {V'} (h : DivMap σ V V') : DivOver F V := fun ε e => let ⟨_, _, f, B, m, n, _⟩ := h ε e; ⟨_, _, f, B, m, n⟩

theorem divOver_iff [Core L] (p : 0 ≤ V) : DivOver F V ↔ ∀ ε > 0, ∃ I : L.Sheaf Unit, images F.toClass I ∧ Near V ε I :=
  forall₂_congr fun _ _ => ⟨fun ⟨_, _, f, B, m, n⟩ => ⟨_, ⟨_, _, B, f, m, n.bdl, rfl⟩, (nearIdeal_iff p n.bdl).1 n⟩,
    fun ⟨_, ⟨_, _, B, f, m, b, e⟩, n⟩ => ⟨_, _, f, B, m, (nearIdeal_iff p b).2 (e ▸ n)⟩⟩

theorem DivOver.add (h : DivOver F V) (h' : DivOver F V') (p : 0 ≤ V) (p' : 0 ≤ V') : DivOver F (V + V') := by
  refine (divOver_iff (add_nonneg p p')).2 fun ε e => ?_
  obtain ⟨I, m, n⟩ := (divOver_iff p).1 h _ (half_pos e)
  obtain ⟨H, a, m', n'⟩ : ∃ H, Sheaf.Apart I H ∧ images F.toClass H ∧ Near V' (ε / 2) (ι := Unit) H := by
    obtain ⟨H, m, n⟩ := (divOver_iff p').1 h' _ (half_pos e)
    obtain ⟨g, a⟩ := exists_apart I H
    refine ⟨_, a, images_move (fun _ => F.perm_mem g) m, ?_⟩
    rw [near_unit, ← move_ideal g, len_move]; simpa using near_unit.1 n
  rw [near_unit] at n n'
  have r := rk_le_one (sat I); have r' := rk_le_one (sat H)
  refine ⟨I * H, images_smul (fun g _ => F.perm_mem g) m m', near_unit.2 ⟨?_, ?_, ?_⟩⟩
  · rw [rk_mul a]; nlinarith [n.1, n'.1]
  · have b : Sheaf.Apart (I ⊓ ideal V) H := a.inf_left (by simp)
    have l : len (I * H) ((I ⊓ ideal V) * H) ≤ ε / 2 := by
      rw [len_mul_left a b (by simp), len_self_inf]; exact (mul_le_of_le_one_left (len_nonneg (by simp)) r').trans n.2.1
    have l' : len (ideal V * H) (ideal V * ideal V') ≤ ε / 2 := by rw [len_mul_right (by simp) (by simp) (by simp)]; simpa using n'.2.1
    grw [len_triangle (G := (I ⊓ ideal V) * H) (by simp [sat_mul a, sat_mul b]) (by simp), l,
      len_mono (Apart.mul_le_mul_left (I' := ideal V) (by simp) inf_le_right) le_rfl (by simp), ideal_add p p', l', add_halves]
  · rw [height_mul a, map_add]; nlinarith [n.2.2, n'.2.2, height_nonneg I, height_nonneg H]

theorem DivOver.zero : DivOver F 0 := (divOver_iff le_rfl).2 fun _ e => ⟨⊤, Class.top _, by simp [near_unit, e.le]⟩

theorem DivOver.sum {β : Type*} {s : Finset β} {V : β → L.Div} (h : ∀ i ∈ s, DivOver F (V i)) (p : ∀ i ∈ s, 0 ≤ V i) : DivOver F (∑ i ∈ s, V i) :=
  (sum_induction V (fun V => DivOver F V ∧ 0 ≤ V) (fun _ _ a b => ⟨a.1.add b.1 a.2 b.2, add_nonneg a.2 b.2⟩) ⟨.zero, le_rfl⟩ fun i m => ⟨h i m, p i m⟩).1

theorem DivOver.of_regular [Sheaves L] [Places L] {E : L.Place → ℝ} {V : L'.Div} (h : SteinbergRankThree.Constants.Regular F E) (φ : Ext L L') (d : ddeg V = ∫ v, E v)
    (e : ∀ {κ : Type} [Finite κ] (f : Mat κ Unit) {B}, Bdl B → lenAt V f (φ B) = Places.lenMod E ((sheaf B).map f)) : DivOver (F.image φ.toFieldEmbedding) V := by
  intro ε p
  obtain ⟨I, m, t⟩ := h
  obtain ⟨n, r, l, h⟩ := ((t.cork.eventually_le_const p).and ((t.lenMod.eventually_le_const p).and
    (t.height.eventually_le_const (lt_add_of_pos_right _ p)))).exists
  obtain ⟨κ, _, B, f, m, b, i⟩ := m n
  rw [← i] at r l h
  refine ⟨κ, ‹_›, f, φ B, ⟨B, m, rfl⟩, φ.bdl_iff.2 b, ?_, (e f b).trans_le l, ?_⟩
  · rw [← Hom.map_map, φ.rk_eq, sub_le_comm]; simpa only [Places.sheafCorank, Hom.map_map, sat_sheaf b, Nat.card_unique, Nat.cast_one] using r
  · rw [height_map_sheaf f b, ← φ.ht_eq b, ← φ.ht_eq (Bdl.inf b (Bdl.comap Bdl.bot)), ← d] at h
    simpa only [Hom.map_inf, Hom.map_comap, Lax.map_bot] using h

theorem StepsIn.exists_near [Core L] {E : L.Sheaf ι} (h : StepsIn F₀ F) (k : Approx Y J δ E) (m : images F₀.toClass E) (a : ℝ) :
    ∃ X, F X ∧ Bdl X ∧ ∀ X', Bdl X' → latDeg Y J X' - a * rk X' ≤ latDeg Y J X - a * rk X + (2 + |a|) * δ := by
  obtain ⟨κ, _, B, f, mem, b, rfl⟩ := m
  have q : IsSubbundlePair (B ⊓ ker f) B := ⟨by in_class, b, inf_le_left⟩
  have z := (hn 0).step_mem q a
  refine ⟨(step (B ⊓ ker f) B a).map f, F.map (h (F₀.inf mem (F₀.comap F₀.bot)) mem q a), Bdl.map z, fun X x => ?_⟩
  have best := (hn 0).le_h0 q (x := B ⊓ X.comap f) (by in_class) (inf_le_inf_left _ (comap_mono f bot_le)) inf_le_left (-a)
  have lo := (hn 0).le_step q a; have hi := (hn 0).step_le q a
  rw [(hn 0).h0_step q] at best; simp only [hn_zero_step_eq_step, deg_zero] at z best lo hi
  generalize step (B ⊓ ker f) B a = S at *
  have kernel {S} (l : B ⊓ ker f ≤ S) (l' : S ≤ B) : S ⊓ ker f = B ⊓ ker f := by order
  have u := k.height_le x
  have v := k.le_latDeg (map_mono f (sheaf_mono b hi))
  have w : a * (rk (B.map f ⊓ X) - rk X) ≤ |a| * δ := by
    grw [← k.exc_le X, Hom.map_map, sat_sheaf b, ← neg_le_abs, excess_eq_rank_sub_rank_inf₂, inf_comm]; exacts [by ring_nf; rfl, exc_nonneg ..]
  have r := rk_exact f S; have r' := rk_exact f (B ⊓ X.comap f)
  rw [height_inf_map x b] at u; rw [height_map_sheaf f z, Hom.map_map, sat_sheaf z] at v; rw [kernel lo hi] at v r
  rw [kernel (inf_le_inf_left _ (comap_mono f bot_le)) inf_le_left, map_inf_comap] at r'
  linear_combination u + v + w + best + a * r - a * r'

theorem StepsIn.latStep_mem (h : StepsIn F₀ F) (m : ∀ k, F₀ (Y k)) (y : ∀ k, Neutral (Y k)) (s : Separate J) (o : ∀ k, DivOver F₀ (J k)) (a : ℝ) :
    F (latStep Y J a) := by
  refine latStep_mem_of_near (fun k => (y k).1) s (F.closed ι) (fun a η p => ?_) a
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt p (2 + |a|)
  obtain ⟨ε, k, e⟩ := ((eventually_approx y s d).and eventually_mem_nhdsWithin).exists
  choose I i n using fun k => (divOver_iff (s.nonneg k)).1 (o k) ε e
  obtain ⟨X, f, b, l⟩ := h.exists_near (k I n) (Class.finsetInf _ fun k _ => Class.sup _ (images_sheaf (m k)) (Class.pow _ (i k))) a
  exact ⟨X, f, b, fun X' x => by linarith [l X' x]⟩

end LanglandsGroupTheory
