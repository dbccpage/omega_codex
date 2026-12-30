import Gln.GaussianModel.LanglandsGroup.Merit.Equation
import Gln.GaussianModel.LanglandsGroup.Lattice.Defs
import Gln.GaussianModel.Foundations.Slopes.Morphism

noncomputable section

namespace LanglandsGroupTheory.SubspaceFromEquations
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Anchored.Displacement

variable {L : Lin} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {K N N' N₀ T : L.Sub ι} {q : L.Map ι Unit}

def link (K N₀ N : L.Sub ι) : L.Sub (ι ⊕ ι) := N.comap .fst ⊓ (N₀.comap .snd ⊓ K.comap (.fst - .snd))

theorem mem_link {v} : v ∈ link K N₀ N ↔
    (fun i => v (.inl i)) ∈ N ∧ (fun i => v (.inr i)) ∈ N₀ ∧ ((fun i => v (.inl i)) - fun i => v (.inr i)) ∈ K := by
  simp [link]

def ratio (q : L.Map ι Unit) (K N₀ N : L.Sub ι) : Graph L := (q.prod q).image (link K N₀ N)

theorem rel_ratio {a b} : (ratio q K N₀ N).Rel a b ↔ ∃ x ∈ N, ∃ y ∈ N₀, x - y ∈ K ∧ q x = a ∧ q y = b := by
  simp only [Lin.Sub.Rel, ratio, Lin.Map.mem_image, mem_link, Lin.Map.prod_apply]
  constructor
  · rintro ⟨v, ⟨x, y, k⟩, e⟩
    exact ⟨_, x, _, y, k, funext fun i => congrFun e (.inl i), funext fun i => congrFun e (.inr i)⟩
  · rintro ⟨x, m, y, n, k, rfl, rfl⟩
    exact ⟨Sum.elim x y, ⟨m, n, k⟩, rfl⟩

theorem ratio_mem (P : Class L) (h : P.HasMap q) (k : P K) (n₀ : P N₀) (n : P N) : P (ratio q K N₀ N) :=
  (h.prod h).image (by unfold link; in_class)

theorem isChart_ratio (onto : q.image N = ⊤) (inj : N₀ ⊓ q.ker = ⊥) (le : N ≤ N₀ ⊔ K) (apart : N ⊓ K = ⊥) :
    Anchored.IsChart (ratio q K N₀ N) := by
  refine Anchored.IsChart.iff.2 ⟨fun a => ?_, fun a h => ?_⟩
  · obtain ⟨x, m, rfl⟩ := Lin.Map.mem_image.1 (onto.ge (mem_top (x := a)))
    obtain ⟨y, n, k, h, rfl⟩ := Lin.Sub.mem_sup.1 (le m)
    exact ⟨_, rel_ratio.2 ⟨_, m, y, n, by simpa, rfl, rfl⟩⟩
  · obtain ⟨x, m, y, n, k, rfl, e⟩ := rel_ratio.1 h
    obtain rfl : y = 0 := mem_bot.1 (inj.le ⟨n, Lin.Map.mem_preimage.2 (mem_bot.2 e)⟩)
    obtain rfl : x = 0 := mem_bot.1 (apart.le ⟨m, by simpa using k⟩)
    exact map_zero q

theorem dist_ratio_le [Ranked L] : dist (ratio q K N₀ N) (ratio q K N₀ N') ≤ dist N N' := by
  unfold ratio link
  grw [Lin.Map.dist_image_le, dist_inf_inf, dist_self, add_zero, dist_comap_le]

theorem mix_ratio [Tensor L] {α : Type} [Fintype α] {Q : Partition L α} {N : α → L.Sub ι} (h : Q.Off.HasMap q) (k : Q.Off K) (n₀ : Q.Off N₀)
    (n : ∀ a, Q.Off (N a)) : (Q.mix fun a => ratio q K N₀ (N a)) = ratio q K N₀ (Q.mix N) := by
  unfold ratio link Lin.Map.image
  rw [Q.mix_relImage (fun _ => h.prod h) fun a => by in_class, Q.mix_const (h.prod h), Q.mix_inf_const _ (by in_class), Q.mix_comap]

variable [World L] {J J₀ : L.Div}

theorem deg_fibre_rel (D : ι → L.Div) (F : μ → L.Div) (E : κ → L.Div) {R : L.Sub (ι ⊕ κ)} {S : L.Sub (μ ⊕ κ)} (r : Bdl R) (s : Bdl S) :
    deg (Sum.elim D E) R + deg (Sum.elim F E) S ≤
      deg (Sum.elim D F) (S.relSymm.relComp R) + deg E (R.map .snd ⊔ S.map .snd) + deg E (R.comap .inr ⊓ S.comap .inr) := by
  let G := Sum.elim (Sum.elim D E) (Sum.elim F E)
  let u : Mat ((ι ⊕ κ) ⊕ μ ⊕ κ) κ := .pull fun k => .inl (.inr k)
  let f := u - .pull fun k => .inr (.inr k)
  let g : Mat ((ι ⊕ κ) ⊕ μ ⊕ κ) (ι ⊕ μ) := .pull (Sum.map .inl .inl)
  have b := Bdl.prod r s
  have h₁ := deg_exact (f := f) (D := G) (E := E) (fun k x h => by simp [f, u, h (.inl (.inr k)) le_rfl, h (.inr (.inr k)) le_rfl]) b
  have h₂ := deg_exact (f := g) (D := G) (E := Sum.elim D F) (X := R.prod S ⊓ ker f)
    (by rintro (k | k) x h <;> simpa [g] using h _ (by exact le_rfl)) (by in_class)
  have h₃ := deg_le_map (f := u) (D := G) (E := E) (X := R.prod S ⊓ ker f ⊓ ker g) (fun k x h => by simpa [u] using h _ (by exact le_rfl))
    (by in_class) fun x h e => by
      have := h.1.2; have := h.2
      simp_all [f, g, u, funext_iff]
  have split {p : ((ι ⊕ κ) ⊕ μ ⊕ κ → L.M) → Prop} : (∃ v, p v) ↔ ∃ x y x' y', p (Sum.elim (Sum.elim x y) (Sum.elim x' y')) :=
    ⟨fun ⟨v, h⟩ => ⟨fun i => v (.inl (.inl i)), fun i => v (.inl (.inr i)), fun i => v (.inr (.inl i)), fun i => v (.inr (.inr i)),
      by convert h; ext ((i | i) | i | i) <;> rfl⟩, fun ⟨_, _, _, _, h⟩ => ⟨_, h⟩⟩
  have mem x y x' y' : Sum.elim (Sum.elim x y) (Sum.elim x' y') ∈ R.prod S ↔ R.Rel x y ∧ S.Rel x' y' := mem_prod
  have ef (x y x' y') : f.app (M := L.M) (Sum.elim (Sum.elim x y) (Sum.elim x' y')) = y - y' := by simp [f, u]
  have eu (x y x' y') : u.app (M := L.M) (Sum.elim (Sum.elim x y) (Sum.elim x' y')) = y := by simp [u]
  have eg (x y x' y' a b) : g.app (M := L.M) (Sum.elim (Sum.elim x y) (Sum.elim x' y')) = Sum.elim a b ↔ x = a ∧ x' = b := by
    simp [g, funext_iff]
  have eg₀ (x y x' y') : g.app (M := L.M) (Sum.elim (Sum.elim x y) (Sum.elim x' y')) = 0 ↔ x = 0 ∧ x' = 0 := by simp [g, funext_iff]
  have e₁ : (R.prod S).map f = R.map .snd ⊔ S.map .snd := by
    ext z
    rw [Lin.Sub.mem_sup, mem_map, split]
    simp only [mem, ef, mem_map_snd]
    constructor
    · rintro ⟨x, y, x', y', ⟨h, k⟩, rfl⟩
      exact ⟨y, ⟨x, h⟩, -y', ⟨_, k.neg⟩, (sub_eq_add_neg ..).symm⟩
    · rintro ⟨y, ⟨x, h⟩, y', ⟨x', k⟩, rfl⟩
      exact ⟨_, _, _, _, ⟨h, k.neg⟩, by simp⟩
  have e₂ : (R.prod S ⊓ ker f).map g = S.relSymm.relComp R := by
    refine rel_ext fun a b => ?_
    rw [Lin.Sub.Rel, mem_map, split]
    simp only [mem_inf, mem_comap, mem_bot, mem, ef, eg, sub_eq_zero]
    aesop
  have e₃ : (R.prod S ⊓ ker f ⊓ ker g).map u = R.comap .inr ⊓ S.comap .inr := by
    ext z
    rw [mem_map, split, mem_inf, mem_comap_inr, mem_comap_inr]
    simp only [mem_inf, mem_comap, mem_bot, mem, ef, eg₀, eu, sub_eq_zero]
    aesop
  rw [e₁, deg_prod _ _ r s] at h₁
  rw [e₂] at h₂
  rw [e₃] at h₃
  linarith

theorem le_deg_link_top (n : Neutral N) (k : Bdl K) (h : excessLength J N K ≤ 0) :
    -ht K - ddeg J * rk K ≤ deg (Sum.elim (fun _ => 0) fun _ => -J) (link K ⊤ N) := by
  have b := Bdl.prod n.1 k
  have h₁ := deg_le_map (f := (.pull (Sum.map .inl id) : Mat ((ι ⊕ ι) ⊕ ι) (ι ⊕ ι))) (D := Sum.elim (fun _ => 0) fun _ => -J)
    (E := Sum.elim (fun _ => 0) fun _ => -J) (X := (N.prod K).map (.pair 1 (.fst + .snd)))
    (by rintro (k | k) x h <;> simpa using h _ (by exact le_rfl)) (Bdl.map b) (by
      rintro _ ⟨x, -, rfl⟩
      simp +contextual [funext_iff])
  have h₂ := ht_map_le (f := .pair (1 : Mat (ι ⊕ ι) (ι ⊕ ι)) (.fst + .snd)) b
  have e : ((N.prod K).map (.pair (1 : Mat (ι ⊕ ι) (ι ⊕ ι)) (.fst + .snd))).map (.pull (Sum.map .inl id)) = link K ⊤ N := by
    ext v
    rw [map_map, mem_map, mem_link]
    constructor
    · rintro ⟨x, m, rfl⟩
      refine ⟨by simpa using (mem_prod.1 m).1, trivial, ?_⟩
      convert neg_mem (mem_prod.1 m).2
      ext; simp
    · rintro ⟨x, -, y⟩
      exact ⟨Sum.elim _ _, mem_prod.2 ⟨x, neg_mem y⟩, by ext (i | i) <;> simp⟩
  rw [e] at h₁
  rw [Degrees.ht_prod n.1 k, n.2] at h₂
  unfold excessLength lenAt at h
  refine le_trans ?_ h₁
  unfold deg
  linarith

theorem le_deg_link (n : Neutral N) (n₀ : Neutral N₀) (t : Neutral T) (k : Bdl K) (h : excessLength J N K ≤ 0) (h₀ : excessLength J₀ N₀ K ≤ 0)
    (s : N ⊔ K = T) (s₀ : N₀ ⊔ K = T) (i : N ⊓ K = ⊥) (i₀ : N₀ ⊓ K = ⊥) :
    -ht K ≤ deg (Sum.elim (fun _ => -J₀) fun _ => -J) (link K N₀ N) := by
  have rel (N₀ N : L.Sub ι) x y : (link K N₀ N).Rel x y ↔ x ∈ N ∧ y ∈ N₀ ∧ x - y ∈ K := mem_link
  have snd (N : L.Sub ι) : (link K ⊤ N).map .snd = N ⊔ K := by
    ext z
    simp only [mem_map_snd, rel, Lin.Sub.mem_sup, mem_top, true_and]
    exact exists_congr fun x => and_congr_right fun _ => ⟨fun h => ⟨_, neg_mem h, by simp⟩, by rintro ⟨y, h, rfl⟩; simpa⟩
  have inr (N : L.Sub ι) : (link K ⊤ N).comap .inr = K := by ext z; rw [mem_comap_inr, rel]; simp
  have rank (N : L.Sub ι) : rk (link K ⊤ N) = rk N + rk K := by
    rw [← rk_prod, ← rk_map_eq (f := .pair .fst (.fst - .snd)) (X := N.prod K) fun x _ => by simp +contextual [funext_iff]]
    congr 1
    refine le_antisymm (fun v m => ?_) (map_le_iff.2 fun v m => ?_)
    · exact ⟨Sum.elim _ _, mem_prod.2 ⟨(mem_link.1 m).1, (mem_link.1 m).2.2⟩, by ext (i | i) <;> simp⟩
    · simpa [mem_link, Pi.sub_def] using m
  have bound {N : L.Sub ι} {J} (V) (n : Neutral N) (h : excessLength J N K ≤ 0) :
      -ht K - ddeg J * rk K - (rk N + rk K) * ddeg V ≤ deg (Sum.elim (fun _ => -V) fun _ => -J + -V) (link K ⊤ N) := by
    have := deg_add_const (Sum.elim (fun _ => 0) fun _ => -J) (-V) (link K ⊤ N)
    rw [show (fun i : ι ⊕ ι => Sum.elim (fun _ => 0) (fun _ => -J) i + -V) = Sum.elim (fun _ => -V) fun _ => -J + -V from
      funext (Sum.rec (fun _ => zero_add _) fun _ => rfl), rank, map_neg] at this
    linarith [le_deg_link_top n k h]
  have := n.1; have := n₀.1
  have main := deg_fibre_rel (fun _ => -J₀) (fun _ => -J) (fun _ => -J + -J₀) (R := link K ⊤ N) (S := link K ⊤ N₀) (by unfold link; in_class)
    (by unfold link; in_class)
  have e : (link K ⊤ N₀).relSymm.relComp (link K ⊤ N) = link K N₀ N := by
    refine rel_ext fun x y => ?_
    simp only [rel_relComp, rel_relSymm, rel, mem_top, true_and]
    exact ⟨fun ⟨z, a, b⟩ => ⟨a.1, b.1, by simpa using sub_mem a.2 b.2⟩, fun h => ⟨y, ⟨h.1, h.2.2⟩, h.2.1, by simp⟩⟩
  have a := bound J₀ n h
  have b := bound J n₀ h₀
  have r := rk_sup_add_inf N K
  have r₀ := rk_sup_add_inf N₀ K
  rw [← r, s, i, rk_bot] at a
  rw [← r₀, s₀, i₀, rk_bot, add_comm (-J₀)] at b
  simp only [e, snd, inr, s, s₀, sup_idem, inf_idem, deg_const, t.2, map_add, map_neg] at main
  linarith

theorem isEquation_ratio (m : Neutral.HasMap q) (onto : q.image N = ⊤) (inj : N₀ ⊓ q.ker = ⊥) (n : Neutral N) (n₀ : Neutral N₀) (t : Neutral T)
    (k : Bdl K) (h : excessLength J N K ≤ 0) (h₀ : excessLength J₀ N₀ K ≤ 0) (s : N ⊔ K = T) (s₀ : N₀ ⊔ K = T) (i : N ⊓ K = ⊥) (i₀ : N₀ ⊓ K = ⊥) :
    IsEquation (ratio q K N₀ N) J₀ J (ht K) := by
  refine ⟨isChart_ratio onto inj (s₀ ▸ s ▸ le_sup_left) i, ratio_mem _ m.1 k n₀.1 n.1, (le_deg_link n n₀ t k h h₀ s s₀ i i₀).trans ?_⟩
  have mor (V : L.Div) : q.Mor (fun _ => V) fun _ => V := by simpa using (Lin.Map.mor_zero_iff.2 m).add_const V
  have := n.1; have := n₀.1
  have e : link K N₀ N ⊓ (q.prod q).ker = ⊥ := by
    refine le_bot_iff.1 fun v h => mem_bot.2 ?_
    obtain ⟨x, y, z⟩ := mem_link.1 h.1
    have e := mem_bot.1 (Lin.Map.mem_preimage.1 h.2)
    have y0 := mem_bot.1 (inj.le ⟨y, Lin.Map.mem_preimage.2 (mem_bot.2 (funext fun i => congrFun e (.inr i)))⟩)
    have x0 := mem_bot.1 (i.le ⟨x, by simpa [y0] using z⟩)
    exact funext (Sum.rec (congrFun x0) (congrFun y0))
  simpa [e, ratio] using ((mor (-J₀)).prod (mor (-J))).exact (X := link K N₀ N) (by unfold link; in_class)

theorem IsEquation.of_near {G : Graph L} {V V₀ : L.Div} {d d' : ℝ} (h : IsEquation G J₀ J d) (l : d + ddeg |V₀ - J₀| + ddeg |V - J| ≤ d') :
    IsEquation G V₀ V d' := by
  have := (abs_le.1 (abs_vol_sub_vol_le_sum (Sum.elim (fun _ => -V₀) fun _ => -V) (Sum.elim (fun _ => -J₀) fun _ => -J) G)).2
  have k := h.le_deg
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_sub_neg, Finset.univ_unique, Finset.sum_singleton] at this
  refine ⟨h.chart, h.bdl, ?_⟩
  unfold deg at *
  linarith

theorem IsEquation.perm {G : Graph L} {d : ℝ} (h : IsEquation G J₀ J d) (g) : IsEquation (perm g G) J₀ J d :=
  ⟨h.chart.map _, Invariant.bdl_perm g h.bdl, by rw [deg_perm _ _ h.bdl]; exact h.le_deg⟩

end LanglandsGroupTheory.SubspaceFromEquations
