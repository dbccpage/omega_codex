import Gln.GaussianModel.SteinbergForms.Descent.DeFinetti.Realisation

noncomputable section

namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset Twigs Equiv
open GaussianFoundations.Laurent (Op)

variable {K Ω : Lin} [Tensor K] [Tensor Ω] {J J' R : Type} [Ring R] [Preorder J] [Preorder J'] {U : J → Set Site} {V : J' → Set Site} {Z : Set Site} {u v : ℝ}

def both (f : J → J → R) (g : J' → J' → R) (w' w : J × J') : R := f w'.1 w.1 * g w'.2 w.2

structure Diagram.IsArrowProduct (D : Diagram Ω J) (f : J → J → Op Ω) (U : J → Set Site) (u : ℝ) where
  ρ : Rep Ω J
  E : Op Ω
  Z : Set Site
  (σ π : J → Op Ω)
  f_eq (w' w) : ρ.f w' w = E * f w' w
  unit_eq : D.unit = ‖E‖ * u
  subset (w) : Z ⊆ U w
  liesOn : D.LiesOn U
  on_E : On Z E.graph
  on_f (w' w) : On (U w' \ Z) (f w' w).graph
  on_σ (w) : On (U w) (σ w).graph
  on_π (w) : On (U w) (π w).graph
  σ_mem (w) : (σ w).range ≤ D.top w
  σ_mul (w) : σ w * ρ.f w w = σ w
  π_σ (w) : π w * σ w = ρ.f w w
  π_bot (w) : D.bot w ≤ (π w).ker
  natural {w w'} : w ≤ w' → (σ w' * ρ.f w' w - σ w).range ≤ D.bot w'
  exc_le (w) : exc (D.top w) (D.bot w) ≤ ‖ρ.f w w‖

omit [Tensor Ω] in
theorem range_le_iff {a : Op Ω} {X} : a.range ≤ X ↔ ∀ x, (fun _ => a x) ∈ X :=
  ⟨fun h x => h (Op.mem_range.2 ⟨x, rfl⟩), fun h y m => let ⟨x, e⟩ := Op.mem_range.1 m; by simpa only [e] using h x⟩

theorem range_mul_le {a b : Op Ω} {X Y} (x : a.range ≤ X) (y : b.range ≤ Y) (i : Indep Y a.graph) : (a * b).range ≤ X ⊓ Y :=
  le_inf (Op.range_mul_le.trans x) (range_le_iff.2 fun m => Op.apply_mem i (range_le_iff.1 y m))

@[simps] def Rep.comap (ρ : Rep Ω J) (e : J' ↪o J) : Rep Ω J' :=
  ⟨fun w' w => ρ.f (e w') (e w), fun n => ρ.zero (by simpa), fun a b => ρ.mul (e.monotone a) (e.monotone b), fun _ _ n => ρ.orth _ _ (by simpa)⟩

namespace Diagram.IsArrowProduct

variable {D : Diagram Ω J} {D' : Diagram Ω J'} {f : J → J → Op Ω} {f' : J' → J' → Op Ω} (h : D.IsArrowProduct f U u) (k : D'.IsArrowProduct f' V v)

theorem on_ρ (w' w) : On (U w') (h.ρ.f w' w).graph := h.f_eq .. ▸ op_mul (On.mono h.on_E (h.subset _)) (On.mono (h.on_f ..) Set.sdiff_subset)

def comap (e : J' ↪o J) : (D.comap e e.monotone).IsArrowProduct (fun w' w => f (e w') (e w)) (fun w => U (e w)) u :=
  ⟨h.ρ.comap e, h.E, h.Z, h.σ ∘ e, h.π ∘ e, fun _ _ => h.f_eq .., h.unit_eq, fun _ => h.subset _, fun _ => h.liesOn _, h.on_E, fun _ _ => h.on_f ..,
    fun _ => h.on_σ _, fun _ => h.on_π _, fun _ => h.σ_mem _, fun _ => h.σ_mul _, fun _ => h.π_σ _, fun _ => h.π_bot _, fun l => h.natural (e.monotone l),
    fun _ => h.exc_le _⟩

def copy (g : Perm Site) : (D.map (perm g).toHom).IsArrowProduct (g • f · ·) (g '' U ·) u where
  ρ := h.ρ.map (MulSemiringAction.toRingHom _ _ g)
  E := g • h.E
  Z := g '' h.Z
  σ w := g • h.σ w
  π w := g • h.π w
  f_eq := by simp [h.f_eq]
  unit_eq := by simp [h.unit_eq]
  subset w := Set.image_mono (h.subset w)
  liesOn w := (h.liesOn w).imp (On.image · g) (On.image · g)
  on_E := on_smul h.on_E g
  on_f _ _ := Set.image_sdiff g.injective .. ▸ on_smul (h.on_f ..) g
  on_σ w := on_smul (h.on_σ w) g
  on_π w := on_smul (h.on_π w) g
  σ_mem := by simpa using h.σ_mem
  σ_mul w := (smul_mul' ..).symm.trans (congrArg _ (h.σ_mul w))
  π_σ w := (smul_mul' ..).symm.trans (congrArg _ (h.π_σ w))
  π_bot := by simpa using h.π_bot
  natural l := by simpa [-Emb.le_iff, -Op.range_smul, ← Op.range_smul, smul_sub] using (perm g).mono (h.natural l)
  exc_le := by simpa using h.exc_le

theorem mul (d : ∀ w w', Disjoint (U w) (V w')) [Nonempty J] [Nonempty J'] (h : D.IsArrowProduct f U u) (k : D'.IsArrowProduct f' V v) :
    Nonempty ((D.mul D').IsArrowProduct (both f f') (fun w => U w.1 ∪ V w.2) (u * v)) := by
  inhabit J; inhabit J'
  have c {a b : Op Ω} {w w'} (x : On (U w) a.graph) (y : On (V w') b.graph) : Commute b a := (commute x (On.compl y (d w w'))).symm
  have i {ι κ : Type} [Finite ι] [Finite κ] {X : Ω.Sub ι} {Y : Ω.Sub κ} {w w'} (x : On (U w) X) (y : On (V w') Y) := On.indep x y (d w w')
  have n {a b : Op Ω} {w w'} (x : On (U w) a.graph) (y : On (V w') b.graph) := (Op.tensor (Op.apart_iff.2 (i x y))).2
  have m {a b : Op Ω} {S T} (x : On S a.graph) (y : On T b.graph) : On (S ∪ T) (a * b).graph := op_mul (On.inl x) (On.inr y)
  have e (a b x y) : both h.ρ.f k.ρ.f a b * both h.ρ.f k.ρ.f x y = h.ρ.f a.1 b.1 * h.ρ.f x.1 y.1 * (k.ρ.f a.2 b.2 * k.ρ.f x.2 y.2) :=
    (c (h.on_ρ ..) (k.on_ρ ..)).mul_mul_mul_comm ..
  refine ⟨⟨both h.ρ.f k.ρ.f, fun l => ?_, fun x y => by rw [e, h.ρ.mul x.1 y.1, k.ρ.mul x.2 y.2]; rfl, fun _ _ l => ?_⟩, h.E * k.E, h.Z ∪ k.Z,
    fun w => h.σ w.1 * k.σ w.2, fun w => h.π w.1 * k.π w.2, fun w' w => ?_, ?_, fun _ => Set.union_subset_union (h.subset _) (k.subset _), fun w => ?_,
    m h.on_E k.on_E, fun w' w => On.mono (m (h.on_f ..) (k.on_f ..)) ?_, fun _ => m (h.on_σ _) (k.on_σ _), fun _ => m (h.on_π _) (k.on_π _),
    fun _ => range_mul_le (h.σ_mem _) (k.σ_mem _) (i (h.on_σ _) (k.liesOn _).1).symm,
    fun w => ((c (h.on_ρ ..) (k.on_σ _)).mul_mul_mul_comm ..).trans (by rw [h.σ_mul, k.σ_mul]),
    fun w => ((c (h.on_σ _) (k.on_π _)).mul_mul_mul_comm ..).trans (by rw [h.π_σ, k.π_σ]; rfl), fun w => sup_le (fun x b => ?_) fun x b => ?_,
    fun {w w'} l => ?_, fun w => ?_⟩
  · obtain l | l := not_and_or.1 l; exacts [by simp [both, h.ρ.zero l], by simp [both, k.ρ.zero l]]
  · rw [e]; obtain l | l := not_and_or.1 (Prod.ext_iff.not.1 l); exacts [by simp [h.ρ.orth _ _ l], by simp [k.ρ.orth _ _ l]]
  · simp only [both, h.f_eq, k.f_eq]; exact (c (On.mono (h.on_f ..) Set.sdiff_subset) (On.mono k.on_E (k.subset default))).symm.mul_mul_mul_comm ..
  · rw [n (On.mono h.on_E (h.subset default)) (On.mono k.on_E (k.subset default)), mul_unit, h.unit_eq, k.unit_eq]; ring
  · obtain ⟨_, _⟩ := h.liesOn w.1; obtain ⟨_, _⟩ := k.liesOn w.2; constructor <;> simp only [mul_top, mul_bot] <;> sites
  · have := h.subset w'.1; have := k.subset w'.2; have := d w'.1 w'.2; grind
  · simp [← (c (h.on_π _) (k.on_π _)).eq, Op.mem_ker.1 (h.π_bot _ b.1)]
  · simp [Op.mem_ker.1 (k.π_bot _ b.2)]
  · have a := range_mul_le (h.natural l.1) (Op.range_mul_le (y := k.ρ.f w'.2 w.2) |>.trans (k.σ_mem w'.2)) ⟨_, (k.liesOn _).1,
      op_sub (On.compl (op_mul (h.on_σ _) (h.on_ρ ..)) (d ..).symm) (On.compl (h.on_σ _) (d ..).symm)⟩
    have b := range_mul_le ((h.σ_mem _).trans (D.top_mono l.1)) (k.natural l.2) (i (h.on_σ _) (k.liesOn _).2).symm
    refine (congrArg _ ?_).trans_le (Op.range_add_le.trans (sup_le_sup a b))
    dsimp only [both]; rw [(c (h.on_ρ ..) (k.on_σ _)).mul_mul_mul_comm]; noncomm_ring
  refine le_trans ?_ ((mul_le_mul (h.exc_le w.1) (k.exc_le w.2) (exc_nonneg ..) (op_nonneg _)).trans (n (h.on_ρ ..) (k.on_ρ ..)).ge)
  obtain ⟨a, b⟩ := h.liesOn w.1; obtain ⟨x, y⟩ := k.liesOn w.2
  have := rk_sup_add_inf (D.bot w.1 ⊓ D'.top w.2) (D.top w.1 ⊓ D'.bot w.2)
  rw [inf_inf_inf_comm, inf_eq_left.2 (D.bot_le _), inf_eq_right.2 (D'.bot_le _), (i b y).rk_inf, (i b x).rk_inf, (i a y).rk_inf] at this
  rw [excess_of_ge₂ (Diagram.bot_le ..), excess_of_ge₂ (D.bot_le _), excess_of_ge₂ (D'.bot_le _), mul_top, mul_bot, (i a x).rk_inf]; linarith

variable [Fintype J] [DecidableEq J]

theorem rank {U : J →o Set Site} (h : D.IsArrowProduct f U u) {C} (c : C ∈ adm U) : D.dg.rank C / D.unit = ‖value f C‖ / u := by
  have b := Dg.Contains.bounds (D := D.dg) (ρ := h.ρ) ⟨fun w _ => h.σ w, fun w _ => h.π w, fun w _ => h.on_σ w, fun w _ => h.on_π w,
    fun w => range_le_iff.1 (h.σ_mem w), fun w _ => h.σ_mul w, by simp [h.π_σ], fun m => by simpa using h.π_bot _ m, fun x l => range_le_iff.1 (h.natural l) x⟩ h.liesOn c
  have l : D.dg.total ≤ h.ρ.total := sum_le_sum fun w _ => h.exc_le w
  have p := h.unit_eq ▸ D.unit_pos
  rw [show D.dg.rank C = ‖value h.ρ.f C‖ by linarith, show value h.ρ.f C = h.E * value f C by simp [value, h.f_eq, mul_sum, mul_assoc], h.unit_eq,
    (Op.tensor (Op.apart_iff.2 ⟨_, h.on_E, value_mem (fun _ _ => On.mono (h.on_f ..) fun _ => And.right) fun w' w =>
      On.mono (c w' w).2 (Set.compl_subset_compl.2 (h.subset w))⟩)).2, mul_div_mul_left _ _ (left_ne_zero_of_mul p.ne')]

theorem rank_eq {U : J →o Set Site} (h : D.IsArrowProduct f U u) (w) : D.rank w = ‖f w w‖ / u := by
  simpa [Dg.rank_single, Diagram.rank] using h.rank (single_mem (le_refl w) op_one)

end Diagram.IsArrowProduct

variable [Fintype J] [DecidableEq J]

theorem Rep.exists_diagram [Complete Ω] [IsRich Ω] (ρ : Rep Ω J) {U : J →o Set Site} (z : Z.Infinite) (l : ∀ j, Z ⊆ U j) (o : ρ.LiesOn (U · \ Z)) (p : 0 < u) :
    ∃ D : Diagram Ω J, Nonempty (D.IsArrowProduct ρ.f U u) := by
  classical
  obtain ⟨T⟩ := nonempty_units (Ω := Ω) (ι := J) z
  have c {a : Op Ω} (x : On Z a.graph) (w' w) : Commute (ρ.f w' w) a := (commute x (On.mono (o w' w) fun _ => And.right)).symm
  have m (a) {b : Op Ω} (x : On Z b.graph) (w v v' u) := (c x w v).mul_mul_mul_comm a (ρ.f v' u)
  have on {a : Op Ω} (x : On Z a.graph) {v w} (u) (k : v ≤ w) : On (U w) (a * ρ.f v u).graph :=
    op_mul (On.mono x (l w)) (On.mono (o v u) (Set.sdiff_subset.trans (U.mono k)))
  let top (w) := ({v | v ≤ w} : Finset J).sup fun v => (T.a v * ρ.f v v).range
  let bot (w) := ({v | v.1 ≤ v.2 ∧ v.2 ≤ w} : Finset (J × J)).sup fun v => (T.a v.2 * ρ.f v.2 v.1 - T.a v.1 * ρ.f v.1 v.1).range
  have t {v w} (u) (k : v ≤ w) : (T.a v * ρ.f v u).range ≤ top w := le_sup_of_le (b := v) (by simpa) (by rw [← ρ.id_mul v u, ← mul_assoc]; exact Op.range_mul_le)
  have b {v w} (k : v ≤ w) : (T.a w * ρ.f w v - T.a v * ρ.f v v).range ≤ bot w := le_sup_of_le (b := (v, w)) (by simpa) le_rfl
  have π (w v u) : (∑ x, T.b x * ρ.f w x) * (T.a v * ρ.f v u) = T.E * (ρ.f w v * ρ.f v u) := by
    simp only [sum_mul, m _ (T.on_a _)]; rw [Fintype.sum_eq_single v fun x n => by simp [T.orth n], T.b_a]
  refine ⟨⟨top, bot, _, fun _ _ k => sup_mono fun _ => by simpa using (le_trans · k), fun _ _ k => sup_mono fun _ => by simpa using fun a b => ⟨a, b.trans k⟩,
    fun w => Finset.sup_le fun v k => range_le_iff.2 fun x => ?_, mul_pos T.pos p⟩, ⟨⟨fun w' w => T.E * ρ.f w' w, fun n => by simp [ρ.zero n],
    fun x y => by rw [m _ T.on_E, T.idem, ρ.mul x y], fun _ _ n => by simp [m _ T.on_E, ρ.orth _ _ n]⟩, T.E, Z, fun w => T.a w * ρ.f w w, fun w => ∑ x, T.b x * ρ.f w x,
    fun _ _ => rfl, rfl, l, fun w => ⟨Class.finsetSup _ fun v k => range_mem (on (T.on_a _) _ (by simpa using k)), Class.finsetSup _ fun v k => ?_⟩, T.on_E, o,
    fun w => on (T.on_a w) w le_rfl, fun w => op_sum fun x => on (T.on_b x) x le_rfl, fun w => t w le_rfl, fun w => by simp [m _ T.on_E, T.a_E], by simp [π],
    fun w => Finset.sup_le fun v k => range_le_iff.2 fun x => ?_, fun k => by simpa [m _ T.on_E, T.a_E] using b k, fun w => ?_⟩⟩ <;>
    try replace k := (mem_filter.1 k).2
  · exact sub_mem (range_le_iff.1 (t _ k.2) x) (range_le_iff.1 (t _ (k.1.trans k.2)) x)
  · exact range_mem (op_sub (on (T.on_a _) _ k.2) (on (T.on_a _) _ (k.1.trans k.2)))
  · rw [Op.mem_ker, ← Op.mul_apply, mul_sub, π, π, ρ.mul k.1 k.2]; simp
  have : top w ≤ (T.a w * (T.E * ρ.f w w)).range ⊔ bot w := Finset.sup_le fun v k => range_le_iff.2 fun x => Lin.Sub.mem_sup.2
    ⟨_, range_le_iff.1 le_rfl (ρ.f w v x), _, neg_mem (range_le_iff.1 (b (mem_filter.1 k).2) x), by
      rw [← Op.mul_apply, ← mul_assoc, T.a_E, mul_assoc, ρ.id_mul]; ext; simp⟩
  refine (excess_mono₃ this le_rfl).trans ((excess_sup_le₂ ..).trans ?_)
  simpa using (excess_le_rk₂ ..).trans (Op.rank_le_right (T.a w) (T.E * ρ.f w w))

theorem Formula.exists_matrix [Complete K] [IsRich K] (φ : Formula K J) {U : J →o Set Site} (u : ∀ j, (U j).Countable) (o : φ.Off U) :
    ∃ C ∈ adm (Ω := K) U, ∃ m > 0, (∀ w' w, ‖C w' w‖ ≤ m * rk (φ.src w)) ∧
      (∀ w', ∃ t : K.Sub Unit, On (U w')ᶜ t ∧ rk t ≤ m * rk (φ.tgt w') ∧ ∀ w, (C w' w).range ≤ t) ∧ ∀ {Ω : Lin} [Tensor Ω] (e : SitedFieldEmbedding K Ω) {D : Diagram Ω J}, D.LiesOn U →
      D.dg.rank (C.map (·.map e.toHom)) / D.unit = m * φ.rank e.toHom D := by
  classical
  have := Fintype.ofFinite φ.κ
  choose M r idem off using fun w => exists_proj_off (u w) (o w).1
  obtain ⟨S, s, on, tgt⟩ := Site.exists_large ((Filter.eventually_all.2 fun p : J × _ × _ => eventually_on (M p.1 p.2.1 p.2.2).graph).and
    (Filter.eventually_all.2 fun w => eventually_on (φ.tgt w)))
  obtain ⟨Z, -, z, d⟩ := exists_infinite_off ((Set.countable_iUnion u).union s)
  obtain ⟨T⟩ := nonempty_units (Ω := K) (ι := J × φ.κ) z
  rw [Set.disjoint_union_left, Set.disjoint_iUnion_left] at d
  replace on w p q : On Zᶜ (M w p q).graph := On.compl (on (w, p, q)) d.2.symm
  replace tgt w := On.compl (tgt w) d.2.symm
  replace d := d.1
  have src w : On Zᶜ (φ.src w) := r w ▸ (hasMap_mat (on w)).image (Class.top _)
  refine ⟨.of fun w' w => ∑ k, T.a (w', k) * ∑ p, M w (w', k) p * T.b p, fun w' w => ⟨fun n => sum_eq_zero fun k _ => Op.ext fun x => ?_,
    op_sum fun k => op_mul (On.compl (T.on_a _) (d w)) (op_sum fun p => op_mul (off ..) (On.compl (T.on_b _) (d w)))⟩, _, T.pos, fun w' w => ?_,
    fun w' => ?_, fun {Ω} _ e D lies => ?_⟩
  · have := φ.support (w', k) ((r w).le (Lin.Map.mem_image.2 ⟨(T.b · x), trivial, rfl⟩)) n
    rw [mat_apply] at this; simp [this, -map_sum]
  · rw [mul_comm, ← Op.rk_range, ← Op.rk_range, ← rk_inf_pow ⟨_, src w, by simpa using range_mem T.on_E⟩, ← image_idem T.idem ⟨_, src w, by simpa using T.on_E⟩]
    refine le_trans (rk_mono (range_le_iff.2 fun x => ?_)) ((mat (.of fun (_ : Unit) k => T.a (w', k))).comp (.ofMat (.pull (w', ·))) |>.rk_image_le _)
    rw [← r, ← Lin.Map.image_comp, ← Lin.Map.image_comp]
    exact Lin.Map.mem_image.2 ⟨(T.b · x), trivial, by simp [← Op.mul_apply (x := T.a _) (y := T.E), T.a_E, -Op.mul_apply]; simp⟩
  · let P := mat (.of fun (_ : Unit) k => T.a (w', k))
    refine ⟨P.image (φ.tgt w'), (hasMap_mat fun _ _ => On.compl (T.on_a _) (d w')).image (o w').2, ?_, fun w => range_le_iff.2 fun x => Lin.Map.mem_image.2
      ⟨_, Lin.Sub.mem_pi.1 (φ.src_le w ((r w).le (Lin.Map.mem_image.2 ⟨(T.b · x), trivial, rfl⟩))) w', by simp [P]⟩⟩
    rw [mul_comm, ← Op.rk_range, ← rk_inf_pow ⟨_, tgt w', by simpa using range_mem T.on_E⟩, ← image_idem T.idem ⟨_, tgt w', by simpa using T.on_E⟩,
      show P = P.comp (diag _ T.E) by ext; simp only [P, Lin.Map.comp_apply, mat_apply, Matrix.of_apply, diag_apply, ← Op.mul_apply, T.a_E], Lin.Map.image_comp]
    exact P.rk_image_le _
  let ε := Op.mapHom e.toHom
  let P := (Lin.Map.pi fun w' => mat (.of fun (_ : Unit) k => ε (T.a (w', k))))
  have keep {a : Op K} (z : On Z a.graph) {w} {X : Ω.Sub Unit} (x : On (U w) X) {m} (h : (fun _ => m) ∈ X) : (fun _ => ε a m) ∈ X :=
    apply_mem (On.indep x (by simpa [ε] using z) (d w)) h
  have sum {X : Ω.Sub Unit} {ι : Type} [Fintype ι] {x : ι → Ω.M} (h : ∀ i, (fun _ => x i) ∈ X) : (fun _ => ∑ i, x i) ∈ X := by
    convert sum_mem (t := univ) fun i _ => h i; simp
  have ba p q x : ε (T.b p) (ε (T.a q) x) = if p = q then ε T.E x else 0 := by
    rw [← Op.mul_apply, ← map_mul]; split; exacts [by rw [‹p = q›, T.b_a], by rw [T.orth ‹_›, map_zero]; rfl]
  replace r w : (mat ((M w).map ε)).range = e (φ.src w) := by simp [← r, onMap_mat, ε]
  have hom x : D.dg.hom ((Matrix.of fun w' w => ∑ k, T.a (w', k) * ∑ p, M w (w', k) p * T.b p).map ε) x = P (∑ w, mat ((M w).map ε) fun p => ε (T.b p) (x (w, ()))) := by
    rw [Dg.hom_apply]; ext; simp [P]
  set A := univ.sup fun j => e (φ.src j) ⊓ (D.top j).pow _ with hA
  have a : On Zᶜ A := Class.finsetSup _ fun w _ => Class.inf _ (e.on (src w)) (Class.pow _ (On.compl (lies w).1 (d w).symm))
  have E : On Zᶜᶜ (ε T.E).graph := by simpa [ε] using T.on_E
  rw [Formula.rank, ← mul_div_assoc, ← hA, ← op_norm_map e.toEmb, mul_comm, ← Op.rk_range]; congr 1
  refine .trans ?_ (exc_inf_pow_eq_exc_mul_rk a (Class.pi _ fun w => Class.pow _ (On.compl (lies w).2 (d w).symm)) (range_mem E))
  change _ = exc (A ⊓ (ε T.E).range.pow _) _
  rw [← image_idem (by rw [← map_mul, T.idem]) ⟨_, a, E⟩, excess_image₅, Dg.rank]
  convert excess_image₅ P A (.pi D.bot) using 2
  · refine le_antisymm (Lin.Map.image_le_iff.2 fun x h => Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨_, sum_mem fun w m =>
      le_sup (f := fun j => e (φ.src j) ⊓ (D.top j).pow _) m ⟨(r w).le (Lin.Map.mem_image.2 ⟨_, trivial, rfl⟩), mem_pow.2 fun q => ?_⟩, (hom x).symm⟩))
      (Lin.Map.image_le_iff.2 (Finset.sup_le fun w _ y ⟨m, t⟩ => Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2
        ⟨fun v => if v.1 = w then ∑ p, ε (T.a p) (y p) else 0, Lin.Sub.mem_pi.2 fun v => ?_, (hom _).trans ?_⟩)))
    · rw [mat_apply]; exact sum fun p => apply_mem ⟨_, (lies w).1, by simpa [ε] using off w q p⟩ (keep (T.on_b p) (lies w).1 (Lin.Sub.mem_pi.1 h w))
    · by_cases c : v = w; exacts [by simpa [c] using sum fun p => keep (T.on_a p) (lies w).1 (mem_pow.1 t p), by simp [c]]
    obtain ⟨x, -, q⟩ := Lin.Map.mem_image.1 ((r w).ge m)
    rw [Fintype.sum_eq_single w fun v n => by simp [n, -mat_apply]]
    simp only [↓reduceIte, map_sum, ba, sum_ite_eq, mem_univ]
    have fix : mat ((M w).map ε) y = y := by rw [← q, ← Lin.Map.comp_apply, ← mat_mul, ← Matrix.map_mul, idem]
    have c p q x : ε (T.a p) (ε (M w p q) (ε T.E x)) = ε (T.a p) (ε (M w p q) x) := by
      simp only [← Op.mul_apply, ← map_mul, ← (commute T.on_E (on w p q)).eq, ← mul_assoc, T.a_E]
    conv_rhs => rw [← fix]
    simp [P, c]
  ext y; simp only [Lin.Map.mem_preimage, Lin.Sub.mem_pi, Lin.Sub.mem_pow, diag_apply, P, Lin.Map.pi_apply, mat_apply, Matrix.of_apply]
  refine forall_congr' fun w => ⟨fun h => sum fun k => ?_, fun h k => by simpa [ba] using keep (T.on_b (w, k)) (lies w).2 h⟩
  simpa only [← Op.mul_apply, ← map_mul, T.a_E] using keep (T.on_a (w, k)) (lies w).2 (h k)

end SteinbergForms.Descent
