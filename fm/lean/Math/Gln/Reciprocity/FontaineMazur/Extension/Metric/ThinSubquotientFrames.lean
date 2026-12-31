import Gln.Reciprocity.FontaineMazur.Extension.Metric.MarkedFrames
import Gln.Reciprocity.FontaineMazur.Extension.Metric.LinearSubspaces
import Gln.Reciprocity.FontaineMazur.Extension.SubquotientProduct

noncomputable section

open MeasureTheory Set MetricLattice

namespace FontaineMazurTheory.Naming

open IndexRelabelling Bundle

variable {Λ : DepthSpace} {G : Ground Λ} {L A B M Q : Bundle Λ} {η p : ℝ}

structure Over (m : Embedding L G.toBundle) (a : Subquotient A G.toBundle) (e : Subquotient M L) : Prop where
  bot : m.sub (e.sub ⊥) = G.tensor.right (a.sub ⊥)
  top : m.sub (e.sub ⊤) = G.tensor.right (a.sub ⊤)
  ratio : e.ratio = a.ratio
  shift : e.shift = a.shift

section

variable (m : Embedding L G.toBundle) (hs : ∀ S, G.tensor.left S ∈ range m.sub) (hl : ∀ Y, G.tensor.lat Y G.o ∈ range m.lat)
  (a : Subquotient A G.toBundle) (hA : A.NearNeutral η) (a₀ : G.tensor.right (a.sub ⊥) ∈ range m.sub)
  (a₁ : G.tensor.right (a.sub ⊤) ∈ range m.sub)

include hs hl hA a₀ a₁

theorem exists_over : ∃ (M : Bundle Λ) (e : Subquotient M L) (b : NearMap (.id Λ) η G.toBundle M), Over m a e ∧
    (∀ {S V}, m.sub V = G.tensor.left S → b.sub S = e.res V) ∧ ∀ {Y Z}, m.lat Z = G.tensor.lat Y G.o → b.lat Y = e.lat Z := by
  obtain ⟨V₀, h₀⟩ := a₀
  obtain ⟨V₁, h₁⟩ := a₁
  have le : m.sub V₀ ≤ m.sub V₁ := h₀ ▸ h₁ ▸ G.tensor.right_mono (by simp)
  have f₀ : (m.sub V₀).FinDeg := h₀ ▸ G.tensor.finDeg_right (by simp)
  have f₁ : (m.sub V₁).FinDeg := h₁ ▸ G.tensor.finDeg_right (by simp)
  obtain ⟨Q, g, g₀, g₁, gr, gs⟩ := exists_subquotient le f₀ f₁ a.ratio_pos a.shift
  obtain ⟨M, e, rfl, rfl, er, es⟩ :=
    exists_subquotient (m.sub_le_sub.1 le) (m.finDeg_sub_iff.1 f₀) (m.finDeg_sub_iff.1 f₁) a.ratio_pos a.shift
  obtain ⟨n, ns, nl⟩ := Subquotient.exists_embedding m e g g₀ g₁ (gr.trans er.symm) (gs.trans es.symm)
  obtain ⟨b, bs, bl⟩ := NearMap.exists_piece a hA g (g₀.trans h₀) (g₁.trans h₁) gr gs
  have ks {S V} (h : m.sub V = G.tensor.left S) : n.sub (e.res V) = b.sub S :=
    g.sub_injective (by simp only [ns, bs, Subquotient.sub_res, map_sup, map_inf, g₀, g₁, h])
  have kl {Y Z} (h : m.lat Z = G.tensor.lat Y G.o) : n.lat (e.lat Z) = b.lat Y := by rw [nl, bl, h]
  obtain ⟨c, cs, cl⟩ := b.exists_factor n (fun S => ⟨_, ks (hs S).choose_spec⟩) fun Y => ⟨_, kl (hl Y).choose_spec⟩
  exact ⟨M, e, c, ⟨h₀, h₁, er, es⟩, fun h => n.isometry_sub.injective (by rw [cs, ks h]),
    fun h => n.isometry_lat.injective (by rw [cl, kl h])⟩

theorem exists_frame (b : Subquotient B G.toBundle) (hB : B.NearNeutral η) (b₀ : G.tensor.right (b.sub ⊥) ∈ range m.sub)
    (b₁ : G.tensor.right (b.sub ⊤) ∈ range m.sub) :
    ∃ (F : G.Frame (.id Λ) (η + η)) (e : Subquotient F.M L) (f : Subquotient F.N L) (g : Subquotient F.P G.toBundle),
      Over m a e ∧ Over m b f ∧ Subquotient.Induces ((cross G).comap m m) e f g F.t ∧
      (∀ σ X, (F.act σ).sub (g.res X) = g.res (σ.wide.sub X)) ∧ ∀ S, F.old.sub S = g.res (G.tensor.left S) := by
  have le : η ≤ η + η := le_add_of_nonneg_left hA.nonneg
  obtain ⟨M, e, embedLeft, he, ls, ll⟩ := exists_over m hs hl a (hA.mono le) a₀ a₁
  obtain ⟨N, f, embedRight₂, hf, rs, rl⟩ := exists_over m hs hl b (hB.mono le) b₀ b₁
  obtain ⟨P, g, t, h⟩ := Subquotient.exists_product ((cross G).comap m m) e f
  obtain ⟨C, c, u, k⟩ := Subquotient.exists_product G.tensor a b
  have bot : g.sub ⊥ = G.tensor.right (c.sub ⊥) := by
    simp [h.bot, k.bot, he.bot, he.top, hf.bot, hf.top, ← G.left_eq, ← G.right_eq]
  have top : g.sub ⊤ = G.tensor.right (c.sub ⊤) := by simp [h.top, k.top, he.top, hf.top, ← G.left_eq, ← G.right_eq]
  obtain ⟨old, os, ol⟩ := NearMap.exists_piece c (hA.tensor hB u) g bot top (by rw [h.ratio, k.ratio, he.ratio, hf.ratio])
    (by rw [h.shift, k.shift, he.shift, hf.shift])
  obtain ⟨act, act_one, act_mul, as, al⟩ := exists_act (G := G) (·.wide) rfl (fun _ _ => rfl) g (by simp [bot]) (by simp [top])
  choose V hV using hs
  choose Z hZ using hl
  exact ⟨{
    P, M, N, t, act, act_one, act_mul, old, embedLeft, embedRight₂
    act_original σ := ⟨by simp [os, as], by simp [ol, al]⟩
    left_embed₂ S := by simp [ls (hV S), left_res h, os, hV, ← G.left_eq]
    right_embed₂ S := by simp [rs (hV S), right_res h, os, hV, ← G.right_eq]
    lat_embed Y Y' := by rw [ll (hZ Y), rl (hZ Y'), h.lat, ol, Tensor.comap_lat, hZ, hZ, cross_lat] }, e, f, g, he, hf, h, as, os⟩

end

variable {μ : Measure ℝ} {D : Grading G.Sub μ} (hD : G.IsDistance D) {ι : Type} {close : Set (ι × ℝ)}
  {nets : Set (Finset ι × ℝ)}

include hD

theorem exists_grading (g : Subquotient Q G.toBundle) (hQ : Q.NearNeutral η) {f : ℕ ↪ ℕ} (n₀ : Avoids even (g.sub ⊥))
    (n₁ : Avoids even (g.sub ⊤)) (s₀ : (probe D f).Splits (g.sub ⊥)) (s₁ : (probe D f).Splits (g.sub ⊤)) :
    ∃ r : Grading Q.Sub μ, (∀ A, r A = g.res (probe D f A)) ∧ ∀ {A}, MeasurableSet A → (r A).DegGE (-η) := by
  refine ⟨⟨fun A => g.res (probe D f A), fun {A} hA => ?_, by simp, fun hA hB => ?_⟩, fun _ => rfl, fun hA => ?_⟩
  · have := val_res g (probe D f A)
    rw [inf_comm, val_inf_between hD (apart_even_trans_odd f) s₁ n₁ hA, inf_comm, val_inf_between hD (apart_even_trans_odd f) s₀ n₀ hA,
      ← sub_mul, ← ratio_eq g hQ.dim_eq] at this
    rw [mul_left_cancel₀ g.ratio_pos.ne' this, D.measure_eq hA, D.val_eq hA]
  · rw [Grading.map_inter _ hA hB]
    exact (event hD _ _ hB).res_inf_fst g (s₀ hB) (s₁ hB) ((probe D f).splits_self hA hB)
  · have := ((event hD _ _ hA).induced g (s₀ hA) (s₁ hA)).degGE_fst_of_le fun _ => hQ.deg_le
    rwa [hQ.deg_top, zero_sub] at this

theorem res_triangle (g : Subquotient Q G.toBundle) {f : ℕ ↪ ℕ} (n₀ : g.sub ⊥ ∈ range G.tensor.right)
    (n₁ : g.sub ⊤ ∈ range G.tensor.right) (s₀ : (probe D f).Splits (g.sub ⊥)) (s₁ : (probe D f).Splits (g.sub ⊤))
    {A B C} (h : Triangle D A B C) :
    g.res ((G.rename (sides even (.refl ℕ))).sub (probe D f A)) ⊓ g.res ((G.rename (sides odd (.refl ℕ))).sub (probe D f B)) ≤
      g.res (G.tensor.left (D C)) := by
  have a (w : ℕ ↪ ℕ) := (apart_even_trans_odd f).symm.right w
  have e (w) {A} (hA : MeasurableSet A) :
      (G.rename (sides w (.refl ℕ))).sub (probe D f A) = between D (f.trans odd) (w.trans even) A := by
    rw [between_symm hD (a w) hA]; exact rename_between_eq D (apart_even_trans_odd f) A
  have s {X} (n : X ∈ range G.tensor.right) (s : (probe D f).Splits X) : (event hD (f.trans odd) (odd.trans even) h.hB).Splits X := by
    obtain ⟨X, rfl⟩ := n
    have := (G.rename (sides odd (.refl ℕ))).sub_le_sub.2 (s h.hB)
    simp only [map_sup, map_inf, e _ h.hB, e _ h.hB.compl, G.rename_sides_right, G.rename_refl] at this
    exact this
  rw [e _ h.hA, e _ h.hB, ← between_even_odd D C, G.left_eq, rename_between D apart_even_odd]
  exact (Splitting.res_inf_fst _ g (s n₀ s₀) (s n₁ s₁)
    (commute_between hD (a _) (a _) (apart_even_odd.symm.map _) h.hA h.hB)).ge.trans
    (g.res_mono (h.le (a _) (a _) (apart_even_odd.map _)))

theorem Pair.nonempty_marked (P : Pair D close nets) (a : Subquotient A G.toBundle) (b : Subquotient B G.toBundle)
    (hA : A.NearNeutral η) (hB : B.NearNeutral η) (a₀ : P.Linear (a.sub ⊥)) (a₁ : P.Linear (a.sub ⊤))
    (b₀ : P.Linear (b.sub ⊥)) (b₁ : P.Linear (b.sub ⊤))
    (max : ∀ V' V W' W, FinLE V' V → FinLE W' W → P.push.Linear V' → P.push.Linear V → P.push.Linear W' → P.push.Linear W →
      block G.tensor P.push.s.fst V' V W' W ≤ p * ((val V - val V') * (val W - val W')))
    (dense : (p - (η + η)) * (a.ratio * b.ratio) ≤ block G.tensor P.s.fst (a.sub ⊥) (a.sub ⊤) (b.sub ⊥) (b.sub ⊤)) :
    Nonempty (Marked D close nets (.id Λ) (η + η) p) := by
  obtain ⟨K, hK⟩ := P.exists_isLinear hD
  obtain ⟨L, m, subs, lats, -, gen⟩ := K.exists_generated (range_subset_iff.2 hK.lat_mem) ⟨G.o, by simp⟩
  have mem {V} (h : P.Linear V) : G.tensor.right V ∈ range m.sub := by rwa [subs, G.right_eq, hK.right_mem]
  have lin (V) : P.push.Linear (m.sub V) := hK.linear (subs ▸ mem_range_self V)
  obtain ⟨F, e, f, g, he, hf, h, as, os⟩ := exists_frame m (subs ▸ hK.left_mem) (range_subset_iff.1 lats) a hA (mem a₀)
    (mem a₁) b hB (mem b₀) (mem b₁)
  let s := P.s.map (G.rename odd)
  have l (V) : s.Splits (((cross G).comap m m).left V) := (lin V).cross_left
  have r (V) : s.Splits (((cross G).comap m m).right V) := (lin V).cross_right
  have s₀ : s.Splits (g.sub ⊥) := h.bot ▸ ((l _).inf (r _)).sup ((l _).inf (r _))
  have s₁ : s.Splits (g.sub ⊤) := h.top ▸ (l _).inf (r _)
  have bot := h.bot
  have top := h.top
  simp only [Tensor.comap_left, Tensor.comap_right, BoundedLatticeHom.comp_apply, G.tensorOn_left, G.tensorOn_right, he.bot,
    he.top, hf.bot, hf.top, G.rename_sides_right, ← G.left_eq, ← G.right_eq] at bot top
  have n₀ : g.sub ⊥ ∈ range G.tensor.right := by rw [bot, ← map_inf, ← map_inf, ← map_sup]; exact mem_range_self _
  have n₁ : g.sub ⊤ ∈ range G.tensor.right := by rw [top, ← map_inf]; exact mem_range_self _
  have new {X} (n : X ∈ range G.tensor.right) : Avoids even X := by
    obtain ⟨X, rfl⟩ := n; rw [G.right_eq]; exact avoids_rename apart_even_odd.symm X
  have p₀ (k) {w} (hw : w ∈ ({even, odd} : Set (ℕ ↪ ℕ))) : (probe D ((P.p k).trans w)).Splits (g.sub ⊥) :=
    bot ▸ ((a₀.splits_both k hw).1.inf (b₁.splits_both k hw).2).sup ((a₁.splits_both k hw).1.inf (b₀.splits_both k hw).2)
  have p₁ (k) {w} (hw : w ∈ ({even, odd} : Set (ℕ ↪ ℕ))) : (probe D ((P.p k).trans w)).Splits (g.sub ⊤) :=
    top ▸ (a₁.splits_both k hw).1.inf (b₁.splits_both k hw).2
  have key (k) {w} (hw : w ∈ ({even, odd} : Set (ℕ ↪ ℕ))) {M N} (t : Tensor M N F.P) (e : Subquotient M L)
      (eq : ∀ V, t.left (e.res V) = g.res ((G.rename (sides w w)).sub (m.sub V))) :
      ∃ r : Grading F.P.Sub μ, (∀ A, r A = g.res (probe D ((P.p k).trans w) A)) ∧ Side (η + η) F.act w t r := by
    obtain ⟨r, hr, deg⟩ := exists_grading hD g F.old.nearNeutral (new n₀) (new n₁) (p₀ k hw) (p₁ k hw)
    refine ⟨r, hr, deg, fun hA σ => ?_⟩
    obtain ⟨V, hV⟩ := subs.ge (hK.symmetrySubMemSubspaces σ k hA)
    refine ⟨e.res V, e.finDeg_res (m.finDeg_sub_iff.1 (hV ▸ σ.wide.finDeg_sub (degGE_between hD _ _ hA).1)), ?_⟩
    rw [eq, hr, as, as, hV, ← rename_sides_frameSplitting, σ.wide_rename, Ground.Symmetry.rename_wide, G.rename_rename_sub, sides_trans_sides]
    rfl
  choose ρ hρ side using fun k => key k (.inl rfl) F.t e fun V => by simp [left_res h]
  choose ρ' hρ' side' using fun k => key k (.inr rfl) F.t.swap f fun V => by simp [right_res h]
  have comm (k l) : (probe D ((P.p k).trans even)).Commute (probe D ((P.p l).trans even)) :=
    frameSplitting_commute_of_apart hD (pairwise_double P.pairwise) (mem_image2_of_mem ⟨k, rfl⟩ (.inl rfl)) (mem_image2_of_mem ⟨l, rfl⟩ (.inl rfl))
  have blocks (V' V W' W) : block ((cross G).comap m m) s.fst V' V W' W =
      block G.tensor P.push.s.fst (m.sub V') (m.sub V) (m.sub W') (m.sub W) := by
    simp only [block, push_s, Splitting.map_fst, ← val_cross]; rfl
  refine ⟨{
    toFrame := F, s := s.induced g s₀ s₁, r := ρ, r' := ρ', side, side'
    act_fst σ := (as σ _).trans (congrArg g.res (wide_odd σ _))
    act_snd σ := (as σ _).trans (congrArg g.res (wide_odd σ _))
    splits_left V := by rw [← e.res_sub V, left_res h]; exact s.induced_splits_res g s₀ s₁ (l _)
    splits_right V := by rw [← f.res_sub V, right_res h]; exact s.induced_splits_res g s₀ s₁ (r _)
    splits_lat := e.lat_surjective.forall.2 fun Y => f.lat_surjective.forall.2 fun Z => ?_
    indep := indep_of_densest h l r F.embedLeft.nearNeutral.dim_eq F.embedRight₂.nearNeutral.dim_eq (fun hV hW => by
      simpa only [blocks, m.val_sub] using max _ _ _ _ (m.finLE hV) (m.finLE hW) (lin _) (lin _) (lin _) (lin _)) ?_
    commute k l B hB A hA := by
      simp only [hρ]
      exact (event hD _ _ hA).induced_splits_res g (p₀ k (.inl rfl) hA) (p₁ k (.inl rfl) hA) (comm k l hB hA)
    triangle k _ _ _ t := by
      simp only [hρ, as, os]
      exact res_triangle hD g n₀ n₁ (p₀ k (.inl rfl)) (p₁ k (.inl rfl)) t
    near x hx A B t := ?_
    net x hx := (g.res_mono (P.le_sup x hx)).trans ?_ }⟩
  · rw [h.lat]
    refine s.induced_splitsLat g s₀ s₁ (gen.tensor_mem gen _ s.substructure l r ?_ Y Z)
    rintro _ ⟨Y, hY⟩ _ ⟨Z, hZ⟩
    rw [Tensor.comap_lat, ← hY, ← hZ, cross_lat]
    exact splitsLat_map_rename_odd P.s _
  · have v (V W) := (G.rename (sides odd odd)).val_sub (G.tensor.left V ⊓ G.tensor.right W ⊓ P.s.fst)
    simp only [map_inf, G.rename_sides_left, G.rename_sides_right, ← G.right_eq] at v
    rw [blocks]
    simpa only [block, h.ratio, he.ratio, hf.ratio, he.bot, he.top, hf.bot, hf.top, push_s, Splitting.map_fst, v] using dense
  · have a := (apart_even_trans_odd (P.p x.1)).left (P.p x.1)
    rw [hρ, hρ', inf_comm, Splitting.induced_fst, ← s.res_inf_fst g s₀ s₁ (P.commutes _ _ (.inl rfl) t.hB), inf_comm,
      between_symm hD (apart_even_trans_odd _) t.hB, between_symm hD (apart_even_trans_odd _) t.hC]
    exact g.res_mono ((inf_le_inf_right _ (((G.rename odd).sub_le_sub.2 (P.le_between x hx)).trans_eq
      (rename_between D a _ _))).trans (t.le (a.map odd) (apart_even_trans_odd _).symm (apart_even_trans_odd _).symm))
  · induction x.1 using Finset.cons_induction with
    | empty => simp
    | cons k N _ ih =>
      have : (probe D ((P.p k).trans even)).Splits (N.sup fun k => probe D ((P.p k).trans even) (Iic x.2)) :=
        Finset.sup_induction (by simp) (fun _ a _ b => a.sup b) fun l _ => comm k l measurableSet_Iic
      have := ((p₁ k (.inl rfl)).distributes this (measurableSet_Iic (a := x.2))).swap.inf_sup
      simp only [inf_comm (g.sub ⊤)] at this
      rw [Finset.sup_cons, Finset.sup_cons, hρ]
      refine le_trans (g.sub_le_sub.1 ?_) (sup_le_sup_left ih _)
      simp only [map_sup, g.sub_res, this, ← sup_sup_distrib_right, le_rfl]

end FontaineMazurTheory.Naming
