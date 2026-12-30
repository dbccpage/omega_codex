import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.IntegralBases.FinitelyManyRows

noncomputable section
namespace SteinbergForms.Canonical.PairedFactors
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology
open Cover.Rational (Ground)
open Filling.Divisor (std)

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ α β m : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β] [Fintype m] {U : Set Site} {θ ε c : ℝ} {k d : ℕ}

theorem left_le {ρ : K.Map α β} (i : ρ.act (ball 0) ≤ ball 0) : (ρ.left m).act (ball 0) ≤ ball 0 := by grw [← ball_left, ValuedField.act_left, i, ball_left]

theorem comp_le {f : K.Map α β} {g : K.Map ι α} (i : f.act (ball 0) ≤ ball 0) (j : g.act (ball 0) ≤ ball 0) : (f.comp g).act (ball 0) ≤ ball 0 := by grw [act_comp, j, i]

theorem mat_le (f : Mat α β) : (Lin.Map.ofMat f : K.Map α β).act (ball 0) ≤ ball 0 := by simp

theorem copair_le {f : K.Map α β} {g : K.Map ι β} (i : f.act (ball 0) ≤ ball 0) (j : g.act (ball 0) ≤ ball 0) : (f.copair g).act (ball 0) ≤ ball 0 := by
  grw [show f.copair g = f.comp (.ofMat .fst) + g.comp (.ofMat .snd) by ext; simp, act_add_le, comp_le i (mat_le _), comp_le j (mat_le _), sup_idem]

theorem dep_add_le {f g : K.Map α β} {M} (i : f.act M ≤ ball 0) : dep θ ((f + g).act M) ⊥ ≤ dep θ (f.act M) ⊥ + dep θ (g.act M) ⊥ := by grw [act_add_le, dep_sup_le i]

theorem dep_comp_le {f : K.Map α β} {g : K.Map ι α} {M} (i : f.act (ball 0) ≤ ball 0) (j : g.act M ≤ ball 0) : dep θ ((f.comp g).act M) ⊥ ≤ dep θ (g.act M) ⊥ := by
  rw [act_comp]; exact dep_act_le i j (by simp)

theorem dep_push {ρ : K.Map α Unit} {N} {M : K.Mod (α × m)} (p : 0 ≤ θ) (i : ρ.act (ball 0) ≤ ball 0) (h : Nat.card m * gap θ N (ρ.submodulePreimage (ball θ)) ≤ ε)
    (j : M ≤ ball 0) {M'} (l : M' ≤ ball 0) : dep θ ((ρ.left m).act M) ((ρ.left m).act M') ≤ dep θ M (M' ⊔ N.left m) + ε := by
  have e : dep θ (N.left m) ((ρ.submodulePreimage (ball θ)).left m) = Nat.card m * dep θ N (ρ.submodulePreimage (ball θ)) := by
    rw [dep, dep, ← len_left _ _, left_sup, left_inf, ball_left, ball_left]
  grw [dep_act (left_le i) j, dep_triangle p M (M' ⊔ N.left m), dep_sup_le l, dep_zero (act_le_iff.1 le_sup_right), ← h, gap, ← dep_nonneg θ _ N, zero_add, add_zero, ← e,
    ← preact_left, ball_left]
  gcongr; simp

def spread (α : Type) [Fintype α] (j : Fin k → K.Map Unit m) : K.Map (Fin k × α) (α × m) := .cotuple fun i => wide α (j i)

theorem act_cotuple (f : Fin k → K.Map α β) (M : K.Mod α) : (Lin.Map.cotuple f).act (M.right _) = Finset.univ.sup fun i => (f i).act M := by
  refine le_antisymm (act_le_iff.2 fun x m => (mem_preact _).2 ?_) (Finset.sup_le fun i _ => act_le_iff.2 fun x m => (mem_preact _).2 ((mem_act _).2
    ⟨fun p => if p.1 = i then x p.2 else 0, mem_right.2 fun j => by by_cases h : j = i <;> simp [h, m], ?_⟩))
  · convert sum_mem (t := .univ) fun i h => Finset.le_sup (f := fun i => (f i).act M) h ((mem_act _).2 ⟨_, mem_right.1 m i, rfl⟩); ext; simp
  · ext; simp; rw [Finset.sum_eq_single i] <;> simp +contextual

theorem spread_le {j : Fin k → K.Map Unit m} (h : ∀ i, (j i).act (ball 0) ≤ ball 0) : (spread α j).act (ball 0) ≤ ball 0 := by
  rw [← ball_right, spread, act_cotuple]; exact Finset.sup_le fun i _ => by grw [wide_ball, h, ball_right]

theorem near_summand {f : K.Map α m} {a : K.Map κ m} {b : K.Map m κ} (p : 0 ≤ θ) (i : f.act (ball 0) ≤ ball 0) (ia : a.act (ball 0) ≤ ball 0) (ib : b.act (ball 0) ≤ ball 0)
    (e : a.comp (b.comp a) = a) : dep θ ((f - a.comp (b.comp f)).act (ball 0)) ⊥ + dep θ (a.act (ball 0)) ⊥ ≤ θ * rk f.range + dep θ (a.act (ball 0)) (f.act (ball 0)) := by
  have x := dep_act_le (θ := θ) (f := 1 - a.comp b) (N := a.act (ball 0)) (N' := ⊥) ((act_sub_le ..).trans (sup_le (by simp) (comp_le ia ib))) i
    (by rw [← act_comp, Lin.Map.sub_comp, Lin.Map.comp_assoc, e]; simp)
  have k {M N : K.Mod m} (i : M ≤ ball 0) (j : N ≤ ball 0) : dep θ (M ⊔ N) ⊥ = dep θ M N + dep θ N ⊥ := by
    rw [dep_split le_sup_right j, sup_bot_eq, dep_eq (sup_le i j), dep_eq i, len_sup_of_le le_sup_right]
  have y := (k i ia).symm.trans ((congrArg (dep θ · ⊥) (sup_comm ..)).trans (k ia i))
  have z := dep_le_rk p i ⊥
  rw [← act_comp, Lin.Map.sub_comp, Lin.Map.one_comp, Lin.Map.comp_assoc] at x
  rw [span_act, span_ball] at z; linarith

theorem dep_square {κ'} [Fintype κ'] {x : K.Map α m} {y : K.Map β m} {a : K.Map κ m} {b : K.Map κ' m} {r : K.Map m κ} {s : K.Map m κ'} {f : K.Map m m} {F : K.Map κ' κ} {M}
    (ix : x.act (ball 0) ≤ ball 0) (iy : y.act (ball 0) ≤ ball 0) (ia : a.act (ball 0) ≤ ball 0) (ib : b.act (ball 0) ≤ ball 0) (ir : r.act (ball 0) ≤ ball 0)
    (is : s.act (ball 0) ≤ ball 0) (i : f.act (ball 0) ≤ ball 0) (iF : F.act (ball 0) ≤ ball 0) (iM : M ≤ ball 0) :
    dep θ (((r.comp x).copair (((r.comp a).comp F).comp (s.comp y))).act M) ⊥ ≤
      dep θ ((x.copair (f.comp y)).act M) ⊥ + (dep θ ((a.comp F - f.comp b).act (ball 0)) ⊥ + dep θ ((y - b.comp (s.comp y)).act (ball 0)) ⊥) := by
  have u := (act_sub_le ..).trans (sup_le (comp_le ia iF) (comp_le i ib)); have v := (act_sub_le ..).trans (sup_le iy (comp_le ib (comp_le is iy)))
  have w := (act_mono (.ofMat .snd) iM).trans (mat_le _)
  rw [show (r.comp x).copair _ = r.comp (x.copair (a.comp (F.comp (s.comp y)))) by ext; simp]
  grw [dep_comp_le ir ((act_mono _ iM).trans (copair_le ix (comp_le ia (comp_le iF (comp_le is iy)))))]
  rw [show x.copair (a.comp _) = x.copair (f.comp y) + ((a.comp F - f.comp b).comp (s.comp y) - f.comp (y - b.comp (s.comp y))).comp (.ofMat .snd) by ext; simp]
  grw [dep_add_le ((act_mono _ iM).trans (copair_le ix (comp_le i iy))), act_comp, w, act_sub_le ((a.comp F - f.comp b).comp _), act_comp, comp_le is iy, dep_sup_le u,
    dep_comp_le i v]

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {σ : Scales} {Q : Common fun _ : Unit => σ.chart Y} {C k₀ : SubField K} {u v w z : Width}

def Scales.width (σ : Scales) (u : Width) : Width := fun k => u (σ.swap.symm k) / σ.scale (σ.swap.symm k)

theorem div_width : (σ.div (σ.width u) : Filling.Divisor n) = std n u := by simp [Scales.div, Scales.width, mul_div_cancel₀ _ (σ.pos _).ne']

variable (Y) in
def column (u E : Width) : K.Map (Fin (Y.dim (std n u))) (Unit × Fin (Y.dim (std n E))) := (Lin.Map.ofMat (.pull Prod.snd)).comp (Y.gauss.jet (std n u) (std n E))

theorem act_one_ball' (u) : (Y.act (std n u) (std n u) 1).act (ball 0) = lat (Y.frame _) :=
  (act_one_le le_rfl).antisymm ((Y.act_self (lat_le_sub _)).ge.trans (act_mono _ (lat_le_ball _)))

theorem column_one (u E) : (column Y u E).comp (Y.act (std n u) _ 1) = column Y u E := by rw [column, Lin.Map.comp_assoc, Y.gauss.jet_one le_rfl]

theorem column_ball (σ : Scales) (u E) : (column Y u E).act (ball 0) = (σ.jets Y (σ.width u) (std n E)).right Unit := by
  rw [show σ.jets Y (σ.width u) (std n E) = _ from congrArg (fun D => (Y.gauss.jet D (std n E)).act (lat (Y.frame D))) div_width, ← column_one, act_comp, act_one_ball', column, act_comp, act_ofMat]
  generalize (Y.gauss.jet (std n u) (std n E)).act _ = M
  ext x; simp only [Lin.Sub.mem_map, mem_right]; exact ⟨by rintro ⟨v, h, rfl⟩; simpa, fun h => ⟨_, h (), by simp⟩⟩

theorem column_le (u E) : (column Y u E).act (ball 0) ≤ ball 0 := (column_ball ⟨1, 1, by simp⟩ u E).trans_le (jets_le_ball ..)

theorem exists_retraction {E} (l : u ≤ E) (c : U.Countable) (d : Disjoint Y.sites U) :
    ∃ ρ : K.Map _ _, On Uᶜ ρ.graph ∧ ρ.act (ball 0) ≤ ball 0 ∧ ρ.comp (column Y u E) = Y.act _ (std n u) 1 := by
  obtain ⟨ρ, i, e⟩ := SteinbergRankThree.exists_comp_of_preact_le (a := Y.act _ (std n u) 1) (b := column Y u E) fun x m => (mem_preact _).2 <| by
    have k := Y.gauss.into (D := std n u) (E := std n E) (by simpa)
    simp only [Y.gauss_lattice, height_std, neg_zero] at k
    rw [← column_one, mem_preact, ← ball_right] at m
    exact (k.le ⟨(Frames.Acts.one le_rfl).act_le_sub ⊤ ((mem_act _).2 ⟨x, trivial, rfl⟩), (mem_preact _).2 (by simpa [column] using mem_right.1 m ())⟩).2
  obtain ⟨S, s, o⟩ := exists_on ρ.graph
  obtain ⟨g, fix, d⟩ := exists_perm_disjoint Y.countable s c d.symm
  have k {α β} [Finite α] [Finite β] {f : K.Map α β} (o : On Y.sites f.graph) : (perm g).onMap f = f := Lin.Map.graph_injective (by rw [← Hom.map_graph, On.fixed o fix])
  refine ⟨(perm g).onMap ρ, by rw [← Hom.map_graph]; exact On.compl (On.image o g) d, by simpa [move_act] using (move g).mono i, ?_⟩
  rw [← k (f := column Y u E) (Class.HasMap.comp (P := On _) (.ofMat _) (Y.gauss.on_jet ..)), ← Hom.onMap_comp, e]
  exact k (by simpa using (Frames.Acts.one (Y := Y.toFrames) (le_refl (std n u))).on (S := ∅) fun _ => .one)

section
variable {E : Filling.Divisor n} {j : Fin k → K.Map Unit (Fin (Y.dim E))} {P : K.Sub Unit} {N : K.Mod α} {Z : K.Sub α} {ρ : K.Map α Unit}
  (h : Serves σ C j P θ ε v w N Z) (p : 0 ≤ θ) (ij : ∀ i, (j i).act (ball 0) ≤ ball 0) (iρ : ρ.act (ball 0) ≤ ball 0)
  (near : Nat.card (Fin (Y.dim E)) * gap θ N (ρ.submodulePreimage (ball θ)) ≤ ε)
include h p ij iρ near

theorem Serves.dep_le {J W} (long : θ * rk (Y.frame (σ.div w)) ≤ dep θ J ⊥) (gen : dep θ J ((ρ.left _).act ((σ.jets Y v E).right α)) ≤ ε)
    (split : (lat P).pow α ≤ lat Z ⊔ lat W) : dep θ J ((ρ.left _).act ((spread α j).act ((lat W).right _))) ≤ 6 * ε := by
  have iD := jets_le_ball (σ := σ) (Y := Y) (ι := α) v E
  have i (W : K.Sub α) : (spread α j).act ((lat W).right _) ≤ ball 0 := by grw [lat_le_ball, ball_right, spread_le ij]
  have x := h.onto; have y := h.null; have iZ := i Z; have iW := i W
  simp only [← wide_pow (α := α) _ (lat P)] at x
  rw [← act_cotuple, ← spread] at x y
  replace split := act_mono (spread α j) (right_mono split)
  rw [right_sup, act_sup] at split
  generalize (spread α j).act ((lat Z).right _) = A, (spread α j).act ((lat W).right _) = B, (spread α j).act (((lat P).pow α).right _) = S,
    (σ.jets Y v E).right α = D at x y iZ iW iD split gen ⊢
  have a := dep_push p iρ near iD bot_le
  have b := (dep_le_of_le (θ := θ) (M := S ⊔ N.left _) (N := B ⊔ N.left _) (by grw [split, sup_assoc]; exact sup_le_sup_left le_sup_right _) iZ).trans
    (dep_mono le_rfl le_sup_right)
  rw [act_bot, bot_sup_eq] at a
  linear_combination a + b + x + y + 2 * gen + long + dep_push p iρ near iD iW + dep_triangle p D (S ⊔ N.left _) (B ⊔ N.left _) +
    dep_triangle p J ((ρ.left _).act D) ⊥ + dep_triangle p J ((ρ.left _).act D) ((ρ.left _).act B)

theorem Serves.exists_basis {J} (ground : Ground C k₀) (kP : C P) (u : U.Countable) (oZ : On Uᶜ Z) (oP : On Uᶜ P) (big : rk (Y.frame (σ.div w)) + ε ≤ d)
    (long : θ * rk (Y.frame (σ.div w)) ≤ dep θ J ⊥) (gen : dep θ J ((ρ.left _).act ((σ.jets Y v E).right α)) ≤ ε) :
    ∃ (G : K.Map (Fin d) (Fin k × α)) (b : K.Map (Fin d) (Fin d)), (C G.graph ∧ On Uᶜ G.graph ∧ G.act (ball 0) ≤ ball 0 ∧ G.range ≤ P.pow _) ∧
      (C b.graph ∧ On Uᶜ b.graph ∧ b.act (ball 0) ≤ ball 0) ∧ max (rk G.range) (rk b.range) ≤ rk (Y.frame (σ.div w)) + ε ∧
        dep θ J ((((ρ.left _).comp ((spread α j).comp G)).comp b).act (ball 0)) ≤ 6 * ε := by
  obtain ⟨S, a, b⟩ := h.indep
  obtain ⟨T, lT, cT, oZ⟩ := On.exists_countable (On.inter a oZ)
  obtain ⟨R, lR, cR, oP⟩ := On.exists_countable (On.inter b oP)
  obtain ⟨W, kW, oW, rW, top⟩ : ∃ W, C W ∧ On (U ∪ R)ᶜ W ∧ rk W = exc ⊤ Z ∧ lat Z ⊔ lat W = ball 0 := by
    obtain ⟨W, kW, c, top⟩ := exists_compl ground.toSplit h.mem
    obtain ⟨L, cL, o⟩ := exists_on W
    obtain ⟨g, fix, d⟩ := exists_perm_disjoint cT cL (u.union cR) (by sites)
    exact ⟨_, C.perm_mem g kW, On.compl (On.image o g) d, by simp [excess_of_ge₂, ← rk_add_of_isCompl c, -Nat.card_eq_fintype_card],
      by simpa [On.fixed oZ fix] using congr(move g $top)⟩
  have r : rk ((W ⊓ P.pow α).right (Fin k)) ≤ rk (Y.frame (σ.div w)) + ε := by rw [rk_right, rk_inf_pow (by sites), rW, Nat.card_fin]; linarith [h.corank]
  obtain ⟨G, X, kG, kX, oG, oX, rX, eX, eG⟩ := (ground.lat (A := (W ⊓ P.pow α).right (Fin k)) (Class.right _ (Class.inf _ kW (Class.pow _ kP)))).exists_basis
    ground (Fin d) (by rw [span_lat, Nat.card_fin]; exact r.trans big) u
  rw [span_lat] at rX
  obtain ⟨b, -, kb, -, ob, -, -, -, eb⟩ := (ground.lat kX).exists_basis ground (Fin d) (by simpa using rX.trans_le (r.trans big)) u
  have sG := congr(span $eG); have sb := congr(span $eb)
  rw [span_act, span_ball, span_lat] at sG sb
  refine ⟨G, b, ⟨kG, oG, eG.trans_le (lat_le_ball _), sG.trans_le fun x => by simp +contextual⟩, ⟨kb, ob, by simp [eb]⟩, by simpa only [sG, sb, rX, max_self], ?_⟩
  rw [act_comp, act_comp, act_comp, eb, eX, lat_right]
  refine h.dep_le p ij iρ near long gen ?_
  have a : Apart (lat P) (lat Z) := by clear * - oZ oP lT lR; sites
  have b : Apart (lat P) (lat W) := by clear * - oW oP; sites
  have := congr(lat P • $top)
  rw [smul_sup_eq a b, smul_ball_eq, twist_zero, lat_smul_lat (X := W) (by clear * - oW oP; sites)] at this
  exact this.ge.trans (sup_le_sup_right (smul_le_self (lat_le_ball P) a) _)

theorem Serves.exists_relations {G : K.Map ι (Fin k × α)} (kG : C G.graph) (i : G.act (ball 0) ≤ ball 0) (l : G.range ≤ P.pow _) :
    ∃ W, C W ∧ exc ⊤ W ≤ rk (Y.frame (σ.div w)) + ε ∧ dep θ (((ρ.left _).comp ((spread α j).comp G)).act (lat W)) ⊥ ≤ 2 * ε := by
  refine ⟨G.preimage (Z.right _), Class.HasMap.preimage kG (Class.right _ h.mem), ?_, ?_⟩
  · grw [← excess_range₂, l, ← h.corank, show P.pow (Fin k × α) = (P.pow α).right _ by ext; simp, excess_eq_rank_sub_rank_inf₂, ← right_inf, inf_comm, rk_right, rk_right, rk_inf_pow h.indep]
    simp [excess_of_ge₂]; linarith
  have x := dep_push p iρ near (M := (spread α j).act ((lat Z).right _)) (by grw [lat_le_ball, ball_right, spread_le ij]) bot_le
  have y := h.null
  rw [← act_cotuple, ← spread] at y; rw [act_bot, bot_sup_eq] at x
  have : G.act (lat (G.preimage (Z.right _))) ≤ lat (Z.right _) := le_inf (by grw [lat_le_sub, act_sub, Lin.Map.image_le_iff.2 le_rfl]) (by grw [lat_le_ball, i])
  grw [act_comp, act_comp, this, lat_right]; linarith
end

variable (Q) in
def IsValue (S : Set Site) (θ Θ η : ℝ) (v z w : Width) (ρ : K.Map α Unit) : Prop :=
  ∃ U N, Disjoint S U ∧ RowAt Q α U θ Θ η v z (σ.width w) N ∧ gap θ N (ρ.submodulePreimage (ball θ)) ≤ η

variable (Y C) in
structure NearBasis (U : Set Site) (θ ε : ℝ) (u : Width) (ψ : K.Map (Fin d) (Fin (Y.dim (std n u)))) (b : K.Map (Fin d) (Fin d)) : Prop where
  map : On Uᶜ ψ.graph ∧ ψ.act (ball 0) ≤ ball 0
  rational : C b.graph ∧ On Uᶜ b.graph ∧ b.act (ball 0) ≤ ball 0
  rk_le : rk b.range ≤ rk (Y.frame (std n u)) + ε
  onto : dep θ (lat (Y.frame _)) ((ψ.comp b).act (ball 0)) ≤ ε

variable (C) in
def NearKernel (θ ε c : ℝ) (f : K.Map ι κ) : Prop := ∃ Z, C Z ∧ exc ⊤ Z ≤ c + ε ∧ dep θ (f.act (lat Z)) ⊥ ≤ ε

set_option maxHeartbeats 400000 in
theorem Source.exists_bases (S : Source Q) (ground : Ground C k₀) (le : Q.k ≤ C.preimage (Q.emb ())) {W A : Type} [Finite W] [Finite A] (s t : A → W) (u : W → Width)
    (u₀ : ∀ i, (u i).Pos) {E} (thick : ∀ i, u i ≤ E) (one : 1 ≤ θ) (ε₀ : 0 < ε) (ε₁ : ε ≤ 1) : ∃ Θ > 0, ∃ z v, Width.Pos v ∧ ∀ (α : W → Type) [∀ i, Fintype (α i)],
      ∃ η > 0, ∀ {U : Set Site} (ρ : ∀ i, K.Map (α i) Unit) (f : A → K.Map Unit Unit) (F : ∀ a, K.Map _ _), U.Countable → Disjoint Y.sites U →
        (∀ i, On Uᶜ (ρ i).graph ∧ (ρ i).act (ball 0) ≤ ball 0 ∧ IsValue Q U θ Θ η v z (u i) (ρ i) ∧
          dep θ ((column Y (u i) E).act (ball 0)) (((ρ i).left _).act ((σ.jets Y v (std n E)).right _)) ≤ ε) →
        (∀ a, (f a).act (ball 0) ≤ ball 0 ∧ (F a).act (ball 0) ≤ ball 0 ∧ IsValue Q ∅ θ Θ η v z (u (t a)) ((ρ (t a)).copair ((f a).comp (ρ (s a)))) ∧
          dep θ (((column Y (u (t a)) E).comp (F a) - ((f a).left _).comp (column Y (u (s a)) E)).act (ball 0)) ⊥ ≤ ε) →
        ∃ (ψ : ∀ i, _) (b : ∀ i, _), (∀ i, NearBasis (d := Y.dim (std n (u i)) + 1) Y C U θ (6 * ε) (u i) (ψ i) (b i)) ∧ ∀ a,
          NearKernel C θ ((9 + θ) * ε) (rk (Y.frame (std n (u (t a))))) ((ψ (t a)).copair (((Y.act _ _ 1).comp (F a)).comp (ψ (s a)))) := by
  have θ₀ : 0 ≤ θ := by positivity
  obtain ⟨Θ, Θ₀, z, v, v₀, maps⟩ := S.exists_maps ground.toSplit le (fun i : W ⊕ A => σ.width (u (i.elim id t))) (fun _ _ => div_pos (u₀ _ _) (σ.pos _)) (std n E) one ε₀
  refine ⟨Θ, Θ₀, z, v, v₀, fun α _ => ?_⟩
  obtain ⟨η, η₀, maps⟩ := @maps (Sum.elim α fun a => α (t a) ⊕ α (s a)) (Sum.rec (fun i => inferInstanceAs (Fintype (α i))) fun _ => instFintypeSum ..)
  obtain ⟨e, e₀, small⟩ := exists_pos_mul_lt ε₀ (Nat.card (Fin (Y.dim (std n E))))
  refine ⟨_, lt_min η₀ e₀, fun {U} ρ f F cU dU gen arrow => ?_⟩
  choose oρ iρ val gen using gen
  choose if' iF val' comm using arrow
  choose V N dV row near using val
  choose V' N' _ row' near' using val'
  have cV := Set.countable_iUnion fun i => (row i).sites.1; have cV' := Set.countable_iUnion fun i => (row' i).sites.1
  obtain ⟨k, j, P, hj, kP, oP, rel⟩ := maps (U := Sum.elim V V') (N := Sum.rec N N') (cU.union (cV.union cV'))
    (dU.union_right (.union_right (Set.disjoint_iUnion_right.2 (row · |>.sites.2)) (Set.disjoint_iUnion_right.2 (row' · |>.sites.2))))
    (Sum.rec (fun i _ m => .inr (.inl (Set.mem_iUnion_of_mem i m))) fun i _ m => .inr (.inr (Set.mem_iUnion_of_mem i m)))
    (Sum.rec (row · |>.le inf_le_left) (row' · |>.le inf_le_left))
  choose oj ij using hj
  have close {x} (l : x ≤ min η e) : Nat.card (Fin (Y.dim (std n E))) * x ≤ ε := by grw [l, min_le_right, small]
  choose r or ir er using fun i => exists_retraction (thick i) cU dU
  have long i : θ * rk (Y.frame (std n (u i))) ≤ dep θ ((column Y (u i) E).act (ball 0)) ⊥ := by
    grw [← dep_comp_le (ir i) (column_le ..), er, act_one_ball', dep_eq (lat_le_ball _), sup_bot_eq, len_lat_ball _ θ₀]
  choose Z oZ serves using rel
  choose G b hG hb rank onto using fun i => Serves.exists_basis (α := α i) (w := σ.width (u i)) (d := Y.dim (std n (u i)) + 1) (serves (.inl i)) θ₀ ij (iρ i) (close (near i))
    ground kP cU (On.mono (oZ (.inl i)) (compl_le_compl fun _ m => ⟨.inl m, (dV i).notMem_of_mem_left m⟩)) (On.mono oP (compl_le_compl le_sup_left))
    (by grw [div_width, ε₁, rk_mono le_top]; simp) (by rw [div_width]; exact long i) (gen i)
  replace rank i := max_le_iff.1 (div_width (n := n) ▸ rank i : _ ≤ rk (Y.frame (std n (u i))) + ε)
  let β i := ((ρ i).left _).comp ((spread _ j).comp (G i))
  have iβ i : (β i).act (ball 0) ≤ ball 0 := comp_le (left_le (iρ i)) (comp_le (spread_le ij) (hG i).2.2.1)
  refine ⟨fun i => (r i).comp (β i), b, fun i => ⟨⟨Class.HasMap.comp (P := On _) (or i) (.comp (.left (oρ i)) (.comp (.cotuple fun i =>
    on_wide (On.mono (oj i) (compl_le_compl le_sup_left))) (hG i).2.1)), comp_le (ir i) (iβ i)⟩, hb i, by linarith [rank i], ?_⟩, fun a => ?_⟩
  · rw [← act_one_ball', ← er, act_comp, Lin.Map.comp_assoc, act_comp]; exact (dep_act_le (ir i) (column_le ..) le_rfl).trans (onto i)
  obtain ⟨W, kW, rW, null⟩ := Serves.exists_relations (α := α (t a) ⊕ α (s a)) (w := σ.width (u (t a))) (serves (.inr a)) θ₀ ij (copair_le (iρ _) (comp_le (if' a) (iρ _)))
    (close (near' a)) (G := (Lin.Map.ofMat (.pull (Equiv.prodSumDistrib ..))).comp ((G (t a)).prod (G (s a)))) (Class.HasMap.comp (.ofMat _) (.prod (hG _).1 (hG _).1))
    (comp_le (mat_le _) (by grw [← ball_prod, act_prod, (hG _).2.2.1, (hG _).2.2.1, ball_prod])) (Lin.Map.image_le_iff.2 fun x _ => by
      have k i x := mem_pow.1 ((hG i).2.2.2 (Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩)); simp [k])
  rw [div_width] at rW
  rw [show Lin.Map.comp _ _ = (β (t a)).copair (((f a).left _).comp (β (s a))) by ext; simp [β, spread, PairedFactors.wide]] at null
  refine ⟨W, kW, by nlinarith only [rW, one, ε₀], ?_⟩
  have x := near_summand θ₀ (iβ (s a)) (column_le ..) (ir (s a)) (by rw [er, column_one])
  have y : dep θ _ ((β (s a)).act (ball 0)) ≤ _ := (onto (s a)).trans' (dep_mono le_rfl ((act_comp ..).trans_le (act_mono _ (hb _).2.2)))
  have z : rk (β (s a)).range ≤ _ := le_trans (by grw [Lin.Map.range, Lin.Map.image_comp, Lin.Map.image_comp, Lin.Map.rk_image_le, Lin.Map.rk_image_le]) (rank (s a)).1
  rw [← er]
  linear_combination dep_square (θ := θ) (iβ (t a)) (iβ (s a)) (column_le (u (t a)) E) (column_le ..) (ir (t a)) (ir (s a)) (left_le (if' a)) (iF a) (lat_le_ball W) + null + x + y +
    θ * z + comm a + long (s a)

end SteinbergForms.Canonical.PairedFactors
