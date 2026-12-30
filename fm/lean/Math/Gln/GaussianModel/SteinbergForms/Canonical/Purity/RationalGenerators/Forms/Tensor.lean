import Gln.GaussianModel.SteinbergForms.Canonical.Purity.RationalGenerators.Forms.Flat

namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology Filling Generators
open Cover.Lengths (Reads value)
open Cover.Rational (gens_trans gens_twist_sub)
open SteinbergRankThree (Bop)

variable {n N m : ℕ} [n.AtLeastTwo] {w x z : Fin 2 → ℝ} {θ Θ D d δ e ε ξ : ℝ} {ι a b c : Type} [Fintype a] [Fintype b] [Fintype c] {U R : Set Site}

namespace Generators
variable {K : Lin} [Tensor K] [ValuedField K]

theorem len_right_product {S J : K.Mod a} {X : K.Sub b} (i : S ≤ ball 0) (j : ball θ ≤ J) (x : On U X) (o : Lies Uᶜ S) :
    len (S.right c ⊡ lat X) ((J.right c).left b) = Nat.card c * len (S ⊡ lat X) (J.left b) := by
  have w := within_left (product_le_ball i (lat_le_ball X)) j
  rw [← len_right _ _ w, ← len_reindex (Equiv.prodAssoc c a b).symm _ _ (w.imp fun _ k => by rw [Lax.map_right]; exact right_mono k), product_lat, product_lat]
  congr 1 <;> ext <;> simp [tens, forall_and, forall_comm (α := b)]

theorem exists_cons (τ : K.Map Unit a) (g : K.Map (Fin m) a) : ∃ G : K.Map (Fin (m + 1)) a, (∀ P : Class K, P τ.graph → P g.graph → P G.graph) ∧ G.comp (.ofMat (axis 0)) = τ ∧
    G.act (ball 0) = τ.act (ball 0) ⊔ g.act (ball 0) := by
  set G := τ.comp (.ofMat (.pull fun _ => 0)) + g.comp (.ofMat (.pull Fin.succ))
  have e : G.comp (.ofMat (axis 0)) = τ := by ext1; simp [G, axis]
  have k (j : Fin m) : G.comp (.ofMat (axis j.succ)) = g.comp (.ofMat (axis j)) := by ext1; simp [G, axis, j.succ_ne_zero.symm]
  refine ⟨G, fun _ a b => Class.HasMap.add (.comp a (.ofMat _)) (.comp b (.ofMat _)), e, eq_of_forall_ge_iff fun _ => ?_⟩
  simp only [act_eq_sup G, act_eq_sup g, Finset.sup_le_iff, sup_le_iff, Finset.mem_univ, true_imp_iff, Fin.forall_fin_succ, e, k]

end Generators

namespace Chart
variable {C : Chart n}

theorem Basis.push {B : _ → C.K.Sub a} {Z : _ → C.K.Sub b} {τ q σ} (h : C.Basis D δ w B τ q) (r : C.Reads Z) (i : σ.act (ball 0) ≤ ball 0) (o : On C.sitesᶜ σ.graph)
    (le : ∀ y, B y ≤ Lin.Map.preimage σ (Z y)) (pe : 0 ≤ e) (rank : 1 - (δ + e) ≤ C.mean fun y => exc ⊤ (Z y))
    (gen : (C.mean fun y => ValuedField.gens (ball e) (σ.act (ball 0) ⊔ sub (Z y))) ≤ e) : C.Basis D (δ + e) w Z (σ.comp τ) q := by
  let := C.datum
  obtain ⟨f, φ, vf, low, mult⟩ := h.mult
  refine ⟨r, h.integral, fun θ l => (h.unit θ l).trans' (by nlinarith), rank, le_trans ?_ (add_le_add h.gens gen), _, _, (Valued.const i o).comp vf,
    fun u l => (Lowers.const i o).comp (low u ((C.weight_mono fun _ => by linarith).trans l)) (Reads.mono h.reads (reads_preimage r σ o) le),
    ((C.mean.mono fun y => ?_).trans mult).trans (by linarith)⟩
  · rw [← Weight.map_add]; refine C.mean.mono fun y => ?_
    grw [gens_trans _ (σ.act (ball (D + δ))) _ _ (sup_within_iff.2 ⟨by within, torsion (act_ball_le i _) le_rfl⟩),
      Cover.Rational.gens_act_le σ _ (Z := τ.act (ball 0) ⊔ sub (B y)) (by grw [act_sup, act_comp, act_sub, Lin.Map.image_le_iff.2 (le y)]), act_ball, ← add_assoc, ← twist_ball,
      gens_twist_sub, add_comm]
  rw [show σ.comp τ - (σ.comp (f y)).comp (Bop.val (q y)) = σ.comp (τ - (f y).comp (Bop.val (q y))) by ext1; simp, excess_range₂, excess_range₂, Lin.Map.preimage_comp]
  exact excess_mono₃ le_rfl (Lin.Map.preimage_mono _ (le y))

theorem le_span {A : _ → C.K.Sub a} {S} {g : C.K.Map b (c × a)} (r : C.Reads A) (i : g.act (ball 0) ≤ ball 0) (iS : S ≤ ball 0) (og : On C.sitesᶜ g.graph) (oS : Lies C.sitesᶜ S)
    (lo : Lin.Sub.right c S ≤ g.act (ball 0)) (hi : g.act (ball 0) ≤ ball D ⊔ Lin.Sub.right c S) (pd : 0 ≤ d) (l : x ≤ z) : letI := C.datum
    Nat.card c * len (S ⊡ lat (germs C.Y (C.weight x) (C.weight z))) ((ball (D + d + θ) ⊔ twist θ S ⊔ sub (value C.Y A)).left _) ≤
      C.span θ x z (fun y => g.preimage ((A y).right c)) (ball 0) + d * (Nat.card b * C.vol x) := by
  let := C.datum
  replace og : On C.Y.sitesᶜ g.graph := og
  have o := on_germs C.Y (C.weight x) (C.weight z)
  have j : ball (D + d + θ) ≤ ball (D + d + θ) ⊔ twist θ S ⊔ sub (value C.Y A) := by order
  have w := within_left (product_le_ball i (lat_le_ball (germs C.Y (C.weight x) (C.weight z)))) ((ball_right _).ge.trans (right_mono j))
  grw [← Generators.len_right_product iS j o oS, len_mono_left (by rw [product_lat, product_lat]; unfold tens; gcongr) _ w]
  rw [← act_product (U := C.Y.sites) g _ _ (by sites)] at w ⊢
  rw [len_image _ _ _ w, preact_left, span, (reads_preimage (reads_right r c) g).value_eq, ball_product, twist_zero]
  refine (len_le_deeper pd ?_ (within_left (θ := θ) (by grw [lat_le_ball, ball_right]) (le_sup_left (b := sub (g.preimage ((value C.Y A).right c)))))).trans_eq
    (by simp [rk_germs _ (C.weight_mono l), vol_eq])
  rw [Lax.map_left, Hom.map_sup, twist_sub, ← preact_sub]
  refine left_mono (sup_le (act_le_iff.1 ?_) (preact_mono _ (by rw [Lax.map_right]; exact right_mono le_sup_right)))
  grw [twist_ball, act_ball, hi, ← le_sup_left (b := sub (value C.Y A)), Hom.map_sup, right_sup, ball_right, twist_ball, Lax.map_right]
  exact sup_le_sup (ball_le_ball (by linarith)) (right_mono (twist_le_twist (by linarith) le_rfl))

end Chart

variable [Finite ι] {C : ι → Chart n} {Q : Common C} {X : Twigs Q}

omit [n.AtLeastTwo] [Finite ι] in
theorem Generators.away {g : Q.F.Map a b} (o : On U g.graph) (d : Disjoint (allSites C) U) (p) : On (C p).sitesᶜ ((Q.emb p).onMap g).graph :=
  on_onMap _ (On.mono o (d.mono_left (subset_allSites p)).subset_compl_left)

omit [Finite ι] in
theorem Twigs.Based.exists_tensor [Nonempty ι] {B : Family C (Fin N)} {τ q} (h : X.Based U D δ w B τ q) (S : Stem Q Θ e) (cR : R.Countable) (sR : allSites C ⊆ R) (dU : Disjoint R U)
    (dS : Disjoint (R ∪ U) S.U) (m₁ : m * S.μ ≤ 1) (m₂ : 1 ≤ (m + 1) * S.μ) (l : δ ≤ ξ) (thin : (2 * N + 1) * S.μ ≤ ξ) : ∃ (V : _) (σ : Q.F.Map Unit _), V.Countable ∧ Disjoint R V ∧
      Q.k σ.graph ∧ On V σ.graph ∧ σ.act (ball 0) ≤ ball D ∧ ∀ p, ∀ γ ≥ 2 * ξ, (C p).Basis D γ w (fun y => (B p y ⊔ (S.A p y).pow _).right (Fin m)) ((Q.emb p).onMap σ) (q p) := by
  have bal := S.balanced (Classical.arbitrary ι); have pμ := bal.pos.1; have oA p := (S.balanced p).on; have oB p y := (h.on p y).1
  have μξ : S.μ ≤ ξ := by nlinarith [mul_nonneg N.cast_nonneg pμ.le]
  obtain ⟨V, σ, cV, dV, kσ, oσ, iσ, gen⟩ := (S.mem.pow (Fin m)).exists_column bal.countable (cR.union h.countable) dS (by sites) pμ (fun p => (C p).mean.le_const fun y => by
    rw [← pow_top, excess_pow, (S.balanced p).exc_eq, Nat.card_fin]; exact abs_le.2 ⟨by linarith, by linarith⟩) 0
  refine ⟨V ∪ U, (cols _ σ).comp τ, cV.union h.countable, by sites, Class.HasMap.comp (.comp (.left kσ) (.ofMat _)) h.rational,
    Class.HasMap.comp (.comp (.left (On.inl oσ)) (.ofMat _)) (On.inr h.on_τ), by grw [act_comp, h.le, act_ball_le (cols_le iσ)], fun p γ k => ?_⟩
  let := (C p).datum
  have b := h.basis p (γ - ξ) (by linarith); have o := on_onMap (Q.emb p) oσ; have off := away oσ (by sites) p
  rw [← sub_add_cancel γ ξ, show (Q.emb p).onMap ((cols (Fin N) σ).comp τ) = (cols _ ((Q.emb p).onMap σ)).comp ((Q.emb p).onMap τ) by simp [cols]]
  replace gen := gen p; replace iσ := onMap_integral (Q.scales p) iσ
  generalize (Q.emb p).onMap σ = σ at o off gen iσ
  refine b.push (PairedFactors.Fam.of (U := .univ) (reads_right (Reads.sup b.reads (Reads.pow (S.reads p))) _) (by sites)).reads (cols_le iσ) (Class.HasMap.comp (.left off) (.ofMat _))
    (fun y x m => Lin.Map.mem_preimage.2 (right_mono le_sup_left (left_mem σ (oB p y) (by sites) (by simpa)))) (by linarith) ?_ ?_
  · have e y : exc ⊤ ((B p y ⊔ (S.A p y).pow _).right (Fin m)) = m * S.μ * exc ⊤ (B p y) := by
      rw [← right_top, excess_right₃, PairedFactors.excess_pad, (S.balanced p).exc_eq, Nat.card_fin, mul_assoc]
    simp only [e]; grw [Weight.const_mul, ← b.rank]; nlinarith
  refine ((C p).mean.mono (g := fun y => N * gens (ball (0 + S.μ)) (σ.act (ball 0) ⊔ sub ((S.A p y).pow _))) fun y => ?_).trans (by grw [Weight.const_mul, gen]; linarith)
  have e := gens_left (κ := Fin N) (ball (0 + S.μ)) (σ.act (ball 0) ⊔ sub ((S.A p y).pow _))
  rw [Nat.card_fin, ball_left] at e; rw [← e]
  refine gens_mono (ball_le_ball (by linarith)) ?_
  rw [left_sup, ← act_left, cols, act_comp, ← Lax.map_left, ball_left]
  refine sup_le_sup (act_mono _ fun x k => (mem_act _).2 ⟨_, ball_le_comap (.pull ((), ·)) 0 k, by simp⟩) (sub.mono ((right_mono le_sup_right).trans' fun x k => ?_))
  simp at k ⊢; exact fun _ _ => k ..

theorem Stem.Fills.exists_off {S : Stem Q Θ e} {B : Family C a} {k l M} (h : S.Fills B D θ ξ k ε w l M) (r : ∀ p, (C p).Reads (B p)) (o : ∀ p y, On U (B p y)) (cU : U.Countable)
    (cS : S.U.Countable) (cR : R.Countable) (d : Disjoint R (U ∪ S.U)) : ∃ M, S.Fills B D θ ξ k ε w l M ∧ Lies Rᶜ M := by
  obtain ⟨W, sW, cW, oM⟩ := Lies.exists_countable h.lies
  obtain ⟨g, fix, off⟩ := exists_perm_disjoint ((countable_allSites (C := C)).union (cU.union cS)) cW (cR.mono (Set.sdiff_subset (t := allSites C)))
    (Set.disjoint_sdiff_left.union_right (d.mono_left Set.sdiff_subset))
  have s : g '' W ⊆ (allSites C)ᶜ := Set.image_subset_iff.2 fun x m k => sW m (g.injective (fix _ (.inl k)) ▸ k)
  have oZ p y : On (U ∪ S.U) (B p y ⊔ (S.A p y).pow a) := by have := (S.balanced p).on; sites
  have e p : Q.mod p (move g M) = move g (Q.mod p M) := by simp
  refine ⟨move g M, ⟨h.rational.move g, by simpa using (move g).mono h.le, Lies.mono (Lies.image oM g) s, by simpa using h.rk_le,
    fun p => (h.inside p).trans_eq' (congrArg _ (funext fun y => ?_)), fun p => (h.spans p).trans_eq ?_⟩,
    Lies.mono (Lies.image oM g) fun x m k => Set.disjoint_left.1 off ⟨k, s m⟩ m⟩
  · rw [← gens_move g, e, Hom.map_sup, move_sub, move_ball, On.fixed (On.inr (oZ p y)) fix]
  let := (C p).datum
  have k := Reads.sup (r p) (Reads.pow (S.reads p))
  have x := On.fixed (On.mono (k.on (cU.union cS) (oZ p)) (Set.union_subset_union_left _ (subset_allSites p))) fix
  rw [k.value_eq, ← len_move g, e]; generalize value (C p).Y (B p) ⊔ _ = Z at x
  simp [-len_move, product_lat, tens, x, On.fixed (On.inl (On.mono (on_germs (C p).Y ..) (subset_allSites p))) fix]

omit [n.AtLeastTwo] [Finite ι] in
theorem Generators.mem_preimage {Z : Family C b} {g : Q.F.Map a b} (h : Q.Mem Z) (k : Q.k g.graph) : Q.Mem fun p y => ((Q.emb p).onMap g).preimage (Z p y) := by
  simpa [Lin.Map.preimage, relPreimage] using Q.map .fst (Q.inf (Q.comap .snd h) (Q.const g.graph))

omit [Finite ι] in
theorem Common.Mem.exists_coordinates {Z : Family C b} {g : Q.F.Map (Fin m) b} {τ : Q.F.Map Unit b} (h : Q.Mem Z) (kg : Q.k g.graph) (kτ : Q.k τ.graph) (cU : U.Countable)
    (cR : R.Countable) (d : Disjoint R U) (og : On U g.graph) (oτ : On U τ.graph) (oZ : ∀ p y, On U (Z p y))
    (inj : ∀ p, ((C p).mean fun y => rk (((Q.emb p).onMap τ).preimage (Z p y))) ≤ 2 * e)
    (gen : ∀ p, ((C p).mean fun y => gens (((Q.emb p).onMap g).act (ball 0)) (((Q.emb p).onMap τ).act (ball 0) ⊔ sub (Z p y))) ≤ e) : ∃ (V : _) (t : Fin m → Tuple C),
      V.Countable ∧ Disjoint R V ∧ (∀ i p y, (t i p y).On V) ∧ (∀ i, (t i).Above 0) ∧ (∀ i, Q.NearMap (4 * e) fun p y => Bop.val (t i p y)) ∧
      ∀ p, ((C p).mean fun y => exc ((Q.emb p).onMap g - ((Q.emb p).onMap τ).comp (rowAt (t · p) y)).range (Z p y)) ≤ e := by
  obtain ⟨V, dV, cV, solve⟩ := exists_solve_on (a := Fin m) (b := Unit) (c := b) cU cR d
  choose f of int k using fun p y => solve _ _ _ (on_onMap (Q.emb p) og) (on_onMap (Q.emb p) oτ) (oZ p y)
  replace k p := ((C p).mean.mono (k p)).trans (gen p)
  replace int i p y := Finset.sup_le_iff.1 ((act_eq_sup _).ge.trans (int p y)) i (Finset.mem_univ i)
  choose t eq using fun i p y => exists_bop_val_eq_of_act_ball_le (int i p y)
  refine ⟨V, t, cV, dV, fun i p y => by rw [Bop.On, eq]; exact Class.HasMap.comp (of p y) (.ofMat _), fun i p y => by grw [Bop.lattice, eq, int], fun i => ⟨_,
    Generators.mem_preimage (g := (g.comp (.ofMat (axis i))).comp (.ofMat .fst) - τ.comp (.ofMat .snd)) h (Class.HasMap.sub (.comp (.comp kg (.ofMat _)) (.ofMat _)) (.comp kτ (.ofMat _))),
    fun p => ?_⟩, fun p => ?_⟩
  · refine ((C p).mean.mono (g := fun y => 2 * exc ((Q.emb p).onMap g - ((Q.emb p).onMap τ).comp (f p y)).range (Z p y) + rk (((Q.emb p).onMap τ).preimage (Z p y))) fun y => ?_).trans
      (by grw [Weight.map_add, Weight.const_mul, k, inj]; linarith)
    dsimp only
    grw [show (Bop.val (t i p y)).graph = ((Bop.val (t i p y)).comp (.ofMat .fst) - Lin.Map.ofMat .snd).ker by ext; simp [Lin.Map.mem_graph, sub_eq_zero],
      dist_ker _ ((Q.emb p).onMap τ), excess_range_le_of_eq_comp ((Q.emb p).onMap g - ((Q.emb p).onMap τ).comp (f p y)) ((Lin.Map.ofMat (axis i)).comp (.ofMat .fst)) _ (by ext1; simp [eq])]
  let := (C p).datum
  simpa only [show ∀ y, rowAt (t · p) y = f p y from fun y => by rw [← sum_axis (rowAt ..)]; simp only [rowAt_axis, eq, sum_axis]] using k p

end SteinbergForms.Canonical
