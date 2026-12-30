import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.InnerMatrices

noncomputable section
namespace FormsAsCovers.Summit.Prime.Ends
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Model Model.Over FormsAsCovers.Tuples
open Grand.Limit (Divisors)
open Yoneda hiding stack blocks
open Products (GradedSubmodules)
open Inner.Folding (fresh)

variable {F Ω P ρ α γ : Type} [OpField F] [OpField Ω] [Divisors P] [Fintype ρ] [DecidableEq ρ] [Fintype α] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H}
  (V : Wide Y H) (K : ∀ a, Submodule Y.flat.Cᵐᵒᵖ (V.obj a)) (a b : ρ → Deg H)

def odds (x : Matrix ρ ρ Y.flat.Fn) := nearSectionBlockMap V (fun _ => .id) a b fun j i => od (x j i)

variable {V}

def solved (x : α → α → Matrix ρ ρ Y.flat.Fn) (o : α) : Submodule Y.flat.Cᵐᵒᵖ (∀ i, V.obj (a i)) :=
  (⨅ j, (Submodule.pi .univ (K <| b ·)).comap (∑ i, odds V a b (x j i) ∘ₗ .proj (φ := fun _ : α => ∀ i, V.obj (a i)) i)).map (.proj o)

def excess (Z : Submodule Y.flat.Cᵐᵒᵖ (∀ i, V.obj (a i))) : ℝ := (Rk Z (.pi .univ (K <| a ·))).toReal

theorem mem_solved {x : α → α → _} {o y} : y ∈ solved K a b x o ↔ ∃ v : α → ∀ i, V.obj (a i), (∀ j r, ∑ i, ∑ s, nearSectionMul V _ (b r) (od (x j i r s)) (v i s) ∈ K (b r)) ∧ v o = y := by
  simp [solved, odds, nearSectionBlockMap_apply]

open scoped Classical in
theorem excess_span {Q : ∀ a, Module.End Y.flat.Cᵐᵒᵖ (V.obj a)} (x : α → α → _) (o : α) (t : γ → Matrix ρ ρ Y.flat.Fn) :
    excess (Q · |>.ker) a (⨆ g, (solved (Q · |>.ker) a b x o).map (odds V a a (t g))) =
      mass (solutionSpan V Q (fun p : α × ρ => a p.2) (fun p : α × ρ => b p.2) a (fun j i => od (x j.1 i.1 j.2 i.2)) fun g j i => od (if i.1 = o then t g j i.2 else 0)) := by
  rw [excess, show Submodule.pi _ _ = (LinearMap.piMap (Q <| a ·)).ker by ext; simp [funext_iff], ← Rk.map_bot, Submodule.map_iSup]
  refine congrArg mass (iSup_congr fun g => ?_)
  have val (v) : nearSectionBlockMap V Q (fun p : α × ρ => a p.2) a (fun j i => od (if i.1 = o then t g j i.2 else 0)) v = LinearMap.piMap (Q <| a ·) (odds V a a (t g) fun i => v (o, i)) := funext fun j => by
    rw [nearSectionBlockMap_apply, Fintype.sum_prod_type, Fintype.sum_eq_single o fun _ n => by simp [n]]; simp [odds, nearSectionBlockMap_apply]
  have ker (v) : v ∈ (nearSectionBlockMap V Q (fun p : α × ρ => a p.2) (fun p : α × ρ => b p.2) fun j i => od (x j.1 i.1 j.2 i.2)).ker ↔
      ∀ j r, ∑ i, ∑ s, nearSectionMul V _ (b r) (od (x j i r s)) (v (i, s)) ∈ (Q (b r)).ker := by simp only [LinearMap.mem_ker, funext_iff, Prod.forall, nearSectionBlockMap_apply, Fintype.sum_prod_type, Pi.zero_apply]
  refine le_antisymm ?_ (by rintro _ ⟨v, m, rfl⟩; exact ⟨_, ⟨_, (mem_solved ..).2 ⟨fun i s => v (i, s), (ker v).1 m, rfl⟩, rfl⟩, (val v).symm⟩)
  rintro _ ⟨_, ⟨_, m, rfl⟩, rfl⟩
  obtain ⟨v, k, rfl⟩ := (mem_solved ..).1 m
  exact ⟨fun p => v p.1 p.2, (ker _).2 k, val _⟩

section
variable {h : Deg H} (c : Limit.IsConvex h.1) (pos : ∀ {U : P → ℝ}, Limit.IsConvex U → ∃ p, 0 < U p + h.1 p) (l : ρ → ℕ)
include c pos

omit c in
theorem seq_eq_zero {i j : ℕ} (lt : i < j) {s : ℕ × ℕ × ℕ → Y.Ring} (m : ∀ q, s q ∈ Y.all.sec ↑(i • h - j • h)) : Y.seq s = 0 := by
  obtain ⟨k, z, rfl⟩ := exists_pos_add_of_lt lt
  refine (congrArg mk₃ (funext fun q => norm_eq_zero.1 ?_)).trans mk₃.map_zero
  obtain e | ⟨U, u, le, -⟩ := steady_mem (m q)
  · exact (tendsto_nhds_unique tendsto_const_nhds (tendsto_mk₃ fun _ => Y.fn (s q))).trans (norm_eq_zero.2 e)
  obtain ⟨p, lt⟩ := pos (U := (k : ℝ)⁻¹ • U) (Divisors.smul_mem (by positivity) u)
  specialize le p
  simp [add_smul] at le lt
  field_simp at lt; linarith

omit [Fintype ρ] [DecidableEq ρ] in
theorem isChain : IsChain Y (l · • h) := ⟨fun i j s m => (lt_or_ge (l i) (l j)).elim (seq_eq_zero pos · m ▸ zero_mem _) fun le =>
  Free.seq_mem m (by rw [sub_eq_add_neg, ← sub_nsmul _ le]; exact nsmul_mem (S := (convex P).Convex) c _)⟩

end

theorem seq_null {h u : Deg H} (c : Limit.IsConvex h.1) (pos : ∀ {U : P → ℝ}, Limit.IsConvex U → ∃ p, u.1 p < U p + h.1 p) {i j : ℕ} (lt : i < j) {s : ℕ × ℕ × ℕ → Y.Ring}
    (m : ∀ q, s q ∈ Y.all.sec ↑(i • h + u - j • h)) : Y.seq s = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt lt
  refine (congrArg mk₃ (funext fun q => norm_eq_zero.1 ?_)).trans mk₃.map_zero
  obtain e | ⟨U, u, le, -⟩ := steady_mem (m q)
  · exact (tendsto_nhds_unique tendsto_const_nhds (tendsto_mk₃ fun _ => Y.fn (s q))).trans (norm_eq_zero.2 e)
  obtain ⟨p, lt⟩ := pos (u.add (Divisors.smul_mem k.cast_nonneg c))
  specialize le p
  simp [add_smul] at le lt; linarith

variable [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {B : Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {o : Deg H} {deg : ρ → Deg H} {u : ℝ × ℝ}

open scoped Classical in
omit [Serves Y.C F] in
theorem mass_span (L : Flat fun _ => M) (v w) (x : α → α → Matrix ρ ρ Y.flat.Fn) (o : α) (t : γ → Matrix ρ ρ Y.flat.Fn) :
    mass (⨆ g, (solve (fun i j => T.on L a v w (x i j)) o).map (T.on L a v v (t g))) = mass (solutionSpan L.wide (fun _ => .id) (fun p : α × ρ => a p.2 + T.deg v)
      (fun p : α × ρ => a p.2 + T.deg w) (a · + T.deg v) (fun j i => x j.1 i.1 j.2 i.2) fun g j i => if i.1 = o then t g j i.2 else 0) := by
  have val {β : Type} (b : β → Deg H) (x) (y : α → T.Rows L a v) (j) : nearSectionBlockMap L.wide (fun _ => .id) (fun p : α × ρ => a p.2 + T.deg v) b x (fun p => y p.1 p.2) j =
      (∑ i, ∑ s, Free.act L _ (b j) (x j (i, s)) (y i s) : L.mod.obj (b j)) := (nearSectionBlockMap_apply L.wide _ _ b x _ j).trans (Fintype.sum_prod_type _)
  refine congrArg mass (iSup_congr fun g => ?_)
  have out (y : α → T.Rows L a v) (j) : ∑ i, ∑ s, Free.act L _ (a j + T.deg v) (if i = o then t g j s else 0) (y i s) = T.on L a v v (t g) (y o) j := by
    rw [T.on_apply, Fintype.sum_eq_single o fun i n => Finset.sum_eq_zero fun s _ => by
      simpa only [n, ite_false, Finset.univ_eq_empty, Finset.sum_empty] using act_sum L (α := Empty) (b := a j + T.deg v) (s := 0) nofun (y i s)]
    simp only [ite_true]
  have ker (y : α → T.Rows L a v) (j r) : (∑ i, T.on L a v w (x j i) (y i)) r = ∑ i, ∑ s, Free.act L _ (a r + T.deg w) (x j i r s) (y i s) := by simp only [Finset.sum_apply, T.on_apply]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, m, rfl⟩
    obtain ⟨y, k, rfl⟩ := mem_solve.1 m
    exact ⟨fun p => y p.1 p.2, funext fun j => (val _ _ y j).trans ((ker y j.1 j.2).symm.trans (congrFun (k j.1) j.2)), funext fun j => (val _ _ y j).trans (out y j)⟩
  rintro _ ⟨y, m, rfl⟩
  exact ⟨_, mem_solve.2 ⟨fun i s => y (i, s), fun j => funext fun r => (ker _ j r).trans
    ((val (fun p : α × ρ => a p.2 + T.deg w) (fun j i => x j.1 i.1 j.2 i.2) (fun i s => y (i, s)) (j, r)).symm.trans (congrFun m (j, r))), rfl⟩,
    funext fun j => ((val (a · + T.deg v) (fun j i => if i.1 = o then t g j i.2 else 0) (fun i s => y (i, s)) j).trans (out (fun i s => y (i, s)) j)).symm⟩

omit [Serves Y.C F] in
theorem odds_spread_mul [IsChain Y deg] (a : ρ → Deg H) (h : ∀ i j, a i - a j = deg i - deg j) (s t : Prime.blocks Y deg) : odds V a a (T.spread (s * t)) =
    odds V a a (T.spread s) ∘ₗ odds V a a (T.spread t) := LinearMap.ext fun x => funext fun i => by
  have m (s : Prime.blocks Y deg) (i j) : od (T.spread s i j) ∈ Y.wideSec ↑(a i - (a j)) :=
    auxMap_mem (wideSec_mono (le_of_eq (congrArg _ (by simp [h]))) (Sites.spread_near (T := T) (o := 0) s i j))
  have e (s : Prime.blocks Y deg) : T.spread s = ((moveHom T.free).comp Y.seq).mapMatrix s.1 := Matrix.ext fun _ _ => map_move _ Y.seq seq_smul _
  simp only [odds, LinearMap.comp_apply, nearSectionBlockMap_apply, LinearMap.id_apply, map_sum, wideMul_wideMul_apply V (m _ _ _) (m _ _ _)]
  rw [Finset.sum_comm, e, Subring.coe_mul, map_mul, ← e, ← e]
  refine Finset.sum_congr rfl fun k _ => ?_
  let f : Y.wideSec ↑(a i - (a k)) →+ _ := .mk' (fun s => nearSectionMul V _ (a i) s.1 (x k)) fun s t => by
    beta_reduce; rw [nearSectionMul, AddSubgroup.coe_add, Y.wide.of_add s.2 t.2, map_add]; rfl
  simp only [Matrix.mul_apply, map_sum, map_mul]
  simpa only [f, AddMonoidHom.mk'_apply, AddSubgroup.val_finsetSum] using map_sum f (fun j => ⟨_, Y.wide.mul_mem_sub (m t j k) (m s i j)⟩) .univ

variable {K} {R : GradedSubmodules M} [∀ a, IsLat Y.flat.C (V.obj a)] (σ : Scaled (Y := Y) (GradedSubmodules.quot R) N o deg) {J : Lim M V} (big : X.IsBig H) (taut : IsTaut M) (fills : ∀ a, J.Fills (R.1 a) (K a))
include big taut fills

theorem scaled_span {x : α → α → Matrix ρ ρ Y.flat.Fn} {t : γ → Matrix ρ ρ Y.flat.Fn} (m : ∀ i j, x i j ∈ T.near a u) (k : ∀ g, t g ∈ T.near a 0) (i : α) (v) :
    mass (⨆ g, (solve (fun i j => T.on σ.L a v (v + u) (x i j)) i).map (T.on σ.L a v v (t g))) =
      σ.w * excess K (a · + T.deg v) (⨆ g, (solved K (a · + T.deg v) (a · + T.deg (v + u)) x i).map (odds V _ (a · + T.deg v) (t g))) := by
  have := taut.space
  have := σ.taut.space
  choose p Q sends e f using (fills · |>.exists_ker)
  obtain rfl := funext f
  rw [mass_span, excess_span]
  refine solutionSpan_eq od σ.pos (fun m => (len_odd m).symm.trans (Lim.len_eq (B := plainLim σ.L big σ.taut) (r := fun _ => .id) big sends (fun _ _ => rfl) taut.thick σ.taut.thick
    (fun a s => by rw [← len_quot e]; exact σ.multiple a _ _) (auxMap_mem <| m · ·))) (fun j i => NearSectionPair.near_wide (by simpa using m j.1 i.1) ..) fun g j i => ?_
  beta_reduce; split; exacts [NearSectionPair.near_wide (by simpa using k g) .., zero_mem _]

variable [IsChain Y deg] {φ : F →ₒ Ω} (W : Standard S φ T.reserved)

omit big taut fills [IsChain Y deg] in
theorem triangular {κ : Type} [LinearOrder κ] {l : ρ → κ} (h : ∀ i j, l j < l i → ∀ s, (∀ q, s q ∈ Y.all.sec ↑(deg i + T.deg 1 - deg j)) → Y.seq s = 0)
    {x} (m : x ∈ Sites.pairs W σ.G) : x.2.BlockTriangular l :=
  Subring.closure_induction (p := fun x _ => x.2.BlockTriangular l) (by
    rintro _ ⟨_, ⟨D, rfl⟩, e, rfl⟩ i j lt
    exact mul_eq_zero_of_left (h i j lt _ (add_sub_add_right_eq_sub (deg i + T.deg 1) _ o ▸ ((e.eq i j).1.isFree T o).mem)) _)
    Matrix.blockTriangular_zero Matrix.blockTriangular_one (fun _ _ _ _ => .add) (fun _ _ => .neg) (fun _ _ _ _ => .mul) m

variable (K) in
def Shows (Z : ∀ v, Submodule Y.flat.Cᵐᵒᵖ (∀ i, V.obj (deg i + o + T.deg v))) (X : A.L.Sub Unit) : Prop := ∀ t : Prime.blocks Y deg,
  Grows (fun v => σ.w * excess K (deg · + o + T.deg v) ((Z v).map (odds V _ (deg · + o + T.deg v) (T.spread t)))) (rk (img (σ.G.fold t) X))

theorem exists_system [Fact (Sites.Injects σ.R)] (clears : T.Clears) {U : Set Site} (count : U.Countable) {X Z : A.L.Sub Unit} (sub : ∀ s ∈ fresh Y deg U, Keeps (σ.G.fold s) X) {D c ζ}
    (h : FormsAsCovers.Labels.Built (Sites.level W σ.G D) c Z) (l : dist X Z ≤ ζ) {u} (above : (D, D) ≤ u) :
    ∃ x : Fin (4 * size 1 c + 12 + 1) → Fin (4 * size 1 c + 12 + 1) → _, (∀ i j, x i j ∈ Sites.pairs W σ.G ∧ (x i j).2 ∈ T.near (deg · + o) (whole (D, D))) ∧
      letI sol v := solved K (deg · + o + T.deg v) (deg · + o + T.deg (v + whole u)) (x · · |>.2) 0
      (∃ Z, dist X Z ≤ 2 * ζ ∧ Shows K σ sol Z) ∧ ∃ U₀ : Set Site, U₀.Countable ∧ ∀ U ⊇ U₀, U.Countable →
        ∃ X', dist X X' ≤ 4 * ζ ∧ On (B.rows ∪ N.site '' U) X' ∧ (∀ s, Lies (N.site '' U)ᶜ (σ.G.fold s) → Keeps (σ.G.fold s) X') ∧
          Shows K σ (fun v => ⨆ s : fresh Y deg U, (sol v).map (odds V _ (deg · + o + T.deg v) (T.spread s.1))) X' ∧
          solve (fun i j => left (x i j).1) 0 ≤ inside X' ∧
          ∀ t, mass (⨆ s : fresh Y deg U, (solve (fun i j => left (x i j).1) 0).map (left (σ.G.fold (t * s.1)))) = rk (img (σ.G.fold t) X') := by
  obtain ⟨x, Z, mem, eq, near, U₀, few, all⟩ := Sites.exists_span clears σ.spans count sub h l above
  have low (i j) := NearSectionPair.near_mono (whole_mono above) (mem i j).2
  refine ⟨x, mem, ⟨Z, near, fun t => ?_⟩, U₀, few, fun U le count => (all U le count).imp fun X' ⟨first, z, a, b, k⟩ => ⟨z, a, b, fun t => ?_,
    eq.trans_le fun _ m => le_trans m first, fun t => tendsto_nhds_unique ((Sites.reflects W σ.G clears σ.spans).grows_span (Z := x) (u := u)
      (t := fun s : fresh Y deg U => (σ.G.fold (t * s.1), T.spread (t * s.1))) (Sites.pairs W σ.G).zero_mem (fun i j => ⟨(mem i j).1, low i j⟩) 0 σ.spans
      fun s => ⟨Sites.fold_mem W σ.G (t * s.1), Sites.spread_near _⟩) (k t)⟩⟩
  · have k := (Sites.reflects W σ.G clears σ.spans).grows_span (Z := x) (u := u) (t := fun _ : Unit => (σ.G.fold t, T.spread t)) (Sites.pairs W σ.G).zero_mem
      (fun i j => ⟨(mem i j).1, low i j⟩) 0 σ.spans fun _ => ⟨Sites.fold_mem W σ.G t, Sites.spread_near _⟩
    simp only [scaled_span _ σ big taut fills low fun _ : Unit => Sites.spread_near t] at k
    simp only [iSup_const, eq] at k
    rwa [← inside_img, mass, Rk_inside, ENNReal.toReal_ofReal (rk_nonneg _)] at k
  specialize k t
  simp only [scaled_span _ σ big taut fills low fun s : fresh Y deg U => Sites.spread_near (t * s.1), fun v => odds_spread_mul (V := V) (T := T) (deg := deg) (deg · + o + T.deg v) (by simp),
    Submodule.map_comp, ← Submodule.map_iSup] at k
  exact k

end FormsAsCovers.Summit.Prime.Ends
