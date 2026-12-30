import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FaceValues.RoundBracket

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Inner.Folding.AdaptedToRay
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone
open FormsAsCovers.Summit.Prime.Inner.Folding.Term
open Generic (gap koszul)
local notation "Cvx" => Grand.Limit.IsConvex
variable {P K₁ : Type} [OpField K₁] [Limit.Divisors P] {d N K : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {B : Ground} {A : B.Tame tripleUltrafilter}
  {R : Inner 𝕐 H A} {h : B.SplitsAt tripleUltrafilter} {f : 𝕐.C →ₒ B.E} {Θ : Ray 𝕐 H N} [Algebra ℚ (Op A.L)]
  [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] (S : AdaptedToRay R h f Θ) {c : B.Cell tripleUltrafilter} (O : CellChoice f c) {T : Set Site} {Λ : SheafLayout (B.rows ∪ T) ∅ (R.twist S.cv)}
  {φ : K₁ →+* Op A.L} {M : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} K₁ᵐᵒᵖ)} (base : Strong.Base ((R.twist S.cv).acts h Λ.J) M (A.ι.toRingHom.comp φ)) {X Y : Generic.Part M}

theorem mem_plain {K₀ K : Type} [OpField K₀] [OpField K] {𝓡 : Subring K₀} {ρ : Strong.Rep K 𝓡} (bot : ρ.bot = ⊥) (top : ρ.top = ⊤) {k} (E : Matrix (Fin k) _ _) (w) :
    w ∈ ρ.fixed E ↔ (1 - E).map ρ.ψ *ᵥ w = 0 := by
  rw [ρ.mem_fixed, bot, top]; exact ⟨fun k => funext fun i => k.2 i trivial, fun e => ⟨fun _ _ => trivial, fun i _ => congrFun e i⟩⟩

theorem pull_plain {K₀ K : Type} [OpField K₀] [OpField K] {𝓡 : Subring K₀} {ρ : Strong.Rep K 𝓡} (bot : ρ.bot = ⊥) (top : ρ.top = ⊤) {n k : Deg H → ℕ} {C : Weak.Cone K 𝕐 n}
    {D : Weak.Cone K 𝕐 k} (π : C.Onto D) {a : Deg H} (q : Cvx a.1) {G : Matrix _ _ 𝓡} {I : Matrix _ _ 𝓡} (see : G.map ρ.ψ = π.app a) (last : I * G = G) (b) :
    (π.pull (cond b ⊤ ⊥)).row a = ((ρ.fixed (cond b I 0)).comap (Mx.lin (G.map ρ.ψ))).comap (C.val q) := by
  ext v
  refine .trans ?_ (mem_plain bot top _ (G.map ρ.ψ *ᵥ C.val q v)).symm
  cases b
  · rw [see, π.row_pull q]; change _ ∈ Submodule.map _ ⊥ ↔ _; simp
  obtain ⟨_, -, -, e⟩ := π.exists_maps
  exact iff_of_true ((e ⊤ q).ge trivial) (by simp [Matrix.mulVec_mulVec, ← Matrix.map_mul, Matrix.sub_mul, last])

theorem matches_rows {K : Type} [OpField K] {n : Deg H → ℕ} (D : Weak.Cone K 𝕐 n) {a : Deg H} (q : Cvx a.1) {Y X Y' X' : Generic.Part D.module} {V U V' U' E} (e : E = D.act a a 1)
    (y : Y.row a = .comap (D.val q) V) (x : X.row a = .comap (D.val q) U) (y' : Y'.row a = .comap (D.val q) V') (x' : X'.row a = .comap (D.val q) U')
    (k : letI s := (Mx.img E ⊓ ·); s U ≤ s U' ∧ s V ≤ s V' ∧ Rk (s V) (s U) ≤ Rk (s V) (s U') ∧ Rk (s V') (s U') ≤ Rk (s V) (s U')) : Matches (𝕐 := 𝕐) Y X Y' X' a := by
  simp only [Matches, ← Rk.map_eq (D.val_injective q), ← Submodule.map_le_map_iff_of_injective (D.val_injective q)]
  simpa only [y, x, y', x', Submodule.map_comap_eq, D.range_val q, e] using k

variable {Q' : Inner 𝕐 H A} (π : R.Map Q') (site : Q'.site = R.site) (full : ∀ m {a : Deg H}, Cvx a.1 → Mx.rk (Q'.on c m a a 1) ≤ Mx.rk ((π.app a).map (c.loc m <| A.ι ·)))

def cut (b : Bool) : (S.weak O).Parts := fun m => (π.onto (h := h) S.cv c m (O.φ m) site (full m)).pull (cond b ⊤ ⊥)

set_option maxHeartbeats 800000 in
theorem matches_cut {a : Deg H} (q : Cvx a.1) (m) (all : ∀ v, v ∈ (base.up ((R.twist S.cv).farChart h Λ.J) ⊤).row a)
    (row : ∀ v, v ∈ (base.up ((R.twist S.cv).farChart h Λ.J) X).row a ↔ (π.app (a + S.o)).map A.ι *ᵥ ((R.twist S.cv).farChart h Λ.J).ι q v = 0) :
    Matches (𝕐 := 𝕐) (S.plain O base ⊤ m) (S.plain O base X m) (S.cut O π site full true m) (S.cut O π site full false m) a := by
  have r : Cvx (a + S.o).1 := q.add S.cv; have o := 𝕐.all.one_mem_sub a
  have one (i j) : B.IsLocal (A.ι (Q'.act (a + S.o) (a + S.o) 1 i j)) ∧ Lies B.rows (Q'.act (a + S.o) (a + S.o) 1 i j) :=
    ⟨Q'.isLocal (.one r) i j, ((lies_scalar 1 (.one r)).apply i).apply j⟩
  obtain ⟨⟨G, hπ, fix, see⟩, I, hI, -⟩ := And.intro (S.exists_lift (m := m) O Λ (π.isLocal · · r)) (S.exists_lift (m := m) O Λ one)
  have hP : ((R.twist S.cv).acts h Λ.J a a 1).map h.ring.subtype = (R.act (a + S.o) (a + S.o) 1).map A.ι :=
    ((R.twist S.cv).gives h Λ.J q q o).trans (congrArg (fun s => (R.act _ _ fun _ => s).map A.ι) (moveHom Λ.J).map_one)
  have mul {i j k} {x : Matrix (Fin i) (Fin j) h.ring} {y : Matrix _ (Fin k) _} {t : Matrix _ _ h.ring} {x' y' t'} (p : x.map h.ring.subtype = Matrix.map x' A.ι)
      (q : y.map h.ring.subtype = Matrix.map y' A.ι) (r : t.map h.ring.subtype = Matrix.map t' A.ι) (e : x' * y' = t') : x * y = t :=
    Matrix.map_injective h.ring.subtype_injective (by simp only [r, ← e, Matrix.map_mul, p, q])
  have last := mul hI hπ hπ ((π.comm (.one r)).symm.trans (π.one r))
  have iff {X k} {T : Matrix (Fin k) _ h.ring} (row : ∀ v, v ∈ Generic.Part.row X a ↔ T.map h.ring.subtype *ᵥ ((R.twist S.cv).farChart h Λ.J).ι q v = 0) (v) :
      (((R.twist S.cv).farChart h Λ.J).proj h.matrices X q).map h.ring.subtype *ᵥ v = v ↔ ((R.twist S.cv).acts h Λ.J a a 1).map h.ring.subtype *ᵥ v = v ∧ T.map h.ring.subtype *ᵥ v = 0 := by
    rw [(R.twist S.cv).gives h Λ.J q q o]; exact proj_iff ((R.twist S.cv).gives h Λ.J) h.matrices q row v
  have := sandwich (Λ.rep (m := m) h .bot (isSub_all h c) bot_le (O.φ m)) ((h.loc c m).comp (moved h Λ.first)) (r := 1) zero_le_one (fun T =>
    ⟨Λ.rank_rep (m := m) (a := 1) (c' := c) h .bot (isSub_all h c) bot_le (O.φ m) (by simp) T,
      (h.rk_loc_le c m (T.map (moved h Λ.first))).trans (Weak.Action.rk_map (moveHom Λ.first : UltraPower B.E tripleUltrafilter →+* _) (T.map h.ring.subtype)).le⟩) (Q := I) (E := I) (π := G)
    (X := ((R.twist S.cv).farChart h Λ.J).proj h.matrices (base.up ((R.twist S.cv).farChart h Λ.J) X) q)
    (Y := ((R.twist S.cv).farChart h Λ.J).proj h.matrices (base.up ((R.twist S.cv).farChart h Λ.J) ⊤) q)
    (by rw [hI, Mx.rk_map (φ := A.ι) A.ι.rank_map, RingHom.coe_comp, ← Matrix.map_map, fix, ← Q'.dim_module h c m r, ← Model.reach_one, reach_eq _ r r (𝕐.all.one_mem_sub _)]
        exact (Weak.Action.rk_map ..).trans_le ((full m r).trans_eq (congrArg (Mx.rk <| Matrix.map · (c.loc m)) hπ.symm)))
    ⟨mul hP hP hP ((R.mul (.one r) (.one r)).trans (congrArg _ (mul_one _))), mul hπ hP hπ (π.one r), last⟩
    (have e := mul hI hI hI ((Q'.mul (.one r) (.one r)).trans (congrArg _ (mul_one _))); ⟨e, e, e⟩) ⟨(h.matrices _).choose_spec.1, (h.matrices _).choose_spec.1⟩
    (iff fun v => by rw [hπ]; exact row v) (iff fun v => iff_of_true (all v) (by simp))
  replace see := see.trans (show _ = (π.onto (h := h) S.cv c m (O.φ m) site (full m)).app a from rfl)
  obtain ⟨bot, top, -⟩ := rep_plain (m := m) h Λ.toLayout .bot (isSub_all h c) (O.φ m) (c := c)
  have rows := pull_plain bot top (π.onto (h := h) S.cv c m (O.φ m) site (full m)) q see last
  exact matches_rows (((R.twist S.cv).cone h c m).map (O.φ m)) q (S.gives O Λ .bot (isSub_all h c) bot_le m q q o) (((R.twist S.cv).farChart h Λ.J).row_special _ _ _ q)
    (((R.twist S.cv).farChart h Λ.J).row_special _ _ _ q) (rows true) (rows false) this

set_option maxHeartbeats 800000 in
theorem regular_cut (good : base.IsGood Θ) (shuts : Shuts Θ.pole X) (poles : (S.weak O).Steady (S.cut O π site full false))
    (all : ∀ {a : Deg H}, Cvx a.1 → ∀ v, v ∈ (base.up ((R.twist S.cv).farChart h Λ.J) ⊤).row a)
    (row : ∀ {a : Deg H} (q : Cvx a.1) v, v ∈ (base.up ((R.twist S.cv).farChart h Λ.J) X).row a ↔ (π.app (a + S.o)).map A.ι *ᵥ ((R.twist S.cv).farChart h Λ.J).ι q v = 0)
    {δ : ℝ} (pos : 0 < δ) (flaw : ∀ t ∈ Icc 1 N, koszul Θ.𝔹 (Generic.Part.mod ⊤ X) (t • Θ.𝔹.h) ≤ .ofReal δ) :
    (S.weak O).Steady (S.cut O π site full true) ∧ (S.weak O).KoszulHomologyLE (S.cut O π site full true) (S.cut O π site full false) (2 * δ) ∧
      ∀ {σ}, Robustness.Ranks.IsRank Θ.D.𝒰 K σ → ∀ ρ : (S.weak O).FiniteModuleReading K,
        σ (ρ.mod (S.plain O base ⊤) (S.plain O base X)) = σ (ρ.mod (S.cut O π site full true) (S.cut O π site full false)) := by
  obtain ⟨_, s⟩ := (S.ready.twist S.cv).suit
  have steady {Z} (k : Shuts Θ.pole Z) : (S.weak O).Steady (S.plain O base Z) := fun m =>
    (S.whole O base).steady h.matrices _ ((S.weak O).weak m) (fun y i => let ⟨_, a, b⟩ := (s.units m y i).1; (Poles.isPole Λ.J a b).1) (base.isSteady _ (good.pole m)
      (good.inverts.steady_lift (s.units m · · |>.2) _ k) ((Poles.inverts (Φ := Θ.pole) Λ.J s.pole.1 A.ι.toRingHom).steady_lift (s.units m · · |>.2) ⊤ fun _ _ _ _ => trivial))
  have same (n : ℕ) (m) := S.matches_cut O base π site full (nef Θ n) m (all (nef Θ n)) (row (nef Θ n))
  have whole (m) {a : Deg H} (q : Cvx a.1) : (S.cut O π site full true m).row a = ⊤ :=
    let ⟨_, _, _, e⟩ := (π.onto (h := h) S.cv c m (O.φ m) site (full m)).exists_maps; e ⊤ q
  have top : (S.weak O).Steady (S.cut O π site full true) := fun m y i a (q : Cvx a.1) => by
    obtain ⟨_, x, e⟩ := (s.units m y i).1
    rw [whole m q, whole m (a := a + y.g) (q.add (Poles.isPole Λ.J x e).1.1)]
    simpa [LinearMap.range_eq_top] using (((S.weak O).weak m).unit q y i rfl).2
  have ch := Weak.isConvex_of_ample Θ.ample.1
  refine ⟨top, (eventually_all_finset _).2 fun t i => ?_, fun rank ρ =>
    S.eq_of_matches O rank ρ (steady shuts) (steady fun _ _ _ _ => trivial) poles top (.of_forall fun m n _ => same n m)⟩
  refine ((S.whole O base).eventually_koszul (M := S.weak O) h.matrices ((R.twist S.cv).farChart h Λ.J) ⟨base.isTame (X := ⊤) _ (Acts.Gives.full _), base.isTame (X := X) _ (Acts.Gives.full _)⟩
    ch (mem_Icc.1 i).1 pos.le ((one_mul δ).trans_lt (lt_two_mul_self pos)) (((base.same (Acts.Gives.full _)).2 ch
      (by simpa only [one_nsmul] using! Robustness.Ranks.nef_sub (A := 𝕐.all.rich H) (h := Θ.𝔹.h) ch (mem_Icc.1 i).1)).trans_le (flaw t i))).mono fun m k => ?_
  exact (koszul_matches Θ.𝔹 fun j _ => by rw [← add_smul]; exact ⟨nef Θ (t + j), same (t + j) m⟩).ge.trans k

end FormsAsCovers.Summit.Prime.Inner.Folding.AdaptedToRay
