import Gln.GaussianModel.RankTwo.Multipliers.Balls.ErrorRules
import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.HeightConvergence

namespace RankTwoForms.Balls
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf SubsystemClass

variable {K L : Ground} {u : ℕ → ℕ} {X Y : ℕ → SubsystemClass (Fun L.k)} {f : K.Hom L} {σ : ℝ}

structure Moves (X Y : ℕ → SubsystemClass (Fun L.k)) : Prop where
  left : L.OverSub X
  right : L.OverSub Y
  close : ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, Close ε (X n) (Y n)

theorem overSub_map {M : Ground} (f : L.Hom M) (x : L.OverSub X) : M.OverSub fun n => f.subsystemClassMap (X n) := x.mono fun _ => f.change.overSub

theorem Moves.map {M : Ground} (h : Moves X Y) (f : L.Hom M) : Moves (fun n => f.subsystemClassMap (X n)) fun n => f.subsystemClassMap (Y n) :=
  ⟨overSub_map f h.1, overSub_map f h.2, fun ε e => (h.3 ε e).mono fun _ h => h.map _⟩

theorem Moves.mul {X' Y'} (h : Moves X Y) (h' : Moves X' Y') : Moves (X * X') (Y * Y') := by
  refine ⟨h'.1.mp (h.1.mono fun _ => .mul), h'.2.mp (h.2.mono fun _ => .mul), fun ε e => ?_⟩
  filter_upwards [h.3 _ (half_pos e), h'.3 (ε / (2 + ε)) (by positivity)] with n a b
  convert a.mul b (by positivity) using 1
  field_simp; ring

theorem Moves.error_eq (h : Moves X Y) (O : Origin K) (z B u) : O.error z B u X = O.error z B u Y := eq_of_forall_dist_le fun ε e =>
  le_of_tendsto ((O.tendsto_error z B u h.1).dist (O.tendsto_error z B u h.2)) (by filter_upwards [h.1, h.2, h.3 ε e] with n x y h using h.spot x y _)

theorem exists_share (x : L.OverSub X) : ∃ σ, Tendsto (fun n => (X n).share) (hyperfilter ℕ) (𝓝 σ) :=
  exists_tendsto (x.mono fun _ x => ⟨share_nonneg _, x.share_le_one⟩)

theorem Moves.tendsto_share (h : Moves X Y) (t : Tendsto (fun n => (Y n).share) (hyperfilter ℕ) (𝓝 σ)) : Tendsto (fun n => (X n).share) (hyperfilter ℕ) (𝓝 σ) := by
  obtain ⟨τ, s⟩ := exists_share h.1
  rwa [← eq_of_forall_dist_le fun ε e => le_of_tendsto (s.dist t) (by filter_upwards [h.1, h.2, h.3 ε e] with n x y h using h.share x y L.S.V.le)]

theorem moves_subsystemClassMk {C N A A' : ℕ → (Fun L.k).Sub Unit} (x : L.OverSub X) (h : ∀ᶠ n in hyperfilter ℕ, X n = subsystemClassMk (C n) (N n) (A n) ∧ L.S.V.field (A' n))
    (t : Tendsto (fun n => dist (A' n) (N n ⊓ A n) / exc (N n) (A n)) (hyperfilter ℕ) (𝓝 0)) : Moves X fun n => subsystemClassMk (C n) (N n) (A' n) := by
  have d {ε} (e : 0 < ε) : ∀ᶠ n in hyperfilter ℕ, dist (N n ⊓ A n) (N n ⊓ A' n) < ε * exc (N n) (A n) := by
    filter_upwards [x, h, t.eventually_lt_const e] with n x h t
    refine lt_of_le_of_lt ?_ ((div_lt_iff₀ (over_subsystemClassMk.1 (h.1 ▸ x)).2.2.2.2).1 t)
    simpa [dist_comm] using dist_inf_inf (N n) (N n ⊓ A n) (N n) (A' n)
  refine ⟨x, ?_, fun ε e => (d e).mp (h.mono fun n h d => ⟨_, _, _, _, h.1.symm, rfl, d.le⟩)⟩
  filter_upwards [x, h, d one_pos] with n x h d using (h.1 ▸ x).move h.2 (by simpa using d)

theorem exists_fixed (x : L.OverSub X) : ∃ Y, Moves X Y ∧ ∀ᶠ n in hyperfilter ℕ, L.S.FixedSub (Y n) := by
  choose C N A e using fun n => (X n).exists_rep
  obtain rfl := funext e
  obtain ⟨A', h⟩ : ∃ A' : ℕ → _, ∀ᶠ n in hyperfilter ℕ, L.S.V.Subsheaf (A' n) ∧ dist (A' n) (N n ⊓ A n) / exc (N n) (A n) ≤ 1 / (n + 1) := by
    refine Eventually.choice (r := fun (n : ℕ) Y => L.S.V.Subsheaf Y ∧ dist Y (N n ⊓ A n) / exc (N n) (A n) ≤ 1 / (n + 1)) (x.mono fun n x => ?_)
    obtain ⟨-, -, c, a, p⟩ := over_subsystemClassMk.1 x
    obtain ⟨Y, y, d⟩ := Metric.mem_closure_iff.1 (L.S.dense (Class.inf _ (L.S.V.le c) a)) (1 / (n + 1) * exc (N n) (A n)) (by positivity)
    exact ⟨Y, y, by rw [div_le_iff₀ p, dist_comm]; exact d.le⟩
  have m := moves_subsystemClassMk x (h.mono fun n h => ⟨rfl, h.1.1⟩) (squeeze_zero' (.of_forall fun _ => div_nonneg dist_nonneg (exc_nonneg ..)) (h.mono fun _ h => h.2)
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop))
  refine ⟨_, m, m.2.mp (h.mono fun n h y => ⟨y, ?_⟩)⟩
  obtain ⟨-, -, c, a, p⟩ := over_subsystemClassMk.1 y
  rw [whole_subsystemClassMk]
  exact fixed_sys.2 ⟨c, a, p, Class.inf _ (subsheaf_const c) h.1⟩

variable (f u X) in
def Tied : Prop := ∃ C, ∀ᶠ n in hyperfilter ℕ, L.S.FixedSub (X n) ∧ ‖L.S.cls (X n).whole‖ ≤ C * u n ∧ ∃ α, L.S.cls (X n).whole = f.cl α

theorem Tied.fixed (h : Tied u X f) : ∀ᶠ n in hyperfilter ℕ, L.S.FixedSub (X n) := let ⟨_, h⟩ := h; h.mono fun _ h => h.1

theorem norm_cl (f : K.Hom L) (α) : ‖f.cl α‖ = ‖α‖ := by simp [Prod.norm_def]

theorem exists_bound {W : ℕ → Sys (Fun K.k)} (t : Tendsto u (hyperfilter ℕ) atTop) (h : (K.S.V.family.scale u).Converges W) :
    ∃ C, ∀ᶠ n in hyperfilter ℕ, K.S.Fixed (W n) ∧ ‖K.S.cls (W n)‖ ≤ C * u n := by
  obtain ⟨C, c⟩ := ((h.tendsto 0).add (h.tendsto 1)).isBoundedUnder_le
  refine ⟨C, ?_⟩
  filter_upwards [h.term, eventually_map.1 c, t.eventually_ge_atTop 1] with n (w : K.S.Fixed _) c p
  refine ⟨w, (nef_cls _).norm_le.trans ((div_le_iff₀ (by positivity)).1 ?_)⟩
  simpa [w.cls_fst, add_div, p] using c

theorem exists_tied (t : Tendsto u (hyperfilter ℕ) atTop) (x : f.Based u X) : ∃ Y, Moves X Y ∧ Tied u Y f := by
  obtain ⟨x, W, r, w⟩ := x
  choose N A e using fun n => (W n).exists_rep
  obtain rfl := funext e
  obtain ⟨A', -, d, c⟩ := r.exists_converges
  obtain ⟨b, c⟩ := exists_bound t c
  obtain ⟨C, h⟩ := Eventually.choice (r := fun n C => X n = subsystemClassMk C (Fun.map f.emb (N n)) (Fun.map f.emb (A n))) (w.mono fun n w => by
    obtain ⟨g, p, q⟩ := sys_eq_iff.1 (w.trans (SitedFieldEmbedding.sysMap_sys ..))
    exact ⟨perm g (X n).part, by simp [← p, ← q]⟩)
  have m := moves_subsystemClassMk (A' := fun n => Fun.map f.emb (A' n)) x (h.and (c.mono fun n c => (fixed_sys.1 (SitedFieldEmbedding.sysMap_sys (Fun.map f.emb) (N n) (A' n) ▸ fixed_map f c.1)).2.1))
    (by simpa only [← Hom.map_inf, Emb.dist_eq, Emb.excess_hom_eq] using! d)
  refine ⟨_, m, b, m.2.mp (c.mono fun n ⟨p, c⟩ y => ⟨⟨y, ?_⟩, ?_⟩)⟩ <;> rw [whole_subsystemClassMk, ← SitedFieldEmbedding.sysMap_sys]
  exacts [fixed_map f p, ⟨by rwa [cls_map f p, norm_cl], _, cls_map f p⟩]

theorem tied_of_based (x : f.Based u X) (c : ∃ C, ∀ᶠ n in hyperfilter ℕ, L.S.Fixed (X n).whole ∧ ‖L.S.cls (X n).whole‖ ≤ C * u n) : Tied u X f := by
  obtain ⟨x, W, r, w⟩ := x
  refine c.imp fun C c => ?_
  filter_upwards [x, r.over, w, c] with n x r w ⟨p, c⟩
  refine ⟨⟨x, p⟩, c, K.S.cls (W n), w ▸ cls_map f ?_⟩
  obtain ⟨e, h⟩ := f.change
  have a := Class.inf _ (K.S.V.le r.source) r.kernel
  rw [← (W n).sys_source]
  refine fixed_sys.2 ⟨r.source, r.kernel, r.pos, a, fun i => (e.bdl i a).1 ?_⟩
  simpa [h] using (fixed_sys.1 ((congrArg L.S.Fixed w).mp p)).2.2.2.2 i

end RankTwoForms.Balls
