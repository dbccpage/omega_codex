import Gln.GaussianModel.SteinbergRankThree.Surface.FunctionField.Basic
import Gln.GaussianModel.SteinbergRankThree.Surface.FunctionField.ApproximateCore
noncomputable section
namespace SteinbergRankThree.Generation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {T W : Frame Ω G P}
  {α β φ ψ : Profile G} {ε : ℝ} {U : Level G} {V : Set G}

theorem shareLe_diagonal (f : S.Fits T α) (f' : S.Fits W α) (d : Disjoint T.sites W.sites) (i : β.Inside α) (m : Margin α φ ψ) (x : P) :
    ShareLe W.sitesᶜ (T.D W α ⊔ T.space ⊓ W.K x ψ) (T.K x φ) (W.unit * (W.width ^ 2 - β.area)) := by
  have r := S.rk_K (f'.mono i.le)
  have o (A) : On W.sitesᶜ (T.K x A) := On.compl (T.on_K ..) d.symm
  obtain ⟨n, γ, g, h, rfl⟩ := φ.exists_cells i.inGraphs
  suffices ∀ s : Finset (Fin n), ShareLe W.sitesᶜ (T.D W α ⊔ T.space ⊓ W.K x ψ) (T.K x (∑ i ∈ s, (γ i).about (g i))) _ from this _
  intro s
  induction s using Finset.induction with
  | empty => exact .of_le_pow (o _) (by simp [T.K_zero]) (r x ▸ rk_nonneg _)
  | insert a s n ih =>
    have l : ∑ i ∈ s, (γ i).about (g i) ≤ ∑ i ∈ insert a s, (γ i).about (g i) := sum_le_sum_of_subset (subset_insert ..)
    have l' : ∑ i ∈ insert a s, (γ i).about (g i) ≤ ∑ i, (γ i).about (g i) := sum_le_sum_of_subset (subset_univ _)
    rw [← inf_eq_right.2 (T.K_anti x l)]
    refine ih.trans ?_
    rw [← r (g a • x)]
    refine .of_le (o _) (by simpa using W.on_K ..) ?_
    rw [pow_unit, pow_unit, W.K_smul, sup_comm (W.K ..)]
    refine (S.le_layer f f' d x l fun u v p q => ?_).trans (sup_le_sup inf_le_left inf_le_right)
    have l' := Divisor.le_def.1 l' u
    rw [sum_insert n, Divisor.add_apply, Divisor.about_group_apply] at p l' ⊢
    rw [Divisor.about_group_apply] at q ⊢
    have b := (h a).1 (u * (g a)⁻¹) (v * (g a)⁻¹) (by linarith) q
    rw [show v * (g a)⁻¹ * (u * (g a)⁻¹)⁻¹ = v * u⁻¹ by group] at b
    have z := (∑ i ∈ s, (γ i).about (g i)).nonneg u
    have c := m (v * u⁻¹) u (by linarith) (by linarith)
    rw [smul_eq_mul, inv_mul_cancel_right] at c
    constructor <;> linarith

theorem dist_core (m : T ∈ S.frames) (f : S.Fits W ψ) {g} (k : Copies T.sites W.sites g) (e : 0 < ε) :
    ∀ᶠ α in thin G, ∀ᶠ n in atTop, ∀ x, dist (T.K x ψ) (core g (rk W.space) n (T.D W α ⊔ T.space ⊓ W.K x ψ)) < ε := by
  have e' : 0 < ε / 4 := by positivity
  obtain ⟨δ, low, p⟩ := (((T.eventually_K_lower ψ e').filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  obtain ⟨φ, out, -, -, area⟩ := ψ.exists_outside univ_mem (div_pos e' T.unit_pos)
  filter_upwards [S.thin_fits m, S.thin_fits f.mem, tendsto_star_thin.eventually ((S.thin_fits m).and ((S.thin_fits f.mem).and out.margin_left)),
    thin_ne_zero, (ψ.inside_lower p).margin_left] with α a b ⟨a', b', margin'⟩ z margin
  obtain ⟨η, q, large⟩ := α.exists_lower_area (half_pos (Divisor.area_pos.2 z))
  obtain ⟨y⟩ := S.nonempty
  have lt : W.unit * (W.width ^ 2 - (α.lower η).area) < rk W.space :=
    W.rk_space ▸ mul_lt_mul_of_pos_left (by linarith [Divisor.area_pos.2 z]) W.unit_pos
  filter_upwards [eventually_excess_core_lt (Ω := Ω) k (S.rk_K (b.lower η) y ▸ rk_nonneg _) lt (rk_le_one _) e',
    eventually_excess_core_lt_of_inf_le k W.on_space W.rk_pos e'] with n upper lower x
  set Z := T.D W α ⊔ T.space ⊓ W.K x ψ
  have h₁ := upper Z _ (Class.sup _ (T.on_D W α) (Class.inf _ (On.inl T.on_space) (On.inr (W.on_K ..)))) (T.on_K ..)
    (shareLe_diagonal a b k.disjoint (α.inside_lower q) margin x)
  have h₂ := lower Z _ (T.on_K x φ) (by
    simpa [Z, W.K_zero, inf_comm] using S.le_D_sup (A := 0) b' a' k.disjoint.symm f x (by rwa [tsub_zero]))
  have h₃ : exc (T.K x ψ) (T.K x φ) ≤ ε / 4 := (T.exc_le x out.le).trans ((le_div_iff₀' T.unit_pos).1 (by linarith))
  rw [dist_eq_excess_add_excess]
  linarith [excess_triangle₄ (T.K x ψ) (T.K x φ) (core g (rk W.space) n Z), excess_triangle₄ (core g (rk W.space) n Z) (T.K x (ψ.lower δ)) (T.K x ψ),
    (excess_le_dist₂ ..).trans_lt (low x)]

theorem profile_induction {p : Profile G → Prop} (v : V ∈ 𝓝ˢ (U : Set G)) (sup : ∀ ψ φ, p ψ → p φ → p (ψ ⊔ φ))
    (tiny : ∀ (g : G) φ, U.Fixes φ → tsupport φ ⊆ V → g • φ ≤ ψ → p (g • φ)) (f : U.Fixes ψ) : p ψ := by
  obtain ⟨β, fix, small, -, one, -⟩ := U.exists_flat v one_pos
  have one : ∀ᶠ g in 𝓝 (1 : G), β g = 1 := one.filter_mono (nhds_le_nhdsSet (one_mem U))
  obtain ⟨t, -, cover⟩ := ψ.hasCompactSupport.elim_nhds_subcover (fun g => {u | β (g⁻¹ * u) = 1}) fun g _ =>
    ((continuous_const_mul g⁻¹).tendsto' g 1 (by simp)).eventually one
  have : ψ = t.sup fun g => g • (g⁻¹ • ψ ⊓ ψ.peak • β) := le_antisymm (Divisor.le_def.2 fun u => by
    by_cases z : ψ u = 0
    · simp [z]
    obtain ⟨g, m, e⟩ := Set.mem_iUnion₂.1 (cover (subset_tsupport ψ z))
    refine le_trans ?_ (Divisor.le_def.1 (le_sup (f := fun g : G => g • (g⁻¹ • ψ ⊓ ψ.peak • β)) m) u)
    simp [e.out, ψ.le_peak]) (Finset.sup_le fun g _ => Divisor.le_def.2 (by simp))
  rw [this]
  refine sup_induction (by simpa using tiny 1 0 Level.fixes_zero ((Divisor.tsupport_subset zero_le).trans small) (by simp))
    (fun a h b => sup a b h) fun g _ => tiny _ _ ((f.translate _).inf (fix.smul _))
      ((Divisor.tsupport_subset inf_le_right).trans ((Divisor.tsupport_smul_subset ..).trans small)) (Divisor.le_def.2 (by simp))

structure Stable (k : SubField Ω) (p : (P → Ω.Sub Unit) → Prop) : Prop where
  const {X} : k X → p fun _ => X
  inf {f h} : p f → p h → p fun x => f x ⊓ h x
  sup {f h} : p f → p h → p fun x => f x ⊔ h x
  copy {f} (g) : p f → p fun x => perm g (f x)
  limit {f} : (∀ ε > 0, ∃ h, p h ∧ ∀ x, dist (f x) (h x) < ε) → p f

theorem stable_mem {k N : SubField Ω} (l : k ≤ N) (x : P) : Stable k fun f => N (f x) :=
  ⟨fun c => l c, N.inf, N.toClass.sup, fun g => N.perm_mem g, fun h => (N.closed _).closure_subset
    (Metric.mem_closure_iff.2 fun ε e => let ⟨_, a, b⟩ := h ε e; ⟨_, a, b x⟩)⟩

theorem stable_tracks {I : Type*} (k : SubField Ω) (l : Filter P) (B : P → I → Ω.Sub Unit) (x : P) :
    Stable k fun f => Tracks l (fun _ => .refl k) B (B x) f (f x) :=
  ⟨Tracks.const, Tracks.inf, Tracks.sup, fun g h => h.copy g, fun h => .of_near fun ε e =>
    let ⟨_, a, b⟩ := h ε e; ⟨_, _, a, b x, .of_forall b⟩⟩

variable {F F' : S.Ground} {p : (P → Ω.Sub Unit) → Prop} (s : Stable F'.const p) (l : F.GroundLe F')
include s l

theorem Stable.level (u : S.nhd ∈ 𝓝ˢ (U : Set G)) (v : V ∈ 𝓝ˢ (U : Set G)) (b : ℝ)
    (h : ∀ W ∈ F.frames, ∀ ψ, S.Fits W ψ → U.Fixes ψ → tsupport ψ ⊆ V → b * ψ.peak ≤ W.width → p (W.K · ψ)) (m : T ∈ F'.frames)
    (f : U.Fixes ψ) : p (T.K · ψ) := by
  refine profile_induction (p := fun ψ => p (T.K · ψ)) (inter_mem u v) (fun ψ φ a b => by simpa only [T.K_sup] using s.inf a b)
    (fun g ψ fix small _ => ?_) f
  have m := F'.translate_mem m g
  change p ((T.translate g).K · ψ)
  generalize T.translate g = T at m
  obtain ⟨W, w, f, wide, d⟩ := F.exists_fits_off T.countable (small.trans Set.inter_subset_left) (b * ψ.peak)
  obtain ⟨g, k, -⟩ := exists_copies (ℕ × ℕ) T.countable W.countable Set.countable_empty d.symm
  refine s.limit fun ε e => ?_
  obtain ⟨α, near, a, a'⟩ := ((dist_core (F'.subset m) f k e).and ((S.thin_fits (F'.subset m)).and (S.thin_fits f.mem))).exists
  obtain ⟨n, near⟩ := near.exists
  have z := s.sup (s.const (F'.const_D m (l.frames w) d.symm a a'))
    (s.inf (s.const (F'.const_space m)) (h W w ψ f fix (small.trans Set.inter_subset_right) wide))
  refine ⟨_, ?_, near⟩
  have : p ((range ⌈n / rk W.space ^ n⌉₊).sup fun a => (range n).inf fun b x => perm (g (a, b)) (T.D W α ⊔ T.space ⊓ W.K x ψ)) :=
    sup_induction (s.const F'.const.toClass.bot) (fun _ a _ => s.sup a) fun _ _ =>
      inf_induction (s.const F'.const.top) (fun _ a _ => s.inf a) fun _ _ => s.copy _ z
  convert this using 2
  simp only [core, Finset.sup_apply, Finset.inf_apply]

theorem Stable.kernel (v : V ∈ 𝓝 (1 : G)) (b : ℝ) (h : ∀ W ∈ F.frames, ∀ ψ, S.Fits W ψ → tsupport ψ ⊆ V → b * ψ.peak ≤ W.width → p (W.K · ψ))
    (m : T ∈ F'.frames) (ψ) : p (T.K · ψ) := by
  have e : 𝓝ˢ ((⊥ : Level G) : Set G) = 𝓝 1 := nhdsSet_singleton
  exact s.level l (e ▸ S.nhd_mem) (e ▸ v) b (fun W w ψ f _ => h W w ψ f) m Level.bot_fixes

end SteinbergRankThree.Generation
