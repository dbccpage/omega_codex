import Gln.GaussianModel.RationalPoints.Construction.Sheaf.Substitution

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub Rules Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι κ : Type} [Finite ι] [Finite κ] {c : Curve L Z}
  {V V' : Vars c} {F : Axis c} {x v : Axis c → Z → ℝ} {B X : L.Sub ι} {S : Set Site} {ψ : Z → ℝ} {w : ℝ}

namespace Vars

theorem ev_rat (h : V.Rat B) : V.ev x B = B := subst_rat h
theorem ev_congr (h : ∀ F ∈ V.axes, x F = v F) : V.ev x = V.ev v := subst_congr fun F m => by rw [h F m]
theorem ev_zero (h : V.Mov X) : V.ev 0 X = X := Substitutes.unique (.subst (substitutes_id (by simp))) (substitutes_id (by simp)) h

section
variable {k : Type} [Field k] [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k]

instance {U} : (V.subst U).KeepsScalars k := PHom.keepsScalars_of_fixed _ V.Rat (fun _ _ _ => moving_of_rational) fun _ => subst_rat
instance : (V.ev x).KeepsScalars k := by unfold ev; infer_instance

theorem eval_scalarMap (h : V.Mov X) (f : Matrix κ ι k) : V.ev x (X.scalarMap₂ f) = (V.ev x X).scalarMap₂ f := (V.ev x).map_scalarMap_of_class f h
theorem ev_kcomap (h : V.Mov X) (f : Matrix ι κ k) : V.ev x (X.scalarComap f) = (V.ev x X).scalarComap f := (V.ev x).map_kcomap f h
end

variable [c.Spectral] [c.spectrum.Growth]

theorem exists_matched {p l} (f : (one F w p l).Fits x) :
    ∃ φ, (one F w p l).Substitutes (fun G ψ => G.K (x G + ψ) ⊓ G.T ((one F w p l).w G + mass (x G))) φ ∧
      ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, (one F w p l).Mov X →
        Matched F F (x F) w (φ X ⊓ (F.K (x F) ⊓ F.T (w + mass (x F))).pow ι) (X ⊓ (F.T w).pow ι) := by
  have s := f.smooth (Finset.mem_singleton_self F)
  have room : w + mass (x F) ≤ F.width := by simpa using (f.lt (Finset.mem_singleton_self F)).le
  have rank {ι : Type} [Finite ι] {X Y : L.Sub ι} (h : Matched F F (x F) w X Y) : rk X = rk Y := mul_left_cancel₀ F.width_pos.ne' (h.rk_eq s room l.le)
  have e := rank (.top (ι := Unit))
  rw [pow_unit, pow_unit] at e
  set U := F.K (x F) ⊓ F.T (w + mass (x F)) with hU
  have o : On F.sites (F.T w) := by in_class
  have u : On F.sites U := by rw [hU]; in_class
  let R : Matching L L :=
    { Rel {ι} _ X Y := ∃ N, Split F.sites (F.T w) N X ∧ Split F.sites U N Y ∧ Matched F F (x F) w (Y ⊓ U.pow ι) (X ⊓ (F.T w).pow ι)
      top := ⟨⊤, .refl (Class.top _), .refl (Class.top _), .off (Class.top _) (Class.top _)⟩
      inf := fun ⟨_, a, b, m⟩ ⟨_, a', b', m'⟩ => ⟨_, a.inf o a', b.inf u b', by simpa only [← inf_inf_distrib_right] using m.inf m'⟩
      map := fun g _ _ ⟨_, a, b, m⟩ => ⟨_, a.map g, b.map g, by rw [a.map_inf o, b.map_inf u]; exact m.map g⟩
      comap := fun g _ _ ⟨_, a, b, m⟩ => ⟨_, a.comap o g, b.comap u g, by
        convert Matched.top.inf_comap g m using 1 <;> exact (comap_inf_pow ..).trans (inf_comm ..)⟩
      rk_eq := fun ⟨_, a, b, m⟩ => by rw [a.rk_eq o, b.rk_eq u, rank m, e] }
  refine (substitutes_of_matching (V := one F w p l) R (fun r => ?_) (fun {G _ _ _} m r => ?_) fun {G ψ} m q => ?_).imp fun φ h => ⟨h.1, fun m => ?_⟩
  · rw [one_rat] at r
    exact ⟨_, .refl r.2, .refl r.2, .off r.2 r.2⟩
  · rw [one_rat] at r
    rw [Finset.mem_singleton.1 m, one_w, add_zero]
    exact ⟨_, .of_le inf_le_right, .of_le inf_le_right, by rw [inf_right_idem, inf_right_idem]; exact .Γ r r⟩
  · rw [Finset.mem_singleton.1 m, one_w]
    have : F.K (x F + ψ) ⊓ F.T (w + mass (x F)) ≤ U := inf_le_inf_right _ (F.K_anti s.profile (s.profile.add q) (le_add_of_nonneg_right q.1))
    exact ⟨_, .of_le (by simp), .of_le (by rwa [pow_unit]), by rw [pow_unit, pow_unit, inf_eq_left.2 this, inf_right_idem]; exact .K s.profile q⟩
  · obtain ⟨Y, Y', r, t, t'⟩ := h.2 m
    exact .lim (fun n => (r n).choose_spec.2.2) (t'.inf_nhds tendsto_const_nhds) (t.inf_nhds tendsto_const_nhds)

namespace Fits
variable (f : V.Fits x)
include f

theorem ev : V.Substitutes (fun F ψ => F.K (x F + ψ) ⊓ F.T (V.w F + mass (x F))) (V.ev x) :=
  substitutes_of_only (fun _ _ => ⟨by in_class, by in_class⟩) fun _ m => (exists_matched (f.mono (only_le m))).imp fun _ h => h.1.congr (by simp)

theorem ev_Γ (m : F ∈ V.axes) (h : V.Rat B) : V.ev x (F.Γ B ⊓ (F.T (V.w F)).pow ι) = F.Γ B ⊓ (F.K (x F) ⊓ F.T (V.w F + mass (x F))).pow ι := by
  simpa only [add_zero] using f.ev.Γ m h

theorem ev_K (m : F ∈ V.axes) (p : Profile ψ) : V.ev x (F.K ψ ⊓ F.T (V.w F)) = F.K (x F + ψ) ⊓ F.T (V.w F + mass (x F)) := f.ev.K m p
theorem ev_T (m : F ∈ V.axes) : V.ev x (F.T (V.w F)) = F.K (x F) ⊓ F.T (V.w F + mass (x F)) := by simpa only [add_zero] using f.ev.T m
theorem eval_ambient : V.ev x V.amb = V.axes.inf fun F => F.K (x F) ⊓ F.T (V.w F + mass (x F)) := by simpa only [add_zero] using f.ev.amb
theorem eval_ambient_le_wide : V.ev x V.amb ≤ f.wide.amb := f.eval_ambient.trans_le (Finset.inf_mono_fun fun _ m => f.wide_w m ▸ inf_le_right)

theorem moving_kernel_add_inf (F) (m : F ∈ V.axes) (ψ) (p : Profile ψ) : f.wide.Mov (F.K (x F + ψ) ⊓ F.T (V.w F + mass (x F))) :=
  f.wide_w m ▸ moving_K_inf_T (V := f.wide) m ((f.profile m).add p)

theorem moving_eval (h : V.Mov X) : f.wide.Mov (V.ev x X) := f.ev.moving_wide_subst f f.moving_kernel_add_inf (fun _ => inf_le_right) h
theorem on_ev (h : V.Mov X) (l : V.sites ⊆ S) (o : On S X) : On S (V.ev x X) := f.ev.on (fun _ _ => by in_class) h l o

theorem ev_le (h : V.Mov X) (l : X ≤ V.amb.pow ι) : V.ev x X ≤ f.wide.amb.pow ι := by
  grw [(V.ev x).mono h (Class.pow _ V.moving_ambient) l, (V.ev x).map_pow V.moving_ambient, f.eval_ambient_le_wide]

theorem ev_ev (k : f.wide.Fits v) (h : V.Mov X) : f.wide.ev v (V.ev x X) = V.ev (x + v) X := by
  refine ((f.ev.comp f f.moving_kernel_add_inf (fun _ => inf_le_right) k.ev).congr fun F m ψ p => ?_).unique (f.add k).ev h
  rw [← f.wide_w m, k.ev_K m ((f.profile m).add p), f.wide_w m, Pi.add_apply, (f.profile m).mass_add (k.profile m), add_assoc, add_assoc, add_left_comm]

theorem shift_ev (h : V.Mov X) (z : Z) : c.tr z (V.ev x X) = V.ev (fun F => Z.shift z (x F)) (c.tr z X) := by
  refine ext_of_moving ((c.tr z).comp (V.ev x) fun _ _ _ h => alg_of_moving (f.moving_eval h))
    ((V.ev _).comp ((c.tr z).restrict fun _ _ _ => alg_of_moving) fun _ _ _ h => moving_shift h z) h (fun r => ?_) (fun m r => ?_) fun m p => ?_
  all_goals change c.tr z (V.ev x _) = V.ev _ (c.tr z _)
  · rw [ev_rat r, ev_rat (rat_shift r z)]
  · rw [f.ev_Γ m r, c.tr_const (const_of_sh (sh_Γ m r)), (f.shift z).ev_Γ m r, (c.tr z).map_inf (by in_class) (by in_class),
      (c.tr z).map_pow (by in_class), shift_K_T _ (f.profile m), c.tr_const (by in_class), mass_shift]
  · rw [f.ev_K m p, shift_K_T _ p, (f.shift z).ev_K m (p.shift z), shift_K_T _ ((f.profile m).add p), mass_shift]; rfl

theorem tendsto_ev {β : Type*} {l : Filter β} {v : β → Axis c → Z → ℝ} (k : ∀ᶠ i in l, V.Fits (v i))
    (t : ∀ F ∈ V.axes, Tendsto (fun i => Z.dist₁ (v i F) (x F)) l (𝓝 0)) (h : V.Mov X) : Tendsto (fun i => V.ev (v i) X) l (𝓝 (V.ev x X)) := by
  let P := V.Mov.sep (fun X => Tendsto (fun i => V.ev (v i) X) l (𝓝 (V.ev x X))) (by simp [tendsto_const_nhds])
    (fun _ _ a b s t => by simpa only [PHom.map_inf _ a b] using s.inf_nhds t)
    (fun g _ a s => by simp only [PHom.map_map _ g a]; exact ((continuous_map g).tendsto _).comp s)
    fun g _ a s => by simp only [PHom.map_comap _ g a]; exact ((continuous_comap g).tendsto _).comp s
  have K {F ψ} (m : F ∈ V.axes) (p : Profile ψ) : P (F.K ψ ⊓ F.T (V.w F)) := by
    refine ⟨moving_K_inf_T m p, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) (k.mono fun i k => ?_)
      (by simpa using ((t F m).const_mul 2).div_const F.width))⟩
    have T : F.width * dist (F.T (V.w F + mass (v i F))) (F.T (V.w F + mass (x F))) ≤ |mass (v i F) - mass (x F)| := by
      rw [dist_eq_rk, ← F.T_mono.map_sup, ← F.T_mono.map_inf, mul_sub, F.rk_T (max_le (k.lt m).le (f.lt m).le), F.rk_T (inf_le_of_left_le (k.lt m).le)]
      grind
    have M : |mass (v i F) - mass (x F)| ≤ Z.dist₁ (v i F) (x F) := (k.profile m).mass_sub (f.profile m) ▸ MeasureTheory.abs_integral_le_integral_abs
    have E : Z.dist₁ (v i F + ψ) (x F + ψ) = Z.dist₁ (v i F) (x F) := by simp [Flow.dist₁]
    have := F.width_pos
    grw [k.ev_K m p, f.ev_K m p, dist_inf_inf, le_div_iff₀' this]
    linarith [F.dist_K_le ((k.profile m).add p) ((f.profile m).add p)]
  refine (moving_le_of_generators (P := P) (fun ι _ => isClosed_of_closure_subset fun X m => ?_) (fun r => ⟨moving_of_rational r, by simp [ev_rat r, tendsto_const_nhds]⟩)
    (fun {F ι _ B} m r => ⟨moving_of_subsheaf (sh_Γ m r), ?_⟩) K h).2
  · have h : V.Mov X := closure_minimal (fun _ h => h.1) (V.closed_moving ι) m
    refine ⟨h, Metric.tendsto_nhds.2 fun ε p => ?_⟩
    obtain ⟨Y, y, d⟩ := Metric.mem_closure_iff.1 m (ε / 3) (by positivity)
    filter_upwards [Metric.tendsto_nhds.1 y.2 (ε / 3) (by positivity)] with i e
    grw [dist_triangle4 _ (V.ev (v i) Y) (V.ev x Y), PartialRankEmbedding.dist_eq _ h y.1, PartialRankEmbedding.dist_eq _ y.1 h, dist_comm Y]
    linarith
  · have := (K m .zero).2
    rw [F.K_zero, top_inf_eq] at this
    beta_reduce
    rw [f.ev.Γ_inf m r (moving_T m) le_rfl]
    exact (tendsto_const_nhds.inf_nhds (tendsto_powSub this)).congr' (k.mono fun i k => (k.ev.Γ_inf m r (moving_T m) le_rfl).symm)

theorem ev_freeze (l : V' ≤ V) (z : ∀ F ∈ V.axes, F ∉ V'.axes → x F = 0) (h : V.Mov X) : V.ev x X = V'.ev x X :=
  f.ev.freeze l ((f.mono l).ev.congr fun _ m _ _ => by rw [(l m).2]) (by simp +contextual [z]) h

theorem ev_extend (l : V' ≤ V) (h : V'.Mov X) (o : On (V.sites \ V'.sites)ᶜ X) : V.ev x X = V'.ev x X :=
  f.ev.extend l ((f.mono l).ev.congr fun _ m _ _ => by rw [(l m).2]) h o

theorem ev_copy {g e} (k : V'.Copy V g e) (h : V'.Mov X) : V.ev x (perm g X) = perm g (V'.ev (x ∘ e) X) :=
  f.ev.copy k (k.fits f).ev (fun _ m _ p => by simp [k.w_eq m, (k.copy m).T, (k.copy m).K ((f.profile (k.mem m)).add p)]) h

theorem matched (m : F ∈ V.axes) (z : ∀ G ∈ V.axes, G ≠ F → x G = 0) (h : V.Mov X) (l : X ≤ (F.T (V.w F)).pow ι) : Matched F F (x F) (V.w F) (V.ev x X) X := by
  obtain ⟨φ, s, k⟩ := exists_matched (f.mono (only_le m))
  have h' := moving_of_le_vars (only_le m) h
  have := (V.ev x).mono h (Class.pow _ (moving_T m)) l
  rw [(V.ev x).map_pow (moving_T m), f.ev_T m] at this
  specialize k h'
  rwa [s.unique (f.mono (only_le m)).ev h', ← f.ev_freeze (only_le m) (by simpa) h, inf_eq_left.2 l, inf_eq_left.2 this] at k

end Fits
end Vars
end GaussianFoundations.Points.Construction
