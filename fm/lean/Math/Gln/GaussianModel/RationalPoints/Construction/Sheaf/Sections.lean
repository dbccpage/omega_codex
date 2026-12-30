import Gln.GaussianModel.RationalPoints.Construction.Sheaf.Grid

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub Rules Filter Topology Grid
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι κ : Type} [Finite ι] [Finite κ] {c : Curve L Z}
  [c.Spectral] [c.spectrum.Growth] {V : Vars c} {F G : Axis c} {x v : Axis c → Z → ℝ} {y : c.Point} {A B N X : L.Sub ι} {w η : ℝ}

namespace Grid

abbrev approx (F : Axis c) (A : L.Sub ι) (q : ℝ × (Z → ℝ)) : L.Sub ι :=
  net ⊤ (F.K <| spot q.2 ·) (fun k => c.tr (offset Z k) A) (.range ⌊q.1 / mass q.2⌋₊)

theorem approx_inf (Q : L.Sub Unit) (q) : approx F A q ⊓ Q.pow ι = net Q (F.K <| spot q.2 ·) (fun k => c.tr (offset Z k) A) (.range ⌊q.1 / mass q.2⌋₊) := by
  simp [net, inf_comm]

variable (c) in
def long : Filter (ℝ × (Z → ℝ)) := atTop.curry c.diagonals

instance : (long c).NeBot := (frequently_true_iff_neBot _).1 ((frequently_curry_iff _).2 (.of_forall fun _ => .of_forall fun _ => trivial))

theorem long_smooth : ∀ᶠ q in long c, Smooth q.2 := eventually_curry_iff.2 (.of_forall fun _ => (eventually_small c).mono fun _ => And.left)

theorem tendsto_excess₂ (o : F.Off A) : Tendsto (fun q => exc (F.Γ A) (approx F A q)) (long c) (𝓝 0) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun η p => eventually_curry_iff.2 ((eventually_ge_atTop 0).mono fun ℓ l => ?_)
  filter_upwards [eventually_excess_inf_gridPoints_le o ℓ p, eventually_small c] with α h ⟨_, p, _⟩
  simpa [net, abs_of_nonneg] using h (.range ⌊ℓ / mass α⌋₊) (by rw [Finset.card_range, ← le_div_iff₀ p]; exact Nat.floor_le (by positivity))

theorem tendsto_approx (o : F.Off A) (b : Bdl A) : Tendsto (approx F A) (long c) (𝓝 (F.Γ A)) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun η p => ?_
  have p' : 0 < F.width * η / 4 := by have := F.width_pos; positivity
  have : ∀ᶠ q in long c, rk (approx F A q) ≤ rk (F.Γ A) + η / 2 := by
    obtain ⟨t, small⟩ := ((tendsto_h0 (isSubbundlePair_top b)).eventually_lt_const p').exists
    refine eventually_curry_iff.2 (((eventually_ge_atTop 0).and (eventually_ge_atTop (F.width - t + 1))).mono fun ℓ ⟨l, large⟩ => ?_)
    filter_upwards [rk_rat_le o (Class.top _) (isSubbundlePair_top b) ℓ p', eventually_small c, diagonals_le (c.square.eventually_mass_le one_pos)]
      with α h ⟨_, p, _⟩ (one : mass α ≤ 1)
    replace h := h (.range ⌊ℓ / mass α⌋₊) ∅ (by simp) (by rw [Finset.card_range, ← le_div_iff₀ p]; exact Nat.floor_le (by positivity)) _ le_rfl
    have := h0_mono (isSubbundlePair_top b) (show F.width - ⌊ℓ / mass α⌋₊ * mass α ≤ t by linarith [(div_lt_iff₀ p).1 (Nat.lt_floor_add_one (ℓ / mass α))])
    refine le_of_mul_le_mul_left ?_ F.width_pos
    simp [net] at h ⊢
    linarith [F.rk_Γ o]
  filter_upwards [this, (tendsto_excess₂ o).eventually_lt_const (show 0 < η / 4 by positivity)] with q _ _
  rw [Metric.mem_closedBall', dist_eq_two_mul_excess]; linarith

theorem le_Γ_iff (o : F.Off A) (n : c.C N) : N ≤ F.Γ A ↔ ∀ ε > 0, ∃ᶠ α in c.square.thin, exc N ((F.K α).pow ι ⊔ A) ≤ ε * mass α := by
  refine ⟨fun l ε p => ?_, Axis.of_values o n⟩
  obtain ⟨δ, p, h⟩ := Axis.values o p
  exact ((c.square.eventually_diagonal p).mono fun α d => (excess_mono₃ l le_rfl).trans (by simpa using h 1 α d.1)).frequently

end Grid

namespace Vars

theorem sh_of_const (h : V.Mov X) (k : c.C X) : V.SubsheafClass X := (sh_val h).exists.elim fun y h => by simpa [y.map_const k] using h.2 1

section
variable (d : Disjoint V.sites F.sites) (h : V.Mov A) (o : On F.sitesᶜ A)
include d

theorem rat_K (ψ) : V.Rat (F.K ψ) := ⟨F.alg_K ψ, F.on_K d.subset_compl_left⟩
theorem coef_T (w) : V.Coef (F.T w) := ⟨F.const_T w, F.on_T d.subset_compl_left⟩

include h

theorem moving_approx (q) : V.Mov (approx F A q) := net_mem _ (Class.top _) (fun _ => moving_of_rational (rat_K d _)) fun _ => moving_shift h _

include o

theorem subsheaf_sections_of_bundle (b : Bdl A) : V.SubsheafClass (F.Γ A) :=
  sh_of_const (V.closed_moving.of_tendsto (tendsto_approx ⟨alg_of_moving h, o⟩ b) (.of_forall (moving_approx d h))) (F.const_Γ A)

theorem tendsto_subst (b : Bdl A) (U) : Tendsto (fun q => net ⊤ (F.K <| spot q.2 ·) (fun k => V.subst U (c.tr (offset Z k) A)) (.range ⌊q.1 / mass q.2⌋₊))
    (long c) (𝓝 (V.subst U (F.Γ A))) :=
  (((V.subst U).tendsto_iff (.of_forall (moving_approx d h)) (moving_of_subsheaf (subsheaf_sections_of_bundle d h o b))).2 (tendsto_approx ⟨alg_of_moving h, o⟩ b)).congr fun q => by
    rw [map_net _ (Class.top _) (fun _ => moving_of_rational (rat_K d _)) fun _ => moving_shift h _]
    simp only [PHom.map_top, subst_rat (rat_K d _)]

variable (f : V.Fits x) (g : y.General)
include f g

theorem Fits.off_tr : F.Off (V.tr y x A) := ⟨alg_of_moving (f.moving_translate g h), f.on_tr g h d.subset_compl_right o⟩

theorem Fits.tr_le_Γ (n : V.SubsheafClass N) : V.tr y x N ≤ F.Γ (V.tr y x A) ↔ N ≤ F.Γ A := by
  rw [le_Γ_iff (f.off_tr d h o g) (const_of_sh (f.sh_tr g n)), le_Γ_iff ⟨alg_of_moving h, o⟩ (const_of_sh n)]
  congr! 5 with _ _ α
  have k : V.Rat ((F.K α).pow ι) := Class.pow _ (rat_K d α)
  rw [← (V.tr y x).exc_apply_apply (moving_of_subsheaf n) (Class.sup _ (moving_of_rational k) h), PHom.map_sup _ (moving_of_rational k) h, tr_rat k]

theorem Fits.translate_sections_of_bundle (b : Bdl A) : V.tr y x (F.Γ A) = F.Γ (V.tr y x A) := by
  refine ((f.tr_le_Γ d h o g (subsheaf_sections_of_bundle d h o b)).2 le_rfl).antisymm (excess_eq_zero₂.1 (tendsto_nhds_unique ?_ (tendsto_excess₂ (f.off_tr d h o g))))
  simp only [approx, f.shift_tr g h]
  exact ((continuous_excess₃ continuous_const continuous_id).tendsto _).comp (tendsto_subst d h o b _)

end

namespace New
variable (n : V.New F w) (h : V.Mov A) (o : On F.sitesᶜ A) (b : Bdl A)

theorem mem : F ∈ n.vars.axes := Finset.mem_insert_self ..

theorem subst_eq {U φ φ₁ φ₂} (s : n.vars.Substitutes U φ) (s₁ : (only n.mem).Substitutes U φ₁) (s₂ : V.Substitutes U φ₂) (u : ∀ ψ, V.Rat (U F ψ))
    (h : n.vars.Mov X) : φ X = φ₂ (φ₁ X) := by
  have l := only_le n.mem
  have one : F ∈ (only n.mem).axes := by simp
  have ne {G} (m : G ∈ V.axes) : G ∉ (only n.mem).axes := by simpa using ne_of_mem_of_not_mem m n.notMem
  let P := φ.equalizer (φ₂.comp (φ₁.restrict (Q := φ₁.preimage V.Mov) fun _ _ _ => And.left) fun _ _ _ => And.right).toPHom
  have mem {ι : Type} [Finite ι] {X Y : L.Sub ι} (h : n.vars.Mov X) (e : φ₁ X = Y) (k : V.Mov Y) (q : φ X = φ₂ Y) : P X := by
    subst e; exact ⟨⟨h, moving_of_le_vars l h, k⟩, q⟩
  refine (moving_le_of_generators (P := P) (closed_equalizer _ _ (closed_moving _) (φ₁.closed_preimage (closed_moving _) V.closed_moving)) (fun r => ?_)
    (fun {G ι _ B} m r => ?_) (fun {G _} m p => ?_) h).2
  · exact mem (moving_of_rational r) (s₁.rat (rat_freeze l r)) (moving_of_rational (rat_freeze n.le r)) (by rw [s.rat r, s₂.rat (rat_freeze n.le r)])
  · have a := moving_of_subsheaf (sh_Γ m r)
    obtain rfl | k := Finset.mem_insert.1 m
    · have := V.Rat.inf (X := G.Γ B) ⟨by in_class, G.on_Γ n.disjoint.subset_compl_left (rat_freeze n.le r).2⟩ (V.Rat.pow (u 0))
      exact mem a (by simpa using s₁.Γ one (rat_freeze l r)) (moving_of_rational this) (by rw [s.Γ m r, s₂.rat this])
    · exact mem a (s₁.rat (rat_of_coef (coef_frozen l m (ne k) r _))) (moving_of_le_vars n.le a) (by rw [s.Γ m r, (n.le k).2, s₂.Γ k (rat_freeze n.le r)])
  · obtain rfl | k := Finset.mem_insert.1 m
    · exact mem (moving_K_inf_T m p) (by simpa using s₁.K one p) (moving_of_rational (u _)) (by rw [s.K m p, s₂.rat (u _)])
    · exact mem (moving_K_inf_T m p) (s₁.rat (rat_frozen l m (ne k) ..)) (moving_of_le_vars n.le (moving_K_inf_T m p)) (by rw [s.K m p, (n.le k).2, s₂.K k p])

theorem moving_kernel_inf {ψ} (p : Profile ψ) : n.vars.Mov (F.K ψ ⊓ F.T w) := by simpa using Vars.moving_K_inf_T n.mem p
theorem moving_T₂ : n.vars.Mov (F.T w) := by simpa using Vars.moving_T n.mem

include n h o b

theorem sh_sections : n.vars.SubsheafClass (F.Γ A ⊓ (F.T w).pow ι) := by
  refine sh_of_const (n.vars.closed_moving.of_tendsto ((tendsto_approx ⟨alg_of_moving h, o⟩ b).inf_nhds tendsto_const_nhds) (long_smooth.mono fun q s => ?_)) (by in_class)
  rw [approx_inf, net_eq (F.on_T subset_rfl) (fun _ => F.on_K subset_rfl) fun _ => c.on_tr _ o]
  exact net_mem _ n.moving_T₂ (fun _ => n.moving_kernel_inf (s.profile.shift _)) fun _ => Class.inf _ (moving_shift (n.moving_new_vars h o) _) (Class.pow _ n.moving_T₂)

theorem ev_sections_eq (f : n.vars.Fits v) : n.vars.ev v (F.Γ A ⊓ (F.T w).pow ι) = V.ev v (F.Γ A) ⊓ (F.K (v F) ⊓ F.T (w + mass (v F))).pow ι := by
  have u (ψ w) := V.Rat.inf (rat_K n.disjoint ψ) (rat_of_coef (coef_T n.disjoint w))
  have k := f.mono (only_le n.mem)
  have e := k.ev_Γ (B := A) (Finset.mem_singleton_self F) (by rw [one_rat]; exact ⟨alg_of_moving h, o⟩)
  rw [show (only n.mem).w F = w by simp] at e
  rw [n.subst_eq f.ev (k.ev.congr (by simp)) ((f.mono n.le).ev.congr fun _ m _ _ => by rw [(n.le m).2]) (fun _ => u ..) (moving_of_subsheaf (n.sh_sections h o b)), e,
    PHom.map_inf _ (moving_of_subsheaf (subsheaf_sections_of_bundle n.disjoint h o b)) (moving_of_rational (Class.pow _ (u ..))), ev_rat (Class.pow _ (u ..))]

theorem ev_sections (f : n.vars.Fits v) (n' : V.New F (w + mass (v F))) :
    n.vars.ev v (F.Γ A ⊓ (F.T w).pow ι) = n'.vars.ev (Function.update v F 0) (F.Γ A ⊓ (F.T (w + mass (v F))).pow ι) ⊓ (F.K (v F)).pow ι := by
  have f' : n'.vars.Fits (Function.update v F 0) := by
    constructor <;> intro G m <;> obtain rfl | k := Finset.mem_insert.1 m
    exacts [by simp, by simpa [ne_of_mem_of_not_mem k n.notMem] using f.smooth m, by simpa using n'.lt, by simpa [ne_of_mem_of_not_mem k n.notMem] using f.lt m]
  rw [n.ev_sections_eq h o b f, n'.ev_sections_eq h o b f', ev_congr fun _ m => Function.update_of_ne (ne_of_mem_of_not_mem m n.notMem) 0 v]
  simp only [Function.update_self, F.K_zero, top_inf_eq, mass_zero, add_zero, pow_inf]; ac_rfl

theorem exc_thin_layer_le (l : A ≤ V.amb.pow ι) (p : 0 < η) : ∃ δ > 0, ∀ z β, Thin δ z β → ∀ {w} (n : V.New F w) v, n.vars.Fits v →
    exc (n.vars.ev v (F.Γ A ⊓ (F.T w).pow ι))
      ((F.K (v F + β) ⊓ F.T (w + mass (v F)) ⊓ V.ev v V.amb).pow ι ⊔ V.ev v (c.tr z A) ⊓ (F.K (v F) ⊓ F.T (w + mass (v F))).pow ι) ≤ η * mass β := by
  refine (Axis.values (F := F) ⟨alg_of_moving h, o⟩ p).imp fun δ ⟨p, k⟩ => ⟨p, fun z β t w n v f => le_trans ?_ (k z β t)⟩
  have off := On.compl V.on_sites_ambient n.disjoint.symm
  have const : c.C (V.amb.pow ι) := Class.pow _ (const_of_sh V.subsheaf_ambient)
  have a := n.moving_new_vars V.moving_ambient off; have K := n.moving_kernel_inf t.1.profile; have T := n.moving_T₂; have B := moving_shift (n.moving_new_vars h o) z
  have e := (n.vars.ev v).exc_apply_apply (Y := (F.K β ⊓ F.T w ⊓ V.amb).pow ι ⊔ c.tr z A ⊓ (F.T w).pow ι) (moving_of_subsheaf (n.sh_sections h o b)) (by in_class)
  have eK := f.ev_K n.mem t.1.profile; have eT := f.ev_T n.mem
  rw [vars_w, Function.update_self] at eK eT
  rw [PHom.map_sup _ (by in_class) (by in_class), PHom.map_pow _ (Class.inf _ K a), PHom.map_inf _ K a, PHom.map_inf _ B (Class.pow _ T), PHom.map_pow _ T, eK, eT,
    f.ev_extend n.le V.moving_ambient (n.on off), f.ev_extend n.le (moving_shift h z) (n.on (c.on_tr z o))] at e
  have i {Q : L.Sub Unit} (q : On F.sites Q) := (On.indep_compl q (c.on_tr z o)).symm
  have l₁ := (F.Γ.mono l).trans_eq (F.Γ_const const (Class.pow _ off))
  have l₂ := ((c.tr z).mono (alg_of_moving h) (c.alg_of_const const) l).trans_eq (c.tr_const const)
  rw [e, pow_inf, sup_comm, ← sup_inf_assoc_of_le _ (inf_le_of_left_le l₂), sup_comm, ← sup_inf_pow_eq (i (F.on_K subset_rfl)) (i (F.on_T subset_rfl))]
  grw [excess_inf_le₂, excess_eq_zero₂.2 (inf_le_of_left_le l₁), add_zero, excess_inf_right_le]

theorem tr_sections (f : n.vars.Fits x) (g : y.General) :
    n.vars.tr y x (F.Γ A ⊓ (F.T w).pow ι) = F.Γ (V.tr y x A) ⊓ (F.value y (x F) ⊓ F.T (w + mass (x F))).pow ι := by
  have d := n.disjoint
  have u : V.Rat ((F.value y (x F) ⊓ F.T (w + mass (x F))).pow ι) := ⟨by in_class, by in_class⟩
  have k := f.mono (only_le n.mem)
  have e := k.tr_Γ (B := A) g (Finset.mem_singleton_self F) (by rw [one_rat]; exact ⟨alg_of_moving h, o⟩)
  rw [show (only n.mem).w F = w by simp] at e
  rw [n.subst_eq (f.tr g) ((k.tr g).congr (by simp)) (((f.mono n.le).tr g).congr fun _ m _ _ => by rw [(n.le m).2]) (fun _ => ⟨by in_class, by in_class⟩)
    (moving_of_subsheaf (n.sh_sections h o b)), e, PHom.map_inf _ (moving_of_subsheaf (subsheaf_sections_of_bundle d h o b)) (moving_of_rational u), tr_rat u, (f.mono n.le).translate_sections_of_bundle d h o g b]

end New
end Vars
end GaussianFoundations.Points.Construction
