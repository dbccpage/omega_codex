import Gln.GaussianModel.RationalPoints.SquareVolumes.HodgeInequality
import Gln.GaussianModel.RationalPoints.SquareVolumes.ExactGermProducts

noncomputable section
namespace GaussianFoundations.Points.Square
open Lin.Sub Filter Topology Herm Rules Sum
open Point hiding push
variable {k : Type} [Field k] [Ground k] {I ι κ σ τ : Type} [Finite ι] [Finite κ] [Fintype σ] [Fintype τ] {L L' : Lin} [World L] [World L'] [Sheaves L]
  [Places L] [Module k L.M] [Scalars k L] [Module k L'.M] [Scalars k L'] {Z : Flow} {c : Curve L Z} [c.C.toClass.HasScalars k] {Λ : Flat c L'}
  [Λ.emb.KeepsScalars k] {P : σ → Point k L'} {Q : τ → Point k L'} {ψ : Z → ℝ} {N : Herm (σ ⊕ τ)} {l : Filter I} {F : I → Axis c}

theorem mix_inf_pow {μ : Type} [Finite μ] (f : Matrix (ι × κ) μ k) {X : L'.Sub ι} {Y : L'.Sub κ} {K : L'.Sub Unit} (i : Indep X Y) (j : Indep K Y) :
    K.pow μ ⊓ ((X ⊓ K.pow ι).tens ⊤ ⊔ (K.pow ι).tens Y).scalarComap f = mix f X Y ⊓ K.pow μ := by
  have t (X : L'.Sub ι) : X.tens (⊤ : L'.Sub κ) = X.left κ := by ext; simp
  have e := layer_tens_inf (X := X) (X' := K.pow ι) (Y := ⊤) (by simp) i (by simp) (by indep) le_top
  have l : (X ⊓ K.pow ι).left κ ≤ (K.pow ι).left κ := fun _ h => mem_left.2 fun _ => (mem_left.1 h _).2
  simp only [t, sup_comm (Y.right ι)] at e ⊢
  rw [tens, inf_comm (left ..), ← sup_inf_assoc_of_le _ l, e, inf_assoc, inf_of_le_right (le_sup_left (b := Y.right ι))]
  exact Lin.Sub.ext fun x => ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, mem_left.2 fun _ => mem_pow.2 fun _ => mem_pow.1 (pow_le_scalarComap f K h.2) _⟩⟩

theorem Sharps.rk_ht (h : Sharps Λ P) {E : (σ → M k) → Submodule k (ι → k)} (b : Subbundle E) {N} (e : Vect.of E = .L k (-N)) :
    rk (Point.pi P E) = 1 ∧ ht (Point.pi P E) = degree P N := by
  simpa using of_h0 (w := 1) (r := 1) (a := degree P N) (h.bundle_pi E) ((eventually_ge_atTop (degree P N)).frequently.mono (by simp [h.h0_eq b e]))

variable [c.Spectral] [c.spectrum.Growth] (s : Smooth ψ)
include s

theorem Sharps.eventually_ht (h : Sharps Λ P) (o : Wide P l F) (E : (σ → M k) → Submodule k (ι → k)) : ∀ᶠ i in l,
    (F i).width * rk (Λ.Γ (F i) (Point.pi P E) ⊓ (Λ.emb ((F i).K ψ)).pow ι) = ((F i).width - mass ψ) * rk (Point.pi P E) - ht (Point.pi P E) ∧
    (F i).width * ht (Λ.Γ (F i) (Point.pi P E) ⊓ (Λ.emb ((F i).K ψ)).pow ι) =
      (((F i).width - mass ψ) * rk (Point.pi P E) - ht (Point.pi P E)) * comass ψ + c.spectrum.energy ψ * rk (Point.pi P E) :=
  let ⟨a, g⟩ := h.slopes E
  let ⟨w, e⟩ := exists_ht_Γ_K ι Λ s a
  (o.tendsto.eventually_ge_atTop w).mono fun i l => (e _ _ l (h.off (o.on i) E) g).2.imp_right And.left

theorem Sharps.exactGerm (h : Sharps Λ P) (o : Wide P l F) :
    ExactGerm l (fun E i => Λ.Γ (F i) (Point.pi P E) ⊓ (Λ.emb ((F i).K ψ)).pow _) fun i => Λ.emb ((F i).K ψ) := by
  have u (i) := Λ.emb.bdl_iff.2 ((F i).bundle_kernel s)
  refine ⟨u, fun E i => Bdl.inf (Λ.C_le_neutral (Λ.const_Γ ..)).1 (Bdl.pow (u i)), by simp, fun f _ _ _ a b c e => ?_, fun f E E' a b e => ?_⟩
  · simp only [LPoint.inter _ f a b c e, Λ.Γ_inf, Λ.Sections_scalarComap, inf_right_comm _ (scalarComap ..)]
    exact funext fun i => Lin.Sub.ext fun x => and_congr_right fun m => (and_iff_left (pow_le_scalarComap f _ m.2)).symm
  obtain ⟨w, q⟩ := h.exists_scalarMap_eq_sections s.profile f a b e
  filter_upwards [o.tendsto.eventually_ge_atTop w, h.eventually_ht s o E, h.eventually_ht s o E', h.eventually_ht s o fun p => E p ⊓ LinearMap.ker (actₗ k f)] with i l x y z
  refine ⟨q _ l (o.on i), mul_left_cancel₀ (F i).width_pos.ne' ?_⟩
  rw [(Point.pi P).ker_eq f a (a.ker b f e) (by simp)] at z
  simp only [Λ.Γ_inf, Λ.Sections_scalarComap, Lax.map_bot] at z
  have v := rk_kexact f (Point.pi P E)
  rw [← LPoint.image _ f a b e] at v
  rw [loss, q _ l (o.on i), inf_right_comm]
  linear_combination x.2 - y.2 - z.2 - (((F i).width - mass ψ) * comass ψ + c.spectrum.energy ψ) * v - comass ψ * h.ht_exact f a b e

variable (Λ P Q ψ) in
abbrev Model.cut (m : Model k N) (F : Axis c) : L'.Sub m.μ := m.V Λ P Q F ⊓ (Λ.emb (F.K ψ)).pow m.μ

variable (h : Sharps Λ (Sum.elim P Q))
include h

theorem Sharps.bundle_cut (m : Model k N) (F : Axis c) : Bdl (m.cut Λ P Q ψ F) :=
  Bdl.inf (mix_mem _ (Λ.C_le_neutral (Λ.const_Γ ..)).1 (h.right.bundle_pi _)) (Bdl.pow (Λ.emb.bdl_iff.2 (F.bundle_kernel s)))

theorem Sharps.exists_point (o : Wide (Sum.elim P Q) l F) : ∃ R : LPoint ((σ → M k) × (τ → M k)) (Germs l (Sheaf.Core.lin L')),
    (∀ {ι κ : Type} [Finite ι] [Finite κ] (E : (σ → M k) → Submodule k (ι → k)) (E' : (τ → M k) → Submodule k (κ → k)) (i),
      Indep (Λ.Γ (F i) (Point.pi P E) ⊓ (Λ.emb ((F i).K ψ)).pow ι) (Point.pi Q E')) ∧
    (∀ {ι κ : Type} [Finite ι] [Finite κ] {E : (σ → M k) → Submodule k (ι → k)} {E' : (τ → M k) → Submodule k (κ → k)}, Subbundle E → Subbundle E' →
      R (fun p => tensor (E p.1) (E' p.2)) = auxiliaryTransform l fun i => (Λ.Γ (F i) (Point.pi P E) ⊓ (Λ.emb ((F i).K ψ)).pow ι).tens (Point.pi Q E')) ∧
    ∀ {N} (m : Model k N), R (fun p => m.E (Sum.elim p.1 p.2)) = auxiliaryTransform l fun i => m.cut Λ P Q ψ (F i) := by
  have o' : Wide P l F := ⟨o.tendsto, fun i j => o.on i (inl j)⟩
  have g := h.left.exactGerm s o'
  have on {ι : Type} [Finite ι] (E : (τ → M k) → Submodule k (ι → k)) (i) := h.right.on (fun j => o.on i (inr j)) E
  have d {ι κ : Type} [Finite ι] [Finite κ] (E : (σ → M k) → Submodule k (ι → k)) (E' : (τ → M k) → Submodule k (κ → k)) (i) :=
    indep_Γ (Λ := Λ) (on E' i) (separate_pi h.left.on_distinct_sites.joint h.right.on_distinct_sites.joint (fun j l => @h.on_distinct_sites (inl j) (inr l) inl_ne_inr) E E')
  have d' {κ : Type} [Finite κ] (E' : (τ → M k) → Submodule k (κ → k)) (i) : Indep (Λ.emb ((F i).K ψ)) (Point.pi Q E') :=
    ⟨_, Λ.emb.on_iff.2 ((F i).on_K le_rfl), on E' i⟩
  obtain ⟨R, t, p⟩ := g.exists_prod (T := fun E _ => Point.pi Q E) ⟨fun _ => Bdl.top, fun E _ => h.right.bundle_pi E, by simp,
    fun f _ _ _ a b c e => funext fun _ => LPoint.inter _ f a b c e, fun f _ _ a b e => .of_forall fun _ =>
      ⟨(LPoint.image _ f a b e).symm, (Sharp.exact_pi (fun j => (h.right.sharp j).toSharp) h.right.on_distinct_sites).loss_eq f a b e⟩⟩
    fun E E' i => (d E E' i).inf_left ((GaussianFoundations.Apart _).pow (d' E' i))
  refine ⟨R, fun E E' i => (d E E' i).inf_left ((GaussianFoundations.Apart _).pow (d' E' i)), t, fun m => ?_⟩
  rw [p ⟨m.ι, m.κ, m.E₁, m.E₂, m.f, m.bundle₁, m.bundle₂, m.mem⟩ (m.bundle.comp _ morphism_elim) fun _ => inf_le_right]
  simp only [mix_inf_pow m.f (d ..) (d' ..)]

theorem Sharps.exists_polynomials (o : Wide (Sum.elim P Q) l F) : ∃ χ : Herm (σ ⊕ τ) → Germ l ℝ × Germ l ℝ, Determinantal χ ∧
    (∀ {N} (m : Model k N), χ N = (↑fun i => (F i).width * rk (m.cut Λ P Q ψ (F i)), ↑fun i => (F i).width * ht (m.cut Λ P Q ψ (F i)))) ∧
    ∀ {N N'}, Effective N → Effective N' → χ (push inl N + push inr N') =
      (↑fun i => (F i).width - mass ψ - degree P N, ↑fun i => ((F i).width - mass ψ - degree P N) * (comass ψ + degree Q N') + c.spectrum.energy ψ) := by
  have o' : Wide P l F := ⟨o.tendsto, fun i j => o.on i (inl j)⟩
  have g := h.left.exactGerm s o'
  obtain ⟨R, d, t, p⟩ := h.exists_point s o
  obtain ⟨R', r⟩ : ∃ R' : LPoint (σ ⊕ τ → M k) _, ∀ {ι : Type} [Finite ι] {E : _ → Submodule k (ι → k)}, Subbundle E → R' E = R fun p => E (Sum.elim p.1 p.2) :=
    ⟨R.map _ morphism_elim, R.map_apply _⟩
  obtain ⟨χ, a, -, e⟩ := Vect.exists_adds (fun E => numbers (R' E)) fun f K E F b h h' e q => by rw [R'.ker_eq f h b q, R'.image f h h' e, ← numbers_exact]
  refine ⟨fun N => (widths l F, widths l F) * χ (.L k (-N)), a.determinantal.comp_neg.map (.mulLeft _), fun m => ?_, fun {N N'} n n' => ?_⟩ <;> beta_reduce
  · rw [← m.of_eq, e m.bundle, r m.bundle, p m, numbers_sheafGerm fun i => h.bundle_cut s m (F i)]; rfl
  obtain ⟨ι, _, E, b, q⟩ := Vect.exists_sub k n
  obtain ⟨κ, _, E', b', q'⟩ := Vect.exists_sub k n'
  have u := b.comp fun (p : σ ⊕ τ → M k) j => p (inl j)
  have u' := b'.comp fun (p : σ ⊕ τ → M k) j => p (inr j)
  rw [neg_add, Vect.L_add, ← of_comp b q, ← of_comp b' q', ← Vect.of_tensor u u', e (u.tensor u'), r (u.tensor u')]
  simp only [elim_inl, elim_inr]
  rw [t b b', numbers_sheafGerm fun i => Bdl.tens (g.isBundleGerm E i) (h.right.bundle_pi E')]
  refine Prod.ext ?_ ?_ <;> refine Germ.coe_eq.2 ((h.left.eventually_ht s o' E).mono fun i x => ?_)
  all_goals
    have j := d E E' i
    simp only [Pi.mul_apply, rk_tens j, ht_tens (g.isBundleGerm E i) (h.right.bundle_pi E') j, h.left.rk_ht b q, h.right.rk_ht b' q'] at x ⊢
  · linarith
  · linear_combination x.2 + degree Q N' * x.1

theorem Sharps.exists_ht_cut (compact : HasCompactSupport ψ) (p : ∀ j, Λ.Continuous (P j)) (q : ∀ j, Λ.Continuous (Q j)) (m : Model k N) :
    ∃ w, ∀ F : Axis c, w ≤ F.width → (∀ j, On F.sitesᶜ (Sum.elim P Q j line)) →
      F.width * rk (m.cut Λ P Q ψ F) = F.width - mass ψ - degree P (block inl N) ∧ F.width * ht (m.cut Λ P Q ψ F) =
        (F.width - mass ψ - degree P (block inl N)) * (comass ψ + degree Q (block inr N)) + defect Λ P Q ψ fun j l => N (inl j) (inr l) := by
  by_contra! n
  choose F x o n using n
  have t : Tendsto (fun i => (F i).width) atTop atTop := tendsto_atTop_mono x tendsto_id
  obtain ⟨χ, d, e, z⟩ := h.exists_polynomials s ⟨t, o⟩
  have z (n : ℕ) := z (Effective.one.nsmul n) (Effective.one.nsmul n)
  have rank {N} (m : Model k N) : ∀ᶠ i in atTop, (F i).width * rk (m.cut Λ P Q ψ (F i)) = (F i).width - mass ψ - degree P (block inl N) := by
    have d := (determinantal_coe (l := atTop) (χ := fun (N : Herm (σ ⊕ τ)) i => (F i).width - mass ψ - degree P (block inl N))
      fun i N a => by simp only [map_add, map_sub, two_smul]; ring).sub (d.map (.fst ..))
    refine Germ.coe_eq.1 ((congrArg Prod.fst (e m)).symm.trans (sub_eq_zero.1 (d.eq_zero (fun N n => ?_) (fun n => ?_) N)).symm)
    · obtain ⟨m⟩ := nonempty_model k n
      rw [e m, sub_nonneg]
      refine (t.eventually_ge_atTop (mass ψ + degree P (block inl N))).mono fun i l => ?_
      simpa using (m.rk_le h (o i) s.profile le_rfl).trans_eq (max_eq_left (by linarith))
    · rw [smul_one_eq, z, sub_nonpos]; exact Eventually.of_forall (by simp)
  have d := (determinantal_coe (l := atTop) (χ := fun (N : Herm (σ ⊕ τ)) i => ((F i).width - mass ψ - degree P (block inl N)) *
    (comass ψ + degree Q (block inr N)) + defect Λ P Q ψ fun j l => N (inl j) (inr l)) fun i N a => by
      have := h.isCorner.1 N a
      simp only [h.corner_eq, defect, cross, map_add, map_sub, two_smul, Herm.add_apply, Herm.sub_apply, add_mul, sub_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Complex.add_re, Complex.sub_re] at this ⊢
      linarith).sub (d.map (.snd ..))
  refine ((rank m).and (Germ.coe_eq.1 ((congrArg Prod.snd (e m)).symm.trans (sub_eq_zero.1 (d.eq_zero (fun N n => ?_) (fun n => ?_) N)).symm))).exists.elim
    fun i h => n i h.1 h.2
  · obtain ⟨m⟩ := nonempty_model k n
    obtain ⟨w, le⟩ := h.exists_loss p q s compact m
    rw [e m, sub_nonneg]
    refine ((t.eventually_ge_atTop w).and (rank m)).mono fun i ⟨l, r⟩ =>
      le_of_tendsto_of_frequently ((tendsto_sub_h0 (h.bundle_cut s m (F i))).const_mul (F i).width) (frequently_atTop.2 fun t => ?_)
    obtain ⟨G, x, o', d⟩ := exists_axis c (Sum.elim P Q) (F i).countable (max t w)
    exact ⟨G.width, le_of_max_le_left x, by linear_combination le _ G ⟨o i, o', d⟩ l (le_of_max_le_right x) + G.width * r⟩
  · rw [smul_one_eq, z, sub_nonpos]; exact Eventually.of_forall (by simp [defect, cross, index])

end GaussianFoundations.Points.Square
