import Gln.GaussianModel.SteinbergForms.Descent.Transport.Towers.Grading

noncomputable section

namespace SteinbergForms.Descent.Transport
open GaussianFoundations Lin.Sub Cx SteinbergRankThree.Picard.Slices Triangles Finset Real

section
variable {C : Type*} [Triangles C] (σ : Angles C) {A E Q : C} {a b s t θ : ℝ}

theorem above_of (h : σ.above a E ≤ s) (l : a ≤ θ := by linarith [pi_gt_three]) : σ.above θ E ≤ s := (σ.above_anti E l).trans h
theorem below_of (h : σ.below a E ≤ s) (l : θ ≤ a := by linarith [pi_gt_three]) : σ.below θ E ≤ s := (σ.below_mono E l).trans h

variable {σ} (T : Tri A E Q) (θ)
include T

theorem above_mid (h : σ.above a A ≤ s) (k : σ.above b Q ≤ t) (l : a ≤ θ := by linarith [pi_gt_three]) (m : b ≤ θ := by linarith [pi_gt_three]) :
    σ.above θ E ≤ s + t := (σ.above_le T θ).trans (add_le_add (above_of σ h) (above_of σ k))

theorem below_mid (h : σ.below a A ≤ s) (k : σ.below b Q ≤ t) (l : θ ≤ a := by linarith [pi_gt_three]) (m : θ ≤ b := by linarith [pi_gt_three]) :
    σ.below θ E ≤ s + t := (σ.below_le T θ).trans (add_le_add (below_of σ h) (below_of σ k))

theorem above_cone (h : σ.above a A ≤ s) (k : σ.above b E ≤ t) (l : a - π ≤ θ := by linarith [pi_gt_three]) (m : b ≤ θ := by linarith [pi_gt_three]) :
    σ.above θ Q ≤ t + s := above_mid θ T.next k (b := a - π) (by rwa [σ.above_shift, sub_add_cancel])

theorem below_cone (h : σ.below a A ≤ s) (k : σ.below b E ≤ t) (l : θ ≤ a - π := by linarith [pi_gt_three]) (m : θ ≤ b := by linarith [pi_gt_three]) :
    σ.below θ Q ≤ t + s := below_mid θ T.next k (b := a - π) (by rwa [σ.below_shift, sub_add_cancel])

theorem below_fibre (h : σ.below a E ≤ s) (k : σ.below b Q ≤ t) (l : θ ≤ a := by linarith [pi_gt_three]) (m : θ ≤ b + π := by linarith [pi_gt_three]) :
    σ.below θ A ≤ t + s := below_mid θ T.prev (a := b + π) (by rwa [σ.below_unshift, add_sub_cancel_right]) h

end

section
variable {Ω : Lin} [Ranked Ω] {J : Type} [Preorder J] {P : J → Class Ω} (P₀ : J → Class Ω) (σ : Angles (QuasiIsoClass P)) (q : ℕ) (ψ s : ℝ)

structure Spanned (X : Cx Ω (J × ℕ)) : Prop where
  isIn : X.In (steps P₀)
  above : (atStep σ 0).above ψ (cl _ X) ≤ s
  below : (atStep σ 0).below ψ (cl _ X) ≤ s
  pieces : (total σ (q + 1)).above (ψ - π) (cl _ (gr X)) ≤ s
  last : (atStep σ q).above (ψ - 2) (cl _ X) ≤ s

structure IsTower {X H : Cx Ω (J × ℕ)} (p : X.Hom H) : Prop where
  isIn : H.In (steps P₀)
  onto : (total σ (q + 1)).above (ψ - 1 - π) (cl _ (grHom p).cone) ≤ s
  above : (total σ (q + 1)).above (ψ - π) (cl _ (gr H)) ≤ s
  below : (total σ (q + 1)).below (ψ - π) (cl _ (gr H)) ≤ s
  first : (atStep σ 0).mass (cl _ p.cone) ≤ s
  last : (atStep σ q).mass (cl _ H) ≤ s

structure IsGauge (ρ : ℤ → ∀ {A E : Cx Ω J}, A.Hom E → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  le (n) {A E : Cx Ω J} (f : A.Hom E) : A.In P → E.In P₀ → ρ n f ≤ C * (σ.mass (cl P A) + σ.mass (cl P E))
  square (n) {A E A' E' : Cx Ω J} (f : A.Hom E) (f' : A'.Hom E') (a : A.Hom A') (b : E.Hom E') (e) : ρ n f ≤ ρ n f' + ρ (n - 1) (a.coneMap b f f' e)
  comp (n) {A A' E : Cx Ω J} (f : A.Hom A') (g : A'.Hom E) (k : A.Hom E) : A.In P → A'.In P → E.In P₀ → Factors k f g →
    |ρ n k - ρ n g| ≤ C * σ.mass (cl P f.cone)

end

theorem Splitter.cl_leading {Ω : Lin} [Ranked Ω] {J : Type} [Preorder J] {P P₀ : J → Class Ω} {σ : Angles (QuasiIsoClass P)} {B C} {X H : Cx Ω (J × ℕ)}
    (sp : Splitter P₀ B C σ) (x₀ : X.In (steps P₀)) (y₀ : H.In (steps P₀)) (p : X.Hom H) (e) :
    cl (steps P) ((toLayer X B).coneMap (toLayer H B) (prevHom p) (layerHom B p) e).cone = cl _ ((grHom p).cone.cut B) := by
  have a {X : Cx Ω _} (x : X.In (steps P₀)) := isIn_cut ((isIn_prev (sp.isIn x)).cone (sp.isIn x) (up X)) fun _ => sp.left_mem _
  have b {X : Cx Ω _} (x : X.In (steps P₀)) := (isIn_prev (sp.isIn x)).cone (isIn_layer (sp.isIn x) sp.left_mem) (toLayer X B)
  rw [← cone_cut]
  exact ((cl_cone_right (isQuasi_inner (X := H) (B := B)) ((grHom p).cut B) _ (fun _ => by simp) (a x₀) (a y₀) (b y₀)).trans
    (cl_cone_left (isQuasi_inner (X := X) (B := B)) ((toLayer X B).coneMap (toLayer H B) (prevHom p) (layerHom B p) e) _ (factors_comp _ _) (a x₀) (b x₀) (b y₀))).symm

theorem exists_tower : ∃ K ≥ 1, ∀ {Ω : Lin} [Ranked Ω] {J : Type} [Preorder J] {P P₀ : J → Class Ω} {σ : Angles (QuasiIsoClass P)} {q ψ r s X},
    (∀ j, P₀ j ≤ P j) → CutsIn P₀ σ → r ∈ Set.Ioc 0 1 → 0 < s → r * (atStep σ 0).mass (cl _ X) ≤ s → Spanned P₀ σ q ψ (r * s) X →
      ∃ (H : _) (p : X.Hom H), IsTower P₀ σ q ψ (K * s) p := by
  obtain ⟨G, G0, gap⟩ := exists_gap.{1} one_pos
  obtain ⟨c, c0, K, K0, sector⟩ := exists_sector.{1} (w := 1) (by linarith [pi_gt_three])
  refine ⟨30 + 6 * G + 8 * (c * (1 + 6 * G) + 7 * K), by linarith [mul_pos c0 G0], fun {Ω _ J _ P P₀ σ q ψ r s X} le cuts hr pos small h => ?_⟩
  have r0 := hr.1
  have rs : r * s ≤ s := mul_le_of_le_one_left pos.le hr.2
  obtain ⟨H, p, g, m, -, hi, lo⟩ := exists_factor σ le cuts h.isIn .zero (.zero _ _) (ψ - 1 - π) (q + 1) (mul_pos r0 pos)
  have x : X.In (steps P) := h.isIn.mono fun _ => le _
  have y : H.In (steps P) := m.mono fun _ => le _
  have x' := isIn_prev x; have y' := isIn_prev y
  replace lo := below_fibre (ψ - 1) (tri g y .zero) (a := ψ) (s := 0) (by grw [← zero_eq_cl, Angles.below_le_mass, Angles.mass_zero]; simp) lo
  have onto := above_cone (ψ - 1 - π) (tri_square (up X) (up H) (prevHom p) p (by simp)) (above_prev_le σ (x.cone y p) q (ψ - 1 - π)) hi
  have top := above_mid (ψ - π) (tri (grHom p)) h.pieces onto
  have bot := below_cone (ψ - 1 - π) (tri (up H)) (below_prev_le σ y q (ψ - 1)) lo
  have a := (above_le_total σ _ _ q.lt_succ_self).trans hi
  have b := (below_le_total σ _ _ q.succ_pos).trans lo
  have last : (atStep σ q).mass (cl _ H) ≤ G * (3 * s) := by
    grw [gap _ (ψ - 2), above_mid (ψ - 2) (tri p) h.last a, below_le_total σ _ _ q.lt_succ_self, below_of _ lo]; gcongr G * ?_; linarith
  have first : (atStep σ 0).mass (cl _ p.cone) ≤ G * (3 * s) := by
    grw [gap _ (ψ - 1 - π), above_le_total σ _ _ q.succ_pos, hi, below_cone _ (tri p) h.below b]; gcongr G * ?_; linarith
  set τ := total σ (q + 1)
  set V := Triangles.shift.symm (cl (steps P) (gr H))
  have lin (t) : τ.lin t V ≤ (atStep σ 0).lin t (cl _ X) + 6 * G * s := by
    have k (ρ : Angles (QuasiIsoClass (steps P))) (E) : |ρ.lin t E| ≤ ρ.mass E := by
      grw [ρ.lin_eq, abs_mul, abs_sin_le_one, abs_norm, mul_one, ρ.norm_Z_le_mass]
    have := τ.lin_shift t V
    rw [Equiv.apply_symm_apply] at this
    linarith [τ.lin_add (tri (up H)) t, lin_prev σ y q t, (atStep σ 0).lin_add (tri p) t, neg_le_of_abs_le (k (atStep σ q) (cl _ H)),
      le_of_abs_le (k (atStep σ 0) (cl _ p.cone))]
  have top' : τ.above ψ V ≤ 4 * (r * s) := by rw [τ.above_unshift]; linarith
  have bot' : τ.below (ψ - 1) V ≤ 3 * s := by rw [τ.below_unshift]; linarith
  have mass : r * τ.mass V ≤ (c * (1 + 6 * G) + 7 * K) * s := by
    grw [sector τ (ψ - 1), sub_add_cancel, lin, top', bot', Angles.lin_eq, sin_le_one, Angles.norm_Z_le_mass, rs]
    linear_combination c * small + (6 * c * G + 7 * K) * rs
  have p₁ := mul_pos G0 pos
  have p₂ : 0 ≤ (c * (1 + 6 * G) + 7 * K) * s := by positivity
  refine ⟨H, p, m, by linarith, by linarith, ?_, by linarith, by linarith⟩
  rw [← Angles.below_unshift]
  linarith [below_le_lin τ ψ V hr, lin ψ, lin_le_wide (atStep σ 0) ψ (cl _ X) hr, (div_le_iff₀' r0).2 h.above, (div_le_iff₀' r0).2 h.below,
    (div_le_iff₀' r0).2 (top'.trans_eq (mul_left_comm ..))]

theorem exists_second : ∃ K > 0, ∀ {Ω : Lin} [Ranked Ω] {J : Type} [Preorder J] {P P₀ : J → Class Ω} {σ : Angles (QuasiIsoClass P)} {q ψ s B C X H X'}
    {p : X.Hom H} (f : Cx.Hom X' (layer X B)), Splitter P₀ B C σ → CutsIn P σ → 0 < s → Spanned P₀ σ q ψ s X → IsTower P₀ σ q ψ s p → X'.In (steps P) →
      (leading f).IsQuasi → (atStep σ 0).above ψ (cl _ X') ≤ s → (atStep σ 0).below ψ (cl _ X') ≤ s →
      (∀ t, (atStep σ 0).lin t (cl _ X') ≤ rk B * (atStep σ 0).lin t (cl _ X) + s) →
        ∃ (H' : _) (p' : X'.Hom H') (g : H'.Hom (layer H B)), H'.In (steps P) ∧ Factors ((layerHom B p).comp f) p' g ∧
          (total σ (q + 1)).mass (cl _ (leading g).cone) + (atStep σ q).mass (cl _ H') + (atStep σ 0).mass (cl _ p'.cone) ≤ K * s := by
  obtain ⟨c, c0, K, K0, sector⟩ := exists_sector.{1} (w := π - 1) (by linarith)
  refine ⟨3 * c + 23 * K, by positivity, fun {Ω _ J _ P P₀ σ q ψ s B C X H X' p} f sp cuts pos h t z quasi hi₀ lo₀ charge => ?_⟩
  have x := sp.isIn h.isIn; have y := sp.isIn t.isIn
  have x₁ := isIn_prev x; have y₁ := isIn_prev y; have z₁ := isIn_prev z
  have x₂ := isIn_layer x sp.left_mem; have y₂ := isIn_layer y sp.left_mem
  have x₃ := isIn_cut (x₁.cone x (up X)) fun _ => sp.left_mem _
  have y₃ := isIn_cut (y₁.cone y (up H)) fun _ => sp.left_mem _
  have gx := (isIn_prev h.isIn).cone h.isIn (up X); have gy := (isIn_prev t.isIn).cone t.isIn (up H)
  obtain ⟨H', p', g, w, e, hi, lo⟩ := exists_factor σ (fun _ => le_rfl) cuts z y₂ ((layerHom B p).comp f) (ψ - π) (q + 1) pos
  have w₁ := isIn_prev w
  have shrink (B : Ω.Sub Unit) {a : ℝ} (l : a ≤ s) : rk B * a ≤ s := by grw [l, rk_le_one B, one_mul]; simp
  have out : (total σ (q + 1)).below (ψ - π) (cl _ (ofLayer H B).cone) ≤ s := by
    rw [sp.cl_ofLayer t.isIn, (sp.symm.scaled gy _).below]; exact shrink _ t.below
  have lo₁ := below_mid (ψ - π) (tri_comp g (ofLayer H B) (full g) fun _ => by simp) lo out
  have lo₂ := below_cone (ψ - π - π) (tri_square (up H') (toLayer H B) (prevHom (full g)) g (by simp)) (below_prev_le σ (w.cone y (full g)) q (ψ - π)) lo
  have hi₁ := above_cone (ψ - π) (tri_square (up X') (up H') (prevHom p') p' (by simp)) (above_prev_le σ (z.cone w p') q (ψ - π)) hi
  let β := (toLayer X B).coneMap (toLayer H B) (prevHom p) (layerHom B p) (by simp)
  have hi₂ : (total σ (q + 1)).above (ψ - 1 - π) (cl _ (β.comp (leading f)).cone) ≤ s := by
    rw [cl_cone_left (P := steps P) quasi β _ (factors_comp _ _), sp.cl_leading h.isIn t.isIn p, (sp.scaled (gx.cone gy (grHom p)) _).above]
    exact shrink _ t.onto
  have e' {M : Type} [AddCommGroup M] (v : X'.ι → M) : g.mat.app (p'.mat.app v) = p.mat.app (f.mat.app v) := by simp [← e v]
  have hi₃ := above_cone (ψ - π - π + (π - 1)) (tri_comp (grHom p') (leading g) (β.comp (leading f)) fun _ => by simp [β, e']) hi₁ hi₂
  have lo₃ {j} (l : j < q + 1) : (atStep σ j).below ψ (cl _ H') ≤ s + (s + (atStep σ j).below ψ (cl _ H)) :=
    below_fibre ψ (tri g) (below_fibre ψ (tri (ofLayer H B)) (a := ψ) le_rfl ((below_le_total σ _ _ l).trans out)) ((below_le_total σ _ _ l).trans lo)
  have hi₄ : (total σ (q + 1)).above ψ (cl _ (gr X')) ≤ s := by
    rw [quasi.cl_eq (by cx_in) (by cx_in), sp.cl_toLayer h.isIn, (sp.scaled gx _).above]; exact shrink _ (above_of _ h.pieces)
  have hi₅ : (atStep σ q).above ψ (cl _ X') ≤ 2 * s := by linarith [above_prev σ z q ψ, (total σ (q + 1)).above_le (tri (up X')) ψ]
  set u := ψ + (π - 1) / 2 + π / 2 with hu
  have m₁ : (total σ (q + 1)).mass (cl _ (leading g).cone) ≤ c * (total σ (q + 1)).lin u (cl _ (leading g).cone) + K * (9 * s) := by
    grw [sector _ (ψ - π - π), show ψ - π - π + (π - 1) / 2 + π / 2 = u - π - π by linarith, Angles.lin_sub_pi, Angles.lin_sub_pi, neg_neg]
    gcongr _ + K * ?_; linarith
  have m₂ : (atStep σ q).mass (cl _ H') ≤ c * (atStep σ q).lin u (cl _ H') + K * (7 * s) := by
    grw [sector _ ψ, above_mid _ (tri p') hi₅ ((above_le_total σ _ _ q.lt_succ_self).trans hi), lo₃ q.lt_succ_self, Angles.below_le_mass, t.last]
    gcongr _ + K * ?_; linarith
  have m₃ : (atStep σ 0).mass (cl _ p'.cone) ≤ c * -(atStep σ 0).lin u (cl _ p'.cone) + K * (7 * s) := by
    grw [sector _ (ψ - π), show ψ - π + (π - 1) / 2 + π / 2 = u - π by linarith, Angles.lin_sub_pi, above_le_total σ _ _ q.succ_pos, above_of _ hi,
      below_cone _ (tri p') lo₀ (lo₃ q.succ_pos), Angles.below_le _ (tri p), h.below, Angles.below_le_mass, t.first]
    gcongr _ + K * ?_; linarith
  have sum : (total σ (q + 1)).lin u (cl _ (leading g).cone) + (atStep σ q).lin u (cl _ H') - (atStep σ 0).lin u (cl _ p'.cone) ≤ 3 * s := by
    have k (ρ : Angles (QuasiIsoClass (steps P))) (E) : |ρ.lin u E| ≤ ρ.mass E := by
      grw [ρ.lin_eq, abs_mul, abs_sin_le_one, abs_norm, mul_one, ρ.norm_Z_le_mass]
    have a := (total σ (q + 1)).lin_add (tri (leading g)) u
    have b : (total σ (q + 1)).lin u (cl _ (gr H)) = (atStep σ q).lin u (cl _ H) - (atStep σ 0).lin u (cl _ H) := by
      linarith [(total σ (q + 1)).lin_add (tri (up H)) u, lin_prev σ y q u]
    rw [sp.cl_toLayer t.isIn, (sp.scaled gy _).lin, b, (atStep σ 0).lin_add (tri p)] at a
    linarith [(total σ (q + 1)).lin_add (tri (up H')) u, lin_prev σ w q u, (atStep σ 0).lin_add (tri p') u, charge u,
      shrink B ((le_abs_self _).trans ((k ..).trans t.last)), shrink B ((neg_le_abs _).trans ((k ..).trans t.first))]
  exact ⟨H', p', g, w, e, by linear_combination m₁ + m₂ + m₃ + c * sum⟩

theorem IsGauge.le_sum {Ω : Lin} [Ranked Ω] {J : Type} [Preorder J] {P P₀ : J → Class Ω} {σ : Angles (QuasiIsoClass P)} {B C X H X' H' ρ D} (gauge : IsGauge P₀ σ ρ D)
    (sp : Splitter P₀ B C σ) {p : Cx.Hom X H} {f : Cx.Hom X' (layer X B)} {p' : X'.Hom H'} {g} (e : Factors ((layerHom B p).comp f) p' g)
    (x₀ : X.In (steps P₀)) (y₀ : H.In (steps P₀)) (z : X'.In (steps P)) (w : H'.In (steps P)) (q n) :
    ρ n (faceHom (full f) 0) ≤ ∑ j ∈ range (q + 1), ρ (n - 1) (ofCut (face (gr H) j) B) + D * ((total σ (q + 1)).mass (cl _ (leading g).cone) +
      (atStep σ q).mass (cl _ H') + (atStep σ 0).mass (cl _ p'.cone) + (atStep σ q).mass (cl _ H) + (atStep σ 0).mass (cl _ p.cone)) := by
  have x := sp.isIn x₀; have y := sp.isIn y₀; have gy := (isIn_prev y₀).cone y₀ (up H)
  have y₁ := isIn_prev y; have w₁ := isIn_prev w; have y₂ := isIn_layer y sp.left_mem
  have y₃ := isIn_cut (y₁.cone y (up H)) fun _ => sp.left_mem _
  have e' {M : Type} [AddCommGroup M] (v : X'.ι → M) : g.mat.app (p'.mat.app v) = p.mat.app (f.mat.app v) := by simp [← e v]
  have F {P : J → Class Ω} {X : Cx Ω (J × ℕ)} (x : X.In (steps P)) (j) : (face X j).In P := fun n S => x n (S, j)
  have M {X : Cx Ω (J × ℕ)} (x : X.In (steps P)) (j) : σ.mass (cl P (face X j)) = (atStep σ j).mass (cl _ X) := by rw [(scaled_atStep σ x j).mass, one_mul]
  have first : ρ n (faceHom (full f) 0) ≤ ρ n (faceHom (full g) 0) + D * ((atStep σ 0).mass (cl _ p'.cone) + (atStep σ 0).mass (cl _ p.cone)) := by
    rw [← M (z.cone w p'), ← M (x.cone y p)]
    exact (gauge.square n (faceHom (full f) 0) (faceHom (full g) 0) (faceHom p' 0) (faceHom p 0) fun v => (e' v).symm).trans
      (add_le_add_right (gauge.le _ _ (F (z.cone w p') 0) (F (x₀.cone y₀ p) 0)) _)
  have last := gauge.le n (faceHom (full g) q) (F w q) (F y₀ q)
  rw [M w, M y] at last
  have step (j) : ρ n (faceHom (full g) (j - 1)) ≤
      ρ n (faceHom (full g) j) + ρ (n - 1) (ofCut (face (gr H) j) B) + D * (atStep σ j).mass (cl _ (leading g).cone) := by
    have a : ρ n (faceHom (full g) (j - 1)) ≤ _ + ρ (n - 1) (faceHom (grHom (full g)) j) :=
      gauge.square n (faceHom (prevHom (full g)) j) (faceHom (full g) j) (faceHom (up H') j) (faceHom (up H) j) (by simp)
    have b : _ ≤ D * σ.mass (cl P (face (leading g).cone j)) := gauge.comp (n - 1) (faceHom (leading g) j) (faceHom (outer H B) j)
      (faceHom (grHom (full g)) j) (F (by cx_in) j) (F (by cx_in) j) (F gy j) fun _ => by simp
    have c : |ρ (n - 1) (ofCut (face (gr H) j) B) - _| ≤ D * σ.mass (cl P (face (inner H B).cone j)) :=
      gauge.comp (n - 1) (faceHom (inner H B) j) (faceHom (outer H B) j) (ofCut (face (gr H) j) B) (F y₃ j) (F (by cx_in) j) (F gy j) fun _ => by simp
    rw [M (by cx_in)] at b c
    rw [cl_cone_eq_zero isQuasi_inner, Angles.mass_zero] at c
    linarith [le_of_abs_le b, neg_le_of_abs_le c]
  have := sum_le_sum (s := range (q + 1)) fun j _ => step j
  simp only [sum_add_distrib, ← mul_sum, ← total_mass, sum_pred (fun j => ρ n (faceHom (full g) j))] at this
  linear_combination first + last + this

end SteinbergForms.Descent.Transport
