import Gln.GaussianModel.RankTwo.Automorphic.Adelic.Ring

noncomputable section
namespace Automorphic
open NumberField IsDedekindDomain GaussianFoundations.Ideles RankTwoForms.Statement
open Filter hiding map map_mul map_inv map_one
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)

section Ring
variable {R R' : Type} [CommRing R] [CommRing R'] (a b c d : Rˣ) (x : R)

@[simp] theorem coe_diagonalGL : (diagonalGL a d).1 = !![a.1, 0; 0, d.1] := rfl
@[simp] theorem diagonalGL_one : diagonalGL (1 : Rˣ) 1 = 1 := Units.ext Matrix.one_fin_two.symm
theorem diagonalGL_mul : diagonalGL a b * diagonalGL c d = diagonalGL (a * c) (b * d) := by ext : 1; simp
theorem diagonalGL_inv : (diagonalGL a d)⁻¹ = diagonalGL a⁻¹ d⁻¹ := rfl

theorem diagonalGL_mul_upper : diagonalGL a d * upperRightHom x = upperRightHom ((a * d⁻¹ : Rˣ) * x) * diagonalGL a d :=
  Units.ext (by simp [mul_right_comm _ x])

theorem diagonalGL_comm (g : GL (Fin 2) R) : diagonalGL a a * g = g * diagonalGL a a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, mul_comm]

@[simp] theorem map_diagonalGL (f : R →+* R') : map f (diagonalGL a d) = diagonalGL (a.map f) (d.map f) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem map_upper (f : R →+* R') : map f (upperRightHom x) = upperRightHom (f x) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[fun_prop] theorem continuous_diagonalGL [TopologicalSpace R] {X : Type} [TopologicalSpace X] {a d : X → Rˣ} (p : Continuous a) (q : Continuous d) :
    Continuous fun x => diagonalGL (a x) (d x) := by
  obtain ⟨⟨_, _⟩, _, _⟩ := And.intro (Units.continuous_iff.1 p) (Units.continuous_iff.1 q)
  refine Units.continuous_iff.2 ⟨?_, ?_⟩ <;> refine continuous_matrix fun i j => ?_ <;> fin_cases i <;> fin_cases j <;>
    first | assumption | exact continuous_const (y := (0 : R))

end Ring

abbrev GA (F : Type) [Field F] [NumberField F] := GL (Fin 2) (Adele F)

variable {F : Type} [Field F] [NumberField F] {v w : Place F} {𝔪 𝔫 : Ideal (𝓞 F)} {g h : GA F}

abbrev GAt (v : Place F) := GL (Fin 2) (v.adicCompletion F)

theorem GA.ext (a : map arch g = map arch h) (b : ∀ v, map (ev v) g = map (ev v) h) : g = h :=
  Units.ext (Matrix.ext fun i j => Adele.ext congr(($a).1 i j) fun v => congr(($(b v)).1 i j))

theorem GA.ext_at (v : Place F) (a : map arch g = map arch h) (b : map (ev v) g = map (ev v) h) (c : ∀ w ≠ v, map (ev w) g = map (ev w) h) : g = h :=
  GA.ext a fun w => (eq_or_ne w v).elim (· ▸ b) (c w)

theorem norm_entry_sub_one {A : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)} {i j} : ‖(A - 1) i j‖ ≤ 1 ↔ ‖A i j‖ ≤ 1 := by
  simp only [← mem_integers, Matrix.sub_apply, sub_eq_add_neg (A i j)]
  exact add_mem_cancel_right (neg_mem (by rw [Matrix.one_apply]; split <;> simp))

theorem norm_entry_mul {A B : Matrix (Fin 2) (Fin 2) (v.adicCompletion F)} {r : ℝ} (a : ∀ i j, ‖A i j‖ ≤ 1) (b : ∀ i j, ‖B i j‖ ≤ r) (i j) :
    ‖(A * B) i j‖ ≤ r :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty (f := fun k => A i k * B k j) Finset.univ_nonempty fun k _ => by grw [norm_mul, a, one_mul, b]

def localLevel (v : Place F) (𝔫 : Ideal (𝓞 F)) : Subgroup (GAt v) :=
  Submonoid.units {
    carrier := {A | ∀ i j, ‖(A - 1) i j‖ ≤ absAt v 𝔫}
    one_mem' := by simpa using (absAt_pos v 𝔫).le
    mul_mem' {A B} a b i j := by
      rw [show A * B - 1 = A * (B - 1) + (A - 1) by noncomm_ring]
      exact (IsUltrametricDist.norm_add_le_max ..).trans
        (max_le (norm_entry_mul (fun i j => norm_entry_sub_one.1 ((a i j).trans (absAt_le_one ..))) b i j) (a i j)) }

theorem mem_localLevel {k : GAt v} : k ∈ localLevel v 𝔫 ↔ (∀ i j, ‖(k.1 - 1) i j‖ ≤ absAt v 𝔫) ∧ ∀ i j, ‖(k⁻¹.1 - 1) i j‖ ≤ absAt v 𝔫 := .rfl

theorem mem_localLevel_top {k : GAt v} : k ∈ localLevel v ⊤ ↔ (∀ i j, ‖k.1 i j‖ ≤ 1) ∧ ∀ i j, ‖k⁻¹.1 i j‖ ≤ 1 := by
  simp only [mem_localLevel, absAt_top, norm_entry_sub_one]

theorem localLevel_mono (h : absAt v 𝔪 ≤ absAt v 𝔫) : localLevel v 𝔪 ≤ localLevel v 𝔫 :=
  fun _ m => ⟨fun i j => (m.1 i j).trans h, fun i j => (m.2 i j).trans h⟩

theorem localLevel_eq_top (h : absAt v 𝔫 = 1) : localLevel v 𝔫 = localLevel v ⊤ := by ext; simp only [mem_localLevel, h, absAt_top]

theorem upper_mem_localLevel {x : v.adicCompletion F} (h : ‖x‖ ≤ absAt v 𝔫) : upperRightHom x ∈ localLevel v 𝔫 := by
  simp [mem_localLevel, h, (absAt_pos v 𝔫).le]

theorem eventually_localLevel (g : GA F) (𝔫) : ∀ᶠ v in cofinite, map (ev v) g ∈ localLevel v 𝔫 := by
  have (g : GA F) := eventually_all.2 fun i => eventually_all.2 fun j => eventually_norm_le (g.1 i j)
  filter_upwards [this g, this g⁻¹, eventually_absAt 𝔫] with v a b c
  rw [localLevel_eq_top c]; exact mem_localLevel_top.2 ⟨a, b⟩

theorem GA.exists (y : GL (Fin 2) (mixedSpace F)) (z : ∀ v : Place F, GAt v) (h : ∀ᶠ v in cofinite, z v ∈ localLevel v ⊤) :
    ∃ g : GA F, map arch g = y ∧ ∀ v, map (ev v) g = z v := by
  let A := Matrix.of fun i j => mkAdele (y.1 i j) (fun v => (z v).1 i j) (h.mono fun _ m => (mem_localLevel_top.1 m).1 i j)
  let B := Matrix.of fun i j => mkAdele (y⁻¹.1 i j) (fun v => (z v)⁻¹.1 i j) (h.mono fun _ m => (mem_localLevel_top.1 m).2 i j)
  have : A * B = 1 := Matrix.ext fun i j => Adele.ext
    (by simpa [A, B, Matrix.mul_apply, Matrix.one_apply] using congr($(y.mul_inv) i j))
    fun v => by simpa [A, B, Matrix.mul_apply, Matrix.one_apply] using congr($((z v).mul_inv) i j)
  exact ⟨⟨A, B, this, mul_eq_one_comm.1 this⟩, Units.ext (Matrix.ext fun _ _ => by simp [A]), fun _ => Units.ext rfl⟩

def archGL : GL (Fin 2) (mixedSpace F) →* GA F :=
  have h (y) := GA.exists (F := F) y (fun _ => 1) (.of_forall fun _ => one_mem _)
  .mk' (fun y => (h y).choose) fun _ _ => by apply GA.ext <;> simp [(h _).choose_spec]

@[simp] theorem arch_archGL (y) : map arch (archGL (F := F) y) = y := (GA.exists y _ (.of_forall fun _ => one_mem _)).choose_spec.1
@[simp] theorem ev_archGL (y) : map (ev v) (archGL y) = 1 := (GA.exists y _ (.of_forall fun _ => one_mem _)).choose_spec.2 v

theorem exists_localGL (v : Place F) : ∃ ι : GAt v →* GA F, ∀ k, map arch (ι k) = 1 ∧ map (ev v) (ι k) = k ∧ ∀ w ≠ v, map (ev w) (ι k) = 1 := by
  classical
  choose ι a b using fun k => GA.exists 1 (Pi.mulSingle v k) ((eventually_cofinite_ne v).mono fun w n => by simp [n])
  exact ⟨.mk' ι fun _ _ => by apply GA.ext_at v <;> simp +contextual [a, b], by simp +contextual [a, b]⟩

def localGL (v : Place F) : GAt v →* GA F := (exists_localGL v).choose

@[simp] theorem arch_localGL (k) : map arch (localGL v k) = 1 := ((exists_localGL v).choose_spec k).1
@[simp] theorem ev_localGL (k) : map (ev v) (localGL v k) = k := ((exists_localGL v).choose_spec k).2.1
@[simp] theorem ev_localGL_ne (h : w ≠ v) (k) : map (ev w) (localGL v k) = 1 := ((exists_localGL v).choose_spec k).2.2 w h

theorem localGL_comm (h : map (ev v) g = 1) (k) : localGL v k * g = g * localGL v k := by apply GA.ext_at v <;> simp +contextual [h]
theorem archGL_comm (h : map arch g = 1) (y) : archGL y * g = g * archGL y := by apply GA.ext <;> simp [h]

theorem localGL_upper (x) : localGL v (upperRightHom x) = upperRightHom (adeleAt v x) := by
  apply GA.ext_at v <;> simp +contextual [map_upper, -Matrix.GeneralLinearGroup.upperRightHom_apply]

theorem localGL_diagonal (a d) : localGL v (diagonalGL a d) = diagonalGL (atFin v a) (atFin v d) := by
  have p (u) : (atFin v u).map (arch (K := F) : Adele F →* mixedSpace F) = 1 := Units.ext (arch_atFin u)
  have q (w) (x : Idele F) : x.map (ev w : Adele F →* w.adicCompletion F) = fin w x := rfl
  apply GA.ext_at v <;> simp +contextual [p, q, fin_ne]

theorem archGL_upper (x : mixedSpace F) : archGL (upperRightHom x) = upperRightHom (withArch x 0) := by
  apply GA.ext <;> simp [map_upper, -Matrix.GeneralLinearGroup.upperRightHom_apply]

theorem archGL_diagonal (a d : (mixedSpace F)ˣ) : archGL (diagonalGL a d) = diagonalGL (archIdele a) (archIdele d) := by
  have p (u) : (archIdele u).map (arch (K := F) : Adele F →* mixedSpace F) = u := Units.ext (arch_archIdele u)
  have q (w) (x : Idele F) : x.map (ev w : Adele F →* w.adicCompletion F) = fin w x := rfl
  apply GA.ext <;> simp [p, q]

theorem archGL_apply (y : GL (Fin 2) (mixedSpace F)) (i j) : (archGL y).1 i j = withArch (y.1 i j) ((1 : GA F).1 i j) :=
  Adele.ext (congr(($(arch_archGL y)).1 i j).trans (arch_withArch ..).symm) fun v => congr(($((ev_archGL y).trans (map (ev v)).map_one.symm)).1 i j)

@[fun_prop] theorem continuous_archGL : Continuous (archGL (F := F)) := by
  have : Continuous fun y => (archGL (F := F) y).1 := continuous_matrix fun i j => by
    simp only [archGL_apply]; exact continuous_withArch (Units.continuous_val.matrix_elem i j) continuous_const
  exact Units.continuous_iff.2 ⟨this, by simpa only [Function.comp_def, map_inv] using this.comp continuous_inv⟩

def congruence (𝔫 : Ideal (𝓞 F)) : Subgroup (GA F) := (map arch).ker ⊓ ⨅ v, (localLevel v 𝔫).comap (map (ev v))

theorem mem_congruence : g ∈ congruence 𝔫 ↔ map arch g = 1 ∧ ∀ v, map (ev v) g ∈ localLevel v 𝔫 := by simp [congruence]

theorem map_sub_one {R : Type} [CommRing R] (f : Adele F →+* R) (g : GA F) (i j) : ((map f g).1 - 1) i j = f ((g.1 - 1) i j) := by
  simp [Matrix.one_apply]

theorem mem_congruence_iff (h : 𝔫 ≠ ⊥) : g ∈ congruence 𝔫 ↔ ∀ i j, InCompletion 𝔫 ((g.1 - 1) i j) ∧ InCompletion 𝔫 ((g⁻¹.1 - 1) i j) := by
  have (g : GA F) : (∀ i j, arch ((g.1 - 1) i j) = 0) ↔ map arch g = 1 := by
    simp only [← map_sub_one]; rw [Units.ext_iff, ← sub_eq_zero, ← Matrix.ext_iff]; rfl
  simp only [mem_congruence, mem_localLevel, inCompletion_iff h, forall_and, this, ← map_inv, map_sub_one]
  simp only [map_inv, inv_eq_one]; grind

theorem localGL_mem {k : GAt v} (h : k ∈ localLevel v 𝔫) : localGL v k ∈ congruence 𝔫 :=
  mem_congruence.2 ⟨by simp, fun w => by obtain rfl | n := eq_or_ne w v <;> simp [*]⟩

theorem _root_.RankTwoForms.Statement.Eigenform.invariant (f : Eigenform F) (g : GA F) {k : GA F} (h : k ∈ congruence f.level) : f.φ (g * k) = f.φ g :=
  f.right g k ((mem_congruence_iff f.level_ne_bot).1 h)

theorem iwasawa_local (g : GAt v) : ∃ k ∈ localLevel v ⊤, (g * k).1 1 0 = 0 := by
  have key {c d : v.adicCompletion F} (h : ‖c‖ ≤ ‖d‖) : ∃ x, ‖x‖ ≤ 1 ∧ c = d * x :=
    ⟨c / d, by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _), (mul_div_cancel_of_imp' fun e => by simpa [e] using h).symm⟩
  obtain ⟨x, l, e⟩ | ⟨x, l, e⟩ := (le_total ‖g.1 1 0‖ ‖g.1 1 1‖).imp key key
  · exact ⟨⟨!![1, 0; -x, 1], !![1, 0; x, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩,
      by simpa [mem_localLevel_top] using l, by simp [Matrix.mul_apply, e]⟩
  · exact ⟨⟨!![-x, 1; 1, 0], !![0, 1; 1, x], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩,
      by simpa [mem_localLevel_top] using l, by simp [Matrix.mul_apply, e]⟩

theorem iwasawa (g : GA F) : ∃ k ∈ congruence ⊤, ∀ v, ev v ((g * k).1 1 0) = 0 := by
  choose z m e using fun v => iwasawa_local (map (ev v) g)
  obtain ⟨k, a, b⟩ := GA.exists 1 z (.of_forall m)
  exact ⟨k, by simp [mem_congruence, *], fun v => by rw [← e v, ← b, ← map_mul]; rfl⟩

end Automorphic
