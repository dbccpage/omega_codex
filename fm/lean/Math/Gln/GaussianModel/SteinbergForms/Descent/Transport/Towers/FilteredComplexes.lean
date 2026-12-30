import Gln.GaussianModel.SteinbergForms.Descent.Transport.Towers.StrictMaps
import Gln.GaussianModel.SteinbergForms.Descent.Transport.Towers.SectorBoundary

noncomputable section

namespace SteinbergForms.Descent.Transport
open GaussianFoundations Lin.Sub Cx SteinbergRankThree.Picard.Slices Triangles Finset Real Filter MeasureTheory

variable {Ω : Lin} {J : Type} [Preorder J] {P P₀ : J → Class Ω} {X Y : Cx Ω (J × ℕ)}

theorem mono_at (j : ℕ) : Monotone fun S : J => (S, j) := fun _ _ l => ⟨l, le_rfl⟩

abbrev face (X : Cx Ω (J × ℕ)) (j : ℕ) : Cx Ω J := X.comap (·, j) (mono_at j)
abbrev faceHom (f : X.Hom Y) (j : ℕ) : (face X j).Hom (face Y j) := f.comap _ _
abbrev steps (P : J → Class Ω) (p : J × ℕ) : Class Ω := P p.1

abbrev since (A : Cx Ω J) (j : ℕ) : Cx Ω (J × ℕ) :=
  { A with
    sub n p := if j ≤ p.2 then A.sub n p.1 else ⊥
    mono n p q l := by dsimp only; split_ifs with a b; exacts [A.mono n l.1, (b (a.trans l.2)).elim, bot_le, bot_le]
    d_mem h := by split_ifs at h ⊢; exacts [A.d_mem h, by simp_all]
    bounded := A.bounded.mono fun _ h _ => by simp [h] }

variable [Ranked Ω] (σ : Angles (QuasiIsoClass P))

def atStep (j : ℕ) : Angles (QuasiIsoClass (steps P)) := onFace σ (·, j) (mono_at j) fun _ => le_rfl

theorem scaled_atStep (x : X.In (steps P)) (j) : Scaled (atStep σ j) (cl _ X) 1 σ (cl P (face X j)) := fun θ => by
  rw [one_mul]; exact congrArg (σ.χ θ) (faceOf_cl _ _ _ x)

def total (q : ℕ) : Angles (QuasiIsoClass (steps P)) where
  Z X := ∑ j ∈ range q, (atStep σ j).Z X
  χ θ X := ∑ j ∈ range q, (atStep σ j).χ θ X
  Z_add t := by simp only [Angles.Z_add _ t, sum_add_distrib]
  χ_le t θ := by rw [← sum_add_distrib]; exact sum_le_sum fun _ _ => Angles.χ_le _ t θ
  χ_zero := by simp [Angles.χ_zero]
  χ_shift := by simp [Angles.χ_shift]
  convex X _ _ _ a b c := by simp only [mul_sum, ← sum_add_distrib]; exact sum_le_sum fun _ _ => Angles.convex _ X a b c
  χ_atBot X := ((range q).eventually_all.2 fun j _ => (atStep σ j).χ_atBot X).mono fun _ => sum_eq_zero
  χ_atTop X := ((range q).eventually_all.2 fun j _ => (atStep σ j).χ_atTop X).mono fun _ h => by simp [sum_congr rfl h, mul_sum]

section
variable (q : ℕ) (θ : ℝ) (X : QuasiIsoClass (steps P))

theorem total_h : (total σ q).h θ X = ∑ j ∈ range q, (atStep σ j).h θ X := by simp [Angles.h, total, sum_add_distrib]
theorem total_lin : (total σ q).lin θ X = ∑ j ∈ range q, (atStep σ j).lin θ X := by simp [Angles.lin, total, mul_sum]

theorem total_above : (total σ q).above θ X = ∑ j ∈ range q, (atStep σ j).above θ X := by
  simp only [Angles.above, total_h]; exact integral_finsetSum _ fun _ _ => (Angles.integrable_h ..).restrict

theorem total_below : (total σ q).below θ X = ∑ j ∈ range q, (atStep σ j).below θ X := by
  simp only [Angles.below, total_h]; exact integral_finsetSum _ fun _ _ => (Angles.integrable_h ..).restrict

theorem total_mass : (total σ q).mass X = ∑ j ∈ range q, (atStep σ j).mass X := by
  simp only [Angles.mass, total_h, ← sum_div]; rw [integral_finsetSum _ fun _ _ => Angles.integrable_h ..]

variable {q} {j : ℕ}

theorem above_le_total (l : j < q) : (atStep σ j).above θ X ≤ (total σ q).above θ X := by
  rw [total_above]; exact single_le_sum (f := fun j => (atStep σ j).above θ X) (fun _ _ => Angles.above_nonneg ..) (mem_range.2 l)

theorem below_le_total (l : j < q) : (atStep σ j).below θ X ≤ (total σ q).below θ X := by
  rw [total_below]; exact single_le_sum (f := fun j => (atStep σ j).below θ X) (fun _ _ => Angles.below_nonneg ..) (mem_range.2 l)

end

variable (P₀) in
def CutsIn : Prop := ∀ E : Cx Ω J, E.In P₀ → ∀ θ, ∀ ε > 0, ∃ (A : Cx Ω J) (f : A.Hom E), A.In P₀ ∧ σ.above θ (cl P A) ≤ ε ∧ σ.below θ (cl P f.cone) ≤ ε

omit [Ranked Ω] in
theorem exists_glue {A H Y : Cx Ω J} (g : H.Hom Y) (a : A.Hom g.cone) :
    ∃ (b : (A.shift (-1)).Hom H) (g' : b.cone.Hom Y) (i : g'.cone.Hom a.cone), Factors g b.inr g' ∧ i.IsQuasi := by
  obtain ⟨u, v, e⟩ : ∃ (u : Mat A.ι H.ι) (v : Mat A.ι Y.ι), ∀ {M : Type} [AddCommGroup M] (x : A.ι → M), a.mat.app x = Sum.elim (u.app x) (v.app x) :=
    ⟨.comp .fst a.mat, .comp .snd a.mat, fun x => by ext (i | i) <;> simp⟩
  have c {M : Type} [AddCommGroup M] (x : A.ι → M) :
      u.app (A.d.app x) = -H.d.app (u.app x) ∧ v.app (A.d.app x) = g.mat.app (u.app x) + Y.d.app (v.app x) := by
    have := (a.comm x).symm
    rwa [e, e, g.cone_d, Sum.elim_eq_iff] at this
  have m {n j x} (h : x ∈ A.sub n j) : u.app x ∈ H.sub (n + 1) j ∧ v.app x ∈ Y.sub n j := by simpa [e] using a.mem h
  let b : (A.shift (-1)).Hom H := ⟨u, fun x => by simp [c], fun h => by simpa using (m h).1⟩
  refine ⟨b, b.desc g (-v) (fun h => by simpa using (m h).2) fun x => by simp [b, c],
    ⟨.pair (-.pull (.inl ∘ .inl)) (.pair (.pull (.inl ∘ .inr)) .snd), fun x => ?_, fun h => by simp_all [← Pi.neg_def]⟩, fun x => by simp [← Pi.zero_def],
    .of_iso (.pair (.pair (-.fst) (.pull (.inr ∘ .inl))) (.pull (.inr ∘ .inr))) (fun x => ?_) (fun x => ?_) fun h => by simp_all [← Pi.neg_def]⟩
  · ext (i | i | i) <;> simp [e, b, ← Pi.neg_def] <;> abel
  · ext ((i | i) | i) <;> simp
  · ext (i | i | i) <;> simp

theorem exists_factor (le : ∀ j, P₀ j ≤ P j) (cuts : CutsIn P₀ σ) (x : X.In (steps P₀)) (y : Y.In (steps P₀)) (f : X.Hom Y) (θ : ℝ) (q : ℕ)
    {ε : ℝ} (pos : 0 < ε) : ∃ (H : Cx Ω (J × ℕ)) (p : X.Hom H) (g : H.Hom Y), H.In (steps P₀) ∧ Factors f p g ∧
      (total σ q).above θ (cl _ p.cone) ≤ ε ∧ (total σ q).below θ (cl _ g.cone) ≤ ε := by
  have up {X : Cx Ω (J × ℕ)} (x : X.In (steps P₀)) : X.In (steps P) := x.mono fun _ => le _
  have x' := up x; have y' := up y
  suffices ∀ ε > 0, ∃ (H : Cx Ω (J × ℕ)) (p : X.Hom H) (g : H.Hom Y), H.In (steps P₀) ∧ Factors f p g ∧
      (∀ j, (atStep σ j).above θ (cl _ p.cone) ≤ ε) ∧ ∀ j < q, (atStep σ j).below θ (cl _ g.cone) ≤ ε by
    obtain ⟨H, p, g, h, e, a, b⟩ := this (ε / (q + 1)) (by positivity)
    have : ∑ _ ∈ range q, ε / (q + 1) ≤ ε := by simp; rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
    exact ⟨H, p, g, h, e, by rw [total_above]; exact (sum_le_sum fun j _ => a j).trans this,
      by rw [total_below]; exact (sum_le_sum fun j m => b j (mem_range.1 m)).trans this⟩
  induction q with
  | zero => exact fun ε pos => ⟨X, .id X, f, x, fun _ => by simp, fun j => by
      grw [cl_cone_eq_zero .id, Angles.above_le_mass, Angles.mass_zero]; linarith, nofun⟩
  | succ q ih =>
    intro ε pos
    obtain ⟨H, p, g, h, e, hi, lo⟩ := ih _ (half_pos pos)
    obtain ⟨A, a, ma, hi', lo'⟩ := cuts (face g.cone q) (fun n j => h.cone y g n (j, q)) θ _ (half_pos pos)
    let a' : (since A q).Hom g.cone := ⟨a.mat, a.comm, fun {n j x} m => by
      dsimp only at m; split_ifs at m with l
      exacts [g.cone.mono n (a := (j.1, q)) (b := j) ⟨le_rfl, l⟩ (a.mem m), by rw [Lin.Sub.mem_bot.1 m, map_zero]; exact zero_mem _]⟩
    obtain ⟨b, g', i, e', qi⟩ := exists_glue g a'
    have s : (since A q).In (steps P₀) := fun n j => by dsimp only; split; exacts [ma _ _, Class.bot _]
    have s' := up s; have h' := up h
    have new {j} (l : q ≤ j) : face (since A q) j = A := by simp [face, Cx.comap, l]
    have old {j} (l : j < q) : (atStep σ j).mass (cl _ (since A q)) = 0 := by
      rw [(scaled_atStep σ s' j).mass, one_mul, ← σ.mass_zero]
      exact congrArg _ (cl_eq_of_bijective (fun n S => s' n (S, j)) .zero 0 (by simp) (by simp [l.not_ge]) (by simp +contextual [l.not_ge]))
    refine ⟨_, b.inr.comp p, g', (s.shift _).cone h _, fun x => by rw [e, e', Cx.Hom.comp_mat, Mat.comp_app], fun j => ?_, fun j l => ?_⟩
    · grw [Angles.above_le _ (tri_comp p b.inr (b.inr.comp p) fun _ => Mat.comp_app ..), hi, QuasiIsoClass.cl_cone_inr (s'.shift _) h', ← QuasiIsoClass.shiftBy_cl s',
        QuasiIsoClass.shiftBy_cancel (by simp)]
      obtain l | l := le_or_gt q j
      · rw [(scaled_atStep σ s' j).above, new l]; linarith
      · grw [Angles.above_le_mass, old l]; linarith
    rw [qi.cl_eq (by cx_in) (by cx_in)]
    obtain l | rfl := Nat.lt_succ_iff_lt_or_eq.1 l
    · grw [Angles.below_le _ (tri a').next, lo j l, Angles.below_le_mass, Angles.mass_shift, old l]; linarith
    · rw [(scaled_atStep σ (by cx_in) j).below, show face a'.cone j = a.cone by simp [face, Cx.comap, Cx.Hom.cone, a']]; linarith

end SteinbergForms.Descent.Transport
