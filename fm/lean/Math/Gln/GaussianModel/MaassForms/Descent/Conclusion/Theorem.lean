import Gln.GaussianModel.MaassForms.Descent.Conclusion.FieldChange
import Gln.GaussianModel.MaassForms.Descent.Conclusion.RationalElements
import Gln.GaussianModel.MaassForms.Descent.Conclusion.Reduction
import Gln.GaussianModel.MaassForms.Descent.Conclusion.ScaleOne

namespace Maass.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology HaarGroup

variable [NearFrames] {Ω k₀ : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor k₀] [Complete k₀] [IsRich k₀] {G : HaarGroup} {P : Type} [MulAction G P]
  [Points G P] {C : Curve Ω G P} {v : C.Var} {x : P} {ι I : Type} [Finite ι]

theorem Scene.Inside.near {S : Scene G} (i : S.Inside v x) {T} (m : T ∈ C.frames) (pw : 0 < T.width) (s : Finset (Profile G)) {δ : ℝ} (p : 0 < δ) :
    ∃ ε > 0, ∃ s' : Finset (Profile G), ∀ (N A : S.Ω.Sub Unit) (K : Profile G → S.Ω.Sub Unit), IsComplete T.width ε N A →
      (∀ ψ ∈ s', IsKernel T.width ε N A (S.ord ψ) (K ψ)) → NearFrame T x s δ (i.emb N) fun ψ => i.emb (K ψ) := by
  obtain ⟨U, u, w, -⟩ := S.v.exists_frame T.width Set.countable_empty
  obtain ⟨ε, q, s', h⟩ := NearFrames.near S s u (w ▸ pw) (half_pos p)
  refine ⟨ε, q, s', fun N A K c k => ?_⟩
  have a := nearIso_emb i.emb (h N A K (w ▸ c) (w ▸ k))
  simp only [← i.K_about u.1, ← i.K_zero u.1, i.pt_eq] at a
  rw [← add_halves δ]
  refine a.trans (fun R c => ?_) fun _ => Frame.K_le ..
  obtain ⟨Q, Q', Θ, a, b, c, o, o', n, n', g, d⟩ := (C.ground x).nearIso ⟨i.mem u.1, fun _ => trivial⟩ ⟨m, fun _ => trivial⟩ (by rw [i.width_eq u.1, w])
    (Set.finite_range fun ψ : s => ψ.1.about x) (half_pos p) R c
  exact ⟨Q, Q', Θ, a, b, c, o, o', n, n', g, fun ψ => d ⟨_, ψ, rfl⟩⟩

variable [Counting] [LargeSystems] [RationalDivisors]

theorem Tame.Realises.exists_associated_system {R : Lin} [Tensor R] {𝒯 : Tame G k₀ R} {S : Scene G} {ρ} (h : 𝒯.Realises S (.refl G) ρ) {φ : Frobenius k₀}
    (hφ : ∀ n (X : k₀.Sub Unit), 𝒯.frob.pow n (𝒯.const X) = 𝒯.const (φ.pow n X)) {w ε : ℝ} (pw : 0 < w) (pε : 0 < ε) (s : Finset (Profile G)) :
    ∃ (N : k₀.Sub Unit) (A : R.Sub Unit) (K : Profile G → k₀.Sub Unit), (∀ ψ, K ψ ≤ N) ∧ IsComplete w ε (ρ (𝒯.const N)) (ρ A) ∧
      ∀ ψ ∈ s, IsKernel w ε (ρ (𝒯.const N)) (ρ A) (S.ord ψ) (ρ (𝒯.const (K ψ))) := by
  obtain ⟨N, A, K, l, k⟩ := h.exists_system hφ pw pε s
  have e : Level.ofEquiv (.refl G) 1 one_pos = .refl G := rfl
  exact ⟨N, A, K, l, by simpa [e] using k one_pos h⟩

variable [TameElements] [ExactFrames] {j : SitedFieldEmbedding k₀ Ω} {φ : Frobenius k₀} {A : I → ℤ → Ω.Sub Unit} {b : I → G → k₀.Sub Unit}

namespace AreCoordinates
variable (h : AreCoordinates v j φ x A b)
include h

theorem generate {F : SubField Ω} {B : Ω.Sub ι} (l : j.range ≤ F) (m : ∀ i n g, F (v.tr g (A i n))) (f : v.field B)
    (r : ∀ ε > 0, ∃ᶠ g in farAt G x, ∃ X, dist (v.val (g • x) B) (j X) ≤ ε) : F B := by
  obtain ⟨S, s, j, A, h₀, rfl, rfl⟩ := h.exists_scene
  obtain ⟨B, rfl⟩ := s.emb.range_apply.1 (s.range_eq.symm ▸ f)
  have l' : j.range ≤ F.preimage s.emb := j.range_le.2 fun _ _ X => l ((s.emb.comp j).range_self X)
  obtain ⟨R, _, 𝒯, ρ, _, t, -, -, k⟩ := TameElements.out S S (.refl G) _ comap_id'.symm h₀ h₀ l' fun i n g => by simpa [s.tr_eq] using m i n g
  have e : ρ.comp 𝒯.const = j := SitedFieldEmbedding.ext fun ι _ X => ((k ι).2 X).1
  rw [show farAt G x = farAt G S.x by rw [← farAt_map _ s.injective, s.pt_eq]] at r
  refine NearFrames.generate S j.rich_range l' (j.range_le.2 fun _ _ X => h₀.const X) (fun w p ε q s => ?_) fun ε p => (r ε p).mono fun g ⟨X, d⟩ =>
    ⟨_, j.range_self X, by simpa [s.val_eq] using d⟩
  obtain ⟨N, A, K, -, c, z⟩ := t.exists_associated_system (fun n X => ((k _).2 X).2.2 n) p q s
  subst e
  exact ⟨_, _, SitedFieldEmbedding.range_self _ N, (k _).1 A, t.realisation.old A, c, fun ψ m => ⟨_, SitedFieldEmbedding.range_self _ (K ψ), z ψ m⟩⟩

theorem frames {w : ℝ} (f : C.IsFull) (p : 0 < w) : ∃ T ∈ v.frames, T.width = w ∧ T.Over j.range x := by
  obtain ⟨T, m, rfl, -⟩ := C.exists_frame w Set.countable_empty
  suffices _ by
    obtain ⟨U, c, o⟩ := ExactFrames.exists_copy j x m p this
    exact ⟨U, (v.mem_frames_iff h.rational).2 ⟨f T m U c, fun ψ => j.range_le.2 (fun _ _ X => h.const X) (o ψ)⟩, c.width, o⟩
  intro l δ q
  obtain ⟨S, s, j, A, h₀, rfl, rfl⟩ := h.exists_scene
  obtain ⟨R, _, 𝒯, ρ, _, t, -, -, k⟩ := TameElements.out S S (.refl G) ⊤ comap_id'.symm h₀ h₀ le_top fun _ _ _ => trivial
  obtain ⟨ε, q, l', n⟩ := s.near m p l q
  obtain ⟨N, A, K, le, c, z⟩ := t.exists_associated_system (fun n X => ((k _).2 X).2.2 n) p q l'
  exact ⟨N, K, le, by simpa only [((k _).2 _).1, SitedFieldEmbedding.comp_apply] using n _ _ _ c z⟩

theorem values {B : Ω.Sub ι} (f : C.IsFull) (m : v.field B) (r : ∀ ε > 0, ∃ᶠ g in farAt G x, ∃ X, dist (v.val (g • x) B) (j X) ≤ ε) (g : G) :
    j.range (v.val (g • x) B) := by
  let F : C.Ground := ⟨j.range, x, j.rich_range, fun w =>
    let ⟨T, m, e, o⟩ := h.frames f (w := max w 1) (by positivity); ⟨T, m.1, by simp [e], o⟩⟩
  have c : j.range ≤ v.const := j.range_le.2 fun _ _ X => h.const X
  have le : F.Le v.toGround := ⟨c, fun T m => (v.mem_frames_iff h.rational).2 ⟨m.1, fun ψ => c (m.2 ψ)⟩⟩
  let u : C.Var := ⟨F, v.pt, v.generic.anti le⟩
  have mem (i n) : u.field (A i n) := mem_of_sections u.rich_field ((h.coordinate i).bdl n) fun w R cR o => by
    obtain ⟨T, m, e, d⟩ := F.exists_frame w cR
    exact ⟨T, le.frames m, e, d, u.field_K m,
      u.const_le (rational_sections ((h.coordinate i).reads n).rationalField (le.frames m) (On.compl o d) m.2)⟩
  have : u.field B := h.generate u.const_le (fun i n g => by
    rw [v.tr_apply, Curve.Var.val_of_le (v := u) le rfl (mem i n)]; exact u.field_tr g (mem i n)) m r
  rw [Curve.Var.val_of_le (v := u) le rfl this]
  exact u.const_val (F.rational_base.smul g) this

theorem symmetry {Ω' : Lin} [Tensor Ω'] [Complete Ω'] [IsRich Ω'] {P' : Type} [MulAction G P'] [Points G P'] {C' : Curve Ω' G P'} {v' : C'.Var}
    {j' : SitedFieldEmbedding k₀ Ω'} {x' : P'} {A'} (e : G ≃ₜ* G) (f : C'.IsFull) (far : farAt G x' = (farAt G x).comap e)
    (h' : AreCoordinates v' j' φ x' A' fun i g => b i (e g)) : ∃ (t : ℝ) (p : 0 < t),
      (∀ i n, v'.ht (A' i n) = (Level.ofEquiv e t p).scale * v.ht (A i n)) ∧ TakesFrames C j x C' j' x' (.ofEquiv e t p) := by
  classical
  obtain ⟨S, s, j, A, h₀, rfl, rfl⟩ := h.exists_scene
  obtain ⟨S', s', j', A', h₁, rfl, rfl⟩ := h'.exists_scene
  replace far : farAt G S'.x = (farAt G S.x).comap e := by rwa [← farAt_map _ s.injective, ← farAt_map _ s'.injective, s.pt_eq, s'.pt_eq]
  obtain ⟨R, _, 𝒯, ρ, ρ', r, r', mem, k⟩ := TameElements.out S S' e ⊤ far h₀ h₁ le_top fun _ _ _ => trivial
  obtain ⟨a, pa, sc⟩ := Counting.scale r.tame r'.tame
  obtain ⟨t, p, rfl⟩ : ∃ t p, (Level.ofEquiv e t p).scale = a :=
    have q := (Level.ofEquiv e 1 one_pos).scale_pos
    ⟨_, div_pos pa q, by rw [scale_ofEquiv_eq, div_mul_cancel₀ _ q.ne']⟩
  refine ⟨t, p, fun i n => ?_, fun T m pw U u => ?_⟩
  · obtain ⟨B, a, a'⟩ := mem i n
    rw [s.ht_eq, s'.ht_eq, ← a, ← a', sc]
  set l := Level.ofEquiv e t p
  obtain ⟨T', m', w, -⟩ := C'.exists_frame (l.scale * T.width) Set.countable_empty
  have pw' := mul_pos pa pw
  suffices _ by
    obtain ⟨V, c, z, y⟩ := ExactFrames.image (s.emb.comp j) (s'.emb.comp j') x x' e p m m' pw w this u
    refine ⟨V, f T' m' V c, c.width.trans w, ?_, z, y⟩
    have h₁ := congrArg rk (y 0); have h₂ := congrArg rk (u 0)
    simp [Frame.rk_K, c.width, w, pw.le, pw'.le] at h₁ h₂
    rw [eq_div_iff pa.ne']; exact mul_right_cancel₀ pw.ne' (by linarith)
  intro L L' δ q
  obtain ⟨ε, pε, M, n⟩ := s.near m pw L q
  obtain ⟨ε', pε', M', n'⟩ := s'.near m' (w ▸ pw') L' q
  let back := (Level.ofEquiv e.symm t⁻¹ (inv_pos.2 p)).profile
  have e₁ (ψ) : back (l.profile ψ) = ψ := by ext; simp [back, l, p.ne']
  have e₂ (ψ) : l.profile (back ψ) = ψ := by ext; simp [back, l, p.ne']
  obtain ⟨N, B, K, le, z⟩ := r.exists_system (fun n X => ((k _).2 X).2.2 n) pw (lt_min pε pε') (M ∪ M'.image back)
  have z₁ := z one_pos r
  simp only [show Level.ofEquiv (.refl G) 1 one_pos = .refl G from rfl, Level.scale_refl, Level.profile_refl, one_mul, implies_true, forall_const] at z₁
  have z₂ := z p r' sc
  refine ⟨N, fun ψ => K (back ψ), fun _ => le _, ?_, ?_⟩
  · have := n _ _ _ (z₁.1.mono pw.le (min_le_left ..)) fun ψ o => (z₁.2 ψ (by simp [o])).mono pw.le (min_le_left ..)
    simpa only [((k _).2 _).1, SitedFieldEmbedding.comp_apply, e₁, l] using this
  · rw [w] at n'
    have := n' _ _ (fun ψ => ρ' (𝒯.const (K (back ψ)))) (z₂.1.mono pw'.le (min_le_right ..)) fun ψ o => by
      simpa only [e₂, l] using (z₂.2 (back ψ) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ o))).mono pw'.le (min_le_right ε ε')
    simpa only [((k _).2 _).2.1, SitedFieldEmbedding.comp_apply] using this

end AreCoordinates

theorem theorem_of_pieces : Theorem := ⟨fun h => ⟨h.generate, h.frames, h.values, h.symmetry⟩⟩

end Maass.Descent
