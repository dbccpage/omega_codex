import Gln.GaussianModel.MaassForms.Descent.Defs

namespace Maass.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology

variable {k Ω : Lin} [Tensor k] [Complete k] [Tensor Ω] {I : Type} {δ : ℝ} {N N' : k.Sub Unit} {X X' : I → k.Sub Unit} (j : SitedFieldEmbedding k Ω)

theorem nearIso_emb (h : NearIso ⊤ δ N X N' X') : NearIso ⊤ δ (j N) (fun i => j (X i)) (j N') fun i => j (X' i) := fun R c => by
  obtain ⟨Q, Q', Θ, -, -, -, o, o', n, n', g, d⟩ := h R c
  refine ⟨j Q, j Q', j Θ, trivial, trivial, trivial, j.on o, j.on o', fun z => n (j.eq_iff.1 (by simp [z])), fun z => n' (j.eq_iff.1 (by simp [z])),
    by simpa using g.hom j.toHom, fun i => ?_⟩
  simpa only [← Hom.map_inf, ← Hom.map_relImage, Emb.dist_eq, Emb.rk_eq] using d i

theorem nearIso_of_emb (h : NearIso j.range δ (j N) (fun i => j (X i)) (j N') fun i => j (X' i)) : NearIso ⊤ δ N X N' X' := fun R c => by
  have := h R c
  simp only [SitedFieldEmbedding.range_apply] at this
  obtain ⟨_, _, _, ⟨Q, rfl⟩, ⟨Q', rfl⟩, ⟨Θ, rfl⟩, o, o', n, n', g, d⟩ := this
  refine ⟨Q, Q', Θ, trivial, trivial, trivial, j.on_iff.1 o, j.on_iff.1 o', fun z => n (by simp [z]), fun z => n' (by simp [z]),
    ⟨j.eq_iff.1 (by simpa using g.1), j.eq_iff.1 (by simpa using g.2), j.eq_iff.1 (by simpa using g.3), j.eq_iff.1 (by simpa using g.4)⟩, fun i => ?_⟩
  simpa only [← Hom.map_inf, ← Hom.map_relImage, Emb.dist_eq, Emb.rk_eq] using d i

variable [IsRich k] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P P' : Type} [MulAction G P] [Points G P] [MulAction G P'] [Points G P']
  {C : Curve k G P} {C' : Curve Ω G P'}

theorem exists_frame_below (f : C.IsFull) (e : C.Ext C') {U} {x : P} (m : U ∈ C'.frames) (o : U.Over e.emb.range (e.pt x)) :
    ∃ T ∈ C.frames, T.width = U.width ∧ T.unit = U.unit ∧ T.sites = U.sites ∧ ∀ (ψ : Profile G) y, e.emb (T.K (ψ.about y)) = U.K (ψ.about (e.pt y)) := by
  let F := e.ground (C.ground x)
  have mem {T} (m : T ∈ C.frames) : e.frame T ∈ F.frames := e.frame_mem ⟨m, fun _ => trivial⟩
  have rat (y : P) : F.Rational (e.pt y) := by
    obtain ⟨T, m, w⟩ := C.unbounded 1
    exact F.rational_of_frame (mem m) (by rw [e.width_eq m]; linarith) fun ψ => e.K_about m ψ y ▸ e.emb.range_self _
  have u : U ∈ F.frames := ⟨m, o⟩
  have ex (E : Divisor G P) : ∃ X, e.emb X = U.K (E.push e.pt e.injective) := e.emb.range_apply.1 <| F.const_K u fun y n => by
    obtain ⟨y, rfl⟩ : y ∈ Set.range e.pt := by_contra fun z => n (E.push_apply_of_notMem _ _ z)
    exact rat y
  choose K h using ex
  obtain ⟨T, t, w, -⟩ := C.exists_frame U.width Set.countable_empty
  refine ⟨⟨K, U.width, U.unit, U.sites, U.unit_pos, U.countable, fun E => e.emb.on_iff.1 (h E ▸ U.on_K _),
    fun E => by rw [← e.emb.rk_eq, h, U.rk_K, Divisor.mass_push], fun E E' => e.emb.eq_iff.1 (by simp [h, U.K_sup])⟩,
    f T t _ ⟨w.symm, fun n E δ p => nearIso_of_emb e.emb fun R c => ?_⟩, rfl, rfl, rfl, by simp [h]⟩
  obtain ⟨Q, Q', Θ, a, b, c, o, o', n, n', g, d⟩ := F.nearIso (mem t) u (by rw [e.width_eq t, w])
    (Set.finite_range fun i => (E i).push e.pt e.injective) p R c
  simp only [h, ← e.K_push t, Divisor.push_zero]
  exact ⟨Q, Q', Θ, a, b, c, o, o', n, n', g, fun i => d ⟨_, i, rfl⟩⟩

theorem exists_full_var (C : Curve k G P) : ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (_ : IsRich Ω) (P' : Type) (_ : MulAction G P')
    (_ : Points G P') (C' : Curve Ω G P') (e : C.Ext C') (v : C'.Var), C'.IsFull ∧ v.const = e.emb.range ∧
      (∀ T ∈ C.frames, e.frame T ∈ v.frames) ∧ ∀ y, v.Rational (e.pt y) := by
  obtain ⟨x⟩ := Points.nonempty (G := G) (P := P)
  obtain ⟨Ω, _, _, _, P', _, _, C', e, v, -, -, g, -, f, -⟩ := C.exists_var x
  let e' := (Curve.Ext.ofFull C').comp e
  let v' := (Curve.Ext.ofFull C').var v
  have c : v'.const = e'.emb.range := by ext; simp [v', e', g]
  have mem (T) (m : T ∈ C.frames) : e'.frame T ∈ v'.frames := (Curve.Ext.ofFull C').frame_mem (f ▸ ⟨T, m, rfl⟩)
  refine ⟨Ω, _, ‹_›, ‹_›, P', _, _, _, e', v', C'.isFull_full, c, mem, fun y => ?_⟩
  obtain ⟨T, m, w⟩ := C.unbounded 1
  exact v'.rational_of_frame (mem T m) (by rw [e'.width_eq m]; linarith) fun ψ => by rw [c, e'.K_about m]; exact e'.emb.range_self _

end Maass.Descent
