import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.GenericPointDescent
import Gln.GaussianModel.SteinbergForms.Variety.Uniqueness

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
open Twigs (Lift Vars Stage)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P J : Type} [MulAction G P] [Fintype J] {S : Variety Ω G P} [S.Smooth] {𝒰 : Ultrafilter ℕ}
  {E : ℕ → Lin} [∀ i, Tensor (E i)] [∀ i, Complete (E i)] [∀ i, IsRich (E i)] {Z : ℕ → Type} [∀ i, MulAction G (Z i)]
  {V : ∀ i, Variety (E i) G (Z i)} [∀ i, (V i).Smooth] (ι : Type) [Fintype ι]

theorem Variety.Ground.IsLim.exists_formsOn {V' : Variety (FieldUltraproduct 𝒰 E) G (∀ i, Z i)} {F : ∀ i, (V i).Ground} {F' : V'.Ground} (h : Ground.IsLim F F')
    (free : (𝒰 : Filter ℕ) ≤ atTop) : ∃ (K : Lin) (_ : Tensor K) (_ : Complete K) (_ : IsRich K) (𝒜 : FormsOn K ι F'), 𝒜.Tied := by
  classical
  let O := (Lift.toExtends (ι := ι) (fun _ => Classical.arbitrary _) h free).toOver
  have := O.rooted
  exact ⟨_, _, inferInstance, inferInstance, _, O.tied (Stage.Roots.forms (Stage.Roots.base (Classical.arbitrary _)).forms)⟩

theorem Variety.Ground.IsLim.exists_splits {S' : Variety (FieldUltrapower 𝒰 Ω) G (ℕ → P)} {F : S.Ground} {F' : S'.Ground} (h : Ground.IsLim (fun _ => F) F')
    (free : (𝒰 : Filter ℕ) ≤ atTop) : ∃ (K : Lin) (_ : Tensor K) (_ : Complete K) (_ : IsRich K) (𝒜 : FormsOn K ι F'), 𝒜.Tied ∧
      ∀ (Y : Sheaf Ω G P ι) Y' v, Y.IsBundle F v → Sheaf.IsLim (fun _ => Y) Y' → (∀ a, Y'.frame a ∈ F'.frames) → 𝒜.Splits Y' v := by
  classical
  let e := Lift.toExtends (ι := ι) (fun _ => Classical.arbitrary _) h free
  have := e.toOver.rooted
  exact ⟨_, _, inferInstance, inferInstance, _, e.toOver.tied (Stage.Roots.forms (Stage.Roots.base (Classical.arbitrary _)).forms), e.splits _⟩

theorem Variety.Var.exists_tied (v : S.Var) {S' : Variety (FieldUltrapower 𝒰 Ω) G (ℕ → P)} {F' : S'.Ground} (h : Ground.IsLim (fun _ => v.toGround) F')
    (free : (𝒰 : Filter ℕ) ≤ atTop) : ∃ 𝒜 : FormsOn (FieldUltrapower 𝒰 Ω) Unit F', v.IsForms 𝒰 𝒜.toForms ∧ 𝒜.Tied ∧ 𝒜.emb = .refl _ ∧
      (∀ T ∈ F'.frames, ∀ ψ, 𝒜.kernel () T ψ = T.K (fun _ => v.pt) ψ) ∧
      ∀ (Y : Sheaf Ω G P Unit) Y' w, Y.IsBundle v.toGround w → Sheaf.IsLim (fun _ => Y) Y' → (∀ a, Y'.frame a ∈ F'.frames) → 𝒜.Splits Y' w := by
  let e := (Vars.single v).toExtends free h
  obtain ⟨R⟩ : Nonempty (Twigs.stageOf v free).Roots := inferInstance
  refine ⟨e.toOver.formsOn (Stage.Roots.forms R.base.forms), Twigs.isForms _, e.toOver.tied _, rfl, fun T m ψ => ?_, e.splits _⟩
  obtain ⟨_, t, l⟩ := h.frames m
  exact (e.kernel_eq m t l ..).trans (by simp [l.K]; rfl)

theorem Variety.Var.exists_isForms (v : S.Var) (free : (𝒰 : Filter ℕ) ≤ atTop) : ∃ 𝒜, v.IsForms 𝒰 𝒜 :=
  ⟨_, Twigs.isForms (Classical.arbitrary (Twigs.stageOf v free).Roots).base.forms⟩

instance Variety.Smooth.uniqueFrames : S.UniqueFrames :=
  ⟨fun l v _ _ t _ m w I _ ψ f _ => have := l.smooth; have := Fintype.ofFinite I; Twigs.nearIso v t m w ψ f⟩

theorem Variety.Ground.thin_merge (F : S.Ground) {T M : Frame Ω G P} {L : J → Frame Ω G P} (f : S.IsFamily (Option.elim' T L))
    (mem : ∀ j, Option.elim' T L j ∈ F.frames) (m : M ∈ F.frames) (w : M.width = T.width + ∑ j, (L j).width) (cells : Finset (Cell G)) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ α in Filter.pi fun _ : J => G.thin, Nonempty (F.Merge T L α M cells ε) := by
  classical
  obtain ⟨l⟩ : Nonempty (Lift Unit F) := inferInstance
  have e (j) : Option.elim' (l.ext.frame T) (l.ext.frame <| L ·) j = l.ext.frame (Option.elim' T L j) := by cases j <;> rfl
  have up {T} (m : T ∈ F.frames) : l.ext.frame T ∈ l.vars.frames := l.eq ▸ ⟨T, m, rfl⟩
  obtain ⟨U, u, a, b⟩ := Site.exists_large ((eventually_all.2 fun j => Site.eventually_subset (Option.elim' (l.ext.frame T) (l.ext.frame <| L ·) j).countable).and
    (Site.eventually_subset (l.ext.frame M).countable))
  exact (Twigs.thin_merge l.vars ⟨fun j => e j ▸ l.ext.mem (f.mem j), by simpa only [e, l.ext.sites_eq (f.mem _)] using f.sites⟩ (fun j => e j ▸ up (mem j)) (up m)
    (by simpa only [l.ext.width_eq (F.subset m), l.ext.width_eq (T := T) (f.mem none), fun j => l.ext.width_eq (T := L j) (f.mem j)]) u a b cells p).mono
    fun _ h => l.nonempty_merge f (F.subset m) h.choose

end SteinbergForms
